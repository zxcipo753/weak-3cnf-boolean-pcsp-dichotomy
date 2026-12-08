import Paper1Lean.Blocks

namespace Paper1Lean
open Cube

def control {d : Nat} (x : Tuple (d+1)) := if x 0 then AND (x ∘ Fin.succ) else OR (x ∘ Fin.succ)

def Essential {n} (f : Op n) (i : Fin n) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

def cubeRel (r : Nat) : Rel 3 := fun x => r.testBit (code x).val
def positiveOR : Rel 3 := fun x => ∃ j, x j = true

theorem control_folded {d} : Folded (@control d) := by
  intro x
  cases e : x 0 <;>
    simp [control,e,AND,OR,Function.comp_def,List.not_any_eq_all_not,List.not_all_eq_any_not]

theorem control_idempotent {d} (_hd : 0 < d) : Idempotent (@control d) := by
  intro b
  cases b <;> simp [control,diag,AND,OR,Function.comp_def]

private theorem common_bit (r : Nat) (hr : r = 22 ∨ r = 106) :
    ∀ c : V, r.testBit c.val → ∃ j : Fin 3, row c j = true ∧
      ∀ v : V, r.testBit v.val → (∀ k, row v k = true → row c k = true) → row v j = true := by
  rcases hr with rfl|rfl <;> decide

theorem control_preserves {d} {r : Nat} (hr : r = 22 ∨ r = 106) :
    Preserves (@control d) (cubeRel r) positiveOR := by
  classical
  intro rows mem
  apply Classical.byContradiction
  intro no
  have bad (j) : control (fun i => rows i j) = false := by
    cases e : control (fun i => rows i j) with
    | false => rfl
    | true => exact (no ⟨j,e⟩).elim
  have sub (i : Fin d) (k) (h : rows i.succ k = true) : rows 0 k = true := by
    cases ec : rows 0 k with
    | true => rfl
    | false =>
      have o : OR (fun u : Fin d => rows u.succ k) = true := by
        simpa [OR,List.any_eq_true,List.mem_finRange] using Exists.intro i h
      have hb := bad k
      simp [control,ec,Function.comp_def,o] at hb
  obtain ⟨j,hj,force⟩ := common_bit r hr (code (rows 0)) (mem 0)
  rw [row_code] at hj
  have all (i : Fin d) : rows i.succ j = true := by
    have := force (code (rows i.succ)) (mem _) (by simpa only [row_code] using sub i)
    simpa only [row_code] using this
  have a : AND (fun i => rows i.succ j) = true := by
    simp [AND,List.all_eq_true,List.mem_finRange,all]
  have hb := bad j
  simp [control,hj,Function.comp_def,a] at hb

theorem control_all_essential {d} (hd : 2 ≤ d) (i : Fin (d+1)) : Essential (@control d) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · let a : Fin d := ⟨0,by omega⟩
    let b : Fin d := ⟨1,by omega⟩
    let data := fun j : Fin d => decide (j = a)
    let x : Tuple (d+1) := Fin.cases false data
    let y : Tuple (d+1) := Fin.cases true data
    have he (j) (hj : j ≠ 0) : x j = y j := by
      refine Fin.cases (fun hn => (hn rfl).elim) (fun _ _ => rfl) j hj
    have ho : OR data = true := List.any_eq_true.mpr ⟨a,List.mem_finRange _,by simp [data]⟩
    have ha : AND data = false := by
      cases e : AND data with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp e b (List.mem_finRange b)
        simp [data,a,b] at this
    exact ⟨x,y,he,by simp [control,x,y,Function.comp_def,ho,ha]⟩
  · let x : Tuple (d+1) := fun _ => false
    let y : Tuple (d+1) := fun k => decide (k = j.succ)
    have ho : OR (y ∘ Fin.succ) = true := List.any_eq_true.mpr
      ⟨j,List.mem_finRange _,by simp [y]⟩
    have hx : control x = false := by simp [control,x,OR,Function.comp_def]
    refine ⟨x,y,fun k hk => by simp [x,y,hk],?_⟩
    rw [hx]
    have h0 : y 0 = false := by simp [y,Fin.ne_of_lt (Fin.succ_pos j)]
    simp [control,h0,ho]

private theorem folded_singleton_determines {n} {f : Op n} (fold : Folded f)
    {i : Fin n} {a v} (h : Certifies f [i] a v) (x y : Tuple n) (e : x i = y i) :
    f x = f y := by
  by_cases hx : x i = a i
  · exact (h.2 x (by simpa using hx)).trans (h.2 y (by simpa [←e] using hx)).symm
  · have hn : x i = !(a i) := by cases hh : x i <;> cases ha : a i <;> simp_all
    have h2 := folded_opposite_certificate fold h
    exact (h2.2 x (by simpa using hn)).trans (h2.2 y (by simpa [←e] using hn)).symm

theorem control_no_singleton {d} (hd : 2 ≤ d) (v : Bool) : ¬HasCert (@control d) v 1 := by
  rintro ⟨S,a,len,h⟩
  cases S with
  | nil =>
    have h0 := h.2 (fun _ => false) (by simp)
    have h1 := h.2 (fun _ => true) (by simp)
    have eid := control_idempotent (by omega : 0 < d)
    change diag (@control d) false = v at h0
    change diag (@control d) true = v at h1
    rw [eid] at h0 h1
    simp_all
  | cons i rest =>
    have er : rest = [] := by simpa using len
    subst rest
    let j : Fin (d+1) := if i = 0 then ⟨1,by omega⟩ else 0
    have eji : j ≠ i := by
      by_cases hi : i = 0
      · subst i; simp [j,Fin.ext_iff]
      · simpa [j,hi] using Ne.symm hi
    obtain ⟨x,y,e,ne⟩ := control_all_essential hd j
    exact ne (folded_singleton_determines control_folded h x y (e i (Ne.symm eji)))

theorem control_two_certificate {d} (hd : 2 ≤ d) : TwoCerts (@control d) 2 := by
  let j : Fin d := ⟨0,by omega⟩
  let a : Tuple (d+1) := fun k => decide (k = j.succ)
  let S := [0,j.succ]
  have hne : (0 : Fin (d+1)) ≠ j.succ := Fin.ne_of_lt (Fin.succ_pos j)
  have h : Certifies (@control d) S a true := by
    refine ⟨by simp [S,hne],?_⟩
    intro x hx
    have hc := hx 0 (by simp [S])
    have hj := hx j.succ (by simp [S])
    simp [a,hne] at hc hj
    exact (by simpa [control,hc,OR,List.any_eq_true,List.mem_finRange] using
      (show ∃ i : Fin d, x i.succ = true from ⟨j,hj⟩))
  exact ⟨⟨S,_,by simp [S],folded_opposite_certificate control_folded h⟩,
    ⟨S,a,by simp [S],h⟩⟩

theorem control_bit_sharpness {d} (hd : 2 ≤ d) :
    Folded (@control d) ∧ Idempotent (@control d) ∧
    Preserves (@control d) (cubeRel 22) positiveOR ∧
    Preserves (@control d) (cubeRel 106) positiveOR ∧
    (∀ i, Essential (@control d) i) ∧ (∀ v, ¬HasCert (@control d) v 1) ∧
    TwoCerts (@control d) 2 :=
  ⟨control_folded,control_idempotent (by omega),control_preserves (Or.inl rfl),
   control_preserves (Or.inr rfl),control_all_essential hd,control_no_singleton hd,
   control_two_certificate hd⟩

/-- Five positive unit weights followed by three negative unit weights. -/
def fiveThreeOp (x : Tuple 8) : Bool :=
  decide ((x 5).toNat + (x 6).toNat + (x 7).toNat <
    (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat)

private theorem check_eight {P : Tuple 8 → Prop}
    (h : ∀ m : Fin 256, P (fun i => m.val.testBit i.val)) (x : Tuple 8) : P x := by
  let m : Fin 256 := Fin.ofNat 256 (maskOf x)
  have e : (fun i : Fin 8 => m.val.testBit i.val) = x := by
    funext i
    change ((maskOf x) % 2^8).testBit i.val = x i
    rw [Nat.testBit_mod_two_pow]
    simp [i.isLt,maskOf_spec]
  exact e ▸ h m

/-- The maximizer for a zero certificate, the minimizer for a one certificate. -/
private def oppositeExtreme (v : Bool) : Tuple 8 := fun i => decide (i.val < 5) ^^ v

private theorem fiveThree_lower (v : Bool) {S a} (h : Certifies fiveThreeOp S a v) :
    (if v then 4 else 5) ≤ S.length := by
  let x : Tuple 8 := fun i => if i ∈ S then a i else oppositeExtreme v i
  let diff := (List.finRange 8).filter (fun i => x i != oppositeExtreme v i)
  have sub : diff ⊆ S := by
    intro i hi
    apply Classical.byContradiction
    intro outside
    have ne := (List.mem_filter.mp hi).2
    simp [x,outside] at ne
  have nd : diff.Nodup := (List.nodup_finRange 8).filter _
  have size := nd.length_le_of_subset sub
  have dist (y : Tuple 8) : fiveThreeOp y = v →
      (if v then 4 else 5) ≤ ((List.finRange 8).filter (fun i => y i != oppositeExtreme v i)).length := by
    apply check_eight (P := fun z => fiveThreeOp z = v →
      (if v then 4 else 5) ≤ ((List.finRange 8).filter (fun i => z i != oppositeExtreme v i)).length) _ y
    cases v <;> decide +kernel
  exact Nat.le_trans (dist x (h.2 x (fun i hi => by simp [x,hi]))) size

theorem fiveThree_no_zero_four : ¬HasCert fiveThreeOp false 4 := by
  rintro ⟨S,a,small,h⟩
  have := fiveThree_lower false h
  simp at this
  omega

theorem fiveThree_no_one_three : ¬HasCert fiveThreeOp true 3 := by
  rintro ⟨S,a,small,h⟩
  have := fiveThree_lower true h
  simp at this
  omega

theorem fiveThree_zero_five : HasCert fiveThreeOp false 5 := by
  let S : List (Fin 8) := [0,1,2,3,4]
  refine ⟨S,fun _ => false,by decide,by decide,?_⟩
  exact check_eight (P := fun x => (∀ i ∈ S, x i = false) → fiveThreeOp x = false) (by decide +kernel)

theorem fiveThree_one_four : HasCert fiveThreeOp true 4 := by
  let S : List (Fin 8) := [0,1,2,3]
  refine ⟨S,fun _ => true,by decide,by decide,?_⟩
  exact check_eight (P := fun x => (∀ i ∈ S, x i = true) → fiveThreeOp x = true) (by decide +kernel)

theorem fiveThree_shared_lower (M : List (Fin 8))
    (zero : ∃ A a, (∀ i ∈ A, i ∈ M) ∧ Certifies fiveThreeOp A a false)
    (_one : ∃ B b, (∀ i ∈ B, i ∈ M) ∧ Certifies fiveThreeOp B b true) :
    5 ≤ M.length := by
  obtain ⟨A,a,sub,h⟩ := zero
  exact Nat.le_trans (fiveThree_lower false h) (h.1.length_le_of_subset (fun _ => sub _))

end Paper1Lean
