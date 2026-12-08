import Paper1Lean.MainDichotomy

namespace Paper1Lean
open Cube

/-- Five ternary symbols. The last three use dummy columns for the two pins and disequality. -/
abbrev mixedSignature : Signature := ⟨5,fun _ => 3⟩

def mixedStrong (i : Fin 5) : Rel 3 := match i.val with
  | 0 => cubeRel 22 | 1 => cubeRel 106 | 2 => fun x => x 0 = false
  | 3 => fun x => x 0 = true | _ => fun x => x 0 ≠ x 1

def mixedWeak (i : Fin 5) : Rel 3 := if i.val < 2 then positiveOR else mixedStrong i

private theorem nonzero_rows (r : Nat) (e : r = 22 ∨ r = 106) (x : Tuple 3) :
    cubeRel r x → positiveOR x := by
  have law : ∀ v : V, (22 : Nat).testBit v.val || (106 : Nat).testBit v.val →
      ∃ j, row v j = true := by decide
  intro hr
  obtain ⟨j,h⟩ := law (code x) (by rcases e with rfl|rfl <;> simp_all [cubeRel])
  exact ⟨j,by simpa only [row_code] using h⟩

private theorem mixed_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

abbrev mixedTemplate : Template where
  signature := mixedSignature
  strong := mixedStrong
  weak := mixedWeak
  promise := ⟨id,by
    intro i x hx
    rcases mixed_cases i with rfl|rfl|rfl|rfl|rfl
    · exact nonzero_rows _ (Or.inl rfl) x hx
    · exact nonzero_rows _ (Or.inr rfl) x hx
    all_goals exact hx⟩

theorem every_ternary_relation_cnf (S : Rel 3) :
    ∃ cs : List (Clause 3), ∀ x, S x ↔ ∀ c ∈ cs, c.Holds x := by
  classical
  let bad := (List.finRange 8).filter fun v => decide (¬S (row v))
  refine ⟨bad.map (fun v => .ternary id (row v)),fun x => ⟨?_,?_⟩⟩
  · intro hx c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    have no : ¬S (row v) := by simpa [bad,List.mem_finRange] using hv
    exact (literals_iff_avoid _ x).mpr (fun eq => no (eq ▸ hx))
  · intro hall
    apply Classical.byContradiction
    intro no
    have hmem : code x ∈ bad := by simp [bad,List.mem_finRange,row_code,no]
    have hh := hall (.ternary id (row (code x))) (List.mem_map.mpr ⟨code x,hmem,rfl⟩)
    exact (literals_iff_avoid _ x).mp hh (row_code x).symm

theorem mixed_control_pol {d} (hd : 2 ≤ d) : Pol mixedTemplate (d+1) (@control d) := by
  refine ⟨by omega,fun i => ?_⟩
  have idem := control_idempotent (by omega : 0 < d)
  rcases mixed_cases i with rfl|rfl|rfl|rfl|rfl
  · exact control_preserves (Or.inl rfl)
  · exact control_preserves (Or.inr rfl)
  · intro rows hr
    change control (fun i => rows i 0) = false
    have e : (fun i => rows i 0) = fun _ => false := funext hr
    rw [e]; exact idem false
  · intro rows hr
    change control (fun i => rows i 0) = true
    have e : (fun i => rows i 0) = fun _ => true := funext hr
    rw [e]; exact idem true
  · intro rows hr
    have he : (fun i => rows i 1) = fun i => !(rows i 0) := by
      funext i
      have ne : rows i 0 ≠ rows i 1 := hr i
      cases h : rows i 0 <;> cases k : rows i 1 <;> simp_all
    change control (fun i => rows i 0) ≠ control (fun i => rows i 1)
    rw [he,control_folded]; simp

theorem mixed_template_folded : FoldedTemplate mixedTemplate := by
  intro n f hf x
  let rows (i : Fin n) := triple (x i) (!(x i)) false
  have hr (i) : mixedStrong 4 (rows i) := by
    change x i ≠ !(x i)
    cases x i <;> decide
  have ne := hf.2 4 rows hr
  change f x ≠ f (fun i => !(x i)) at ne
  cases a : f x <;> cases b : f (fun i => !(x i)) <;> simp_all

private theorem pins_force_identity (d : Bool → Bool) (h : Hom mixedTemplate.strong mixedTemplate.weak d) :
    d = id := by
  have a := h 2 (fun _ => false) rfl
  have b := h 3 (fun _ => true) rfl
  funext x; cases x
  exact a
  exact b

theorem mixed_template_hard :
    Weak3CNF mixedTemplate ∧ ¬ConstantBranch mixedTemplate ∧
    ¬FiniteTestBranch mixedTemplate FoldedTest := by
  refine ⟨fun i => every_ternary_relation_cnf _,?_,?_⟩
  · rintro ⟨b,hom⟩
    have eq := pins_force_identity _ hom
    have h0 := congrFun eq false; have h1 := congrFun eq true
    cases b <;> contradiction
  · rintro ⟨h,hom,w,hw,pres⟩
    have eq := congrFun (pins_force_identity _ hom) false
    cases h
    · rcases hw with rfl|rfl|rfl
      · let rows := fun i : Fin 3 => row (triple 1 2 4 i)
        have out := pres.2 0 rows (by exact (by unfold cubeRel; decide : ∀ i : Fin 3, cubeRel 22 (row (triple 1 2 4 i))))
        exact (by decide : ¬∃ j : Fin 3, swap false (M₃ (fun i => row (triple 1 2 4 i) j)) = true) out
      · let rows := fun i : Fin 3 => row (triple 3 5 6 i)
        have out := pres.2 1 rows (by exact (by unfold cubeRel; decide : ∀ i : Fin 3, cubeRel 106 (row (triple 3 5 6 i))))
        exact (by decide : ¬∃ j : Fin 3, swap false (P₃ (fun i => row (triple 3 5 6 i) j)) = true) out
      · let rows := fun i : Fin 5 => row (sampleRows .alternating [1,1,6,3,5] i)
        have out := pres.2 1 rows (by exact (by unfold cubeRel; decide : ∀ i : Fin 5, cubeRel 106 (row (sampleRows .alternating [1,1,6,3,5] i))))
        exact (by decide : ¬∃ j : Fin 3, swap false (T₅ (fun i => row (sampleRows .alternating [1,1,6,3,5] i) j)) = true) out
    · contradiction

private def forbid (b : V) : Rel 3 := fun x => x ≠ row b
private def pin (v : Bool) : Rel 1 := fun x => x 0 = v

private def unfoldedSymbol (i : Fin 5) : (r : Nat) × (Rel r × Rel r) :=
  match i.val with
  | 0 => ⟨3,cubeRel 41,forbid 1⟩
  | 1 => ⟨3,cubeRel 22,forbid 7⟩
  | 2 => ⟨3,cubeRel 232,forbid 0⟩
  | 3 => ⟨1,pin false,pin false⟩
  | _ => ⟨1,pin true,pin true⟩

abbrev unfoldedHardTemplate : Template where
  signature := ⟨5,fun i => (unfoldedSymbol i).1⟩
  strong := fun i => (unfoldedSymbol i).2.1
  weak := fun i => (unfoldedSymbol i).2.2
  promise := ⟨id,by
    intro i x hx
    rcases mixed_cases i with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact hx | (intro eq; change x = _ at eq; subst x; contradiction)⟩

theorem unfoldedHardTemplate_weak : Weak3CNF unfoldedHardTemplate := by
  have cnf (b : Bool) : ∃ cs : List (Clause 1), ∀ x, pin b x ↔ ∀ c ∈ cs, c.Holds x := by
    refine ⟨[.ternary (fun _ => 0) (fun _ => !b)],fun x => ?_⟩
    simp only [List.mem_singleton,forall_eq,Clause.Holds,pin]
    cases b <;> cases x 0 <;> decide
  intro i
  rcases mixed_cases i with rfl|rfl|rfl|rfl|rfl
  all_goals first | exact every_ternary_relation_cnf _ | exact cnf _

private theorem unfolded_diagonal {d} (hom : Hom unfoldedHardTemplate.strong unfoldedHardTemplate.weak d) :
    d = id := by
  funext b
  cases b
  · exact hom 3 (fun _ => false) rfl
  · exact hom 4 (fun _ => true) rfl

theorem unfoldedHardTemplate_no_constant : ¬ConstantBranch unfoldedHardTemplate := by
  rintro ⟨v,h⟩
  have e := unfolded_diagonal h
  have := congrFun e false
  have := congrFun e true
  cases v <;> contradiction

private def failingRows (w : Test) (i : Fin w.arity) : Tuple 3 :=
  let vs : List V := match w with
    | .meet => [3,3,5] | .join | .parity => [1,2,4] | .maj | .low => [0,3,5]
    | .high => [3,0,5] | .alternating => [3,5,6,7,7]
  row (vs[i.val]?.getD 0)

theorem unfoldedHardTemplate_no_tests : ¬FiniteTestBranch unfoldedHardTemplate (fun _ => True) := by
  rintro ⟨h,hom,w,_,pres⟩
  have diag0 := congrFun (unfolded_diagonal hom) false
  cases h
  · have reject (r : Nat) (b : V)
        (hp : Preserves (swap false ∘ w.op) (cubeRel r) (forbid b))
        (valid : ∀ i, r.testBit (code (failingRows w i)).val = true)
        (out : ∀ j, swap false (w.op (fun i => failingRows w i j)) = row b j) : False :=
      hp (failingRows w) valid (funext out)
    cases w with
    | meet => exact reject 41 1 (pres.2 0) (by decide) (by decide)
    | join => exact reject 22 7 (pres.2 1) (by decide) (by decide)
    | maj => exact reject 41 1 (pres.2 0) (by decide) (by decide)
    | parity => exact reject 22 7 (pres.2 1) (by decide) (by decide)
    | low => exact reject 41 1 (pres.2 0) (by decide) (by decide)
    | high => exact reject 41 1 (pres.2 0) (by decide) (by decide)
    | alternating => exact reject 232 0 (pres.2 2) (by decide) (by decide)
  · contradiction

private def net (z : Fin 8 → Int) := z 0 + z 1 + z 2 + z 3 + z 4 - z 5 - z 6 - z 7

private theorem fiveThree_sign (x : Tuple 8) :
    fiveThreeOp x = decide (0 < net (fun i => (x i).toNat)) := by
  unfold fiveThreeOp net
  dsimp only
  apply decide_eq_decide.mpr
  omega

private theorem net_interval (z : Fin 8 → Int) {lo hi : Int}
    (bounds : ∀ i, lo ≤ z i ∧ z i ≤ hi) :
    5*lo - 3*hi ≤ net z ∧ net z ≤ 5*hi - 3*lo := by
  have := bounds 0; have := bounds 1; have := bounds 2; have := bounds 3
  have := bounds 4; have := bounds 5; have := bounds 6; have := bounds 7
  unfold net
  omega

private theorem net_add (x y : Fin 8 → Int) :
    net (fun i => x i + y i) = net x + net y := by unfold net; dsimp only; omega

private theorem fiveThree_atom {r : Nat} {b : V}
    (atom : (r = 41 ∧ b = 1) ∨ (r = 22 ∧ b = 7) ∨ (r = 232 ∧ b = 0)) :
    Preserves fiveThreeOp (cubeRel r) (forbid b) := by
  intro rows legal bad
  let col (j : Fin 3) (i : Fin 8) : Int := (rows i j).toNat
  have bits (j : Fin 3) : decide (0 < net (col j)) = row b j :=
    (fiveThree_sign _).symm.trans (congrFun bad j)
  have rowInfo (Q : Tuple 3 → Prop) (check : ∀ v : V, r.testBit v.val → Q (row v))
      (i : Fin 8) : Q (rows i) := by
    simpa only [row_code] using check (code (rows i)) (legal i)
  rcases atom with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have law : col 0 = fun i => col 1 i + col 2 i := by
      funext i
      exact rowInfo (fun x => (x 0).toNat = ((x 1).toNat : Int) + (x 2).toNat) (by decide) i
    have e := net_add (col 1) (col 2)
    rw [←law] at e
    have p := of_decide_eq_true (bits 0)
    have q := of_decide_eq_false (bits 1)
    have t := of_decide_eq_false (bits 2)
    omega
  · have bound (i) : 1 ≤ col 0 i + col 1 i + col 2 i ∧ col 0 i + col 1 i + col 2 i ≤ 1 :=
      rowInfo (fun x => let s : Int := (x 0).toNat + ((x 1).toNat : Int) + (x 2).toNat
                        1 ≤ s ∧ s ≤ 1) (by decide) i
    have e := net_interval _ bound
    rw [net_add,net_add] at e
    have p := of_decide_eq_true (bits 0)
    have q := of_decide_eq_true (bits 1)
    have t := of_decide_eq_true (bits 2)
    omega
  · have bound (i) : 2 ≤ col 0 i + col 1 i + col 2 i ∧ col 0 i + col 1 i + col 2 i ≤ 3 :=
      rowInfo (fun x => let s : Int := (x 0).toNat + ((x 1).toNat : Int) + (x 2).toNat
                        2 ≤ s ∧ s ≤ 3) (by decide) i
    have e := net_interval _ bound
    rw [net_add,net_add] at e
    have p := of_decide_eq_false (bits 0)
    have q := of_decide_eq_false (bits 1)
    have t := of_decide_eq_false (bits 2)
    omega

theorem fiveThree_pol : Pol unfoldedHardTemplate 8 fiveThreeOp := by
  have pins (b : Bool) : Preserves fiveThreeOp (pin b) (pin b) := by
    intro rows hr
    change fiveThreeOp (fun i => rows i 0) = b
    rw [show (fun i => rows i 0) = (fun _ => b) from funext hr]
    cases b <;> decide
  refine ⟨by decide,fun i => ?_⟩
  rcases mixed_cases i with rfl|rfl|rfl|rfl|rfl
  · exact fiveThree_atom (Or.inl ⟨rfl,rfl⟩)
  · exact fiveThree_atom (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · exact fiveThree_atom (Or.inr (Or.inr ⟨rfl,rfl⟩))
  · exact pins false
  · exact pins true

end Paper1Lean
