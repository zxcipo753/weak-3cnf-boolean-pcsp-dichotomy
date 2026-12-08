import Paper1Lean.Core
import Paper1Lean.Slices

namespace Paper1Lean
open BooleanPromise

abbrev SetN (n : Nat) := Region (Fin n)
noncomputable def assignment {n} (X : SetN n) : Tuple n := fun i => @decide (X i) (Classical.propDecidable _)
def support {n} (x : Tuple n) : SetN n := fun i => x i = true
def Wins {n} (f : Op n) (X : SetN n) := f (assignment X) = true

@[simp] theorem assignment_bit {n} (X : SetN n) (i : Fin n) : assignment X i = true ↔ X i := by
  classical
  simp [assignment]

@[simp] theorem assignment_support {n} (x : Tuple n) : assignment (support x) = x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [support]

theorem set_ext {ι : Type} {A B : Region ι} (h : ∀ i, A i ↔ B i) : A = B :=
  funext fun i => propext (h i)

def Inc {ι : Type} (A B : Region ι) := ∀ i, A i → B i

structure KLaws {n} (W : SetN n → Prop) : Prop where
  empty : ¬W emptyR
  full : W allR
  mergeLoss : ∀ X Y, Separate X Y → ¬W X → ¬W Y → ¬W (union X Y)
  partition : ∀ X Y, Separate X Y → W X → W Y → ¬W (compl (union X Y))

theorem KLaws.mergeWin {n W} (h : @KLaws n W) (X Y) (sep : Separate X Y)
    (wx : W X) (wy : W Y) : W (union X Y) := by
  apply Classical.byContradiction
  intro lose
  have other := h.partition X Y sep wx wy
  have no := h.mergeLoss (union X Y) (compl (union X Y)) (fun _ bad => bad.2 bad.1) lose other
  have he : union (union X Y) (compl (union X Y)) = allR := set_ext fun i => by
    classical
    exact iff_true_intro (Classical.em _)
  exact no (he ▸ h.full)

private theorem extend_region {n} (P : SetN n → Prop)
    (merge : ∀ X Y, Separate X Y → P X → P Y → P (union X Y))
    {A B : SetN n} (incl : Inc A B) (pa : P A)
    (extra : ∀ i, B i → ¬A i → P (single i)) : P B := by
  classical
  let grow := fun (l : List (Fin n)) => fun i => A i ∨ (B i ∧ i ∈ l)
  have step (l : List (Fin n)) : P (grow l) := by
    induction l with
    | nil => simpa [grow] using pa
    | cons j l ih =>
      by_cases hj : B j ∧ ¬ grow l j
      · have ps := extra j hj.1 (fun h => hj.2 (Or.inl h))
        have hd : Separate (grow l) (single j) := by
          rintro i ⟨hi,hij⟩
          change i = j at hij
          exact hj.2 (hij ▸ hi)
        have he : union (grow l) (single j) = grow (j::l) := set_ext fun i => by
          simp only [grow,union,single,List.mem_cons]; grind
        exact he ▸ merge _ _ hd ih ps
      · have he : grow (j::l) = grow l := set_ext fun i => by
          simp only [grow,List.mem_cons] at *; grind
        exact he ▸ ih
  have last : grow (List.finRange n) = B := set_ext fun i => by
    simp only [grow,List.mem_finRange,and_true]
    exact ⟨fun h => h.elim (incl i) id,Or.inr⟩
  exact last ▸ step (List.finRange n)

def Favorable {n} (W : SetN n → Prop) (X Y : SetN n) :=
  ∀ i, (W (single i) → X i → Y i) ∧ (¬W (single i) → Y i → X i)

theorem KLaws.monotone {n W} (h : @KLaws n W) {X Y : SetN n}
    (fav : Favorable W X Y) (win : W X) : W Y := by
  classical
  let mid := meet X Y
  have wm : W mid := by
    apply Classical.byContradiction
    intro lose
    apply (extend_region (fun s => ¬W s) h.mergeLoss (A := mid) (B := X)
      (fun _ h => h.1) lose ?_) win
    intro i hx hm hp
    exact hm ⟨hx,(fav i).1 hp hx⟩
  apply extend_region W h.mergeWin (A := mid) (B := Y) (fun _ h => h.2) wm
  intro i hy hm
  exact Classical.byContradiction fun hn => hm ⟨(fav i).2 hn hy,hy⟩

theorem KLaws.positive_win {n W} (h : @KLaws n W) {X : SetN n}
    (pos : ∀ i, X i → W (single i)) (nonemp : ∃ i, X i) : W X := by
  obtain ⟨j,hj⟩ := nonemp
  apply extend_region W h.mergeWin (A := single j) (B := X) _ (pos j hj)
  · exact fun i hi _ => pos i hi
  · rintro i (rfl : i = j)
    exact hj

noncomputable def positives {n} (W : SetN n → Prop) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun i => decide (W (single i))

@[simp] theorem mem_positives {n} (W : SetN n → Prop) (i) : i ∈ positives W ↔ W (single i) := by
  classical
  simp [positives,List.mem_finRange]

theorem positives_nodup {n} (W : SetN n → Prop) : (positives W).Nodup := by
  exact (List.nodup_finRange n).filter _

theorem KLaws.small_shared_certificates {n} {f : Op n} (h : KLaws (Wins f))
    {s} (small : (positives (Wins f)).length ≤ s) : SharedCerts f s := by
  let I := positives (Wins f)
  refine ⟨I,small,I,I,fun _ => false,fun _ => true,fun _ hi => hi,fun _ hi => hi,
          ⟨positives_nodup _,?_⟩,⟨positives_nodup _,?_⟩⟩
  · intro x hx
    cases he : f x with
    | false => rfl
    | true =>
      have win : Wins f (support x) := by simpa [Wins] using he
      exact (h.empty (h.monotone (X := support x) (Y := emptyR) (fun i => ⟨by
        intro wi hi
        have h0 := hx i ((mem_positives _ _).mpr wi)
        exact Bool.noConfusion (hi.symm.trans h0),fun _ hn => hn.elim⟩) win)).elim
  · intro x hx
    have win := h.monotone (X := allR) (Y := support x) (fun i => ⟨fun hi _ =>
      hx i ((mem_positives _ _).mpr hi),fun _ _ => True.intro⟩) h.full
    simpa [Wins] using win

theorem KLaws.small_certificates {n} {f : Op n} (h : KLaws (Wins f))
    {s} (small : (positives (Wins f)).length ≤ s) : TwoCerts f s :=
  (h.small_shared_certificates small).twoCerts

end Paper1Lean
