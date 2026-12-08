import Paper1Lean.Nand
import Paper1Lean.Sharpness

namespace Paper1Lean
open BooleanPromise Cube

def triple {α : Type} (a b c : α) (i : Fin 3) : α :=
  match i.val with | 0 => a | 1 => b | _ => c

theorem three_positions (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by decide +revert

theorem unsigned_clause {n r} {f : Op n} (pres : Preserves f (cubeRel r) positiveOR)
    {X Y Z : SetN n} (valid : ∀ i, cubeRel r (triple (assignment X i) (assignment Y i) (assignment Z i))) :
    Wins f X ∨ Wins f Y ∨ Wins f Z := by
  obtain ⟨j,hj⟩ := pres _ valid
  rcases three_positions j with rfl|rfl|rfl
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

@[simp] theorem assignment_compl {n} (X : SetN n) (i) : assignment (compl X) i = !(assignment X i) := by
  apply Bool.eq_iff_iff.mpr
  simp [compl,←Bool.not_eq_true]

@[simp] theorem assignment_union {n} (X Y : SetN n) (i) :
    assignment (union X Y) i = (assignment X i || assignment Y i) := by
  apply Bool.eq_iff_iff.mpr
  simp [union]

@[simp] theorem assignment_meet {n} (X Y : SetN n) (i) :
    assignment (meet X Y) i = (assignment X i && assignment Y i) := by
  apply Bool.eq_iff_iff.mpr
  simp [meet]

@[simp] theorem assignment_empty {n} (i : Fin n) : assignment emptyR i = false := by
  exact Bool.eq_false_iff.mpr (fun e => (assignment_bit _ _).mp e)

/-- For NAND, the high two bits of the input vertex are the arguments and the low bit
is their NAND. The disjunction of output bits is invariant under reversal. -/
theorem nand_law_of_mask106 {n} {f : Op n} (pres : Preserves f (cubeRel 106) positiveOR) :
    NandLaw (Wins f) := by
  intro X Y
  have hw : Wins f (compl (meet X Y)) ∨ Wins f Y ∨ Wins f X := by
    apply unsigned_clause pres
    intro i
    simp only [assignment_compl,assignment_meet]
    exact (by unfold cubeRel; decide : ∀ a b : Bool, cubeRel 106 (triple (!(a && b)) b a)) _ _
  grind

def SmallMask (r : Nat) := r = 14 ∨ r = 134 ∨ r = 152 ∨ r = 232

private theorem disjoint_bits {n} {A B : SetN n} (h : Separate A B) (i) :
    (assignment A i && assignment B i) = false := by
  cases e : assignment A i <;> cases g : assignment B i <;> try rfl
  exact (h i ⟨(assignment_bit _ _).mp e,(assignment_bit _ _).mp g⟩).elim

theorem three_losses {n} {f : Op n} {A B C : SetN n} (r : Nat)
    (small : SmallMask r) (pres : Preserves f (cubeRel r) positiveOR)
    (ab : Separate A B) (bc : Separate B C) (ac : Separate A C)
    (empty : ¬Wins f emptyR) (la : ¬Wins f (compl A)) (lb : ¬Wins f (compl B))
    (lc : ¬Wins f (compl C)) (lab : ¬Wins f (compl (union A B))) : False := by
  rcases small with rfl|rfl|rfl|rfl
  · apply (unsigned_clause pres (X := compl A) (Y := compl B) (Z := emptyR) ?_).elim la (Or.elim · lb empty)
    intro i
    simp only [assignment_compl,assignment_empty]
    exact (by unfold cubeRel; decide : ∀ a b : Bool, (a && b) = false → cubeRel 14 (triple (!a) (!b) false)) _ _ (disjoint_bits ab i)
  · apply (unsigned_clause pres (X := compl A) (Y := compl B) (Z := compl (union A B)) ?_).elim la (Or.elim · lb lab)
    intro i
    simp only [assignment_compl,assignment_union]
    exact (by unfold cubeRel; decide : ∀ a b : Bool, (a && b) = false → cubeRel 134 (triple (!a) (!b) (!(a || b)))) _ _ (disjoint_bits ab i)
  · apply (unsigned_clause pres (X := compl A) (Y := compl A) (Z := compl B) ?_).elim la (Or.elim · la lb)
    intro i
    simp only [assignment_compl]
    exact (by unfold cubeRel; decide : ∀ a b : Bool, (a && b) = false → cubeRel 152 (triple (!a) (!a) (!b))) _ _ (disjoint_bits ab i)
  · apply (unsigned_clause pres (X := compl A) (Y := compl B) (Z := compl C) ?_).elim la (Or.elim · lb lc)
    intro i
    simp only [assignment_compl]
    exact (by unfold cubeRel; decide : ∀ a b c : Bool, (a && b) = false → (b && c) = false → (a && c) = false →
      cubeRel 232 (triple (!a) (!b) (!c))) _ _ _ (disjoint_bits ab i) (disjoint_bits bc i) (disjoint_bits ac i)

private theorem two_positive_complement {n W} (h : @KLaws n W) (A : SetN n)
    (pos : ∀ i, A i → W (single i)) {a b} (ha : A a) (hb : A b) (ne : b ≠ a) :
    ¬W (compl A) := by
  let B := fun i => A i ∧ i ≠ a
  have wb := h.positive_win (X := B) (fun i hi => pos i hi.1) ⟨b,hb,ne⟩
  have hd : Separate (single a) B := fun i hi => hi.2.2 hi.1
  have ww := h.partition _ B hd (pos a ha) wb
  have e : union (single a) B = A := set_ext fun i => by
    simp only [union,single,B]; grind
  rwa [e] at ww

theorem small_masks_bound {n} {f : Op n} (h : KLaws (Wins f))
    {r} (small : SmallMask r) (pres : Preserves f (cubeRel r) positiveOR) :
    (positives (Wins f)).length ≤ 5 := by
  classical
  apply Classical.byContradiction
  intro many
  let I := positives (Wins f)
  let u := fun j : Fin 6 => I[j.val]'(by dsimp [I]; omega)
  have pos (k) : Wins f (single (u k)) := (mem_positives _ _).mp (List.getElem_mem _)
  have inj (i j) : u i = u j ↔ i = j := (List.Nodup.getElem_inj (positives_nodup _)).trans Fin.ext_iff.symm
  let pair := fun a b : Fin 6 => union (single (u a)) (single (u b))
  have good (a b i) (hi : pair a b i) : Wins f (single i) := by
    rcases hi with (rfl : i = u a)|(rfl : i = u b) <;> exact pos _
  have lose (a b) (ne : b ≠ a) : ¬ Wins f (compl (pair a b)) :=
    two_positive_complement h _ (good a b) (Or.inl rfl) (Or.inr rfl) (fun e => ne ((inj b a).mp e))
  have disj (a b c d : Fin 6) (diff : (a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d)) : Separate (pair a b) (pair c d) := by
    rintro i ⟨(rfl : i = u a)|(rfl : i = u b),hx⟩ <;> simp [pair,union,single,inj,diff] at hx
  apply three_losses r small pres (A := pair 0 1) (B := pair 2 3) (C := pair 4 5)
    (disj _ _ _ _ (by decide)) (disj _ _ _ _ (by decide)) (disj _ _ _ _ (by decide))
    h.empty (lose _ _ (by decide)) (lose _ _ (by decide)) (lose _ _ (by decide))
  exact two_positive_complement h _ (fun i hi => hi.elim (good 0 1 i) (good 2 3 i))
    (Or.inl (Or.inl rfl)) (Or.inr (Or.inl rfl)) (fun e => (by decide : (2 : Fin 6) ≠ 0) ((inj _ _).mp e))

theorem hasCert_weaken {n} {f : Op n} {v a b} (h : HasCert f v a) (le : a ≤ b) : HasCert f v b := by
  obtain ⟨S,x,l,cert⟩ := h
  exact ⟨S,x,Nat.le_trans l le,cert⟩

theorem five_masks_certificates {n} {f : Op n} (h : KLaws (Wins f)) {r}
    (mask : SmallMask r ∨ r = 106) (pres : Preserves f (cubeRel r) positiveOR) :
    SharedCerts f 5 := by
  rcases mask with small|rfl
  · exact h.small_shared_certificates (small_masks_bound h small pres)
  · by_cases few : (positives (Wins f)).length ≤ 5
    · exact h.small_shared_certificates few
    · obtain ⟨_,_,_,_,_,_,_,_,M,hm,cz,B,b,_,sub,co⟩ :=
        large_nand_certificates h (nand_law_of_mask106 pres) (by omega)
      exact ⟨M,by omega,M,B,_,b,fun _ hi => hi,sub,cz,co⟩

end Paper1Lean
