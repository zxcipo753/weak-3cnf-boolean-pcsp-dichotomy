import Paper1Lean.HardnessCerts

namespace Paper1Lean
open BooleanPromise

theorem folded_wins {n} {f : Op n} (hf : Folded f) (X : SetN n) :
    Wins f (compl X) ↔ ¬Wins f X := by
  have e : assignment (compl X) = fun i => !(assignment X i) := funext (assignment_compl X)
  simp [Wins,e,hf _]

private theorem folded_small_mask {n} {f : Op n} (h : KLaws (Wins f)) (hf : Folded f)
    {r} (small : SmallMask r) (pres : Preserves f (cubeRel r) positiveOR) :
    (positives (Wins f)).length ≤ 2 := by
  classical
  apply Classical.byContradiction
  intro many
  let I := positives (Wins f)
  let u := fun i : Fin 3 => I[i.val]'(by dsimp [I]; omega)
  have w (i) : Wins f (single (u i)) := (mem_positives _ _).mp (List.getElem_mem _)
  have inj (i j) : u i = u j ↔ i = j := (List.Nodup.getElem_inj (positives_nodup _)).trans Fin.ext_iff.symm
  have disj (i j : Fin 3) (ne : i ≠ j) : Separate (single (u i)) (single (u j)) :=
    fun _ h => ne ((inj _ _).mp (h.1.symm.trans h.2))
  have no (X) (win : Wins f X) : ¬Wins f (compl X) := fun wc => (folded_wins hf X).mp wc win
  exact three_losses r small pres (disj 0 1 (by decide)) (disj 1 2 (by decide)) (disj 0 2 (by decide))
    h.empty (no _ (w 0)) (no _ (w 1)) (no _ (w 2))
    (no _ (h.mergeWin _ _ (disj 0 1 (by decide)) (w 0) (w 1)))

private theorem winning_single {n W} (h : @KLaws n W) : ∃ i, W (single i) := by
  apply Classical.byContradiction
  intro no
  have fav : Favorable W allR emptyR := fun i => ⟨fun hp => (no ⟨i,hp⟩).elim,fun _ _ => True.intro⟩
  exact h.empty (h.monotone fav h.full)

private theorem folded_nand_join {n} {f : Op n} (hf : Folded f) (nand : NandLaw (Wins f))
    (X Y : SetN n) (hx : Wins f X) (hy : Wins f Y) : Wins f (union X Y) := by
  have hn := nand (compl X) (compl Y)
  have e : compl (meet (compl X) (compl Y)) = union X Y := set_ext fun i => by
    classical
    simp only [compl,meet,union]; grind
  rw [e,folded_wins hf,folded_wins hf] at hn
  grind

private theorem finite_cover_wins {n} {W : SetN n → Prop} {E : SetN n}
    (join : ∀ X Y, W X → W Y → W (union X Y)) (seed : ∃ X, Inc X E ∧ W X)
    (cover : ∀ i, E i → ∃ X, Inc X E ∧ W X ∧ X i) : W E := by
  classical
  have assemble (l : List (Fin n)) : ∃ X, Inc X E ∧ W X ∧ (∀ i ∈ l, E i → X i) := by
    induction l with
    | nil =>
      obtain ⟨X,sub,w⟩ := seed
      exact ⟨X,sub,w,by simp⟩
    | cons i l ih =>
      obtain ⟨X,sub,wx,inc⟩ := ih
      by_cases ei : E i
      · obtain ⟨Y,subY,wy,yi⟩ := cover i ei
        refine ⟨union X Y,fun j h => h.elim (sub j) (subY j),join X Y wx wy,?_⟩
        intro j hj ej
        rcases List.mem_cons.mp hj with rfl|hj
        · exact Or.inr yi
        · exact Or.inl (inc _ hj ej)
      · exact ⟨X,sub,wx,fun j hj ej => by
          rcases List.mem_cons.mp hj with rfl|hj
          · contradiction
          · exact inc _ hj ej⟩
  obtain ⟨X,sub,w,inc⟩ := assemble (List.finRange n)
  have eq : X = E := set_ext fun i => ⟨sub i,inc i (List.mem_finRange i)⟩
  exact eq ▸ w

theorem folded_nand_certificate {n} {f : Op n} (h : KLaws (Wins f)) (hf : Folded f)
    (nand : NandLaw (Wins f)) : HasCert f false 2 := by
  classical
  obtain ⟨i,wi⟩ := winning_single h
  let E := compl (single i)
  have lose : ¬Wins f E := fun we => (folded_wins hf _).mp we wi
  by_cases seed : ∃ X, Inc X E ∧ Wins f X
  · have omitted : ∃ j, E j ∧ ∀ X, Inc X E → Wins f X → ¬X j := by
      apply Classical.byContradiction
      intro no
      apply lose
      apply finite_cover_wins (folded_nand_join hf nand) seed
      intro j ej
      exact Classical.byContradiction fun hn => no ⟨j,ej,fun X sub w hj => hn ⟨X,sub,w,hj⟩⟩
    obtain ⟨j,hj,missing⟩ := omitted
    change j ≠ i at hj
    let a : Tuple n := fun k => decide (k = j)
    refine ⟨[i,j],a,by simp,⟨by simp [Ne.symm hj],?_⟩⟩
    intro x hx
    have xi : x i = false := by simpa [a,Ne.symm hj] using hx i (by simp)
    have xj : x j = true := by simpa [a] using hx j (by simp)
    apply Bool.eq_false_iff.mpr
    intro win
    apply missing (support x) _ (by simpa [Wins] using win) xj
    intro k hk (eq : k = i)
    subst k
    simp [support,xi] at hk
  · refine ⟨[i],fun _ => false,by simp,⟨by simp,?_⟩⟩
    intro x hx
    have xi := hx i (by simp)
    apply Bool.eq_false_iff.mpr
    intro win
    apply seed
    refine ⟨support x,?_,by simpa [Wins] using win⟩
    intro k hk (eq : k = i)
    subst k
    simp [support,xi] at hk

theorem folded_five_masks_certificates {n} {f : Op n} (h : KLaws (Wins f)) (hf : Folded f)
    {r} (mask : SmallMask r ∨ r = 106) (pres : Preserves f (cubeRel r) positiveOR) :
    TwoCerts f 2 := by
  rcases mask with small|rfl
  · exact h.small_certificates (folded_small_mask h hf small pres)
  · obtain ⟨S,a,size,z⟩ := folded_nand_certificate h hf (nand_law_of_mask106 pres)
    exact ⟨⟨S,a,size,z⟩,⟨S,_,size,folded_opposite_certificate hf z⟩⟩

end Paper1Lean
