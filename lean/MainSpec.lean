import Paper1Lean.FoldedOrientation
import Paper1Lean.Census

/-! The specification checks the arities, both certificate values, the exact mark bounds
and the quantifier order at the public interface. -/
open Paper1Lean

example (T : Template) (weak : Weak3CNF T) :
    (∃ b : Bool, Hom T.strong T.weak (fun _ => b)) ∨
    ((∃ h : Bool, Hom T.strong T.weak (swap h) ∧
      ∃ w : Test, OrientedPol T h w.arity w.op) ∧
      ∀ t, 0 < t → ∃ f : Op (t+1+t), Pol T _ f ∧ BlockSymmetric t f) ∨
    ((∀ n f, Pol T n f → HasCert f false 6 ∧ HasCert f true 6) ∧
      HasInjectiveChoice (Pol T) 11) := by
  rcases weak3cnf_combinatorial_dichotomy T weak with c|⟨⟨h,hom,w,_,hw⟩,blocks⟩|hard
  · exact Or.inl c
  · exact Or.inr (Or.inl ⟨⟨h,hom,w,hw⟩,blocks⟩)
  · exact Or.inr (Or.inr hard)

example (T : Template) (weak : Weak3CNF T) (fold : ∀ n f, Pol T n f → Folded f) :
    ConstantBranch T ∨
    ((∃ h : Bool, Hom T.strong T.weak (swap h) ∧ ∃ w : Test,
      (w = .maj ∨ w = .parity ∨ w = .alternating) ∧ OrientedPol T h w.arity w.op) ∧
      ∀ t, 0 < t → ∃ f : Op (t+1+t), Pol T _ f ∧ BlockSymmetric t f) ∨
    ((∀ n f, Pol T n f → HasCert f false 2 ∧ HasCert f true 2) ∧
      HasInjectiveChoice (Pol T) 2) :=
  folded_weak3cnf_combinatorial_dichotomy T weak fold

example {n} (f : Op n) (k : KLaws (Wins f)) (mask : Preserves f (cubeRel 106) positiveOR)
    (many : 7 ≤ (positives (Wins f)).length) :
    ∃ a b j, a ≠ b ∧ PairControls f a b j ∧ (∀ j', PairControls f a b j' → j' = j) ∧
      (∃ z az, z.length ≤ 4 ∧ Certifies f z az false) ∧
      (∃ o ao, o.length ≤ 3 ∧ Certifies f o ao true) :=
  large_nand_certificates k (nand_law_of_mask106 mask) many
