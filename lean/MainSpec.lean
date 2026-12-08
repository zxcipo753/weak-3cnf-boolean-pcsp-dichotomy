import Paper1Lean.FoldedOrientation
import Paper1Lean.Census

/-! The specification checks the arities, both certificate values, the exact mark bounds
and the quantifier order at the public interface. -/
open Paper1Lean
open BooleanPromise (single)

example (T : Template) (weak : Weak3CNF T) :
    (∃ b : Bool, Hom T.strong T.weak (fun _ => b)) ∨
    ((∃ h : Bool, Hom T.strong T.weak (swap h) ∧
      ∃ w : Test, OrientedPol T h w.arity w.op) ∧
      ∀ t, 0 < t → ∃ f : Op (t+1+t), Pol T _ f ∧ BlockSymmetric t f) ∨
    ((∀ n f, Pol T n f → HasCert f false 5 ∧ HasCert f true 5) ∧
      HasInjectiveChoice (Pol T) 5) := by
  rcases weak3cnf_combinatorial_dichotomy T weak with c|⟨⟨h,hom,w,_,hw⟩,blocks⟩|hard
  · exact Or.inl c
  · exact Or.inr (Or.inl ⟨⟨h,hom,w,hw⟩,blocks⟩)
  · exact Or.inr (Or.inr hard)

example {T : Template} (weak : Weak3CNF T) (noC : ¬ConstantBranch T)
    (noW : ¬FiniteTestBranch T (fun _ => True)) {n} {f : Op n} (hf : Pol T n f) :
    SharedCerts f 5 :=
  (negative_certificate weak noC noW hf).1

example (T : Template) (weak : Weak3CNF T) (fold : ∀ n f, Pol T n f → Folded f) :
    ConstantBranch T ∨
    ((∃ h : Bool, Hom T.strong T.weak (swap h) ∧ ∃ w : Test,
      (w = .maj ∨ w = .parity ∨ w = .alternating) ∧ OrientedPol T h w.arity w.op) ∧
      ∀ t, 0 < t → ∃ f : Op (t+1+t), Pol T _ f ∧ BlockSymmetric t f) ∨
    ((∀ n f, Pol T n f → HasCert f false 2 ∧ HasCert f true 2) ∧
      HasInjectiveChoice (Pol T) 2) :=
  folded_weak3cnf_combinatorial_dichotomy T weak fold

example {n} (f : Op n) (k : KLaws (Wins f)) (mask : Preserves f (cubeRel 106) positiveOR)
    (many : 6 ≤ (positives (Wins f)).length) :
    ∃ a b j, a ≠ b ∧ Wins f (single a) ∧ Wins f (single b) ∧
      PairControls f a b j ∧ (∀ j', PairControls f a b j' → j' = j) ∧
      ∃ M : List (Fin n), M.length ≤ 4 ∧ Certifies f M (fun i => decide (i = j)) false ∧
        ∃ B b, B.length ≤ 3 ∧ (∀ i ∈ B, i ∈ M) ∧ Certifies f B b true :=
  large_nand_certificates k (nand_law_of_mask106 mask) many

namespace Paper1Lean

/-- A test-negative weak-width-three template realizes both certificate minima. -/
theorem fiveThree_sharpness :
    Weak3CNF unfoldedHardTemplate ∧ ¬ConstantBranch unfoldedHardTemplate ∧
    ¬FiniteTestBranch unfoldedHardTemplate (fun _ => True) ∧
    Pol unfoldedHardTemplate 8 fiveThreeOp ∧
    (¬HasCert fiveThreeOp false 4 ∧ HasCert fiveThreeOp false 5) ∧
    (¬HasCert fiveThreeOp true 3 ∧ HasCert fiveThreeOp true 4) ∧
    (∀ M : List (Fin 8),
      (∃ A a, (∀ i ∈ A, i ∈ M) ∧ Certifies fiveThreeOp A a false) →
      (∃ B b, (∀ i ∈ B, i ∈ M) ∧ Certifies fiveThreeOp B b true) → 5 ≤ M.length) :=
  ⟨unfoldedHardTemplate_weak,unfoldedHardTemplate_no_constant,unfoldedHardTemplate_no_tests,
   fiveThree_pol,⟨fiveThree_no_zero_four,fiveThree_zero_five⟩,
   ⟨fiveThree_no_one_three,fiveThree_one_four⟩,fiveThree_shared_lower⟩

end Paper1Lean
