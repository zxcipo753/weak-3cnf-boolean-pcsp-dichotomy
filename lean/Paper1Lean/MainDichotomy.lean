import Paper1Lean.KCover
import Paper1Lean.Obstructions

namespace Paper1Lean

def ConstantBranch (T : Template) := ∃ b : Bool, Hom T.strong T.weak (fun _ => b)

def FiniteTestBranch (T : Template) (allowed : Test → Prop) :=
  ∃ h : Bool, Hom T.strong T.weak (swap h) ∧
    ∃ w : Test, allowed w ∧ OrientedPol T h w.arity w.op

def FoldedTemplate (T : Template) := ∀ n f, Pol T n f → Folded f

def FoldedTest (w : Test) := w = .maj ∨ w = .parity ∨ w = .alternating

private theorem folded_swap {n} (h : Bool) {f : Op n} (fold : Folded f) : Folded (swap h ∘ f) := by
  intro x
  change swap h (f (fun i => !(x i))) = !(swap h (f x))
  rw [fold]
  cases h <;> cases f x <;> rfl

theorem only_folded_tests (w : Test) (hf : Folded w.op) : FoldedTest w := by
  cases w with
  | maj => exact Or.inl rfl
  | parity => exact Or.inr (Or.inl rfl)
  | alternating => exact Or.inr (Or.inr rfl)
  | meet | join | low | high =>
    have e := hf (Cube.row 1)
    contradiction

private theorem original_folded {T} (fold : FoldedTemplate T) {h w}
    (hw : OrientedPol T h w.arity w.op) : FoldedTest w := by
  have hf := folded_swap h (fold _ _ (orientation_transport.mp hw))
  have eq : swap h ∘ (swap h ∘ w.op) = w.op := funext fun x => swap_involution h _
  rw [eq] at hf
  exact only_folded_tests w hf

private theorem positive_blocks {T} {allowed} (cnf : Weak3CNF T) (yes : FiniteTestBranch T allowed) :
    HasBlocks T := by
  obtain ⟨_,_,w,_,hw⟩ := yes
  exact oriented_test_gives_blocks cnf w hw

theorem orientation_certificates {T : Template} (cnf : Weak3CNF T) {h n} {f : Op n}
    (hom : Hom T.strong T.weak (swap h)) (absent : ∀ w : Test, ¬OrientedPol T h w.arity w.op)
    (oriented : OrientedPol T h n f) (idem : Idempotent f) :
    SharedCerts f 5 ∧ (Folded f → TwoCerts f 2) := by
  obtain ⟨R,b,inc,common,fails⟩ := failure_clause cnf hom (by decide : 0 < 5) (absent .alternating)
  have pattern := failed_five_gives_pattern inc fails
  have pres := common n f oriented
  rcases residual_K_or_dual cnf hom absent oriented idem with law|law
  · obtain ⟨r,base,positive⟩ := restrict_to_pattern pattern (normalize_preservation law pres)
    exact ⟨five_masks_certificates law base positive,fun fold =>
      folded_five_masks_certificates law fold base positive⟩
  · have signed := normalize_preservation law (dual_preservation pres)
    rw [dual_normalized] at signed
    obtain ⟨r,base,positive⟩ := restrict_to_pattern pattern signed
    refine ⟨sharedCerts_dual (five_masks_certificates law base positive),fun fold => ?_⟩
    have fd : Folded (dualOp f) := by rw [dual_fold fold]; exact fold
    exact twoCerts_dual (folded_five_masks_certificates law fd base positive)

/-- Restore the diagonal after proving the certificate bounds for an idempotent operation
or its simultaneous input/output complement. -/
theorem negative_certificate {T : Template} (cnf : Weak3CNF T) (noC : ¬ConstantBranch T)
    (noW : ¬FiniteTestBranch T (fun _ => True)) {n} {f : Op n} (hf : Pol T n f) :
    SharedCerts f 5 ∧ (Folded f → TwoCerts f 2) := by
  obtain ⟨h,hom,oriented,idem⟩ := normalize_pol hf (fun b hb => noC ⟨b,hb⟩)
  have absent (w : Test) : ¬OrientedPol T h w.arity w.op := fun hw => noW ⟨h,hom,w,True.intro,hw⟩
  have both := orientation_certificates cnf hom absent oriented idem
  exact ⟨sharedCerts_swap h both.1,fun fold => twoCerts_swap h (both.2 (folded_swap h fold))⟩

theorem weak3cnf_combinatorial_dichotomy (T : Template) (cnf : Weak3CNF T) :
    ConstantBranch T ∨
    (FiniteTestBranch T (fun _ => True) ∧ HasBlocks T) ∨
    ((∀ n f, Pol T n f → HasCert f false 5 ∧ HasCert f true 5) ∧
      HasInjectiveChoice (Pol T) 5) := by
  classical
  by_cases constant : ConstantBranch T
  · exact Or.inl constant
  by_cases yes : FiniteTestBranch T (fun _ => True)
  · exact Or.inr (Or.inl ⟨yes,positive_blocks cnf yes⟩)
  have hard n f (hf : Pol T n f) := (negative_certificate cnf constant yes hf).1
  exact Or.inr (Or.inr ⟨fun n f hf => (hard n f hf).twoCerts,marks_suffice hard⟩)

theorem folded_weak3cnf_combinatorial_dichotomy (T : Template) (cnf : Weak3CNF T)
    (fold : FoldedTemplate T) :
    ConstantBranch T ∨
    (FiniteTestBranch T FoldedTest ∧ HasBlocks T) ∨
    ((∀ n f, Pol T n f → HasCert f false 2 ∧ HasCert f true 2) ∧
      HasInjectiveChoice (Pol T) 2) := by
  classical
  by_cases constant : ConstantBranch T
  · exact Or.inl constant
  by_cases yes : FiniteTestBranch T FoldedTest
  · exact Or.inr (Or.inl ⟨yes,positive_blocks cnf yes⟩)
  have noW : ¬FiniteTestBranch T (fun _ => True) := by
    rintro ⟨h,hom,w,_,hw⟩
    exact yes ⟨h,hom,w,original_folded fold hw,hw⟩
  have hard n f (hf : Pol T n f) := (negative_certificate cnf constant noW hf).2 (fold n f hf)
  exact Or.inr (Or.inr ⟨hard,folded_cert_gives_injective_choice (fun n f hf => ⟨fold n f hf,(hard n f hf).1⟩)⟩)

end Paper1Lean
