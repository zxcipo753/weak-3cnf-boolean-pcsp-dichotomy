import Paper1Lean.SharpnessTemplate

namespace Paper1Lean

private def neq3 : Rel 3 := fun x => x 0 ≠ x 1
private def extendedSig (T : Template) : Signature :=
  ⟨T.signature.size+1,Fin.cases 3 T.signature.arity⟩

private def extendSide {T : Template} (A : Structure T.signature) : Structure (extendedSig T) :=
  Fin.cases (motive := fun i => Rel ((extendedSig T).arity i)) neq3 A

private theorem swap_ne (h x y : Bool) : swap h x ≠ swap h y ↔ x ≠ y := by
  cases h <;> cases x <;> cases y <;> decide

private def addDisequality (T : Template) (h : Bool) (hom : Hom T.strong T.weak (swap h)) : Template where
  signature := extendedSig T
  strong := extendSide T.strong
  weak := extendSide T.weak
  promise := ⟨swap h,by
    intro i
    refine Fin.cases ?_ (fun j => hom j) i
    exact fun x hx => (swap_ne h _ _).mpr hx⟩

private theorem preserves_neq_iff {n} (f : Op n) (h : Bool) :
    Preserves f neq3 (fun x => neq3 (swap h ∘ x)) ↔ Folded f := by
  constructor
  · intro hp x
    let rows (i : Fin n) := triple (x i) (!(x i)) false
    have hr (i) : neq3 (rows i) := by change x i ≠ !(x i); cases x i <;> decide
    have ne := (swap_ne h _ _).mp (hp rows hr)
    change f x ≠ f (fun i => !(x i)) at ne
    cases a : f x <;> cases b : f (fun i => !(x i)) <;> simp_all
  · intro fold rows hr
    have eq : (fun i => rows i 1) = fun i => !(rows i 0) := by
      funext i
      have ne := hr i
      unfold neq3 at ne
      cases a : rows i 0 <;> cases b : rows i 1 <;> simp_all
    apply (swap_ne h _ _).mpr
    change f (fun i => rows i 0) ≠ f (fun i => rows i 1)
    rw [eq,fold]; simp

private theorem extended_pol {T h hom n} {f : Op n} :
    OrientedPol (addDisequality T h hom) h n f ↔ Folded f ∧ OrientedPol T h n f := by
  constructor
  · intro hg
    exact ⟨(preserves_neq_iff f h).mp (hg.2 (0 : Fin (T.signature.size+1))),hg.1,fun i => hg.2 i.succ⟩
  · rintro ⟨fold,hg⟩
    exact ⟨hg.1,fun i => Fin.cases ((preserves_neq_iff f h).mpr fold) (fun j => hg.2 j) i⟩

/-- The three folded tests suffice even when only the operation being examined is folded. -/
theorem folded_orientation_certificates {T : Template} (cnf : Weak3CNF T) {h n} {f : Op n}
    (hom : Hom T.strong T.weak (swap h))
    (absent : ∀ w : Test, FoldedTest w → ¬OrientedPol T h w.arity w.op)
    (oriented : OrientedPol T h n f) (idem : Idempotent f) (fold : Folded f) : TwoCerts f 2 := by
  let U := addDisequality T h hom
  have weak : Weak3CNF U := fun i => Fin.cases (motive := fun i =>
    ∃ cs : List (Clause (U.signature.arity i)), ∀ x, U.weak i x ↔ ∀ c ∈ cs, c.Holds x)
    (every_ternary_relation_cnf neq3) cnf i
  have mapU : Hom U.strong U.weak (swap h) := by
    intro i
    exact Fin.cases (fun _ hx => (swap_ne h _ _).mpr hx) (fun j => hom j) i
  have no (w : Test) (hw : OrientedPol U h w.arity w.op) : False := by
    obtain ⟨fw,sw⟩ := extended_pol.mp hw
    exact absent w (only_folded_tests w fw) sw
  exact (orientation_certificates weak mapU no (extended_pol.mpr ⟨fold,oriented⟩) idem).2 fold

end Paper1Lean
