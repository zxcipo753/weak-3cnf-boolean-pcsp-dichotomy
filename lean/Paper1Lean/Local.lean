import Paper1Lean.Folded

namespace Paper1Lean
open Cube

def Avoid (b : Tuple 3) : Rel 3 := fun x => x ≠ b

theorem literals_iff_avoid (b y : Tuple 3) :
    (∃ j, (y j ^^ b j) = true) ↔ Avoid b y := by
  classical
  constructor
  · rintro ⟨j,hj⟩ rfl
    simp at hj
  · intro h
    apply Classical.byContradiction
    intro hn
    simp at hn
    exact h (funext hn)

def Common (P : (n : Nat) → Op n → Prop) (R S : Rel 3) :=
  ∀ n f, P n f → Preserves f R S

theorem failure_clause {T h n} {f : Op n} (cnf : Weak3CNF T)
    (survives : Hom T.strong T.weak (swap h)) (hn : 0 < n) (absent : ¬OrientedPol T h n f) :
    ∃ (R : Rel 3) (b : Tuple 3), (∀ x, R x → Avoid b x) ∧
      Common (OrientedPol T h) R (Avoid b) ∧ ¬Preserves f R (Avoid b) := by
  classical
  apply Classical.byContradiction
  intro no
  apply absent
  refine ⟨hn,fun i => ?_⟩
  obtain ⟨cs,csSpec⟩ := cnf i
  let d := cs.map (Clause.orient h)
  have spec x : T.weak i (swap h ∘ x) ↔ ∀ c ∈ d, c.Holds x := by
    simp [d,csSpec,holds_orient]
  apply (preserves_weak3cnf_iff _ _ _ d spec).mpr
  intro c hc
  have common {m} {g : Op m} (hg : OrientedPol T h m g) := (preserves_weak3cnf_iff g _ _ d spec).mp (hg.2 i) c hc
  cases c with
  | empty =>
    intro rows hr
    exact (spec _).mp (survives i _ (hr ⟨0,hn⟩)) .empty hc
  | ternary p b =>
    let R := project (T.strong i) p
    have eq : (fun y : Tuple 3 => ∃ j, (y j ^^ b j) = true) = Avoid b :=
      funext fun y => propext (literals_iff_avoid b y)
    have inc (y) (hy : R y) : Avoid b y := by
      obtain ⟨x,hx,rfl⟩ := hy
      exact (literals_iff_avoid _ _).mp ((spec _).mp (survives i x hx) (.ternary p b) hc)
    have com : Common (OrientedPol T h) R (Avoid b) := by
      intro m g hg
      rw [←eq]
      exact common hg
    change Preserves f R (fun y => ∃ j, (y j ^^ b j) = true)
    rw [eq]
    exact Classical.byContradiction fun bad => no ⟨R,b,inc,com,bad⟩

def dualOp {n} (f : Op n) : Op n := fun x => !(f (fun i => !(x i)))

theorem dual_minor {n m} (f : Op n) (π : Fin n → Fin m) :
    minor (dualOp f) π = dualOp (minor f π) := rfl

theorem dual_involution {n} (f : Op n) : dualOp (dualOp f) = f := by
  funext x
  simp [dualOp]

theorem dual_fold {n} {f : Op n} (h : Folded f) : dualOp f = f := by
  funext x
  change (!(f (fun i => !(x i)))) = f x
  rw [h x,Bool.not_not]

theorem oriented_minor {T h n m} {f : Op n} (hf : OrientedPol T h n f) (hm : 0 < m)
    (π : Fin n → Fin m) : OrientedPol T h m (minor f π) :=
  ⟨hm,fun i => preserves_minor (hf.2 i) π⟩

theorem cert_swap {n} {f : Op n} {a v S} (h : Bool) (c : Certifies f S a v) :
    Certifies (swap h ∘ f) S a (swap h v) :=
  ⟨c.1,fun x hx => congrArg (swap h) (c.2 x hx)⟩

theorem cert_dual {n} {f : Op n} {a v S} (c : Certifies f S a v) :
    Certifies (dualOp f) S (fun i => !(a i)) (!v) := by
  refine ⟨c.1,fun x hx => congrArg Bool.not (c.2 _ ?_)⟩
  intro i hi
  simp [hx i hi]

theorem twoCerts_dual {n} {f : Op n} {s} (h : TwoCerts (dualOp f) s) : TwoCerts f s := by
  have back (v : Bool) (h : HasCert (dualOp f) v s) : HasCert f (!v) s := by
    obtain ⟨S,a,l,c⟩ := h
    exact ⟨S,_,l,dual_involution f ▸ cert_dual c⟩
  exact ⟨back true h.2,back false h.1⟩

theorem twoCerts_swap {n} {f : Op n} {s} (b : Bool) (h : TwoCerts (swap b ∘ f) s) :
    TwoCerts f s := by
  have eq : swap b ∘ (swap b ∘ f) = f := funext fun x => swap_involution b (f x)
  have back (v : Bool) (hv : HasCert (swap b ∘ f) v s) : HasCert f (swap b v) s := by
    obtain ⟨S,a,l,c⟩ := hv
    exact ⟨S,a,l,eq ▸ cert_swap b c⟩
  cases b
  · exact ⟨back false h.1,back true h.2⟩
  · exact ⟨back true h.2,back false h.1⟩

theorem sharedCerts_dual {n} {f : Op n} {s} (h : SharedCerts (dualOp f) s) :
    SharedCerts f s := by
  obtain ⟨M,hm,A,B,a,b,hA,hB,cA,cB⟩ := h
  exact ⟨M,hm,B,A,_,_,hB,hA,dual_involution f ▸ cert_dual cB,dual_involution f ▸ cert_dual cA⟩

theorem sharedCerts_swap {n} {f : Op n} {s} (b : Bool) (h : SharedCerts (swap b ∘ f) s) :
    SharedCerts f s := by
  obtain ⟨M,hm,A,B,x,y,hA,hB,cA,cB⟩ := h
  have eq : swap b ∘ (swap b ∘ f) = f := funext fun t => swap_involution b (f t)
  cases b
  · exact ⟨M,hm,A,B,x,y,hA,hB,eq ▸ cert_swap false cA,eq ▸ cert_swap false cB⟩
  · exact ⟨M,hm,B,A,y,x,hB,hA,eq ▸ cert_swap true cB,eq ▸ cert_swap true cA⟩

end Paper1Lean
