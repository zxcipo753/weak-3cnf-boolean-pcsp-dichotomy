import Paper1Lean.Core

namespace Paper1Lean

def project {r k} (R : Rel r) (p : Fin k → Fin r) : Rel k :=
  fun y => ∃ x, R x ∧ x ∘ p = y

theorem preserves_projection_iff {n r k} (f : Op n) (R : Rel r)
    (p : Fin k → Fin r) (D : Rel k) :
    Preserves f R (fun x => D (x ∘ p)) ↔ Preserves f (project R p) D := by
  constructor
  · intro h rows hr
    let lift := fun i => (hr i).choose
    have hx := h lift (fun i => (hr i).choose_spec.1)
    have eq (i j) : lift i (p j) = rows i j :=
      congrFun (hr i).choose_spec.2 j
    change D (fun j => f (fun i => lift i (p j))) at hx
    simpa only [eq] using hx
  · intro h rows hr
    exact h (fun i => rows i ∘ p) (fun i => ⟨rows i,hr i,rfl⟩)

def Clause.Test {n r} (f : Op n) (R : Rel r) : Clause r → Prop
  | .empty => Preserves f R (fun _ => False)
  | .ternary scope sign =>
    Preserves f (project R scope) (fun y => ∃ j, (y j ^^ sign j) = true)

theorem preserves_weak3cnf_iff {n r} (f : Op n) (R S : Rel r) (cs : List (Clause r))
    (spec : ∀ x, S x ↔ ∀ c ∈ cs, c.Holds x) :
    Preserves f R S ↔ ∀ c ∈ cs, c.Test f R := by
  have each (c : Clause r) : Preserves f R c.Holds ↔ c.Test f R := by
    cases c with
    | empty => rfl
    | ternary p b => exact preserves_projection_iff f R p (fun y => ∃ j, (y j ^^ b j) = true)
  constructor
  · intro h c hc
    exact (each c).mp (fun rows hr => (spec _).mp (h rows hr) c hc)
  · intro h rows hr
    exact (spec _).mpr fun c hc => (each c).mpr (h c hc) rows hr

theorem diagonal_minor_invariant {n m} (f : Op n) (π : Fin n → Fin m) :
    diag (minor f π) = diag f := rfl

theorem pol_diagonal_hom {T n f} (hf : Pol T n f) : Hom T.strong T.weak (diag f) :=
  fun i x hx => hf.2 i (fun _ => x) (fun _ => hx)

def swap (negate b : Bool) := b ^^ negate

theorem swap_involution (h b : Bool) : swap h (swap h b) = b := by
  cases h <;> cases b <;> rfl

def OrientedPol (T : Template) (h : Bool) (n : Nat) (f : Op n) :=
  0 < n ∧ ∀ i, Preserves f (T.strong i) (fun x => T.weak i (swap h ∘ x))

theorem orientation_transport {T h n f} :
    OrientedPol T h n f ↔ Pol T n (swap h ∘ f) := Iff.rfl

theorem orientation_commutes_minor {n m} (h : Bool) (f : Op n) (π : Fin n → Fin m) :
    minor (swap h ∘ f) π = swap h ∘ minor f π := rfl

theorem diagonal_cases (d : Bool → Bool) :
    (∃ b, d = fun _ => b) ∨ ∃ h, d = swap h := by
  cases h0 : d false <;> cases h1 : d true
  · exact Or.inl ⟨false, funext fun b => by cases b <;> assumption⟩
  · exact Or.inr ⟨false, funext fun b => by cases b <;> assumption⟩
  · exact Or.inr ⟨true, funext fun b => by cases b <;> assumption⟩
  · exact Or.inl ⟨true, funext fun b => by cases b <;> assumption⟩

theorem normalize_pol {T n f} (hf : Pol T n f)
    (noConstant : ∀ b, ¬Hom T.strong T.weak (fun _ => b)) :
    ∃ h, Hom T.strong T.weak (swap h) ∧ OrientedPol T h n (swap h ∘ f) ∧
      Idempotent (swap h ∘ f) := by
  have hd := pol_diagonal_hom hf
  rcases diagonal_cases (diag f) with ⟨b,hb⟩ | ⟨b,hb⟩
  · rw [hb] at hd
    exact (noConstant b hd).elim
  · rw [hb] at hd
    refine ⟨b,hd,orientation_transport.mpr ?_,fun x => ?_⟩
    · simpa [Function.comp_def,swap_involution] using hf
    · change swap b (diag f x) = x
      rw [hb,swap_involution]

theorem preserves_minor {n m r} {f : Op n} {R S : Rel r} (h : Preserves f R S)
    (π : Fin n → Fin m) : Preserves (minor f π) R S :=
  fun rows hr => h (rows ∘ π) (fun i => hr (π i))

theorem three_xor_gadgets :
    (∀ x b : Bool, x = b ↔ ((x ^^ x) ^^ x) = b) ∧
    (∀ x y b : Bool, (x ^^ y) = b ↔
      ∃ o : Bool, ((x ^^ y) ^^ o) = b ∧ ((o ^^ o) ^^ o) = false) := by decide

end Paper1Lean
