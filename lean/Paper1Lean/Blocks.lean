import Paper1Lean.PositiveFamilies

namespace Paper1Lean

inductive Test where | meet | join | maj | parity | low | high | alternating
  deriving DecidableEq
def Test.arity : Test → Nat
  | .alternating => 5
  | _ => 3
def Test.op : (w : Test) → Op w.arity
  | .meet => AND₃
  | .join => OR₃
  | .maj => M₃
  | .parity => P₃
  | .low => L₃
  | .high => H₃
  | .alternating => T₅

/-- The two blocks have sizes t+1 and t. Their Hamming weights determine the output. -/
def BlockSymmetric (t : Nat) (f : Op (t+1+t)) :=
  ∃ g : Nat → Nat → Bool, ∀ x,
    f x = g (ones (fun i : Fin (t+1) => x (i.castAdd t)))
            (ones (fun i : Fin t => x (i.natAdd (t+1))))

def HasBlocks (T : Template) := ∀ t, 0 < t →
  ∃ f, Pol T (t+1+t) f ∧ BlockSymmetric t f

private theorem ones_endpoints {n} (x : Tuple n) :
    ones x ≤ n ∧ (ones x = 0 ↔ ∀ i, x i = false) ∧ (ones x = n ↔ ∀ i, x i = true) := by
  induction n with
  | zero => simp [ones,total]
  | succ n ih =>
    let tail := fun i : Fin n => x i.succ
    obtain ⟨bound,z,o⟩ := ih tail
    have split (b : Bool) : (∀ i, x i = b) ↔ x 0 = b ∧ ∀ j, tail j = b :=
      ⟨fun h => ⟨h 0, fun i => h i.succ⟩,fun ⟨h0,hs⟩ i => Fin.cases h0 hs i⟩
    change (x 0).toNat + ones tail ≤ _ ∧ _ ∧ _
    change _ ∧ ((x 0).toNat + ones tail = 0 ↔ _) ∧ ((x 0).toNat + ones tail = n+1 ↔ _)
    rw [split,split,←z,←o]
    cases e : x 0 <;> simp <;> omega

private theorem and_weight {n} (x : Tuple n) : AND x = decide (ones x = n) := by
  apply Bool.eq_iff_iff.mpr
  simp [AND,List.all_eq_true,List.mem_finRange,(ones_endpoints x).2.2]

private theorem or_weight {n} (x : Tuple n) : OR x = decide (ones x ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [OR,List.any_eq_true,List.mem_finRange,(ones_endpoints x).2.1]

private theorem lift_count_block {w : Test} {t b : Nat} (f : Op b) (g : Nat → Bool)
    (hf : ∀ x, f x = g (ones x))
    (hpres : ∀ (R S : Rel 3), Preserves w.op R S → Preserves f R S)
    (size : b = t+1 ∨ b = t) :
    ∃ u : Op (t+1+t), BlockSymmetric t u ∧
      ∀ (R S : Rel 3), Preserves w.op R S → Preserves u R S := by
  rcases size with rfl|rfl
  · exact ⟨minor f (Fin.castAdd t), ⟨fun a _ => g a, fun x => hf _⟩,
      fun R S h => preserves_minor (hpres R S h) _⟩
  · exact ⟨minor f (Fin.natAdd (b+1)), ⟨fun _ a => g a,fun x => hf _⟩,
      fun R S h => preserves_minor (hpres R S h) _⟩

theorem seven_tests_give_blocks (w : Test) (t : Nat) (ht : 0 < t) :
    ∃ u : Op (t+1+t), BlockSymmetric t u ∧
      ∀ (R S : Rel 3), Preserves w.op R S → Preserves u R S := by
  have chooseOdd : ∃ k, 2*k+1 = t+1 ∨ 2*k+1 = t := ⟨t/2,by omega⟩
  have chooseThird : ∃ b, b%3 ≠ 0 ∧ (b = t+1 ∨ b = t) := by
    by_cases e : t%3=0
    · exact ⟨t+1,by omega,Or.inl rfl⟩
    · exact ⟨t,e,Or.inr rfl⟩
  cases w with
  | meet =>
    exact lift_count_block (@AND t) (fun a => decide (a=t)) and_weight
      (fun _ _ h => preserves_AND3_imp_all_AND h ht) (Or.inr rfl)
  | join =>
    exact lift_count_block (@OR t) (fun a => decide (a≠0)) or_weight
      (fun _ _ h => preserves_OR3_imp_all_OR h ht) (Or.inr rfl)
  | maj =>
    obtain ⟨k,hk⟩ := chooseOdd
    exact lift_count_block (Maj k) (fun a => decide (k<a)) (fun _ => rfl)
      (fun _ _ h => preserves_M3_imp_all_Maj h k) hk
  | parity =>
    obtain ⟨k,hk⟩ := chooseOdd
    exact lift_count_block (Parity k) (fun a => decide (a%2=1)) (fun _ => rfl)
      (fun _ _ h => preserves_P3_imp_all_Parity h k) hk
  | low =>
    obtain ⟨b,hn,hb⟩ := chooseThird
    exact lift_count_block (@Third b) (fun a => decide (b<3*a)) (fun _ => rfl)
      (fun _ _ h => preserves_L3_imp_third_threshold h hn) hb
  | high =>
    obtain ⟨b,hn,hb⟩ := chooseThird
    exact lift_count_block (@TwoThirds b) (fun a => decide (2*b≤3*a)) (fun _ => rfl)
      (fun _ _ h => preserves_H3_imp_two_thirds_threshold h hn) hb
  | alternating =>
    exact ⟨AT t,⟨fun a b => decide (b<a),fun _ => rfl⟩,
      fun _ _ h => preserves_T5_imp_all_AT h t⟩

def Clause.orient {r} (h : Bool) : Clause r → Clause r
  | .empty => .empty
  | .ternary p b => .ternary p (fun i => swap h (b i))

theorem holds_orient {r} (h : Bool) (c : Clause r) (x : Tuple r) :
    (c.orient h).Holds x ↔ c.Holds (swap h ∘ x) := by
  cases c with
  | empty => rfl
  | ternary p b =>
    have eq (a b : Bool) : (a ^^ swap h b) = (swap h a ^^ b) := by
      cases h <;> cases a <;> cases b <;> rfl
    simp [Clause.orient,Clause.Holds,eq]

theorem oriented_test_gives_blocks {T : Template} (cnf : Weak3CNF T) {h : Bool}
    (w : Test) (hw : OrientedPol T h w.arity w.op) : HasBlocks T := by
  intro t ht
  obtain ⟨u,⟨g,hg⟩,hu⟩ := seven_tests_give_blocks w t ht
  refine ⟨swap h ∘ u, orientation_transport.mp ⟨by omega,?_⟩,
    ⟨fun a b => swap h (g a b),fun x => congrArg (swap h) (hg x)⟩⟩
  intro j
  obtain ⟨cs,hcs⟩ := cnf j
  let d := cs.map (Clause.orient h)
  have spec x : T.weak j (swap h ∘ x) ↔ ∀ c ∈ d, c.Holds x := by
    simp [d,hcs,holds_orient]
  have tests := (preserves_weak3cnf_iff _ _ _ d spec).mp (hw.2 j)
  apply (preserves_weak3cnf_iff _ _ _ d spec).mpr
  intro c hc
  have hwc := tests c hc
  cases c with
  | ternary p sign => exact hu (project (T.strong j) p) (fun y => ∃ i, (y i ^^ sign i) = true) hwc
  | empty => exact fun rows hr => hwc (fun _ => rows 0) (fun _ => hr 0)

end Paper1Lean
