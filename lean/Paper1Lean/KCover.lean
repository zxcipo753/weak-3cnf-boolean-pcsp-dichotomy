import Paper1Lean.Interpolation

namespace Paper1Lean
open Cube BooleanPromise Interpolation

private theorem table_idem {f : Op 3} (h : Idempotent f) : endpoints (table f).val := by
  have hf := read_table f 0
  have ht := read_table f 7
  have a : row 0 = (fun _ => false) := by funext j; exact (by decide : ∀ j : Fin 3, row 0 j = false) j
  have b : row 7 = (fun _ => true) := by funext j; exact (by decide : ∀ j : Fin 3, row 7 j = true) j
  change (table f).val.testBit 0 = _ at hf
  change (table f).val.testBit 7 = _ at ht
  have hf0 : f (fun _ => false) = false := h false
  have ht1 : f (fun _ => true) = true := h true
  rw [a,hf0] at hf
  rw [b,ht1] at ht
  simp [endpoints,hf,ht]

private theorem dual_bit (f : Op 3) (i : V) :
    (table (dualOp f)).val.testBit i.val = !((table f).val.testBit (7-i.val)) := by
  rw [read_table]
  let j : V := ⟨7-i.val,by omega⟩
  have e : (fun k => !(row i k)) = row j := by
    funext k
    have finite : ∀ (i : V) (k : Fin 3), (!(row i k)) = (7-i.val).testBit k.val := by decide
    exact finite i k
  change (!(f (fun k => !(row i k)))) = !((table f).val.testBit j.val)
  rw [e,read_table]

private theorem dual_kTest (f : Op 3) : kTest (table (dualOp f)).val = kDual (table f).val := by
  unfold kTest kDual
  rw [show (table (dualOp f)).val.testBit 1 = _ from dual_bit f 1,
      show (table (dualOp f)).val.testBit 2 = _ from dual_bit f 2,
      show (table (dualOp f)).val.testBit 3 = _ from dual_bit f 3,
      show (table (dualOp f)).val.testBit 4 = _ from dual_bit f 4]
  simp
  rfl

private theorem k_from_minors {n} {f : Op n} (idem : Idempotent f)
    (minors : ∀ π : Fin n → Fin 3, kTest (table (minor f π)).val) : KLaws (Wins f) := by
  classical
  have e0 : assignment (emptyR : SetN n) = fun _ => false := funext assignment_empty
  have e1 : assignment (allR : SetN n) = fun _ => true := funext fun i => (assignment_bit _ _).mpr True.intro
  have conditions (X Y : SetN n) (sep : Separate X Y) :
      (¬Wins f X → ¬Wins f Y → ¬Wins f (union X Y)) ∧
      (Wins f X → Wins f Y → ¬Wins f (compl (union X Y))) := by
    let π : Fin n → Fin 3 := fun i => if X i then 0 else if Y i then 1 else 2
    let g := minor f π
    have eh (b : V) : (table g).val.testBit b.val = f (row b ∘ π) := read_table g b
    have establish (b : V) (x y z : Bool) (a : row b 0 = x) (c : row b 1 = y) (d : row b 2 = z) :
        (table g).val.testBit b.val = f (fun i => if X i then x else if Y i then y else z) := by
      rw [eh]
      apply congrArg f
      funext i
      by_cases h : X i <;> by_cases k : Y i <;> simp [π,h,k,a,c,d]
    have eA : (table g).val.testBit 1 = f (assignment X) := by
      refine (establish 1 true false false rfl rfl rfl).trans ?_; apply congrArg f; funext i
      by_cases h : X i <;> simp [assignment,h]
    have eB : (table g).val.testBit 2 = f (assignment Y) := by
      refine (establish 2 false true false rfl rfl rfl).trans ?_; apply congrArg f; funext i
      by_cases h : X i <;> by_cases k : Y i <;> simp_all [assignment]; exact sep i ⟨h,k⟩
    have eU : (table g).val.testBit 3 = f (assignment (union X Y)) := by
      refine (establish 3 true true false rfl rfl rfl).trans ?_; apply congrArg f; funext i
      by_cases h : X i <;> by_cases k : Y i <;> simp [assignment,union,h,k]
    have eC : (table g).val.testBit 4 = f (assignment (compl (union X Y))) := by
      refine (establish 4 false false true rfl rfl rfl).trans ?_; apply congrArg f; funext i
      by_cases h : X i <;> by_cases k : Y i <;> simp [assignment,union,compl,h,k]
    have k : kTest (table g).val := minors π
    simp only [kTest,eA,eB,eC,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at k
    unfold Wins
    grind
  have h0 : f (fun _ => false) = false := idem false
  have h1 : f (fun _ => true) = true := idem true
  exact ⟨by simp [Wins,e0,h0],by simpa only [Wins,e1] using h1,
    fun X Y s => (conditions X Y s).1,fun X Y s => (conditions X Y s).2⟩

theorem residual_K_or_dual {T h n} {f : Op n} (cnf : Weak3CNF T)
    (hom : Hom T.strong T.weak (swap h)) (absent : ∀ w : Test, ¬OrientedPol T h w.arity w.op)
    (hf : OrientedPol T h n f) (idem : Idempotent f) :
    KLaws (Wins f) ∨ KLaws (Wins (dualOp f)) := by
  classical
  have oriented (π : Fin n → Fin 3) : OrientedPol T h 3 (evalTable (table (minor f π)).val) :=
    by rw [recover]; exact oriented_minor hf (by decide) π
  have hard {g l a} {w : Fin 6} (hg : OrientedPol T h 3 (evalTable g)) (hl : OrientedPol T h 3 (evalTable l)) :
      ¬check g l w a := fun ok => by
    obtain ⟨t,ht⟩ := check_template cnf hom w ok hg hl
    exact absent t ht
  have one (π : Fin n → Fin 3) :
      let r := (table (minor f π)).val
      (¬kTest r → r = 136) ∧ (¬kDual r → r = 238) := by
    let t := table (minor f π)
    have ep : endpoints t.val := table_idem (f := minor f π) idem
    have rule := single_plans t
    have no := hard (w := (plan t.val).1) (a := (plan t.val).2) (oriented π) (oriented π)
    have hn : ¬((!kTest t.val && t.val != 136) || (!kDual t.val && t.val != 238)) := by
      intro hb
      exact no (rule (by simp [ep,hb]))
    simpa [t] using hn
  by_cases ka : ∀ π : Fin n → Fin 3, kTest (table (minor f π)).val
  · exact Or.inl (k_from_minors idem ka)
  · have ex : ∃ π : Fin n → Fin 3, ¬kTest (table (minor f π)).val := Classical.not_forall.mp ka
    obtain ⟨π,bad⟩ := ex
    have eq := (one π).1 bad
    have g := oriented π
    rw [eq] at g
    refine Or.inr (k_from_minors ?_ ?_)
    · intro b
      change (!(diag f (!b))) = b
      rw [idem,Bool.not_not]
    · intro σ
      rw [dual_minor,dual_kTest]
      apply Classical.byContradiction
      intro hn
      have eq' := (one σ).2 hn
      have l := oriented σ
      rw [eq'] at l
      exact hard g l joint_plan_valid

end Paper1Lean
