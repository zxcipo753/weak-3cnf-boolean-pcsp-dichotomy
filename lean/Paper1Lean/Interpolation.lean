import Paper1Lean.Local

namespace Paper1Lean.Interpolation
open Cube

def evalTable (r : Nat) : Op 3 := fun x => r.testBit (code x).val

def table (f : Op 3) : Fin 256 :=
  ⟨maskOf (fun i => f (row i)), by
    have bound (v : Bool) (w : Nat) : (if v then w else 0) ≤ w := by cases v <;> simp
    dsimp only [maskOf]
    have := bound (f (row 0)) 1; have := bound (f (row 1)) 2
    have := bound (f (row 2)) 4; have := bound (f (row 3)) 8
    have := bound (f (row 4)) 16; have := bound (f (row 5)) 32
    have := bound (f (row 6)) 64; have := bound (f (row 7)) 128
    omega⟩

theorem recover (f : Op 3) : evalTable (table f).val = f := by
  funext x
  simp [evalTable,table,maskOf_spec,row_code]

theorem read_table (f : Op 3) (v : V) : (table f).val.testBit v.val = f (row v) :=
  maskOf_spec (fun i => f (row i)) v

def kTest (r : Nat) := (r.testBit 1 || r.testBit 2 || !(r.testBit 3)) &&
  !((r.testBit 1 && r.testBit 2) && r.testBit 4)

def kDual (r : Nat) := (!(r.testBit 6) || !(r.testBit 5) || r.testBit 4) &&
  !((!(r.testBit 6) && !(r.testBit 5)) && !(r.testBit 3))

def witness (w : Fin 6) : Test :=
  match w.val with | 0 => .meet | 1 => .join | 2 => .maj | 3 => .parity | 4 => .low | _ => .high

def testOp (w : Fin 6) : Op 3 :=
  match w.val with | 0 => AND₃ | 1 => OR₃ | 2 => M₃ | 3 => P₃ | 4 => L₃ | _ => H₃

def testRaw (w : Fin 6) := [128,254,232,150,234,168][w.val]?.getD 0

theorem read_test (w : Fin 6) (v : V) : (testRaw w).testBit v.val = testOp w (row v) := by decide +kernel +revert

def pattern (k : Fin 20) : Nat :=
  [143, 151, 167, 199, 155, 171, 203, 179, 211, 227, 157, 173, 205, 181, 213, 229, 185, 217, 233, 241][k.val]?.getD 0

/-- A six-bit entry selects one of the two tables and one of its 27 minors. -/
def plan : Nat → Fin 6 × Nat
  | 128 => (0, 0x45085040042142041042142041042)
  | 130 => (0, 0xc51870c00c51460c30451460c30c2)
  | 132 => (0, 0x450850400421c2041042142041042)
  | 134 => (0, 0x1052111001082c8104045148104102)
  | 144 => (0, 0x450850400421420410422c2041042)
  | 146 => (0, 0xc51870c00c51460c30462c60c30c2)
  | 148 => (0, 0x450850400421c2041042382041042)
  | 150 => (3, 0x145145145145145145145145145145)
  | 152 => (2, 0x10410020500800044d08d441382041)
  | 158 => (1, 0x842081052c1111105204008104144)
  | 168 => (5, 0x810813c1042041)
  | 182 => (1, 0x831860cb1410c70c61430060c3143)
  | 184 => (2, 0x1041001450070002ca08a3c1382041)
  | 190 => (1, 0x831860c51410c70c51430060c3143)
  | 200 => (5, 0x1831832c30c60c3)
  | 214 => (1, 0x8108204e1c1045042081002041141)
  | 216 => (2, 0x1041001c50050003cc18c2c34060c3)
  | 222 => (1, 0x810820451c1045042081002041141)
  | 224 => (5, 0x144144144105104)
  | 226 => (2, 0x4104008f00200038a1ca1442c5104)
  | 228 => (2, 0xc30c018b00600040c14c1443c7104)
  | 230 => (2, 0x4104009100200038d20d144448104)
  | 232 => (2, 0x145100145005000144144144145145)
  | 234 => (4, 0x4104008f002000041001000080000)
  | 236 => (4, 0xc30c018b0060000c3003000180000)
  | 246 => (1, 0x8108204b141045042081002041141)
  | 248 => (4, 0x104100145005000104004000140000)
  | 254 => (1, 0x81082045141045042081002041141)
  | _ => (0,0)

def jointPlan : Nat := 0x71c10020501d000204084801142041

def selection (q : Nat) (i : Fin 3) : Fin 3 := Fin.ofNat 3 ((q % 27) / 3^i.val)
def digit (a : Nat) (k : Fin 20) := (a >>> (6*k.val)) % 64

def check (g h : Nat) (w : Fin 6) (a : Nat) : Bool :=
  (List.finRange 20).all fun k =>
    let q := digit a k
    (List.finRange 8).all fun v =>
      !( (pattern k).testBit v.val) ||
      (evalTable (if q < 27 then g else h) (row v ∘ selection q) == (testRaw w).testBit v.val)

def endpoints (r : Nat) := !(r.testBit 0) && r.testBit 7

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
theorem single_plans (r : Fin 256) :
    (endpoints r.val && ((!kTest r.val && r.val != 136) || (!kDual r.val && r.val != 238))) →
    check r.val r.val (plan r.val).1 (plan r.val).2 := by decide +kernel +revert

theorem joint_plan_valid : check 136 238 2 jointPlan := by decide +kernel

private theorem contains_three (a b c : V) :
    ∃ k : Fin 20, (pattern k).testBit a.val = true ∧ (pattern k).testBit b.val = true ∧
      (pattern k).testBit c.val = true := by decide +kernel +revert

theorem check_preserves {g h : Nat} {w : Fin 6} {a : Nat} (ok : check g h w a)
    {R S : Rel 3} (hg : Preserves (evalTable g) R S) (hh : Preserves (evalTable h) R S) :
    Preserves (testOp w) R S := by
  intro rows hr
  let col := fun j => code (fun i => rows i j)
  obtain ⟨k,h0,h1,h2⟩ := contains_three (col 0) (col 1) (col 2)
  have covered (j) : (pattern k).testBit (col j).val = true := by
    rcases three_positions j with rfl|rfl|rfl <;> assumption
  let q := digit a k
  let z := if q < 27 then g else h
  have hz : Preserves (evalTable z) R S := by dsimp [z]; split <;> assumption
  have agreement (j) : evalTable z (fun i => rows (selection q i) j) =
      testOp w (fun i => rows i j) := by
    have spec := List.all_eq_true.mp (List.all_eq_true.mp ok k (List.mem_finRange k)) (col j) (List.mem_finRange _)
    rw [covered j] at spec
    simp only [Bool.not_true,Bool.false_or,beq_iff_eq,read_test] at spec
    simpa only [z,q,col,row_code,Function.comp_def] using spec
  have result := hz (rows ∘ selection q) (fun i => hr _)
  change S (fun j => evalTable z (fun i => rows (selection q i) j)) at result
  simpa only [agreement] using result

theorem check_template {g l a} {T : Template} {h} (cnf : Weak3CNF T)
    (hom : Hom T.strong T.weak (swap h)) (w : Fin 6) (ok : check g l w a)
    (hg : OrientedPol T h 3 (evalTable g)) (hl : OrientedPol T h 3 (evalTable l)) :
    ∃ t : Test, OrientedPol T h t.arity t.op := by
  have success : OrientedPol T h 3 (testOp w) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,_,common,bad⟩ := failure_clause cnf hom (by decide +kernel : 0 < 3) no
    exact bad (check_preserves ok (common _ _ hg) (common _ _ hl))
  have cases6 : ∀ w : Fin 6, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by decide +kernel
  have ws := cases6 w
  rcases ws with rfl|rfl|rfl|rfl|rfl|rfl
  exact ⟨.meet,success⟩
  exact ⟨.join,success⟩
  exact ⟨.maj,success⟩
  exact ⟨.parity,success⟩
  exact ⟨.low,success⟩
  exact ⟨.high,success⟩

end Paper1Lean.Interpolation
