import Paper1Lean.Cube

namespace Paper1Lean.Cube

/-- Short lists of strong rows which produce the specified output. -/
def samples : Family → V → List (List V)
  | .majority, 0 => [[0, 0, 0], [1, 2, 4]]
  | .majority, 1 => [[0, 3, 5], [1, 1, 1]]
  | .majority, 2 => [[0, 3, 6], [2, 2, 2]]
  | .majority, 3 => [[1, 2, 7], [3, 3, 3]]
  | .majority, 4 => [[0, 5, 6], [4, 4, 4]]
  | .majority, 5 => [[1, 4, 7], [5, 5, 5]]
  | .majority, 6 => [[2, 4, 7], [6, 6, 6]]
  | .majority, _ => [[3, 5, 6], [7, 7, 7]]
  | .parity, 0 => [[0, 0, 0], [1, 2, 3], [1, 4, 5], [1, 6, 7], [2, 4, 6], [2, 5, 7], [3, 4, 7], [3, 5, 6]]
  | .parity, 1 => [[0, 2, 3], [0, 4, 5], [0, 6, 7], [1, 1, 1], [2, 4, 7], [2, 5, 6], [3, 4, 6], [3, 5, 7]]
  | .parity, 2 => [[0, 1, 3], [0, 4, 6], [0, 5, 7], [1, 4, 7], [1, 5, 6], [2, 2, 2], [3, 4, 5], [3, 6, 7]]
  | .parity, 3 => [[0, 1, 2], [0, 4, 7], [0, 5, 6], [1, 4, 6], [1, 5, 7], [2, 4, 5], [2, 6, 7], [3, 3, 3]]
  | .parity, 4 => [[0, 1, 5], [0, 2, 6], [0, 3, 7], [1, 2, 7], [1, 3, 6], [2, 3, 5], [4, 4, 4], [5, 6, 7]]
  | .parity, 5 => [[0, 1, 4], [0, 2, 7], [0, 3, 6], [1, 2, 6], [1, 3, 7], [2, 3, 4], [4, 6, 7], [5, 5, 5]]
  | .parity, 6 => [[0, 1, 7], [0, 2, 4], [0, 3, 5], [1, 2, 5], [1, 3, 4], [2, 3, 7], [4, 5, 7], [6, 6, 6]]
  | .parity, _ => [[0, 1, 6], [0, 2, 5], [0, 3, 4], [1, 2, 4], [1, 3, 5], [2, 3, 6], [4, 5, 6], [7, 7, 7]]
  | .low, 0 => [[0, 0, 0]]
  | .low, 1 => [[0, 3, 5], [1, 1, 1]]
  | .low, 2 => [[0, 3, 6], [2, 2, 2]]
  | .low, 3 => [[1, 2, 2], [3, 3, 3]]
  | .low, 4 => [[0, 5, 6], [4, 4, 4]]
  | .low, 5 => [[1, 4, 4], [5, 5, 5]]
  | .low, 6 => [[2, 4, 4], [6, 6, 6]]
  | .low, _ => [[1, 6, 6], [2, 5, 5], [3, 4, 4], [3, 5, 5], [3, 6, 6], [5, 6, 6], [7, 7, 7]]
  | .high, 0 => [[0, 0, 0], [1, 2, 2], [1, 4, 4], [1, 6, 6], [2, 4, 4], [2, 5, 5], [3, 4, 4]]
  | .high, 1 => [[1, 1, 1], [3, 5, 5]]
  | .high, 2 => [[2, 2, 2], [3, 6, 6]]
  | .high, 3 => [[3, 3, 3], [7, 1, 2]]
  | .high, 4 => [[4, 4, 4], [5, 6, 6]]
  | .high, 5 => [[5, 5, 5], [7, 1, 4]]
  | .high, 6 => [[6, 6, 6], [7, 2, 4]]
  | .high, _ => [[7, 7, 7]]
  | .alternating, 0 => [[0, 0, 0, 0, 0], [1, 1, 2, 1, 3], [1, 1, 2, 1, 7], [1, 1, 4, 1, 5], [1, 1, 4, 1, 7], [1, 1, 6, 1, 7], [1, 1, 6, 3, 5], [2, 2, 4, 2, 6], [2, 2, 4, 2, 7], [2, 2, 5, 2, 7], [2, 2, 5, 3, 6], [3, 3, 4, 3, 7], [3, 4, 4, 5, 6], [3, 5, 6, 7, 7]]
  | .alternating, 1 => [[0, 0, 3, 0, 2], [0, 0, 3, 0, 6], [0, 0, 5, 0, 4], [0, 0, 5, 0, 6], [0, 0, 7, 0, 6], [0, 0, 7, 2, 4], [1, 1, 1, 1, 1], [2, 2, 5, 2, 6], [2, 4, 7, 6, 6], [2, 5, 5, 4, 7], [3, 3, 4, 2, 7], [3, 3, 4, 3, 6], [3, 3, 5, 3, 6], [3, 3, 5, 3, 7]]
  | .alternating, 2 => [[0, 0, 3, 0, 1], [0, 0, 3, 0, 5], [0, 0, 6, 0, 4], [0, 0, 6, 0, 5], [0, 0, 7, 0, 5], [0, 0, 7, 1, 4], [1, 1, 6, 1, 5], [1, 4, 7, 5, 5], [1, 6, 6, 4, 7], [2, 2, 2, 2, 2], [3, 3, 4, 1, 7], [3, 3, 4, 3, 5], [3, 3, 6, 3, 5], [3, 3, 6, 3, 7]]
  | .alternating, 3 => [[0, 0, 7, 0, 4], [0, 1, 2, 0, 0], [0, 5, 6, 4, 4], [0, 7, 7, 5, 6], [1, 1, 2, 1, 4], [1, 1, 6, 0, 5], [1, 1, 6, 1, 4], [1, 1, 7, 1, 4], [1, 1, 7, 1, 5], [2, 2, 5, 0, 6], [2, 2, 5, 2, 4], [2, 2, 7, 2, 4], [2, 2, 7, 2, 6], [3, 3, 3, 3, 3]]
  | .alternating, 4 => [[0, 0, 5, 0, 1], [0, 0, 5, 0, 3], [0, 0, 6, 0, 2], [0, 0, 6, 0, 3], [0, 0, 7, 0, 3], [0, 0, 7, 1, 2], [1, 1, 6, 1, 3], [1, 2, 7, 3, 3], [1, 6, 6, 2, 7], [2, 2, 5, 2, 3], [2, 5, 5, 1, 7], [3, 5, 6, 3, 3], [4, 4, 4, 4, 4], [5, 5, 6, 5, 7]]
  | .alternating, 5 => [[0, 0, 7, 0, 2], [0, 1, 4, 0, 0], [0, 3, 6, 2, 2], [0, 7, 7, 3, 6], [1, 1, 4, 1, 2], [1, 1, 6, 0, 3], [1, 1, 6, 1, 2], [1, 1, 7, 1, 2], [1, 1, 7, 1, 3], [2, 3, 4, 2, 2], [2, 4, 7, 2, 2], [3, 4, 4, 0, 6], [4, 4, 7, 4, 6], [5, 5, 5, 5, 5]]
  | .alternating, 6 => [[0, 0, 7, 0, 1], [0, 2, 4, 0, 0], [0, 3, 5, 1, 1], [0, 7, 7, 3, 5], [1, 2, 4, 1, 1], [1, 2, 5, 1, 1], [1, 2, 7, 1, 1], [1, 3, 4, 1, 1], [1, 4, 7, 1, 1], [2, 2, 5, 0, 3], [2, 2, 7, 2, 3], [3, 4, 4, 0, 5], [4, 4, 7, 4, 5], [6, 6, 6, 6, 6]]
  | .alternating, _ => [[0, 1, 6, 0, 0], [0, 2, 5, 0, 0], [0, 3, 4, 0, 0], [0, 3, 5, 0, 0], [0, 3, 6, 0, 0], [0, 5, 6, 0, 0], [1, 2, 4, 0, 0], [1, 3, 5, 1, 1], [1, 6, 6, 2, 4], [2, 3, 6, 2, 2], [2, 5, 5, 1, 4], [3, 3, 4, 1, 2], [4, 5, 6, 4, 4], [7, 7, 7, 7, 7]]

def sampleRows (F : Family) (xs : List V) (i : Fin F.arity) : V := xs[i.val]?.getD 0

def output (F : Family) (xs : List V) := code (fun j => F.op fun i => row (sampleRows F xs i) j)

def maskOf (pred : V → Bool) : Nat :=
  (if pred 0 then 1 else 0) + (if pred 1 then 2 else 0) +
  (if pred 2 then 4 else 0) + (if pred 3 then 8 else 0) +
  (if pred 4 then 16 else 0) + (if pred 5 then 32 else 0) +
  (if pred 6 then 64 else 0) + (if pred 7 then 128 else 0)

def subset (a b : Nat) := a &&& b == a

private theorem bit_spec (a b c d e f g h : Bool) (i : V) :
    let pred := fun j : V => [a,b,c,d,e,f,g,h][j.val]?.getD false
    (maskOf pred).testBit i.val = pred i := by decide +kernel +revert

theorem maskOf_spec (p : V → Bool) (i : V) : (maskOf p).testBit i.val = p i := by
  have e : (fun j : V => [p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7][j.val]?.getD false) = p := by
    funext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide +kernel +revert
    rcases hj with h|h|h|h|h|h|h|h <;> subst j <;> rfl
  refine Eq.trans ?_ (congrFun e i)
  simpa only [e] using bit_spec (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) i

theorem subset_bits {a b : Nat} (h : subset a b) {i : Nat} (ha : a.testBit i) : b.testBit i := by
  have he : a &&& b = a := eq_of_beq h
  have := congrArg (Nat.testBit · i) he
  simpa [Nat.testBit_and,ha] using this

def used (xs : List V) := maskOf fun v => xs.contains v

def cover (F : Family) (b : V) : Bool :=
  let bad := (samples F b).map used
  let good := (planes F).map fun p => maskOf (supports F b p)
  (List.range 256).all fun r => bad.any (subset · r) || good.any (subset r ·)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem covers_majority (b : V) : cover .majority b := by decide +kernel +revert
private theorem covers_parity (b : V) : cover .parity b := by decide +kernel +revert
private theorem covers_low (b : V) : cover .low b := by decide +kernel +revert
private theorem covers_high (b : V) : cover .high b := by decide +kernel +revert
private theorem covers_alternating (b : V) : cover .alternating b := by decide +kernel +revert

theorem sample_spec (F : Family) (b : V) :
    (samples F b).all (fun xs => xs.length == F.arity && output F xs == b) := by
  cases F <;> decide +revert

theorem separator_of_preserves {F : Family} {R S : Rel 3} (h : Preserves F.op R S)
    (b : V) (missing : ¬ S (row b)) :
    ∃ p ∈ planes F, ∀ x, R x → supports F b p (code x) := by
  classical
  let pred := fun v : V => decide (R (row v))
  let r := maskOf pred
  have bound (v : Bool) (w : Nat) : (if v then w else 0) ≤ w := by cases v <;> simp
  have small : r < 256 := by
    dsimp [r,maskOf]
    have := bound (pred 0) 1
    have := bound (pred 1) 2
    have := bound (pred 2) 4
    have := bound (pred 3) 8
    have := bound (pred 4) 16
    have := bound (pred 5) 32
    have := bound (pred 6) 64
    have := bound (pred 7) 128
    omega
  have hc : cover F b := by
    cases F
    · exact covers_majority b
    · exact covers_parity b
    · exact covers_low b
    · exact covers_high b
    · exact covers_alternating b
  have hh := List.all_eq_true.mp hc r (List.mem_range.mpr small)
  simp only [Bool.or_eq_true,List.any_eq_true,List.mem_map] at hh
  rcases hh with ⟨_,⟨xs,hxs,rfl⟩,sub⟩ | ⟨_,⟨p,hp,rfl⟩,sub⟩
  · have spec := List.all_eq_true.mp (sample_spec F b) xs hxs
    simp only [Bool.and_eq_true,beq_iff_eq] at spec
    have avail (i : Fin F.arity) : R (row (sampleRows F xs i)) := by
      have hi : i.val < xs.length := by rw [spec.1]; exact i.isLt
      have hm : sampleRows F xs i ∈ xs := by simp [sampleRows,List.getElem?_eq_getElem hi]
      have hb : (used xs).testBit (sampleRows F xs i).val := by simp [used,maskOf_spec,hm]
      have := subset_bits sub hb
      simpa [r,maskOf_spec,pred] using this
    have good := h (fun i => row (sampleRows F xs i)) avail
    have he := congrArg row spec.2
    simp only [output,row_code] at he
    exact (missing (he ▸ good)).elim
  · refine ⟨p,hp,fun x hx => ?_⟩
    have hb : r.testBit (code x).val := by simpa [r,maskOf_spec,pred,row_code] using hx
    have := subset_bits sub hb
    simpa [maskOf_spec] using this

end Paper1Lean.Cube
