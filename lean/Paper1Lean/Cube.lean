import Paper1Lean.Operations

namespace Paper1Lean.Cube

abbrev V := Fin 8
def row (v : V) : Tuple 3 := fun j => v.val.testBit j.val
def code (x : Tuple 3) : V :=
  ⟨(x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat, by
    have := Bool.toNat_le (x 0)
    have := Bool.toNat_le (x 1)
    have := Bool.toNat_le (x 2)
    omega⟩

theorem row_code (x : Tuple 3) : row (code x) = x := by
  funext j
  have cases3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by decide +revert
  rcases cases3 j with rfl | rfl | rfl <;>
    cases a : x 0 <;> cases b : x 1 <;> cases c : x 2 <;>
    simp [code,row,a,b,c] <;> decide

theorem code_row (v : V) : code (row v) = v := by decide +revert

def distance (mask b x : V) : Nat :=
  (if row mask 0 then (row x 0 ^^ row b 0).toNat else 0) +
  (if row mask 1 then (row x 1 ^^ row b 1).toNat else 0) +
  (if row mask 2 then (row x 2 ^^ row b 2).toNat else 0)

inductive Family where | majority | parity | low | high | alternating
  deriving DecidableEq

def Family.arity : Family → Nat
  | .alternating => 5
  | _ => 3

def Family.op : (F : Family) → Op F.arity
  | .majority => M₃
  | .parity => P₃
  | .low => L₃
  | .high => H₃
  | .alternating => T₅

def numerator : Family → Nat
  | .high => 2
  | _ => 1
def denominator : Family → Nat
  | .low | .high => 3
  | _ => 2

def cap (F : Family) (b : V) (j : Fin 3) :=
  if row b j then denominator F - numerator F else numerator F

def budget (F : Family) (mask b : V) :=
  (if row mask 0 then cap F b 0 else 0) +
  (if row mask 1 then cap F b 1 else 0) +
  (if row mask 2 then cap F b 2 else 0)

structure Plane where
  mask : V
  level : Nat
  deriving DecidableEq

def supports (F : Family) (b : V) (p : Plane) (v : V) : Bool :=
  match F with
  | .parity => distance p.mask b v % 2 == 1
  | .alternating => distance p.mask b v == p.level && p.level > 0
  | _ => denominator F * distance p.mask b v ≥ budget F p.mask b

/-- A ternary majority or threshold separator uses a nonzero normal. -/
def planes (F : Family) : List Plane :=
  (List.range 7).flatMap fun i =>
    (if F == .alternating then [1,2,3] else [1]).map fun level =>
      ⟨Fin.ofNat 8 (i+1), level⟩

end Paper1Lean.Cube
