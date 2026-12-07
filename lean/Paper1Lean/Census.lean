import Paper1Lean.ImageTables
import Paper1Lean.Finite

namespace Paper1Lean.Census
set_option maxRecDepth 35000
set_option maxHeartbeats 3000000
def imageAt (table r : Nat) := (table >>> (8*r)) &&& 255

def negated (r : Nat) := vertices.foldl
  (fun a i => if r.testBit i then a ||| singleton (7-i) else a) 0

structure Counts where
  idHard : Nat := 0
  idEasy : Nat := 0
  pinHard : Nat := 0
  pinEasy : Nat := 0
  allHard : Nat := 0
  allEasy : Nat := 0
  deriving DecidableEq, Repr

/-- A byte per strong relation, in ascending order of its incidence mask. -/
def identityTable := (List.range 256).foldl (fun acc r => acc ||| (r <<< (8*r))) 0

def byteUnits := ((1 <<< 2048)-1)/255

/-- The low bit of byte r records whether every attainable output belongs to s. -/
def imagesFit (table s : Nat) :=
  let bad := table &&& ((255 ^^^ s)*byteUnits)
  let pairs := bad ||| (bad >>> 1)
  let fours := pairs ||| (pairs >>> 2)
  (byteUnits ^^^ ((fours ||| (fours >>> 4)) &&& byteUnits))

/-- Each half contains at most 128 low bits. Reduction modulo 65535
adds its base-65536 digits exactly. -/
def countIndicators (x : Nat) :=
  let even := ((1 <<< 2048)-1)/65535
  (x &&& even) % 65535 + ((x >>> 8) &&& even) % 65535

def countRow (tables : List Nat) (s : Nat) : Nat :=
  let swapped := negated s
  let id := imagesFit identityTable s
  let neg := imagesFit identityTable swapped
  let consts := if s &&& 129 != 0 then byteUnits else 1
  let passes := fun w => tables.foldl (fun m table => m ||| imagesFit table w) 0
  let pin := passes s
  let easy := consts ||| (id &&& pin) ||| (neg &&& passes swapped)
  let valid := id ||| neg ||| consts
  let idn := countIndicators id
  let idp := countIndicators (id &&& easy)
  let pp := countIndicators (id &&& pin)
  let vn := countIndicators valid
  let vp := countIndicators easy
  (idn-idp) + (idp <<< 17) + ((idn-pp) <<< 34) + (pp <<< 51) + ((vn-vp) <<< 68) + (vp <<< 85)

def countChunk (tables : List Nat) (k : Nat) :=
  ((List.range 16).map fun i => countRow tables (16*k+i)).sum

def census (tables : List Nat) : Counts :=
  let packed := ((List.range 16).map (countChunk tables)).sum
  let lane := fun j => (packed >>> (17*j)) % (1 <<< 17)
  ⟨lane 0,lane 1,lane 2,lane 3,lane 4,lane 5⟩

def availability (tables : List Nat) (atom : Nat × Nat) := Id.run do
  let (r,b) := atom
  let mut mask := 0
  for (table,i) in tables.zipIdx do
    let img := imageAt table r
    if !img.testBit b then mask := mask ||| singleton i
    if !img.testBit (7-b) then mask := mask ||| singleton (7+i)
  if r = 0 || b != 0 then mask := mask ||| singleton 14
  if r = 0 || b != 7 then mask := mask ||| singleton 15
  return mask

def fourAtoms (tables : List Nat) : Nat × Nat × Nat :=
  let groups := CubeCertificates.witnesses.map (List.map (availability tables))
  let choices := groups.foldl (fun acc group =>
    acc.flatMap fun a => group.map (fun b => a &&& b)) [65535]
  (choices.length, (choices.filter fun x => (x &&& 127) != 0).length,
    (choices.filter (· != 0)).length)

private theorem chunk0 : countChunk checkedTables 0 = 81007701320919467523630563328 := by decide +kernel

private theorem chunk1 : countChunk checkedTables 1 = 82400385636178591846026313731 := by decide +kernel

private theorem chunk2 : countChunk checkedTables 2 = 82632497622657169571453337600 := by decide +kernel

private theorem chunk3 : countChunk checkedTables 3 = 85185752495802654066799804422 := by decide +kernel

private theorem chunk4 : countChunk checkedTables 4 = 82632497622657169571453337600 := by decide +kernel

private theorem chunk5 : countChunk checkedTables 5 = 85185752495802654066799804422 := by decide +kernel

private theorem chunk6 : countChunk checkedTables 6 = 84953640509272285340795011081 := by decide +kernel

private theorem chunk7 : countChunk checkedTables 7 = 89518551193237002412401229851 := by decide +kernel

private theorem chunk8 : countChunk checkedTables 8 = 158456325028891214974292328448 := by decide +kernel

private theorem chunk9 : countChunk checkedTables 9 = 158456325029235740500426227712 := by decide +kernel

private theorem chunk10 : countChunk checkedTables 10 = 158456325029253754761496756224 := by decide +kernel

private theorem chunk11 : countChunk checkedTables 11 = 158456325029938302248496922624 := by decide +kernel

private theorem chunk12 : countChunk checkedTables 12 = 158456325029253754761496756224 := by decide +kernel

private theorem chunk13 : countChunk checkedTables 13 = 158456325029938302248496922624 := by decide +kernel

private theorem chunk14 : countChunk checkedTables 14 = 158456325029972078988004163584 := by decide +kernel

private theorem chunk15 : countChunk checkedTables 15 = 158456325031426741702089506816 := by decide +kernel

private theorem sum_sixteen (f : Nat → Nat) : ((List.range 16).map f).sum =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (0)))))))))))))))) := rfl

theorem single_relation_ternary_census :
    census imageTables = ⟨51,6510,192,6369,89,50178⟩ := by
  rw [tables_correct]
  unfold census
  rw [sum_sixteen]
  rw [chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15]
  decide

theorem four_atom_census :
    let (total,pinned,unpinned) := fourAtoms imageTables
    (total,pinned,total-pinned,unpinned,total-unpinned) = (1024,328,696,792,232) := by
  rw [tables_correct]
  decide

end Paper1Lean.Census
