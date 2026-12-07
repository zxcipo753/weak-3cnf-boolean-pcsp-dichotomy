import Std

/- Finite certificates for the three-cube. Bits 1..6 of a ternary truth
   table index the 64 idempotent operations. Bit positions within a cube
   vertex index relation coordinates from least to most significant. -/
namespace CubeCertificates

abbrev Atom := Nat × Nat
abbrev OpSet := BitVec 64
def cube := List.range 8
def rows (r : Nat) := cube.filter (fun i => r.testBit i)
def permutations : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def bit (x i : Nat) := (x >>> i) % 2
def reindex (p : List Nat) (x : Nat) :=
  bit x p[0]! + 2 * bit x p[1]! + 4 * bit x p[2]!
def orbit (rb : Atom) : List Atom := permutations.map fun p =>
  ((rows rb.1).foldl (fun m x => m ||| (1 <<< reindex p x)) 0, reindex p rb.2)

def witnesses : List (List Atom) :=
  [[(6,0),(24,0),(40,1),(104,0)], [(6,3),(22,7),(24,7),(40,7)],
   [(22,0),(41,1),(104,7),(134,3)],
   [(7,3),(11,2),(14,0),(22,7),(25,7),(26,6),(41,6),(42,7),(44,4),
    (104,0),(131,6),(134,4),(137,4),(138,5),(152,0),(168,1)]]

def address (x y z i : Nat) := bit x i + 2 * bit y i + 4 * bit z i
def coordOutput (f x y z : Nat) := bit f (address x y z 0) +
  2 * bit f (address x y z 1) + 4 * bit f (address x y z 2)
def generatorCover (f : Nat) (options : List Atom) : Bool :=
  let os := options.flatMap orbit
  cube.all fun x => cube.all fun y => cube.all fun z =>
    let b := coordOutput f x y z
    let m := (1 <<< x) ||| (1 <<< y) ||| (1 <<< z)
    m.testBit b || os.any (fun rb => rb.2 == b && (rb.1 &&& m) == rb.1)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem meetWitnesses : generatorCover 128 witnesses[0]! = true := by decide +kernel
theorem joinWitnesses : generatorCover 254 witnesses[1]! = true := by decide +kernel
theorem majWitnesses : generatorCover 232 witnesses[2]! = true := by decide +kernel
theorem xorWitnesses : generatorCover 150 witnesses[3]! = true := by decide +kernel

def tabulate (test : Nat → Bool) : OpSet :=
  (List.range 64).foldl (fun m i => if test (128+2*i) then m ||| (1 <<< i) else m) 0
def col (j : Nat) : OpSet := match j with
  | 0 => 0 | 1 => 0xaaaaaaaaaaaaaaaa | 2 => 0xcccccccccccccccc
  | 3 => 0xf0f0f0f0f0f0f0f0 | 4 => 0xff00ff00ff00ff00
  | 5 => 0xffff0000ffff0000 | 6 => 0xffffffff00000000 | _ => ~~~0

theorem columnEncoding : cube.all (fun j => col j == tabulate (fun f => f.testBit j)) = true := by decide +kernel

def clause (x y z b : Nat) : OpSet :=
  let equalAt := fun j => if b.testBit j then col (address x y z j) else ~~~col (address x y z j)
  ~~~(equalAt 0 &&& equalAt 1 &&& equalAt 2)
def allowed (rb : Atom) : OpSet :=
  let rs := rows rb.1
  rs.foldl (fun a x => rs.foldl (fun a y => rs.foldl (fun a z =>
    a &&& clause x y z rb.2) a) a) (~~~0)
def coveredBy (a b : OpSet) := (a &&& b) == a
def kClass := allowed (41,1) &&& allowed (22,7)
def dual (f : Nat) := cube.foldl (fun m i => m ||| ((1 - bit f (7-i)) <<< i)) 0
def dualK := tabulate fun f => kClass.getLsbD ((dual f - 128)/2)
def mixed := tabulate fun f => [234,236,248,168,200,224].contains f
def affine := tabulate fun f => [170,204,240,150].contains f
def sixOperationsCover : Bool :=
  let groups := witnesses.map (List.map allowed)
  groups[0]!.all fun a => groups[1]!.all fun o => groups[2]!.all fun m =>
    groups[3]!.all fun p =>
      let rem := a &&& o &&& m &&& p &&& ~~~mixed
      coveredBy rem kClass || coveredBy rem dualK

theorem allChoicesCovered : sixOperationsCover = true := by decide +kernel

def signedFailure (r : Nat) (pos neg : List Nat) : Bool :=
  pos.length == neg.length + 1 &&
  (pos ++ neg).all (fun x => r.testBit x) &&
  [0,1,2].all (fun j => (pos.map (bit · j)).sum ≤ (neg.map (bit · j)).sum)
theorem alternatingWitnesses :
    signedFailure 14 [1,2] [3] && signedFailure 134 [1,2] [7] &&
    signedFailure 152 [3,4] [7] && signedFailure 106 [1,1,6] [3,5] &&
    signedFailure 232 [3,5,6] [7,7] := by decide +kernel

def xorFails (r : Nat) : Bool :=
  let v := rows r
  v.any fun x => v.any fun y => v.any fun z => (x ^^^ y ^^^ z) == 0
theorem onlyAffinePattern :
    ([14,134,152,106,232] : List Nat).filter (fun r => !(xorFails r)) = [134] := by decide +kernel

def obstructionMasks := ([14,134,152,106,232] : List Nat).flatMap fun r =>
  (orbit (r,0)).map Prod.fst
-- (row mask, support mask of a 0/1 weight vector, common positive value).
def planes : List (Nat × Nat × Nat) :=
  [(22,7,1),(60,6,1),(90,5,1),(102,3,1),(104,7,2),(170,1,1),(204,2,1),(240,4,1)]
def pop3 (x : Nat) := bit x 0 + bit x 1 + bit x 2
def planeCover : Bool :=
  let bad := obstructionMasks
  (List.range 128).all fun i =>
    let r := 2*i
    bad.any (fun m => m &&& r == m) ||
      planes.any (fun h => h.1 &&& r == r)
def validPlanes := planes.all fun h =>
  h.2.2 > 0 && (rows h.1).all fun x => pop3 (x &&& h.2.1) == h.2.2
theorem supportedOrObstructed : planeCover = true := by decide +kernel
theorem weightsCorrect : validPlanes = true := by decide +kernel

def flip (r b : Nat) := (rows r).foldl (fun m x => m ||| (1 <<< (x ^^^ b))) 0
def affineCover : Bool :=
  let groups := witnesses.map (List.map allowed)
  let signed := cube.map fun b => allowed (flip 134 b,b)
  groups[0]!.all fun a => groups[1]!.all fun o => groups[2]!.all fun m =>
    let rem := a &&& o &&& m
    !(rem.getLsbD 11) || (rem &&& mixed == 0 &&
        signed.all (fun q => coveredBy (rem &&& q) affine))
theorem parityResidual : affineCover = true := by decide +kernel

#print axioms allChoicesCovered
#print axioms supportedOrObstructed
#print axioms parityResidual
end CubeCertificates
