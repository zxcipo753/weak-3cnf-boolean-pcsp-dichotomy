import Paper1Lean.Local

namespace Paper1Lean
open Cube BooleanPromise

def flipTuple (b x : Tuple 3) : Tuple 3 := fun j => x j ^^ b j
def normalized (R : Rel 3) (b : Tuple 3) : Rel 3 := fun x => R (flipTuple b x)

private theorem flip_twice (b x : Tuple 3) : flipTuple b (flipTuple b x) = x := by
  funext j; simp [flipTuple]

private theorem five_folded : Folded T₅ := by
  intro x
  unfold T₅
  have law : ∀ a b c d e : Bool,
    decide ((!d).toNat + (!e).toNat < (!a).toNat + (!b).toNat + (!c).toNat) =
    !(decide (d.toNat + e.toNat < a.toNat + b.toNat + c.toNat)) := by decide +kernel
  exact law _ _ _ _ _

private theorem at_two (x : Tuple 5) : AT 2 x = T₅ x := by
  change decide ((x 3).toNat + ((x 4).toNat + 0) < (x 0).toNat + ((x 1).toNat + ((x 2).toNat+0))) = _
  simp [T₅,Nat.add_assoc]

def rename (k : Fin 6) : Fin 3 → Fin 3 := match k.val with
  | 0 => triple 0 1 2 | 1 => triple 0 2 1 | 2 => triple 1 0 2
  | 3 => triple 1 2 0 | 4 => triple 2 0 1 | _ => triple 2 1 0

def baseMasks : List Nat := [14,134,152,232,106]

def embeds (r m : Nat) (k : Fin 6) : Bool :=
  (List.finRange 8).all fun v : V => !(r.testBit v.val) || m.testBit (code (row v ∘ rename k)).val

def supported (m : Nat) := (planes .alternating).any fun p =>
  subset m (maskOf (supports .alternating 0 p))

def obstructed (m : Nat) := baseMasks.any fun r => (List.finRange 6).any fun k => embeds r m k

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem plane_or_pattern (m : Fin 256) :
    m.val.testBit 0 || supported m.val || obstructed m.val := by decide +kernel +revert

theorem sixty_nonempty_planes :
    ((List.range 256).filter fun m => m != 0 && !(m.testBit 0) && supported m).length = 60 := by decide +kernel

/-- A binary normal gives an integral, hence rational, supporting plane. -/
theorem positive_supporting_plane_iff (R : Rel 3) :
    Preserves T₅ R positiveOR ↔ ∃ (w : V) (c : Nat), 0 < c ∧
      ∀ x, R x → distance w 0 (code x) = c := by
  constructor
  · intro h
    have no : ¬positiveOR (row 0) := by unfold positiveOR; decide
    obtain ⟨p,hp,supp⟩ := separator_of_preserves (F := .alternating) h 0 no
    have positive : (planes .alternating).all (fun q => q.level > 0) := by decide +kernel
    refine ⟨p.mask,p.level,of_decide_eq_true (List.all_eq_true.mp positive p hp),?_⟩
    intro x hx
    have := supp x hx
    simp only [supports,Bool.and_eq_true,beq_iff_eq] at this
    exact this.1
  · rintro ⟨w,c,hc,rule⟩ rows hr
    apply Classical.byContradiction
    intro no
    apply at_excludes_plane 2 rows ⟨w,c⟩ 0 _ (fun i => ⟨rule _ (hr i),hc⟩)
    funext j
    rw [at_two]
    have z : row 0 j = false := (by decide +kernel : ∀ j : Fin 3, row 0 j = false) j
    rw [z]
    exact (Bool.eq_false_iff.mpr (fun hh => no ⟨j,hh⟩)).symm

def ContainsObstruction (D : Rel 3) := ∃ r, (SmallMask r ∨ r = 106) ∧
    ∃ π : Fin 3 → Fin 3, ∀ x, cubeRel r x → D (x ∘ π)

theorem failed_five_gives_pattern {R : Rel 3} {b : Tuple 3}
    (inc : ∀ x, R x → Avoid b x) (fails : ¬Preserves T₅ R (Avoid b)) :
    ContainsObstruction (normalized R b) := by
  classical
  let D := normalized R b
  let m := maskOf (fun v => decide (D (row v)))
  have bits (v : V) : m.testBit v.val = true ↔ D (row v) := by simp [m,maskOf_spec]
  have no0 : m.testBit 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have hd := (bits 0).mp hh
    have eq : flipTuple b (row 0) = b := by
      funext j
      have z : row 0 j = false := (by decide +kernel : ∀ j : Fin 3, row 0 j = false) j
      simp [flipTuple,z]
    exact inc _ hd eq
  have bound (p : V → Bool) : maskOf p < 256 := by
    have one (i : V) (w : Nat) : (if p i then w else 0) ≤ w := by split <;> omega
    unfold maskOf
    have := one 0 1; have := one 1 2; have := one 2 4; have := one 3 8
    have := one 4 16; have := one 5 32; have := one 6 64; have := one 7 128
    omega
  have split := plane_or_pattern ⟨m,bound _⟩
  change (m.testBit 0 || supported m || obstructed m) = true at split
  simp only [no0,Bool.false_or,Bool.or_eq_true] at split
  rcases split with plane|obs
  · obtain ⟨p,_,hp⟩ := List.any_eq_true.mp plane
    apply False.elim
    apply fails
    intro rows hr eq
    let ds := fun i => flipTuple b (rows i)
    have hz : row 0 = fun j => AT 2 (fun i => ds i j) := by
      funext j
      have z : row 0 j = false := (by decide +kernel : ∀ j : Fin 3, row 0 j = false) j
      have out := congrFun eq j
      change T₅ (fun i => rows i j) = b j at out
      rw [z,at_two]
      cases hj : b j <;> simp [ds,flipTuple,hj,five_folded _,out]
    apply at_excludes_plane 2 ds p 0 hz
    intro i
    have hd : D (ds i) := by simpa [D,normalized,ds,flip_twice] using hr i
    have hm := (bits (code (ds i))).mpr (by simpa only [row_code] using hd)
    have good := subset_bits hp hm
    simpa [maskOf_spec,supports] using good
  · obtain ⟨r,hr,hk⟩ := List.any_eq_true.mp obs
    obtain ⟨k,_,hvk⟩ := List.any_eq_true.mp hk
    have mask : SmallMask r ∨ r = 106 := by
      simp [baseMasks] at hr
      unfold SmallMask
      grind
    refine ⟨r,mask,rename k,?_⟩
    intro x hx
    have v := List.all_eq_true.mp hvk (code x) (List.mem_finRange _)
    change r.testBit (code x).val = true at hx
    simp only [hx,Bool.not_true,Bool.false_or,row_code] at v
    have := (bits _).mp v
    simpa only [row_code] using this

private theorem complementary_win {n} {f : Op n} (h : KLaws (Wins f)) {x : Tuple n} (lose : f x = false) :
    f (fun i => !(x i)) = true := by
  classical
  have loss : ¬Wins f (support x) := by simp [Wins,lose]
  have win : Wins f (compl (support x)) := by
    apply Classical.byContradiction
    intro hl
    have no := h.mergeLoss _ (compl (support x)) (fun _ hh => hh.2 hh.1) loss hl
    have e : union (support x) (compl (support x)) = allR := set_ext fun _ => iff_true_intro (Classical.em _)
    exact no (e ▸ h.full)
  have e : assignment (compl (support x)) = fun i => !(x i) := by
    funext i
    rw [assignment_compl,assignment_support]
  simpa only [Wins,e] using win

theorem normalize_preservation {n} {f : Op n} {R : Rel 3} {b : Tuple 3}
    (h : KLaws (Wins f)) (pres : Preserves f R (Avoid b)) :
    Preserves f (normalized R b) positiveOR := by
  classical
  intro rows hr
  apply Classical.byContradiction
  intro no
  have loss (j) : f (fun i => rows i j) = false :=
    Bool.eq_false_iff.mpr (fun good => no ⟨j,good⟩)
  apply pres (fun i => flipTuple b (rows i)) hr
  funext j
  cases hj : b j
  · simpa [flipTuple,hj] using loss j
  · simpa [flipTuple,hj] using complementary_win h (loss j)

theorem dual_preservation {n} {f : Op n} {R : Rel 3} {b : Tuple 3}
    (pres : Preserves f R (Avoid b)) :
    Preserves (dualOp f) (fun x => R (fun j => !(x j))) (Avoid (fun j => !(b j))) := by
  intro rows hr eq
  apply pres (fun i j => !(rows i j)) hr
  funext j
  have e := congrFun eq j
  change (!(f (fun i => !(rows i j)))) = !(b j) at e
  simpa using congrArg Bool.not e

theorem dual_normalized {R : Rel 3} {b : Tuple 3} :
    normalized (fun x => R (fun j => !(x j))) (fun j => !(b j)) = normalized R b := by
  funext x
  apply congrArg R
  funext j
  cases a : x j <;> cases c : b j <;> simp [flipTuple,a,c]

theorem restrict_to_pattern {D : Rel 3} {n} {f : Op n} (h : ContainsObstruction D)
    (pres : Preserves f D positiveOR) :
    ∃ r, (SmallMask r ∨ r = 106) ∧ Preserves f (cubeRel r) positiveOR := by
  obtain ⟨r,rm,π,inc⟩ := h
  refine ⟨r,rm,?_⟩
  intro rows hr
  obtain ⟨j,hj⟩ := pres (fun i => rows i ∘ π) (fun i => inc _ (hr i))
  exact ⟨π j,hj⟩

end Paper1Lean
