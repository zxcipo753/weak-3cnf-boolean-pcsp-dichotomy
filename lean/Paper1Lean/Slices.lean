import Std

/- The finite negative-coordinate argument in the NAND case. The four slices
   come from three disjoint positive pairs A, B, C and the union A ∪ B. -/
namespace BooleanPromise

abbrev Region (ι : Type) := ι → Prop
def union {ι : Type} (s t : Region ι) : Region ι := fun i => s i ∨ t i
def compl {ι : Type} (s : Region ι) : Region ι := fun i => ¬s i
def single {ι : Type} (i : ι) : Region ι := fun j => j = i
def Separate {ι : Type} (s t : Region ι) := ∀ i, ¬(s i ∧ t i)
def Down {ι : Type} (g : Region ι → Prop) :=
  ∀ s t, (∀ i, s i → t i) → g t → g s
def Covers {ι : Type} (g : Region ι → Prop) := ∀ s, g s ∨ g (compl s)
def Opposed {ι : Type} (g h : Region ι → Prop) :=
  ∀ s, (¬ (g s ∧ h (compl s))) ∧ (¬ (h s ∧ g (compl s)))

theorem coherent {ι : Type} {g h : Region ι → Prop}
    (cg : Covers g) (ch : Covers h) (cross : Opposed g h) (s : Region ι) :
    (g s ↔ h s) ∧ (g s ↔ ¬g (compl s)) := by
  have a := cg s
  have b := ch s
  have c := cross s
  grind

theorem controlled {ι : Type} (coords : List ι) (exhaust : ∀ i, i ∈ coords)
    (a b c u : Region ι → Prop)
    (ca : Covers a) (cb : Covers b) (cc : Covers c) (cu : Covers u)
    (ab : Opposed a b) (ac : Opposed a c) (uc : Opposed u c)
    (empty : a (fun _ => False)) (down : Down a)
    (join : ∀ s t, Separate s t → a s → b t → u (union s t)) :
    ∃ j, ∀ s, a s ↔ ¬s j := by
  classical
  have add (s t : Region ι) (hs : a s) (ht : a t) : a (union s t) := by
    let s' : Region ι := fun i => s i ∧ ¬t i
    have hsmall : a s' := down s' s (fun _ h => h.1) hs
    have sep : Separate s' t := fun _ h => h.1.2 h.2
    have eqU : union s' t = union s t := by
      funext i
      apply propext
      change ((s i ∧ ¬t i) ∨ t i) ↔ (s i ∨ t i)
      grind
    have h := join s' t sep hsmall ((coherent ca cb ab t).1.mp ht)
    rw [eqU] at h
    exact (coherent ca cc ac _).1.mpr ((coherent cu cc uc _).1.mp h)
  have whole : ¬a (fun _ => True) := by
    have h := (coherent ca cb ab (fun _ => False)).2.mp empty
    have e : compl (fun _ : ι => False) = (fun _ => True) := by
      funext i
      apply propext
      change (¬False) ↔ True
      simp
    exact e ▸ h
  have bad : ∃ j, ¬a (single j) := by
    apply Classical.byContradiction
    intro noBad
    have one (j : ι) : a (single j) := by grind
    have assemble (l : List ι) : a (fun i => i ∈ l) := by
      induction l with
      | nil => simpa using empty
      | cons j l ih =>
        have h := add (single j) (fun i => i ∈ l) (one j) ih
        have e : union (single j) (fun i => i ∈ l) = (fun i => i ∈ j :: l) := by
          funext i
          apply propext
          change (i = j ∨ i ∈ l) ↔ i ∈ j :: l
          simp
        exact e ▸ h
    exact whole (down _ _ (fun i _ => exhaust i) (assemble coords))
  obtain ⟨j,hj⟩ := bad
  refine ⟨j,fun s => ⟨?_,?_⟩⟩
  · intro hs hsj
    apply hj
    apply down (single j) s _ hs
    intro i hi
    change i = j at hi
    simpa [hi] using hsj
  · intro hsj
    have hcomp := (ca (single j)).resolve_left hj
    apply down s (compl (single j)) _ hcomp
    intro i hi heq
    change i = j at heq
    exact hsj (heq ▸ hi)

abbrev Mask := BitVec 7
abbrev Game (ι : Type) := Mask → Region ι → Prop
def emptyR {ι : Type} : Region ι := fun _ => False
def allR {ι : Type} : Region ι := fun _ => True
def meet {ι : Type} (s t : Region ι) : Region ι := fun i => s i ∧ t i

/- Partition the positive coordinates into seven nonempty groups, with the
   first six singletons. These are direct translations of the properties
   proved for K, and of the four allowed NAND rows. -/
structure NandGame {ι : Type} (w : Game ι) : Prop where
  positive : ∀ p, p ≠ 0 → w p emptyR
  decreasing : ∀ p, Down (w p)
  partition : ∀ p q s t, p &&& q = 0 → Separate s t → w p s → w q t →
    ¬w (~~~(p ||| q)) (compl (union s t))
  unionWin : ∀ p q s t, p &&& q = 0 → Separate s t → w p s → w q t →
    w (p ||| q) (union s t)
  nand : ∀ p q s t, w p s ∨ w q t ∨ w (~~~(p &&& q)) (compl (meet s t))

private theorem nandCover {ι : Type} {w : Game ι} (hw : NandGame w)
    (p q : Mask) (hp : p ≠ 0) (hq : q ≠ 0) (sep : p &&& q = 0) :
    Covers (w (p ||| q)) := by
  intro s
  let u := p ||| q
  have hempty : Separate (emptyR : Region ι) emptyR := fun _ h => h.1.elim
  have no := hw.partition p q emptyR emptyR sep hempty (hw.positive p hp) (hw.positive q hq)
  have disagree : ¬w (~~~u) allR := by
    have hfull : compl (union (emptyR : Region ι) emptyR) = allR := by
      funext i
      apply propext
      change (¬(False ∨ False)) ↔ True
      simp
    rwa [hfull] at no
  have hn := hw.nand u u s (compl s)
  have hx : compl (meet s (compl s)) = allR := by
    funext i
    apply propext
    change (¬(s i ∧ ¬s i)) ↔ True
    simp
  simp only [BitVec.and_self, hx] at hn
  exact hn.elim Or.inl (fun h => h.elim Or.inr (fun hbad => (disagree hbad).elim))

private theorem partitionOpposed {ι : Type} {w : Game ι} (hw : NandGame w)
    (p q : Mask) (sep : p &&& q = 0) (leftover : ~~~(p ||| q) ≠ 0) :
    Opposed (w p) (w q) := by
  classical
  have cross (x y : Mask) (hxy : x &&& y = 0) (hrest : ~~~(x ||| y) ≠ 0)
      (s : Region ι) : ¬ (w x s ∧ w y (compl s)) := by
    intro h
    have hd : Separate s (compl s) := fun _ h => h.2 h.1
    have no := hw.partition x y s (compl s) hxy hd h.1 h.2
    have he : compl (union s (compl s)) = emptyR := by
      funext i
      apply propext
      change (¬(s i ∨ ¬s i)) ↔ False
      simp
    rw [he] at no
    exact no (hw.positive _ hrest)
  intro s
  exact ⟨cross p q sep leftover s,
         cross q p (by rwa [BitVec.and_comm]) (by rwa [BitVec.or_comm]) s⟩

theorem nand_pair_control {ι : Type} (coords : List ι) (allCoords : ∀ i, i ∈ coords)
    {w : Game ι} (hw : NandGame w) :
    ∃ j, ∀ s, w 3 s ↔ ¬s j := by
  apply controlled coords allCoords (w 3) (w 12) (w 48) (w 15)
  · exact nandCover hw 1 2 (by decide) (by decide) (by decide)
  · exact nandCover hw 4 8 (by decide) (by decide) (by decide)
  · exact nandCover hw 16 32 (by decide) (by decide) (by decide)
  · exact nandCover hw 3 12 (by decide) (by decide) (by decide)
  · exact partitionOpposed hw 3 12 (by decide) (by decide)
  · exact partitionOpposed hw 3 48 (by decide) (by decide)
  · exact partitionOpposed hw 15 48 (by decide) (by decide)
  · exact hw.positive 3 (by decide)
  · exact hw.decreasing 3
  · exact fun s t h => hw.unionWin 3 12 s t (by decide) h

#print axioms coherent
#print axioms controlled
#print axioms nand_pair_control
end BooleanPromise
