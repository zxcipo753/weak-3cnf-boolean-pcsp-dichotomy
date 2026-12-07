import Paper1Lean.Games

namespace Paper1Lean
open BooleanPromise

def NandLaw {n} (W : SetN n → Prop) := ∀ X Y, W X ∨ W Y ∨ W (compl (meet X Y))

private def label {n} (u : Fin 7 → Fin n) (i : Fin n) : Fin 7 :=
  if i = u 0 then 0 else if i = u 1 then 1 else if i = u 2 then 2 else
  if i = u 3 then 3 else if i = u 4 then 4 else if i = u 5 then 5 else 6

private theorem label_pick {n} {u : Fin 7 → Fin n} (inj : ∀ i j, u i = u j ↔ i = j)
    (k : Fin 7) : label u (u k) = k := by
  simp only [label,inj]
  exact (by decide : ∀ k : Fin 7, (if k = 0 then 0 else if k = 1 then 1 else
    if k = 2 then 2 else if k = 3 then 3 else if k = 4 then 4 else if k = 5 then 5 else 6) = k) k

private theorem first_pair {n} (u : Fin 7 → Fin n) (i : Fin n) :
    (3 : Mask).getLsbD (label u i).val = true ↔ i = u 0 ∨ i = u 1 := by
  have bits : ∀ a b c d e f : Bool,
      let k : Fin 7 := if a then 0 else if b then 1 else if c then 2 else
        if d then 3 else if e then 4 else if f then 5 else 6
      (3 : Mask).getLsbD k.val = true ↔ a = true ∨ b = true := by decide
  simpa only [decide_eq_true_eq,label] using bits (decide (i = u 0)) (decide (i = u 1))
    (decide (i = u 2)) (decide (i = u 3)) (decide (i = u 4)) (decide (i = u 5))

noncomputable def sliceSet {n} (W : SetN n → Prop) (u : Fin 7 → Fin n)
    (p : Mask) (s : SetN n) : SetN n := by
  classical
  exact fun i => if W (single i) then p.getLsbD (label u i).val = true else s i

private theorem slice_game {n W} (h : @KLaws n W) (nand : NandLaw W)
    (u : Fin 7 → Fin n) (pos : ∀ k, W (single (u k)))
    (inj : ∀ i j, u i = u j ↔ i = j) :
    NandGame (fun p s => W (sliceSet W u p s)) := by
  classical
  let G := sliceSet W u
  have sep (p q : Mask) (s t : SetN n) (hp : p &&& q = 0) (hs : Separate s t) :
      Separate (G p s) (G q t) := by
    intro i
    by_cases e : W (single i)
    · have z := congrArg (fun m : Mask => m.getLsbD (label u i).val) hp
      simpa [G,sliceSet,e,BitVec.getLsbD_and] using z
    · simpa [G,sliceSet,e] using hs i
  have join (p q : Mask) (s t : SetN n) :
      union (G p s) (G q t) = G (p ||| q) (union s t) := set_ext fun i => by
    by_cases e : W (single i) <;> simp [G,sliceSet,e,union]
  have neg (p : Mask) (s : SetN n) : compl (G p s) = G (~~~p) (compl s) := set_ext fun i => by
    have lt := (label u i).isLt
    by_cases e : W (single i) <;> simp [G,sliceSet,e,compl,lt]
  have inter (p q : Mask) (s t : SetN n) : meet (G p s) (G q t) = G (p &&& q) (meet s t) :=
    set_ext fun i => by
      by_cases e : W (single i) <;> simp [G,sliceSet,e,meet]
  constructor
  · intro p hp
    apply h.positive_win
    · intro i hi
      apply Classical.byContradiction
      intro hn
      simp [sliceSet,hn,emptyR] at hi
    · have bit (m : Mask) : m ≠ 0 → ∃ i : Fin 7, m.getLsbD i.val = true := by decide +revert
      obtain ⟨i,hi⟩ := bit p hp
      exact ⟨u i,by simp [sliceSet,pos,label_pick inj,hi]⟩
  · intro p s t sub wt
    apply h.monotone (Y := G p s) (X := G p t) _ wt
    intro i
    exact ⟨fun hi => by simp [G,sliceSet,hi],fun hn => by simpa [G,sliceSet,hn] using sub i⟩
  · intro p q s t hp hs hx hy
    have hh := h.partition _ _ (sep p q s t hp hs) hx hy
    rwa [join,neg] at hh
  · intro p q s t hp hs hx hy
    have hh := h.mergeWin _ _ (sep p q s t hp hs) hx hy
    rwa [join] at hh
  · intro p q s t
    have hh := nand (G p s) (G q t)
    rwa [inter,neg] at hh

def PairControls {n} (f : Op n) (a b j : Fin n) :=
  ∀ s : SetN n, Wins f (fun i => (i = a ∨ i = b) ∨ (¬Wins f (single i) ∧ s i)) ↔ ¬s j

theorem large_nand_certificates {n} {f : Op n} (h : KLaws (Wins f)) (nand : NandLaw (Wins f))
    (large : 7 ≤ (positives (Wins f)).length) :
    ∃ a b j : Fin n, a ≠ b ∧ PairControls f a b j ∧ (∀ k, PairControls f a b k → k = j) ∧
      HasCert f false 4 ∧ HasCert f true 3 := by
  classical
  let W := Wins f
  let I := positives W
  let u := fun k : Fin 7 => I[k.val]'(by dsimp [I,W]; omega)
  have pos (k) : W (single (u k)) := (mem_positives _ _).mp (List.getElem_mem _)
  have inj (i j) : u i = u j ↔ i = j := (List.getElem_inj (positives_nodup W)).trans Fin.ext_iff.symm
  obtain ⟨j,hj⟩ := nand_pair_control (List.finRange n) List.mem_finRange (slice_game h nand u pos inj)
  change ∀ s, W (sliceSet W u 3 s) ↔ ¬s j at hj
  have pair (s : SetN n) : sliceSet W u 3 s = (fun i => (i = u 0 ∨ i = u 1) ∨ (¬W (single i) ∧ s i)) :=
    set_ext fun i => by
      by_cases hi : W (single i)
      · simp only [sliceSet,hi,if_true,first_pair,not_true_eq_false,false_and,or_false]
      · have e (k) : i ≠ u k := fun eq => hi (eq ▸ pos k)
        simp [sliceSet,hi,e]
  have ctrl : PairControls f (u 0) (u 1) j := by
    intro s
    change W _ ↔ _
    simpa only [pair] using hj s
  have negative : ¬W (single j) := by
    intro win
    have he : sliceSet W u 3 (single j) = sliceSet W u 3 emptyR := set_ext fun i => by
      by_cases eq : i = j
      · subst i; simp [sliceSet,win]
      · simp [sliceSet,single,emptyR,eq]
    have good := (hj emptyR).mpr (fun h => h)
    rw [←he] at good
    exact (hj (single j)).mp good rfl
  have ne (k) : u k ≠ j := fun e => negative (e ▸ pos k)
  have diff (i k : Fin 7) : u i ≠ u k ↔ i ≠ k := not_congr (inj i k)
  have win (X : SetN n) (a : X (u 0)) (b : X (u 1)) (c : ¬X j) : W X := by
    let s := compl (single j)
    have ws := (hj s).mpr (fun no => no rfl)
    apply h.monotone (X := sliceSet W u 3 s) _ ws
    intro i
    constructor
    · intro hi hx
      change W (single i) at hi
      have v := (first_pair u i).mp (by simpa [sliceSet,hi] using hx)
      rcases v with rfl|rfl <;> assumption
    · intro hi hx
      change ¬W (single i) at hi
      simp only [sliceSet,hi,if_false]
      exact fun (eq : i = j) => c (eq ▸ hx)
  have lose (X : SetN n) (a : ¬X (u 0)) (b : ¬X (u 1)) (p : ¬X (u 2)) (c : X j) : ¬W X := by
    let Y := fun i => ¬X i ∧ i ≠ u 2
    have wy := win Y ⟨a,(diff 0 2).mpr (by decide)⟩ ⟨b,(diff 1 2).mpr (by decide)⟩ (fun h => h.1 c)
    have hd : Separate Y (single (u 2)) := fun _ h => h.1.2 h.2
    have no := h.partition Y (single (u 2)) hd wy (pos 2)
    have he : compl (union Y (single (u 2))) = X := set_ext fun i => by
      simp only [compl,union,Y,single]; grind
    rwa [he] at no
  refine ⟨u 0,u 1,j,(diff 0 1).mpr (by decide),ctrl,?_,?_,?_⟩
  · intro k hk
    apply Classical.byContradiction
    intro hn
    have win := (ctrl (single k)).mpr (fun (eq : j = k) => hn eq.symm)
    exact (hk (single k)).mp win rfl
  · let a : Tuple n := fun i => decide (i = j)
    refine ⟨[u 0,u 1,u 2,j],a,by simp,⟨by simp [inj,ne],?_⟩⟩
    intro x hx
    have off (k : Fin 7) (hk : u k ∈ [u 0,u 1,u 2,j]) : ¬support x (u k) := by
      simp [support,hx _ hk,a,ne]
    have on : support x j := by simp [support,hx j (by simp),a]
    have no := lose (support x) (off 0 (by simp)) (off 1 (by simp)) (off 2 (by simp)) on
    simpa [W,Wins] using no
  · let a : Tuple n := fun i => decide (i ≠ j)
    refine ⟨[u 0,u 1,j],a,by simp,⟨by simp [inj,ne],?_⟩⟩
    intro x hx
    have on (k : Fin 7) (hk : u k ∈ [u 0,u 1,j]) : support x (u k) := by
      simp [support,hx _ hk,a,ne]
    have off : ¬support x j := by simp [support,hx j (by simp),a]
    simpa [W,Wins] using win (support x) (on 0 (by simp)) (on 1 (by simp)) off

end Paper1Lean
