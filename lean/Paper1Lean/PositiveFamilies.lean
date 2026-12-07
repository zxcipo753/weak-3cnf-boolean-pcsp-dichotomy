import Paper1Lean.CubeCover

namespace Paper1Lean
open Cube

theorem total_add {n} (f g : Fin n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem total_const (n a : Nat) : total (fun _ : Fin n => a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.succ_mul,Nat.add_comm]

theorem total_scale {n} (d : Nat) (f : Fin n → Nat) :
    total (fun i => d*f i) = d * total f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.mul_add]

theorem total_mono {n} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

private theorem total_select {n} (b : Bool) (f : Fin n → Nat) :
    total (fun i => if b then f i else 0) = if b then total f else 0 := by
  cases b <;> simp [total_const]

def misses {n} (b : Bool) (x : Tuple n) := total fun i => (x i ^^ b).toNat

theorem misses_false {n} (x : Tuple n) : misses false x = ones x := by
  simp [misses,ones]

theorem misses_true {n} (x : Tuple n) : misses true x + ones x = n := by
  unfold misses ones
  rw [←total_add]
  have e : (fun i => (x i ^^ true).toNat + (x i).toNat) = fun _ => 1 := by
    funext i; cases x i <;> rfl
  rw [e,total_const,Nat.mul_one]

def selectedSum (p : Plane) (a : Fin 3 → Nat) :=
  (if row p.mask 0 then a 0 else 0) + (if row p.mask 1 then a 1 else 0) +
  (if row p.mask 2 then a 2 else 0)

theorem distance_sum {n} (p : Plane) (b : V) (rows : Fin n → Tuple 3) :
    total (fun i => distance p.mask b (code (rows i))) =
      selectedSum p (fun j => misses (row b j) (fun i => rows i j)) := by
  simp only [distance, row_code,total_add,total_select,selectedSum,misses]

private theorem selected_mono (p : Plane) {a c : Fin 3 → Nat} (h : ∀ j, a j ≤ c j) :
    selectedSum p a ≤ selectedSum p c := by
  have sel (j : Fin 3) : (if row p.mask j then a j else 0) ≤
      (if row p.mask j then c j else 0) := by split <;> simp [h]
  exact Nat.add_le_add (Nat.add_le_add (sel 0) (sel 1)) (sel 2)

private theorem selected_lt {F} (p : Plane) (hp : p ∈ planes F) {a c : Fin 3 → Nat}
    (h : ∀ j, a j < c j) : selectedSum p a < selectedSum p c := by
  have nonzero (F : Family) : (planes F).all (fun q => row q.mask 0 || row q.mask 1 || row q.mask 2) := by
    cases F <;> decide
  have hn := List.all_eq_true.mp (nonzero F) p hp
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  cases e : row p.mask 0 <;> cases f : row p.mask 1 <;> cases g : row p.mask 2 <;>
    simp [selectedSum,e,f,g] at hn ⊢ <;> omega

private theorem selected_scale (p : Plane) (q : Nat) (a : Fin 3 → Nat) :
    selectedSum p (fun i => q * a i) = q * selectedSum p a := by
  have e (i : Fin 3) : (if row p.mask i then q*a i else 0) = q*(if row p.mask i then a i else 0) := by
    split <;> simp
  simp [selectedSum,e,Nat.mul_add]

private theorem threshold_transfer {F : Family} {R S : Rel 3} (h : Preserves F.op R S)
    (kind : F = .majority ∨ F = .low ∨ F = .high) {n} (f : Op n)
    (strict : ∀ x, denominator F * misses (f x) x <
      n * (if f x then denominator F - numerator F else numerator F)) :
    Preserves f R S := by
  classical
  intro rows hr
  let y : Tuple 3 := fun j => f (fun i => rows i j)
  let b := code y
  have ey : row b = y := row_code y
  apply Classical.byContradiction
  intro hy
  obtain ⟨p,hp,supp⟩ := separator_of_preserves h b (by rwa [ey])
  have bound (i) : budget F p.mask b ≤ denominator F * distance p.mask b (code (rows i)) := by
    have hi := supp _ (hr i)
    rcases kind with rfl|rfl|rfl <;> simpa [supports] using hi
  have lower := total_mono _ _ bound
  rw [total_const,total_scale,distance_sum] at lower
  have upper := selected_lt p hp (a := fun j => denominator F * misses (row b j) (fun i => rows i j))
    (c := fun j => n * cap F b j) (by intro j; simpa [cap,ey,y] using strict (fun i => rows i j))
  rw [selected_scale,selected_scale] at upper
  exact (Nat.not_lt_of_ge lower) upper

theorem preserves_M3_imp_all_Maj {R S : Rel 3} (h : Preserves M₃ R S) (k : Nat) :
    Preserves (Maj k) R S := by
  apply threshold_transfer (F := .majority) h (Or.inl rfl)
  intro x
  have h1 := misses_true x
  simp only [Maj,denominator,numerator]
  by_cases he : k < ones x <;> simp [he,misses_false] <;> omega

theorem preserves_L3_imp_third_threshold {R S : Rel 3} (h : Preserves L₃ R S)
    {n} (tie : n % 3 ≠ 0) : Preserves (@Third n) R S := by
  apply threshold_transfer (F := .low) h (Or.inr (Or.inl rfl))
  intro x
  have h1 := misses_true x
  simp only [Third,denominator,numerator]
  by_cases he : n < 3*ones x <;> simp [he,misses_false] <;> omega

theorem preserves_H3_imp_two_thirds_threshold {R S : Rel 3} (h : Preserves H₃ R S)
    {n} (tie : n % 3 ≠ 0) : Preserves (@TwoThirds n) R S := by
  apply threshold_transfer (F := .high) h (Or.inr (Or.inr rfl))
  intro x
  have h1 := misses_true x
  simp only [TwoThirds,denominator,numerator]
  by_cases he : 2*n ≤ 3*ones x <;> simp [he,misses_false] <;> omega

private theorem total_odd {n} (g : Fin n → Nat) (h : ∀ i, g i % 2 = 1) :
    total g % 2 = n % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih _ (fun i => h i.succ)
    have hh := h 0
    change (g 0 + total (fun i => g i.succ)) % 2 = (n+1) % 2
    rw [Nat.add_mod,hh,ht,Nat.add_comm 1,Nat.mod_add_mod]

theorem preserves_P3_imp_all_Parity {R S : Rel 3} (h : Preserves P₃ R S) (k : Nat) :
    Preserves (Parity k) R S := by
  classical
  intro rows hr
  let y : Tuple 3 := fun j => Parity k (fun i => rows i j)
  let b := code y
  have ey : row b = y := row_code y
  apply Classical.byContradiction
  intro hy
  obtain ⟨p,_,supp⟩ := separator_of_preserves (F := .parity) h b (by rwa [ey])
  have odd := total_odd (fun i => distance p.mask b (code (rows i))) (by
    intro i; simpa [supports] using supp _ (hr i))
  rw [distance_sum] at odd
  have even (j) : misses (row b j) (fun i => rows i j) % 2 = 0 := by
    let x := fun i => rows i j
    have ht := misses_true x
    change misses (row b j) x % 2 = 0
    rw [ey]
    change misses (decide (ones x % 2 = 1)) x % 2 = 0
    by_cases e : ones x % 2 = 1 <;> simp [e,misses_false] <;> omega
  have ev (j) : (if row p.mask j then misses (row b j) (fun i => rows i j) else 0) % 2 = 0 := by
    split <;> simp [even]
  have := ev 0; have := ev 1; have := ev 2
  dsimp only [selectedSum] at odd
  omega

theorem at_excludes_plane (k : Nat) (rows : Fin (k+1+k) → Tuple 3) (p : Plane) (b : V)
    (ey : row b = fun j => AT k (fun i => rows i j))
    (rule : ∀ i, distance p.mask b (code (rows i)) = p.level ∧ 0 < p.level) : False := by
  let pos := fun i : Fin (k+1) => rows (i.castAdd k)
  let neg := fun i : Fin k => rows (i.natAdd (k+1))
  have posLevel := (rule (0 : Fin (k+1+k))).2
  have eqP : (fun i => distance p.mask b (code (pos i))) = fun _ => p.level :=
    funext fun i => (rule (i.castAdd k)).1
  have eqN : (fun i => distance p.mask b (code (neg i))) = fun _ => p.level :=
    funext fun i => (rule (i.natAdd (k+1))).1
  have le (j) : misses (row b j) (fun i => pos i j) ≤ misses (row b j) (fun i => neg i j) := by
    rw [ey]
    let a := fun i => pos i j
    let c := fun i => neg i j
    change misses (decide (ones c < ones a)) a ≤ misses (decide (ones c < ones a)) c
    have := misses_true a; have := misses_true c
    by_cases e : ones c < ones a <;> simp [e,misses_false] <;> omega
  have hl := selected_mono p le
  rw [←distance_sum,←distance_sum,eqP,eqN,total_const,total_const,Nat.succ_mul] at hl
  omega

theorem preserves_T5_imp_all_AT {R S : Rel 3} (h : Preserves T₅ R S) (k : Nat) :
    Preserves (AT k) R S := by
  classical
  intro rows hr
  let y : Tuple 3 := fun j => AT k (fun i => rows i j)
  let b := code y
  have ey : row b = y := row_code y
  apply Classical.byContradiction
  intro hy
  obtain ⟨p,_,supp⟩ := separator_of_preserves (F := .alternating) h b (by rwa [ey])
  have rule (i) : distance p.mask b (code (rows i)) = p.level ∧ 0 < p.level := by
    simpa [supports] using supp _ (hr i)
  exact at_excludes_plane k rows p b ey rule

end Paper1Lean
