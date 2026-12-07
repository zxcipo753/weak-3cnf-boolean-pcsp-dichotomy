import Paper1Lean.ClauseReduction

namespace Paper1Lean

def AND₃ (x : Tuple 3) := x 0 && x 1 && x 2
def OR₃ (x : Tuple 3) := x 0 || x 1 || x 2
def M₃ (x : Tuple 3) := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)
def P₃ (x : Tuple 3) := (x 0 ^^ x 1) ^^ x 2
def L₃ (x : Tuple 3) := x 0 || (x 1 && x 2)
def H₃ (x : Tuple 3) := x 0 && (x 1 || x 2)
def T₅ (x : Tuple 5) := decide ((x 3).toNat + (x 4).toNat <
  (x 0).toNat + (x 1).toNat + (x 2).toNat)

def AND {n} (x : Tuple n) := (List.finRange n).all x
def OR {n} (x : Tuple n) := (List.finRange n).any x
def total : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)
def ones {n} (x : Tuple n) := total (fun i => (x i).toNat)
def Maj (k : Nat) : Op (2*k+1) := fun x => decide (k < ones x)
def Parity (k : Nat) : Op (2*k+1) := fun x => decide (ones x % 2 = 1)
def Third {n} (x : Tuple n) := decide (n < 3 * ones x)
def TwoThirds {n} (x : Tuple n) := decide (2*n ≤ 3 * ones x)
def AT (k : Nat) : Op (k+1+k) := fun x =>
  decide (ones (fun i : Fin k => x (i.natAdd (k+1))) <
          ones (fun i : Fin (k+1) => x (i.castAdd k)))

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by decide +revert

/-- Each output coordinate of a meet has a row attaining it. -/
theorem preserves_AND3_imp_all_AND {R S : Rel 3} (h : Preserves AND₃ R S)
    {n} (hn : 0 < n) : Preserves (@AND n) R S := by
  classical
  intro rows hr
  let y := fun j => AND (fun i => rows i j)
  have all1 (j) : y j = true ↔ ∀ i, rows i j = true := by
    simp [y,AND,List.all_eq_true,List.mem_finRange]
  have hit (j) : ∃ i, rows i j = y j := by
    cases e : y j with
    | true => exact ⟨⟨0,hn⟩,(all1 j).mp e _⟩
    | false =>
      apply Classical.byContradiction
      intro no
      have ht := (all1 j).mpr fun i => by cases h : rows i j <;> simp_all
      simp_all
  let a := fun j => (hit j).choose
  have he (j) := (hit j).choose_spec
  have out (j) : AND₃ (fun i => rows (a i) j) = y j := by
    cases e : y j with
    | true => simp [AND₃,(all1 j).mp e]
    | false =>
      have hz : rows (a j) j = false := (he j).trans e
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [AND₃,hz]
  have hh := h (rows ∘ a) (fun i => hr _)
  change S (fun j => AND₃ (fun i => rows (a i) j)) at hh
  simpa only [out] using hh

theorem preserves_OR3_imp_all_OR {R S : Rel 3} (h : Preserves OR₃ R S)
    {n} (hn : 0 < n) : Preserves (@OR n) R S := by
  classical
  intro rows hr
  let y := fun j => OR (fun i => rows i j)
  have some1 (j) : y j = true ↔ ∃ i, rows i j = true := by
    simp [y,OR,List.any_eq_true,List.mem_finRange]
  have all0 (j) (e : y j = false) (i) : rows i j = false := by
    cases he : rows i j with
    | false => rfl
    | true => have := (some1 j).mpr ⟨i,he⟩; simp_all
  have hit (j) : ∃ i, rows i j = y j := by
    cases e : y j with
    | true => exact (some1 j).mp e
    | false => exact ⟨⟨0,hn⟩,all0 j e _⟩
  let a := fun j => (hit j).choose
  have he (j) := (hit j).choose_spec
  have out (j) : OR₃ (fun i => rows (a i) j) = y j := by
    cases e : y j with
    | false => simp [OR₃,all0 j e]
    | true =>
      have hz : rows (a j) j = true := (he j).trans e
      rcases fin3_cases j with rfl | rfl | rfl <;> simp [OR₃,hz]
  have hh := h (rows ∘ a) (fun i => hr _)
  change S (fun j => OR₃ (fun i => rows (a i) j)) at hh
  simpa only [out] using hh

end Paper1Lean
