import Paper1Lean.MainDichotomy

namespace Paper1Lean
open Cube

/-- Five ternary symbols. The last three use dummy columns for the two pins and disequality. -/
abbrev mixedSignature : Signature := ⟨5,fun _ => 3⟩

def mixedStrong (i : Fin 5) : Rel 3 := match i.val with
  | 0 => cubeRel 22 | 1 => cubeRel 106 | 2 => fun x => x 0 = false
  | 3 => fun x => x 0 = true | _ => fun x => x 0 ≠ x 1

def mixedWeak (i : Fin 5) : Rel 3 := if i.val < 2 then positiveOR else mixedStrong i

private theorem nonzero_rows (r : Nat) (e : r = 22 ∨ r = 106) (x : Tuple 3) :
    cubeRel r x → positiveOR x := by
  have law : ∀ v : V, (22 : Nat).testBit v.val || (106 : Nat).testBit v.val →
      ∃ j, row v j = true := by decide
  intro hr
  obtain ⟨j,h⟩ := law (code x) (by rcases e with rfl|rfl <;> simp_all [cubeRel])
  exact ⟨j,by simpa only [row_code] using h⟩

private theorem mixed_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

abbrev mixedTemplate : Template where
  signature := mixedSignature
  strong := mixedStrong
  weak := mixedWeak
  promise := ⟨id,by
    intro i x hx
    rcases mixed_cases i with rfl|rfl|rfl|rfl|rfl
    · exact nonzero_rows _ (Or.inl rfl) x hx
    · exact nonzero_rows _ (Or.inr rfl) x hx
    all_goals exact hx⟩

theorem every_ternary_relation_cnf (S : Rel 3) :
    ∃ cs : List (Clause 3), ∀ x, S x ↔ ∀ c ∈ cs, c.Holds x := by
  classical
  let bad := (List.finRange 8).filter fun v => decide (¬S (row v))
  refine ⟨bad.map (fun v => .ternary id (row v)),fun x => ⟨?_,?_⟩⟩
  · intro hx c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    have no : ¬S (row v) := by simpa [bad,List.mem_finRange] using hv
    exact (literals_iff_avoid _ x).mpr (fun eq => no (eq ▸ hx))
  · intro hall
    apply Classical.byContradiction
    intro no
    have hmem : code x ∈ bad := by simp [bad,List.mem_finRange,row_code,no]
    have hh := hall (.ternary id (row (code x))) (List.mem_map.mpr ⟨code x,hmem,rfl⟩)
    exact (literals_iff_avoid _ x).mp hh (row_code x).symm

theorem mixed_control_pol {d} (hd : 2 ≤ d) : Pol mixedTemplate (d+1) (@control d) := by
  refine ⟨by omega,fun i => ?_⟩
  have idem := control_idempotent (by omega : 0 < d)
  rcases mixed_cases i with rfl|rfl|rfl|rfl|rfl
  · exact control_preserves (Or.inl rfl)
  · exact control_preserves (Or.inr rfl)
  · intro rows hr
    change control (fun i => rows i 0) = false
    have e : (fun i => rows i 0) = fun _ => false := funext hr
    rw [e]; exact idem false
  · intro rows hr
    change control (fun i => rows i 0) = true
    have e : (fun i => rows i 0) = fun _ => true := funext hr
    rw [e]; exact idem true
  · intro rows hr
    have he : (fun i => rows i 1) = fun i => !(rows i 0) := by
      funext i
      have ne : rows i 0 ≠ rows i 1 := hr i
      cases h : rows i 0 <;> cases k : rows i 1 <;> simp_all
    change control (fun i => rows i 0) ≠ control (fun i => rows i 1)
    rw [he,control_folded]; simp

theorem mixed_template_folded : FoldedTemplate mixedTemplate := by
  intro n f hf x
  let rows (i : Fin n) := triple (x i) (!(x i)) false
  have hr (i) : mixedStrong 4 (rows i) := by
    change x i ≠ !(x i)
    cases x i <;> decide
  have ne := hf.2 4 rows hr
  change f x ≠ f (fun i => !(x i)) at ne
  cases a : f x <;> cases b : f (fun i => !(x i)) <;> simp_all

private theorem pins_force_identity (d : Bool → Bool) (h : Hom mixedTemplate.strong mixedTemplate.weak d) :
    d = id := by
  have a := h 2 (fun _ => false) rfl
  have b := h 3 (fun _ => true) rfl
  funext x; cases x
  exact a
  exact b

theorem mixed_template_hard :
    Weak3CNF mixedTemplate ∧ ¬ConstantBranch mixedTemplate ∧
    ¬FiniteTestBranch mixedTemplate FoldedTest := by
  refine ⟨fun i => every_ternary_relation_cnf _,?_,?_⟩
  · rintro ⟨b,hom⟩
    have eq := pins_force_identity _ hom
    have h0 := congrFun eq false; have h1 := congrFun eq true
    cases b <;> contradiction
  · rintro ⟨h,hom,w,hw,pres⟩
    have eq := congrFun (pins_force_identity _ hom) false
    cases h
    · rcases hw with rfl|rfl|rfl
      · let rows := fun i : Fin 3 => row (triple 1 2 4 i)
        have out := pres.2 0 rows (by exact (by unfold cubeRel; decide : ∀ i : Fin 3, cubeRel 22 (row (triple 1 2 4 i))))
        exact (by decide : ¬∃ j : Fin 3, swap false (M₃ (fun i => row (triple 1 2 4 i) j)) = true) out
      · let rows := fun i : Fin 3 => row (triple 3 5 6 i)
        have out := pres.2 1 rows (by exact (by unfold cubeRel; decide : ∀ i : Fin 3, cubeRel 106 (row (triple 3 5 6 i))))
        exact (by decide : ¬∃ j : Fin 3, swap false (P₃ (fun i => row (triple 3 5 6 i) j)) = true) out
      · let rows := fun i : Fin 5 => row (sampleRows .alternating [1,1,6,3,5] i)
        have out := pres.2 1 rows (by exact (by unfold cubeRel; decide : ∀ i : Fin 5, cubeRel 106 (row (sampleRows .alternating [1,1,6,3,5] i))))
        exact (by decide : ¬∃ j : Fin 3, swap false (T₅ (fun i => row (sampleRows .alternating [1,1,6,3,5] i) j)) = true) out
    · contradiction

end Paper1Lean
