import Std

namespace Paper1Lean

abbrev Tuple (r : Nat) := Fin r → Bool
abbrev Rel (r : Nat) := Tuple r → Prop
abbrev Op (n : Nat) := Tuple n → Bool

structure Signature where
  size : Nat
  arity : Fin size → Nat

abbrev Structure (σ : Signature) := (i : Fin σ.size) → Rel (σ.arity i)

def Hom {σ : Signature} (A B : Structure σ) (h : Bool → Bool) :=
  ∀ i x, A i x → B i (h ∘ x)

structure Template where
  signature : Signature
  strong : Structure signature
  weak : Structure signature
  promise : ∃ h, Hom strong weak h

inductive Clause (r : Nat) where
  | empty
  | ternary (scope : Fin 3 → Fin r) (sign : Tuple 3)

def Clause.Holds {r} : Clause r → Tuple r → Prop
  | .empty, _ => False
  | .ternary scope sign, x => ∃ j, (x (scope j) ^^ sign j) = true

def Weak3CNF (T : Template) := ∀ i, ∃ cs : List (Clause (T.signature.arity i)),
  ∀ x, T.weak i x ↔ ∀ c ∈ cs, c.Holds x

def Preserves {n r} (f : Op n) (R S : Rel r) :=
  ∀ rows : Fin n → Tuple r, (∀ i, R (rows i)) → S (fun j => f (fun i => rows i j))

def Pol (T : Template) (n : Nat) (f : Op n) :=
  0 < n ∧ ∀ i, Preserves f (T.strong i) (T.weak i)

def minor {n m} (f : Op n) (π : Fin n → Fin m) : Op m := fun x => f (x ∘ π)
def Folded {n} (f : Op n) := ∀ x, f (fun i => !(x i)) = !(f x)
def diag {n} (f : Op n) (b : Bool) := f (fun _ => b)
def Idempotent {n} (f : Op n) := ∀ b, diag f b = b

def Certifies {n} (f : Op n) (S : List (Fin n)) (a : Tuple n) (v : Bool) :=
  S.Nodup ∧ ∀ x, (∀ i ∈ S, x i = a i) → f x = v

def HasCert {n} (f : Op n) (v : Bool) (s : Nat) :=
  ∃ S a, S.length ≤ s ∧ Certifies f S a v

def TwoCerts {n} (f : Op n) (s : Nat) := HasCert f false s ∧ HasCert f true s

/-- Both assignments are supported within the same set of marked coordinates. -/
def SharedCerts {n} (f : Op n) (s : Nat) :=
  ∃ M : List (Fin n), M.length ≤ s ∧ ∃ A B a b,
    (∀ i ∈ A, i ∈ M) ∧ (∀ i ∈ B, i ∈ M) ∧ Certifies f A a false ∧ Certifies f B b true

theorem SharedCerts.twoCerts {n} {f : Op n} {s} (h : SharedCerts f s) : TwoCerts f s := by
  obtain ⟨_,hm,A,B,a,b,ha,hb,ca,cb⟩ := h
  exact ⟨⟨A,a,Nat.le_trans (ca.1.length_le_of_subset (fun _ => ha _)) hm,ca⟩,
         ⟨B,b,Nat.le_trans (cb.1.length_le_of_subset (fun _ => hb _)) hm,cb⟩⟩

def InjOn {α β : Type} (π : α → β) (S : List α) :=
  ∀ i ∈ S, ∀ j ∈ S, π i = π j → i = j

def HasInjectiveChoice (P : (n : Nat) → Op n → Prop) (bound : Nat) :=
  ∃ C : (n : Nat) → Op n → List (Fin n),
    (∀ n f, P n f → (C n f).length ≤ bound) ∧
    (∀ n m f (π : Fin n → Fin m), P n f → InjOn π (C n f) →
      ∃ i ∈ C n f, π i ∈ C m (minor f π))

theorem certificate_conflict {n} {f : Op n} {A B a b}
    (ha : Certifies f A a false) (hb : Certifies f B b true) :
    ∃ i ∈ A, i ∈ B ∧ a i ≠ b i := by
  classical
  apply Classical.byContradiction
  intro h
  let x : Tuple n := fun i => if i ∈ A then a i else b i
  have h0 := ha.2 x (by intro i hi; simp [x, hi])
  have h1 := hb.2 x (by
    intro i hi
    by_cases e : i ∈ A
    · have he : a i = b i := Classical.byContradiction fun k => h ⟨i,e,hi,k⟩
      simp [x,e,he]
    · simp [x,e])
  simp_all

private theorem minor_meets {n m} {f : Op n} {A B a b}
    (π : Fin n → Fin m) (hπ : InjOn π A)
    (ha : Certifies f A a false) (hb : Certifies (minor f π) B b true) :
    ∃ i ∈ A, π i ∈ B := by
  classical
  apply Classical.byContradiction
  intro disj
  let hit (j : Fin m) := ∃ i ∈ A, π i = j
  let x : Tuple m := fun j => if h : hit j then a h.choose else b j
  have h0 := ha.2 (x ∘ π) (by
    intro i hi
    have h : hit (π i) := ⟨i,hi,rfl⟩
    have e := hπ _ h.choose_spec.1 i hi h.choose_spec.2
    simp [x,h,e])
  have h1 := hb.2 x (by
    intro j hj
    have h : ¬hit j := by
      rintro ⟨i,hi,rfl⟩
      exact disj ⟨i,hi,hj⟩
    simp [x,h])
  change f (x ∘ π) = true at h1
  simp_all

theorem marks_suffice {P : (n : Nat) → Op n → Prop} {s}
    (marks : ∀ n (f : Op n), P n f → ∃ M : List (Fin n), M.length ≤ s ∧
      ∃ A B a b, (∀ i ∈ A, i ∈ M) ∧ (∀ i ∈ B, i ∈ M) ∧
        Certifies f A a false ∧ Certifies f B b true) :
    HasInjectiveChoice P s := by
  classical
  let C := fun n (f : Op n) => if h : P n f then (marks n f h).choose else List.finRange n
  refine ⟨C, ?_, ?_⟩
  · intro n f hf
    simpa [C,hf] using (marks n f hf).choose_spec.1
  · intro n m f π hf inj
    obtain ⟨A,B,a,b,hA,hB,ha,hb⟩ := (marks n f hf).choose_spec.2
    have sub (i) (hi : i ∈ A) : i ∈ C n f := by simpa [C,hf] using hA i hi
    by_cases hg : P m (minor f π)
    · obtain ⟨_,D,_,d,_,hD,_,hd⟩ := (marks m _ hg).choose_spec.2
      obtain ⟨i,hi,hj⟩ := minor_meets π (fun i hi j hj => inj i (sub i hi) j (sub j hj)) ha hd
      exact ⟨i,sub i hi,by simpa [C,hg] using hD _ hj⟩
    · obtain ⟨i,hi,_⟩ := certificate_conflict ha hb
      exact ⟨i,sub i hi,by simp [C,hg,List.mem_finRange]⟩

theorem two_sided_certs_give_injective_choice {P : (n : Nat) → Op n → Prop} {s}
    (certs : ∀ n f, P n f → TwoCerts f s) : HasInjectiveChoice P (2*s-1) := by
  apply marks_suffice
  intro n f hf
  obtain ⟨⟨A,a,As,ha⟩,⟨B,b,Bs,hb⟩⟩ := certs n f hf
  obtain ⟨j,hj,hk,_⟩ := certificate_conflict ha hb
  refine ⟨A ++ B.erase j, ?_, A,B,a,b,fun i hi => List.mem_append_left _ hi,?_,ha,hb⟩
  · rw [List.length_append,List.length_erase_of_mem hk]
    have := List.length_pos_of_mem hk
    omega
  · intro i hi
    by_cases e : i = j
    · subst i
      exact List.mem_append_left _ hj
    · exact List.mem_append_right _ ((List.mem_erase_of_ne e).mpr hi)

theorem folded_opposite_certificate {n} {f : Op n} {S a v}
    (fold : Folded f) (h : Certifies f S a v) :
    Certifies f S (fun i => !(a i)) (!v) := by
  refine ⟨h.1, ?_⟩
  intro x hx
  have k := h.2 (fun i => !(x i)) (by intro i hi; simp [hx i hi])
  rw [fold] at k
  cases e : f x <;> cases v <;> simp_all

theorem folded_cert_gives_injective_choice {P : (n : Nat) → Op n → Prop} {s}
    (certs : ∀ n f, P n f → Folded f ∧ HasCert f false s) :
    HasInjectiveChoice P s := by
  apply marks_suffice
  intro n f hf
  obtain ⟨fold,A,a,hs,h⟩ := certs n f hf
  exact ⟨A,hs,A,A,a,_,fun _ hi => hi,fun _ hi => hi,h,folded_opposite_certificate fold h⟩

end Paper1Lean
