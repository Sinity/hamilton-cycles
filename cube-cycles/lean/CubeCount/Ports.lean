import CubeCount.Merge

/-! # Unfolding a regular digraph

A `(d+1)`-regular digraph on `V` is given by a permutation `σ` of `V × Fin (d+1)` that sends out-stubs
to in-stubs. The walks without backtracking from a vertex form a tree in which every vertex has
the same number of ports. `T d r` is the type of random subtrees of depth `r`, `U` the subtree of
the walks that stay in a set `M`, and `w` the law of the subtree if every vertex of the tree is
present with probability `ρ`, independently. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- How a vertex was reached: `inn` along an arc into it, `out` against an arc out of it. The kinds
`one`, `two` are auxiliary states before the first vertex, or before two first vertices. -/
inductive Kind | one | two | root | inn | out
  deriving DecidableEq

/-- `inl i`: go along the `i`-th arc out of the vertex, `inr i`: against the `i`-th arc into it. -/
abbrev Port (d : ℕ) := Fin (d + 1) ⊕ Fin (d + 1)

/-- The kind after a step. -/
def kd {d : ℕ} : Kind → Port d → Kind
  | .one, _ => .root
  | .two, _ => .root
  | _, .inl _ => .inn
  | _, .inr _ => .out

/-- Ports that are not used: the way back, numbered last. -/
def dummy {d : ℕ} : Kind → Port d → Prop
  | .one, c => c ≠ .inl 0
  | .two, c => c ≠ .inl 0 ∧ c ≠ .inr 0
  | .root, _ => False
  | .inn, .inl _ => False
  | .inn, .inr i => i = Fin.last d
  | .out, .inl i => i = Fin.last d
  | .out, .inr _ => False

instance {d : ℕ} (k : Kind) (c : Port d) : Decidable (dummy k c) := by
  cases k <;> cases c <;> simp only [dummy] <;> infer_instance

/-- Subtrees of depth `r`. -/
def T (d : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => Port d → Option (T d r)

instance (d : ℕ) : ∀ r, DecidableEq (T d r)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | r + 1 => by
    have := instDecidableEqT d r
    exact inferInstanceAs (DecidableEq (Port d → Option (T d r)))

instance (d : ℕ) : ∀ r, Fintype (T d r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 => by
    have := instFintypeT d r
    exact inferInstanceAs (Fintype (Port d → Option (T d r)))

section weight
variable {d : ℕ} (ρ : ℝ)

/-- The law of a random subtree. -/
noncomputable def w : ∀ r : ℕ, Kind → T d r → ℝ
  | 0, _, _ => 1
  | r + 1, k, s => ∏ c : Port d, if dummy k c then (if s c = none then 1 else 0) else
      match s c with
      | none => 1 - ρ
      | some s' => ρ * w r (kd k c) s'

theorem w_nonneg (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : ∀ (r : ℕ) (k : Kind) (s : T d r), 0 ≤ w ρ r k s
  | 0, _, _ => zero_le_one
  | r + 1, k, s => by
    refine prod_nonneg fun c _ => ?_
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · split
      · linarith
      · exact mul_nonneg h0 (w_nonneg h0 h1 r _ _)

/-- The law of the subtrees at the ports, as a product. -/
theorem sum_w_prod (r : ℕ) (k : Kind) (f : Port d → Option (T d r) → ℝ) :
    ∑ s : T d (r + 1), w ρ (r + 1) k s * ∏ c, f c (s c) =
      ∏ c : Port d, if dummy k c then f c none else
        (1 - ρ) * f c none + ρ * ∑ s', w ρ r (kd k c) s' * f c (some s') := by
  have h1 : ∀ s : T d (r + 1), w ρ (r + 1) k s * ∏ c, f c (s c) =
      ∏ c : Port d, ((if dummy k c then (if s c = none then 1 else 0) else
        match s c with
        | none => 1 - ρ
        | some s' => ρ * w ρ r (kd k c) s') * f c (s c)) := fun s => by
    rw [prod_mul_distrib]; rfl
  rw [sum_congr rfl fun s _ => h1 s]
  have h2 := (Finset.prod_univ_sum (fun _ : Port d => (univ : Finset (Option (T d r))))
    fun c o => (if dummy k c then (if o = none then (1 : ℝ) else 0) else
        match o with
        | none => 1 - ρ
        | some s' => ρ * w ρ r (kd k c) s') * f c o).symm
  rw [Fintype.piFinset_univ] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  refine prod_congr rfl fun c _ => ?_
  rw [Fintype.sum_option]
  by_cases h : dummy k c
  · simp [h]
  · simp only [h, ite_false]
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun s' _ => ?_
    ring

theorem sum_w : ∀ (r : ℕ) (k : Kind), ∑ s : T d r, w ρ r k s = 1
  | 0, _ => by
    change ∑ s : Unit, (1 : ℝ) = 1
    simp
  | r + 1, k => by
    have h := sum_w_prod ρ r k (fun (_ : Port d) _ => 1)
    simp only [prod_const_one, mul_one, sum_w r] at h
    rw [h]
    refine prod_eq_one fun c _ => ?_
    split_ifs <;> ring

end weight

section shape
variable {d : ℕ}

/-- The present positions of a subtree, as lists of ports. -/
def pos : ∀ r : ℕ, T d r → Finset (List (Port d))
  | 0, _ => ∅
  | r + 1, s => univ.biUnion fun c => match s c with
      | none => ∅
      | some s' => insert [c] ((pos r s').image (List.cons c))

/-- The absent positions next to a subtree. -/
def abs' : ∀ r : ℕ, Kind → T d r → Finset (List (Port d))
  | 0, _, _ => ∅
  | r + 1, k, s => univ.biUnion fun c => match s c with
      | none => if dummy k c then ∅ else {[c]}
      | some s' => (abs' r (kd k c) s').image (List.cons c)

/-- Unused ports are empty. -/
def valid : ∀ r : ℕ, Kind → T d r → Prop
  | 0, _, _ => True
  | r + 1, k, s => ∀ c, match s c with
      | none => True
      | some s' => ¬dummy k c ∧ valid r (kd k c) s'

theorem nil_notMem_pos : ∀ (r : ℕ) (s : T d r), [] ∉ pos r s
  | 0, _ => by simp [pos]
  | r + 1, s => by
    simp only [pos, mem_biUnion, mem_univ, true_and, not_exists]
    intro c
    split <;> simp

theorem mem_pos_cons {r : ℕ} {s : T d (r + 1)} {c : Port d} {l : List (Port d)} :
    c :: l ∈ pos (r + 1) s ↔ ∃ s', s c = some s' ∧ (l = [] ∨ l ∈ pos r s') := by
  simp only [pos, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨c', h⟩
    split at h
    · simp at h
    · rename_i s' hs
      rw [mem_insert, mem_image] at h
      rcases h with h | ⟨l', hl', h⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨s', hs, Or.inl rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨s', hs, Or.inr hl'⟩
  · rintro ⟨s', hs, h⟩
    refine ⟨c, ?_⟩
    simp only [hs]
    rw [mem_insert, mem_image]
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨l, h, rfl⟩

theorem nil_notMem_abs : ∀ (r : ℕ) (k : Kind) (s : T d r), [] ∉ abs' r k s
  | 0, _, _ => by simp [abs']
  | r + 1, k, s => by
    simp only [abs', mem_biUnion, mem_univ, true_and, not_exists]
    intro c
    split
    · split_ifs <;> simp
    · simp

theorem mem_abs_cons {r : ℕ} {k : Kind} {s : T d (r + 1)} {c : Port d} {l : List (Port d)} :
    c :: l ∈ abs' (r + 1) k s ↔ (s c = none ∧ ¬dummy k c ∧ l = []) ∨
      ∃ s', s c = some s' ∧ l ∈ abs' r (kd k c) s' := by
  simp only [abs', mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨c', h⟩
    split at h
    · rename_i hs
      split_ifs at h with hd
      · simp at h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj (mem_singleton.mp h)
        exact Or.inl ⟨hs, hd, rfl⟩
    · rename_i s' hs
      obtain ⟨l', hl', h⟩ := mem_image.mp h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact Or.inr ⟨s', hs, hl'⟩
  · rintro (⟨hs, hd, rfl⟩ | ⟨s', hs, h⟩)
    · refine ⟨c, ?_⟩
      simp only [hs, hd, ite_false, mem_singleton]
    · refine ⟨c, ?_⟩
      simp only [hs]
      exact mem_image_of_mem _ h

open Classical in
/-- The weight of a subtree counts its present and absent positions. -/
theorem w_eq (ρ : ℝ) : ∀ (r : ℕ) (k : Kind) (s : T d r), w ρ r k s =
    if valid r k s then ρ ^ (pos r s).card * (1 - ρ) ^ (abs' r k s).card else 0
  | 0, _, _ => by simp [w, valid, pos, abs']
  | r + 1, k, s => by
    have dp : ∀ c ∈ (univ : Finset (Port d)), ∀ c' ∈ (univ : Finset (Port d)), c ≠ c' →
        Disjoint (match s c with
          | none => (∅ : Finset (List (Port d)))
          | some s' => insert [c] ((pos r s').image (List.cons c)))
          (match s c' with
          | none => (∅ : Finset (List (Port d)))
          | some s' => insert [c'] ((pos r s').image (List.cons c'))) := by
      intro c _ c' _ hne
      rw [Finset.disjoint_left]
      intro l h1 h2
      have a1 : ∃ l', l = c :: l' := by
        split at h1
        · simp at h1
        · rcases mem_insert.mp h1 with rfl | h1
          · exact ⟨[], rfl⟩
          · obtain ⟨l', _, rfl⟩ := mem_image.mp h1; exact ⟨l', rfl⟩
      have a2 : ∃ l', l = c' :: l' := by
        split at h2
        · simp at h2
        · rcases mem_insert.mp h2 with rfl | h2
          · exact ⟨[], rfl⟩
          · obtain ⟨l', _, rfl⟩ := mem_image.mp h2; exact ⟨l', rfl⟩
      obtain ⟨l1, rfl⟩ := a1
      obtain ⟨l2, h⟩ := a2
      exact hne (List.cons.inj h).1
    have da : ∀ c ∈ (univ : Finset (Port d)), ∀ c' ∈ (univ : Finset (Port d)), c ≠ c' →
        Disjoint (match s c with
          | none => if dummy k c then (∅ : Finset (List (Port d))) else {[c]}
          | some s' => (abs' r (kd k c) s').image (List.cons c))
          (match s c' with
          | none => if dummy k c' then (∅ : Finset (List (Port d))) else {[c']}
          | some s' => (abs' r (kd k c') s').image (List.cons c')) := by
      intro c _ c' _ hne
      rw [Finset.disjoint_left]
      intro l h1 h2
      have a1 : ∃ l', l = c :: l' := by
        split at h1
        · split_ifs at h1
          · simp at h1
          · exact ⟨[], mem_singleton.mp h1⟩
        · obtain ⟨l', _, rfl⟩ := mem_image.mp h1; exact ⟨l', rfl⟩
      have a2 : ∃ l', l = c' :: l' := by
        split at h2
        · split_ifs at h2
          · simp at h2
          · exact ⟨[], mem_singleton.mp h2⟩
        · obtain ⟨l', _, rfl⟩ := mem_image.mp h2; exact ⟨l', rfl⟩
      obtain ⟨l1, rfl⟩ := a1
      obtain ⟨l2, h⟩ := a2
      exact hne (List.cons.inj h).1
    have cons_inj : ∀ c : Port d, Function.Injective (List.cons c) := fun c _ _ h =>
      (List.cons.inj h).2
    rw [show pos (r + 1) s = univ.biUnion _ from rfl, show abs' (r + 1) k s = univ.biUnion _ from rfl,
      card_biUnion dp, card_biUnion da, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    have e : (if valid (r + 1) k s then ∏ c : Port d,
        (ρ ^ (match s c with
          | none => (∅ : Finset (List (Port d)))
          | some s' => insert [c] ((pos r s').image (List.cons c))).card *
        (1 - ρ) ^ (match s c with
          | none => if dummy k c then (∅ : Finset (List (Port d))) else {[c]}
          | some s' => (abs' r (kd k c) s').image (List.cons c)).card) else 0) =
        ∏ c : Port d, if (match s c with
            | none => True
            | some s' => ¬dummy k c ∧ valid r (kd k c) s') then
        (ρ ^ (match s c with
          | none => (∅ : Finset (List (Port d)))
          | some s' => insert [c] ((pos r s').image (List.cons c))).card *
        (1 - ρ) ^ (match s c with
          | none => if dummy k c then (∅ : Finset (List (Port d))) else {[c]}
          | some s' => (abs' r (kd k c) s').image (List.cons c)).card) else 0 := by
      by_cases h : valid (r + 1) k s
      · rw [ite_eq_left h]
        exact prod_congr rfl fun c _ => (ite_eq_left (h c)).symm
      · rw [ite_eq_right h]
        simp only [valid, not_forall] at h
        obtain ⟨c, hc⟩ := h
        exact (prod_eq_zero (mem_univ c) (ite_eq_right hc)).symm
    clear dp da
    refine Eq.trans ?_ (Eq.trans e.symm ?_)
    · rw [w]
      refine prod_congr rfl fun c _ => ?_
      cases hs : s c with
      | none =>
        by_cases hd : dummy k c <;> simp [hd]
      | some s' =>
        by_cases hd : dummy k c
        · simp [hd]
        · simp only [hd, ite_false, not_false_eq_true, true_and]
          rw [w_eq ρ r, card_insert_of_notMem (by
            rw [mem_image]; rintro ⟨l, hl, h⟩
            rw [(List.cons.inj h).2] at hl; exact nil_notMem_pos r s' hl),
            card_image_of_injective _ (cons_inj c), card_image_of_injective _ (cons_inj c)]
          by_cases hv : valid r (kd k c) s'
          · rw [ite_eq_left hv, ite_eq_left hv, pow_succ]; ring
          · rw [ite_eq_right hv, ite_eq_right hv, mul_zero]
    · by_cases h : valid (r + 1) k s
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]

end shape

end CubeCount
