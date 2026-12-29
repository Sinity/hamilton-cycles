import CubeCount.Merge

/-! # The monomer-dimer model on a regular bipartite graph

Matchings are involutions that move vertices to neighbours. `Z t S` is the sum of `t ^ #matched` over
the matchings that avoid `S`. The expansion around the regular tree (Section 2 of the paper) is a
linear recursion for functions of the end of a path and its set of vertices. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- The matchings that avoid `S`. -/
def mats (S : Finset V) : Finset (Perm V) :=
  univ.filter fun σ => (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v → Γ.Adj v (σ v)) ∧ ∀ v ∈ S, σ v = v

/-- Weight `t` for every matched vertex. -/
def wt (t : ℝ) (σ : Perm V) : ℝ := t ^ σ.supportFinset.card

/-- The partition function of the graph without `S`. -/
def Z (t : ℝ) (S : Finset V) : ℝ := ∑ σ ∈ mats Γ S, wt t σ

variable {Γ}

theorem mem_mats {S : Finset V} {σ : Perm V} : σ ∈ mats Γ S ↔
    (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v → Γ.Adj v (σ v)) ∧ ∀ v ∈ S, σ v = v := by simp [mats]

theorem wt_pos {t : ℝ} (ht : 0 < t) (σ : Perm V) : 0 < wt t σ := pow_pos ht _

theorem Z_pos {t : ℝ} (ht : 0 < t) (S : Finset V) : 0 < Z Γ t S :=
  sum_pos (fun σ _ => wt_pos ht σ) ⟨1, mem_mats.mpr (by simp)⟩

/-- Adding an edge to a matching. -/
theorem swap_mem {S : Finset V} {v u : V} (hv : v ∉ S) (hu : u ∉ S) (h : Γ.Adj v u) {σ : Perm V}
    (hσ : σ ∈ mats Γ (insert u (insert v S))) : σ * swap v u ∈ mats Γ S ∧ (σ * swap v u) v = u := by
  obtain ⟨h1, h2, h3⟩ := mem_mats.mp hσ
  have hv' : σ v = v := h3 v (by simp)
  have hu' : σ u = u := h3 u (by simp)
  have e1 : (σ * swap v u) v = u := by simp [hu']
  have e2 : (σ * swap v u) u = v := by simp [hv']
  have e3 : ∀ w, w ≠ v → w ≠ u → (σ * swap v u) w = σ w := fun w a b => by
    simp [swap_apply_of_ne_of_ne a b]
  refine ⟨mem_mats.mpr ⟨fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩, e1⟩
  · by_cases a : w = v
    · rw [a, e1, e2]
    · by_cases b : w = u
      · rw [b, e2, e1]
      · rw [e3 w a b, e3, h1]
        · intro e; exact a (by rw [← h1 w, e, hv'])
        · intro e; exact b (by rw [← h1 w, e, hu'])
  · by_cases a : w = v
    · rw [a, e1]; exact h
    · by_cases b : w = u
      · rw [b, e2]; exact h.symm
      · rw [e3 w a b] at hw ⊢; exact h2 w hw
  · rw [e3 w (fun e => hv (e ▸ hw)) fun e => hu (e ▸ hw)]
    exact h3 w (mem_insert_of_mem (mem_insert_of_mem hw))

/-- Removing an edge from a matching. -/
theorem swap_mem' {S : Finset V} {v u : V} (_ : v ≠ u) {σ : Perm V} (hσ : σ ∈ mats Γ S)
    (hvu : σ v = u) : σ * swap v u ∈ mats Γ (insert u (insert v S)) := by
  obtain ⟨h1, h2, h3⟩ := mem_mats.mp hσ
  have huv : σ u = v := by rw [← hvu, h1]
  have e1 : (σ * swap v u) v = v := by simp [huv]
  have e2 : (σ * swap v u) u = u := by simp [hvu]
  have e3 : ∀ w, w ≠ v → w ≠ u → (σ * swap v u) w = σ w := fun w a b => by
    simp [swap_apply_of_ne_of_ne a b]
  refine mem_mats.mpr ⟨fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · by_cases a : w = v
    · rw [a, e1, e1]
    · by_cases b : w = u
      · rw [b, e2, e2]
      · rw [e3 w a b, e3, h1]
        · intro e; exact b (by rw [← h1 w, e, hvu])
        · intro e; exact a (by rw [← h1 w, e, huv])
  · by_cases a : w = v
    · exact absurd (by rw [a, e1]) hw
    · by_cases b : w = u
      · exact absurd (by rw [b, e2]) hw
      · rw [e3 w a b] at hw ⊢; exact h2 w hw
  · by_cases a : w = v
    · rw [a, e1]
    · by_cases b : w = u
      · rw [b, e2]
      · rw [e3 w a b]
        exact h3 w (by simpa [a, b] using hw)

theorem wt_swap {t : ℝ} {v u : V} (h : v ≠ u) {σ : Perm V} (hv : σ v = v) (hu : σ u = u) :
    wt t (σ * swap v u) = t ^ 2 * wt t σ := by
  have hd : Perm.Disjoint σ (swap v u) := by
    intro w
    by_cases a : w = v
    · left; rw [a, hv]
    · by_cases b : w = u
      · left; rw [b, hu]
      · right; exact swap_apply_of_ne_of_ne a b
  rw [wt, hd.card_supportFinset_mul, card_supportFinset_swap h, pow_add, wt, mul_comm]

theorem swap_sum {t : ℝ} {S : Finset V} {v u : V} (hv : v ∉ S) (hu : u ∉ S) (h : Γ.Adj v u)
    (F : Perm V → ℝ) : ∑ σ ∈ mats Γ S with σ v = u, wt t σ * F σ =
      t ^ 2 * ∑ σ ∈ mats Γ (insert u (insert v S)), wt t σ * F (σ * swap v u) := by
  rw [mul_sum]
  refine sum_nbij' (fun σ => σ * swap v u) (fun σ => σ * swap v u) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨a, b⟩ := mem_filter.mp hσ
    exact swap_mem' h.ne a b
  · intro σ hσ
    exact mem_filter.mpr (swap_mem hv hu h hσ)
  · intro σ _; simp [mul_assoc]
  · intro σ _; simp [mul_assoc]
  · intro σ hσ
    obtain ⟨a, b⟩ := mem_filter.mp hσ
    have h1 := swap_mem' h.ne a b
    have h2 := (mem_mats.mp h1).2.2
    have h3 := wt_swap (t := t) h.ne (h2 v (by simp)) (h2 u (by simp))
    rw [mul_assoc, swap_mul_self, mul_one] at h3
    rw [mul_assoc σ, swap_mul_self, mul_one, h3]
    ring

theorem Z_rec {t : ℝ} {S : Finset V} {v : V} (hv : v ∉ S) :
    Z Γ t S = Z Γ t (insert v S) +
      t ^ 2 * ∑ u with Γ.Adj v u ∧ u ∉ S, Z Γ t (insert u (insert v S)) := by
  have h1 : ∀ σ ∈ mats Γ S, σ v ∈ insert v (univ.filter fun u => Γ.Adj v u ∧ u ∉ S) := by
    intro σ hσ
    obtain ⟨a, b, c⟩ := mem_mats.mp hσ
    by_cases h : σ v = v
    · rw [h]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, b v h, fun h' => ?_⟩)
      have := c _ h'
      rw [a] at this
      exact h this.symm
  have hvN : v ∉ univ.filter fun u => Γ.Adj v u ∧ u ∉ S := by simp
  rw [Z, ← sum_fiberwise_of_maps_to h1, sum_insert hvN, mul_sum]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext σ
    rw [mem_filter, mem_mats, mem_mats]
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩
      refine ⟨a, b, fun w hw => ?_⟩
      rcases mem_insert.mp hw with rfl | hw
      · exact d
      · exact c w hw
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, b, fun w hw => c w (mem_insert_of_mem hw)⟩, c v (mem_insert_self _ _)⟩
  · refine sum_congr rfl fun u hu => ?_
    obtain ⟨a, b⟩ := (mem_filter.mp hu).2
    have := swap_sum (t := t) hv b a fun _ => 1
    simpa [Z] using this

/-! ### Paths -/

variable (Γ) in
/-- Sum over the next vertex of a path. -/
def Lo (f : V → Finset V → ℝ) (v : V) (S : Finset V) : ℝ :=
  ∑ u with Γ.Adj v u ∧ u ∉ S, f u (insert u S)

theorem Lo_congr {f f' : V → Finset V → ℝ} (h : ∀ v S, v ∈ S → f v S = f' v S) (v : V)
    (S : Finset V) : Lo Γ f v S = Lo Γ f' v S :=
  sum_congr rfl fun u _ => h u _ (mem_insert_self u S)

theorem Lo_iter_congr {f f' : V → Finset V → ℝ} (h : ∀ v S, v ∈ S → f v S = f' v S) (j : ℕ) :
    ∀ v S, v ∈ S → (Lo Γ)^[j] f v S = (Lo Γ)^[j] f' v S := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro v S _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Lo_congr ih v S

theorem Lo_iter_add (f f' : V → Finset V → ℝ) (a b : ℝ) (j : ℕ) :
    (Lo Γ)^[j] (fun v S => a * f v S + b * f' v S) =
      fun v S => a * (Lo Γ)^[j] f v S + b * (Lo Γ)^[j] f' v S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext v S
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Lo, Lo, Lo, sum_add_distrib,
      mul_sum, mul_sum]

/-- Along a path with at least one edge. -/
theorem Lo_nonneg {f : V → Finset V → ℝ} (h : ∀ v S, v ∈ S → (∃ w ∈ S, Γ.Adj v w) → 0 ≤ f v S)
    (j : ℕ) : ∀ v S, v ∈ S → (∃ w ∈ S, Γ.Adj v w) → 0 ≤ (Lo Γ)^[j] f v S := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro v S hv _
    rw [Function.iterate_succ_apply']
    exact sum_nonneg fun u hu => ih u _ (mem_insert_self u S)
      ⟨v, mem_insert_of_mem hv, (mem_filter.mp hu).2.1.symm⟩

theorem Lo_long (f : V → Finset V → ℝ) (j : ℕ) : ∀ v S, Fintype.card V < S.card + j →
    (Lo Γ)^[j] f v S = 0 := by
  induction j with
  | zero => intro v S h; exact absurd (card_le_univ S) (by omega)
  | succ j ih =>
    intro v S h
    rw [Function.iterate_succ_apply']
    refine sum_eq_zero fun u hu => ih u _ ?_
    rw [card_insert_of_notMem (mem_filter.mp hu).2.2]
    omega

end CubeCount
