import CubeCount.Closed
import CubeCount.Digraph

/-! # Short closed walks

Bounds for `cR` by traces, and the digraph of stubs for a regular relation. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Pairs of parallel edges. -/
def dbl (σ : Perm (V × Fin (d + 1))) : ℕ :=
  ∑ v, #{p : Port d × Port d | p.1 ≠ p.2 ∧ (io σ (v, p.1)).1 = (io σ (v, p.2)).1}

theorem Hm_pow_nonneg (σ : Perm (V × Fin (d + 1))) (m : ℕ) (v u : V) : 0 ≤ (Hm σ ^ m) v u := by
  induction m generalizing u with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih k) (Hm_nonneg σ k u)

theorem Hm_transpose (σ : Perm (V × Fin (d + 1))) : (Hm σ)ᵀ = Hm σ := by
  ext v u; exact Hm_symm σ u v

theorem cR_zero (σ : Perm (V × Fin (d + 1))) (α : ℕ) : cR σ α 0 = 0 := by
  classical
  rw [cR]
  refine sum_eq_zero fun v _ => ?_
  rw [Nat.cast_eq_zero, card_eq_zero]
  refine filter_eq_empty_iff.mpr fun p hp h => h.1 ?_
  exact List.length_eq_zero_iff.mp (mem_wl.mp (mem_product.mp hp).2)

theorem cR_nonneg (σ : Perm (V × Fin (d + 1))) (α β : ℕ) : 0 ≤ cR σ α β :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Long closed walks. -/
theorem cR_le_trace (σ : Perm (V × Fin (d + 1))) (α β : ℕ) : cR σ α β ≤ trace (Hm σ ^ (α + β)) := by
  classical
  rw [cR, trace]
  refine sum_le_sum fun v _ => ?_
  rw [Matrix.diag_apply]
  set x : St V d := (.root, v, v, 0) with hx
  have hr : Real' x := Or.inl rfl
  have cnt : ∀ (m : ℕ) (z : V), (#{l ∈ wl d m | nd σ x l ∧ endv σ x l = z} : ℝ) ≤ (Hm σ ^ m) v z := by
    intro m z
    have h := sum_walks σ (F := fun u => if u = z then (1 : ℝ) else 0)
      (fun u => by split_ifs <;> simp) m hr
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases h1 : nd σ x l <;> by_cases h2 : endv σ x l = z <;> simp [h1, h2]
    · simp [hx, vx]
  have h1 : #{p ∈ wl d α ×ˢ wl d β | CR σ v p.1 p.2} ≤
      ∑ z, #{l ∈ wl d α | nd σ x l ∧ endv σ x l = z} * #{l ∈ wl d β | nd σ x l ∧ endv σ x l = z} := by
    rw [sum_congr rfl fun z _ => (card_product _ _).symm]
    refine (card_le_card fun p hp => ?_).trans card_biUnion_le
    obtain ⟨h2, _, _, h3, h4, h5, _⟩ := mem_filter.mp hp
    obtain ⟨h6, h7⟩ := mem_product.mp h2
    exact mem_biUnion.mpr ⟨endv σ x p.1, mem_univ _, mem_product.mpr
      ⟨mem_filter.mpr ⟨h6, h3, rfl⟩, mem_filter.mpr ⟨h7, h4, h5.symm⟩⟩⟩
  refine (Nat.cast_le.mpr h1).trans ?_
  push_cast
  rw [pow_add, Matrix.mul_apply]
  refine sum_le_sum fun z _ => ?_
  have sym : (Hm σ ^ β) z v = (Hm σ ^ β) v z := by
    have := congrFun (congrFun (transpose_pow (Hm σ) β) v) z
    rw [Hm_transpose, transpose_apply] at this
    exact this
  rw [sym]
  exact mul_le_mul (cnt α z) (cnt β z) (Nat.cast_nonneg _) (Hm_pow_nonneg σ α v z)

/-- Closed walks of length 2 use two parallel edges. -/
theorem cR_two (σ : Perm (V × Fin (d + 1))) {α β : ℕ} (h : α + β = 2) : cR σ α β ≤ dbl σ := by
  classical
  have hβ : β = 0 ∨ β = 1 ∨ β = 2 := by omega
  rcases hβ with rfl | rfl | rfl
  · rw [cR_zero]; positivity
  · obtain rfl : α = 1 := by omega
    rw [cR, dbl, Nat.cast_sum]
    refine sum_le_sum fun v _ => Nat.cast_le.mpr ?_
    refine card_le_card_of_injOn (fun p => (p.1.headD (.inl 0), p.2.headD (.inl 0))) ?_ ?_
    · intro p hp
      obtain ⟨h2, h1, h3, _, _, h5, _⟩ := mem_filter.mp hp
      obtain ⟨h6, h7⟩ := mem_product.mp h2
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (mem_wl.mp h6)
      obtain ⟨c', hc'⟩ := List.length_eq_one_iff.mp (mem_wl.mp h7)
      rw [hc, hc'] at h3 h5
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp only [hc, hc', List.headD_cons]; simpa using h3
      · simp only [hc, hc', List.headD_cons]
        change vx (nx σ _ c) = vx (nx σ _ c') at h5
        rwa [vx_nx_root, vx_nx_root] at h5
    · intro p hp p' hp' e
      obtain ⟨h6, h7⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨h6', h7'⟩ := mem_product.mp (mem_filter.mp hp').1
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp (mem_wl.mp h6)
      obtain ⟨c', hc'⟩ := List.length_eq_one_iff.mp (mem_wl.mp h7)
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (mem_wl.mp h6')
      obtain ⟨b', hb'⟩ := List.length_eq_one_iff.mp (mem_wl.mp h7')
      simp only [hc, hc', hb, hb', List.headD_cons, Prod.mk.injEq] at e
      exact Prod.ext (by rw [hc, hb, e.1]) (by rw [hc', hb', e.2])
  · obtain rfl : α = 0 := by omega
    rw [cR, dbl, Nat.cast_sum]
    refine sum_le_sum fun v _ => Nat.cast_le.mpr ?_
    -- `v` to `u` by `c` and back by another edge
    let back : List (Port d) → Port d × Port d := fun l =>
      let c := l.headD (.inl 0)
      let y := nx σ (.root, v, v, 0) c
      (c, (io σ (vx y, rp y (l.tail.headD (.inl 0)))).2)
    have shape : ∀ p ∈ (wl d 0 ×ˢ wl d 2).filter fun p => CR σ v p.1 p.2, ∃ c c', p = ([], [c, c']) := by
      intro p hp
      obtain ⟨h6, h7⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨c, c', hc⟩ := List.length_eq_two.mp (mem_wl.mp h7)
      exact ⟨c, c', Prod.ext (List.length_eq_zero_iff.mp (mem_wl.mp h6)) hc⟩
    -- the half edge by which we came
    have came : ∀ (c c' : Port d), ¬dummy (nx σ (.root, v, v, 0) c).1 c' →
        (vx (nx σ (.root, v, v, 0) c), rp (nx σ (.root, v, v, 0) c) c') ≠ io σ (v, c) := by
      intro c c' hd e
      have sw : ∀ i j : Fin (d + 1), i ≠ Fin.last d → swap (Fin.last d) j i ≠ j := by
        intro i j hi e
        have : i = Fin.last d := by
          have := congrArg (swap (Fin.last d) j) e
          rwa [swap_apply_self, swap_apply_right] at this
        exact hi this
      cases c with
      | inl i => cases c' with
        | inl i' => exact absurd (Prod.ext_iff.mp e).2 (by simp [nx, rp, io])
        | inr i' =>
          have := (Prod.ext_iff.mp e).2
          simp only [nx, rp, io, Sum.inr.injEq] at this
          exact sw i' _ hd this
      | inr i => cases c' with
        | inr i' => exact absurd (Prod.ext_iff.mp e).2 (by simp [nx, rp, io])
        | inl i' =>
          have := (Prod.ext_iff.mp e).2
          simp only [nx, rp, io, Sum.inl.injEq] at this
          exact sw i' _ hd this
    refine card_le_card_of_injOn (fun p => back p.2) ?_ ?_
    · intro p hp
      obtain ⟨c, c', rfl⟩ := shape p hp
      obtain ⟨_, _, _, _, h4, h5, _⟩ := mem_filter.mp hp
      have h6 : (io σ (vx (nx σ (.root, v, v, 0) c), rp (nx σ (.root, v, v, 0) c) c')).1 = v := by
        have h7 : vx (nx σ (nx σ (.root, v, v, 0) c) c') = v := h5.symm
        rwa [nx_rp σ (nx_real σ _ c), vx_nx_root] at h7
      have h8 : io σ (v, (back [c, c']).2) =
          (vx (nx σ (.root, v, v, 0) c), rp (nx σ (.root, v, v, 0) c) c') := by
        have : (v, (back [c, c']).2) = io σ (vx (nx σ (.root, v, v, 0) c),
            rp (nx σ (.root, v, v, 0) c) c') := Prod.ext h6.symm rfl
        rw [this, io_io]
      refine mem_filter.mpr ⟨mem_univ _, fun e => came c c' h4.2.1 ?_, ?_⟩
      · rw [← h8]; congr 1
        exact congrArg (Prod.mk v) e.symm
      · change (io σ (v, c)).1 = (io σ (v, (back [c, c']).2)).1
        rw [h8, ← vx_nx_root σ v v 0 c]
    · intro p hp p' hp' e
      obtain ⟨c, c', rfl⟩ := shape p hp
      obtain ⟨b, b', rfl⟩ := shape p' hp'
      have h5 := (mem_filter.mp hp).2.2.2.2.2.1
      have h5' := (mem_filter.mp hp').2.2.2.2.2.1
      have h6 : (io σ (vx (nx σ (.root, v, v, 0) c), rp (nx σ (.root, v, v, 0) c) c')).1 = v := by
        have h7 : vx (nx σ (nx σ (.root, v, v, 0) c) c') = v := h5.symm
        rwa [nx_rp σ (nx_real σ _ c), vx_nx_root] at h7
      have h6' : (io σ (vx (nx σ (.root, v, v, 0) b), rp (nx σ (.root, v, v, 0) b) b')).1 = v := by
        have h7 : vx (nx σ (nx σ (.root, v, v, 0) b) b') = v := h5'.symm
        rwa [nx_rp σ (nx_real σ _ b), vx_nx_root] at h7
      obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
      have e1 : c = b := e1
      subst e1
      have e3 := io_injective σ (Prod.ext (h6.trans h6'.symm) e2)
      have e4 := rp_injective _ (Prod.ext_iff.mp e3).2
      rw [e4]

/-- Loops. -/
theorem cR_one (σ : Perm (V × Fin (d + 1))) {α β : ℕ} (h : α + β = 1) :
    cR σ α β ≤ trace (Hm σ) := by
  have := cR_le_trace σ α β
  rwa [h, pow_one] at this

/-- **The sum of all short closed walks.** -/
theorem sum_cR_le (σ : Perm (V × Fin (d + 1))) {ρ X₁ X₂ X₃ X₄ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ)
    (x1 : trace (Hm σ) ≤ X₁) (x2 : (dbl σ : ℝ) ≤ X₂) (x3 : trace (Hm σ ^ 3) ≤ X₃)
    (x4 : ∀ m, trace (Hm σ ^ (m + 4)) ≤ (2 * (d + 1)) ^ m * X₄) (p1 : 0 ≤ X₁) (p2 : 0 ≤ X₂)
    (p3 : 0 ≤ X₃) (p4 : 0 ≤ X₄) :
    ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1), ρ ^ (α + β - 1) * cR σ α β ≤
      (r + 1) ^ 2 * (X₁ + ρ * X₂ + ρ ^ 2 * X₃ + ρ ^ 3 * X₄ * (1 + 2 * (d + 1) * ρ) ^ (2 * r)) := by
  have key : ∀ α ∈ range (r + 1), ∀ β ∈ range (r + 1), ρ ^ (α + β - 1) * cR σ α β ≤
      X₁ + ρ * X₂ + ρ ^ 2 * X₃ + ρ ^ 3 * X₄ * (1 + 2 * (d + 1) * ρ) ^ (2 * r) := by
    intro α hα β hβ
    have hα := mem_range.mp hα
    have hβ := mem_range.mp hβ
    have b1 : 0 ≤ ρ * X₂ := by positivity
    have b2 : 0 ≤ ρ ^ 2 * X₃ := by positivity
    have b3 : 0 ≤ ρ ^ 3 * X₄ * (1 + 2 * (d + 1) * ρ) ^ (2 * r) := by positivity
    rcases Nat.eq_zero_or_pos β with rfl | hβ0
    · rw [cR_zero, mul_zero]; linarith
    obtain h | h | h | ⟨m, h⟩ : α + β = 1 ∨ α + β = 2 ∨ α + β = 3 ∨ ∃ m, α + β = m + 4 := by
      by_cases h4 : 4 ≤ α + β
      · exact Or.inr (Or.inr (Or.inr ⟨α + β - 4, by omega⟩))
      · omega
    · have := (cR_one σ h).trans x1
      rw [h]; simp only [Nat.sub_self, pow_zero, one_mul]; linarith
    · have := mul_le_mul_of_nonneg_left ((cR_two σ h).trans x2) h0
      rw [h, show 2 - 1 = 1 from rfl, pow_one]; linarith
    · have h2 := cR_le_trace σ α β
      rw [h] at h2
      have := mul_le_mul_of_nonneg_left (h2.trans x3) (pow_nonneg h0 2)
      rw [h]; simp only [show 3 - 1 = 2 from rfl]; linarith
    · have h2 := cR_le_trace σ α β
      rw [h] at h2
      have h3 := mul_le_mul_of_nonneg_left (h2.trans (x4 m)) (pow_nonneg h0 (m + 3))
      have e : ρ ^ (m + 3) * ((2 * ((d : ℝ) + 1)) ^ m * X₄) = ρ ^ 3 * X₄ * (2 * (d + 1) * ρ) ^ m := by
        rw [mul_pow (2 * ((d : ℝ) + 1)) ρ m, pow_add]; ring
      have h4 : (2 * ((d : ℝ) + 1) * ρ) ^ m ≤ (1 + 2 * (d + 1) * ρ) ^ (2 * r) := by
        calc (2 * ((d : ℝ) + 1) * ρ) ^ m ≤ (1 + 2 * (d + 1) * ρ) ^ m := by gcongr; linarith
          _ ≤ _ := pow_le_pow_right₀ (by linarith [show 0 ≤ 2 * ((d : ℝ) + 1) * ρ by positivity])
            (by omega)
      have h5 : ρ ^ 3 * X₄ * (2 * ((d : ℝ) + 1) * ρ) ^ m ≤
          ρ ^ 3 * X₄ * (1 + 2 * (d + 1) * ρ) ^ (2 * r) := by gcongr
      rw [h, show m + 4 - 1 = m + 3 by omega]
      rw [e] at h3
      linarith
  refine (sum_le_sum fun α hα => sum_le_sum fun β hβ => key α hα β hβ).trans (le_of_eq ?_)
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- A relation with all in- and out-degrees `d + 1` as a permutation of stubs. -/
theorem exists_stubs (A : V → V → Prop) [∀ v w, Decidable (A v w)]
    (ho : ∀ v, #{w | A v w} = d + 1) (hi : ∀ w, #{v | A v w} = d + 1) :
    ∃ σ : Perm (V × Fin (d + 1)), (∀ v u, Hm σ v u = adjD A v u + adjD A u v) ∧
      ∀ v u, A v u → ∃ i, (σ (v, i)).1 = u := by
  let eo : ∀ v, {w // A v w} ≃ Fin (d + 1) := fun v =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact ho v)
  let ei : ∀ w, {v // A v w} ≃ Fin (d + 1) := fun w =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hi w)
  have co : ∀ w (x y : {v // A v w}), x = y → eo x ⟨w, x.2⟩ = eo y ⟨w, y.2⟩ := by
    rintro w x _ rfl; rfl
  have ci : ∀ v (x y : {w // A v w}), x = y → ei x ⟨v, x.2⟩ = ei y ⟨v, y.2⟩ := by
    rintro w x _ rfl; rfl
  let σ : Perm (V × Fin (d + 1)) :=
    { toFun := fun s => (((eo s.1).symm s.2 : V), ei _ ⟨s.1, ((eo s.1).symm s.2).2⟩)
      invFun := fun s => (((ei s.1).symm s.2 : V), eo _ ⟨s.1, ((ei s.1).symm s.2).2⟩)
      left_inv := fun s => by
        obtain ⟨v, i⟩ := s
        refine Prod.ext (by simp) ?_
        refine (co _ _ _ ((ei _).symm_apply_apply ⟨v, ((eo v).symm i).2⟩)).trans ?_
        exact (eo v).apply_symm_apply i
      right_inv := fun s => by
        obtain ⟨v, i⟩ := s
        refine Prod.ext (by simp) ?_
        refine (ci _ _ _ ((eo _).symm_apply_apply ⟨v, ((ei v).symm i).2⟩)).trans ?_
        exact (ei v).apply_symm_apply i }
  refine ⟨σ, fun v u => ?_, fun v u h => ⟨eo v ⟨u, h⟩, ?_⟩⟩
  swap
  · change (((eo v).symm (eo v ⟨u, h⟩) : {w // A v w}) : V) = u
    rw [Equiv.symm_apply_apply]
  have h1 : #{i : Fin (d + 1) | (σ (v, i)).1 = u} = if A v u then 1 else 0 := by
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨eo v ⟨u, h⟩, ?_⟩
      ext i
      rw [mem_filter, mem_singleton]
      simp only [mem_univ, true_and]
      change ((((eo v).symm i : {w // A v w}) : V) = u) ↔ _
      constructor
      · intro h2
        rw [← Equiv.symm_apply_eq]
        exact Subtype.ext h2
      · rintro rfl; rw [Equiv.symm_apply_apply]
    · rw [card_eq_zero]
      refine filter_eq_empty_iff.mpr fun i _ h2 => h ?_
      have := ((eo v).symm i).2
      change (((eo v).symm i : {w // A v w}) : V) = u at h2
      rwa [h2] at this
  have h2 : #{i : Fin (d + 1) | (σ⁻¹ (v, i)).1 = u} = if A u v then 1 else 0 := by
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨ei v ⟨u, h⟩, ?_⟩
      ext i
      rw [mem_filter, mem_singleton]
      simp only [mem_univ, true_and]
      change ((((ei v).symm i : {w // A w v}) : V) = u) ↔ _
      constructor
      · intro h2
        rw [← Equiv.symm_apply_eq]
        exact Subtype.ext h2
      · rintro rfl; rw [Equiv.symm_apply_apply]
    · rw [card_eq_zero]
      refine filter_eq_empty_iff.mpr fun i _ h2 => h ?_
      have := ((ei v).symm i).2
      change (((ei v).symm i : {w // A w v}) : V) = u at h2
      rwa [h2] at this
  have h3 : #{c : Port d | (io σ (v, c)).1 = u} = #{i : Fin (d + 1) | (σ (v, i)).1 = u} +
      #{i : Fin (d + 1) | (σ⁻¹ (v, i)).1 = u} := by
    rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
    rfl
  rw [Hm, Matrix.of_apply, h3, h1, h2, adjD, Matrix.of_apply, Matrix.of_apply]
  push_cast; rfl

end
end CubeCount
