import CubeCount.TwoFactors
import CubeCount.Family

/-! # The upper bound of Theorem 1.1 -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- Two vertices of a cube have at most two common neighbours. -/
theorem cube_co {d : ℕ} (a b : Fin d → Bool) (hab : a ≠ b) :
    #{u | (cube d).Adj a u ∧ (cube d).Adj b u} ≤ 2 := by
  classical
  -- the coordinates in which `a` and `b` differ
  set S := univ.filter fun i => a i ≠ b i with hS
  have h1 : ∀ u, (cube d).Adj a u → (cube d).Adj b u → ∃ i ∈ S, u = flip i a ∧ S.card = 2 := by
    intro u hu hv
    obtain ⟨i, rfl⟩ := cube_adj.mp hu
    obtain ⟨j, hj⟩ := cube_adj.mp hv
    have hij : i ≠ j := by
      rintro rfl
      exact hab (flip_injective i hj)
    have e : S = {i, j} := by
      ext k
      simp only [hS, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      have hk := congrFun hj k
      by_cases h1 : k = i
      · subst h1
        rw [flip_same, flip_ne hij] at hk
        simp only [true_or, iff_true]
        intro e; rw [← e] at hk; simp at hk
      · by_cases h2 : k = j
        · subst h2
          rw [flip_same, flip_ne h1] at hk
          simp only [or_true, iff_true]
          intro e; rw [e] at hk; simp at hk
        · rw [flip_ne h1, flip_ne h2] at hk
          simp [h1, h2, hk]
    exact ⟨i, by rw [e]; simp, rfl, by rw [e, card_pair hij]⟩
  rcases (univ.filter fun u => (cube d).Adj a u ∧ (cube d).Adj b u).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · obtain ⟨u, hu⟩ := h
    obtain ⟨a1, a2⟩ := (mem_filter.mp hu).2
    obtain ⟨_, _, _, hc⟩ := h1 u a1 a2
    rw [← hc]
    refine (card_le_card fun u hu => ?_).trans (card_image_le (f := fun i => flip i a))
    obtain ⟨a1, a2⟩ := (mem_filter.mp hu).2
    obtain ⟨i, hi, e, _⟩ := h1 u a1 a2
    exact mem_image.mpr ⟨i, hi, e.symm⟩

theorem cube_cubeLike (d : ℕ) : CubeLike (cube d) odd d where
  reg := card_nbrs
  bip u v h := by obtain ⟨i, rfl⟩ := cube_adj.mp h; exact odd_flip i u
  co := cube_co
  emb := ⟨d, id, by omega, Function.injective_id, fun a b h => cube_adj.mp h⟩

theorem card_cube (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by simp

/-- A Hamilton cycle gives a cover without 2-cycles. -/
theorem H_le_covers₂ (d : ℕ) : H d ≤ (covers₂ (cube d)).card := by
  refine le_trans ?_ (card_image_le (f := edges))
  rw [H, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro E ⟨v, w, hw, rfl⟩
  obtain ⟨τ, h1, h2⟩ := exists_perm hw
  refine mem_coe.mpr (mem_image.mpr ⟨τ, mem_covers₂.mpr fun x => ⟨h1 x, fun hx => ?_⟩, h2⟩)
  -- the edges are different
  have h3 : (edges τ).card = (univ : Finset (Fin d → Bool)).card := by
    rw [h2, List.toFinset_card_of_nodup hw.isCycle.isTrail.edges_nodup, SimpleGraph.Walk.length_edges,
      hw.length_eq, card_univ]
  have h4 := card_image_iff.mp h3 (mem_coe.mpr (mem_univ x)) (mem_coe.mpr (mem_univ (τ x)))
    (by rw [hx, Sym2.eq_swap])
  exact (h1 x).ne h4

/-- **Theorem 1.1, upper bound.** -/
theorem upper_half : ∃ (C : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
    (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ≤ d / Real.exp 1 + C * (d : ℝ) ^ (-(1 / 10) : ℝ) := by
  refine ⟨2 ^ 32 * Real.exp (2 ^ 32), 4, fun d hd => ?_⟩
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set p := (d : ℝ) ^ (-(11 / 10) : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hd0 _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h1 : (H d : ℝ) ≤ Real.exp (2 ^ d * (Real.log d - 1 + 2 ^ 32 * p)) := by
    have h2 := covers₂_upper (cube_cubeLike d) hd ⟨d, id, by omega, Function.injective_id,
      fun a b h => cube_adj.mp h⟩
    rw [card_cube] at h2
    push_cast at h2
    exact (Nat.cast_le.mpr (H_le_covers₂ d)).trans h2
  have h2 : (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ≤ Real.exp (Real.log d - 1 + 2 ^ 32 * p) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    field_simp
  refine h2.trans ?_
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hd0]
  have h3 : Real.exp (2 ^ 32 * p) ≤ 1 + 2 ^ 32 * p * Real.exp (2 ^ 32) := by
    have h4 := Real.add_one_le_exp (-(2 ^ 32 * p))
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (2 ^ 32 * p)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h5
    have h6 : Real.exp (2 ^ 32 * p) ≤ Real.exp (2 ^ 32) := Real.exp_le_exp.mpr (by nlinarith)
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 ^ 32 * p by positivity)
    linarith
  have h4 : (d : ℝ) * p = (d : ℝ) ^ (-(1 / 10) : ℝ) := by
    rw [hp, ← Real.rpow_one_add' hd0.le (by norm_num)]; norm_num
  have he := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  calc d / Real.exp 1 * Real.exp (2 ^ 32 * p) ≤
        d / Real.exp 1 * (1 + 2 ^ 32 * p * Real.exp (2 ^ 32)) := by gcongr
    _ = d / Real.exp 1 + 2 ^ 32 * Real.exp (2 ^ 32) * (d * p) / Real.exp 1 := by ring
    _ ≤ d / Real.exp 1 + 2 ^ 32 * Real.exp (2 ^ 32) * (d * p) := by
        gcongr
        exact div_le_self (by positivity) he1
    _ = _ := by rw [h4]

end CubeCount
