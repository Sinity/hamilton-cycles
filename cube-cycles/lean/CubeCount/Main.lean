import CubeCount.Statement
import CubeCount.Growth
import CubeCount.Upper
import CubeCount.HalfDensity
import CubeCount.CoreLower

/-! # Main theorems

The definitions are in `CubeCount/Statement.lean`. -/

namespace CubeCount
open Filter Topology

/-- `H(d) ^ (1 / 2 ^ d) = (1 + o(1)) d / e`. -/
theorem hamilton_growth :
    Tendsto (fun d : ℕ => (H d : ℝ) ^ (1 / 2 ^ d : ℝ) / (d / Real.exp 1)) atTop (𝓝 1) :=
  growth_rate

/-- The same with quantifiers: for every `ε > 0` there is `d₀` such that for all `d ≥ d₀`
`(1 - ε) d / e ≤ H(d) ^ (1 / 2 ^ d) ≤ (1 + ε) d / e`. -/
theorem hamilton_growth_explicit : ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (1 - ε) * (d / Real.exp 1) ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ∧
      (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ≤ (1 + ε) * (d / Real.exp 1) := by
  intro ε hε
  have h := (Metric.tendsto_atTop.mp hamilton_growth) ε hε
  obtain ⟨d₀, h⟩ := h
  refine ⟨max d₀ 1, fun d hd => ?_⟩
  have h1 := h d (le_trans (le_max_left _ _) hd)
  have h2 : (0 : ℝ) < d := by exact_mod_cast lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hd)
  have h3 : (0 : ℝ) < d / Real.exp 1 := div_pos h2 (Real.exp_pos _)
  rw [Real.dist_eq, abs_lt] at h1
  constructor
  · rw [← le_div_iff₀ h3]; linarith [h1.1]
  · rw [← div_le_iff₀ h3]; linarith [h1.2]

/-- **Theorem 1.1, upper bound**: there are `C` and `d₀` such that for all `d ≥ d₀`
`H(d) ^ (1 / 2 ^ d) ≤ d / e + C d ^ (-1/10)`. -/
theorem hamilton_upper : ∃ (C : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
    (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ≤ d / Real.exp 1 + C * (d : ℝ) ^ (-(1 / 10) : ℝ) :=
  upper_half

/-- **Lower bound with the constant 0.404**: there is `d₀` such that for all `d ≥ d₀`
`(d - 0.404) / e ≤ H(d) ^ (1 / 2 ^ d)`. -/
theorem hamilton_lower_404 : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ((d : ℝ) - 0.404) / Real.exp 1 ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) := by
  refine eventually_atTop.mp (lower_of_supplies (c := 0.4999) (P := 0) (by norm_num) (by norm_num)
    le_rfl (supplies_half (by norm_num) (by norm_num)) ?_)
  have h1 : Real.log 4 ≤ Real.log (2 / 0.4999) := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_two_gt_d9
  rw [h2] at h1
  norm_num at h1 h3 ⊢
  linarith

/-- Both bounds, with the constant 0.404 in place of 0.2105. -/
theorem hamilton_bounds_404 : ∃ (C : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
    ((d : ℝ) - 0.404) / Real.exp 1 ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ∧
      (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ≤ d / Real.exp 1 + C * (d : ℝ) ^ (-(1 / 10) : ℝ) := by
  obtain ⟨d₁, h1⟩ := hamilton_lower_404
  obtain ⟨C, d₂, h2⟩ := hamilton_upper
  exact ⟨C, max d₁ d₂, fun d hd => ⟨h1 d (le_trans (le_max_left _ _) hd),
    h2 d (le_trans (le_max_right _ _) hd)⟩⟩

/-- **Theorem 1.1, lower bound**: there is `d₀` such that for all `d ≥ d₀`
`(d - 0.2105) / e ≤ H(d) ^ (1 / 2 ^ d)`. -/
theorem hamilton_lower_2105 : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ((d : ℝ) - 0.2105) / Real.exp 1 ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) :=
  eventually_atTop.mp lower_2105

/-- **Theorem 1.1**: there are `C` and `d₀` such that for all `d ≥ d₀`
`(d - 0.2105) / e ≤ H(d) ^ (1 / 2 ^ d) ≤ d / e + C d ^ (-1/10)`. -/
theorem hamilton_bounds : ∃ (C : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
    ((d : ℝ) - 0.2105) / Real.exp 1 ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ∧
      (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ≤ d / Real.exp 1 + C * (d : ℝ) ^ (-(1 / 10) : ℝ) := by
  obtain ⟨d₁, h1⟩ := hamilton_lower_2105
  obtain ⟨C, d₂, h2⟩ := hamilton_upper
  exact ⟨C, max d₁ d₂, fun d hd => ⟨h1 d (le_trans (le_max_left _ _) hd),
    h2 d (le_trans (le_max_right _ _) hd)⟩⟩

end CubeCount
