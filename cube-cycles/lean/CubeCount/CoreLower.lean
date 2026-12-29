import CubeCount.CoreSupply

/-! # The lower bound with the constant 0.2105 -/

namespace CubeCount
open Filter Topology

/-- **The lower bound with the constant `0.2105`.** -/
theorem lower_2105 : ∀ᶠ d : ℕ in atTop,
    ((d : ℝ) - 0.2105) / Real.exp 1 ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) := by
  obtain ⟨cc1, cc2⟩ := cc_bounds
  have cc0 : 0 < cc := by linarith
  have h0 : (2 - cc * (1 + Real.log (2 / cc) - cc * 0.1533885 / cc)) / 2 < 0.2105 := by
    rw [mul_div_assoc, mul_div_cancel₀ _ cc0.ne']
    exact beta_lt
  have cont : ContinuousAt (fun c : ℝ => (2 - c * (1 + Real.log (2 / c) - cc * 0.1533885 / c)) / 2) cc := by
    have h1 : ContinuousAt (fun c : ℝ => Real.log (2 / c)) cc :=
      (continuousAt_const.div continuousAt_id cc0.ne').log (div_ne_zero two_ne_zero cc0.ne')
    have h2 : ContinuousAt (fun c : ℝ => cc * 0.1533885 / c) cc :=
      continuousAt_const.div continuousAt_id cc0.ne'
    exact (continuousAt_const.sub (continuousAt_id.mul ((continuousAt_const.add h1).sub h2))).div_const 2
  have ev := (cont.eventually_lt_const h0).filter_mono (nhdsWithin_le_nhds (s := Set.Iio cc))
  obtain ⟨c₁, h1, h2, h3⟩ := (ev.and ((eventually_nhdsWithin_of_forall fun c hc => hc).and
    ((eventually_gt_nhds (by linarith : (1 : ℝ) < cc)).filter_mono nhdsWithin_le_nhds))).exists
  have h2 : c₁ < cc := h2
  have c0 : 0 < c₁ := by linarith
  exact lower_of_supplies c0 (by linarith) (div_nonneg (mul_nonneg cc0.le (by norm_num)) c0.le)
    (supplies_core c0 h2) h1

end CubeCount
