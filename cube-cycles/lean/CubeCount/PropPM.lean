import CubeCount.PerfectMatchings

/-! # The upper bound of Proposition 2.1 -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {par : V → Bool} {D : ℕ}

/-- **Proposition 2.1, upper bound**, with `u = (D-1) ^ (1/20)`, so `u ^ 22 = (D-1) ^ (11/10)`. -/
theorem pm_upper [Nonempty V] (h : CubeLike Γ par D) (hD : 3 ≤ D) {κ : ℝ} (hκ : κ = D - 1) {u : ℝ}
    (hu : 0 < u) (huκ : u ^ 20 = κ) (hpm : 0 < (pms Γ par).card) :
    Real.log (pms Γ par).card ≤ Fintype.card V / 2 *
      ((D - 1) * Real.log κ - (D - 2) * Real.log D + 2 ^ 29 / u ^ 22) := by
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ2 : 2 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN0 : 0 < N := by
    have : 0 < Fintype.card V := Fintype.card_pos
    rw [hN]; exact_mod_cast this
  have hu22 : 2 ≤ u ^ 22 := by
    have h1 : 1 ≤ u := by
      by_contra hn
      push Not at hn
      have : u ^ 20 < 1 := pow_lt_one₀ hu.le hn (by norm_num)
      linarith
    calc 2 ≤ κ := hκ2
      _ = u ^ 20 := huκ.symm
      _ ≤ u ^ 22 := pow_le_pow_right₀ h1 (by norm_num)
  set x₀ : ℝ := 1 / u ^ 22 with hx₀
  have hx00 : 0 < x₀ := by positivity
  have hx01 : x₀ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hu22
  set A : ℝ := 2 ^ 28 / u ^ 22 with hA
  let F : ℝ → ℝ := fun x => Real.log (Z Γ (act κ x) ∅) +
    N / 2 * (2 * Real.log x + (D - 2) * Real.log (D - x) + A * x ^ (1 / 4 : ℝ))
  have hact0 : ∀ x, 0 < x → 0 ≤ act κ x := fun x hx => div_nonneg (Real.sqrt_nonneg _) hx.le
  -- continuity
  have cont : ContinuousOn F (Set.Icc x₀ 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hx00 hx.1
    have c1 : ContinuousAt (act κ) x := by
      unfold act
      exact ((continuousAt_const.sub continuousAt_id).div_const _).sqrt.div continuousAt_id hx0.ne'
    have c2 : ContinuousAt (fun x => Z Γ (act κ x) ∅) x :=
      ContinuousAt.comp (f := act κ) (g := fun t => Z Γ t ∅) (hasDerivAt_Z ∅ _).continuousAt c1
    have c3 : Z Γ (act κ x) ∅ ≠ 0 := (lt_of_lt_of_le one_pos (Z_ge_one (hact0 x hx0) ∅)).ne'
    have c4 : (D : ℝ) - x ≠ 0 := by have := hx.2; intro h; linarith
    refine ContinuousAt.continuousWithinAt ?_
    refine (c2.log c3).add (continuousAt_const.mul ?_)
    refine ((continuousAt_const.mul (Real.continuousAt_log hx0.ne')).add
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).log c4))).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')))
  -- the derivative
  have deriv : ∀ x, x₀ < x → x < 1 → ∃ d, HasDerivAt F d x ∧ 0 ≤ d := by
    intro x hx hx1
    have hx0 : 0 < x := hx00.trans hx
    have hs0 : 0 < 1 - x := by linarith
    have hDx : 0 < (D : ℝ) - x := by linarith
    set t := act κ x with ht
    have ht0 : 0 < t := div_pos (Real.sqrt_pos.mpr (by positivity)) hx0
    have htx := act_sq hκ0 hx0 hx1.le
    rw [← ht] at htx
    set v : ℝ := x ^ (1 / 4 : ℝ) with hv
    have hv0 : 0 < v := Real.rpow_pos_of_pos hx0 _
    have hv4 : v ^ 4 = x := by
      rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have hv1 : v < 1 := Real.rpow_lt_one hx0.le hx1 (by norm_num)
    have hvu : 1 ≤ u ^ 22 * v ^ 4 := by
      rw [hv4]
      have := mul_le_mul_of_nonneg_left hx.le (show (0 : ℝ) ≤ u ^ 22 by positivity)
      rwa [hx₀, mul_one_div_cancel (by positivity)] at this
    have key := matched_le h (by omega) hκ hx0 hx1 ht0 htx
      (error_le h hD hκ hu huκ hv0 hv1 hv4 hvu ht0 htx)
    set Z₀ := Z Γ t ∅ with hZ₀
    have hZ0 : 0 < Z₀ := Z_pos ht0 ∅
    set Z' := ∑ σ ∈ mats Γ ∅, (σ.supportFinset.card : ℝ) * t ^ (σ.supportFinset.card - 1) with hZ'
    have hm : t * Z' = Fintype.card V * Z₀ - ∑ v, Z Γ t {v} := mul_deriv_Z t
    rw [← hm] at key
    have d1 : HasDerivAt (fun x => Z Γ (act κ x) ∅) (Z' * -(t * ((2 - x) / (2 * x * (1 - x))))) x := by
      have := (hasDerivAt_Z (Γ := Γ) ∅ (act κ x)).comp x (hasDerivAt_act hκ0 hx0 hx1)
      exact this
    have d2 := d1.log hZ0.ne'
    have d3 : HasDerivAt (fun x : ℝ => 2 * Real.log x + (D - 2) * Real.log (D - x) +
        A * x ^ (1 / 4 : ℝ)) (2 * x⁻¹ + (D - 2) * (-1 / (D - x)) +
          A * (1 / 4 * x ^ (1 / 4 - 1 : ℝ))) x := by
      refine ((((Real.hasDerivAt_log hx0.ne').const_mul 2).add
        (HasDerivAt.const_mul _ (HasDerivAt.log ?_ hDx.ne'))).add
        ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).const_mul A))
      exact (hasDerivAt_id' x).const_sub (D : ℝ)
    refine ⟨_, d2.add (d3.const_mul (N / 2)), ?_⟩
    have e1 : x ^ (1 / 4 - 1 : ℝ) = v / x := by rw [Real.rpow_sub hx0, Real.rpow_one]
    have e2 : Z' * -(t * ((2 - x) / (2 * x * (1 - x)))) / Z₀ =
        -((2 - x) / (2 * x * (1 - x))) * (t * Z' / Z₀) := by ring
    have e3 : t * Z' / Z₀ ≤ (D * (1 - x) / (D - x) + (1 - x) * (2 ^ 25 * v / u ^ 22)) * N := by
      rw [div_le_iff₀ hZ0]
      refine key.trans_eq (by ring)
    have e4 : 0 ≤ (2 - x) / (2 * x * (1 - x)) := div_nonneg (by linarith) (by positivity)
    have e5 := mul_le_mul_of_nonneg_left e3 e4
    rw [e1, e2]
    have e6 : (2 - x) / (2 * x * (1 - x)) *
        ((D * (1 - x) / (D - x) + (1 - x) * (2 ^ 25 * v / u ^ 22)) * N) =
        N / 2 * (2 * x⁻¹ + (D - 2) * (-1 / (D - x)) + (2 - x) / x * (2 ^ 25 * v / u ^ 22)) := by
      field_simp
      ring
    rw [e6] at e5
    have e7 : (2 - x) / x * (2 ^ 25 * v / u ^ 22) ≤ A * (1 / 4 * (v / x)) := by
      have : A * (1 / 4 * (v / x)) = 2 / x * (2 ^ 25 * v / u ^ 22) := by rw [hA]; field_simp; norm_num
      rw [this]
      gcongr
      linarith
    have e8 : N / 2 * (2 * x⁻¹ + (D - 2) * (-1 / (D - x)) + (2 - x) / x * (2 ^ 25 * v / u ^ 22)) ≤
        N / 2 * (2 * x⁻¹ + (D - 2) * (-1 / (D - x)) + A * (1 / 4 * (v / x))) := by gcongr
    linarith
  have mono : MonotoneOn F (Set.Icc x₀ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d, hd, _⟩ := deriv x hx.1 hx.2
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d, hd, hd0⟩ := deriv x hx.1 hx.2
      rwa [hd.deriv]
  have h1 := mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show x₀ ≤ 1 by linarith)
  have hF1 : F 1 = N / 2 * ((D - 2) * Real.log κ + A) := by
    have : act κ 1 = 0 := by simp [act]
    simp only [F, this, Z_zero, Real.log_one, Real.one_rpow, ← hκ]
    ring
  -- the end point
  set t₀ := act κ x₀ with ht₀
  have hs0 : 0 < 1 - x₀ := by linarith
  have ht00 : 0 < t₀ := div_pos (Real.sqrt_pos.mpr (by positivity)) hx00
  have h2 := pms_le_Z (Γ := Γ) (par := par) ht00
  have hpm' : (0 : ℝ) < (pms Γ par).card := by exact_mod_cast hpm
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul hpm'.ne' (by positivity), Real.log_pow] at h3
  have h4 : Real.log t₀ = 1 / 2 * (Real.log (1 - x₀) - Real.log κ) - Real.log x₀ := by
    rw [ht₀, act, Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' hx00.ne',
      Real.log_sqrt (by positivity), Real.log_div hs0.ne' hκ0.ne']
    ring
  have h5 : F x₀ = Real.log (Z Γ t₀ ∅) +
      N / 2 * (2 * Real.log x₀ + (D - 2) * Real.log (D - x₀) + A * x₀ ^ (1 / 4 : ℝ)) := rfl
  rw [hF1, h5] at h1
  have hx14 : 0 ≤ A * x₀ ^ (1 / 4 : ℝ) := by positivity
  -- logarithms at the end point
  have l1 : -Real.log (1 - x₀) ≤ 2 * x₀ := by
    have := Real.one_sub_inv_le_log_of_pos hs0
    have h6 : (1 - x₀)⁻¹ ≤ 1 + 2 * x₀ := by
      rw [inv_le_iff_one_le_mul₀ hs0]
      nlinarith
    linarith
  have l2 : Real.log D - Real.log (D - x₀) ≤ 2 * x₀ / D := by
    have hDx : 0 < (D : ℝ) - x₀ := by linarith
    have := Real.log_le_sub_one_of_pos (show 0 < (D : ℝ) / (D - x₀) by positivity)
    rw [Real.log_div (by linarith) hDx.ne'] at this
    refine this.trans ?_
    rw [div_sub_one hDx.ne', div_le_div_iff₀ hDx (by linarith)]
    nlinarith
  have l3 : (D - 2) * (Real.log D - Real.log (D - x₀)) ≤ 2 * x₀ := by
    calc (D - 2) * (Real.log D - Real.log (D - x₀)) ≤ (D - 2) * (2 * x₀ / D) :=
          mul_le_mul_of_nonneg_left l2 (by linarith)
      _ ≤ D * (2 * x₀ / D) := by gcongr; linarith
      _ = _ := by field_simp
  have l4 : A + 4 * x₀ ≤ 2 ^ 29 / u ^ 22 := by
    rw [hA, hx₀, mul_one_div, ← add_div]
    gcongr
    norm_num
  have final : Real.log (pms Γ par).card ≤
      N / 2 * ((D - 2) * Real.log κ + A - (D - 2) * Real.log (D - x₀) - Real.log (1 - x₀) +
        Real.log κ) := by
    rw [h4] at h3
    have e : N * (1 / 2 * (Real.log (1 - x₀) - Real.log κ) - Real.log x₀) =
        N / 2 * (Real.log (1 - x₀) - Real.log κ - 2 * Real.log x₀) := by ring
    rw [e] at h3
    have h6 := mul_nonneg (show 0 ≤ N / 2 by positivity) hx14
    clear_value N A x₀ t₀ F
    linarith
  refine final.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  clear_value N A x₀ t₀ F
  linarith

end CubeCount
