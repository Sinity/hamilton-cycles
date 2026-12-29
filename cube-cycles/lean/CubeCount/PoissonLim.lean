import CubeCount.CoreMean

/-! # The Poisson limit

`PP μ g` is the mean of `g` for two independent Poisson variables of mean `μ`. The means `Eb` over binomial
variables converge to it (`Vb_lim`). -/

namespace CubeCount
open Finset Filter Topology

/-- Poisson weights. -/
noncomputable def po (μ : ℝ) (i : ℕ) : ℝ := Real.exp (-μ) * μ ^ i / i.factorial

/-- The mean for two independent Poisson variables. -/
noncomputable def PP (μ : ℝ) (g : ℕ → ℕ → ℝ) : ℝ := ∑' x : ℕ × ℕ, po μ x.1 * po μ x.2 * g x.1 x.2

/-- Polynomial growth. -/
def Growth (g : ℕ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ a b, |g a b| ≤ B * ((1 + (a : ℝ)) ^ 2 * (1 + (b : ℝ)) ^ 2)

/-- The dominating sequence. -/
noncomputable def dom (X : ℝ) (i : ℕ) : ℝ := X ^ i / i.factorial * (1 + (i : ℝ)) ^ 2

theorem dom_nonneg {X : ℝ} (hX : 0 ≤ X) (i : ℕ) : 0 ≤ dom X i := by unfold dom; positivity

theorem dom_summable {X : ℝ} (hX : 0 ≤ X) : Summable (dom X) := by
  refine Summable.of_nonneg_of_le (dom_nonneg hX) (fun i => ?_) (Real.summable_pow_div_factorial (4 * X))
  have h1 : (1 + (i : ℝ)) ^ 2 ≤ 4 ^ i := by
    have h2 : 1 + (i : ℝ) ≤ 2 ^ i := by
      have : 1 + i ≤ 2 ^ i := by have := Nat.lt_two_pow_self (n := i); omega
      exact_mod_cast this
    calc (1 + (i : ℝ)) ^ 2 ≤ (2 ^ i) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc dom X i ≤ X ^ i / i.factorial * 4 ^ i := by unfold dom; gcongr
    _ = (4 * X) ^ i / i.factorial := by rw [mul_pow]; ring

theorem dom2_summable {X : ℝ} (hX : 0 ≤ X) (B : ℝ) :
    Summable fun x : ℕ × ℕ => dom X x.1 * dom X x.2 * B :=
  ((dom_summable hX).mul_of_nonneg (dom_summable hX) (dom_nonneg hX) (dom_nonneg hX)).mul_right B

theorem po_nonneg {μ : ℝ} (h : 0 ≤ μ) (i : ℕ) : 0 ≤ po μ i := by unfold po; positivity

theorem po_le {μ X : ℝ} (h : 0 ≤ μ) (hX : μ ≤ X) (i : ℕ) : po μ i ≤ X ^ i / i.factorial := by
  unfold po
  have h1 : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc Real.exp (-μ) * μ ^ i / i.factorial ≤ 1 * X ^ i / i.factorial := by gcongr
    _ = _ := by rw [one_mul]

theorem bin_nonneg {D : ℕ} {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (i : ℕ) : 0 ≤ bin D π i := by
  have : 0 ≤ 1 - π := by linarith
  rw [bin]; positivity

theorem bin_le {D : ℕ} {π X : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (hX : D * π ≤ X) (i : ℕ) :
    bin D π i ≤ X ^ i / i.factorial := by
  have h2 : 0 ≤ 1 - π := by linarith
  have h3 : (1 - π) ^ (D - i) ≤ 1 := pow_le_one₀ h2 (by linarith)
  have h4 : (D.choose i : ℝ) ≤ (D : ℝ) ^ i / i.factorial := Nat.choose_le_pow_div i D
  calc bin D π i ≤ (D : ℝ) ^ i / i.factorial * π ^ i * 1 := by rw [bin]; gcongr
    _ = (D * π) ^ i / i.factorial := by rw [mul_pow]; ring
    _ ≤ _ := by
        have : 0 ≤ D * π := by positivity
        gcongr

theorem term_le {g : ℕ → ℕ → ℝ} {B X u v : ℝ} (hg : Growth g B) (hX : 0 ≤ X) {a b : ℕ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u ≤ X ^ a / a.factorial) (hv : v ≤ X ^ b / b.factorial) :
    ‖u * v * g a b‖ ≤ dom X a * dom X b * B := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hu0 hv0)]
  calc u * v * |g a b| ≤ (X ^ a / a.factorial) * (X ^ b / b.factorial) *
        (B * ((1 + (a : ℝ)) ^ 2 * (1 + (b : ℝ)) ^ 2)) := by
        have := hg a b
        gcongr
    _ = _ := by unfold dom; ring

theorem Eb_eq (D : ℕ) (π : ℝ) (g : ℕ → ℕ → ℝ) :
    Eb D π g = ∑' x : ℕ × ℕ, bin D π x.1 * bin D π x.2 * g x.1 x.2 := by
  rw [Eb, ← sum_product', tsum_eq_sum]
  intro x hx
  rw [mem_product, not_and_or, mem_range, mem_range, not_lt, not_lt] at hx
  rcases hx with hx | hx
  · have : bin D π x.1 = 0 := by rw [bin, Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this]; ring
  · have : bin D π x.2 = 0 := by rw [bin, Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this]; ring

/-- The binomial weights along the odd numbers. -/
theorem bin_lim {π : ℕ → ℝ} {μ : ℝ} (h : Tendsto (fun p : ℕ => ((2 * p - 1 : ℕ) : ℝ) * π p) atTop (𝓝 μ))
    (i : ℕ) : Tendsto (fun p : ℕ => bin (2 * p - 1) (π p) i) atTop (𝓝 (po μ i)) := by
  have half : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  let P : ℕ → ℝ := fun n => if n % 2 = 1 then π ((n + 1) / 2) else μ / n
  have hP : Tendsto (fun n : ℕ => (n : ℝ) * P n) atTop (𝓝 μ) := by
    have h1 : Tendsto (fun n : ℕ => if n % 2 = 1 then
        ((2 * ((n + 1) / 2) - 1 : ℕ) : ℝ) * π ((n + 1) / 2) else μ) atTop (𝓝 μ) :=
      Tendsto.if' (h.comp half) tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    by_cases hc : n % 2 = 1
    · have e : 2 * ((n + 1) / 2) - 1 = n := by omega
      simp only [P, hc, ite_true, e]
    · simp only [P, hc, ite_false]; field_simp
  have h2 := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop i hP
  have odd' : Tendsto (fun p : ℕ => 2 * p - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩
  refine (h2.comp odd').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have e1 : (2 * p - 1) % 2 = 1 := by omega
  have e2 : (2 * p - 1 + 1) / 2 = p := by omega
  simp only [Function.comp, P, e1, ite_true, e2, bin]

/-- **Binomial to Poisson.** -/
theorem Eb_lim {π : ℕ → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (h0 : ∀ᶠ p in atTop, 0 ≤ π p ∧ π p ≤ 1)
    (h : Tendsto (fun p : ℕ => ((2 * p - 1 : ℕ) : ℝ) * π p) atTop (𝓝 μ)) {g : ℕ → ℕ → ℝ} {B : ℝ}
    (hg : Growth g B) : Tendsto (fun p : ℕ => Eb (2 * p - 1) (π p) g) atTop (𝓝 (PP μ g)) := by
  simp only [Eb_eq]
  have hX : 0 ≤ μ + 1 := by linarith
  refine tendsto_tsum_of_dominated_convergence (dom2_summable hX B)
    (fun x => ((bin_lim h x.1).mul (bin_lim h x.2)).mul_const _) ?_
  filter_upwards [h0, h.eventually_lt_const (by linarith : μ < μ + 1)] with p hp hp2 x
  exact term_le hg hX (bin_nonneg hp.1 hp.2 _) (bin_nonneg hp.1 hp.2 _) (bin_le hp.1 hp.2 hp2.le _)
    (bin_le hp.1 hp.2 hp2.le _)

/-- Continuity in the parameter. -/
theorem PP_lim {x : ℕ → ℝ} {μ : ℝ} (h0 : ∀ h, 0 ≤ x h) (h : Tendsto x atTop (𝓝 μ))
    {g : ℕ → ℕ → ℝ} {B : ℝ} (hg : Growth g B) :
    Tendsto (fun h => PP (x h) g) atTop (𝓝 (PP μ g)) := by
  have hμ : 0 ≤ μ := ge_of_tendsto' h h0
  have hX : 0 ≤ μ + 1 := by linarith
  have w : ∀ i, Tendsto (fun h => po (x h) i) atTop (𝓝 (po μ i)) := fun i => by
    unfold po
    exact ((((Real.continuous_exp.tendsto _).comp h.neg).mul (h.pow i))).div_const _
  refine tendsto_tsum_of_dominated_convergence (dom2_summable hX B)
    (fun y => ((w y.1).mul (w y.2)).mul_const _) ?_
  filter_upwards [h.eventually_lt_const (by linarith : μ < μ + 1)] with k hk y
  exact term_le hg hX (po_nonneg (h0 k) _) (po_nonneg (h0 k) _) (po_le (h0 k) hk.le _)
    (po_le (h0 k) hk.le _)

theorem growth_all {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) :
    Growth (ph y₀) (Bs y₀) ∧ Growth (ph' y₀) (Bs y₀) ∧ Growth pm (Bs y₀) := by
  have B0 : 0 ≤ Bs y₀ := by
    have : 0 < 1 / (1 - y₀) := by
      have : 0 < 1 - y₀ := by linarith
      positivity
    rw [Bs]; positivity
  have key : ∀ a b : ℕ, Bs y₀ * ((max a b : ℕ) : ℝ) ^ 2 ≤
      Bs y₀ * ((1 + (a : ℝ)) ^ 2 * (1 + (b : ℝ)) ^ 2) := by
    intro a b
    refine mul_le_mul_of_nonneg_left ?_ B0
    rw [← mul_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    have : max a b ≤ (1 + a) * (1 + b) := max_le (by nlinarith) (by nlinarith)
    exact_mod_cast this
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · exact (Bs_bounds h0 h1 (le_max_left a b) (le_max_right a b)).1.trans (key a b)
  · exact (Bs_bounds h0 h1 (le_max_left a b) (le_max_right a b)).2.1.trans (key a b)
  · exact (Bs_bounds h0 h1 (le_max_left a b) (le_max_right a b)).2.2.trans (key a b)

/-! ## The probability of a long path -/

/-- The limit of `oh`. -/
noncomputable def sh (l : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => 1 - Real.exp (-(l * sh l h))

theorem sh_mem {l : ℝ} (hl : 0 < l) : ∀ h, 0 < sh l h ∧ sh l h ≤ 1
  | 0 => ⟨one_pos, le_rfl⟩
  | h + 1 => by
    have ih := (sh_mem hl h).1
    have : Real.exp (-(l * sh l h)) < 1 := Real.exp_lt_one_iff.mpr (by
      have := mul_pos hl ih; linarith)
    rw [sh]
    exact ⟨by linarith, by linarith [Real.exp_pos (-(l * sh l h))]⟩

theorem oh_lim {c : ℝ} (hc : 0 < c) : ∀ h, Tendsto (fun p : ℕ => oh (2 * p - 2) (c / p) h) atTop
    (𝓝 (sh (2 * c) h))
  | 0 => tendsto_const_nhds
  | h + 1 => by
    have ih := oh_lim hc h
    simp only [oh, sh]
    refine tendsto_const_nhds.sub ?_
    -- `(1 - x) ^ (2 p - 1) = ((1 - x) ^ p) ^ 2 / (1 - x)`
    have g0 : Tendsto (fun p : ℕ => (p : ℝ) * (-(c / p * oh (2 * p - 2) (c / p) h))) atTop
        (𝓝 (-(c * sh (2 * c) h))) := by
      refine ((ih.const_mul c).neg).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      field_simp
    have g1 := Real.tendsto_one_add_pow_exp_of_tendsto g0
    have g2 : Tendsto (fun p : ℕ => 1 - c / p * oh (2 * p - 2) (c / p) h) atTop (𝓝 1) := by
      have h1 : Tendsto (fun p : ℕ => c / (p : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
      have := (h1.mul ih).const_sub 1
      simpa using this
    have g3 := (g1.pow 2).div g2 one_ne_zero
    have e : Real.exp (-(c * sh (2 * c) h)) ^ 2 / 1 = Real.exp (-(2 * c * sh (2 * c) h)) := by
      rw [div_one, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e] at g3
    refine g3.congr' ?_
    filter_upwards [eventually_ge_atTop 1, g2.eventually_ne one_ne_zero] with p hp hne
    rw [Pi.div_apply, div_eq_iff hne, ← pow_succ, ← pow_mul, ← sub_eq_add_neg]
    congr 1; omega

theorem pip_lim {c : ℝ} (hc : 0 < c) (h : ℕ) :
    Tendsto (fun p : ℕ => ((2 * p - 1 : ℕ) : ℝ) * pip c h p) atTop (𝓝 (2 * c * sh (2 * c) h)) := by
  have h1 : Tendsto (fun p : ℕ => 2 * c - c * (1 / (p : ℝ))) atTop (𝓝 (2 * c)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul c).const_sub (2 * c)
  refine (h1.mul (oh_lim hc h)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [pip, Nat.cast_sub (by omega)]
  push_cast
  field_simp

theorem pip_mem {c : ℝ} (hc : 0 < c) (h : ℕ) : ∀ᶠ p : ℕ in atTop, 0 ≤ pip c h p ∧ pip c h p ≤ 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop c, eventually_ge_atTop 1]
    with p hp hp1
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have a0 : 0 ≤ c / p := by positivity
  have a1 : c / p ≤ 1 := (div_le_one p0).mpr hp
  obtain ⟨b0, b1⟩ := oh_mem (d := 2 * p - 2) a0 a1 h
  rw [pip]
  exact ⟨mul_nonneg a0 b0, by nlinarith⟩

/-- Convergence to the fixed point. -/
theorem sh_lim {μ : ℝ} (hμ : 0 < μ) (hμ2 : μ < Real.exp μ - 1) :
    Tendsto (sh (μ / (1 - Real.exp (-μ)))) atTop (𝓝 (1 - Real.exp (-μ))) := by
  set s := 1 - Real.exp (-μ) with hs
  have s0 : 0 < s := by
    have : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hs]; linarith
  set l := μ / s with hl
  have l0 : 0 < l := by positivity
  have ls : l * s = μ := by rw [hl]; field_simp
  set κ := l * Real.exp (-μ) with hκ
  have κ0 : 0 ≤ κ := by positivity
  have κ1 : κ < 1 := by
    rw [hκ, hl, div_mul_eq_mul_div, div_lt_one s0, hs]
    have h1 : Real.exp (-μ) * Real.exp μ = 1 := by rw [← Real.exp_add]; simp
    have h2 := Real.exp_pos (-μ)
    nlinarith
  have key : ∀ h, 0 ≤ sh l h - s ∧ sh l h - s ≤ κ ^ h := by
    intro h
    induction h with
    | zero =>
      simp only [sh, pow_zero]
      have := Real.exp_pos (-μ)
      constructor <;> linarith
    | succ h ih =>
      have e : sh l (h + 1) - s = Real.exp (-μ) * (1 - Real.exp (-(l * (sh l h - s)))) := by
        have : Real.exp (-(l * sh l h)) = Real.exp (-μ) * Real.exp (-(l * (sh l h - s))) := by
          rw [← Real.exp_add]; congr 1; rw [mul_sub, ls]; ring
        rw [sh, this, hs]; ring
      have p1 : 0 ≤ l * (sh l h - s) := mul_nonneg l0.le ih.1
      have p2 : Real.exp (-(l * (sh l h - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have p3 := Real.add_one_le_exp (-(l * (sh l h - s)))
      have p4 := Real.exp_pos (-μ)
      rw [e]
      constructor
      · exact mul_nonneg p4.le (by linarith)
      · calc _ ≤ Real.exp (-μ) * (l * (sh l h - s)) := by gcongr; linarith
          _ ≤ Real.exp (-μ) * (l * κ ^ h) := by gcongr; exact ih.2
          _ = _ := by rw [pow_succ, hκ]; ring
  have h1 : Tendsto (fun h => sh l h - s) atTop (𝓝 0) :=
    squeeze_zero (fun h => (key h).1) (fun h => (key h).2) (tendsto_pow_atTop_nhds_zero_of_lt_one κ0 κ1)
  simpa using h1.add_const s

/-- The value for two Poisson variables. -/
noncomputable def Vp (μ y₀ : ℝ) : ℝ := PP μ (ph y₀) + PP μ (ph' y₀) ^ 2 / (2 * PP μ pm)

/-- **The limit of the bound.** -/
theorem Vb_lim {μ y₀ ε : ℝ} (hμ : 0 < μ) (hμ2 : μ < Real.exp μ - 1) (h0 : 0 < y₀) (h1 : y₀ < 1)
    (hpm : 0 < PP μ pm) (hε : 0 < ε) : ∃ h : ℕ, ∀ᶠ p : ℕ in atTop,
      0 < Eb (2 * p - 1) (pip (μ / (1 - Real.exp (-μ)) / 2) h p) pm ∧
      Vb (2 * p - 1) (pip (μ / (1 - Real.exp (-μ)) / 2) h p) y₀ < Vp μ y₀ + ε := by
  set l := μ / (1 - Real.exp (-μ)) with hl
  have s0 : 0 < 1 - Real.exp (-μ) := by
    have : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have l0 : 0 < l := by positivity
  have c0 : 0 < l / 2 := by positivity
  obtain ⟨g1, g2, g3⟩ := growth_all h0 h1
  -- the limit in `h`
  have x0 : ∀ h, 0 ≤ l * sh l h := fun h => mul_nonneg l0.le (sh_mem l0 h).1.le
  have xl : Tendsto (fun h => l * sh l h) atTop (𝓝 μ) := by
    have := (sh_lim hμ hμ2).const_mul l
    rwa [← hl, show l * (1 - Real.exp (-μ)) = μ by rw [hl]; field_simp] at this
  have a1 := PP_lim x0 xl g1
  have a2 := PP_lim x0 xl g2
  have a3 := PP_lim x0 xl g3
  have a4 : Tendsto (fun h => Vp (l * sh l h) y₀) atTop (𝓝 (Vp μ y₀)) :=
    a1.add ((a2.pow 2).div (a3.const_mul 2) (by positivity))
  obtain ⟨h, h2, h3⟩ := ((a4.eventually_lt_const (by linarith : Vp μ y₀ < Vp μ y₀ + ε)).and
    (a3.eventually_const_lt hpm)).exists
  refine ⟨h, ?_⟩
  -- the limit in `p`
  have b0 := pip_lim c0 h
  rw [show 2 * (l / 2) = l by ring] at b0
  have b1 := Eb_lim (x0 h) (pip_mem c0 h) b0 g1
  have b2 := Eb_lim (x0 h) (pip_mem c0 h) b0 g2
  have b3 := Eb_lim (x0 h) (pip_mem c0 h) b0 g3
  have b4 : Tendsto (fun p : ℕ => Vb (2 * p - 1) (pip (l / 2) h p) y₀) atTop (𝓝 (Vp (l * sh l h) y₀)) :=
    b1.add ((b2.pow 2).div (b3.const_mul 2) (by positivity))
  exact (b3.eventually_const_lt h3).and (b4.eventually_lt_const h2)

end CubeCount
