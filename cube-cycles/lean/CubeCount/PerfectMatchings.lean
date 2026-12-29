import CubeCount.Squares
import CubeCount.Short

/-! # Perfect matchings of regular subgraphs of a cube (Proposition 2.1) -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

/-- A `D`-regular bipartite graph that embeds in a cube of dimension at most `4 D`. -/
structure CubeLike {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (par : V → Bool) (D : ℕ) : Prop where
  reg : ∀ v, #{u | Γ.Adj v u} = D
  bip : ∀ u v, Γ.Adj u v → par v = !par u
  co : ∀ a b, a ≠ b → #{u | Γ.Adj a u ∧ Γ.Adj b u} ≤ 2
  emb : ∃ (q : ℕ) (φ : V → Fin q → Bool), q ≤ 4 * D ∧ Function.Injective φ ∧
    ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a)

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {par : V → Bool} {D : ℕ}

/-- The proportion of matched vertices, given a bound for the error terms. -/
theorem matched_le (h : CubeLike Γ par D) (hD : 2 ≤ D) {κ : ℝ} (hκ : κ = D - 1) {x t : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) (htx : t ^ 2 * x ^ 2 = (1 - x) / κ) {Er : ℝ}
    (hEr : ((1 - x) / κ) ^ 2 * ∑ σ ∈ mats Γ ∅, wt t σ * trace (alt Γ σ ^ 2) +
      (1 - x) ^ 2 * (Fintype.card V * (32 * √κ / κ ^ 2 + 4096 / κ ^ 2 + 2 ^ 24 / κ ^ 4 / x)) *
        Z Γ t ∅ ≤ (1 - x) * Er * (Fintype.card V * Z Γ t ∅)) :
    Fintype.card V * Z Γ t ∅ - ∑ v, Z Γ t {v} ≤
      (D * (1 - x) / (D - x) + (1 - x) * Er) * (Fintype.card V * Z Γ t ∅) := by
  obtain ⟨q, φ, hq, hφ, hcube⟩ := h.emb
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  have hDx : 0 < (D : ℝ) - x := by linarith
  have h1 := unmatched_lower (by omega) h.reg h.bip ht hx (by
    rw [mul_assoc, htx, ← hκ]; field_simp; ring)
  rw [← hκ, htx] at h1
  set y := (1 - x) / κ with hy
  have hs : κ * y = 1 - x := by rw [hy]; field_simp
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hκ0.le
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set Z₀ := Z Γ t ∅ with hZ₀
  have hNZ : 0 ≤ N * Z₀ := mul_nonneg (by positivity) (Z_pos ht ∅).le
  -- the error terms
  have h2 : ∑ σ ∈ mats Γ ∅, wt t σ * ∑ i ∈ range (Fintype.card V), y ^ (i + 1) *
      ∑ l ∈ range i, κ ^ l * trace (alt Γ σ ^ (i - l + 1)) ≤ 1 / x * ((1 - x) * Er * (N * Z₀)) := by
    refine le_trans (sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left
      (alt_sum_le hD h.reg hq hφ hcube hσ hκ hx hx1.le hy0 hs _) (wt_pos ht σ).le) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hEr (by positivity))
    have e : ∀ σ : Perm V, ∀ c : ℝ, wt t σ * (1 / x * (y ^ 2 * trace (alt Γ σ ^ 2) + c)) =
        1 / x * (y ^ 2 * (wt t σ * trace (alt Γ σ ^ 2))) + 1 / x * c * wt t σ := fun σ c => by ring
    simp only [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hZ₀, Z]
    ring
  have e1 : 1 + D * t ^ 2 * x = (D - x) / (κ * x) := by
    have : t ^ 2 = y / x ^ 2 := by rw [eq_div_iff (by positivity)]; exact htx
    rw [this, hy, hκ]
    have : (D : ℝ) - 1 ≠ 0 := by rw [← hκ]; exact hκ0.ne'
    field_simp
    ring
  rw [e1] at h1
  have h3 : κ * x / (D - x) * (N * Z₀ - 1 / x * ((1 - x) * Er * (N * Z₀))) ≤ ∑ v, Z Γ t {v} := by
    have h4 : N * Z₀ - 1 / x * ((1 - x) * Er * (N * Z₀)) ≤
        (D - x) / (κ * x) * ∑ v, Z Γ t {v} := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ κ * x / (D - x) by positivity)
    refine h5.trans_eq ?_
    field_simp
  have hEr0 : 0 ≤ (1 - x) * Er * (N * Z₀) := by
    refine le_trans ?_ hEr
    refine add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun σ _ =>
      mul_nonneg (wt_pos ht σ).le (trace_alt_nonneg σ 2))) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Z_pos ht ∅).le
  have e2 : κ * x / (D - x) * (N * Z₀ - 1 / x * ((1 - x) * Er * (N * Z₀))) =
      N * Z₀ - D * (1 - x) / (D - x) * (N * Z₀) - κ / (D - x) * ((1 - x) * Er * (N * Z₀)) := by
    rw [hκ]; field_simp; ring
  have e3 : κ / (D - x) * ((1 - x) * Er * (N * Z₀)) ≤ (1 - x) * Er * (N * Z₀) := by
    refine mul_le_of_le_one_left hEr0 ?_
    rw [div_le_one hDx, hκ]; linarith
  rw [e2] at h3
  have e4 : (D * (1 - x) / (D - x) + (1 - x) * Er) * (N * Z₀) =
      D * (1 - x) / (D - x) * (N * Z₀) + (1 - x) * Er * (N * Z₀) := by ring
  rw [e4]
  linarith

/-- The constant in the exponent of the weighted Brègman bound. -/
theorem delta_le {D : ℕ} (hD : 3 ≤ D) {κ : ℝ} (hκ : κ = D - 1) :
    Real.exp (g D / 2) / √(D / Real.exp 1) - 1 ≤ 1000 / √κ := by
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ0 : 2 ≤ κ := by rw [hκ]; linarith
  have hκp : 0 < √κ := Real.sqrt_pos.mpr (by linarith)
  have hsq : √κ ^ 2 = κ := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ √κ := by nlinarith
  -- logarithms
  have lg : ∀ z : ℝ, 0 < z → Real.log z ≤ 2 * √z := fun z hz => by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz)
    rw [Real.log_sqrt hz.le] at h1
    linarith
  have sD : √(D : ℝ) ≤ 2 * √κ := by
    rw [show 2 * √κ = √(4 * κ) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by rw [hκ]; linarith)
  have sD2 : √((D : ℝ) + 2) ≤ 2 * √κ := by
    rw [show 2 * √κ = √(4 * κ) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by rw [hκ]; linarith)
  have h1 := g_le D (by omega)
  have h2 := G_le (d := D) (by omega)
  have h3 := lg D (by linarith)
  have h4 := lg (D + 2) (by linarith)
  set η := g D - (Real.log D - 1) with hη
  have hη1 : η ≤ 13 / √κ := by
    have h5 : η ≤ (1 + Real.log D + 2 * Real.log (D + 2)) / D := by
      rw [hη]
      have : (1 + Real.log D + 2 * Real.log (D + 2)) / D =
        (1 + Real.log D) / D + 2 * Real.log (D + 2) / D := by ring
      rw [this]; linarith
    refine h5.trans ?_
    rw [div_le_div_iff₀ (by linarith) hκp]
    have h6 : 1 + Real.log D + 2 * Real.log (D + 2) ≤ 13 * √κ := by linarith
    calc _ ≤ 13 * √κ * √κ := mul_le_mul_of_nonneg_right h6 hκp.le
      _ = 13 * κ := by rw [mul_assoc, ← sq, hsq]
      _ ≤ _ := by rw [hκ]; linarith
  have hη0 : 0 ≤ η := by
    have h5 : G D ≤ g D := by
      rw [G, g]
      refine div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast D.factorial_pos) ?_)
        (by positivity)
      rw [le_div_iff₀ (by norm_num), Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have : (0 : ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
      nlinarith [mul_pos this (show (0 : ℝ) < D by linarith)]
    have h6 := le_G (d := D) (by omega)
    rw [hη]; linarith
  have e1 : Real.exp (g D / 2) / √(D / Real.exp 1) = Real.exp (η / 2) := by
    have : √(D / Real.exp 1) = Real.exp ((Real.log D - 1) / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (Real.exp_pos _).le, ← Real.exp_add]
      rw [show (Real.log D - 1) / 2 + (Real.log D - 1) / 2 = Real.log D - 1 by ring, Real.exp_sub,
        Real.exp_log (by linarith)]
    rw [this, ← Real.exp_sub, hη]
    congr 1; ring
  rw [e1]
  have hs14 : 1.4 ≤ √κ := by nlinarith
  have h7 : η / 2 ≤ 6.5 / √κ := by
    calc η / 2 ≤ 13 / √κ / 2 := by linarith
      _ = _ := by ring
  have h8 : η / 2 ≤ 5 := h7.trans (by rw [div_le_iff₀ hκp]; linarith)
  have h9 : Real.exp (η / 2) - 1 ≤ η / 2 * Real.exp (η / 2) := by
    have := Real.add_one_le_exp (-(η / 2))
    have h10 := mul_le_mul_of_nonneg_right this (Real.exp_pos (η / 2)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h10
    linarith
  have h11 : Real.exp (η / 2) ≤ 150 := by
    refine (Real.exp_le_exp.mpr h8).trans ?_
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    have h12 := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 5 ≤ 2.72 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 5
      _ ≤ 150 := by norm_num
  calc Real.exp (η / 2) - 1 ≤ η / 2 * Real.exp (η / 2) := h9
    _ ≤ 6.5 / √κ * 150 := mul_le_mul h7 h11 (Real.exp_pos _).le (by positivity)
    _ = 975 / √κ := by ring
    _ ≤ _ := by gcongr; norm_num

/-- The error terms, in terms of `u = κ ^ (1/20)` and `v = x ^ (1/4)`. -/
theorem error_le (h : CubeLike Γ par D) (hD : 3 ≤ D) {κ : ℝ} (hκ : κ = D - 1) {u v x t : ℝ}
    (hu : 0 < u) (huκ : u ^ 20 = κ) (hv : 0 < v) (hv1 : v < 1) (hx : v ^ 4 = x)
    (hvu : 1 ≤ u ^ 22 * v ^ 4) (ht : 0 < t) (htx : t ^ 2 * x ^ 2 = (1 - x) / κ) :
    ((1 - x) / κ) ^ 2 * ∑ σ ∈ mats Γ ∅, wt t σ * trace (alt Γ σ ^ 2) +
      (1 - x) ^ 2 * (Fintype.card V * (32 * √κ / κ ^ 2 + 4096 / κ ^ 2 + 2 ^ 24 / κ ^ 4 / x)) *
        Z Γ t ∅ ≤ (1 - x) * (2 ^ 25 * v / u ^ 22) * (Fintype.card V * Z Γ t ∅) := by
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ2 : 2 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  have hx0 : 0 < x := by rw [← hx]; positivity
  have hx1 : x < 1 := by rw [← hx]; exact pow_lt_one₀ hv.le hv1 (by norm_num)
  have hs0 : 0 < 1 - x := by linarith
  have hu1 : 1 ≤ u := by
    by_contra hn
    push Not at hn
    have : u ^ 20 < 1 := pow_lt_one₀ hu.le hn (by norm_num)
    linarith
  have hsκ : √κ = u ^ 10 := by
    rw [← huκ, show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set Z₀ := Z Γ t ∅ with hZ₀
  have hZ : 0 < Z₀ := Z_pos ht ∅
  have hN0 : 0 ≤ N := by positivity
  -- consequences of `v ≥ u ^ (-11/2)`
  have pv : ∀ k m : ℕ, 11 * k ≤ 2 * m → 1 ≤ u ^ m * v ^ k := by
    intro k m hkm
    have h1 : 1 ≤ (u ^ 22 * v ^ 4) ^ k := one_le_pow₀ hvu
    have h2 : (u ^ 22 * v ^ 4) ^ k ≤ (u ^ m * v ^ k) ^ 4 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 4 k]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by omega)) (by positivity)
    by_contra hn
    push Not at hn
    have := pow_lt_one₀ (by positivity) hn (show 4 ≠ 0 by norm_num)
    linarith
  -- the squares
  set T := ∑ σ ∈ mats Γ ∅, wt t σ * trace (alt Γ σ ^ 2) with hT
  have hT0 : 0 ≤ T := sum_nonneg fun σ _ => mul_nonneg (wt_pos ht σ).le (trace_alt_nonneg σ 2)
  have hD2 : (D : ℝ) ≤ 2 * κ := by rw [hκ]; linarith
  have hNZ : 0 ≤ N * Z₀ := by positivity
  have sq1 : ((1 - x) / κ) ^ 2 * T ≤ (1 - x) * (20000 * v / u ^ 22) * (N * Z₀) := by
    rcases le_or_gt (u ^ 2 * v ^ 3) 1 with hc | hc
    · -- small `x`
      have h1 := squares_large (by omega) h.reg h.bip h.co ht
      rw [← hT, ← hN, ← hZ₀] at h1
      have hδ := delta_le hD hκ
      set w := √(D / Real.exp 1) with hw
      have hw0 : 0 < w := Real.sqrt_pos.mpr (by positivity)
      have hw2 : w ^ 2 = D / Real.exp 1 := Real.sq_sqrt (by positivity)
      set a := 1 / w / t with ha
      have ha0 : 0 < a := by positivity
      have h2 : (1 - x) * a ≤ 2 * x := by
        have h3 : ((1 - x) * a) ^ 2 ≤ (2 * x) ^ 2 := by
          have e2 : a ^ 2 = Real.exp 1 / (D * t ^ 2) := by
            rw [ha, div_pow, div_pow, one_pow, hw2]; field_simp
          have e3 : t ^ 2 = (1 - x) / κ / x ^ 2 := by rw [eq_div_iff (by positivity)]; exact htx
          have e4 : ((1 - x) * a) ^ 2 = (1 - x) * x ^ 2 * (Real.exp 1 * (κ / D)) := by
            rw [mul_pow, e2, e3]; field_simp
          have e5 : κ / D ≤ 1 := by rw [div_le_one (by linarith), hκ]; linarith
          have e6 : Real.exp 1 * (κ / D) ≤ 4 := by
            have := Real.exp_one_lt_d9
            have := Real.exp_pos 1
            nlinarith [show 0 ≤ κ / (D : ℝ) by positivity]
          rw [e4]
          calc (1 - x) * x ^ 2 * (Real.exp 1 * (κ / D)) ≤ 1 * x ^ 2 * 4 := by
                gcongr
                linarith
            _ = _ := by ring
        exact (abs_le_of_sq_le_sq' h3 (by positivity)).2
      have h3 : T ≤ 8 * κ * (a + 1000 / √κ) * (N * Z₀) := by
        refine h1.trans ?_
        have : 1 / w / t + (Real.exp (g D / 2) / w - 1) ≤ a + 1000 / √κ := by linarith
        calc 4 * D * N * (1 / w / t + (Real.exp (g D / 2) / w - 1)) * Z₀ ≤
            4 * D * N * (a + 1000 / √κ) * Z₀ := by gcongr
          _ = 4 * D * ((a + 1000 / √κ) * (N * Z₀)) := by ring
          _ ≤ 4 * (2 * κ) * ((a + 1000 / √κ) * (N * Z₀)) := by gcongr
          _ = _ := by ring
      have h4 : ((1 - x) / κ) ^ 2 * T ≤ (1 - x) * (16 * x / κ + 8000 / (κ * √κ)) * (N * Z₀) := by
        calc ((1 - x) / κ) ^ 2 * T ≤ ((1 - x) / κ) ^ 2 * (8 * κ * (a + 1000 / √κ) * (N * Z₀)) := by
              gcongr
          _ = (1 - x) * (8 / κ * ((1 - x) * a) + 8 / κ * ((1 - x) * (1000 / √κ))) * (N * Z₀) := by
              field_simp
          _ ≤ (1 - x) * (8 / κ * (2 * x) + 8 / κ * (1 * (1000 / √κ))) * (N * Z₀) := by
              gcongr
              linarith
          _ = _ := by field_simp; ring
      refine h4.trans ?_
      have h5 : 16 * x / κ ≤ 16 * v / u ^ 22 := by
        rw [← huκ, ← hx, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 16 * v ^ 4 * u ^ 22 = 16 * v * u ^ 20 * (u ^ 2 * v ^ 3) := by ring
          _ ≤ 16 * v * u ^ 20 * 1 := by gcongr
          _ = _ := by ring
      have h6 : 8000 / (κ * √κ) ≤ 8000 * v / u ^ 22 := by
        rw [hsκ, ← huκ, div_le_div_iff₀ (by positivity) (by positivity)]
        have := pv 1 8 (by norm_num)
        calc 8000 * u ^ 22 = 8000 * u ^ 22 * 1 := by ring
          _ ≤ 8000 * u ^ 22 * (u ^ 8 * v ^ 1) := by gcongr
          _ = _ := by ring
      have h7 : 16 * x / κ + 8000 / (κ * √κ) ≤ 20000 * v / u ^ 22 := by
        have : 16 * v / u ^ 22 + 8000 * v / u ^ 22 ≤ 20000 * v / u ^ 22 := by
          rw [← add_div]
          gcongr
          linarith
        linarith
      gcongr
    · -- large `x`
      have h1 := squares_small h.reg h.co ht
      rw [← hT, ← hN, ← hZ₀] at h1
      have e3 : t ^ 4 = ((1 - x) / κ / x ^ 2) ^ 2 := by
        have : t ^ 2 = (1 - x) / κ / x ^ 2 := by rw [eq_div_iff (by positivity)]; exact htx
        rw [← this]; ring
      have h2 : ((1 - x) / κ) ^ 2 * T ≤ (1 - x) * (8 / (κ ^ 2 * x ^ 4)) * (N * Z₀) := by
        calc ((1 - x) / κ) ^ 2 * T ≤ ((1 - x) / κ) ^ 2 * (2 * N * D ^ 2 * t ^ 4 * Z₀) := by gcongr
          _ ≤ ((1 - x) / κ) ^ 2 * (2 * N * (2 * κ) ^ 2 * t ^ 4 * Z₀) := by gcongr
          _ = (1 - x) ^ 4 * (8 / (κ ^ 2 * x ^ 4)) * (N * Z₀) := by
              rw [e3]; field_simp; ring
          _ ≤ (1 - x) * (8 / (κ ^ 2 * x ^ 4)) * (N * Z₀) := by
              gcongr
              exact pow_le_of_le_one hs0.le (by linarith) (by norm_num)
      refine h2.trans ?_
      have h3 : 1 ≤ u ^ 18 * v ^ 17 := by
        have a1 : 1 ≤ (u ^ 2 * v ^ 3) ^ 6 := one_le_pow₀ hc.le
        calc 1 ≤ (u ^ 2 * v ^ 3) ^ 6 := a1
          _ = u ^ 12 * v ^ 17 * v := by ring
          _ ≤ u ^ 18 * v ^ 17 * 1 := by
              gcongr
              · norm_num
          _ = _ := by ring
      have h4 : 8 / (κ ^ 2 * x ^ 4) ≤ 20000 * v / u ^ 22 := by
        rw [← huκ, ← hx, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 8 * u ^ 22 = 8 * u ^ 22 * 1 := by ring
          _ ≤ 20000 * u ^ 22 * (u ^ 18 * v ^ 17) := by gcongr; norm_num
          _ = _ := by ring
      gcongr
  have r3 : 32 * √κ / κ ^ 2 ≤ 32 * v / u ^ 22 := by
    rw [hsκ, ← huκ, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pv 1 8 (by norm_num)
    calc 32 * u ^ 10 * u ^ 22 = 32 * u ^ 32 * 1 := by ring
      _ ≤ 32 * u ^ 32 * (u ^ 8 * v ^ 1) := by gcongr
      _ = _ := by ring
  have r4 : 4096 / κ ^ 2 ≤ 4096 * v / u ^ 22 := by
    rw [← huκ, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pv 1 18 (by norm_num)
    calc 4096 * u ^ 22 = 4096 * u ^ 22 * 1 := by ring
      _ ≤ 4096 * u ^ 22 * (u ^ 18 * v ^ 1) := by gcongr
      _ = _ := by ring
  have r8 : 2 ^ 24 / κ ^ 4 / x ≤ 2 ^ 24 * v / u ^ 22 := by
    rw [← huκ, ← hx, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pv 5 58 (by norm_num)
    calc (2 : ℝ) ^ 24 * u ^ 22 = 2 ^ 24 * u ^ 22 * 1 := by ring
      _ ≤ 2 ^ 24 * u ^ 22 * (u ^ 58 * v ^ 5) := by gcongr
      _ = _ := by ring
  have rest : (1 - x) ^ 2 * (N * (32 * √κ / κ ^ 2 + 4096 / κ ^ 2 + 2 ^ 24 / κ ^ 4 / x)) * Z₀ ≤
      (1 - x) * ((32 + 4096 + 2 ^ 24) * v / u ^ 22) * (N * Z₀) := by
    have e : (32 + 4096 + 2 ^ 24) * v / u ^ 22 =
        32 * v / u ^ 22 + 4096 * v / u ^ 22 + 2 ^ 24 * v / u ^ 22 := by ring
    rw [e]
    have a1 : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
    calc _ ≤ (1 - x) * (N * (32 * v / u ^ 22 + 4096 * v / u ^ 22 + 2 ^ 24 * v / u ^ 22)) * Z₀ := by
          gcongr
      _ = _ := by ring
  refine (add_le_add sq1 rest).trans ?_
  have e : (1 - x) * (20000 * v / u ^ 22) * (N * Z₀) +
      (1 - x) * ((32 + 4096 + 2 ^ 24) * v / u ^ 22) * (N * Z₀) =
      (1 - x) * ((20000 + 32 + 4096 + 2 ^ 24) * v / u ^ 22) * (N * Z₀) := by ring
  rw [e]
  gcongr
  norm_num

/-! ### Integration -/

theorem Z_ge_one {t : ℝ} (ht : 0 ≤ t) (S : Finset V) : 1 ≤ Z Γ t S := by
  have h1 : (1 : Perm V) ∈ mats Γ S := mem_mats.mpr (by simp)
  have h2 := single_le_sum (f := fun σ : Perm V => wt t σ) (fun σ _ => pow_nonneg ht _) h1
  simpa [wt, Z] using h2

theorem Z_zero (S : Finset V) : Z Γ 0 S = 1 := by
  have h1 : (1 : Perm V) ∈ mats Γ S := mem_mats.mpr (by simp)
  rw [Z, sum_eq_single_of_mem _ h1]
  · simp [wt]
  · intro σ _ h
    rw [wt, zero_pow]
    rwa [Ne, card_supportFinset_eq_zero]

theorem hasDerivAt_Z (S : Finset V) (t : ℝ) : HasDerivAt (fun t => Z Γ t S)
    (∑ σ ∈ mats Γ S, (σ.supportFinset.card : ℝ) * t ^ (σ.supportFinset.card - 1)) t := by
  unfold Z wt
  exact HasDerivAt.fun_sum fun σ _ => hasDerivAt_pow _ t

/-- `t Z'(t)` is the expected number of matched vertices. -/
theorem mul_deriv_Z (t : ℝ) : t * ∑ σ ∈ mats Γ ∅, (σ.supportFinset.card : ℝ) *
    t ^ (σ.supportFinset.card - 1) = Fintype.card V * Z Γ t ∅ - ∑ v, Z Γ t {v} := by
  have h1 : ∀ v : V, Z Γ t {v} = ∑ σ ∈ mats Γ ∅, if σ v = v then wt t σ else 0 := by
    intro v
    rw [Z, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext σ
    rw [mem_filter, mem_mats, mem_mats]
    simp [and_assoc]
  simp only [h1]
  rw [sum_comm, Z, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset V)) fun v => σ v = v
  have h3 : (univ.filter fun v => ¬σ v = v) = σ.supportFinset := by ext v; simp
  rw [h3, card_univ] at h2
  have h4 := congrArg (Nat.cast (R := ℝ)) h2
  push_cast at h4
  rcases Nat.eq_zero_or_pos σ.supportFinset.card with h0 | h0
  · rw [h0] at h4 ⊢
    rw [← h4]; simp
  · obtain ⟨m, hm⟩ : ∃ m, σ.supportFinset.card = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    rw [wt, ← h4, hm, Nat.add_sub_cancel]
    push_cast; ring

/-- The activity as a function of `x`. -/
noncomputable def act (κ x : ℝ) : ℝ := √((1 - x) / κ) / x

theorem act_sq {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hx1 : x ≤ 1) :
    act κ x ^ 2 * x ^ 2 = (1 - x) / κ := by
  rw [act, div_pow, Real.sq_sqrt (div_nonneg (by linarith) hκ.le)]
  field_simp

theorem hasDerivAt_act {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt (act κ) (-(act κ x * ((2 - x) / (2 * x * (1 - x))))) x := by
  have hs : 0 < 1 - x := by linarith
  have h1 : HasDerivAt (fun x => (1 - x) / κ) (-1 / κ) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const κ
  have h2 := (h1.sqrt (by positivity)).div (hasDerivAt_id x) hx.ne'
  refine h2.congr_deriv ?_
  have h3 : √((1 - x) / κ) ^ 2 = (1 - x) / κ := Real.sq_sqrt (by positivity)
  have h4 : 0 < √((1 - x) / κ) := Real.sqrt_pos.mpr (by positivity)
  rw [act]
  set r := √((1 - x) / κ) with hr
  have h5 : 1 - x = κ * r ^ 2 := by rw [h3]; field_simp
  have h6 : (2 - x) = κ * r ^ 2 + 1 := by linarith
  have h7 : x = 1 - κ * r ^ 2 := by linarith
  simp only [id]
  rw [h5, h6]
  field_simp
  rw [h7]
  ring

end
end CubeCount
