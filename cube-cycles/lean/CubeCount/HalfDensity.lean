import CubeCount.SwitchLower

/-! # Switching below density one half

`supplies_half`: for `c < 1/2` almost all `k`-sets of edges can be used, with `P = 0`.
`lower_of_supplies`: the resulting bound for `H d ^ (1 / 2 ^ d)`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Filter Topology

set_option maxHeartbeats 800000 in
theorem supplies_half {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) : Supplies c 0 := by
  intro ε hε
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have ηε : η ≤ ε := min_le_left _ _
  have η1 : η ≤ 1 := min_le_right _ _
  set δ := (1 - 2 * c) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨η, hη0, ?_⟩
  have big := fun C : ℝ => (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop 4, big (12 / (1 - 2 * c)), big (64 / ε ^ 2), big (16 / (δ * ε)),
    big (24 / ε), big 100]
    with p hp4 b1 b2 b3 b4 b5 σ hσ hopp S hS
  have hp0 : (0 : ℝ) < p := by linarith
  have hnp : (p : ℝ) ^ 2 ≤ 2 ^ p := by exact_mod_cast sq_le_two_pow hp4
  have adj : ∀ v, (cube p).Adj v (σ v) := fun v => (mem_covers₂.mp hσ v).1
  have hg : Good σ := fun v => (mem_covers₂.mp hσ v).2
  set n : ℝ := (2 : ℝ) ^ p with hn
  have hn0 : 0 < n := by positivity
  set K : ℝ := n / p with hK
  have hK0 : 0 < K := by positivity
  have hnK : n = K * p := by rw [hK]; field_simp
  have hKp : (p : ℝ) ≤ K := by rw [hK, le_div_iff₀ hp0]; linarith
  set k := ⌊c * K⌋₊ with hk
  have kK : (k : ℝ) ≤ c * K := Nat.floor_le (by positivity)
  have εK : 24 ≤ ε * K := by
    rw [div_le_iff₀ hε] at b4
    nlinarith
  -- the number of free edges
  have used : (4 * S.card + 3 * k : ℝ) ≤ 6 * K := by nlinarith
  have used' : 4 * S.card + 3 * k ≤ 2 ^ p := by
    have : ((4 * S.card + 3 * k : ℕ) : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
      push_cast
      refine used.trans ?_
      rw [← hn, hnK, mul_comm]; gcongr; linarith
    exact_mod_cast this
  set ν := 2 ^ p - (4 * S.card + 3 * k) with hν
  have ν1 : n * (1 - 6 / p) ≤ ν := by
    rw [hν, Nat.cast_sub used']
    push_cast
    rw [← hn]
    have : n * (1 - 6 / p) = n - 6 * K := by rw [hK]; field_simp
    linarith
  have x1 : 6 / (p : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hp0]; linarith
  have ν0 : (0 : ℝ) < ν := lt_of_lt_of_le (by apply mul_pos hn0; linarith) ν1
  have h1 := supply (Γ := cube p) (par := odd) (fun u v h => by
    obtain ⟨i, rfl⟩ := cube_adj.mp h; exact odd_flip i u) adj (D := p) (fun v => (card_nbrs v).le)
    cube_co hg S (k := k) (ν := ν) (R := ⌊Real.exp ((c * 0 + ε) * K)⌋₊) (δ := δ) hδ0 (by omega)
    (by exact_mod_cast ν0) (by rw [card_cube]; omega) ?_ ?_
  · obtain ⟨𝓜, m1, m2, m3, m4⟩ := h1
    refine ⟨𝓜, m1, m2, fun M hM => ?_, ?_⟩
    · exact le_trans (Nat.cast_le.mpr (m3 M hM)) (Nat.floor_le (Real.exp_pos _).le)
    · have kf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      have m4' : (ν : ℝ) ^ k ≤ 2 * k.factorial * 𝓜.card := by exact_mod_cast m4
      rw [div_le_iff₀ kf]
      have h2 : Real.exp (-(12 / p)) ≤ 1 - 6 / p := by
        -- `exp (-2x) ≤ 1 - x` for `x ≤ 1/2`
        have hx : 0 < 6 / (p : ℝ) := by positivity
        have h3 := Real.add_one_le_exp (12 / (p : ℝ))
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ h3
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have : 12 / (p : ℝ) = 2 * (6 / p) := by ring
        rw [this]; nlinarith
      have h3 : 2 * Real.exp (-(ε * K)) ≤ (1 - 6 / p) ^ k := by
        calc 2 * Real.exp (-(ε * K)) ≤ Real.exp 1 * Real.exp (-(ε * K)) := by
              gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
          _ ≤ Real.exp (k * -(12 / p)) := by
              rw [← Real.exp_add, Real.exp_le_exp]
              have h4 : (k : ℝ) * (12 / p) ≤ K / 2 * (ε / 2 * 2) := by
                have h5 : (12 : ℝ) / p ≤ ε / 2 := by
                  rw [div_le_iff₀ hε] at b4
                  rw [div_le_iff₀ hp0]; linarith
                have h6 : (k : ℝ) ≤ K / 2 := by nlinarith
                calc (k : ℝ) * (12 / p) ≤ K / 2 * (ε / 2) := by gcongr
                  _ ≤ _ := by nlinarith [mul_pos hK0 hε]
              linarith
          _ = Real.exp (-(12 / p)) ^ k := Real.exp_natCast_mul _ _
          _ ≤ _ := by gcongr
      have h4 : (n * (1 - 6 / p)) ^ k ≤ (ν : ℝ) ^ k := by
        have : 0 ≤ n * (1 - 6 / p) := mul_nonneg hn0.le (by linarith)
        gcongr
      rw [mul_pow] at h4
      have h5 : n ^ k * (2 * Real.exp (-(ε * K))) ≤ 2 * k.factorial * 𝓜.card :=
        (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (h4.trans m4')
      linarith
  · -- the density is below one half
    have h2 : 2 * c * n ≤ (1 - δ) * ν := by
      have h3 : 2 * c ≤ (1 - δ) * (1 - 6 / p) := by
        have h4 : 6 / (p : ℝ) ≤ δ := by
          rw [div_le_iff₀ (by linarith)] at b1
          rw [div_le_iff₀ hp0, hδ]; linarith
        have h5 : 0 < 6 / (p : ℝ) := by positivity
        rw [hδ] at h4 ⊢
        nlinarith
      calc 2 * c * n ≤ (1 - δ) * (1 - 6 / p) * n := by gcongr
        _ = (1 - δ) * (n * (1 - 6 / p)) := by ring
        _ ≤ _ := by gcongr; rw [hδ]; linarith
    rw [mul_div_assoc', div_le_iff₀ ν0]
    refine le_trans ?_ h2
    calc 2 * (p : ℝ) * k ≤ 2 * p * (c * K) := by gcongr
      _ = _ := by rw [hnK]; ring
  · -- the bound for the number of possibilities
    rw [card_cube]
    have h2 : (oppA σ : ℝ) / (4 * p ^ 2) + ((2 ^ p : ℕ) : ℝ) * (1 / (p * √p) + 2 / (p ^ 2 * δ)) ≤
        ε * K / 2 := by
      have t1 : (oppA σ : ℝ) / (4 * p ^ 2) ≤ ε * K / 4 := by
        calc (oppA σ : ℝ) / (4 * p ^ 2) ≤ η * (p * n) / (4 * p ^ 2) := by gcongr
          _ = η * K / 4 := by rw [hK]; field_simp
          _ ≤ _ := by gcongr
      have t2 : 1 / √(p : ℝ) ≤ ε / 8 := by
        have : 8 / ε ≤ √(p : ℝ) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_pow]; norm_num; exact b2
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hp0)]
        rw [div_le_iff₀ hε] at this
        linarith
      have t3 : 2 / (p * δ) ≤ ε / 8 := by
        rw [div_le_iff₀ (by positivity)] at b3 ⊢
        linarith
      have t4 : ((2 ^ p : ℕ) : ℝ) * (1 / (p * √p) + 2 / (p ^ 2 * δ)) =
          K * (1 / √p + 2 / (p * δ)) := by
        push_cast
        rw [hK]
        have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr hp0
        rw [← hn]
        field_simp
      rw [t4]
      have t5 : K * (1 / √p + 2 / (p * δ)) ≤ K * (ε / 8 + ε / 8) := by gcongr
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)) ?_
    have h3 : 2 * Real.exp (ε * K / 2) + 1 ≤ Real.exp ((c * 0 + ε) * K) := by
      have h4 : Real.exp ((c * 0 + ε) * K) = Real.exp (ε * K / 2) * Real.exp (ε * K / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 : 3 ≤ Real.exp (ε * K / 2) := by linarith [Real.add_one_le_exp (ε * K / 2)]
      rw [h4]; nlinarith
    linarith [Nat.lt_floor_add_one (Real.exp ((c * 0 + ε) * K))]

/-- **From a supply of matchings to Hamilton cycles.** -/
theorem lower_of_supplies {c P β : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (hP : 0 ≤ P) (hs : Supplies c P)
    (hβ : (2 - c * (1 + Real.log (2 / c) - P)) / 2 < β) : ∀ᶠ d : ℕ in atTop,
    (d - β) / Real.exp 1 ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) := by
  set β₀ := (2 - c * (1 + Real.log (2 / c) - P)) / 2 with hβ₀
  set ε := (β - β₀) with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h1 := switch_lower hc hc2 hP hs hε0
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((2 * |β| + 2 * ε) / ε + 1)
  suffices h : ∀ᶠ p : ℕ in atTop, (((p + 1 : ℕ) : ℝ) - β) / Real.exp 1 ≤
      (H (p + 1) : ℝ) ^ (1 / 2 ^ (p + 1) : ℝ) by
    rw [eventually_atTop] at h ⊢
    obtain ⟨N, hN⟩ := h
    refine ⟨N + 1, fun d hd => ?_⟩
    have := hN (d - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  filter_upwards [h1, big, eventually_ge_atTop 1] with p h1 h2 h3
  obtain ⟨Hpos, h1⟩ := h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h3
  have hH : (0 : ℝ) < H (p + 1) := by exact_mod_cast Hpos
  have hN : (0 : ℝ) < 2 ^ (p + 1) := by positivity
  rw [Real.rpow_def_of_pos hH, one_div, ← div_eq_mul_inv]
  set D : ℝ := ((p + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by positivity
  have hDp : D = p + 1 := by rw [hD]; push_cast; ring
  have h4 : Real.log D - 1 - (β₀ + ε / 2) / p ≤ Real.log (H (p + 1)) / 2 ^ (p + 1) := by
    rw [le_div_iff₀ hN]
    refine le_trans (le_of_eq ?_) h1
    have : 2 - c * (1 + Real.log (2 / c) - P) = 2 * β₀ := by rw [hβ₀]; ring
    rw [this, pow_succ]
    field_simp
  refine le_trans ?_ (Real.exp_le_exp.mpr h4)
  rw [show Real.log D - 1 - (β₀ + ε / 2) / p = Real.log D + (-((β₀ + ε / 2) / p)) - 1 by ring,
    Real.exp_sub, Real.exp_add, Real.exp_log hD0]
  refine div_le_div_of_nonneg_right ?_ (Real.exp_pos 1).le
  have h5 := Real.add_one_le_exp (-((β₀ + ε / 2) / p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 hD0.le)
  -- `(p + 1) (β₀ + ε / 2) / p ≤ β₀ + ε`
  have h6 : D * ((β₀ + ε / 2) / p) ≤ β := by
    have e1 : D * ((β₀ + ε / 2) / p) = (β₀ + ε / 2) + (β₀ + ε / 2) / p := by
      rw [hDp]; field_simp
    have e2 : (β₀ + ε / 2) / p ≤ ε / 2 := by
      rw [div_le_iff₀ hp0]
      have e3 : (2 * |β| + 2 * ε) / ε ≤ p := by linarith
      rw [div_le_iff₀ hε0] at e3
      have e4 := le_abs_self β
      have e5 : β₀ + ε / 2 ≤ |β| + ε := by rw [hε] at *; linarith
      linarith
    rw [e1]
    have : β = β₀ + ε := by rw [hε]; ring
    linarith
  linarith

end CubeCount
