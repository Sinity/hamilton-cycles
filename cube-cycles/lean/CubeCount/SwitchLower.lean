import CubeCount.Common
import CubeCount.LargeFamily

/-! # The lower bound from switching (Lemma 5.1)

`Supplies c P`: every cover with few opposite pairs contains the expected number `n ^ k / k!`, up to
`exp (o (K))`, of `k`-matchings that avoid a small set and that can be recovered from their vertices
up to `exp ((c P + o(1)) K)` possibilities. Here `n = 2 ^ p`, `K = n / p`, `k = ⌊c K⌋`.
`switch_lower`: then
`log H(p+1) ≥ 2 ^ (p+1) (log (p+1) - 1) - (2 - c (1 + log (2/c) - P) + o(1)) K`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Filter Topology

/-- Enough matchings for switching. -/
def Supplies (c P : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℕ in atTop,
  ∀ σ ∈ covers₂ (cube p), (oppA σ : ℝ) ≤ η * (p * 2 ^ p) →
  ∀ S : Finset (Fin p → Bool), (S.card : ℝ) ≤ η * (2 ^ p / p) →
  ∃ 𝓜 : Finset (Finset (Sym2 (Fin p → Bool))),
    (∀ M ∈ 𝓜, M ∈ mat (cube p) ⌊c * (2 ^ p / p)⌋₊ ∧ M ⊆ edges σ) ∧
    (∀ M ∈ 𝓜, ∀ e ∈ M, ∀ v ∈ e, ¬(v ∈ S ∨ σ v ∈ S ∨ σ⁻¹ v ∈ S)) ∧
    (∀ M ∈ 𝓜, (#{M' ∈ mat (cube p) ⌊c * (2 ^ p / p)⌋₊ | verts' M' = verts' M} : ℝ) ≤
      Real.exp ((c * P + ε) * (2 ^ p / p))) ∧
    Real.exp (-(ε * (2 ^ p / p))) * ((2 : ℝ) ^ p) ^ ⌊c * (2 ^ p / p)⌋₊ /
      (⌊c * (2 ^ p / p)⌋₊).factorial ≤ 𝓜.card

theorem log_factorial_le (k : ℕ) (hk : 0 < k) :
    Real.log k.factorial ≤ k * Real.log k - k + 1 + Real.log k := by
  have h := G_le hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := mul_le_mul_of_nonneg_left h hk'.le
  rw [mul_G] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- `x ^ k / k!` for `k = ⌊c K⌋`, `x = 2 K`. -/
theorem pow_div_factorial_ge {c K : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (hK : 1 ≤ c * K) :
    c * (1 + Real.log (2 / c)) * K - (2 + Real.log (2 / c) + Real.log (c * K)) ≤
      Real.log ((2 * K) ^ ⌊c * K⌋₊ / (⌊c * K⌋₊).factorial) := by
  set k := ⌊c * K⌋₊ with hk
  have hK0 : 0 < K := (mul_pos_iff_of_pos_left hc).mp (by linarith)
  have k1 : (k : ℝ) ≤ c * K := Nat.floor_le (by linarith)
  have k2 : c * K < k + 1 := Nat.lt_floor_add_one _
  have k0 : 0 < k := Nat.floor_pos.mpr hK
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have L0 : 0 ≤ Real.log (2 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have h1 := log_factorial_le k k0
  have h2 : Real.log (2 / c) ≤ Real.log (2 * K) - Real.log k := by
    rw [← Real.log_div (by positivity) k0'.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hc k0']
    linarith
  have h3 : Real.log k ≤ Real.log (c * K) := Real.log_le_log k0' k1
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [Real.log_div (x := (2 * K) ^ k) (by positivity) hf, Real.log_pow]
  have h4 := mul_le_mul_of_nonneg_left h2 k0'.le
  have h5 : (c * K - 1) * (1 + Real.log (2 / c)) ≤ k * (1 + Real.log (2 / c)) := by
    gcongr; linarith
  nlinarith

theorem eventually_loglog (C : ℝ) : ∀ᶠ p : ℕ in atTop, C ≤ Real.log (Real.log p) :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop C

theorem eventually_loglog_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, Real.log (Real.log p) ≤ ε * Real.log p := by
  have h := ((Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).comp_tendsto
    tendsto_natCast_atTop_atTop).def hε
  filter_upwards [h, eventually_loglog 0, eventually_log_ge 0] with p h h1 h2
  simp only [Function.comp_apply, id] at h
  rwa [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at h

theorem choose_le_exp (N a : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (N.choose a : ℝ) ≤ L ^ a * Real.exp (N / L) :=
  (single_le_sum (f := fun i => (N.choose i : ℝ)) (fun i _ => by positivity)
    (self_mem_range_succ a)).trans (sum_choose_le N a hL)

/-- Pairs with many common edges are few. -/
theorem common_small {p : ℕ} (hp4 : 4 ≤ p) (l1 : 100 ≤ Real.log p)
    (l2 : Real.log p ≤ 1 / 100 * p) (l3 : 10 ≤ Real.log (Real.log p)) (σ : Perm (Fin p → Bool))
    (F : Finset (Perm (Fin p → Bool))) (hF : F ⊆ covers₂ (cube p)) {k : ℕ}
    (hk : (k : ℝ) ≤ 2 * (2 ^ p / p)) :
    (#{σ' ∈ F | ⌈(2 : ℝ) ^ p / p * Real.log p⌉₊ < (edges σ ∩ edges σ').card} : ℝ) *
      ((2 ^ p).choose k : ℕ) ≤ Real.exp (2 ^ p * (Real.log p - 1) - 3 * (2 ^ p / p)) := by
  have hp : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hp0 : (0 : ℝ) < p := by linarith
  set l := Real.log (p : ℝ) with hl
  set n : ℝ := (2 : ℝ) ^ p with hn
  have hn0 : 0 < n := by positivity
  set K : ℝ := n / p with hK
  have hK0 : 0 < K := by positivity
  have hnK : n = K * p := by rw [hK]; field_simp
  have hl0 : 0 < l := by linarith
  have hKp : (p : ℝ) ≤ K := by
    rw [hK, le_div_iff₀ hp0]
    have : (p : ℝ) ^ 2 ≤ n := by rw [hn]; exact_mod_cast sq_le_two_pow hp4
    linarith
  set a := ⌈K * l⌉₊ with ha
  have a1 : K * l ≤ a := Nat.le_ceil _
  have a2 : (a : ℝ) ≤ n := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ K * l by positivity)).le
    refine this.trans ?_
    rw [hnK]
    nlinarith
  have h1 := common_rare σ a F hF
  have h2 : (((2 ^ p).choose a : ℕ) : ℝ) ≤ Real.exp (a * (l - Real.log l) + K * l) := by
    have hL : 1 ≤ (p : ℝ) / l := by rw [le_div_iff₀ hl0]; linarith
    refine (choose_le_exp (2 ^ p) a hL).trans (le_of_eq ?_)
    have h5 : (p : ℝ) / l = Real.exp (l - Real.log l) := by
      rw [Real.exp_sub, Real.exp_log hl0, hl, Real.exp_log hp0]
    rw [Real.exp_add, Real.exp_natCast_mul, ← h5]
    congr 2
    push_cast
    rw [hK, hn]; field_simp
  have h3 : (((2 ^ p).choose k : ℕ) : ℝ) ≤ Real.exp (2 * K * l + K) := by
    refine (choose_le_exp (2 ^ p) k (show 1 ≤ (p : ℝ) by linarith)).trans ?_
    have h5 : (p : ℝ) = Real.exp l := by rw [hl, Real.exp_log hp0]
    calc (p : ℝ) ^ k * Real.exp ((2 ^ p : ℕ) / p) = Real.exp (k * l + K) := by
          rw [Real.exp_add, Real.exp_natCast_mul, ← h5, hK, hn]; push_cast; rfl
      _ ≤ _ := by rw [Real.exp_le_exp]; gcongr
  have hG := G_le (d := p) (by omega)
  rw [← hl] at hG
  have h4 : (2 ^ p - (a : ℝ)) * G p ≤ (n - a) * (l - 1) + K * (1 + l) := by
    calc (2 ^ p - (a : ℝ)) * G p ≤ (n - a) * (l - 1 + (1 + l) / p) :=
          mul_le_mul_of_nonneg_left hG (by linarith)
      _ = (n - a) * (l - 1) + (n - a) * ((1 + l) / p) := by ring
      _ ≤ (n - a) * (l - 1) + n * ((1 + l) / p) := by gcongr; linarith [show (0 : ℝ) ≤ a by positivity]
      _ = _ := by rw [hK]; field_simp
  have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc _ ≤ (((2 ^ p).choose a : ℕ) * Real.exp (a * (Real.log 2 / 2) + (2 ^ p - a) * G p)) *
        ((2 ^ p).choose k : ℕ) := by gcongr
    _ ≤ (Real.exp (a * (l - Real.log l) + K * l) *
          Real.exp (a * (1 / 2) + ((n - a) * (l - 1) + K * (1 + l)))) * Real.exp (2 * K * l + K) := by
        gcongr
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h5 : (a : ℝ) * (Real.log l - 3 / 2) ≥ K * l * (17 / 2) := by
          have : (17 / 2 : ℝ) ≤ Real.log l - 3 / 2 := by linarith
          exact mul_le_mul a1 this (by norm_num) (by positivity)
        have h6 : K * 100 ≤ K * l := by gcongr
        nlinarith

/-- The final inequality. -/
theorem combine {E K γ θ e f Z R M S H' : ℝ} (hK : 2 ≤ K) (he : 0 ≤ e) (he1 : e ≤ 1 / 10)
    (heK1 : 1 ≤ e * K)
    (hγ : 0 ≤ γ) (hf : Real.exp (E - e * K) ≤ f) (hZ : Real.exp ((γ - e) * K) ≤ Z)
    (hR0 : 0 ≤ R) (hR : R ≤ Real.exp ((θ + e) * K)) (hM0 : 0 ≤ M)
    (hM : M ≤ Real.exp (2 * E - (θ + 10) * K)) (hS : S ≤ Real.exp (e * K))
    (hH : 0 ≤ H')
    (h : f ^ 2 * Real.exp (-(2 * e * K)) * Z ≤ f * Real.exp (E - 3 * K) + R * (M + H' * S)) :
    Real.exp (2 * E + (γ - θ - 8 * e) * K) ≤ H' := by
  have hK0 : 0 < K := by linarith
  have f0 : 0 < f := lt_of_lt_of_le (Real.exp_pos _) hf
  have Z0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ
  set Y := f ^ 2 * Real.exp (-(2 * e * K)) * Z with hY
  have low : ∀ t, 4 * Real.exp (t - 2 * K) ≤ Real.exp t := by
    intro t
    have h1 : (4 : ℝ) ≤ Real.exp (2 * K) := by
      have := Real.add_one_le_exp (2 * K); linarith
    calc 4 * Real.exp (t - 2 * K) ≤ Real.exp (2 * K) * Real.exp (t - 2 * K) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have heK : e * K ≤ K / 10 := by nlinarith
  have hγK : 0 ≤ γ * K := by positivity
  have Y1 : f * Real.exp (E - 3 * K) ≤ Y / 4 := by
    have h1 : 4 * Real.exp (E - 3 * K) ≤ f * Real.exp (-(2 * e * K)) * Z := by
      calc 4 * Real.exp (E - 3 * K) = 4 * Real.exp ((E - K) - 2 * K) := by congr 2; ring
        _ ≤ Real.exp (E - K) := low _
        _ ≤ Real.exp (E - e * K) * Real.exp (-(2 * e * K)) * Real.exp ((γ - e) * K) := by
            rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith
        _ ≤ _ := by gcongr
    calc f * Real.exp (E - 3 * K) = f * (4 * Real.exp (E - 3 * K)) / 4 := by ring
      _ ≤ f * (f * Real.exp (-(2 * e * K)) * Z) / 4 := by gcongr
      _ = _ := by rw [hY]; ring
  have Ylow : Real.exp (2 * E + (γ - 5 * e) * K) ≤ Y := by
    calc Real.exp (2 * E + (γ - 5 * e) * K) =
        Real.exp (E - e * K) ^ 2 * Real.exp (-(2 * e * K)) * Real.exp ((γ - e) * K) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := by rw [hY]; gcongr
  have Y2 : R * M ≤ Y / 4 := by
    have h1 : R * M ≤ Real.exp (2 * E - 9 * K) := by
      calc R * M ≤ Real.exp ((θ + e) * K) * Real.exp (2 * E - (θ + 10) * K) := by gcongr
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
    have h2 := low (2 * E - 7 * K)
    have h3 : Real.exp (2 * E - 7 * K) ≤ Real.exp (2 * E + (γ - 5 * e) * K) := by
      rw [Real.exp_le_exp]; nlinarith
    rw [show 2 * E - 7 * K - 2 * K = 2 * E - 9 * K by ring] at h2
    linarith
  have Y3 : Y / 2 ≤ Real.exp ((θ + 2 * e) * K) * H' := by
    have h1 : R * (H' * S) ≤ Real.exp ((θ + 2 * e) * K) * H' := by
      calc R * (H' * S) ≤ R * (H' * Real.exp (e * K)) := by gcongr
        _ ≤ Real.exp ((θ + e) * K) * (H' * Real.exp (e * K)) := by gcongr
        _ = _ := by
            rw [show (θ + 2 * e) * K = (θ + e) * K + e * K by ring, Real.exp_add]; ring
    rw [mul_add] at h
    linarith
  -- the factor 1/2
  have h4 : Real.exp (2 * E + (γ - 5 * e) * K) / 2 ≤ Real.exp ((θ + 2 * e) * K) * H' := by linarith
  have h5 : Real.exp ((θ + 2 * e) * K) * Real.exp (2 * E + (γ - θ - 8 * e) * K) ≤
      Real.exp (2 * E + (γ - 5 * e) * K) / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (e * K) := by
      have := Real.add_one_le_exp (e * K); linarith
    rw [le_div_iff₀ (by norm_num)]
    calc Real.exp ((θ + 2 * e) * K) * Real.exp (2 * E + (γ - θ - 8 * e) * K) * 2
        ≤ Real.exp ((θ + 2 * e) * K) * Real.exp (2 * E + (γ - θ - 8 * e) * K) *
          Real.exp (e * K) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact le_of_mul_le_mul_left (h5.trans h4) (Real.exp_pos _)

theorem square_eq {A B N : ℝ} (h : A * B = N ^ 2) (f w k : ℝ) :
    A / k * (f ^ 2 * w ^ 2 * (B / k)) = (f * (w * N / k)) ^ 2 := by
  calc A / k * (f ^ 2 * w ^ 2 * (B / k)) = f ^ 2 * w ^ 2 * (A * B) / k ^ 2 := by ring
    _ = _ := by rw [h]; ring

set_option maxHeartbeats 1600000 in
/-- **The lower bound from switching.** -/
theorem switch_lower {c P : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (hP : 0 ≤ P) (hs : Supplies c P)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ in atTop, 0 < H (p + 1) ∧
      2 ^ (p + 1) * (Real.log (p + 1 : ℕ) - 1) - (2 - c * (1 + Real.log (2 / c) - P) + ε) *
        (2 ^ p / p) ≤ Real.log (H (p + 1)) := by
  set e := min (ε / 8) (1 / 10) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 10 := min_le_right _ _
  have he8 : 8 * e ≤ ε := by
    have := min_le_left (ε / 8) (1 / 10 : ℝ)
    rw [← he] at this; linarith
  obtain ⟨η₀, hη₀, hs⟩ := hs e he0
  set η := min η₀ e with hη
  have hη0 : 0 < η := lt_min hη₀ he0
  have ηe : η ≤ e := min_le_right _ _
  have ηη : η ≤ η₀ := min_le_left _ _
  set C₁ := 2 * (c * P + 12) with hC₁
  have hcP : 0 ≤ c * P := by positivity
  have hC₁0 : 24 ≤ C₁ := by rw [hC₁]; linarith
  have L0 : 0 ≤ Real.log (2 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  filter_upwards [hs, large_family hη0 (by linarith), eventually_log_ge (max 100 (1700 * C₁)),
    eventually_log_le (show (0 : ℝ) < 1 / 100 by norm_num), eventually_loglog 10,
    eventually_loglog_le (show 0 < e / (100 * C₁) by positivity),
    (tendsto_add_atTop_nat 1).eventually eventually_large, eventually_log_ge (100 / e),
    eventually_ge_atTop 4, eventually_ge_atTop ⌈(10 + Real.log (2 / c) + 1 / c) / e ^ 2⌉₊]
    with p hs fam l1 l2 l3 l4 lg l5 hp4 hpbig
  classical
  have hp : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hp0 : (0 : ℝ) < p := by linarith
  have l1' : 100 ≤ Real.log p := (le_max_left _ _).trans l1
  have l1'' : 1700 * C₁ ≤ Real.log p := (le_max_right _ _).trans l1
  have cs := fun σ F hF k hk => common_small hp4 l1' l2 l3 σ F hF (k := k) hk
  set l := Real.log (p : ℝ) with hl
  have hl0 : 0 < l := by linarith
  have hnp : (p : ℝ) ^ 2 ≤ 2 ^ p := by exact_mod_cast sq_le_two_pow hp4
  have cmat := card_mat_le p
  obtain ⟨κ, k1, k2, k3, F, hF, f1, f2, f3, f4⟩ := fam
  have hsup := fun σ (hσ : σ ∈ F) => hs σ (hF hσ) ((f3 σ hσ).trans (by gcongr)) κ.supportFinset
    (k3.trans (by gcongr))
  choose! 𝓜 a1 a2 a3 a4 using hsup
  have pow1 : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by ring
  set ld := Real.log ((p + 1 : ℕ) : ℝ) with hld
  have ld1 : l ≤ ld := Real.log_le_log hp0 (by push_cast; linarith)
  have ld2 : ld ≤ l + 1 / p := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) / p by positivity)
    rw [Real.log_div (by positivity) hp0.ne'] at h
    have : ((p + 1 : ℕ) : ℝ) / p - 1 = 1 / p := by push_cast; field_simp; ring
    linarith
  -- many cycles
  set Λ := ⌊ld / C₁⌋₊ with hΛ
  have hC0 : 0 < C₁ := by linarith
  have Λ1 : (Λ : ℝ) ≤ ld / C₁ := Nat.floor_le (div_nonneg (by linarith) hC0.le)
  have Λ2 : 1700 ≤ ld / C₁ := by rw [le_div_iff₀ hC0]; linarith
  have Λ3 : ld / C₁ < Λ + 1 := Nat.lt_floor_add_one _
  have Λ4 : l / (2 * C₁) ≤ Λ := by
    have h1 : l / (2 * C₁) ≤ ld / C₁ / 2 := by
      rw [div_div, mul_comm C₁ 2]; gcongr
    linarith
  have Λ5 : 1600 ≤ Λ := by
    have : (1600 : ℝ) ≤ Λ := by linarith
    exact_mod_cast this
  have Λ0 : (0 : ℝ) < Λ := by
    have : (1600 : ℝ) ≤ Λ := by exact_mod_cast Λ5
    linarith
  have fc := few_cycles lg Λ5 (Λ1.trans ((div_le_self (by linarith) (by linarith)).trans lg.2.2.2.1))
  set m := ⌊(4 : ℝ) * 2 ^ (p + 1) / ((p + 1 : ℕ) * Λ)⌋₊ with hm
  have hMn : ({τ : Perm ((Fin p → Bool) × Bool) | (∀ w, prism (cube p) w (τ w)) ∧ Good τ ∧
      m + 1 < τ.cycleFactorsFinset.card}.ncard : ℝ) ≤
      Real.exp (2 ^ (p + 1) * (ld - 1) - 2 ^ (p + 1) / ((p + 1 : ℕ) * Λ) * (ld / 2)) := by
    refine le_trans (Nat.cast_le.mpr ((many_cycles_transfer p (m + 1)).trans
      (card_le_card (monotone_filter_right _ fun σ _ hσ => ?_)))) fc
    refine (Nat.lt_floor_add_one _).trans ?_
    rw [← hm]; exact_mod_cast hσ
  -- counting
  have sc := switch_count (Γ := cube p) (par := odd) (S := κ.supportFinset) (κ := κ)
    (fun u v h => by obtain ⟨i, rfl⟩ := cube_adj.mp h; exact odd_flip i u) k1 k2 F
    (fun σ hσ v => (mem_covers₂.mp (hF hσ) v).1) (fun σ hσ v => (mem_covers₂.mp (hF hσ) v).2)
    f1 f2 𝓜 ⌊c * (2 ^ p / p)⌋₊ ⌊Real.exp ((c * P + e) * (2 ^ p / p))⌋₊ m ⌈(2 : ℝ) ^ p / p * l⌉₊
    a1 a2 (fun σ hσ M hM => Nat.le_floor (a3 σ hσ M hM))
  have hHm := prism_count (show 1 ≤ p by omega)
  rw [card_cube] at sc
  set n : ℝ := (2 : ℝ) ^ p with hn
  have hn0 : 0 < n := by positivity
  set K : ℝ := n / p with hK
  have hK0 : 0 < K := by positivity
  have hnK : n = K * p := by rw [hK]; field_simp
  have hKp : (p : ℝ) ≤ K := by rw [hK, le_div_iff₀ hp0]; linarith
  set k := ⌊c * K⌋₊ with hk
  have kK : (k : ℝ) ≤ c * K := Nat.floor_le (by positivity)
  have hBs : ((∑ σ ∈ F, #{σ' ∈ F | ⌈K * l⌉₊ < (edges σ ∩ edges σ').card} : ℕ) : ℝ) *
      ((2 ^ p).choose k : ℕ) ≤ F.card * Real.exp (n * (l - 1) - 3 * K) := by
    rw [Nat.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun σ _ => cs σ F hF k (kK.trans ?_)
    gcongr
  have hX : F.card * (Real.exp (-(e * K)) * n ^ k / k.factorial) ≤
      ((∑ σ ∈ F, (𝓜 σ).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ hσ => a4 σ hσ
  have hSg : ((∑ i ∈ range (m + 1), (⌈K * l⌉₊ + 2 * κ.supportFinset.card).choose i : ℕ) : ℝ) ≤
      Real.exp (e * K) := by
    have h1 := sum_choose_le (⌈K * l⌉₊ + 2 * κ.supportFinset.card) m (L := l ^ 2)
      (one_le_pow₀ (by linarith))
    rw [Nat.cast_sum]
    refine h1.trans ?_
    have h2 : ((⌈K * l⌉₊ + 2 * κ.supportFinset.card : ℕ) : ℝ) ≤ 2 * K * l := by
      push_cast
      have h3 := (Nat.ceil_lt_add_one (show 0 ≤ K * l by positivity)).le
      have h4 : (κ.supportFinset.card : ℝ) ≤ 1 * K := k3.trans (by gcongr; linarith)
      have h5 : K * 100 ≤ K * l := by gcongr
      linarith
    have h3 : ((⌈K * l⌉₊ + 2 * κ.supportFinset.card : ℕ) : ℝ) / l ^ 2 ≤ e / 50 * K := by
      calc _ ≤ 2 * K * l / l ^ 2 := by gcongr
        _ = 2 * K / l := by field_simp
        _ ≤ 2 * K / (100 / e) := by gcongr
        _ = _ := by field_simp; ring
    have h4 : (m : ℝ) ≤ 16 * C₁ * K / l := by
      calc (m : ℝ) ≤ (4 : ℝ) * 2 ^ (p + 1) / ((p + 1 : ℕ) * Λ) := Nat.floor_le (by positivity)
        _ ≤ 4 * (2 * n) / (p * (l / (2 * C₁))) := by
            rw [pow1]; gcongr; push_cast; linarith
        _ = _ := by rw [hK]; field_simp; ring
    have h5 : l ^ 2 = Real.exp (2 * Real.log l) := by
      rw [show 2 * Real.log l = ((2 : ℕ) : ℝ) * Real.log l by norm_num, Real.exp_natCast_mul,
        Real.exp_log hl0]
    rw [h5] at h3 ⊢
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have h6 : (m : ℝ) * (2 * Real.log l) ≤ e * K * (32 / 100) := by
      calc (m : ℝ) * (2 * Real.log l) ≤ 16 * C₁ * K / l * (2 * (e / (100 * C₁) * l)) := by gcongr
        _ = _ := by field_simp; ring
    have : 0 < e * K := by positivity
    linarith
  -- names for the natural numbers
  obtain ⟨X, eX⟩ : ∃ X, X = ∑ σ ∈ F, (𝓜 σ).card := ⟨_, rfl⟩
  obtain ⟨Bs, eB⟩ : ∃ X, X = ∑ σ ∈ F, #{σ' ∈ F | ⌈K * l⌉₊ < (edges σ ∩ edges σ').card} := ⟨_, rfl⟩
  obtain ⟨Sg, eS⟩ : ∃ X, X = ∑ i ∈ range (m + 1),
    (⌈K * l⌉₊ + 2 * κ.supportFinset.card).choose i := ⟨_, rfl⟩
  obtain ⟨Mn, eM⟩ : ∃ X, X = {τ : Perm ((Fin p → Bool) × Bool) | (∀ w, prism (cube p) w (τ w)) ∧
    Good τ ∧ m + 1 < τ.cycleFactorsFinset.card}.ncard := ⟨_, rfl⟩
  obtain ⟨Hm, eH⟩ : ∃ X, X = {E : Finset (Sym2 ((Fin p → Bool) × Bool)) |
    ∃ τ : Perm ((Fin p → Bool) × Bool), (∀ w, prism (cube p) w (τ w)) ∧
      (∀ w w', τ.SameCycle w w') ∧ edges τ = E}.ncard := ⟨_, rfl⟩
  obtain ⟨R, eR⟩ : ∃ X, X = ⌊Real.exp ((c * P + e) * K)⌋₊ := ⟨_, rfl⟩
  obtain ⟨Cn, eC⟩ : ∃ X, X = (2 ^ p).choose k := ⟨_, rfl⟩
  have cm := cmat k
  obtain ⟨Mt, eMt⟩ : ∃ X, X = (mat (cube p) k).card := ⟨_, rfl⟩
  rw [← eX, ← eB, ← eS, ← eM, ← eH, ← eR, ← eC, ← eMt] at sc
  rw [← eX] at hX
  rw [← eB, ← eC] at hBs
  rw [← eS] at hSg
  rw [← eM] at hMn
  rw [← eH] at hHm
  rw [← eMt] at cm
  have hR : (R : ℝ) ≤ Real.exp ((c * P + e) * K) := eR ▸ Nat.floor_le (Real.exp_pos _).le
  clear eX eB eS eM eH eR eC eMt a1 a2 a3 a4 cs cmat f1 f2 f3 k1 k2 k3 hs fc
  have sc' : (X : ℝ) ^ 2 ≤ Mt * (Bs * Cn + R * (Mn + Hm * Sg)) := by exact_mod_cast sc
  set f : ℝ := (F.card : ℝ) with hf
  set γ := c * (1 + Real.log (2 / c)) with hγ
  have eE : 2 ^ (p + 1) * (ld - 1) ≤ 2 * (n * (l - 1)) + 2 * K := by
    calc 2 ^ (p + 1) * (ld - 1) ≤ 2 * n * (l + 1 / p - 1) := by rw [pow1]; gcongr
      _ = _ := by rw [hK]; ring
  -- large numbers
  have hpbig' : (10 + Real.log (2 / c) + 1 / c) / e ^ 2 ≤ p := Nat.ceil_le.mp hpbig
  have big0 : 10 + Real.log (2 / c) + 1 / c ≤ e ^ 2 * K := by
    rw [div_le_iff₀ (by positivity)] at hpbig'
    calc _ ≤ (p : ℝ) * e ^ 2 := hpbig'
      _ ≤ K * e ^ 2 := by gcongr
      _ = _ := mul_comm _ _
  have hc' : 0 < 1 / c := by positivity
  have e2 : e ^ 2 ≤ 1 / 10 * e := by rw [sq]; gcongr
  have eK : 100 ≤ e * K := by
    have : e ^ 2 * K ≤ 1 / 10 * e * K := by gcongr
    linarith
  have cK1 : 1 ≤ c * K := by
    have h1 : 1 / c ≤ K := by
      have : e ^ 2 * K ≤ 1 * K := by gcongr; nlinarith
      linarith
    rwa [div_le_iff₀ hc, mul_comm] at h1
  have Zlow : Real.exp ((γ - e) * K) ≤ (2 * K) ^ k / k.factorial := by
    have hZ0 : (0 : ℝ) < (2 * K) ^ k / k.factorial := by
      have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      positivity
    rw [← Real.le_log_iff_exp_le hZ0]
    refine le_trans ?_ (pow_div_factorial_ge hc hc2 cK1)
    have h1 : Real.log (c * K) ≤ e * K / 2 + 4 / e := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < c * K * (e / 4) by positivity)
      rw [Real.log_mul (by positivity) (by positivity)] at h2
      have h3 := Real.log_le_sub_one_of_pos (show 0 < 4 / e by positivity)
      have h4 : Real.log (e / 4) = -Real.log (4 / e) := by rw [← Real.log_inv, inv_div]
      have h5 : c * K * (e / 4) ≤ 2 * K * (e / 4) := by gcongr
      linarith
    have h2 : 2 + Real.log (2 / c) + 4 / e ≤ e * K / 2 := by
      have h3 : (10 + Real.log (2 / c)) / e ≤ e * K := by
        rw [div_le_iff₀ he0]
        calc _ ≤ e ^ 2 * K := by linarith
          _ = _ := by ring
      have h4 : 10 * (2 + Real.log (2 / c)) ≤ (2 + Real.log (2 / c)) / e := by
        rw [le_div_iff₀ he0]
        have : (2 + Real.log (2 / c)) * (10 * e) ≤ (2 + Real.log (2 / c)) * 1 := by
          gcongr; linarith
        linarith
      have h5 : (10 + Real.log (2 / c)) / e = (2 + Real.log (2 / c)) / e + 2 * (4 / e) := by ring
      linarith
    have h3 : (γ - e) * K = c * (1 + Real.log (2 / c)) * K - e * K := by rw [hγ]; ring
    rw [h3]; linarith
  have Mlow : (Mn : ℝ) ≤ Real.exp (2 * (n * (l - 1)) - (c * P + 10) * K) := by
    refine hMn.trans (Real.exp_le_exp.mpr ?_)
    have h1 : (c * P + 12) * K ≤ 2 ^ (p + 1) / ((p + 1 : ℕ) * Λ) * (ld / 2) := by
      have h2 : C₁ * Λ ≤ ld := by rwa [le_div_iff₀ hC0, mul_comm] at Λ1
      calc (c * P + 12) * K = 2 * n / (2 * p * Λ) * (C₁ * Λ / 2) := by
            rw [hC₁, hK]; field_simp
        _ ≤ 2 * n / ((p + 1 : ℕ) * Λ) * (ld / 2) := by
            gcongr; push_cast; linarith
        _ = _ := by rw [pow1]
    linarith
  have key := combine (E := n * (l - 1)) (K := K) (γ := γ) (θ := c * P) (e := e) (f := f)
    (Z := (2 * K) ^ k / k.factorial) (R := R) (M := Mn) (S := Sg) (H' := H (p + 1))
    (by linarith) he0.le he1 (by linarith) (by positivity)
    (le_trans (Real.exp_le_exp.mpr (by nlinarith)) f4) Zlow (by positivity) hR (by positivity)
    Mlow hSg (by positivity) ?_
  · have Hpos : (0 : ℝ) < H (p + 1) := lt_of_lt_of_le (Real.exp_pos _) key
    refine ⟨by exact_mod_cast Hpos, ?_⟩
    refine le_trans ?_ ((Real.le_log_iff_exp_le Hpos).mpr key)
    have h1 : 8 * e * K ≤ ε * K := by gcongr
    have h2 : (2 - c * (1 + Real.log (2 / c) - P) + ε) * K = 2 * K - γ * K + c * P * K + ε * K := by
      rw [hγ]; ring
    rw [h2]
    have h3 : (γ - c * P - 8 * e) * K = γ * K - c * P * K - 8 * e * K := by ring
    rw [h3]; linarith
  · -- the counting inequality divided by the number of matchings
    have kf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have M0 : 0 < (n * p / 2) ^ k / k.factorial := by positivity
    refine le_of_mul_le_mul_left ?_ M0
    calc (n * p / 2) ^ k / k.factorial * (f ^ 2 * Real.exp (-(2 * e * K)) * ((2 * K) ^ k / k.factorial))
        = (f * (Real.exp (-(e * K)) * n ^ k / k.factorial)) ^ 2 := by
          have h1 : (n * p / 2) ^ k * (2 * K) ^ k = (n ^ k) ^ 2 := by
            rw [← mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
            congr 1; rw [hK]; field_simp
          have h2 : Real.exp (-(2 * e * K)) = Real.exp (-(e * K)) ^ 2 := by
            rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
          rw [h2]
          exact square_eq h1 _ _ _
      _ ≤ (X : ℝ) ^ 2 := by gcongr
      _ ≤ _ := sc'
      _ ≤ (n * p / 2) ^ k / k.factorial * (Bs * Cn + R * (Mn + Hm * Sg)) := by gcongr
      _ ≤ _ := by
          have : (Hm : ℝ) ≤ H (p + 1) := by exact_mod_cast hHm
          gcongr

end CubeCount
