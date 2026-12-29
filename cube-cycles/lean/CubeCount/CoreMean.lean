import CubeCount.MeanTheta

/-! # The mean number of rematchings in the cube

`core_mean`: `theta_mean` for covers of the cube with few opposite pairs, with all parameters chosen. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix Filter Topology

/-- Exponential growth. -/
theorem eventually_poly (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, C * (p : ℝ) ^ k ≤ δ * (2 ^ p / p) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (r := (2 : ℝ)) (by norm_num)
  have h2 : 0 < δ / (|C| + 1) := by positivity
  filter_upwards [h1.eventually_lt_const h2, eventually_ge_atTop 1] with p hp hp1
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp1
  have n0 : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_lt_div_iff₀ n0 (by positivity)] at hp
  rw [mul_div_assoc', le_div_iff₀ p0]
  have h3 : C ≤ |C| + 1 := by linarith [le_abs_self C]
  calc C * (p : ℝ) ^ k * p = C * (p : ℝ) ^ (k + 1) := by ring
    _ ≤ (|C| + 1) * (p : ℝ) ^ (k + 1) := by gcongr
    _ ≤ _ := by linarith

/-- The coincidences in the digraph of a cover. -/
theorem Co_cover {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (s : Perm (V × Fin (d + 1)))
    {ρ Λ X₂ X₃ X₄ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (r : ℕ) (hΛ : 2 * (d + 1) * ρ ≤ Λ)
    (t1 : trace (Hm s) = 0) (t2 : (dbl s : ℝ) ≤ X₂) (t3 : trace (Hm s ^ 3) ≤ X₃)
    (t4 : ∀ m : ℕ, trace (Hm s ^ (m + 4)) ≤ (2 * ((d : ℝ) + 1)) ^ m * X₄) (p2 : 0 ≤ X₂) (p3 : 0 ≤ X₃)
    (p4 : 0 ≤ X₄) : Co s ρ r ≤ 2 * ρ * ((r + 1) ^ 3 * (1 + Λ) ^ r) *
      (ρ * X₂ + ρ ^ 2 * X₃ + ρ ^ 3 * X₄ * (1 + Λ) ^ (2 * r)) := by
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hΛ
  refine (Co_le s h0 h1 r hΛ).trans ?_
  have h2 := sum_cR_le s h0 r t1.le t2 t3 t4 le_rfl p2 p3 p4
  have h3 : Sw s ρ r ≤ (r + 1) ^ 2 * (ρ * X₂ + ρ ^ 2 * X₃ + ρ ^ 3 * X₄ * (1 + Λ) ^ (2 * r)) := by
    refine h2.trans ?_
    rw [zero_add]
    have : (1 + 2 * ((d : ℝ) + 1) * ρ) ^ (2 * r) ≤ (1 + Λ) ^ (2 * r) := by gcongr
    gcongr
  calc _ ≤ 2 * ρ * ((r + 1) * (1 + Λ) ^ r) *
        ((r + 1) ^ 2 * (ρ * X₂ + ρ ^ 2 * X₃ + ρ ^ 3 * X₄ * (1 + Λ) ^ (2 * r))) := by gcongr
    _ = _ := by ring

/-- Orders of magnitude of the closed walks. -/
theorem arith_co {c n p ρ η Y : ℝ} (hp : 0 < p) (hρ : ρ = c / p) :
    ρ * (n * p * (2 * η + 4 / p)) + ρ ^ 2 * (56 * n * (p * √p)) + ρ ^ 3 * (384 * n * p ^ 2) * Y =
      n * (2 * c * η + (4 * c * (1 / p) + 56 * c ^ 2 * (1 / √p) + 384 * c ^ 3 * Y * (1 / p))) := by
  have sp : √p * √p = p := Real.mul_self_sqrt hp.le
  have sp0 : 0 < √p := Real.sqrt_pos.mpr hp
  have g1 : ρ * (n * p * (2 * η + 4 / p)) = n * (2 * c * η + 4 * c * (1 / p)) := by
    rw [hρ]; field_simp
  have g2 : ρ ^ 2 * (56 * n * (p * √p)) = n * (56 * c ^ 2 * (1 / √p)) := by
    have : √p / p = 1 / √p := by
      rw [div_eq_div_iff hp.ne' sp0.ne', sp, one_mul]
    rw [← this, hρ]; field_simp
  have g3 : ρ ^ 3 * (384 * n * p ^ 2) * Y = n * (384 * c ^ 3 * Y * (1 / p)) := by
    rw [hρ]; field_simp
  rw [g1, g2, g3]; ring

theorem arith_mid (A x K u w : ℝ) :
    A * (x * K + 10 * (u + w)) = A * x * K + A * (10 * u) + A * (10 * w) := by ring

/-- The sum of the error terms. -/
theorem arith_sum {K V ε L sθ e₃ e₄ e₅ e₆ e₇ e₈ e₉ X : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (h1 : 2 * sθ * L ≤ ε / 8) (h3 : e₃ ≤ ε / 16 * K) (h4 : e₄ ≤ ε / 16 * K) (h5 : e₅ ≤ ε / 8)
    (h6 : e₆ ≤ ε / 8) (h7 : e₇ ≤ ε / 8 * K) (h8 : e₈ ≤ ε / 16 * K) (h9 : e₉ ≤ ε / 8 * K)
    (hX : X ≤ K * (V + 2 * sθ * L + 2 * (ε / 16)) + e₃ + e₄ + e₅ * K + (e₆ * K + e₇ + e₈) + e₉) :
    X ≤ K * (V + ε) := by
  have a1 := mul_le_mul_of_nonneg_left h1 hK.le
  have a5 := mul_le_mul_of_nonneg_right h5 hK.le
  have a6 := mul_le_mul_of_nonneg_right h6 hK.le
  have a7 : 0 < K * ε := mul_pos hK hε
  calc X ≤ _ := hX
    _ = K * V + K * (2 * sθ * L) + K * ε / 8 + e₃ + e₄ + e₅ * K + (e₆ * K + e₇ + e₈) + e₉ := by ring
    _ ≤ K * V + K * (ε / 8) + K * ε / 8 + ε / 16 * K + ε / 16 * K + ε / 8 * K +
        (ε / 8 * K + ε / 8 * K + ε / 16 * K) + ε / 8 * K := by gcongr
    _ = K * V + 15 / 16 * (K * ε) := by ring
    _ ≤ _ := by rw [mul_add]; linarith

/-- The density parameter of the tree. -/
noncomputable def pip (c : ℝ) (h p : ℕ) : ℝ := c / p * oh (2 * p - 2) (c / p) h

set_option maxHeartbeats 1600000 in
/-- **The mean number of rematchings.** -/
theorem core_mean {c y₀ ε : ℝ} (h : ℕ) (hc : 0 < c) (hy0 : 0 < y₀) (hy1 : y₀ < 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p : ℕ in atTop, 0 < Eb (2 * p - 1) (pip c h p) pm →
      ∀ σ ∈ covers₂ (cube p), (oppA σ : ℝ) ≤ η * (p * 2 ^ p) →
      Ex (c / p) (fun M => Real.log (Theta (arc (cube p) odd σ) M).card) ≤
        c * (2 ^ p / p) * (Vb (2 * p - 1) (pip c h p) y₀ + ε) := by
  classical
  -- the parameters
  set Λ := 4 * c with hΛ
  have Λ0 : 0 ≤ Λ := by positivity
  set L := 1 + Λ ^ 2 + Λ with hL
  have L1 : 1 ≤ L := by have := sq_nonneg Λ; linarith
  set θ := min 1 ((ε / (16 * L)) ^ 2) with hθ
  have θ0 : 0 < θ := lt_min one_pos (by positivity)
  have θ1 : θ ≤ 1 := min_le_left _ _
  have θs : √θ ≤ ε / (16 * L) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (16 * L))]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  obtain ⟨C, k, hC, main⟩ := theta_mean (Λ := Λ) (θ := θ) (y₀ := y₀) (ε := ε / 16) h Λ0 θ0 θ1 hy0 hy1
    (by positivity)
  set T := √((θ ^ (2 * h + 1))⁻¹) with hT
  have T0 : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have T2 : (T ^ 2)⁻¹ = θ ^ (2 * h + 1) := by
    rw [hT, Real.sq_sqrt (by positivity), inv_inv]
  obtain ⟨a, ha⟩ := exists_nat_ge (16 * T ^ 2 * (2 * L + 1) / ε)
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set t₀ := min T (√(ε / (16 * (a + 1)))) with ht₀
  have t0 : 0 < t₀ := lt_min T0 (Real.sqrt_pos.mpr (by positivity))
  have tT : t₀ ≤ T := min_le_left _ _
  have t2 : 2 * ((a : ℝ) + 1) * t₀ ^ 2 ≤ ε / 8 := by
    have h1 : t₀ ^ 2 ≤ ε / (16 * (a + 1)) := by
      calc t₀ ^ 2 ≤ √(ε / (16 * (a + 1))) ^ 2 := pow_le_pow_left₀ t0.le (min_le_right _ _) 2
        _ = _ := Real.sq_sqrt (by positivity)
    calc _ ≤ 2 * ((a : ℝ) + 1) * (ε / (16 * (a + 1))) := by gcongr
      _ = _ := by field_simp; norm_num
  set κ := T ^ 2 * (a + 1 : ℕ) / (1 + T ^ 2 * (a + 1 : ℕ)) with hκ
  have κ0 : 0 ≤ κ := by positivity
  have κ1 : κ < 1 := by rw [hκ, div_lt_one (by positivity)]; linarith
  set l₀ := Real.log (1 + T ^ 2 * ((a : ℝ) + 1)) with hl₀
  have l0 : 0 ≤ l₀ := Real.log_nonneg (by
    have : 0 ≤ T ^ 2 * ((a : ℝ) + 1) := by positivity
    linarith)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, T / t₀ * (4 * κ ^ r * l₀) ≤ ε / 8 := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 8 / (T / t₀ * 4 * l₀ + 1)) κ1
    refine ⟨r, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hr
    have : 0 ≤ κ ^ r := pow_nonneg κ0 r
    calc _ = κ ^ r * (T / t₀ * 4 * l₀) := by ring
      _ ≤ κ ^ r * (T / t₀ * 4 * l₀ + 1) := by gcongr; linarith
      _ ≤ _ := hr.le
  set r' := r + 2 with hr'
  set B := T / t₀ * 20 * (((r' : ℝ) + 1) ^ 3 * (1 + Λ) ^ r') with hB
  have B0 : 0 < B := by positivity
  set η := min (1 / (16 * c)) (ε / (32 * c * B)) with hη
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have η1 : 2 * c * η ≤ 1 / 8 := by
    calc 2 * c * η ≤ 2 * c * (1 / (16 * c)) := by gcongr; exact min_le_left _ _
      _ = 1 / 8 := by field_simp; norm_num
  have η2 : B * (2 * c * η) ≤ ε / 16 := by
    calc B * (2 * c * η) ≤ B * (2 * c * (ε / (32 * c * B))) := by gcongr; exact min_le_right _ _
      _ = ε / 16 := by field_simp; norm_num
  refine ⟨η, η0, ?_⟩
  -- small terms
  have inv0 : Tendsto (fun p : ℕ => 1 / (p : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have sq0 : Tendsto (fun p : ℕ => 1 / √(p : ℝ)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp inv0
    rw [Real.sqrt_zero] at this
    refine this.congr fun p => ?_
    simp
  have lim : Tendsto (fun p : ℕ => B * (4 * c * (1 / (p : ℝ)) + 56 * c ^ 2 * (1 / √(p : ℝ)) +
      384 * c ^ 3 * (1 + Λ) ^ (2 * r') * (1 / (p : ℝ)))) atTop (𝓝 0) := by
    have := (((inv0.const_mul (4 * c)).add (sq0.const_mul (56 * c ^ 2))).add
      (inv0.const_mul (384 * c ^ 3 * (1 + Λ) ^ (2 * r')))).const_mul B
    simpa using this
  have big := fun C : ℝ => (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C
  filter_upwards [eventually_poly (C * 2 ^ k) k (by positivity : 0 < ε / 16 * c),
    eventually_poly 4 1 (by positivity : 0 < ε / 16 * c),
    eventually_poly (B * 18 ^ (2 * r')) (2 * r') (by positivity : 0 < ε / 16 * c),
    lim.eventually_lt_const (by positivity : 0 < ε / 16), eventually_ge_atTop 4, big c, big (32 * c),
    eventually_ge_atTop (4 * (h + 2) + 4), eventually_ge_atTop (4 * (r + 2) + 4)]
    with p e1 e2 e3 e4 hp4 bc b32 bh br hpm σ hσ hopp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have adj : ∀ v, (cube p).Adj v (σ v) := fun v => (mem_covers₂.mp hσ v).1
  have hg : Good σ := fun v => (mem_covers₂.mp hσ v).2
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := cover_stubs (Γ := cube p) (par := odd) (fun u v h => by
    obtain ⟨i, rfl⟩ := cube_adj.mp h; exact odd_flip i u) adj hg (D := p) (by omega) card_nbrs cube_co
  set ρ := c / p with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hp0]; exact bc
  have ρp : ρ * p = c := by rw [hρ]; field_simp
  have hd : ((2 * p - 2 : ℕ) : ℝ) + 1 = 2 * p - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hd' : 2 * p - 2 + 1 = 2 * p - 1 := by omega
  set n : ℝ := (2 : ℝ) ^ p with hn
  have n0 : 0 < n := by positivity
  have cV : (Fintype.card (Fin p → Bool) : ℝ) = n := by rw [card_cube]; push_cast; rfl
  have hK : (Fintype.card (Fin p → Bool) : ℝ) * ρ = c * (n / p) := by rw [cV, hρ]; ring
  set K := c * (n / p) with hKdef
  have K0 : 0 < K := by positivity
  have hρΛ : 2 * (((2 * p - 2 : ℕ) : ℝ) + 1) * ρ ≤ Λ := by
    rw [hd]
    calc 2 * (2 * (p : ℝ) - 1) * ρ ≤ 2 * (2 * p) * ρ := by gcongr; linarith
      _ = 4 * (ρ * p) := by ring
      _ = Λ := by rw [ρp]
  have cN : Fintype.card ((Fin p → Bool) × Fin (2 * p - 2 + 1)) = 2 ^ p * (2 * p - 1) := by
    rw [Fintype.card_prod, card_cube, Fintype.card_fin, hd']
  have pN : p ≤ Fintype.card ((Fin p → Bool) × Fin (2 * p - 2 + 1)) := by
    rw [cN]
    calc p ≤ 2 ^ p := Nat.lt_two_pow_self.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hpm' : 0 < Eb (2 * p - 2 + 1) (ρ * oh (2 * p - 2) ρ h) pm := by rw [hd']; exact hpm
  have M := main (Fin p → Bool) (2 * p - 2) ρ a r T t₀ κ ρ0 ρ1 hρΛ t0 tT T2 rfl (bh.trans pN)
    (br.trans pN) hpm' (arc (cube p) odd σ) s (fun v u hvu => s1 v u ⟨hvu.1, fun e => hvu.2 (by
      rw [e]; exact conf_refl σ v)⟩) s2
  rw [hK, hd', hd] at M
  have eV : Vb (2 * p - 1) (ρ * oh (2 * p - 2) ρ h) y₀ = Vb (2 * p - 1) (pip c h p) y₀ := rfl
  rw [eV] at M
  -- parallel edges
  have opp : (dbl s : ℝ) ≤ n * p * (2 * η + 4 / p) := by
    have h1 : (#{x : (Fin p → Bool) × (Fin p → Bool) | arc (cube p) odd σ x.1 x.2 ∧
        arc (cube p) odd σ x.2 x.1} : ℝ) = oppA σ := rfl
    rw [h1, cV] at s3
    have : n * p * (2 * η + 4 / p) = 2 * (η * (p * n)) + 4 * n := by field_simp
    rw [this]; linarith
  have ηp : 0 ≤ 2 * η + 4 / (p : ℝ) := by positivity
  have c4 : 4 * c / (p : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hp0]; linarith
  have dbl1 : ρ ^ 2 * dbl s ≤ K * (1 / 4) := by
    calc ρ ^ 2 * (dbl s : ℝ) ≤ ρ ^ 2 * (n * p * (2 * η + 4 / p)) := by gcongr
      _ = K * (2 * c * η + 4 * c / p) := by rw [hKdef, hρ]; field_simp
      _ ≤ K * (1 / 4) := by gcongr; linarith
  -- the coincidences
  have co : T / t₀ * (10 * Co s ρ (r + 2)) ≤ ε / 8 * K := by
    have h1 := Co_cover s ρ0.le ρ1 r' hρΛ s2 opp s4 s5 (by positivity) (by positivity) (by positivity)
    rw [cV] at h1
    rw [arith_co hp0 hρ] at h1
    calc T / t₀ * (10 * Co s ρ (r + 2)) ≤ T / t₀ * (10 * (2 * ρ * (((r' : ℝ) + 1) ^ 3 * (1 + Λ) ^ r') *
          (n * (2 * c * η + (4 * c * (1 / (p : ℝ)) + 56 * c ^ 2 * (1 / √(p : ℝ)) +
            384 * c ^ 3 * (1 + Λ) ^ (2 * r') * (1 / (p : ℝ))))))) := by gcongr
      _ = K * (B * (2 * c * η) + B * (4 * c * (1 / (p : ℝ)) + 56 * c ^ 2 * (1 / √(p : ℝ)) +
            384 * c ^ 3 * (1 + Λ) ^ (2 * r') * (1 / (p : ℝ)))) := by
          rw [hKdef, hB, hρ]; ring
      _ ≤ K * (ε / 16 + ε / 16) := by gcongr
      _ = _ := by ring
  -- the other error terms
  have d2 : 2 * (p : ℝ) - 1 ≤ 2 * p := by linarith
  have d0 : 0 ≤ 2 * (p : ℝ) - 1 := by linarith
  have E1 : 2 * √θ * L ≤ ε / 8 := by
    calc 2 * √θ * L ≤ 2 * (ε / (16 * L)) * L := by gcongr
      _ = _ := by field_simp; norm_num
  have E3 : C * (2 * (p : ℝ) - 1) ^ k ≤ ε / 16 * K := by
    calc _ ≤ C * (2 * (p : ℝ)) ^ k := by gcongr
      _ = C * 2 ^ k * (p : ℝ) ^ k := by rw [mul_pow]; ring
      _ ≤ _ := e1.trans (le_of_eq (by rw [hKdef]; ring))
  have E4 : Real.log (Fintype.card ((Fin p → Bool) × Fin (2 * p - 1)) + 1) ≤ ε / 16 * K := by
    have h1 : (Fintype.card ((Fin p → Bool) × Fin (2 * p - 1)) : ℝ) + 1 ≤ 2 ^ (3 * p) := by
      have : 2 ^ p * (2 * p - 1) + 1 ≤ 2 ^ (3 * p) := by
        have h2 : 2 * p - 1 + 1 ≤ 2 ^ (p + 1) := by
          have := (Nat.lt_two_pow_self (n := p)).le
          rw [pow_succ]; omega
        calc 2 ^ p * (2 * p - 1) + 1 ≤ 2 ^ p * (2 * p - 1) + 2 ^ p := by
              gcongr; exact Nat.one_le_two_pow
          _ = 2 ^ p * (2 * p - 1 + 1) := by ring
          _ ≤ 2 ^ p * 2 ^ (p + 1) := by gcongr
          _ = 2 ^ (2 * p + 1) := by rw [← pow_add]; congr 1; ring
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Fintype.card_prod, card_cube, Fintype.card_fin]; exact_mod_cast this
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc _ ≤ 3 * (p : ℝ) * Real.log 2 := h2
      _ ≤ 3 * p * 1 := by gcongr
      _ ≤ 4 * (p : ℝ) ^ 1 := by rw [pow_one]; linarith
      _ ≤ _ := e2.trans (le_of_eq (by rw [hKdef]; ring))
  have E8 : T / t₀ * (10 * (2 * ρ * (((r + 2 : ℕ) + 1) * (1 + Λ) ^ (r + 2)) *
      ((((r + 2 : ℕ) : ℝ) + 1) ^ 2 * (9 * (2 * (p : ℝ) - 1)) ^ (2 * (r + 2))))) ≤ ε / 16 * K := by
    have h1 : (9 * (2 * (p : ℝ) - 1)) ^ (2 * (r + 2)) ≤ 18 ^ (2 * r') * (p : ℝ) ^ (2 * r') := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc _ ≤ T / t₀ * (10 * (2 * 1 * (((r + 2 : ℕ) + 1) * (1 + Λ) ^ (r + 2)) *
          ((((r + 2 : ℕ) : ℝ) + 1) ^ 2 * (18 ^ (2 * r') * (p : ℝ) ^ (2 * r'))))) := by gcongr
      _ = B * 18 ^ (2 * r') * (p : ℝ) ^ (2 * r') := by rw [hB, hr']; ring
      _ ≤ _ := e3.trans (le_of_eq (by rw [hKdef]; ring))
  have E9 : 2 * T ^ 2 / ((a : ℝ) + 1) * (2 * K * L + 2 * (ρ ^ 2 * dbl s)) ≤ ε / 8 * K := by
    have h1 : 2 * K * L + 2 * (ρ ^ 2 * dbl s) ≤ K * (2 * L + 1) := by
      have : K * (2 * L + 1) = 2 * K * L + 4 * (K * (1 / 4)) := by ring
      rw [this]
      have : 0 < K * (1 / 4) := by positivity
      linarith
    have h2 : 2 * T ^ 2 / ((a : ℝ) + 1) * (2 * L + 1) ≤ ε / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at ha
      have : 2 * T ^ 2 * (2 * L + 1) = 16 * T ^ 2 * (2 * L + 1) / 8 := by ring
      rw [this]
      linarith
    calc _ ≤ 2 * T ^ 2 / ((a : ℝ) + 1) * (K * (2 * L + 1)) := by gcongr
      _ = K * (2 * T ^ 2 / ((a : ℝ) + 1) * (2 * L + 1)) := by ring
      _ ≤ K * (ε / 8) := by gcongr
      _ = _ := by ring
  rw [arith_mid] at M
  exact arith_sum K0 hε E1 E3 E4 t2 hr co E8 E9 M

end CubeCount
