import CubeCount.Typical
import CubeCount.Family

/-! # A large family of covers with common values at a small set (Lemma 4.1) -/

namespace CubeCount
open Finset Equiv Equiv.Perm Filter Topology

set_option maxHeartbeats 800000 in
theorem large_family {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∀ᶠ p : ℕ in atTop,
    ∃ κ : Perm (Fin p → Bool),
      (∀ t ∈ κ.supportFinset, κ t ∈ κ.supportFinset ∧ (cube p).Adj t (κ t)) ∧
      (∀ t ∈ κ.supportFinset, ∀ t' ∈ κ.supportFinset, κ.SameCycle t t') ∧
      (κ.supportFinset.card : ℝ) ≤ η * (2 ^ p / p) ∧ ∃ F ⊆ covers₂ (cube p),
        (∀ σ ∈ F, ∀ v, ∃ t ∈ κ.supportFinset, σ.SameCycle v t) ∧
        (∀ σ ∈ F, ∀ σ' ∈ F, ∀ t ∈ κ.supportFinset, σ t = σ' t ∧ σ⁻¹ t = σ'⁻¹ t) ∧
        (∀ σ ∈ F, (oppA σ : ℝ) ≤ η * (p * 2 ^ p)) ∧
        Real.exp (2 ^ p * (Real.log p - 1) - 2 ^ p / p * η) ≤ F.card := by
  filter_upwards [typical (η := η / 2) (by positivity) (by linarith), eventually_log_ge 100,
    eventually_large, eventually_log (10000 / η) 3, eventually_ge_atTop 4,
    eventually_log_le (show (0 : ℝ) < 1 / 100 by norm_num)]
    with p ty l1 lg l3 hp4 l2
  classical
  obtain ⟨y0, y20, y40, ly, _⟩ := lg
  have fl := Nat.floor_le y0.le
  set y := (p : ℝ) ^ (1 / 20 : ℝ) with hy
  set Λ := ⌊y⌋₊ with hΛ
  set l := Real.log (p : ℝ) with hl
  have hp : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hp0 : (0 : ℝ) < p := by linarith
  -- parameters
  set u := Nat.log 2 p with hu
  have u1 : 2 ^ u ≤ p := Nat.pow_log_le_self 2 (by omega)
  have u2 : p < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have ul : (u : ℝ) ≤ 2 * l := by
    have h1 : Real.log (2 ^ u) ≤ l := Real.log_le_log (by positivity) (by exact_mod_cast u1)
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    have hu0 : (0 : ℝ) ≤ u := by positivity
    nlinarith
  set J := Nat.clog 2 (3 * u + 2) with hJ
  have J1 : 3 * u + 2 ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) _
  have J0 : 0 < J := Nat.clog_pos (by norm_num) (by omega)
  have J2 : 2 ^ (J - 1) < 3 * u + 2 := @Nat.pow_pred_clog_lt_self 2 (3 * u + 2) (by omega)
  have J3 : 2 ^ J = 2 * 2 ^ (J - 1) := by rw [← pow_succ', Nat.sub_add_cancel J0]
  have J4 : 2 ^ J ≤ 6 * u + 4 := by omega
  have J5 : J < 2 ^ J := Nat.lt_two_pow_self
  have up : (9 : ℝ) * u + 5 ≤ p := by linarith
  have up' : 9 * u + 5 ≤ p := by exact_mod_cast up
  obtain ⟨j, hj⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, p = a + 1 + 3 * u + (j + 1) := ⟨p - (1 + 3 * u + (j + 1)), by omega⟩
  set n : ℝ := (2 : ℝ) ^ p with hn
  have hn0 : 0 < n := by positivity
  set K : ℝ := n / p with hK
  have hK0 : 0 < K := by positivity
  set m := ⌊4 * n / (p * Λ)⌋₊ with hm
  set s := 2 ^ (j + 1) * (2 ^ (a + 1) + m * (3 * u + 1)) with hs
  have hΛ0 : (0 : ℝ) < Λ := by
    have : 0 < 10000 / η * l ^ 3 := by positivity
    linarith
  have l3' : 10000 * l ^ 3 / Λ ≤ η := by
    rw [div_le_iff₀ hΛ0]
    have : 10000 / η * l ^ 3 * η ≤ Λ * η := by gcongr
    calc 10000 * l ^ 3 = 10000 / η * l ^ 3 * η := by field_simp
      _ ≤ _ := by linarith
  have mle : (m : ℝ) ≤ 4 * K / Λ := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [hK]; field_simp
  obtain ⟨κ, k1, k2, k3, F, hF, f1, f2, f3⟩ := exists_family (p := p) (a := a) (r := 3 * u) (j := j)
    (m := m) (s := s) ha (by rw [← hj]; exact J1) le_rfl
    {σ ∈ covers₂ (cube p) | (σ.cycleFactorsFinset.card : ℝ) ≤ 4 * n / (p * Λ) ∧
      (oppA σ : ℝ) ≤ η / 2 * (p * n)}
    (fun σ hσ v => (mem_covers₂.mp (mem_filter.mp hσ).1 v).1)
    (fun σ hσ => Nat.le_floor (mem_filter.mp hσ).2.1)
  -- the size of `S`
  have Λp : (Λ : ℝ) ≤ p := by
    have h1 : (1 : ℝ) ≤ y := by
      have : (1 : ℝ) ≤ 2 ^ 40 := by norm_num
      linarith
    calc (Λ : ℝ) ≤ y := fl
      _ = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
      _ = p := y20
  have sle : (s : ℝ) ≤ K * (600 * l ^ 2 / Λ) := by
    have e1 : (s : ℝ) = 2 ^ (j + 1) * 2 ^ (a + 1) + 2 ^ (j + 1) * (m * (3 * u + 1)) := by
      rw [hs]; push_cast; ring
    have e2 : (2 : ℝ) ^ (j + 1) * 2 ^ (a + 1) ≤ K * (8 / Λ) := by
      have h1 : n = 2 ^ (j + 1) * 2 ^ (a + 1) * (2 ^ u) ^ 3 := by
        rw [hn, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have h2 : (p : ℝ) / 2 ≤ 2 ^ u := by
        have : (p : ℝ) < 2 ^ (u + 1) := by exact_mod_cast u2
        rw [pow_succ] at this; linarith
      have h3 : (p : ℝ) * Λ / 8 ≤ (2 ^ u) ^ 3 := by
        calc (p : ℝ) * Λ / 8 ≤ p * p / 8 := by gcongr
          _ ≤ (p / 2) ^ 3 := by nlinarith [mul_pos hp0 hp0]
          _ ≤ _ := by gcongr
      rw [hK, div_mul_div_comm, le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (j + 1) * 2 ^ (a + 1) * (p * Λ) =
          2 ^ (j + 1) * 2 ^ (a + 1) * (p * Λ / 8) * 8 := by ring
        _ ≤ 2 ^ (j + 1) * 2 ^ (a + 1) * (2 ^ u) ^ 3 * 8 := by gcongr
        _ = n * 8 := by rw [← h1]
    have e3 : (2 : ℝ) ^ (j + 1) ≤ 13 * l := by
      rw [← hj]
      have : ((2 ^ J : ℕ) : ℝ) ≤ ((6 * u + 4 : ℕ) : ℝ) := by exact_mod_cast J4
      push_cast at this
      linarith
    have e4 : (3 * (u : ℝ) + 1) ≤ 7 * l := by linarith
    have e5 : (2 : ℝ) ^ (j + 1) * (m * (3 * u + 1)) ≤ K * (364 * l ^ 2 / Λ) := by
      calc (2 : ℝ) ^ (j + 1) * (m * (3 * u + 1)) ≤ 13 * l * (4 * K / Λ * (7 * l)) := by gcongr
        _ = _ := by ring
    rw [e1]
    refine (add_le_add e2 e5).trans ?_
    rw [← mul_add, ← add_div]
    gcongr
    nlinarith
  refine ⟨κ, k1, k2, ?_, F, hF.trans (filter_subset _ _), f1, f2, fun σ hσ => ?_, ?_⟩
  · have h1 : (κ.supportFinset.card : ℝ) ≤ s := by exact_mod_cast k3
    refine h1.trans (sle.trans ?_)
    rw [mul_comm η]
    gcongr
    refine le_trans (div_le_div_of_nonneg_right ?_ hΛ0.le) l3'
    have : 0 < l ^ 2 := pow_pos (by linarith) 2
    nlinarith
  · refine (mem_filter.mp (hF hσ)).2.2.trans ?_
    gcongr; linarith
  · -- the size of the family
    have f3' := (Nat.cast_le (α := ℝ)).mpr f3
    rw [Nat.cast_mul, Nat.cast_mul] at f3'
    have hl0 : (0 : ℝ) < l := by linarith
    have c1 : ((∑ i ∈ range (m + 1), (2 ^ p).choose i : ℕ) : ℝ) ≤ Real.exp (K * (9 * l / Λ)) := by
      have h1 := sum_choose_le (2 ^ p) m (L := p * Λ) (by
        have : (1 : ℝ) ≤ Λ := by
          have : 1 ≤ Λ := by
            have : (0 : ℝ) < Λ := hΛ0
            exact_mod_cast this
          exact_mod_cast this
        nlinarith)
      push_cast at h1 ⊢
      refine h1.trans ?_
      have h2 : (p : ℝ) * Λ ≤ Real.exp (2 * l) := by
        rw [two_mul, Real.exp_add, hl, Real.exp_log hp0]; gcongr
      calc ((p : ℝ) * Λ) ^ m * Real.exp (2 ^ p / (p * Λ))
          ≤ Real.exp (2 * l) ^ m * Real.exp (2 ^ p / (p * Λ)) := by gcongr
        _ = Real.exp (m * (2 * l) + 2 ^ p / (p * Λ)) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]
        _ ≤ _ := by
            rw [Real.exp_le_exp]
            have h3 : (m : ℝ) * (2 * l) ≤ 4 * K / Λ * (2 * l) := by gcongr
            have h4 : (2 : ℝ) ^ p / (p * Λ) ≤ K / Λ * l := by
              rw [← div_div]
              exact le_mul_of_one_le_right (by positivity) (by linarith)
            refine (add_le_add h3 h4).trans (le_of_eq ?_)
            ring
    have c2 : ((p ^ (2 * s) : ℕ) : ℝ) ≤ Real.exp (K * (1200 * l ^ 3 / Λ)) := by
      push_cast
      have h1 : (p : ℝ) ^ (2 * s) = Real.exp ((2 * s : ℕ) * l) := by
        rw [Real.exp_natCast_mul, hl, Real.exp_log hp0]
      rw [h1, Real.exp_le_exp]
      push_cast
      calc 2 * (s : ℝ) * l ≤ 2 * (K * (600 * l ^ 2 / Λ)) * l := by gcongr
        _ = _ := by ring
    have c3 : Real.exp (K * (9 * l / Λ)) * Real.exp (K * (1200 * l ^ 3 / Λ)) ≤
        Real.exp (K * (η / 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add, ← add_div]
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      have h1 : 9 * l + 1200 * l ^ 3 ≤ 10000 * l ^ 3 / 2 := by
        have : 1 ≤ l ^ 2 := one_le_pow₀ (by linarith)
        nlinarith
      calc (9 * l + 1200 * l ^ 3) / Λ ≤ 10000 * l ^ 3 / 2 / Λ := by gcongr
        _ = 10000 * l ^ 3 / Λ / 2 := by ring
        _ ≤ _ := by gcongr
    have hF0 : (0 : ℝ) ≤ F.card := by positivity
    have c4 : Real.exp (n * (l - 1) - K * (η / 2)) ≤ Real.exp (K * (η / 2)) * F.card := by
      refine (ty.trans f3').trans (mul_le_mul_of_nonneg_right ?_ hF0)
      exact (mul_le_mul c1 c2 (by positivity) (by positivity)).trans c3
    rw [← div_le_iff₀' (Real.exp_pos _), ← Real.exp_sub] at c4
    refine le_trans (le_of_eq ?_) c4
    congr 1; ring

end CubeCount
