import CubeCount.Middle
import CubeCount.Growth

/-! # Lemma 3.2: few covers have many cycles -/

namespace CubeCount
open Finset Equiv Equiv.Perm Filter

/-- The size of `q` that is needed, in terms of `y = q ^ (1/20)`. -/
def Large (q : ℕ) (y : ℝ) : Prop :=
  0 < y ∧ y ^ 20 = q ∧ 2 ^ 40 ≤ y ∧ Real.log q ≤ y ∧ (q : ℝ) ^ (-(11 / 10) : ℝ) = 1 / y ^ 22

theorem eventually_large : ∀ᶠ q : ℕ in atTop, Large q ((q : ℝ) ^ (1 / 20 : ℝ)) := by
  have h1 : Tendsto (fun q : ℕ => (q : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ q : ℕ in atTop, Real.log q ≤ (q : ℝ) ^ (1 / 20 : ℝ) := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with q hq
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (q : ℝ) ^ (1 / 20 : ℝ) by positivity)] at hq
    exact (le_abs_self _).trans hq
  filter_upwards [h1.eventually_ge_atTop (2 ^ 40), h2, eventually_gt_atTop 0] with q a b c
  have hq : (0 : ℝ) < q := by exact_mod_cast c
  refine ⟨Real.rpow_pos_of_pos hq _, ?_, a, b, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, one_div, ← Real.rpow_neg hq.le]; norm_num

set_option maxHeartbeats 1000000 in
theorem few_cycles {q Λ : ℕ} {y : ℝ} (hy : Large q y) (hΛ : 1600 ≤ Λ) (hΛy : (Λ : ℝ) ≤ y) :
    (#{σ ∈ covers₂ (cube q) | (4 : ℝ) * 2 ^ q / (q * Λ) < σ.cycleFactorsFinset.card} : ℝ) ≤
      Real.exp (2 ^ q * (Real.log q - 1) - 2 ^ q / (q * Λ) * (Real.log q / 2)) := by
  classical
  obtain ⟨hy0, hyq, hy1, hylog, hypow⟩ := hy
  have hy1' : (2 : ℝ) ^ 40 = 1099511627776 := by norm_num
  have hy2 : (10 : ℝ) ^ 9 ≤ y := by rw [hy1'] at hy1; linarith
  have hy3 : (1 : ℝ) ≤ y := by linarith
  have pmono : ∀ {a b : ℕ}, a ≤ b → y ^ a ≤ y ^ b := fun h => pow_le_pow_right₀ hy3 h
  have hq0 : (0 : ℝ) < q := by rw [← hyq]; positivity
  have hqbig : (10 : ℝ) ^ 9 ≤ q := by
    rw [← hyq]; exact hy2.trans (by simpa using pmono (show 1 ≤ 20 by norm_num))
  have hqn : 1000000000 ≤ q := by
    have : ((1000000000 : ℕ) : ℝ) ≤ q := by norm_num at hqbig ⊢; exact hqbig
    exact_mod_cast this
  have hlq : 20 ≤ Real.log q := by
    have h1 : Real.log ((10 : ℝ) ^ 9) ≤ Real.log q := Real.log_le_log (by norm_num) hqbig
    rw [Real.log_pow] at h1
    have h2 : 2.3 ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h3 := Real.exp_one_lt_d9
      have h4 : Real.exp 2.3 ≤ Real.exp 1 ^ 2 * Real.exp 0.3 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
      have h5 : Real.exp 0.3 ≤ 1.35 := by
        have := Real.exp_bound' (x := 0.3) (by norm_num) (by norm_num) (n := 4) (by norm_num)
        norm_num [sum_range_succ, Nat.factorial] at this
        linarith
      have h6 : Real.exp 1 ^ 2 ≤ 7.3891 := by nlinarith [Real.exp_pos 1]
      nlinarith [Real.exp_pos 0.3]
    push_cast at h1; linarith
  have hΛ' : (1600 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hΛn : 0 < Λ := by omega
  set N : ℝ := 2 ^ q with hN
  have hN0 : 0 < N := by positivity
  set B : ℝ := N / (q * Λ) with hB
  have hB0 : 0 < B := by positivity
  -- `2 ^ q` is much larger than powers of `q`
  have hNq : (q : ℝ) ^ 2 ≤ N := by
    have : q ^ 2 ≤ 2 ^ q := by
      have : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih => rw [pow_succ 2 n]; nlinarith
      exact this q (by omega)
    rw [hN]; exact_mod_cast this
  have hΛ3 : (q : ℝ) * Λ ^ 3 ≤ q ^ 2 := by
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ hq0.le
    calc (Λ : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hΛ0.le hΛy 3
      _ ≤ y ^ 20 := pmono (by norm_num)
      _ = q := hyq
  have hΛ1 : (q : ℝ) * Λ ≤ q * Λ ^ 3 :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hΛ0 hΛ0]) hq0.le
  -- the parameters
  set b : ℕ := 2 ^ q / (q * Λ) + 1 with hb
  set L : ℕ := q * Λ with hL
  set t : ℕ := 2 ^ q / (q * Λ ^ 3) with ht
  set s : ℕ := q / 1000 with hs
  set Y : ℕ := q * s with hY
  have hLc : (L : ℝ) = q * Λ := by rw [hL]; push_cast; rfl
  have hbB : B ≤ b := by
    rw [hb, hB, hN, ← hLc]
    have := Nat.lt_div_mul_add (a := 2 ^ q) (b := L) (by positivity)
    rw [div_le_iff₀ (by rw [hLc]; positivity)]
    have h1 : 2 ^ q ≤ (2 ^ q / L + 1) * L := by rw [add_mul, one_mul]; exact this.le
    exact_mod_cast h1
  have hbB' : (b : ℝ) ≤ B + 1 := by
    rw [hb, hB, hN, ← hLc]
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := 2 ^ q) (n := L)
    push_cast at this
    linarith
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by positivity), one_mul]; linarith
  have hT1 : 1 ≤ N / (q * Λ ^ 3) := by
    rw [le_div_iff₀ (by positivity), one_mul]; linarith
  have htT : (t : ℝ) ≤ N / (q * Λ ^ 3) := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 ^ q) (n := q * Λ ^ 3)
    push_cast at this; exact this
  have htT' : N / (q * Λ ^ 3) ≤ 2 * t := by
    have h1 : N / (q * Λ ^ 3) ≤ t + 1 := by
      have := Nat.lt_div_mul_add (a := 2 ^ q) (b := q * Λ ^ 3) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 ^ q ≤ (2 ^ q / (q * Λ ^ 3) + 1) * (q * Λ ^ 3) := by
        rw [add_mul, one_mul]; exact this.le
      rw [hN, ht]; exact_mod_cast h1
    have h2 : (1 : ℝ) ≤ t := by
      have : 1 ≤ t := by
        rw [ht, Nat.one_le_div_iff (by positivity)]
        rw [le_div_iff₀ (by positivity), one_mul, hN] at hT1
        exact_mod_cast hT1
      exact_mod_cast this
    linarith
  have ht0 : 0 < t := by
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hTB : N / (q * Λ ^ 3) = B / Λ ^ 2 := by rw [hB]; field_simp
  have h2tb : 2 * t ≤ b := by
    have h1 : B / Λ ^ 2 ≤ B / 2 := by
      refine div_le_div_of_nonneg_left hB0.le (by norm_num) ?_
      nlinarith
    have : (2 : ℝ) * t ≤ b := by linarith
    exact_mod_cast this
  -- the bound for edges inside a cycle
  have hs1 : (q : ℝ) / 2000 ≤ s := by
    have : q ≤ 2000 * s := by omega
    have : (q : ℝ) ≤ 2000 * s := by exact_mod_cast this
    linarith
  have hs2 : (s : ℝ) ≤ q / 1000 := by
    have : 1000 * s ≤ q := by omega
    have : (1000 : ℝ) * s ≤ q := by exact_mod_cast this
    linarith
  have hyq' : ∀ n : ℕ, n < 20 → 10 ^ 9 * y ^ n ≤ q := by
    intro n hn
    rw [← hyq]
    calc (10 : ℝ) ^ 9 * y ^ n ≤ y * y ^ n := by gcongr
      _ = y ^ (n + 1) := by ring
      _ ≤ y ^ 20 := pmono (by omega)
  have hYs : (2 * L ^ 3 + L * Y : ℕ) ≤ Y ^ 2 := by
    have h1 : 2 * (q : ℝ) * Λ ^ 3 + Λ * s ≤ s ^ 2 := by
      have a1 : (Λ : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hΛ0.le hΛy 3
      have a2 := hyq' 3 (by norm_num)
      have a3 := hyq' 1 (by norm_num)
      rw [pow_one] at a3
      have a4 : (Λ : ℝ) ≤ q / 4000 := by linarith
      have a5 : 2 * (q : ℝ) * Λ ^ 3 ≤ q * (q / 8000000) := by
        calc 2 * (q : ℝ) * Λ ^ 3 ≤ 2 * q * y ^ 3 := by gcongr
          _ = q * (2 * y ^ 3) := by ring
          _ ≤ _ := by gcongr; linarith
      have a6 : (q : ℝ) / 2000 * (q / 4000) ≤ s * (s - Λ) :=
        mul_le_mul hs1 (by linarith) (by positivity) (by positivity)
      nlinarith
    have h2 : (2 * L ^ 3 + L * Y : ℕ) = q ^ 2 * (2 * q * Λ ^ 3 + Λ * s) := by rw [hL, hY]; ring
    have h3 : Y ^ 2 = q ^ 2 * s ^ 2 := by rw [hY]; ring
    rw [h2, h3]
    exact Nat.mul_le_mul_left _ (by exact_mod_cast h1)
  have hLY : L ≤ Y := by
    refine Nat.mul_le_mul_left _ ?_
    have a3 := hyq' 1 (by norm_num)
    rw [pow_one] at a3
    have : (Λ : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hb0 : 0 < b := by omega
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hylq : Real.log q = 20 * Real.log y := by rw [← hyq, Real.log_pow]; norm_num
  -- short cycles
  have S1 : (#{σ ∈ covers₂ (cube q) | b ≤ (σ.cycleFactorsFinset ∩ cycR q 2 (q / 32)).card} : ℝ) ≤
      Real.exp (N * (Real.log q - 1) + B - 9 / 10 * (B * Real.log q)) := by
    refine (short₃_rare (by omega) (Nat.mul_div_le _ _) hb0).trans ?_
    have h1 : 2 ^ q * (2160 / (q : ℝ) ^ 2) / b ≤ Real.exp (-(9 / 10 * Real.log q)) := by
      have a1 : Real.exp (-(9 / 10 * Real.log q)) = 1 / y ^ 18 := by
        rw [Real.exp_neg, hylq, show 9 / 10 * (20 * Real.log y) = (18 : ℕ) * Real.log y by
          push_cast; ring, Real.exp_natCast_mul, Real.exp_log hy0, one_div]
      rw [a1]
      calc (2 : ℝ) ^ q * (2160 / (q : ℝ) ^ 2) / (b : ℝ) ≤ N * (2160 / (q : ℝ) ^ 2) / B := by
            rw [← hN]
            exact div_le_div_of_nonneg_left (by positivity) hB0 hbB
        _ = 2160 * (Λ : ℝ) / q := by rw [hB]; field_simp
        _ ≤ y * y / y ^ 20 := by rw [hyq]; gcongr; linarith
        _ = _ := by field_simp
    have h2 : gr q ^ 2 ^ q ≤ Real.exp (N * (Real.log q - 1) + B) := by
      rw [gr, ← Real.exp_natCast_mul, Real.exp_le_exp, hypow, mul_add]
      push_cast
      have : N * (2 ^ 32 * (1 / y ^ 22)) ≤ B := by
        rw [hB, mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc N * 2 ^ 32 * (q * Λ) ≤ N * y * (y ^ 20 * y) := by
              rw [hyq]; gcongr
              exact le_trans (by norm_num) hy1
          _ = N * y ^ 22 := by ring
      linarith
    calc _ ≤ Real.exp (-(9 / 10 * Real.log q)) ^ b * Real.exp (N * (Real.log q - 1) + B) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) h1 b) h2 (pow_nonneg (gr_pos q).le _)
            (by positivity)
      _ ≤ _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
          have := mul_le_mul_of_nonneg_right hbB (show 0 ≤ 9 / 10 * Real.log q by linarith)
          linarith
  -- intermediate cycles
  have S2 : (#{σ ∈ covers₂ (cube q) | b ≤ (σ.cycleFactorsFinset ∩ cycR q (q / 32) L).card} : ℝ) ≤
      Real.exp (N * (Real.log q - 1) - 9 / 10 * (B * Real.log q)) := by
    refine (middle_rare (by omega) hYs hLY hb0 ht0 h2tb).trans ?_
    have h1 : 2 ^ q * (L : ℝ) * Real.exp (1 - q / 64) / t ≤
        Real.exp (9 / 4 * Real.log q + 1 - q / 64) := by
      have a1 : Real.exp (9 / 4 * Real.log q) = y ^ 45 := by
        rw [hylq, show 9 / 4 * (20 * Real.log y) = (45 : ℕ) * Real.log y by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log hy0]
      have a2 : N * L / t ≤ y ^ 45 := by
        rw [div_le_iff₀ ht0', hLc]
        have a3 : N ≤ 2 * t * (q * Λ ^ 3) := by rwa [div_le_iff₀ (by positivity)] at htT'
        calc N * (q * Λ) ≤ 2 * t * (q * Λ ^ 3) * (q * Λ) := by gcongr
          _ = 2 * (q * q) * (Λ ^ 4) * t := by ring
          _ ≤ y * (y ^ 20 * y ^ 20) * y ^ 4 * t := by
              rw [hyq]; gcongr
              linarith
          _ = _ := by ring
      rw [show 9 / 4 * Real.log q + 1 - q / 64 = 9 / 4 * Real.log q + (1 - q / 64) by ring,
        Real.exp_add, a1]
      calc _ = N * L / t * Real.exp (1 - q / 64) := by ring
        _ ≤ _ := by gcongr
    have h2 : t * (Y + 4 * t * L * q / b) / q ≤ t * (7 / 2000 * q : ℝ) := by
      have a1 : (Y : ℝ) ≤ q ^ 2 / 1000 := by
        rw [hY]; push_cast
        calc (q : ℝ) * s ≤ q * (q / 1000) := by gcongr
          _ = _ := by ring
      have a2 : 4 * (t : ℝ) * L * q / b ≤ q ^ 2 / 400 := by
        calc 4 * (t : ℝ) * L * q / b ≤ 4 * (B / Λ ^ 2) * L * q / B := by
              gcongr; rwa [← hTB]
          _ = 4 * q ^ 2 / Λ := by rw [hLc]; field_simp
          _ ≤ 4 * q ^ 2 / 1600 := by gcongr
          _ = _ := by ring
      calc t * (Y + 4 * t * L * q / b) / q ≤ t * ((q : ℝ) ^ 2 / 1000 + q ^ 2 / 400) / q := by gcongr
        _ = _ := by field_simp; ring
    calc _ ≤ Real.exp (2 ^ q * (Real.log q - 1) + 2 ^ q * (16 * Real.log q / q) +
          t * (7 / 2000 * q : ℝ)) * Real.exp (9 / 4 * Real.log q + 1 - q / 64) ^ t := by
          refine mul_le_mul (Real.exp_le_exp.mpr (by linarith))
            (pow_le_pow_left₀ (by positivity) h1 t) (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
          have a0 := hyq' 1 (by norm_num)
          rw [pow_one] at a0
          have a1 : 7 / 2000 * (q : ℝ) + (9 / 4 * Real.log q + 1 - q / 64) ≤ -(q / 100) := by linarith
          have a2 := mul_le_mul_of_nonneg_left a1 ht0'.le
          have a3 : N * (16 * Real.log q / q) ≤ 16 * N / y ^ 19 := by
            calc N * (16 * Real.log q / q) ≤ N * (16 * y / y ^ 20) := by rw [hyq]; gcongr
              _ = _ := by field_simp
          have a4 : 9 / 10 * (B * Real.log q) ≤ N / y ^ 19 := by
            calc 9 / 10 * (B * Real.log q) ≤ 1 * (N / (q * 1) * y) := by
                  rw [hB]; gcongr
                  · norm_num
                  · linarith
              _ = N * y / y ^ 20 := by rw [hyq]; ring
              _ = _ := by field_simp
          have a5 : N / (200 * y ^ 3) ≤ t * (q / 100) := by
            calc N / (200 * y ^ 3) ≤ N / (200 * Λ ^ 3) := by gcongr
              _ = N / (q * Λ ^ 3) * (q / 200) := by field_simp
              _ ≤ 2 * t * (q / 200) := by gcongr
              _ = _ := by ring
          have a6 : 17 * N / y ^ 19 ≤ N / (200 * y ^ 3) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 17 * N * (200 * y ^ 3) = N * (3400 * y ^ 3) := by ring
              _ ≤ N * (y * y ^ 3) := by gcongr; linarith
              _ = N * y ^ 4 := by ring
              _ ≤ N * y ^ 19 := by gcongr; norm_num
          have a7 : 17 * N / y ^ 19 = 16 * N / y ^ 19 + N / y ^ 19 := by ring
          linarith
  -- a cover with many cycles has many short or many intermediate ones
  have sub : ((covers₂ (cube q)).filter fun σ => (4 : ℝ) * N / (q * Λ) < σ.cycleFactorsFinset.card) ⊆
      ((covers₂ (cube q)).filter fun σ =>
        b ≤ (σ.cycleFactorsFinset ∩ cycR q 2 (q / 32)).card) ∪
      (covers₂ (cube q)).filter fun σ => b ≤ (σ.cycleFactorsFinset ∩ cycR q (q / 32) L).card := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := mem_filter.mp hσ
    by_contra hn
    simp only [mem_union, mem_filter, h1, true_and, not_or, not_le] at hn
    obtain ⟨h3, h4⟩ := hn
    have h5 := card_long σ L
    rw [card_cube] at h5
    have h6 : ((σ.cycleFactorsFinset \ short (Fin q → Bool) L).card : ℝ) ≤ B := by
      rw [hB, le_div_iff₀ (by positivity), ← hLc]
      rw [hN]; exact_mod_cast h5
    have h7 : σ.cycleFactorsFinset ⊆ (σ.cycleFactorsFinset ∩ cycR q 2 (q / 32)) ∪
        ((σ.cycleFactorsFinset ∩ cycR q (q / 32) L) ∪
          (σ.cycleFactorsFinset \ short (Fin q → Bool) L)) := by
      intro c hc
      rw [← cov₃_univ] at h1
      have h8 := (mem_cov.mp h1).2 hc
      have h9 := (mem_filter.mp h8).2
      rw [mem_union, mem_union, mem_inter, mem_inter, Finset.mem_sdiff, mem_cycR, mem_cycR, short,
        mem_filter]
      by_cases k1 : #c.supportFinset ≤ q / 32
      · exact Or.inl ⟨hc, h8, by omega, k1⟩
      · by_cases k2 : #c.supportFinset ≤ L
        · exact Or.inr (Or.inl ⟨hc, h8, by omega, k2⟩)
        · exact Or.inr (Or.inr ⟨hc, fun h => k2 h.2⟩)
    have h8 := (card_le_card h7).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have h9 : (σ.cycleFactorsFinset.card : ℝ) ≤ (σ.cycleFactorsFinset ∩ cycR q 2 (q / 32)).card +
        ((σ.cycleFactorsFinset ∩ cycR q (q / 32) L).card +
          (σ.cycleFactorsFinset \ short (Fin q → Bool) L).card) := by exact_mod_cast h8
    have h10 : ((σ.cycleFactorsFinset ∩ cycR q 2 (q / 32)).card : ℝ) ≤ b - 1 := by
      have : (σ.cycleFactorsFinset ∩ cycR q 2 (q / 32)).card + 1 ≤ b := h3
      have : ((σ.cycleFactorsFinset ∩ cycR q 2 (q / 32)).card : ℝ) + 1 ≤ b := by exact_mod_cast this
      linarith
    have h11 : ((σ.cycleFactorsFinset ∩ cycR q (q / 32) L).card : ℝ) ≤ b - 1 := by
      have : (σ.cycleFactorsFinset ∩ cycR q (q / 32) L).card + 1 ≤ b := h4
      have : ((σ.cycleFactorsFinset ∩ cycR q (q / 32) L).card : ℝ) + 1 ≤ b := by exact_mod_cast this
      linarith
    have h12 : (4 : ℝ) * N / (q * Λ) = 4 * B := by rw [hB]; ring
    rw [h12] at h2
    linarith
  have total := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
  push_cast at total
  refine total.trans ((add_le_add S1 S2).trans ?_)
  have hBl : 20 * B ≤ B * Real.log q := by nlinarith
  have e1 : Real.exp (N * (Real.log q - 1) - 9 / 10 * (B * Real.log q)) ≤
      Real.exp (N * (Real.log q - 1) + B - 9 / 10 * (B * Real.log q)) :=
    Real.exp_le_exp.mpr (by linarith)
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc _ ≤ 2 * Real.exp (N * (Real.log q - 1) + B - 9 / 10 * (B * Real.log q)) := by linarith
    _ ≤ Real.exp 1 * Real.exp (N * (Real.log q - 1) + B - 9 / 10 * (B * Real.log q)) := by gcongr
    _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith

end CubeCount
