import CubeCount.Stats

/-! # Error terms

The mean of the squared degrees, and the coincidences, in terms of short closed walks. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem Ex_set {ρ : ℝ} (S : Finset V) :
    Ex ρ (fun M => if S ⊆ M then 1 else 0) = ρ ^ S.card := by
  have h := Ex_cyl ρ (P := S) (A := ∅) (by simp)
  rw [card_empty, pow_zero, mul_one] at h
  rw [← h]
  congr 1; funext M
  exact ite_congr (propext (by simp)) (fun _ => rfl) fun _ => rfl

theorem trace_Hm (σ : Perm (V × Fin (d + 1))) :
    trace (Hm σ) = ∑ v, ∑ c : Port d, if (io σ (v, c)).1 = v then (1 : ℝ) else 0 := by
  rw [trace]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply, Hm, Matrix.of_apply, card_filter]
  push_cast; rfl

/-- **The mean of the squared degrees.** -/
theorem deg_sq (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Ex ρ (fun M => ∑ v ∈ M, ((Pt σ M v).card : ℝ) ^ 2) ≤
      Fintype.card V * ρ * (2 * (d + 1) * ρ) ^ 2 +
        ρ ^ 2 * (Fintype.card V * (2 * (d + 1)) + dbl σ) + ρ * (4 * (d + 1) * trace (Hm σ)) := by
  let e : V → Port d → V := fun v c => (io σ (v, c)).1
  have nn : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by split_ifs <;> simp
  have key : ∀ v c c', Ex ρ (fun M => if ({v, e v c, e v c'} : Finset V) ⊆ M then 1 else 0) ≤
      ρ ^ 3 + ρ ^ 2 * ((if c = c' then 1 else 0) + (if c ≠ c' ∧ e v c = e v c' then 1 else 0)) +
        ρ * ((if e v c = v then 1 else 0) + if e v c' = v then 1 else 0) := by
    intro v c c'
    rw [Ex_set]
    have a1 := nn (c = c')
    have a2 := nn (c ≠ c' ∧ e v c = e v c')
    have a3 := nn (e v c = v)
    have a4 := nn (e v c' = v)
    have t1 : 0 ≤ ρ ^ 3 := by positivity
    have t2 := mul_nonneg (by positivity : 0 ≤ ρ ^ 2) (add_nonneg a1 a2)
    have t3 := mul_nonneg h0 (add_nonneg a3 a4)
    by_cases hl : e v c = v ∨ e v c' = v
    · have b1 : 1 ≤ (if e v c = v then (1 : ℝ) else 0) + if e v c' = v then 1 else 0 := by
        rcases hl with h | h
        · rw [ite_eq_left h] at a3 ⊢; linarith
        · rw [ite_eq_left h] at a4 ⊢; linarith
      have b2 : ρ ^ ({v, e v c, e v c'} : Finset V).card ≤ ρ := by
        calc _ ≤ ρ ^ 1 := pow_le_pow_of_le_one h0 h1 (card_pos.mpr ⟨v, by simp⟩)
          _ = ρ := pow_one ρ
      have := mul_le_mul_of_nonneg_left b1 h0
      linarith
    · push Not at hl
      by_cases h : e v c = e v c'
      · have b1 : 1 ≤ (if c = c' then (1 : ℝ) else 0) +
            if c ≠ c' ∧ e v c = e v c' then 1 else 0 := by
          by_cases hc : c = c'
          · rw [ite_eq_left hc] at a1 ⊢; linarith
          · have : (if c ≠ c' ∧ e v c = e v c' then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hc, h⟩
            rw [this]; linarith
        have b2 : ({v, e v c, e v c'} : Finset V).card = 2 := by
          rw [← h, pair_eq_singleton, card_pair hl.1.symm]
        have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ ρ ^ 2)
        rw [b2]; linarith
      · rw [card_eq_three.mpr ⟨v, e v c, e v c', hl.1.symm, hl.2.symm, h, rfl⟩]
        linarith
  have e1 : (fun M : Finset V => ∑ v ∈ M, ((Pt σ M v).card : ℝ) ^ 2) = fun M =>
      ∑ v, ∑ c : Port d, ∑ c' : Port d,
        if ({v, e v c, e v c'} : Finset V) ⊆ M then (1 : ℝ) else 0 := by
    funext M
    rw [← sum_ite_mem_eq M]
    refine sum_congr rfl fun v _ => ?_
    have h2 : ∀ c c' : Port d, (if ({v, e v c, e v c'} : Finset V) ⊆ M then (1 : ℝ) else 0) =
        if v ∈ M then (if e v c ∈ M then 1 else 0) * (if e v c' ∈ M then 1 else 0) else 0 := by
      intro c c'
      by_cases h3 : v ∈ M <;> by_cases h4 : e v c ∈ M <;> by_cases h5 : e v c' ∈ M <;>
        simp [insert_subset_iff, h3, h4, h5]
    simp only [h2]
    by_cases h3 : v ∈ M
    · simp only [h3, ite_true]
      rw [← sum_mul_sum, ← sq]
      congr 1
      rw [Pt, card_filter]; push_cast; rfl
    · simp [h3]
  rw [e1, Ex_sum]
  calc _ ≤ ∑ v, ∑ c : Port d, ∑ c' : Port d, (ρ ^ 3 + ρ ^ 2 * ((if c = c' then 1 else 0) +
        (if c ≠ c' ∧ e v c = e v c' then 1 else 0)) +
        ρ * ((if e v c = v then 1 else 0) + if e v c' = v then 1 else 0)) := by
        refine sum_le_sum fun v _ => ?_
        rw [Ex_sum]
        refine sum_le_sum fun c _ => ?_
        rw [Ex_sum]
        exact sum_le_sum fun c' _ => key v c c'
    _ = _ := by
        have c1 : (Fintype.card (Port d) : ℝ) = 2 * (d + 1) := by
          rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
        have s1 : ∑ v : V, ∑ c : Port d, ∑ c' : Port d, (if c = c' then (1 : ℝ) else 0) =
            Fintype.card V * (2 * (d + 1)) := by
          simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
          rw [c1]
        have s2 : ∑ v : V, ∑ c : Port d, ∑ c' : Port d,
            (if c ≠ c' ∧ e v c = e v c' then (1 : ℝ) else 0) = dbl σ := by
          rw [dbl, Nat.cast_sum]
          refine sum_congr rfl fun v _ => ?_
          rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
          refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
          push_cast; rfl
        have s3 : ∑ v : V, ∑ c : Port d, ∑ _c' : Port d, (if e v c = v then (1 : ℝ) else 0) =
            2 * (d + 1) * trace (Hm σ) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          rw [c1, trace_Hm, mul_sum]
          exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
        have s4 : ∑ v : V, ∑ _c : Port d, ∑ c' : Port d, (if e v c' = v then (1 : ℝ) else 0) =
            2 * (d + 1) * trace (Hm σ) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          rw [c1, trace_Hm, mul_sum]
        have s5 : ∑ _v : V, ∑ _c : Port d, ∑ _c' : Port d, ρ ^ 3 =
            Fintype.card V * (2 * (d + 1)) ^ 2 * ρ ^ 3 := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          rw [c1]; ring
        simp only [sum_add_distrib, ← mul_sum]
        rw [s1, s2, s3, s4]
        rw [s5]; ring

/-- **Coincidences by closed walks.** -/
noncomputable def Sw (σ : Perm (V × Fin (d + 1))) (ρ : ℝ) (r : ℕ) : ℝ :=
  ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1), ρ ^ (α + β - 1) * cR σ α β

theorem Sw_nonneg (σ : Perm (V × Fin (d + 1))) {ρ : ℝ} (h0 : 0 ≤ ρ) (r : ℕ) : 0 ≤ Sw σ ρ r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h0 _) (cR_nonneg σ _ _)

theorem Co_le (σ : Perm (V × Fin (d + 1))) {ρ Λ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (r : ℕ)
    (hΛ : 2 * (d + 1) * ρ ≤ Λ) : Co σ ρ r ≤ 2 * ρ * ((r + 1) * (1 + Λ) ^ r) * Sw σ ρ r := by
  have Λ0 : 0 ≤ 2 * ((d : ℝ) + 1) * ρ := by positivity
  have hS : ∑ l ∈ range (r + 1), (2 * ((d : ℝ) + 1) * ρ) ^ l ≤ (r + 1) * (1 + Λ) ^ r := by
    calc _ ≤ ∑ l ∈ range (r + 1), (1 + Λ) ^ r := by
          refine sum_le_sum fun l hl => ?_
          calc (2 * ((d : ℝ) + 1) * ρ) ^ l ≤ (1 + Λ) ^ l := pow_le_pow_left₀ Λ0 (by linarith) l
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := mem_range.mp hl; omega)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  calc Co σ ρ r ≤ ∑ v, 2 * redW σ ρ r (st1 v) := sum_le_sum fun v _ => Ex_coin_le σ h0 h1 r _
    _ = 2 * ∑ v, redW σ ρ r (.one, v, v, 0) := by rw [mul_sum]
    _ ≤ 2 * (ρ * ((∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l) * Sw σ ρ r)) := by
        have := sum_redW_one σ h0 r
        exact mul_le_mul_of_nonneg_left this (by norm_num)
    _ ≤ 2 * (ρ * (((r + 1) * (1 + Λ) ^ r) * Sw σ ρ r)) := by
        have := Sw_nonneg σ h0 r
        gcongr
    _ = _ := by ring

theorem Co2_le (σ : Perm (V × Fin (d + 1))) {ρ Λ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (r : ℕ)
    (hΛ : 2 * (d + 1) * ρ ≤ Λ) : Co2 σ ρ r ≤ 4 * Fintype.card V * ρ *
      (((r + 1) * (1 + Λ) ^ r) * Sw σ ρ r + ((r + 1) * (1 + Λ) ^ r) ^ 2) := by
  have Λ0 : 0 ≤ 2 * ((d : ℝ) + 1) * ρ := by positivity
  have hS : ∑ l ∈ range (r + 1), (2 * ((d : ℝ) + 1) * ρ) ^ l ≤ (r + 1) * (1 + Λ) ^ r := by
    calc _ ≤ ∑ l ∈ range (r + 1), (1 + Λ) ^ r := by
          refine sum_le_sum fun l hl => ?_
          calc (2 * ((d : ℝ) + 1) * ρ) ^ l ≤ (1 + Λ) ^ l := pow_le_pow_left₀ Λ0 (by linarith) l
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := mem_range.mp hl; omega)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hS0 : 0 ≤ ∑ l ∈ range (r + 1), (2 * ((d : ℝ) + 1) * ρ) ^ l :=
    sum_nonneg fun l _ => pow_nonneg Λ0 l
  calc Co2 σ ρ r ≤ ∑ v, ∑ v', 2 * redW σ ρ r (st2 v v') :=
        sum_le_sum fun v _ => sum_le_sum fun v' _ => Ex_coin_le σ h0 h1 r _
    _ = 2 * ∑ v, ∑ v', redW σ ρ r (.two, v, v', 0) := by simp only [mul_sum]
    _ ≤ 2 * (2 * Fintype.card V * ρ * ((∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l) * Sw σ ρ r +
          (∑ l ∈ range (r + 1), (2 * (d + 1) * ρ) ^ l) ^ 2)) := by
        have := sum_redW_two σ h0 r
        exact mul_le_mul_of_nonneg_left this (by norm_num)
    _ ≤ 2 * (2 * Fintype.card V * ρ * (((r + 1) * (1 + Λ) ^ r) * Sw σ ρ r +
          ((r + 1) * (1 + Λ) ^ r) ^ 2)) := by
        have := Sw_nonneg σ h0 r
        gcongr
    _ = _ := by ring

/-! ## Means over random digraphs -/

theorem sum_trace [Nonempty V] (hN : 2 ≤ Fintype.card (V × Fin (d + 1))) :
    ∑ σ : Perm (V × Fin (d + 1)), trace (Hm σ) ≤
      (9 * (d + 1)) * (Fintype.card (V × Fin (d + 1))).factorial := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [trace, Matrix.diag_apply]
  rw [sum_comm]
  have h1 : ∀ v : V, ∑ σ : Perm (V × Fin (d + 1)), Hm σ v v ≤ 4 * (d + 1) ^ 2 *
      ((Fintype.card (V × Fin (d + 1))).factorial * fN V d) := by
    intro v
    have h := step_new (∅ : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))) (x := v) (y := v)
      (fun p hp => absurd hp (notMem_empty p)) (G := fun _ => 1) (fun _ => zero_le_one)
      (B := (Fintype.card (V × Fin (d + 1))).factorial * fN V d) (fun p hp _ => by
        rw [sum_const, nsmul_eq_mul, mul_one, fN]
        have := card_Sat' (insert p (∅ : Finset ((V × Fin (d + 1)) × (V × Fin (d + 1)))))
          (by rw [card_insert_of_notMem hp, card_empty]; omega)
        rwa [card_insert_of_notMem hp, card_empty, zero_add, pow_one] at this)
    simpa [Sat] using h
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, fN, Fintype.card_prod, Fintype.card_fin]
  have : (Fintype.card V : ℝ) * (4 * (d + 1) ^ 2 * (((Fintype.card V * (d + 1)).factorial : ℕ) *
      (2 / ((Fintype.card V * (d + 1) : ℕ) : ℝ)))) = 8 * (d + 1) *
        ((Fintype.card V * (d + 1)).factorial : ℕ) := by
    push_cast; field_simp; ring
  rw [this]
  have : (0 : ℝ) ≤ (d + 1) * ((Fintype.card V * (d + 1)).factorial : ℕ) := by positivity
  linarith

theorem sum_Sw [Nonempty V] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (r : ℕ)
    (hN : 4 * r + 4 ≤ Fintype.card (V × Fin (d + 1))) :
    ∑ σ : Perm (V × Fin (d + 1)), Sw σ ρ r ≤
      (r + 1) ^ 2 * (9 * (d + 1)) ^ (2 * r) * (Fintype.card (V × Fin (d + 1))).factorial := by
  simp only [Sw]
  rw [sum_comm]
  calc _ ≤ ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1),
        (9 * ((d : ℝ) + 1)) ^ (2 * r) * (Fintype.card (V × Fin (d + 1))).factorial := by
        refine sum_le_sum fun α hα => ?_
        rw [sum_comm]
        refine sum_le_sum fun β hβ => ?_
        have hα := mem_range.mp hα
        have hβ := mem_range.mp hβ
        rw [← mul_sum]
        have a1 := sum_cR_random (V := V) (d := d) α β (by omega)
        have a2 : 0 ≤ ∑ σ : Perm (V × Fin (d + 1)), cR σ α β := sum_nonneg fun σ _ => cR_nonneg σ _ _
        have a3 : ρ ^ (α + β - 1) ≤ 1 := pow_le_one₀ h0 h1
        calc _ ≤ 1 * ∑ σ : Perm (V × Fin (d + 1)), cR σ α β := by gcongr
          _ ≤ (9 * ((d : ℝ) + 1)) ^ (α + β) * (Fintype.card (V × Fin (d + 1))).factorial := by
              rw [one_mul]; exact a1
          _ ≤ _ := by
              gcongr
              · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                linarith
              · omega
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end
end CubeCount
