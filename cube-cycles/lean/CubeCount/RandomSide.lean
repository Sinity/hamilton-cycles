import CubeCount.Moments

/-! # The mean free energy of a random digraph

`random_side`: the mean over all digraphs and all random sets of `log Z` is bounded by the means of `ph`,
`ph'` and `pm` over two independent binomial variables. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

/-- A bound for the statistics. -/
noncomputable def Bs (y₀ : ℝ) : ℝ := 1 + |Real.log (1 - y₀)| + 1 / (1 - y₀)

theorem Bs_bounds {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) {D a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) :
    |ph y₀ a b| ≤ Bs y₀ * D ^ 2 ∧ |ph' y₀ a b| ≤ Bs y₀ * D ^ 2 ∧ |pm a b| ≤ Bs y₀ * D ^ 2 := by
  have y1 : 0 < 1 - y₀ := by linarith
  have l0 := abs_nonneg (Real.log (1 - y₀))
  have i0 : 0 < 1 / (1 - y₀) := by positivity
  have B1 : 1 ≤ Bs y₀ := by rw [Bs]; linarith
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  unfold ph ph' pm
  split_ifs with h
  · have a1 : (1 : ℝ) ≤ a := by exact_mod_cast h.1
    have b1 : (1 : ℝ) ≤ b := by exact_mod_cast h.2
    have aD : (a : ℝ) ≤ D := by exact_mod_cast ha
    have bD : (b : ℝ) ≤ D := by exact_mod_cast hb
    have ab : (a : ℝ) * b ≤ D ^ 2 := by nlinarith
    have ab1 : (1 : ℝ) ≤ a * b := by nlinarith
    have m0 : 0 ≤ ((a : ℝ) + b) / 2 - 1 := by linarith
    have m1 : ((a : ℝ) + b) / 2 - 1 ≤ D ^ 2 := by nlinarith
    have D2 : (0 : ℝ) ≤ D ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have p1 : 1 ≤ 1 + y₀ * ((a : ℝ) * b - 1) := by
        have : 0 ≤ y₀ * ((a : ℝ) * b - 1) := mul_nonneg h0.le (by linarith)
        linarith
      have q1 : 0 ≤ Real.log (1 + y₀ * ((a : ℝ) * b - 1)) := Real.log_nonneg p1
      have q2 : Real.log (1 + y₀ * ((a : ℝ) * b - 1)) ≤ D ^ 2 := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y₀ * ((a : ℝ) * b - 1))
        nlinarith
      calc _ ≤ |(((a : ℝ) + b) / 2 - 1) * Real.log (1 - y₀)| +
            |Real.log (1 + y₀ * ((a : ℝ) * b - 1))| := abs_add_le _ _
        _ = (((a : ℝ) + b) / 2 - 1) * |Real.log (1 - y₀)| + Real.log (1 + y₀ * ((a : ℝ) * b - 1)) := by
            rw [abs_mul, abs_of_nonneg m0, abs_of_nonneg q1]
        _ ≤ D ^ 2 * |Real.log (1 - y₀)| + D ^ 2 := by gcongr
        _ ≤ Bs y₀ * D ^ 2 := by rw [Bs]; nlinarith [mul_nonneg D2 i0.le]
    · have p1 : 1 ≤ 1 + y₀ * ((a : ℝ) * b - 1) := by
        have : 0 ≤ y₀ * ((a : ℝ) * b - 1) := mul_nonneg h0.le (by linarith)
        linarith
      have q1 : 0 ≤ ((a : ℝ) * b - 1) / (1 + y₀ * (a * b - 1)) := div_nonneg (by linarith) (by linarith)
      have q2 : ((a : ℝ) * b - 1) / (1 + y₀ * (a * b - 1)) ≤ D ^ 2 :=
        (div_le_self (by linarith) p1).trans (by linarith)
      calc _ ≤ |((a : ℝ) * b - 1) / (1 + y₀ * (a * b - 1))| + |(((a : ℝ) + b) / 2 - 1) / (1 - y₀)| :=
            abs_sub _ _
        _ = ((a : ℝ) * b - 1) / (1 + y₀ * (a * b - 1)) + (((a : ℝ) + b) / 2 - 1) * (1 / (1 - y₀)) := by
            rw [abs_of_nonneg q1, abs_of_nonneg (div_nonneg m0 y1.le)]; ring
        _ ≤ D ^ 2 + D ^ 2 * (1 / (1 - y₀)) := by gcongr
        _ ≤ Bs y₀ * D ^ 2 := by rw [Bs]; nlinarith [mul_nonneg D2 l0]
    · rw [abs_of_nonneg m0]
      nlinarith
  · have : 0 ≤ Bs y₀ * (D : ℝ) ^ 2 := by positivity
    simp [this]

section
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The value for a pair of binomial variables. -/
noncomputable def Vb (D : ℕ) (π y₀ : ℝ) : ℝ :=
  Eb D π (ph y₀) + Eb D π (ph' y₀) ^ 2 / (2 * Eb D π pm)

/-- The bound for one digraph, after averaging. -/
theorem log_Wh_avg (M : Finset V) (h : ℕ) {θ y₀ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hy0 : 0 < y₀)
    (hy1 : y₀ < 1) (cb mb : ℝ) (hm : 0 < mb) :
    ∑ σ : Perm (V × Fin (d + 1)), Real.log (Wh σ M h θ) ≤ ∑ σ : Perm (V × Fin (d + 1)),
      (Real.log (Fintype.card (V × Fin (d + 1)) + 1) +
        (√θ * ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2 + ∑ v ∈ M, ph y₀ (al σ M h v) (be σ M h v) +
        (|∑ v ∈ M, ph' y₀ (al σ M h v) (be σ M h v) - cb| +
          |∑ v ∈ M, pm (al σ M h v) (be σ M h v) - mb| + cb ^ 2 / (2 * mb)))) := by
  have h2 := sum_log_le (fun σ : Perm (V × Fin (d + 1)) => Hi σ M h)
    (fun σ π hπ => Hi_mul σ M h hπ) (g := fun σ => Wh σ M h θ) (fun σ => Wh_pos σ M h h0)
    (A := fun σ => ((Hi σ M h).card + 1) *
      Real.exp (√θ * ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2 +
        ∑ v ∈ M, ph y₀ (al σ M h v) (be σ M h v) +
        (|∑ v ∈ M, ph' y₀ (al σ M h v) (be σ M h v) - cb| +
          |∑ v ∈ M, pm (al σ M h v) (be σ M h v) - mb| + cb ^ 2 / (2 * mb))))
    (fun σ => by positivity) (fun σ => anneal_bound σ M h h0 h1 hy0 hy1 cb mb hm)
  refine h2.trans (sum_le_sum fun σ _ => ?_)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  refine add_le_add (Real.log_le_log (by positivity) ?_) le_rfl
  have : (Hi σ M h).card ≤ Fintype.card (V × Fin (d + 1)) := card_le_univ _
  have : ((Hi σ M h).card : ℝ) ≤ Fintype.card (V × Fin (d + 1)) := by exact_mod_cast this
  linarith

end

/-- Collecting the error terms. -/
theorem collect {Nf D B₀ c s₀ ε K S₁ S₂ S₃ S₄ : ℝ} {r : ℕ} (hN : 0 < Nf) (hD : 1 ≤ D) (hB : 0 ≤ B₀)
    (hc : 0 ≤ c) (hs : 0 ≤ s₀) (hε : 0 < ε) (hK : 0 < K) (h1 : S₁ ≤ (9 * D) ^ 2 * Nf)
    (h2 : S₂ ≤ 9 * D * Nf) (h3 : S₃ ≤ 2 * c * (s₀ * D ^ (2 * r)) * Nf)
    (h4 : S₄ ≤ 4 * K * (c * (s₀ * D ^ (2 * r)) + c ^ 2) * Nf) :
    2 * S₁ + 8 * D * S₂ + 4 * (B₀ * D ^ 2) * S₃ +
        2 * ((4 * (B₀ * D ^ 2) ^ 2 * S₄ + 8 * (B₀ * D ^ 2) ^ 2 * K * S₃) / (ε * K)) ≤
      Nf * ((234 + 8 * B₀ * c * s₀ + 2 * (B₀ ^ 2 * (32 * c * s₀ + 16 * c ^ 2) / ε)) * D ^ (2 * r + 4)) := by
  have D0 : 0 < D := by linarith
  have p1 : D ^ 2 ≤ D ^ (2 * r + 4) := pow_le_pow_right₀ hD (by omega)
  have p2 : D ^ (2 * r + 2) ≤ D ^ (2 * r + 4) := pow_le_pow_right₀ hD (by omega)
  have p3 : D ^ 4 ≤ D ^ (2 * r + 4) := pow_le_pow_right₀ hD (by omega)
  have t1 : 2 * S₁ ≤ Nf * 162 * D ^ (2 * r + 4) := by
    calc _ ≤ 2 * ((9 * D) ^ 2 * Nf) := by gcongr
      _ = Nf * 162 * D ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t2 : 8 * D * S₂ ≤ Nf * 72 * D ^ (2 * r + 4) := by
    calc _ ≤ 8 * D * (9 * D * Nf) := by gcongr
      _ = Nf * 72 * D ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t3 : 4 * (B₀ * D ^ 2) * S₃ ≤ Nf * (8 * B₀ * c * s₀) * D ^ (2 * r + 4) := by
    calc _ ≤ 4 * (B₀ * D ^ 2) * (2 * c * (s₀ * D ^ (2 * r)) * Nf) := by gcongr
      _ = Nf * (8 * B₀ * c * s₀) * D ^ (2 * r + 2) := by ring
      _ ≤ _ := by gcongr
  have t4 : (4 * (B₀ * D ^ 2) ^ 2 * S₄ + 8 * (B₀ * D ^ 2) ^ 2 * K * S₃) / (ε * K) ≤
      Nf * (B₀ ^ 2 * (32 * c * s₀ + 16 * c ^ 2) / ε) * D ^ (2 * r + 4) := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 4 * (B₀ * D ^ 2) ^ 2 * (4 * K * (c * (s₀ * D ^ (2 * r)) + c ^ 2) * Nf) +
          8 * (B₀ * D ^ 2) ^ 2 * K * (2 * c * (s₀ * D ^ (2 * r)) * Nf) := by gcongr
      _ = Nf * B₀ ^ 2 * K * (32 * c * s₀) * D ^ (2 * r + 4) + Nf * B₀ ^ 2 * K * (16 * c ^ 2) * D ^ 4 := by
          ring
      _ ≤ Nf * B₀ ^ 2 * K * (32 * c * s₀) * D ^ (2 * r + 4) +
          Nf * B₀ ^ 2 * K * (16 * c ^ 2) * D ^ (2 * r + 4) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ Nf * 162 * D ^ (2 * r + 4) + Nf * 72 * D ^ (2 * r + 4) +
        Nf * (8 * B₀ * c * s₀) * D ^ (2 * r + 4) +
        2 * (Nf * (B₀ ^ 2 * (32 * c * s₀ + 16 * c ^ 2) / ε) * D ^ (2 * r + 4)) := by linarith
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **The mean over the random digraphs.** -/
theorem random_side {Λ θ y₀ ε : ℝ} (h : ℕ) (hΛ : 0 ≤ Λ) (h0 : 0 < θ) (h1 : θ ≤ 1) (hy0 : 0 < y₀)
    (hy1 : y₀ < 1) (hε : 0 < ε) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ) (ρ : ℝ) (a : ℕ) (T : ℝ), 0 < ρ →
      ρ ≤ 1 → 2 * (d + 1) * ρ ≤ Λ → 0 < T → (T ^ 2)⁻¹ = θ ^ (2 * h + 1) →
      4 * (h + 2) + 4 ≤ Fintype.card (V × Fin (d + 1)) → 0 < Eb (d + 1) (ρ * oh d ρ h) pm →
      ∑ σ : Perm (V × Fin (d + 1)), LZ σ ρ a T ≤ (Fintype.card (V × Fin (d + 1))).factorial *
        (2 * (Fintype.card V * ρ) * Real.log T + Fintype.card V * ρ *
          (Vb (d + 1) (ρ * oh d ρ h) y₀ + 2 * √θ * (1 + Λ ^ 2 + Λ) + 2 * ε) +
          C * (d + 1) ^ k + Real.log (Fintype.card (V × Fin (d + 1)) + 1)) := by
  classical
  set r := h + 2 with hr
  set c := ((r : ℝ) + 1) * (1 + Λ) ^ r with hc
  set s₀ := ((r : ℝ) + 1) ^ 2 * 9 ^ (2 * r) with hs₀
  set B₀ := Bs y₀ with hB₀
  have c0 : 0 ≤ c := by positivity
  have s0 : 0 ≤ s₀ := by positivity
  have B0 : 0 ≤ B₀ := by
    have : 0 < 1 / (1 - y₀) := by have : 0 < 1 - y₀ := by linarith
                                  positivity
    rw [hB₀, Bs]; positivity
  refine ⟨234 + 8 * B₀ * c * s₀ + 2 * (B₀ ^ 2 * (32 * c * s₀ + 16 * c ^ 2) / ε), 2 * r + 4,
    by positivity, ?_⟩
  intro V _ _ _ d ρ a T hρ hρ1 hρΛ hT hTθ hN hpm
  set Nf := ((Fintype.card (V × Fin (d + 1))).factorial : ℝ) with hNf
  set n := (Fintype.card V : ℝ) with hn
  set D := (d : ℝ) + 1 with hD
  set K := n * ρ with hK
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have K0 : 0 < K := mul_pos n0 hρ
  have Nf0 : 0 < Nf := by rw [hNf]; exact_mod_cast Nat.factorial_pos _
  have D1 : 1 ≤ D := by rw [hD]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set π := ρ * oh d ρ h with hπ
  set eA := Eb (d + 1) π (ph y₀) with heA
  set eB := Eb (d + 1) π (ph' y₀) with heB
  set eC := Eb (d + 1) π pm with heC
  set B := B₀ * D ^ 2 with hB
  have Bn : 0 ≤ B := by positivity
  have bds : ∀ a ≤ d + 1, ∀ b ≤ d + 1, |ph y₀ a b| ≤ B ∧ |ph' y₀ a b| ≤ B ∧ |pm a b| ≤ B := by
    intro a ha b hb
    have := Bs_bounds hy0 hy1 ha hb
    push_cast at this
    exact this
  have card1 : ∑ _σ : Perm (V × Fin (d + 1)), (1 : ℝ) = Nf := by
    rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one]
  -- the first inequality, for one digraph and one set
  have step1 : ∑ σ : Perm (V × Fin (d + 1)), LZ σ ρ a T ≤ Nf * (2 * K * Real.log T) +
      Ex ρ (fun M : Finset V => ∑ σ : Perm (V × Fin (d + 1)), Real.log (Wh σ M h θ)) := by
    rw [Ex_sum, ← card1, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    have e : 1 * (2 * K * Real.log T) = Ex ρ (fun M : Finset V => (2 * Real.log T) * (M.card : ℝ)) := by
      rw [Ex_mul, Ex_card]; ring
    rw [e, ← Ex_add, LZ]
    refine Ex_mono hρ.le hρ1 fun M => ?_
    have h3 := (Z_low_le σ M a hT).trans (Z_le_Wh σ M h hT h0 h1 hTθ)
    refine (Real.log_le_log (Z_pos hT ∅) h3).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hT _).ne' (Wh_pos σ M h h0).ne', Real.log_pow]
    push_cast; ring
  -- the mean for one digraph
  have step2 : ∀ σ : Perm (V × Fin (d + 1)), Ex ρ (fun M : Finset V =>
      (Real.log (Fintype.card (V × Fin (d + 1)) + 1) +
        (√θ * ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2 + ∑ v ∈ M, ph y₀ (al σ M h v) (be σ M h v) +
        (|∑ v ∈ M, ph' y₀ (al σ M h v) (be σ M h v) - K * eB| +
          |∑ v ∈ M, pm (al σ M h v) (be σ M h v) - K * eC| + (K * eB) ^ 2 / (2 * (K * eC)))))) ≤
      Real.log (Fintype.card (V × Fin (d + 1)) + 1) + 2 * √θ * K * (1 + Λ ^ 2 + Λ) +
        2 * (dbl σ + 4 * D * trace (Hm σ)) + K * eA + 4 * B * Co σ ρ r +
        2 * (ε * K + (4 * B ^ 2 * Co2 σ ρ r + 8 * B ^ 2 * K * Co σ ρ r) / (ε * K)) +
        K * (eB ^ 2 / (2 * eC)) := by
    intro σ
    have g1 : Ex ρ (fun M : Finset V => ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2) ≤
        2 * K * (1 + Λ ^ 2 + Λ) + 2 * (dbl σ + 4 * D * trace (Hm σ)) := by
      have g2 : Ex ρ (fun M : Finset V => ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2) ≤
          Ex ρ (fun M : Finset V => 2 * (M.card : ℝ) + 2 * ∑ v ∈ M, ((Pt σ M v).card : ℝ) ^ 2) := by
        refine Ex_mono hρ.le hρ1 fun M => ?_
        have : (2 * (M.card : ℝ) + 2 * ∑ v ∈ M, ((Pt σ M v).card : ℝ) ^ 2) =
            ∑ v ∈ M, (2 + 2 * ((Pt σ M v).card : ℝ) ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
        rw [this]
        exact sum_le_sum fun v _ => by nlinarith [sq_nonneg (1 - ((Pt σ M v).card : ℝ))]
      refine g2.trans ?_
      rw [Ex_add, Ex_mul, Ex_mul, Ex_card]
      have g3 := deg_sq σ hρ.le hρ1
      have tr0 : 0 ≤ trace (Hm σ) := sum_nonneg fun v _ => Hm_nonneg σ v v
      have db0 : (0 : ℝ) ≤ dbl σ := Nat.cast_nonneg _
      have k1 : (2 * D * ρ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by positivity) hρΛ 2
      have k2 : ρ ^ 2 * (n * (2 * D) + dbl σ) ≤ K * Λ + dbl σ := by
        have k3 : ρ ^ 2 * (n * (2 * D)) = K * (2 * D * ρ) := by rw [hK]; ring
        have k4 : ρ ^ 2 * (dbl σ : ℝ) ≤ dbl σ := mul_le_of_le_one_left db0 (pow_le_one₀ hρ.le hρ1)
        have k5 := mul_le_mul_of_nonneg_left hρΛ K0.le
        rw [mul_add, k3]; linarith
      have k6 : ρ * (4 * D * trace (Hm σ)) ≤ 4 * D * trace (Hm σ) :=
        mul_le_of_le_one_left (by positivity) hρ1
      have k7 := mul_le_mul_of_nonneg_left k1 K0.le
      have : Ex ρ (fun M : Finset V => ∑ v ∈ M, ((Pt σ M v).card : ℝ) ^ 2) ≤
          K * Λ ^ 2 + (K * Λ + dbl σ) + 4 * D * trace (Hm σ) := by linarith
      linarith
    have g4 := (abs_le.mp (stat_mean σ hρ.le hρ1 Bn (fun a ha b hb => (bds a ha b hb).1) h)).2
    have g5 := stat_lln σ hρ.le hρ1 Bn (mul_pos hε K0) (fun a ha b hb => (bds a ha b hb).2.1) h
    have g6 := stat_lln σ hρ.le hρ1 Bn (mul_pos hε K0) (fun a ha b hb => (bds a ha b hb).2.2) h
    rw [Ex_add, Ex_const, Ex_add, Ex_add, Ex_mul, Ex_add, Ex_add, Ex_const]
    have g7 : √θ * Ex ρ (fun M : Finset V => ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2) ≤
        2 * √θ * K * (1 + Λ ^ 2 + Λ) + 2 * (dbl σ + 4 * D * trace (Hm σ)) := by
      have tr0 : 0 ≤ trace (Hm σ) := sum_nonneg fun v _ => Hm_nonneg σ v v
      have db0 : (0 : ℝ) ≤ dbl σ := Nat.cast_nonneg _
      have k1 := mul_le_mul_of_nonneg_left g1 (Real.sqrt_nonneg θ)
      have k2 : √θ * (2 * (dbl σ + 4 * D * trace (Hm σ))) ≤ 2 * (dbl σ + 4 * D * trace (Hm σ)) :=
        mul_le_of_le_one_left (by positivity) (Real.sqrt_le_one.mpr h1)
      linarith
    have g8 : (K * eB) ^ 2 / (2 * (K * eC)) = K * (eB ^ 2 / (2 * eC)) := by field_simp
    rw [g8]
    linarith
  -- the mean over the digraphs
  have hswap : Ex ρ (fun M : Finset V => ∑ σ : Perm (V × Fin (d + 1)), Real.log (Wh σ M h θ)) ≤
      ∑ σ : Perm (V × Fin (d + 1)), (Real.log (Fintype.card (V × Fin (d + 1)) + 1) +
        2 * √θ * K * (1 + Λ ^ 2 + Λ) +
        2 * (dbl σ + 4 * D * trace (Hm σ)) + K * eA + 4 * B * Co σ ρ r +
        2 * (ε * K + (4 * B ^ 2 * Co2 σ ρ r + 8 * B ^ 2 * K * Co σ ρ r) / (ε * K)) +
        K * (eB ^ 2 / (2 * eC))) := by
    refine (Ex_mono hρ.le hρ1 fun M =>
      log_Wh_avg M h h0 h1 hy0 hy1 (K * eB) (K * eC) (mul_pos K0 hpm)).trans ?_
    rw [Ex_sum]
    exact sum_le_sum fun σ _ => step2 σ
  have a1 := sum_dbl (V := V) (d := d) (by omega)
  have a2 := sum_trace (V := V) (d := d) (by omega)
  have a3 := sum_Sw (V := V) (d := d) hρ.le hρ1 r (by omega)
  set s := s₀ * D ^ (2 * r) with hs
  have a3 : ∑ σ : Perm (V × Fin (d + 1)), Sw σ ρ r ≤ s * Nf := by
    refine a3.trans (le_of_eq ?_)
    rw [hs, hs₀, mul_pow]; ring
  have sp : 0 ≤ s := by positivity
  have b1 : ∑ σ : Perm (V × Fin (d + 1)), Co σ ρ r ≤ 2 * ρ * c * s * Nf := by
    calc _ ≤ ∑ σ : Perm (V × Fin (d + 1)), 2 * ρ * c * Sw σ ρ r :=
          sum_le_sum fun σ _ => Co_le σ hρ.le hρ1 r hρΛ
      _ = 2 * ρ * c * ∑ σ : Perm (V × Fin (d + 1)), Sw σ ρ r := by rw [mul_sum]
      _ ≤ 2 * ρ * c * (s * Nf) := by gcongr
      _ = _ := by ring
  have b2 : ∑ σ : Perm (V × Fin (d + 1)), Co2 σ ρ r ≤ 4 * K * (c * s + c ^ 2) * Nf := by
    calc _ ≤ ∑ σ : Perm (V × Fin (d + 1)), (4 * n * ρ * c * Sw σ ρ r + 4 * n * ρ * c ^ 2 * 1) := by
          refine sum_le_sum fun σ _ => (Co2_le σ hρ.le hρ1 r hρΛ).trans (le_of_eq ?_)
          ring
      _ = 4 * n * ρ * c * ∑ σ : Perm (V × Fin (d + 1)), Sw σ ρ r + 4 * n * ρ * c ^ 2 * Nf := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, card1]
      _ ≤ 4 * n * ρ * c * (s * Nf) + 4 * n * ρ * c ^ 2 * Nf := by gcongr
      _ = _ := by rw [hK]; ring
  have total : ∑ σ : Perm (V × Fin (d + 1)), (Real.log (Fintype.card (V × Fin (d + 1)) + 1) +
        2 * √θ * K * (1 + Λ ^ 2 + Λ) +
        2 * (dbl σ + 4 * D * trace (Hm σ)) + K * eA + 4 * B * Co σ ρ r +
        2 * (ε * K + (4 * B ^ 2 * Co2 σ ρ r + 8 * B ^ 2 * K * Co σ ρ r) / (ε * K)) +
        K * (eB ^ 2 / (2 * eC))) =
      Nf * (Real.log (Fintype.card (V × Fin (d + 1)) + 1) + 2 * √θ * K * (1 + Λ ^ 2 + Λ) + K * eA +
        2 * (ε * K) + K * (eB ^ 2 / (2 * eC))) + 2 * ∑ σ : Perm (V × Fin (d + 1)), (dbl σ : ℝ) +
        8 * D * ∑ σ : Perm (V × Fin (d + 1)), trace (Hm σ) +
        4 * B * ∑ σ : Perm (V × Fin (d + 1)), Co σ ρ r +
        2 * ((4 * B ^ 2 * ∑ σ : Perm (V × Fin (d + 1)), Co2 σ ρ r +
          8 * B ^ 2 * K * ∑ σ : Perm (V × Fin (d + 1)), Co σ ρ r) / (ε * K)) := by
    rw [← card1, sum_mul]
    simp only [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    ring
  have b3 : ∑ σ : Perm (V × Fin (d + 1)), Co σ ρ r ≤ 2 * c * (s₀ * D ^ (2 * r)) * Nf := by
    have : 0 ≤ 2 * c * s * Nf := by positivity
    have : 2 * ρ * c * s * Nf ≤ 2 * c * s * Nf := by nlinarith
    exact b1.trans this
  have fin := collect (r := r) Nf0 D1 B0 c0 s0 hε K0 a1 a2 b3 b2
  refine (step1.trans (add_le_add le_rfl hswap)).trans ?_
  rw [total, Vb]
  have e : ∀ x₁ x₂ x₃ x₄ : ℝ, x₁ + x₂ + x₃ + x₄ = x₁ + (x₂ + x₃ + x₄) := fun _ _ _ _ => by ring
  calc _ = Nf * (2 * K * Real.log T) + Nf * (Real.log (Fintype.card (V × Fin (d + 1)) + 1) +
          2 * √θ * K * (1 + Λ ^ 2 + Λ) + K * eA + 2 * (ε * K) + K * (eB ^ 2 / (2 * eC))) +
        (2 * ∑ σ : Perm (V × Fin (d + 1)), (dbl σ : ℝ) +
        8 * D * ∑ σ : Perm (V × Fin (d + 1)), trace (Hm σ) +
        4 * B * ∑ σ : Perm (V × Fin (d + 1)), Co σ ρ r +
        2 * ((4 * B ^ 2 * ∑ σ : Perm (V × Fin (d + 1)), Co2 σ ρ r +
          8 * B ^ 2 * K * ∑ σ : Perm (V × Fin (d + 1)), Co σ ρ r) / (ε * K))) := by ring
    _ ≤ Nf * (2 * K * Real.log T) + Nf * (Real.log (Fintype.card (V × Fin (d + 1)) + 1) +
          2 * √θ * K * (1 + Λ ^ 2 + Λ) + K * eA + 2 * (ε * K) + K * (eB ^ 2 / (2 * eC))) +
        Nf * ((234 + 8 * B₀ * c * s₀ + 2 * (B₀ ^ 2 * (32 * c * s₀ + 16 * c ^ 2) / ε)) *
          D ^ (2 * r + 4)) := add_le_add le_rfl fin
    _ = _ := by ring

end CubeCount
