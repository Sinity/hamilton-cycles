import CubeCount.CoverSide
import CubeCount.RandomSide

/-! # The mean of the logarithm of the number of rematchings

`theta_mean`: for a digraph `s` with few short closed walks and a random set `M`, the mean of the logarithm
of the number of permutations of `M` along arcs is at most the value `Vb` of the random digraph, times the
mean size of `M`, up to error terms. -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

theorem theta_mean {Λ θ y₀ ε : ℝ} (h : ℕ) (hΛ : 0 ≤ Λ) (h0 : 0 < θ) (h1 : θ ≤ 1) (hy0 : 0 < y₀)
    (hy1 : y₀ < 1) (hε : 0 < ε) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ) (ρ : ℝ) (a r : ℕ) (T t₀ κ : ℝ),
      0 < ρ → ρ ≤ 1 → 2 * (d + 1) * ρ ≤ Λ → 0 < t₀ → t₀ ≤ T → (T ^ 2)⁻¹ = θ ^ (2 * h + 1) →
      κ = T ^ 2 * (a + 1 : ℕ) / (1 + T ^ 2 * (a + 1 : ℕ)) →
      4 * (h + 2) + 4 ≤ Fintype.card (V × Fin (d + 1)) →
      4 * (r + 2) + 4 ≤ Fintype.card (V × Fin (d + 1)) → 0 < Eb (d + 1) (ρ * oh d ρ h) pm →
      ∀ (A : V → V → Prop) [∀ v w, Decidable (A v w)] (s : Perm (V × Fin (d + 1))),
      (∀ v u, A v u → ∃ i, (s (v, i)).1 = u) → trace (Hm s) = 0 →
      Ex ρ (fun M => Real.log (Theta A M).card) ≤ Fintype.card V * ρ *
          (Vb (d + 1) (ρ * oh d ρ h) y₀ + 2 * √θ * (1 + Λ ^ 2 + Λ) + 2 * ε) +
          C * (d + 1) ^ k + Real.log (Fintype.card (V × Fin (d + 1)) + 1) +
        2 * (a + 1) * t₀ ^ 2 * (Fintype.card V * ρ) +
        T / t₀ * (4 * κ ^ r * Real.log (1 + T ^ 2 * (a + 1)) * (Fintype.card V * ρ) +
          10 * (Co s ρ (r + 2) + 2 * ρ * (((r + 2 : ℕ) + 1) * (1 + Λ) ^ (r + 2)) *
            (((r + 2 : ℕ) + 1) ^ 2 * (9 * (d + 1)) ^ (2 * (r + 2))))) +
        2 * T ^ 2 / (a + 1) * (2 * (Fintype.card V * ρ) * (1 + Λ ^ 2 + Λ) + 2 * (ρ ^ 2 * dbl s)) := by
  classical
  obtain ⟨C, k, hC, hR⟩ := random_side h hΛ h0 h1 hy0 hy1 hε
  refine ⟨C, k, hC, ?_⟩
  intro V _ _ _ d ρ a r T t₀ κ hρ hρ1 hρΛ ht0 ht0T hTθ hκ hN hN' hpm A _ s hs htr
  have hT : 0 < T := ht0.trans_le ht0T
  have R := hR V d ρ a T hρ hρ1 hρΛ hT hTθ hN hpm
  set Nf := ((Fintype.card (V × Fin (d + 1))).factorial : ℝ) with hNf
  have Nf0 : 0 < Nf := by rw [hNf]; exact_mod_cast Nat.factorial_pos _
  set K := Fintype.card V * ρ with hK
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have K0 : 0 < K := mul_pos n0 hρ
  have card1 : ∑ _σ : Perm (V × Fin (d + 1)), (1 : ℝ) = Nf := by
    rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one]
  -- the squared degrees
  have degs : Ex ρ (fun M : Finset V => ∑ v ∈ M, (1 + ((Pt s M v).card : ℝ)) ^ 2) ≤
      2 * K * (1 + Λ ^ 2 + Λ) + 2 * (ρ ^ 2 * dbl s) := by
    have g2 : Ex ρ (fun M : Finset V => ∑ v ∈ M, (1 + ((Pt s M v).card : ℝ)) ^ 2) ≤
        Ex ρ (fun M : Finset V => 2 * (M.card : ℝ) + 2 * ∑ v ∈ M, ((Pt s M v).card : ℝ) ^ 2) := by
      refine Ex_mono hρ.le hρ1 fun M => ?_
      have : (2 * (M.card : ℝ) + 2 * ∑ v ∈ M, ((Pt s M v).card : ℝ) ^ 2) =
          ∑ v ∈ M, (2 + 2 * ((Pt s M v).card : ℝ) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
      rw [this]
      exact sum_le_sum fun v _ => by nlinarith [sq_nonneg (1 - ((Pt s M v).card : ℝ))]
    refine g2.trans ?_
    rw [Ex_add, Ex_mul, Ex_mul, Ex_card, ← hK]
    have g3 := deg_sq s hρ.le hρ1
    rw [htr, mul_zero, mul_zero, add_zero, ← hK] at g3
    have k1 : (2 * ((d : ℝ) + 1) * ρ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by positivity) hρΛ 2
    have k3 : ρ ^ 2 * (Fintype.card V * (2 * ((d : ℝ) + 1)) + dbl s) =
        K * (2 * (d + 1) * ρ) + ρ ^ 2 * dbl s := by rw [hK]; ring
    have k5 := mul_le_mul_of_nonneg_left hρΛ K0.le
    have k7 := mul_le_mul_of_nonneg_left k1 K0.le
    rw [k3] at g3
    linarith
  -- pruning
  have prune : ∀ M : Finset V, 2 * ∑ v ∈ M with a < (Pt s M v).card,
      Real.log (1 + T ^ 2 * ((Pt s M v).card + 1)) ≤
      2 * T ^ 2 / (a + 1) * ∑ v ∈ M, (1 + ((Pt s M v).card : ℝ)) ^ 2 := by
    intro M
    rw [sum_filter, mul_sum, mul_sum]
    refine sum_le_sum fun v _ => ?_
    split_ifs with hlt
    · have h2 : (a : ℝ) + 1 ≤ 1 + (Pt s M v).card := by
        have : ((a + 1 : ℕ) : ℝ) ≤ (Pt s M v).card := by exact_mod_cast hlt
        push_cast at this; linarith
      have h3 := Real.log_le_sub_one_of_pos (by positivity :
        0 < 1 + T ^ 2 * (((Pt s M v).card : ℝ) + 1))
      have h4 : ((Pt s M v).card : ℝ) + 1 ≤ (1 + ((Pt s M v).card : ℝ)) ^ 2 / (a + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ (Pt s M v).card := Nat.cast_nonneg _
        nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ T ^ 2)
      calc _ ≤ 2 * (T ^ 2 * ((1 + ((Pt s M v).card : ℝ)) ^ 2 / (a + 1))) := by linarith
        _ = _ := by ring
    · simp; positivity
  -- from permutations to the pruned graph
  have step1 : Ex ρ (fun M => Real.log (Theta A M).card) ≤ LZ s ρ a T - 2 * K * Real.log T +
      2 * T ^ 2 / (a + 1) * (2 * K * (1 + Λ ^ 2 + Λ) + 2 * (ρ ^ 2 * dbl s)) := by
    have e1 : ∀ M : Finset V, Real.log (Theta A M).card ≤
        Real.log (Z (Bg s (lowS s a M)) T ∅) + ((-(2 * Real.log T)) * (M.card : ℝ) +
          2 * T ^ 2 / (a + 1) * ∑ v ∈ M, (1 + ((Pt s M v).card : ℝ)) ^ 2) := by
      intro M
      have h2 := Theta_le_Z A s hs M hT
      have c0 : (0 : ℝ) < (Theta A M).card := by
        exact_mod_cast card_pos.mpr ⟨1, mem_Theta.mpr fun v hv => absurd rfl hv⟩
      have h3 := Real.log_le_log (mul_pos c0 (pow_pos hT _)) h2
      rw [Real.log_mul c0.ne' (pow_pos hT _).ne', Real.log_pow] at h3
      have h4 := log_Z_prune s M a hT
      have h5 := prune M
      push_cast at h3
      linarith
    refine (Ex_mono hρ.le hρ1 e1).trans ?_
    rw [Ex_add, Ex_add, Ex_mul, Ex_mul, Ex_card, ← hK]
    have := mul_le_mul_of_nonneg_left degs (by positivity : 0 ≤ 2 * T ^ 2 / ((a : ℝ) + 1))
    rw [LZ]
    linarith
  -- comparison with all digraphs
  have cmp : ∀ σ : Perm (V × Fin (d + 1)), LZ s ρ a T ≤ LZ σ ρ a T +
      ((2 * (a + 1) * t₀ ^ 2 * K + T / t₀ * (4 * κ ^ r * Real.log (1 + T ^ 2 * (a + 1)) * K +
        10 * Co s ρ (r + 2))) * 1 + T / t₀ * 10 * Co σ ρ (r + 2)) := by
    intro σ
    have := compare_LZ s σ hρ.le hρ1 a r ht0 ht0T hκ
    refine this.trans (le_of_eq ?_)
    rw [← hK]; ring
  have co : ∑ σ : Perm (V × Fin (d + 1)), Co σ ρ (r + 2) ≤
      2 * ρ * (((r + 2 : ℕ) + 1) * (1 + Λ) ^ (r + 2)) *
        ((((r + 2 : ℕ) : ℝ) + 1) ^ 2 * (9 * (d + 1)) ^ (2 * (r + 2))) * Nf := by
    have h2 := sum_Sw (V := V) (d := d) hρ.le hρ1 (r + 2) hN'
    calc _ ≤ ∑ σ : Perm (V × Fin (d + 1)),
          2 * ρ * (((r + 2 : ℕ) + 1) * (1 + Λ) ^ (r + 2)) * Sw σ ρ (r + 2) :=
          sum_le_sum fun σ _ => Co_le σ hρ.le hρ1 (r + 2) hρΛ
      _ = 2 * ρ * (((r + 2 : ℕ) + 1) * (1 + Λ) ^ (r + 2)) *
          ∑ σ : Perm (V × Fin (d + 1)), Sw σ ρ (r + 2) := by rw [mul_sum]
      _ ≤ 2 * ρ * (((r + 2 : ℕ) + 1) * (1 + Λ) ^ (r + 2)) *
          ((((r + 2 : ℕ) : ℝ) + 1) ^ 2 * (9 * (d + 1)) ^ (2 * (r + 2)) * Nf) := by gcongr
      _ = _ := by ring
  set c₁ := 2 * ρ * ((((r + 2 : ℕ) : ℝ) + 1) * (1 + Λ) ^ (r + 2)) *
        ((((r + 2 : ℕ) : ℝ) + 1) ^ 2 * (9 * ((d : ℝ) + 1)) ^ (2 * (r + 2))) with hc₁
  set x₁ := 2 * (a + 1) * t₀ ^ 2 * K + T / t₀ * (4 * κ ^ r * Real.log (1 + T ^ 2 * (a + 1)) * K +
        10 * Co s ρ (r + 2)) with hx₁
  have sumcmp : Nf * LZ s ρ a T ≤ Nf * (2 * K * Real.log T + K *
          (Vb (d + 1) (ρ * oh d ρ h) y₀ + 2 * √θ * (1 + Λ ^ 2 + Λ) + 2 * ε) +
          C * (d + 1) ^ k + Real.log (Fintype.card (V × Fin (d + 1)) + 1) + (x₁ + T / t₀ * 10 * c₁)) := by
    have h2 : ∑ σ : Perm (V × Fin (d + 1)), 1 * LZ s ρ a T ≤ ∑ σ : Perm (V × Fin (d + 1)),
        (LZ σ ρ a T + (x₁ * 1 + T / t₀ * 10 * Co σ ρ (r + 2))) :=
      sum_le_sum fun σ _ => by rw [one_mul]; exact cmp σ
    rw [← sum_mul, card1, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, card1] at h2
    have h3 := mul_le_mul_of_nonneg_left co (by positivity : 0 ≤ T / t₀ * 10)
    calc _ ≤ _ := h2
      _ ≤ Nf * (2 * K * Real.log T + K *
          (Vb (d + 1) (ρ * oh d ρ h) y₀ + 2 * √θ * (1 + Λ ^ 2 + Λ) + 2 * ε) +
          C * (d + 1) ^ k + Real.log (Fintype.card (V × Fin (d + 1)) + 1)) +
          (x₁ * Nf + T / t₀ * 10 * (c₁ * Nf)) := add_le_add R (add_le_add le_rfl h3)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left sumcmp Nf0
  have e : T / t₀ * (4 * κ ^ r * Real.log (1 + T ^ 2 * (a + 1)) * K + 10 * (Co s ρ (r + 2) + c₁)) =
      T / t₀ * (4 * κ ^ r * Real.log (1 + T ^ 2 * (a + 1)) * K + 10 * Co s ρ (r + 2)) +
        T / t₀ * 10 * c₁ := by ring
  rw [e]
  rw [hx₁] at h2
  linarith

end CubeCount
