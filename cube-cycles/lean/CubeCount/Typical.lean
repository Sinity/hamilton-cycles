import CubeCount.Opposite
import CubeCount.Few

/-! # Typical covers -/

namespace CubeCount
open Finset Equiv Equiv.Perm Filter Topology

theorem log_ratio {x : ℝ} (hx : 2 < x) : (x - 2) * (Real.log x - Real.log (x - 2)) ≤ 2 - 2 / x := by
  have h0 : 0 < x - 2 := by linarith
  have hx0 : 0 < x := by linarith
  rw [← Real.log_div hx0.ne' h0.ne']
  have h1 : 0 ≤ Real.log (x / (x - 2)) :=
    Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have h2 := Real.self_le_sinh_iff.mpr h1
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
  refine (mul_le_mul_of_nonneg_left h2 h0.le).trans_eq ?_
  field_simp
  ring

section
variable {V : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {par : V → Bool} {D : ℕ}

theorem pms_lower (h : CubeLike Γ par D) (hD : 2 ≤ D) :
    Real.exp (Fintype.card V / 2 * (((D : ℝ) - 1) * Real.log (D - 1) - (D - 2) * Real.log D)) ≤
      (pms Γ par).card := by
  obtain ⟨h1, h2, h3, h4⟩ := card_sides (by omega : 0 < D) h.reg h.bip
  have h5 := schrijver (by omega : 0 < D) h3
    (fun a => univ.filter fun b : {v : V // par v = true} => Γ.Adj a b) h1 (by simpa using h2)
  refine le_trans (le_of_eq ?_) h5
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have h6 : (0 : ℝ) < D * (1 - 1 / D) ^ (D - 1) := by
    have : (0 : ℝ) < 1 - 1 / D := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  rw [← Real.exp_log (pow_pos h6 _), Real.log_pow, h4, Real.log_mul (by positivity)
    (by have := (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < D)).mp h6; exact this.ne'),
    Real.log_pow, show 1 - 1 / (D : ℝ) = (D - 1) / D by field_simp,
    Real.log_div (by linarith) (by linarith), Nat.cast_sub (by omega : 1 ≤ D)]
  congr 1
  push_cast
  ring

/-- **Lower bound for directed covers without 2-cycles.** -/
theorem covers₂_lower (h : CubeLike Γ par D) (hD : 4 ≤ D)
    (hq : ∃ (q : ℕ) (φ : V → Fin q → Bool), q ≤ 4 * (D - 1) ∧ Function.Injective φ ∧
      ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a)) :
    Real.exp (Fintype.card V * (Real.log D - 1) - Fintype.card V / (D * (D - 1))) ≤
      (covers₂ Γ).card := by
  have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hc : ((D - 1 : ℕ) : ℝ) = D - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have h1 := pms_lower h (by omega)
  have h2 : ∀ e ∈ pms Γ par, Real.exp (N / 2 *
      (((D : ℝ) - 2) * Real.log (D - 2) - (D - 3) * Real.log (D - 1))) ≤
      ((pms (rest Γ e) par).card : ℝ) := by
    intro e he
    have h3 := pms_lower (rest_cubeLike h hq he) (by omega)
    rw [hc] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [show (D : ℝ) - 1 - 1 = D - 2 by ring, show (D : ℝ) - 1 - 2 = D - 3 by ring]
  rw [card_covers₂ h.bip, Nat.cast_sum]
  refine le_trans ?_ (card_nsmul_le_sum _ _ _ h2)
  rw [nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  have h3 := log_ratio (x := (D : ℝ)) (by linarith)
  have h4 : Real.log D - 1 / (D - 1) ≤ Real.log (D - 1) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D / (D - 1) by
      exact div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith)] at h
    have e : (D : ℝ) / (D - 1) - 1 = 1 / (D - 1) := by
      have : (D : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have h5 : 2 * (Real.log D - 1) - 2 / (D * (D - 1)) ≤
      ((D : ℝ) - 1) * Real.log (D - 1) - (D - 2) * Real.log D +
        ((D - 2) * Real.log (D - 2) - (D - 3) * Real.log (D - 1)) := by
    have e : 2 / ((D : ℝ) * (D - 1)) = 2 * (1 / (D - 1)) - 2 / D := by
      have : (D : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e]; nlinarith
  have hN0 : 0 ≤ N / 2 := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 hN0)
  rw [← hN]
  field_simp

end

/-- The number of ordered pairs of opposite edges. -/
def oppA {p : ℕ} (σ : Perm (Fin p → Bool)) : ℕ :=
  #{x : (Fin p → Bool) × (Fin p → Bool) | arc (cube p) odd σ x.1 x.2 ∧ arc (cube p) odd σ x.2 x.1}

theorem oppA_le {p : ℕ} {σ : Perm (Fin p → Bool)} (h : ∀ v, (cube p).Adj v (σ v)) :
    (oppA σ : ℝ) ≤ opp (cube p).Adj univ σ + (par₂ σ).card := by
  rw [oppA]; exact_mod_cast arcs_le h

theorem covers₂_cube_lower {p : ℕ} (hp : 4 ≤ p) :
    Real.exp (2 ^ p * (Real.log p - 1) - 2 ^ p / (p * (p - 1))) ≤ (covers₂ (cube p)).card := by
  have h := covers₂_lower (cube_cubeLike p) hp
    ⟨p, id, by omega, Function.injective_id, fun a b h => cube_adj.mp h⟩
  rw [card_cube] at h
  push_cast at h
  exact h

/-- Logarithms are small. -/
theorem eventually_log (C : ℝ) (k : ℕ) : ∀ᶠ p : ℕ in atTop,
    C * Real.log p ^ k ≤ ⌊(p : ℝ) ^ (1 / 20 : ℝ)⌋₊ := by
  have h1 : (fun x : ℝ => Real.log x ^ k) =o[atTop] fun x : ℝ => x ^ (1 / 20 : ℝ) := by
    have := isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 / 20 by norm_num)
    simpa using this
  have h2 := (h1.comp_tendsto tendsto_natCast_atTop_atTop).def
    (show (0 : ℝ) < 1 / (2 * (|C| + 1)) by positivity)
  have h3 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
  filter_upwards [h2, h3, eventually_ge_atTop 1] with p h2 h3 h4
  simp only [Function.comp_apply] at h2 h3
  have h5 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
  have h6 := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 20 : ℝ))
  set y := (p : ℝ) ^ (1 / 20 : ℝ)
  have h7 : C * Real.log p ^ k ≤ y / 2 := by
    calc C * Real.log p ^ k ≤ (|C| + 1) * Real.log p ^ k := by
          gcongr; linarith [le_abs_self C]
      _ ≤ (|C| + 1) * (1 / (2 * (|C| + 1)) * y) := by gcongr
      _ = _ := by field_simp
  linarith

theorem sq_le_two_pow {p : ℕ} (hp : 4 ≤ p) : p ^ 2 ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih => rw [pow_succ 2 p]; nlinarith

theorem eventually_log_ge (C : ℝ) : ∀ᶠ p : ℕ in atTop, C ≤ Real.log p :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

theorem eventually_log_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ in atTop, Real.log p ≤ ε * p := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def hε
  filter_upwards [h] with p h
  simp only [Function.comp_apply, id] at h
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg p), Real.norm_of_nonneg (by positivity)] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **Most covers have few cycles and few opposite pairs.** -/
theorem typical {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∀ᶠ p : ℕ in atTop,
    Real.exp (2 ^ p * (Real.log p - 1) - 2 ^ p / p * η) ≤
      #{σ ∈ covers₂ (cube p) | (σ.cycleFactorsFinset.card : ℝ) ≤
        4 * 2 ^ p / (p * ⌊(p : ℝ) ^ (1 / 20 : ℝ)⌋₊) ∧ (oppA σ : ℝ) ≤ η * (p * 2 ^ p)} := by
  filter_upwards [eventually_log_ge (40 / η + 10), eventually_log_le (show 0 < η / 100 by positivity),
    eventually_large, eventually_log 1600 0, eventually_ge_atTop 4] with p l1 l2 lg l3 hp4
  classical
  have fc := few_cycles lg (Λ := ⌊(p : ℝ) ^ (1 / 20 : ℝ)⌋₊)
    (by rw [pow_zero, mul_one] at l3; exact_mod_cast l3) (Nat.floor_le lg.1.le)
  obtain ⟨y0, y20, y40, ly, _⟩ := lg
  have fl := Nat.floor_le y0.le
  set y := (p : ℝ) ^ (1 / 20 : ℝ) with hy
  set Λ := ⌊y⌋₊ with hΛ
  rw [pow_zero, mul_one] at l3
  set l := Real.log (p : ℝ) with hl
  have hp : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hp0 : (0 : ℝ) < p := by linarith
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hη40 : 40 ≤ 40 / η := by rw [le_div_iff₀ hη]; linarith
  have hl50 : 50 ≤ l := by linarith
  have hbig : 5000 ≤ η * p := by linarith
  have hyp : y * y ≤ p := by
    have h2 : (1 : ℝ) ≤ y := by
      have : (1 : ℝ) ≤ 2 ^ 40 := by norm_num
      linarith
    calc y * y = y ^ 2 := by ring
      _ ≤ y ^ 20 := pow_le_pow_right₀ h2 (by norm_num)
      _ = p := y20
  have hΛp : 1600 * (Λ : ℝ) ≤ p := by
    calc 1600 * (Λ : ℝ) ≤ y * y := by gcongr; linarith
      _ ≤ p := hyp
  set n : ℝ := (2 : ℝ) ^ p with hn
  have hn0 : 0 < n := by positivity
  have hnp : (p : ℝ) ^ 2 ≤ n := by rw [hn]; exact_mod_cast sq_le_two_pow hp4
  set K : ℝ := n / p with hK
  have hK0 : 0 < K := by positivity
  have hKp : (p : ℝ) ≤ K := by rw [hK, le_div_iff₀ hp0]; linarith
  have hnK : n = K * p := by rw [hK]; field_simp
  set E := n * (l - 1) with hE
  -- the three exceptional sets
  set Q := K * (l / (2 * Λ)) with hQ
  have b1 : (#{σ ∈ covers₂ (cube p) | (4 : ℝ) * 2 ^ p / (p * Λ) < σ.cycleFactorsFinset.card} : ℝ) ≤
      Real.exp (E - Q) := by
    refine fc.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
    rw [hE, hQ, hK]; field_simp
  have hQle : Q ≤ K * l := by
    refine mul_le_mul_of_nonneg_left (div_le_self (by linarith) (by linarith)) hK0.le
  have G1 := G_le (d := p) (by omega)
  rw [← hl] at G1
  have hl2 : Real.log ((p : ℝ) + 2) ≤ l + 1 := by
    have h1 : Real.log ((p : ℝ) + 2) ≤ Real.log (p * Real.exp 1) := by
      refine Real.log_le_log (by linarith) ?_
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    rwa [Real.log_mul hp0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  have b2 : (#{σ : Perm (Fin p → Bool) | (∀ v, (cube p).Adj v (σ v)) ∧
      η / 2 * (p * n) ≤ opp (cube p).Adj univ σ} : ℝ) ≤ Real.exp (E - Q) := by
    refine (opp_rare (by omega) _).trans (Real.exp_le_exp.mpr ?_)
    have h1 := g_le p (by omega)
    have h2 : g p ≤ l - 1 + (1 + l) / p + 2 * (l + 1) / p := by
      refine h1.trans (add_le_add G1 ?_); gcongr
    have h3 : n * g p ≤ E + K * (3 * l + 3) := by
      calc n * g p ≤ n * (l - 1 + (1 + l) / p + 2 * (l + 1) / p) := by gcongr
        _ = _ := by rw [hE, hK]; field_simp; ring
    have h4 : η / 2 * (p * n) / (2 * p) = K * (η * p / 4) := by rw [hnK]; field_simp; ring
    rw [h4]
    have h5 : K * (3 * l + 3) + K * l ≤ K * (η * p / 4) := by
      rw [← mul_add]; gcongr; linarith
    linarith
  have b3 : (#{σ : Perm (Fin p → Bool) | (∀ v, (cube p).Adj v (σ v)) ∧
      η / 6 * ((2 * p + 1 : ℕ) * 2 ^ p) ≤ ((par₂ σ).card : ℝ)} : ℝ) ≤ Real.exp (E - Q) := by
    refine (par₂_rare (by omega) _).trans ?_
    have e1 : ((2 * p + 1 : ℕ) : ℝ) ≤ Real.exp (l + 2) := by
      rw [Real.exp_add, Real.exp_log hp0]
      have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      push_cast
      nlinarith
    have e2 : (p : ℝ) ^ ((2 : ℝ) ^ p / p) = Real.exp (K * l) := by
      rw [Real.rpow_def_of_pos hp0, mul_comm]
    have e3 : (2 : ℝ) ^ 2 ^ p ≤ Real.exp n := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ 2 ^ p ≤ Real.exp 1 ^ 2 ^ p := pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp n := by rw [← Real.exp_natCast_mul]; push_cast; rw [mul_one]
    rw [e2]
    calc _ ≤ Real.exp (l + 2) * (Real.exp (K * l) * (Real.exp n *
          Real.exp ((1 - η / 6) * n * (l - 1 + (1 + l) / p)))) := by
          have : (0 : ℝ) ≤ (1 - η / 6) * n := mul_nonneg (by linarith) hn0.le
          gcongr
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have h1 : (1 - η / 6) * n * (l - 1 + (1 + l) / p) ≤ E - η / 6 * n * (l - 1) + K * (1 + l) := by
            have h2 : (1 - η / 6) * n * ((1 + l) / p) ≤ K * (1 + l) := by
              calc (1 - η / 6) * n * ((1 + l) / p) ≤ 1 * n * ((1 + l) / p) := by
                    gcongr; linarith
                _ = _ := by rw [hK]; field_simp
            rw [hE]; linarith
          have h3 : l + 2 ≤ K := by nlinarith
          have h4 : 6 * n ≤ η / 6 * n * (l - 1) := by
            have h5 : 36 / η ≤ l - 1 := by
              have : 36 / η ≤ 40 / η := by gcongr; norm_num
              linarith
            calc 6 * n = η / 6 * n * (36 / η) := by field_simp; ring
              _ ≤ _ := by gcongr
          have h6 : K * (3 * l + 3) ≤ n := by
            rw [hnK]; gcongr; nlinarith
          linarith
  -- the union
  set T := covers₂ (cube p) with hT
  set 𝒢 := {σ ∈ T | (σ.cycleFactorsFinset.card : ℝ) ≤ 4 * n / (p * Λ) ∧ (oppA σ : ℝ) ≤ η * (p * n)}
    with h𝒢
  have sub : T ⊆ 𝒢 ∪ ((univ.filter fun σ => σ ∈ T ∧ (4 : ℝ) * 2 ^ p / (p * Λ) < σ.cycleFactorsFinset.card) ∪
      ((univ.filter fun σ : Perm (Fin p → Bool) => (∀ v, (cube p).Adj v (σ v)) ∧
        η / 2 * (p * n) ≤ opp (cube p).Adj univ σ) ∪
      univ.filter fun σ : Perm (Fin p → Bool) => (∀ v, (cube p).Adj v (σ v)) ∧
        η / 6 * ((2 * p + 1 : ℕ) * 2 ^ p) ≤ ((par₂ σ).card : ℝ))) := by
    intro σ hσ
    have adj : ∀ v, (cube p).Adj v (σ v) := fun v => (mem_covers₂.mp hσ v).1
    by_cases h1 : (4 : ℝ) * 2 ^ p / (p * Λ) < σ.cycleFactorsFinset.card
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hσ, h1⟩))
    by_cases h2 : η / 2 * (p * n) ≤ opp (cube p).Adj univ σ
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _, adj, h2⟩)))
    by_cases h3 : η / 6 * ((2 * p + 1 : ℕ) * 2 ^ p) ≤ ((par₂ σ).card : ℝ)
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_filter.mpr ⟨mem_univ _, adj, h3⟩)))
    refine mem_union_left _ (mem_filter.mpr ⟨hσ, not_lt.mp h1, ?_⟩)
    have h4 := oppA_le adj
    push Not at h2 h3
    have h5 : η / 6 * ((2 * p + 1 : ℕ) * 2 ^ p) ≤ η / 2 * (p * n) := by
      push_cast
      have : η / 6 * n * (2 * p + 1) ≤ η / 6 * n * (3 * p) := by gcongr; linarith
      calc η / 6 * ((2 * (p : ℝ) + 1) * 2 ^ p) = η / 6 * n * (2 * p + 1) := by rw [hn]; ring
        _ ≤ _ := this
        _ = _ := by ring
    linarith
  have c1 := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  have c1' := (Nat.cast_le (α := ℝ)).mpr c1
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at c1'
  have b1' : ((univ.filter fun σ => σ ∈ T ∧
      (4 : ℝ) * 2 ^ p / (p * Λ) < σ.cycleFactorsFinset.card).card : ℝ) ≤ Real.exp (E - Q) := by
    refine le_trans (le_of_eq ?_) b1
    congr 2
    ext σ; simp
  have low := covers₂_cube_lower hp4
  rw [← hT, ← hl, ← hn, ← hE] at low
  have low' : Real.exp (E - K * (1 / (p - 1))) ≤ (T.card : ℝ) := by
    refine le_trans (le_of_eq ?_) low
    congr 2
    rw [hK]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have s1 : 1 / ((p : ℝ) - 1) ≤ 1 / (2 * Λ) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith
  -- comparison
  have k1 : 6 * Real.exp (E - Q) ≤ Real.exp (E - K * (1 / (p - 1))) := by
    have h1 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
    calc 6 * Real.exp (E - Q) ≤ Real.exp 5 * Real.exp (E - Q) := by gcongr
      _ ≤ _ := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have h2 : K * (1 / (p - 1)) ≤ K * (1 / (2 * Λ)) := by gcongr
          have h3 : 5 ≤ K * (1 / (2 * Λ)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
          have h4 : Q = l * (K * (1 / (2 * Λ))) := by rw [hQ]; ring
          have h5 : 50 * (K * (1 / (2 * Λ))) ≤ l * (K * (1 / (2 * Λ))) := by gcongr
          linarith
  have k2 : 2 * Real.exp (E - K * η) ≤ Real.exp (E - K * (1 / (p - 1))) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.exp (E - K * η) ≤ Real.exp 1 * Real.exp (E - K * η) := by gcongr
      _ ≤ _ := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have h2 : 1 / ((p : ℝ) - 1) ≤ η / 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have h3 : K * (1 / (p - 1)) ≤ K * (η / 2) := by gcongr
          have h4 : (p : ℝ) * η ≤ K * η := by gcongr
          linarith
  linarith

end CubeCount
