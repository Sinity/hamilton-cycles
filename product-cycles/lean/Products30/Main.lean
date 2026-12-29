import Products30.Upper
import Products30.Lower

/-!
# Theorem 1.1 (`MainBounds` and `MainAsymptotics`)
-/

namespace ProductCycles
open Finset SimpleGraph Equiv
open scoped Classical

/-- Grouping factors of a Cartesian product along a sigma type. -/
def boxPiSigma {I : Type*} {J : I → Type*} {V : (Σ i, J i) → Type*}
    (G : ∀ p, SimpleGraph (V p)) :
    boxPi G ≃g boxPi (fun i => boxPi (fun j => G ⟨i, j⟩)) where
  toEquiv := Equiv.piCurry (fun i j => V ⟨i, j⟩)
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨i, ⟨j, h1, h2⟩, h3⟩
      refine ⟨⟨i, j⟩, h1, fun p hp => ?_⟩
      rcases p with ⟨i', j'⟩
      by_cases hi : i' = i
      · subst hi
        have hj : j' ≠ j := fun h => hp (by rw [h])
        exact h2 j' hj
      · exact congrFun (h3 i' hi) j'
    · rintro ⟨⟨i, j⟩, h1, h2⟩
      refine ⟨i, ⟨j, h1, fun j' hj' => h2 ⟨i, j'⟩ (by simp [hj'])⟩, fun i' hi' => ?_⟩
      funext j'
      exact h2 ⟨i', j'⟩ (by simp [hi'])

private lemma two_pow_eight_h_sq_le {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    2 ^ (8 * (h m) ^ 2) ≤ m := by
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  have h8 : (8 * (h m : ℝ) ^ 2) ≤ Real.logb 2 m := eight_h_sq_le_logb hm
  have hpow : ((2 ^ (8 * (h m) ^ 2) : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ (8 * (h m) ^ 2) = (2 : ℝ) ^ ((8 * (h m) ^ 2 : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 _).symm
    rw [h2, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hm_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  exact_mod_cast hpow

private lemma four_mul_le_two_pow : ∀ k : ℕ, 4 ≤ k → 4 * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h4 : k = 3
    · subst h4; norm_num
    · have hk4 : 4 ≤ k := by omega
      have h1 := ih hk4
      rw [pow_succ]; omega

private lemma a_pos {m : ℕ} (hm : 3 ≤ m) : 0 < a m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have q0 : 0 < 1 - 2 / (m : ℝ) := by
    have : (2 : ℝ) / m < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have q1 : 1 - 2 / (m : ℝ) < 1 := by
    have : (0 : ℝ) < 2 / m := by positivity
    linarith
  unfold a
  rw [neg_pos]
  exact Real.log_neg q0 q1

private lemma two_div_le_a {m : ℕ} (hm : 3 ≤ m) : (2 : ℝ) / m ≤ a m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have q0 : 0 < 1 - 2 / (m : ℝ) := by
    have : (2 : ℝ) / m < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have h1 : Real.log (1 - 2 / (m : ℝ)) ≤ -(2 / (m : ℝ)) := by
    have := Real.log_le_sub_one_of_pos q0
    linarith
  unfold a
  linarith

private lemma a_le_two_div_sub {m : ℕ} (hm : 3 ≤ m) : a m ≤ 2 / ((m : ℝ) - 2) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have q0 : 0 < 1 - 2 / (m : ℝ) := by
    have : (2 : ℝ) / m < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hne1 : (m : ℝ) ≠ 0 := by linarith
  have hne2 : (m : ℝ) - 2 ≠ 0 := by linarith
  have hinv : (1 - 2 / (m : ℝ))⁻¹ = 1 + 2 / ((m : ℝ) - 2) := by
    field_simp; ring
  unfold a
  rw [← Real.log_inv, hinv]
  have h1 : 0 < 1 + 2 / ((m : ℝ) - 2) := add_pos zero_lt_one (div_pos (by norm_num) (by linarith))
  have := Real.log_le_sub_one_of_pos h1
  linarith

set_option maxHeartbeats 600000 in
/-- The upper bound of Theorem 1.1: `4 + r + s` factors force a Hamilton cycle for `m ≥ 2^128`. -/
theorem hamilton_upper {m : ℕ} (hm : 2 ^ 128 ≤ m) :
    Forces HasHamiltonCycle m
      (4 + ⌈(Real.log (4 * m - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m⌉₊ +
        ⌈(m : ℝ) / (n m - 5)⌉₊) := by
  intro d hd V _ _ G hG hA
  obtain ⟨i₀, hA⟩ := hA
  have hm5 : 5 ≤ m := le_trans (by norm_num) hm
  have hm' : (1000 : ℝ) ≤ m := le_trans (by norm_num) (by exact_mod_cast hm : (2 ^ 128 : ℝ) ≤ m)
  have hh4 : 4 ≤ h m := h_ge_four hm
  have hn16 : 16 ≤ n m := n_ge_sixteen hm
  have hh4' : (4 : ℝ) ≤ h m := by exact_mod_cast hh4
  have hn16' : (16 : ℝ) ≤ n m := by exact_mod_cast hn16
  have ha_pos : 0 < a m := a_pos (by omega)
  have hq0 : 0 < 1 - 2 / (m : ℝ) := by
    have : (2 : ℝ) / m < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hq1 : 1 - 2 / (m : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 2 / m := by positivity
    linarith
  set r := ⌈(Real.log (4 * m - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m⌉₊ with hr_def
  set s := ⌈(m : ℝ) / (n m - 5)⌉₊ with hs_def
  set t := d - (4 + r + s) with ht_def
  have hcard_split : 1 + (r + (s + (3 + t))) = d := by omega
  -- Split Fin d into 1 + r + s + 3 + t
  obtain ⟨e, he0⟩ := exists_front (β := Fin r ⊕ (Fin s ⊕ (Fin 3 ⊕ Fin t))) i₀ (by
    simp; omega)
  -- Index helpers
  let idxF : Fin d := e (.inl 0)
  let idxR : Fin r → Fin d := fun j => e (.inr (.inl j))
  let idxS : Fin s → Fin d := fun j => e (.inr (.inr (.inl j)))
  let idx3 : Fin 3 → Fin d := fun j => e (.inr (.inr (.inr (.inl j))))
  let idxT : Fin t → Fin d := fun j => e (.inr (.inr (.inr (.inr j))))
  -- Partition Fin r into 2 * h m balanced groups indexed by Fin (h m) ⊕ Fin (h m)
  let twoh := 2 * h m
  have h2h_pos : 0 < twoh := by omega
  let e2h : (Fin (h m) ⊕ Fin (h m)) ≃ Fin twoh :=
    Fintype.equivOfCardEq (by simp [twoh]; ring)
  let gsz : (Fin (h m) ⊕ Fin (h m)) → ℕ := fun i =>
    r / twoh + if (e2h i).1 < r % twoh then 1 else 0
  have hsum_gsz : ∑ i : Fin (h m) ⊕ Fin (h m), gsz i = r := by
    have h1 : ∑ i : Fin (h m) ⊕ Fin (h m), gsz i =
        ∑ k : Fin twoh, (r / twoh + if k.1 < r % twoh then 1 else 0) := by
      rw [← Equiv.sum_comp e2h.symm]
      refine sum_congr rfl fun k _ => by simp [gsz]
    rw [h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : ∑ k : Fin twoh, (if k.1 < r % twoh then 1 else 0) = r % twoh := by
      have hlt : r % twoh ≤ twoh := (Nat.mod_lt r h2h_pos).le
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < r % twoh then 1 else 0)]
      set rem := r % twoh
      have hsplit : twoh = rem + (twoh - rem) := by omega
      rw [hsplit, Finset.sum_range_add]
      have s1 : ∑ x ∈ Finset.range rem, (if x < rem then 1 else 0) = rem := by
        rw [Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_range.1 hx)]
        simp
      have s2 : ∑ x ∈ Finset.range (twoh - rem), (if rem + x < rem then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)
      rw [s1, s2, add_zero]
    rw [h2]
    exact Nat.div_add_mod r twoh
  let eR : (Σ i : Fin (h m) ⊕ Fin (h m), Fin (gsz i)) ≃ Fin r :=
    Fintype.equivOfCardEq (by simp [hsum_gsz])
  -- Define the grouped graphs (original and spanning-tree versions)
  choose Tr hTrG hTr using fun i => (hG i).1.exists_isTree_le
  let VG : (Fin (h m) ⊕ Fin (h m)) → Type := fun i => ∀ j : Fin (gsz i), V (idxR (eR ⟨i, j⟩))
  let HG : ∀ i, SimpleGraph (VG i) := fun i => boxPi (fun j => G (idxR (eR ⟨i, j⟩)))
  let HT : ∀ i, SimpleGraph (VG i) := fun i => boxPi (fun j => Tr (idxR (eR ⟨i, j⟩)))
  have hHT_le_HG : ∀ i, HT i ≤ HG i := fun i => boxPi_mono fun j => hTrG _
  -- Step 1: LongCover on F □ boxPi HT
  let ρ : (Fin (h m) ⊕ Fin (h m)) → ℝ := fun i => (1 - 2 / (m : ℝ)) ^ gsz i
  have hHT_good : ∀ i, Good (ρ i) (HT i) := fun i =>
    good_boxPi (gsz i) (by omega) _ _ fun j => ⟨hTr _, (hG _).2⟩
  let ε : ℝ := (1 - 2 / (m : ℝ)) ^ (r / twoh)
  let y : ℝ := 12 * (h m : ℝ) / (n m : ℝ) ^ 2
  let η : ℝ := 1 - Real.exp (-y)
  let l : ℝ := (1 - η) / (4 * m - 11)
  have hprod_ρ : ∏ i, ρ i = (1 - 2 / (m : ℝ)) ^ r := by
    simp only [ρ, Finset.prod_pow_eq_pow_sum, hsum_gsz]
  have hpow_r : (1 - 2 / (m : ℝ)) ^ r = Real.exp (-(r * a m)) := by
    rw [show -(r * a m) = (r : ℝ) * Real.log (1 - 2 / m) by unfold a; ring, mul_comm,
      Real.exp_mul, Real.exp_log hq0, Real.rpow_natCast]
  have hr_ge : (Real.log (4 * m - 11) + y) / a m ≤ (r : ℝ) := Nat.le_ceil _
  have hra_ge : Real.log (4 * m - 11) + y ≤ (r : ℝ) * a m := (div_le_iff₀ ha_pos).1 hr_ge
  have hl_bound : ∏ i, ρ i ≤ l := by
    rw [hprod_ρ, hpow_r]
    have h4m : (0 : ℝ) < 4 * m - 11 := by linarith
    have h1 : Real.exp (-(r * a m)) ≤ Real.exp (-(Real.log (4 * m - 11) + y)) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(Real.log (4 * m - 11) + y)) = Real.exp (-y) / (4 * m - 11) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log h4m, mul_comm, div_eq_mul_inv]
    simpa [l, η] using h1.trans_eq h2
  have hlm : (4 * (m : ℝ) - 11) * l ≤ 1 - η := by
    have h4m : (4 * (m : ℝ) - 11) ≠ 0 := by linarith
    simp only [l]
    rw [mul_div_cancel₀ _ h4m]
  have hε_le : ε ≤ 2 / (n m : ℝ) ^ 4 := by
    have h2h_ge : r ≤ twoh * (r / twoh + 1) := by
      have h1 := Nat.div_add_mod r twoh
      have h2 := Nat.mod_lt r h2h_pos
      have h3 : twoh * (r / twoh + 1) = twoh * (r / twoh) + twoh := by ring
      omega
    have hpow1 : (ε * (1 - 2 / (m : ℝ))) ^ twoh ≤ (1 - 2 / (m : ℝ)) ^ r := by
      simp only [ε]
      rw [← pow_succ, ← pow_mul, mul_comm]
      exact pow_le_pow_of_le_one hq0.le hq1 h2h_ge
    have hpow2 : (1 - 2 / (m : ℝ)) ^ r ≤ 1 / (m : ℝ) := by
      rw [← hprod_ρ]
      refine hl_bound.trans ?_
      have h1 : 1 - η ≤ 1 := by
        simp only [η]
        have hy0 : 0 ≤ y := by positivity
        have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hy0)
        linarith
      have h2 : (m : ℝ) ≤ 4 * m - 11 := by linarith
      calc l = (1 - η) / (4 * m - 11) := rfl
        _ ≤ 1 / (4 * m - 11) := div_le_div_of_nonneg_right h1 (by linarith)
        _ ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le (by linarith) h2
    have hpow3 : (1 : ℝ) / (m : ℝ) ≤ (1 / (n m : ℝ) ^ 4) ^ twoh := by
      rw [one_div_pow, one_div_le_one_div (by linarith) (by positivity)]
      have h8 := two_pow_eight_h_sq_le hm
      have h8' : ((2 ^ (8 * (h m) ^ 2) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h8
      refine le_trans ?_ h8'
      unfold n twoh
      push_cast
      rw [← pow_mul, ← pow_mul]
      have hexp : h m * (4 * (2 * h m)) = 8 * (h m) ^ 2 := by ring
      rw [hexp]
    have hpow_le : (ε * (1 - 2 / (m : ℝ))) ^ twoh ≤ (1 / (n m : ℝ) ^ 4) ^ twoh :=
      hpow1.trans (hpow2.trans hpow3)
    have hmul : ε * (1 - 2 / (m : ℝ)) ≤ 1 / (n m : ℝ) ^ 4 :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : twoh ≠ 0)).1 hpow_le
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 / (m : ℝ) := by
      have : (2 : ℝ) / m ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith
    have hε0 : 0 ≤ ε := pow_nonneg hq0.le _
    have hε_half : ε * (1 / 2) ≤ ε * (1 - 2 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hhalf hε0
    have h2div : 2 * (1 / (n m : ℝ) ^ 4) = 2 / (n m : ℝ) ^ 4 := by ring
    linarith
  have hε_lt_one : ε < 1 := by
    have hn4 : (2 : ℝ) < (n m : ℝ) ^ 4 := by
      have : (16 : ℝ) ≤ (n m : ℝ) ^ 4 := le_trans hn16' (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have : (2 : ℝ) / (n m : ℝ) ^ 4 < 1 := (div_lt_one (by positivity)).2 hn4
    linarith
  have hρ_bounds : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ ε := fun i =>
    ⟨pow_nonneg hq0.le _, pow_le_pow_of_le_one hq0.le hq1 (Nat.le_add_right _ _)⟩
  have hη_bound : ((2 ^ h m : ℕ) : ℝ) ^ 2 * ((1 + ε) ^ (2 * h m) - 1) ≤ η := by
    have hε0 : 0 ≤ ε := pow_nonneg hq0.le _
    set u := (2 * (h m : ℝ)) * ε
    have hu0 : 0 ≤ u := by positivity
    have h4h_le_n : 4 * (h m : ℝ) ≤ (n m : ℝ) := by
      exact_mod_cast four_mul_le_two_pow (h m) hh4
    have hu_le : u ≤ 4 * (h m : ℝ) / (n m : ℝ) ^ 4 := by
      calc u = 2 * (h m : ℝ) * ε := rfl
        _ ≤ 2 * (h m : ℝ) * (2 / (n m : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hε_le (by positivity)
        _ = 4 * (h m : ℝ) / (n m : ℝ) ^ 4 := by ring
    have hu_half : u ≤ 1 / 2 := by
      have h1 : 4 * (h m : ℝ) / (n m : ℝ) ^ 4 ≤ 1 / (n m : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (n m : ℝ) ^ 4 = (n m : ℝ) * (n m : ℝ) ^ 3 := by ring
        rw [this, one_mul]
        exact mul_le_mul_of_nonneg_right h4h_le_n (by positivity)
      have hn3 : (2 : ℝ) ≤ (n m : ℝ) ^ 3 := by
        have : (16 : ℝ) ≤ (n m : ℝ) ^ 3 := le_trans hn16' (le_self_pow₀ (by linarith) (by norm_num))
        linarith
      have h2 : 1 / (n m : ℝ) ^ 3 ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hn3
      linarith
    have hexp_u : (1 + ε) ^ (2 * h m) ≤ Real.exp u := by
      calc (1 + ε) ^ (2 * h m) ≤ (Real.exp ε) ^ (2 * h m) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) _
        _ = Real.exp ((2 * h m : ℕ) * ε) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp u := by push_cast; rfl
    have hexp_sub : Real.exp u - 1 ≤ 2 * u := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      have h2 : Real.exp u * (1 - u) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have h3 : (1 / 2 : ℝ) ≤ 1 - u := by linarith
      have h4 : (Real.exp u - 1) * (1 - u) ≤ u := by
        have : (Real.exp u - 1) * (1 - u) = Real.exp u * (1 - u) - (1 - u) := by ring
        linarith
      have h5 : (Real.exp u - 1) * (1 / 2) ≤ (Real.exp u - 1) * (1 - u) :=
        mul_le_mul_of_nonneg_left h3 (by linarith [Real.one_le_exp hu0])
      linarith
    have hstep1 : ((n m : ℝ) ^ 2) * ((1 + ε) ^ (2 * h m) - 1) ≤ 8 * (h m : ℝ) / (n m : ℝ) ^ 2 := by
      calc (n m : ℝ) ^ 2 * ((1 + ε) ^ (2 * h m) - 1)
          ≤ (n m : ℝ) ^ 2 * (2 * u) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (n m : ℝ) ^ 2 * (2 * (4 * (h m : ℝ) / (n m : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 8 * (h m : ℝ) / (n m : ℝ) ^ 2 := by field_simp; ring
    have hy_half : y ≤ 1 / 2 := by
      simp only [y]
      rw [div_le_iff₀ (by positivity)]
      have : 12 * (h m : ℝ) ≤ 3 * (n m : ℝ) := by linarith
      have : 3 * (n m : ℝ) ≤ (1 / 2 : ℝ) * (n m : ℝ) ^ 2 := by
        have : (6 : ℝ) ≤ (n m : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (n m : ℝ))
        linarith
      linarith
    have hstep2 : 8 * (h m : ℝ) / (n m : ℝ) ^ 2 ≤ η := by
      simp only [η]
      have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have h2 : Real.exp (-y) * (1 + y) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-y)).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have h3 : 1 - Real.exp (-y) ≥ y / (1 + y) := by
        rw [ge_iff_le, div_le_iff₀ (by positivity)]
        linarith
      have h4 : (2 / 3 : ℝ) * y ≤ y / (1 + y) := by
        rw [le_div_iff₀ (by positivity)]
        have hy0 : 0 ≤ y := by positivity
        have : (2 / 3 : ℝ) * y * (1 + y) ≤ (2 / 3 : ℝ) * y * (3 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h5 : (2 / 3 : ℝ) * y = 8 * (h m : ℝ) / (n m : ℝ) ^ 2 := by simp only [y]; ring
      linarith
    have hcast : ((2 ^ h m : ℕ) : ℝ) = (n m : ℝ) := by unfold n; rfl
    rw [hcast]
    exact hstep1.trans hstep2
  have hA0 : Admissible (G idxF) := by
    dsimp only [idxF]
    rw [← he0] at hA
    exact hA
  obtain ⟨π, hπ_adj_T, hπ_long⟩ := long_cover hm5 (hG idxF).1 hA0 (hG idxF).2.2 (by omega)
    hHT_good hρ_bounds hε_lt_one hl_bound hlm hη_bound
  have hπ_adj : ∀ v, (G idxF □ boxPi HG).Adj v (π v) := fun v =>
    boxProd_mono le_rfl (boxPi_mono hHT_le_HG) (hπ_adj_T v)
  -- Step 2: SmallTree on the s factors
  obtain ⟨Ts, hTs_le, hTs_conn, hTs_deg, hcardP⟩ :=
    small_tree hm hs_def (fun j => G (idxS j)) (fun j => hG (idxS j))
  -- Step 3: Batagelj-Pisanski product_with_tree
  have hTs_deg' : ∀ v, Ts.degree v ≤ n m - 2 := fun v => by
    rw [← Ts.card_neighborFinset_eq_degree]
    convert hTs_deg v using 2
    ext w; simp [Win.mem_nb, mem_neighborFinset]
  have hπ_long' : ∀ v, n m - 2 ≤ #{w | π.SameCycle v w} := hπ_long
  obtain ⟨σ, hσ_adj_T, hσ_s1, hσ_s2⟩ :=
    product_with_tree hTs_conn (by omega : 3 ≤ n m - 2) hTs_deg' hπ_adj hπ_long'
  have hσ_adj : ∀ z, ((G idxF □ boxPi HG) □ boxPi (fun j => G (idxS j))).Adj z (σ z) :=
    fun z => boxProd_mono le_rfl hTs_le (hσ_adj_T z)
  -- Step 4: Hub on the 3 factors
  obtain ⟨u, v, w, par, rank, huv, huw, hvw, hpar⟩ :=
    hub_three _ (fun j => G (idx3 j)) (fun j => (hG (idx3 j)).1) (fun j => (hG (idx3 j)).2.1)
  -- Step 5: Edge colouring of G idxF □ boxPi HG
  let e1r : (Fin 1 ⊕ Fin r) ≃ Fin (1 + r) := finSumFinEquiv
  let idx1r : Fin 1 ⊕ Fin r → Fin d := Sum.elim (fun _ => idxF) idxR
  let V1r : Fin (1 + r) → Type := fun k => V (idx1r (e1r.symm k))
  let G1r : ∀ k, SimpleGraph (V1r k) := fun k => G (idx1r (e1r.symm k))
  -- Build isomorphism (G idxF □ boxPi HG) ≃g boxPi G1r
  let eX_iso : (G idxF □ boxPi HG) ≃g boxPi G1r :=
    ((boxProdCongr (boxPiUnique (fun _ : Fin 1 => G idxF)).symm
        (((boxPiSigma (fun p : Σ i, Fin (gsz i) => G (idxR (eR p)))).symm.trans
          (boxPiCongr (fun j : Fin r => G (idxR j)) eR).symm))).trans
      (boxPiSum (fun s : Fin 1 ⊕ Fin r => G (idx1r s))).symm).trans
      (boxPiCongr (fun s : Fin 1 ⊕ Fin r => G (idx1r s)) e1r.symm)
  have hcol : EdgeColours (G idxF □ boxPi HG) ((1 + r) * m ^ 2 + 1) :=
    (boxPi_edgeColours m (1 + r) V1r G1r fun k => by
      dsimp only [V1r]; exact (hG _).2.2).iso eX_iso
  obtain ⟨col, hcol1, hcol2⟩ := hcol
  -- Size checks for join_all
  have hr_le : r ≤ 3 * m ^ 2 := by
    rw [hr_def, Nat.ceil_le]
    have hlog : Real.log (4 * (m : ℝ) - 11) ≤ 4 * (m : ℝ) := by
      have h1 : 0 < 4 * (m : ℝ) - 11 := by linarith
      linarith [Real.log_le_sub_one_of_pos h1]
    have hy1 : 12 * (h m : ℝ) / (n m : ℝ) ^ 2 ≤ 1 := by
      have h4h : 4 * (h m : ℝ) ≤ (n m : ℝ) := by exact_mod_cast four_mul_le_two_pow (h m) hh4
      rw [div_le_one (by positivity)]; nlinarith
    have ha2 : 2 / (m : ℝ) ≤ a m := two_div_le_a (by omega)
    rw [div_le_iff₀ ha_pos]
    have h1 : (2 : ℝ) / m * (3 * (m : ℝ) ^ 2) = 6 * (m : ℝ) := by field_simp; ring
    have h2 : (2 : ℝ) / m * (3 * (m : ℝ) ^ 2) ≤ (3 * (m : ℝ) ^ 2) * a m := by
      rw [mul_comm (2 / (m : ℝ))]; exact mul_le_mul_of_nonneg_left ha2 (by positivity)
    push_cast
    linarith
  have hcardR : Fintype.card (∀ j : Fin 3, V (idx3 j)) ≤ m ^ 3 :=
    boxPi_card_le m 3 _ fun j => (hG _).2.2
  have h2R_le_P : 2 * Fintype.card (∀ j : Fin 3, V (idx3 j)) ≤
      Fintype.card (∀ j : Fin s, V (idxS j)) := by
    have hm3 : 2 * m ^ 3 ≤ m ^ 8 := by
      have : 2 ≤ m ^ 5 := by
        calc 2 ≤ m := by omega
          _ = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      calc 2 * m ^ 3 ≤ m ^ 5 * m ^ 3 := Nat.mul_le_mul_right _ this
        _ = m ^ 8 := by rw [← pow_add]
    exact (Nat.mul_le_mul_left 2 hcardR).trans (hm3.trans hcardP)
  have hK_lt_P : (1 + r) * m ^ 2 + 1 < Fintype.card (∀ j : Fin s, V (idxS j)) := by
    have h1 : (1 + r) * m ^ 2 + 1 ≤ (1 + 3 * m ^ 2) * m ^ 2 + 1 := by nlinarith
    have h2 : (1 + 3 * m ^ 2) * m ^ 2 + 1 < m ^ 8 := by
      have hm2 : 4 ≤ m := by omega
      have h3 : (1 + 3 * m ^ 2) * m ^ 2 + 1 ≤ 4 * m ^ 4 := by nlinarith
      have h4 : 4 * m ^ 4 < m ^ 8 := by
        have : 4 < m ^ 4 := by
          calc 4 < m := by omega
            _ = m ^ 1 := (pow_one m).symm
            _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        calc 4 * m ^ 4 < m ^ 4 * m ^ 4 := Nat.mul_lt_mul_of_pos_right this (by positivity)
          _ = m ^ 8 := by rw [← pow_add]
      omega
    omega
  -- Embed Fin ((1 + r) * m ^ 2 + 1) into P leaving one point o unused
  let P := ∀ j : Fin s, V (idxS j)
  let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let K := (1 + r) * m ^ 2 + 1
  let ψ : Fin K → P := fun k => eP ⟨k.1, lt_trans k.2 hK_lt_P⟩
  have hψ : Function.Injective ψ := fun a b h => by
    have := eP.injective h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let o : P := eP ⟨K, hK_lt_P⟩
  have ho : ∀ k : Fin K, ψ k ≠ o := fun k h => by
    have := congrArg Fin.val (eP.injective h)
    exact absurd this (ne_of_lt k.2)
  -- Step 6: join_all
  have hX_conn : (G idxF □ boxPi HG).Connected :=
    eX_iso.connected_iff.2 (boxPi_connected (1 + r) V1r G1r fun k => by
      dsimp only [G1r]; exact (hG _).1)
  have hHam_core : HasHamiltonCycle
      (((G idxF □ boxPi HG) □ boxPi (fun j => G (idxS j))) □ boxPi (fun j => G (idx3 j))) := by
    obtain ⟨v₀, p₀, hp₀⟩ :=
      join_all hX_conn hσ_adj hσ_s1 hσ_s2 huv huw hvw hpar h2R_le_P col hcol1 hcol2 ψ hψ o ho
    exact ⟨v₀, p₀, by convert hp₀⟩
  -- Step 7: Add the remaining t factors via HasHamiltonCycle.prod_boxPi
  have hcard_core : m ≤ Fintype.card (((V idxF × ∀ i, VG i) × P) × (∀ j : Fin 3, V (idx3 j))) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    have h1 : 1 ≤ Fintype.card (V idxF × ∀ i, VG i) :=
      Fintype.card_pos_iff.2 hX_conn.nonempty
    have h2 : 1 ≤ Fintype.card (∀ j : Fin 3, V (idx3 j)) :=
      Fintype.card_pos_iff.2 (boxPi_connected 3 _ (fun j => G (idx3 j)) fun j => (hG _).1).nonempty
    have h3 : m ≤ Fintype.card P := le_trans (Nat.le_self_pow (by norm_num) m) hcardP
    calc m ≤ Fintype.card P := h3
      _ = (1 * Fintype.card P) * 1 := by ring
      _ ≤ (Fintype.card (V idxF × ∀ i, VG i) * Fintype.card P) *
          Fintype.card (∀ j : Fin 3, V (idx3 j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  have hHam_all : HasHamiltonCycle
      ((((G idxF □ boxPi HG) □ boxPi (fun j => G (idxS j))) □ boxPi (fun j => G (idx3 j))) □
        boxPi (fun j => G (idxT j))) :=
    hHam_core.prod_boxPi (by omega) hcard_core t _ (fun j => G (idxT j))
      (fun j => ⟨(hG _).1, (hG _).2.2⟩)
  -- Transport back to boxPi G via graph isomorphism
  let e_main : boxPi G ≃g
      ((((G idxF □ boxPi HG) □ boxPi (fun j => G (idxS j))) □ boxPi (fun j => G (idx3 j))) □
        boxPi (fun j => G (idxT j))) :=
    (((boxPiCongr G e).trans (boxPiSum _)).trans
      (boxProdCongr (boxPiUnique _)
        ((boxPiSum _).trans (boxProdCongr
          ((boxPiCongr _ eR).trans (boxPiSigma _))
          ((boxPiSum _).trans (boxProdCongr Iso.refl (boxPiSum _))))))).trans
      ((boxProdAssoc _ _ _).symm.trans
        ((boxProdCongr Iso.refl (boxProdAssoc _ _ _).symm).trans
          ((boxProdAssoc _ _ _).symm.trans
            (boxProdCongr (boxProdAssoc _ _ _).symm Iso.refl))))
  exact hHam_all.iso e_main.symm

/-- **Theorem 1.1 (`MainBounds`).** -/
theorem main_bounds : MainBounds := by
  intro m hm
  have hup := hamilton_upper hm
  have hL := isLeast_sInf (S := {t | 0 < t ∧ Forces HasHamiltonCycle m t}) ⟨by omega, hup⟩
  exact ⟨hL, hamilton_lower (le_trans (by norm_num) hm) hL.1.1 hL.1.2, hL.2 ⟨by omega, hup⟩⟩

/-- **Theorem 1.1 (`MainAsymptotics`).** -/
theorem main_asymptotics : MainAsymptotics := by
  constructor
  · refine ⟨100, fun m hm => ?_⟩
    obtain ⟨_, hlo, hhi⟩ := main_bounds m hm
    have hm' : (1000 : ℝ) ≤ m := le_trans (by norm_num) (by exact_mod_cast hm : (2 ^ 128 : ℝ) ≤ m)
    have hh4 : 4 ≤ h m := h_ge_four hm
    have hn16 : 16 ≤ n m := n_ge_sixteen hm
    have hh4' : (4 : ℝ) ≤ h m := by exact_mod_cast hh4
    have hn16' : (16 : ℝ) ≤ n m := by exact_mod_cast hn16
    have hn32 : (n m : ℝ) ^ 32 ≤ (m : ℝ) := by exact_mod_cast n_pow_32_le hm
    have ha_pos : 0 < a m := a_pos (by omega)
    have ha_lo : 2 / (m : ℝ) ≤ a m := two_div_le_a (by omega)
    have ha_hi : a m ≤ 2 / ((m : ℝ) - 2) := a_le_two_div_sub (by omega)
    have h4h : 4 * (h m : ℝ) ≤ (n m : ℝ) := by exact_mod_cast four_mul_le_two_pow (h m) hh4
    have hmn_ge1 : (1 : ℝ) ≤ (m : ℝ) / (n m : ℝ) := by
      rw [one_le_div (by linarith)]
      have : (n m : ℝ) ≤ (n m : ℝ) ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have hlog4m : Real.log (4 * (m : ℝ)) = Real.log m + 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by linarith),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    have hmain : (m : ℝ) / 2 * Real.log (4 * (m : ℝ)) =
        (m : ℝ) * Real.log m / 2 + Real.log 2 * m := by
      rw [hlog4m]; ring
    have hinv_a_le : 1 / a m ≤ (m : ℝ) / 2 := by
      rw [one_div_le ha_pos (by positivity)]
      have : 1 / ((m : ℝ) / 2) = 2 / m := by field_simp
      linarith
    have hinv_a_ge : ((m : ℝ) - 2) / 2 ≤ 1 / a m := by
      rw [le_one_div (by linarith) ha_pos]
      have hne : (m : ℝ) - 2 ≠ 0 := by linarith
      have : 1 / (((m : ℝ) - 2) / 2) = 2 / ((m : ℝ) - 2) := by field_simp
      linarith
    -- Upper bound on T m
    have hT_hi : (T m : ℝ) ≤ ((m : ℝ) * Real.log m / 2 + Real.log 2 * m) + 100 * ((m : ℝ) / n m) := by
      have h1 : (T m : ℝ) ≤ 4 +
          (⌈(Real.log (4 * m - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m⌉₊ : ℝ) +
          (⌈(m : ℝ) / (n m - 5)⌉₊ : ℝ) := by exact_mod_cast hhi
      have hc1 : (⌈(Real.log (4 * m - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m⌉₊ : ℝ) ≤
          (Real.log (4 * m - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m + 1 := by
        have hnn : 0 ≤ (Real.log (4 * m - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m := by
          have : 0 ≤ Real.log (4 * (m : ℝ) - 11) := Real.log_nonneg (by linarith)
          positivity
        exact (Nat.ceil_lt_add_one hnn).le
      have hc2 : (⌈(m : ℝ) / (n m - 5)⌉₊ : ℝ) ≤ (m : ℝ) / (n m - 5) + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))).le
      have hlog_le : Real.log (4 * (m : ℝ) - 11) ≤ Real.log (4 * (m : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      have hterm1 : (Real.log (4 * (m : ℝ) - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m ≤
          ((m : ℝ) / 2) * Real.log (4 * (m : ℝ)) + 2 * ((m : ℝ) / n m) := by
        have hsum_nn : 0 ≤ Real.log (4 * (m : ℝ) - 11) + 12 * h m / (n m : ℝ) ^ 2 := by
          have : 0 ≤ Real.log (4 * (m : ℝ) - 11) := Real.log_nonneg (by linarith)
          positivity
        rw [div_eq_mul_one_div]
        have hle1 := mul_le_mul_of_nonneg_left hinv_a_le hsum_nn
        have hle2 : (m : ℝ) / 2 * (12 * (h m : ℝ) / (n m : ℝ) ^ 2) ≤ 2 * ((m : ℝ) / n m) := by
          have h12 : 12 * (h m : ℝ) ≤ 3 * (n m : ℝ) := by linarith
          have hdiv : 12 * (h m : ℝ) / (n m : ℝ) ^ 2 ≤ 3 / (n m : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 3 * (n m : ℝ) ^ 2 = (3 * (n m : ℝ)) * (n m : ℝ) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right h12 (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
          have heq : (m : ℝ) / 2 * (3 / (n m : ℝ)) = (3 / 2) * ((m : ℝ) / n m) := by ring
          have hmn0 : 0 ≤ (m : ℝ) / n m := by positivity
          linarith
        have hle3 : Real.log (4 * (m : ℝ) - 11) * ((m : ℝ) / 2) ≤ (m : ℝ) / 2 * Real.log (4 * (m : ℝ)) := by
          rw [mul_comm (Real.log _)]
          exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have hexp : (Real.log (4 * (m : ℝ) - 11) + 12 * (h m : ℝ) / (n m : ℝ) ^ 2) * ((m : ℝ) / 2) =
            Real.log (4 * (m : ℝ) - 11) * ((m : ℝ) / 2) +
            (m : ℝ) / 2 * (12 * (h m : ℝ) / (n m : ℝ) ^ 2) := by ring
        linarith
      have hterm2 : (m : ℝ) / ((n m : ℝ) - 5) ≤ 2 * ((m : ℝ) / n m) := by
        rw [div_le_iff₀ (by linarith)]
        have h5 : 5 / (n m : ℝ) ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
        have heq : 2 * ((m : ℝ) / n m) * ((n m : ℝ) - 5) = 2 * (m : ℝ) * (1 - 5 / (n m : ℝ)) := by
          field_simp
        have hmul : (m : ℝ) ≤ 2 * (m : ℝ) * (1 - 5 / (n m : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ 1 - 5 / (n m : ℝ)) (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ))
          linarith
        linarith
      linarith
    -- Lower bound on T m
    have hT_lo : ((m : ℝ) * Real.log m / 2 + Real.log 2 * m) - 100 * ((m : ℝ) / n m) ≤ (T m : ℝ) := by
      have h1 : 1 + (⌈Real.log (4 * m - 19) / a m⌉₊ : ℝ) ≤ (T m : ℝ) := by exact_mod_cast hlo
      have hc : Real.log (4 * m - 19) / a m ≤ (⌈Real.log (4 * m - 19) / a m⌉₊ : ℝ) := Nat.le_ceil _
      have hlog_pos : 0 ≤ Real.log (4 * (m : ℝ) - 19) := Real.log_nonneg (by linarith)
      have hdiv_ge : ((m : ℝ) - 2) / 2 * Real.log (4 * (m : ℝ) - 19) ≤
          Real.log (4 * (m : ℝ) - 19) / a m := by
        calc ((m : ℝ) - 2) / 2 * Real.log (4 * (m : ℝ) - 19)
            ≤ (1 / a m) * Real.log (4 * (m : ℝ) - 19) :=
              mul_le_mul_of_nonneg_right hinv_a_ge hlog_pos
          _ = Real.log (4 * (m : ℝ) - 19) / a m := by ring
      have hlog_diff : Real.log (4 * (m : ℝ)) - Real.log (4 * (m : ℝ) - 19) ≤ 19 / (m : ℝ) := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have hne : 4 * (m : ℝ) - 19 ≠ 0 := by linarith
        have h1' : (4 * (m : ℝ)) / (4 * (m : ℝ) - 19) = 1 + 19 / (4 * (m : ℝ) - 19) := by
          field_simp; ring
        rw [h1']
        have hpos' : 0 < 1 + 19 / (4 * (m : ℝ) - 19) :=
          add_pos zero_lt_one (div_pos (by norm_num) (by linarith))
        have h2' := Real.log_le_sub_one_of_pos hpos'
        have h3' : 19 / (4 * (m : ℝ) - 19) ≤ 19 / (m : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        linarith
      have hlog_le_mn : Real.log (4 * (m : ℝ)) ≤ (m : ℝ) / n m := by
        have hsq : (4 * (m : ℝ)) ≤ ((m : ℝ) / n m) ^ 2 := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          have hn2 : (n m : ℝ) ^ 2 * 4 ≤ (n m : ℝ) ^ 32 := by
            have : (4 : ℝ) ≤ (n m : ℝ) ^ 30 := by
              have : (16 : ℝ) ≤ (n m : ℝ) ^ 30 := le_trans hn16' (le_self_pow₀ (by linarith) (by norm_num))
              linarith
            calc (n m : ℝ) ^ 2 * 4 ≤ (n m : ℝ) ^ 2 * (n m : ℝ) ^ 30 :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = (n m : ℝ) ^ 32 := by rw [← pow_add]
          have h4n2_le_m : 4 * (n m : ℝ) ^ 2 ≤ (m : ℝ) := by linarith
          calc 4 * (m : ℝ) * (n m : ℝ) ^ 2 = (4 * (n m : ℝ) ^ 2) * (m : ℝ) := by ring
            _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right h4n2_le_m (by linarith)
            _ = (m : ℝ) ^ 2 := by ring
        have h4 : Real.log (4 * (m : ℝ)) ≤ 2 * Real.log ((m : ℝ) / n m) := by
          calc Real.log (4 * (m : ℝ)) ≤ Real.log (((m : ℝ) / n m) ^ 2) :=
                Real.log_le_log (by linarith) hsq
            _ = 2 * Real.log ((m : ℝ) / n m) := by rw [Real.log_pow]; ring
        have hsqrt : Real.sqrt ((m : ℝ) / n m) ≤ ((m : ℝ) / n m) / 4 := by
          have h16 : (16 : ℝ) ≤ (m : ℝ) / n m := by
            rw [le_div_iff₀ (by linarith)]
            have : (16 : ℝ) * (n m : ℝ) ≤ (n m : ℝ) ^ 32 := by
              have : (16 : ℝ) ≤ (n m : ℝ) ^ 31 := le_trans hn16' (le_self_pow₀ (by linarith) (by norm_num))
              calc (16 : ℝ) * (n m : ℝ) ≤ (n m : ℝ) ^ 31 * (n m : ℝ) :=
                    mul_le_mul_of_nonneg_right this (by positivity)
                _ = (n m : ℝ) ^ 32 := by rw [← pow_succ]
            linarith
          have hle_sq : (Real.sqrt ((m : ℝ) / n m)) ^ 2 ≤ (((m : ℝ) / n m) / 4) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
            have : (16 : ℝ) * ((m : ℝ) / n m) ≤ ((m : ℝ) / n m) * ((m : ℝ) / n m) :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
            linarith
          exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hle_sq
        have hlog_sq : Real.log ((m : ℝ) / n m) = 2 * Real.log (Real.sqrt ((m : ℝ) / n m)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by positivity)]
        have hlog_le' := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (m : ℝ) / n m))
        linarith
      have hdiff_mul : (m : ℝ) / 2 * (Real.log (4 * (m : ℝ)) - Real.log (4 * (m : ℝ) - 19)) ≤ 10 := by
        have := mul_le_mul_of_nonneg_left hlog_diff (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
        have heq : (m : ℝ) / 2 * (19 / (m : ℝ)) = 19 / 2 := by field_simp
        linarith
      have hsub : ((m : ℝ) - 2) / 2 * Real.log (4 * (m : ℝ) - 19) =
          (m : ℝ) / 2 * Real.log (4 * (m : ℝ) - 19) - Real.log (4 * (m : ℝ) - 19) := by ring
      have hlog_le : Real.log (4 * (m : ℝ) - 19) ≤ Real.log (4 * (m : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro N
    refine ⟨2 ^ (8 * N ^ 2), fun m hm => ?_⟩
    have hm_pos : (0 : ℝ) < m := by
      have : 0 < m := lt_of_lt_of_le (by positivity) hm
      exact_mod_cast this
    have hlog : (8 * N ^ 2 : ℝ) ≤ Real.logb 2 m := by
      have hpow : ((2 : ℝ) ^ (8 * N ^ 2 : ℕ)) ≤ (m : ℝ) := by exact_mod_cast hm
      calc (8 * N ^ 2 : ℝ) = ((8 * N ^ 2 : ℕ) : ℝ) * Real.logb 2 2 := by
            rw [Real.logb_self_eq_one (by norm_num), mul_one]; push_cast; ring
        _ = Real.logb 2 ((2 : ℝ) ^ (8 * N ^ 2 : ℕ)) := (Real.logb_pow 2 2 _).symm
        _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    have hhN : N ≤ h m := by
      unfold h
      refine Nat.le_floor ?_
      rw [← Real.sqrt_sq (Nat.cast_nonneg N)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc N ≤ 2 ^ N := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ h m := Nat.pow_le_pow_right (by norm_num) hhN

end ProductCycles
