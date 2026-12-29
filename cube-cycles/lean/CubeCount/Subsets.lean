import CubeCount.Moments

/-! # From random sets to sets of fixed size

If a random set is good with probability `g` and a good set `M` contains at least the proportion `q` of
all its `k`-subsets in a family, then the family has at least `q g` of all `k`-sets (`subset_count`). -/

namespace CubeCount
open Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_supsets (I : Finset V) (f : ℕ → ℝ) : ∑ M : Finset V, (if I ⊆ M then f M.card else 0) =
    ∑ j ∈ range (Fintype.card V - I.card + 1), ((Fintype.card V - I.card).choose j : ℝ) * f (I.card + j) := by
  have h := Finset.sum_powerset_apply_card (x := Iᶜ) (fun j => f (I.card + j))
  rw [card_compl] at h
  simp only [nsmul_eq_mul] at h
  rw [← h, ← sum_filter]
  refine sum_nbij' (fun M => M \ I) (fun J => I ∪ J) ?_ ?_ ?_ ?_ ?_
  · intro M _
    exact mem_powerset.mpr fun v hv => mem_compl.mpr (Finset.mem_sdiff.mp hv).2
  · intro J _
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro M hM
    exact union_sdiff_of_subset (mem_filter.mp hM).2
  · intro J hJ
    have hd : Disjoint I J := by
      rw [Finset.disjoint_left]
      exact fun v hv hv' => mem_compl.mp (mem_powerset.mp hJ hv') hv
    exact union_sdiff_cancel_left hd
  · intro M hM
    have h1 := (mem_filter.mp hM).2
    congr 1
    have := card_sdiff_add_card_eq_card h1
    omega

theorem subset_count {ρ q : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (k : ℕ)
    (𝒱 : Finset (Finset V)) (hV : ∀ I ∈ 𝒱, I.card = k) (Go : Finset V → Prop) [DecidablePred Go]
    (hG : ∀ M, Go M → k ≤ M.card ∧ q * (M.card.choose k : ℝ) ≤ #{I ∈ 𝒱 | I ⊆ M}) :
    q * Ex ρ (fun M => if Go M then 1 else 0) * ((Fintype.card V).choose k : ℝ) ≤ 𝒱.card := by
  set n := Fintype.card V with hn
  -- the weight of a set, divided by the number of its subsets
  let f : ℕ → ℝ := fun m => ρ ^ m * (1 - ρ) ^ (n - m) * ((m.choose k : ℝ))⁻¹
  have f0 : ∀ m, 0 ≤ f m := fun m => by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  set W := ∑ j ∈ range (n - k + 1), ((n - k).choose j : ℝ) * f (k + j) with hW
  have w1 : ∀ I : Finset V, I.card = k → ∑ M : Finset V, (if I ⊆ M then f M.card else 0) = W := by
    intro I hI
    rw [sum_supsets, hI]
  -- all `k`-sets
  have total : (n.choose k : ℝ) * W ≤ 1 := by
    have e1 : (n.choose k : ℝ) * W = ∑ I ∈ powersetCard k (univ : Finset V),
        ∑ M : Finset V, (if I ⊆ M then f M.card else 0) := by
      rw [sum_congr rfl fun I hI => w1 I (mem_powersetCard.mp hI).2, sum_const, card_powersetCard,
        card_univ, nsmul_eq_mul]
    rw [e1, sum_comm, ← Ex_const (V := V) ρ 1]
    refine sum_le_sum fun M _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have e2 : ((powersetCard k (univ : Finset V)).filter fun I => I ⊆ M) = powersetCard k M := by
      ext I
      simp [mem_powersetCard, and_comm]
    rw [e2, card_powersetCard]
    have p0 : 0 ≤ ρ ^ M.card * (1 - ρ) ^ (n - M.card) := by
      have : 0 ≤ 1 - ρ := by linarith
      positivity
    have e3 : (M.card.choose k : ℝ) * f M.card = ρ ^ M.card * (1 - ρ) ^ (n - M.card) *
        ((M.card.choose k : ℝ) * ((M.card.choose k : ℝ))⁻¹) := by simp only [f]; ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (mul_inv_le_one) p0
  -- the family
  have low : q * Ex ρ (fun M => if Go M then 1 else 0) ≤ 𝒱.card * W := by
    have e1 : (𝒱.card : ℝ) * W = ∑ I ∈ 𝒱, ∑ M : Finset V, (if I ⊆ M then f M.card else 0) := by
      rw [sum_congr rfl fun I hI => w1 I (hV I hI), sum_const, nsmul_eq_mul]
    rw [e1, sum_comm, ← Ex_mul]
    refine sum_le_sum fun M _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    beta_reduce
    have p0 : 0 ≤ ρ ^ M.card * (1 - ρ) ^ (n - M.card) := by
      have : 0 ≤ 1 - ρ := by linarith
      positivity
    by_cases hM : Go M
    · obtain ⟨g1, g2⟩ := hG M hM
      have c0 : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos g1
      rw [ite_eq_left hM]
      have : (#{I ∈ 𝒱 | I ⊆ M} : ℝ) * f M.card = ρ ^ M.card * (1 - ρ) ^ (n - M.card) *
          (#{I ∈ 𝒱 | I ⊆ M} * ((M.card.choose k : ℝ))⁻¹) := by simp only [f]; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ p0
      rw [mul_one, ← div_eq_mul_inv, le_div_iff₀ c0]; exact g2
    · rw [ite_eq_right hM, mul_zero, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (f0 _)
  calc _ ≤ 𝒱.card * W * (n.choose k : ℝ) := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)
    _ = 𝒱.card * ((n.choose k : ℝ) * W) := by ring
    _ ≤ 𝒱.card * 1 := mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)
    _ = _ := mul_one _

/-- The variance of the size. -/
theorem card_var (ρ : ℝ) :
    Ex ρ (fun M : Finset V => ((M.card : ℝ) - Fintype.card V * ρ) ^ 2) ≤ Fintype.card V * ρ := by
  set n := (Fintype.card V : ℝ) with hn
  have e1 : ∀ M : Finset V, ((M.card : ℝ) - n * ρ) ^ 2 =
      (∑ v : V, ∑ w : V, if ({v, w} : Finset V) ⊆ M then (1 : ℝ) else 0) +
        ((-(2 * (n * ρ))) * (M.card : ℝ) + (n * ρ) ^ 2) := by
    intro M
    have : ∑ v : V, ∑ w : V, (if ({v, w} : Finset V) ⊆ M then (1 : ℝ) else 0) = (M.card : ℝ) ^ 2 := by
      have e2 : ∀ v w : V, (if ({v, w} : Finset V) ⊆ M then (1 : ℝ) else 0) =
          (if v ∈ M then 1 else 0) * if w ∈ M then 1 else 0 := by
        intro v w
        by_cases a : v ∈ M <;> by_cases b : w ∈ M <;> simp [insert_subset_iff, a, b]
      simp only [e2]
      rw [← sum_mul_sum]; simp [sq]
    rw [this]; ring
  have e3 : Ex ρ (fun M : Finset V => ∑ v : V, ∑ w : V, if ({v, w} : Finset V) ⊆ M then (1 : ℝ) else 0) ≤
      (n * ρ) ^ 2 + n * ρ := by
    rw [Ex_sum]
    have : ∀ v w : V, Ex ρ (fun M : Finset V => if ({v, w} : Finset V) ⊆ M then (1 : ℝ) else 0) ≤
        ρ ^ 2 + if v = w then ρ else 0 := by
      intro v w
      rw [Ex_set]
      by_cases h : v = w
      · subst h
        rw [ite_eq_left rfl, pair_eq_singleton, card_singleton, pow_one]
        linarith [sq_nonneg ρ]
      · rw [ite_eq_right h, card_pair h, add_zero]
    calc _ ≤ ∑ v : V, ∑ w : V, (ρ ^ 2 + if v = w then ρ else 0) := by
          refine sum_le_sum fun v _ => ?_
          rw [Ex_sum]
          exact sum_le_sum fun w _ => this v w
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
          ring
  rw [show (fun M : Finset V => ((M.card : ℝ) - n * ρ) ^ 2) = _ from funext e1, Ex_add, Ex_add, Ex_mul,
    Ex_const, Ex_card]
  linarith

/-- Markov's inequality. -/
theorem Ex_markov {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (ht : 0 < t) {f : Finset V → ℝ}
    (hf : ∀ M, 0 ≤ f M) (P : Finset V → Prop) [DecidablePred P] (hP : ∀ M, P M → t ≤ f M) :
    Ex ρ (fun M => if P M then 1 else 0) ≤ Ex ρ f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← Ex_mul]
  refine Ex_mono h0 h1 fun M => ?_
  split_ifs with h
  · rw [mul_one]; exact hP M h
  · rw [mul_zero]; exact hf M

end

/-- Quotients of binomial coefficients. -/
theorem choose_ratio {u v k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) (hvu : v ≤ u) (hk : k ≤ v)
    (h : (u : ℝ) - v ≤ x * ((u : ℝ) - k)) : (1 - x) ^ k * (u.choose k : ℝ) ≤ v.choose k := by
  have x1 : 0 ≤ 1 - x := by linarith
  have key : ∀ j ≤ k, (1 - x) ^ j * (u.descFactorial j : ℝ) ≤ v.descFactorial j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : j ≤ u), Nat.cast_sub (by omega : j ≤ v)]
      have h2 : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      have h3 : (k : ℝ) ≤ v := by exact_mod_cast hk
      have h4 : (v : ℝ) ≤ u := by exact_mod_cast hvu
      have h5 : (1 - x) * ((u : ℝ) - j) ≤ v - j := by
        have := mul_le_mul_of_nonneg_left (by linarith : (u : ℝ) - k ≤ u - j) hx0
        linarith
      calc _ = ((1 - x) * ((u : ℝ) - j)) * ((1 - x) ^ j * u.descFactorial j) := by ring
        _ ≤ ((v : ℝ) - j) * v.descFactorial j :=
          mul_le_mul h5 ih (mul_nonneg (pow_nonneg x1 _) (Nat.cast_nonneg _)) (by linarith)
  have h2 := key k le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h2
  push_cast at h2
  have h3 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  refine le_of_mul_le_mul_left ?_ h3
  linarith

end CubeCount
