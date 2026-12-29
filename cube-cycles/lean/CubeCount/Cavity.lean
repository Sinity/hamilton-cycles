import CubeCount.Monomer

/-! # Unmatched vertices in the monomer-dimer model

`q t S v` is the probability that `v` is unmatched in the graph without `S`. It satisfies a recursion
(`q_rec`) which contracts logarithmic distances if the degrees are bounded (`contract`), and it
gives the logarithmic derivative of the partition function (`deriv_log_Z`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

variable (Γ) in
/-- The probability that `v` is unmatched in the graph without `S`. -/
noncomputable def q (t : ℝ) (S : Finset V) (v : V) : ℝ := Z Γ t (insert v S) / Z Γ t S

theorem q_pos {t : ℝ} (ht : 0 < t) (S : Finset V) (v : V) : 0 < q Γ t S v :=
  div_pos (Z_pos ht _) (Z_pos ht _)

theorem q_rec {t : ℝ} (ht : 0 < t) {S : Finset V} {v : V} (hv : v ∉ S) :
    q Γ t S v = (1 + t ^ 2 * ∑ u with Γ.Adj v u ∧ u ∉ S, q Γ t (insert v S) u)⁻¹ := by
  have h1 := Z_rec (Γ := Γ) (t := t) hv
  have h2 := Z_pos (Γ := Γ) ht (insert v S)
  have h3 : 1 + t ^ 2 * ∑ u with Γ.Adj v u ∧ u ∉ S, q Γ t (insert v S) u =
      Z Γ t S / Z Γ t (insert v S) := by
    rw [h1, add_div, div_self h2.ne', mul_div_assoc, sum_div]; rfl
  rw [h3, inv_div]; rfl

theorem q_le_one {t : ℝ} (ht : 0 < t) (S : Finset V) (v : V) : q Γ t S v ≤ 1 := by
  by_cases hv : v ∈ S
  · rw [q, insert_eq_of_mem hv, div_self (Z_pos ht S).ne']
  · rw [q_rec ht hv]
    refine inv_le_one_of_one_le₀ ?_
    have : 0 ≤ ∑ u with Γ.Adj v u ∧ u ∉ S, q Γ t (insert v S) u :=
      sum_nonneg fun u _ => (q_pos ht _ u).le
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) this]

/-- The logarithmic derivative of the partition function. -/
theorem deriv_log_Z {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => Real.log (Z Γ t ∅)) (1 / t * ∑ v, (1 - q Γ t ∅ v)) t := by
  have h0 := Z_pos (Γ := Γ) ht ∅
  have h1 : HasDerivAt (fun t => Z Γ t ∅)
      (∑ σ ∈ mats Γ ∅, (σ.supportFinset.card : ℝ) * t ^ (σ.supportFinset.card - 1)) t := by
    have := HasDerivAt.fun_sum (u := mats Γ ∅)
      (A := fun σ t => t ^ σ.supportFinset.card) (x := t) fun σ _ =>
      hasDerivAt_pow σ.supportFinset.card t
    exact this
  have h2 := h1.log h0.ne'
  convert h2 using 1
  -- the number of matched vertices
  have h3 : ∑ v, (Z Γ t ∅ - Z Γ t (insert v ∅)) =
      ∑ σ ∈ mats Γ ∅, (σ.supportFinset.card : ℝ) * t ^ σ.supportFinset.card := by
    have h4 : ∀ v, Z Γ t ∅ - Z Γ t (insert v ∅) =
        ∑ σ ∈ mats Γ ∅, if v ∈ σ.supportFinset then wt t σ else 0 := by
      intro v
      have h5 : mats Γ (insert v ∅) = (mats Γ ∅).filter fun σ => ¬ v ∈ σ.supportFinset := by
        ext σ
        simp only [mem_mats, mem_filter, mem_supportFinset_iff, not_not]
        constructor
        · rintro ⟨a, b, c⟩; exact ⟨⟨a, b, by simp⟩, c v (by simp)⟩
        · rintro ⟨⟨a, b, _⟩, c⟩
          refine ⟨a, b, fun w hw => ?_⟩
          rw [show w = v by simpa using hw]; exact c
      rw [Z, Z, h5, ← sum_filter, ← sum_filter_add_sum_filter_not (mats Γ ∅)
        fun σ => v ∈ σ.supportFinset]
      ring
    rw [sum_congr rfl fun v _ => h4 v, sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, wt]
    congr 3
    ext v; simp
  have h5 : ∑ v, (1 - q Γ t ∅ v) = (∑ v, (Z Γ t ∅ - Z Γ t (insert v ∅))) / Z Γ t ∅ := by
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [q, sub_div, div_self h0.ne']
  rw [h5, h3, mul_div_assoc']
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rcases Nat.eq_zero_or_pos σ.supportFinset.card with h | h
  · simp [h]
  · obtain ⟨m, hm⟩ : ∃ m, σ.supportFinset.card = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    field_simp

end

/-- One step of the recursion contracts logarithmic distances. -/
theorem contract_one {T A B κ ε : ℝ} (hT : 0 < T) (hB : 0 < B) (hBA : B ≤ A)
    (hAB : A ≤ Real.exp ε * B) (hκ : T * A ≤ κ * (1 + T * A)) :
    Real.log (1 + T * A) - Real.log (1 + T * B) ≤ κ * ε := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have hu : 0 < T * A := mul_pos hT hA
  have hv : 0 < T * B := mul_pos hT hB
  have h1 : 0 < 1 + T * A := by linarith
  set w := T * A / (1 + T * A) with hw
  have w0 : 0 ≤ w := by positivity
  have w1 : 0 ≤ 1 - w := by rw [hw, sub_nonneg, div_le_one h1]; linarith
  have j := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (show (0 : ℝ) < 1 by norm_num))
    (Set.mem_Ioi.mpr (show 0 < B / A by positivity)) w1 w0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at j
  have e1 : 1 - w + w * (B / A) = (1 + T * B) / (1 + T * A) := by
    rw [hw]; field_simp; ring
  rw [e1, Real.log_div (by linarith) h1.ne', Real.log_div hB.ne' hA.ne'] at j
  have h2 : Real.log A - Real.log B ≤ ε := by
    have := Real.log_le_log hA hAB
    rw [Real.log_mul (Real.exp_pos _).ne' hB.ne', Real.log_exp] at this
    linarith
  have h3 : 0 ≤ Real.log A - Real.log B := by linarith [Real.log_le_log hB hBA]
  have h4 : w ≤ κ := by rw [hw, div_le_iff₀ h1]; exact hκ
  calc Real.log (1 + T * A) - Real.log (1 + T * B) ≤ w * (Real.log A - Real.log B) := by linarith
    _ ≤ κ * (Real.log A - Real.log B) := by gcongr
    _ ≤ κ * ε := by
        have : 0 ≤ κ := le_trans w0 h4
        gcongr

/-- **Contraction.** -/
theorem contract {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {T κ ε : ℝ} {m : ℕ} (hT : 0 < T)
    (hs : s.card ≤ m) (ha : ∀ i ∈ s, 0 < a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 < b i ∧ b i ≤ 1)
    (h : ∀ i ∈ s, |Real.log (a i) - Real.log (b i)| ≤ ε) (hκ : κ = T * m / (1 + T * m))
    (hε : 0 ≤ ε) :
    |Real.log (1 + T * ∑ i ∈ s, a i)⁻¹ - Real.log (1 + T * ∑ i ∈ s, b i)⁻¹| ≤ κ * ε := by
  rw [Real.log_inv, Real.log_inv]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : 0 ≤ κ := by rw [hκ]; positivity
    simpa using mul_nonneg this hε
  · obtain ⟨i₀, hi₀⟩ := hne
    have key : ∀ {a b : ι → ℝ}, (∀ i ∈ s, 0 < a i ∧ a i ≤ 1) → (∀ i ∈ s, 0 < b i ∧ b i ≤ 1) →
        (∀ i ∈ s, |Real.log (a i) - Real.log (b i)| ≤ ε) → ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i →
        Real.log (1 + T * ∑ i ∈ s, a i) - Real.log (1 + T * ∑ i ∈ s, b i) ≤ κ * ε := by
      intro a b ha hb h hle
      refine contract_one hT (sum_pos (fun i hi => (hb i hi).1) ⟨i₀, hi₀⟩) hle ?_ ?_
      · rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have h1 := (abs_le.mp (h i hi)).2
        rw [← Real.exp_log (ha i hi).1, ← Real.exp_log (hb i hi).1, ← Real.exp_add, Real.exp_le_exp]
        linarith
      · have h1 : ∑ i ∈ s, a i ≤ m := by
          calc ∑ i ∈ s, a i ≤ ∑ i ∈ s, (1 : ℝ) := sum_le_sum fun i hi => (ha i hi).2
            _ = s.card := by simp
            _ ≤ m := by exact_mod_cast hs
        have h2 : 0 < 1 + T * (m : ℝ) := by positivity
        have h3 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => (ha i hi).1.le
        rw [hκ, div_mul_eq_mul_div, le_div_iff₀ h2]
        nlinarith [mul_le_mul_of_nonneg_left h1 hT.le]
    rcases le_total (∑ i ∈ s, b i) (∑ i ∈ s, a i) with hle | hle
    · have h1 := key ha hb h hle
      have h2 : Real.log (1 + T * ∑ i ∈ s, b i) ≤ Real.log (1 + T * ∑ i ∈ s, a i) := by
        refine Real.log_le_log ?_ (by nlinarith)
        have : 0 ≤ ∑ i ∈ s, b i := sum_nonneg fun i hi => (hb i hi).1.le
        positivity
      rw [abs_le]; constructor <;> linarith
    · have h1 := key hb ha (fun i hi => by rw [abs_sub_comm]; exact h i hi) hle
      have h2 : Real.log (1 + T * ∑ i ∈ s, a i) ≤ Real.log (1 + T * ∑ i ∈ s, b i) := by
        refine Real.log_le_log ?_ (by nlinarith)
        have : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => (ha i hi).1.le
        positivity
      rw [abs_le]; constructor <;> linarith

end CubeCount
