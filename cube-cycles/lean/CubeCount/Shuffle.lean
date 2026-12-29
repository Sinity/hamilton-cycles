import CubeCount.Heavy
import CubeCount.Random

/-! # Random permutations of a set, and averages over them -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- The beta integral. -/
theorem beta_nat : ∀ (k j : ℕ), ∫ y in (0 : ℝ)..1, y ^ j * (1 - y) ^ k =
    j.factorial * k.factorial / (j + k + 1).factorial
  | 0, j => by
    simp only [pow_zero, mul_one, integral_pow, one_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    simp
  | k + 1, j => by
    have ih := beta_nat k (j + 1)
    have h1 : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y ^ (j + 1) / (j + 1)) (y ^ j) y := by
      intro y _
      have := (hasDerivAt_pow (j + 1) y).div_const ((j : ℝ) + 1)
      refine this.congr_deriv ?_
      push_cast
      have : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have h2 : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => (1 - y) ^ (k + 1))
        (-((k + 1) * (1 - y) ^ k)) y := by
      intro y _
      have := ((hasDerivAt_id y).const_sub 1).pow (k + 1)
      refine this.congr_deriv ?_
      push_cast
      simp
    have h3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul h2 h1
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h4 : ∫ y in (0 : ℝ)..1, y ^ j * (1 - y) ^ (k + 1) =
        ((k + 1) / (j + 1)) * ∫ y in (0 : ℝ)..1, y ^ (j + 1) * (1 - y) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      have e : ∫ y in (0 : ℝ)..1, y ^ j * (1 - y) ^ (k + 1) =
          ∫ y in (0 : ℝ)..1, (1 - y) ^ (k + 1) * y ^ j := by
        congr 1; funext y; ring
      rw [e, h3]
      simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, mul_zero, zero_mul, zero_sub]
      rw [← intervalIntegral.integral_neg]
      congr 1; funext y
      have : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      try ring
    rw [h4, ih, show j + 1 + k + 1 = j + (k + 1) + 1 by omega, Nat.factorial_succ j,
      Nat.factorial_succ k]
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

section
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Permutations of `H`. -/
def Kp (H : Finset α) : Finset (Perm α) := univ.filter fun π => ∀ a, a ∉ H → π a = a

theorem mem_Kp {H : Finset α} {π : Perm α} : π ∈ Kp H ↔ ∀ a, a ∉ H → π a = a := by simp [Kp]

theorem card_Kp (H : Finset α) : (Kp H).card = H.card.factorial := by
  have h := card_fixing (α := α) Hᶜ
  have : (univ.filter fun σ : Perm α => ∀ a ∈ Hᶜ, σ a = a) = Kp H := by
    ext σ; simp [Kp]
  rw [this, card_compl] at h
  rw [h]
  congr 1
  have := card_le_univ H
  omega

theorem Kp_map {H : Finset α} {π : Perm α} (hπ : π ∈ Kp H) {a : α} : π a ∈ H ↔ a ∈ H := by
  have h := mem_Kp.mp hπ
  constructor
  · intro h1
    by_contra h2
    rw [h a h2] at h1; exact h2 h1
  · intro h1
    by_contra h2
    have := π.injective (h (π a) h2)
    rw [this] at h2; exact h2 h1

theorem Kp_inv {H : Finset α} {π : Perm α} (hπ : π ∈ Kp H) : π⁻¹ ∈ Kp H :=
  mem_Kp.mpr fun a ha => by
    have := mem_Kp.mp hπ a ha
    nth_rewrite 1 [← this]
    exact inv_ap π a

/-- Permutations of `H` that move one subset to another. -/
theorem card_Kp_image (H C B : Finset α) (hC : C ⊆ H) (hB : B ⊆ H) (hcard : B.card = C.card) :
    ((Kp H).filter fun π : Perm α => C.image π = B).card ≤ C.card.factorial * (H.card - C.card).factorial := by
  have e1 : Nonempty ({a // a ∈ C} ≃ {a // a ∈ B}) :=
    ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  have e2 : Nonempty ({a // a ∈ H \ C} ≃ {a // a ∈ H \ B}) :=
    ⟨Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe]
      rw [card_sdiff_of_subset hC, card_sdiff_of_subset hB, hcard])⟩
  obtain ⟨e1⟩ := e1
  obtain ⟨e2⟩ := e2
  have c1 := Fintype.card_equiv e1
  have c2 := Fintype.card_equiv e2
  simp only [Fintype.card_coe] at c1 c2
  rw [card_sdiff_of_subset hC] at c2
  rw [← c1, ← c2, ← Fintype.card_prod, ← card_univ]
  have r1 : ∀ π ∈ (Kp H).filter fun π : Perm α => C.image π = B, ∀ a, a ∈ C ↔ π a ∈ B := by
    intro π hπ a
    rw [← (mem_filter.mp hπ).2, mem_image]
    constructor
    · exact fun h => ⟨a, h, rfl⟩
    · rintro ⟨a', h, e⟩; rwa [← π.injective e]
  have r2 : ∀ π ∈ (Kp H).filter fun π : Perm α => C.image π = B, ∀ a, a ∈ H \ C ↔ π a ∈ H \ B := by
    intro π hπ a
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Kp_map (mem_filter.mp hπ).1, r1 π hπ a]
  refine card_le_card_of_injOn (fun π => if h : π ∈ (Kp H).filter fun π : Perm α => C.image π = B then
    (π.subtypeEquiv (r1 π h), π.subtypeEquiv (r2 π h)) else (e1, e2)) (fun _ _ => mem_univ _) ?_
  intro π hπ π' hπ' e
  have hπ := mem_coe.mp hπ
  have hπ' := mem_coe.mp hπ'
  simp only [hπ, hπ', dite_true] at e
  obtain ⟨g1, g2⟩ := Prod.mk.inj e
  ext a
  by_cases ha : a ∈ C
  · have := congrArg (fun f => ((f ⟨a, ha⟩ : {a // a ∈ B}) : α)) g1
    exact this
  · by_cases ha' : a ∈ H
    · have := congrArg (fun f => ((f ⟨a, Finset.mem_sdiff.mpr ⟨ha', ha⟩⟩ : {a // a ∈ H \ B}) : α)) g2
      exact this
    · rw [mem_Kp.mp (mem_filter.mp hπ).1 a ha', mem_Kp.mp (mem_filter.mp hπ').1 a ha']

/-- Averages over the permutations of a set that depends on the permutation. -/
theorem sum_orbits (H : Perm α → Finset α) (hH : ∀ σ, ∀ π ∈ Kp (H σ), H (π * σ) = H σ)
    (g : Perm α → ℝ) :
    ∑ σ, g σ = ∑ σ, ((Kp (H σ)).card : ℝ)⁻¹ * ∑ π ∈ Kp (H σ), g (π * σ) := by
  have e1 : ∀ σ, g σ = ∑ π ∈ Kp (H σ), ((Kp (H σ)).card : ℝ)⁻¹ * g σ := by
    intro σ
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀, one_mul]
    rw [card_Kp]; positivity
  rw [sum_congr rfl fun σ _ => e1 σ]
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2⁻¹ * p.1, p.2⟩) (fun p => ⟨p.2 * p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp := (mem_sigma.mp hp).2
    refine mem_sigma.mpr ⟨mem_univ _, ?_⟩
    simp only
    rw [hH p.1 _ (Kp_inv hp)]; exact hp
  · intro p hp
    have hp := (mem_sigma.mp hp).2
    refine mem_sigma.mpr ⟨mem_univ _, ?_⟩
    simp only
    rw [hH p.1 _ hp]; exact hp
  · intro p _; simp
  · intro p _; simp
  · intro p hp
    have hp := (mem_sigma.mp hp).2
    simp only
    rw [hH p.1 _ (Kp_inv hp), mul_inv_cancel_left]

/-- Jensen's inequality for these averages. -/
theorem sum_log_le (H : Perm α → Finset α) (hH : ∀ σ, ∀ π ∈ Kp (H σ), H (π * σ) = H σ)
    {g : Perm α → ℝ} (hg : ∀ σ, 0 < g σ) {A : Perm α → ℝ} (hA : ∀ σ, 0 < A σ)
    (h : ∀ σ, ∑ π ∈ Kp (H σ), g (π * σ) ≤ (Kp (H σ)).card * A σ) :
    ∑ σ, Real.log (g σ) ≤ ∑ σ, Real.log (A σ) := by
  rw [sum_orbits H hH fun σ => Real.log (g σ)]
  refine sum_le_sum fun σ _ => ?_
  have c0 : (0 : ℝ) < (Kp (H σ)).card := by rw [card_Kp]; positivity
  rw [inv_mul_le_iff₀ c0]
  have h1 : ∀ π ∈ Kp (H σ), Real.log (g (π * σ)) ≤ Real.log (A σ) + (g (π * σ) / A σ - 1) := by
    intro π _
    have := Real.log_le_sub_one_of_pos (div_pos (hg (π * σ)) (hA σ))
    rw [Real.log_div (hg _).ne' (hA σ).ne'] at this
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h2 : (∑ π ∈ Kp (H σ), g (π * σ)) / A σ ≤ (Kp (H σ)).card := by
    rw [div_le_iff₀ (hA σ)]; exact h σ
  linarith

end
end CubeCount
