import Products30.Basic
import Products30.StarProduct

/-!
# Lower bounds

The inequality for `2`-factors is `StarProduct.two_regular`. For covers the factor is a triangle
with pendant vertices at one of its corners.
-/

namespace ProductCycles
open Finset SimpleGraph StarProduct

theorem boxPow_eq {V : Type*} (G : SimpleGraph V) (j : ℕ) :
    boxPow G j = boxPi (fun _ : Fin j => G) := by
  ext x y
  simp only [boxPow, fromRel_adj, boxPi]
  constructor
  · rintro ⟨-, h | ⟨i, h1, h2⟩⟩
    · exact h
    · exact ⟨i, h1.symm, fun k hk => (h2 k hk).symm⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨fun e => h1.ne (by rw [e]), Or.inl ⟨i, h1, h2⟩⟩

theorem not_isBipartite_front (b : ℕ) : ¬ (front b).IsBipartite := front_not_colorable b

/-- The lower bound for `2`-factors, for every `m ≥ 5`. -/
theorem twoFactor_lower {m t : ℕ} (hm : 5 ≤ m) (ht : 0 < t) (h : Forces HasTwoFactor m t) :
    1 + ⌈Real.log (4 * m - 19) / a m⌉₊ ≤ t := by
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 4 := ⟨m - 4, by omega⟩
  rw [add_comm, Nat.add_le_add_iff_right, ceil_le_iff (by omega) (by linarith)]
  have := h.apply (F := front b) (K := star (b + 3)) (HasTwoFactor.iso) le_rfl
    ⟨front_connected b, by rw [card_front]; omega, by rw [card_front]⟩
    (Or.inl (not_isBipartite_front b)) ⟨star_connected _, by simp, by simp⟩
  rw [← boxPow_eq] at this
  obtain ⟨C, hC, h2⟩ := this
  classical
  have key := two_regular (a := b) (j := j) C hC fun v => by
    rw [← h2 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have key' : (4 * (b : ℝ) - 3) * ((b : ℝ) + 2) ^ j ≤ ((b : ℝ) + 4) ^ j := by exact_mod_cast key
  have pos : (0 : ℝ) < (b : ℝ) + 4 := by positivity
  have e : (1 : ℝ) - 2 / ((b + 4 : ℕ) : ℝ) = ((b : ℝ) + 2) / (b + 4) := by
    push_cast; field_simp; ring
  rw [e, div_pow, mul_div_assoc', div_le_one (by positivity)]
  push_cast
  calc _ = (4 * (b : ℝ) - 3) * ((b : ℝ) + 2) ^ j := by ring
    _ ≤ _ := key'

/-- The lower bound for Hamilton cycles. -/
theorem hamilton_lower {m t : ℕ} (hm : 5 ≤ m) (ht : 0 < t) (h : Forces HasHamiltonCycle m t) :
    1 + ⌈Real.log (4 * m - 19) / a m⌉₊ ≤ t :=
  twoFactor_lower hm ht fun d hd V _ _ G hG hA => (h d hd V G hG hA).twoFactor

/-! ### Covers -/

/-- Relation for `pan`: a star with centre `none`, and two more vertices that form a triangle with
the centre. -/
def panRel (b : ℕ) : Option (Fin b) ⊕ Fin 2 → Option (Fin b) ⊕ Fin 2 → Prop
  | .inl x, .inl _ => x = none
  | .inl x, .inr _ => x = none
  | .inr _, .inl _ => False
  | .inr _, .inr _ => True

/-- A triangle with `b` pendant vertices at one corner. -/
def pan (b : ℕ) : SimpleGraph (Option (Fin b) ⊕ Fin 2) := .fromRel (panRel b)

theorem card_pan (b : ℕ) : Fintype.card (Option (Fin b) ⊕ Fin 2) = b + 3 := by simp

theorem pan_connected (b : ℕ) : (pan b).Connected := by
  have h : ∀ x, (pan b).Reachable x (.inl none) := by
    rintro (x | t)
    · by_cases hx : x = none
      · rw [hx]
      · exact SimpleGraph.Adj.reachable (by simp [pan, panRel, hx])
    · exact SimpleGraph.Adj.reachable (by simp [pan, panRel])
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem not_isBipartite_pan (b : ℕ) : ¬ (pan b).IsBipartite := by
  rintro ⟨c⟩
  have e1 := c.valid (show (pan b).Adj (.inl none) (.inr 0) by simp [pan, panRel])
  have e2 := c.valid (show (pan b).Adj (.inl none) (.inr 1) by simp [pan, panRel])
  have e3 := c.valid (show (pan b).Adj (.inr 0) (.inr 1) by simp [pan, panRel])
  revert e1 e2 e3
  generalize c (.inl none) = x
  generalize c (.inr 0) = y
  generalize c (.inr 1) = z
  revert x y z
  decide

section
variable {b k j : ℕ}

/-- The sign over the star, and `0` over the two other vertices. -/
def psign : (Option (Fin b) ⊕ Fin 2) × (Fin j → Option (Fin k)) → ℤ
  | (.inl x, g) => sgn x * sg g
  | (.inr _, _) => 0

/-- What a vertex over the centre can contribute. -/
def exitw : (Option (Fin b) ⊕ Fin 2) × (Fin j → Option (Fin k)) → ℤ
  | (.inl none, g) => 1 - sg g
  | _ => 0

theorem exitw_nonneg (u : (Option (Fin b) ⊕ Fin 2) × (Fin j → Option (Fin k))) : 0 ≤ exitw u := by
  obtain ⟨(_ | x) | t, g⟩ := u
  · rcases sg_eq g with h | h <;> simp [exitw, h]
  · exact le_rfl
  · exact le_rfl

theorem psign_adj {u v : (Option (Fin b) ⊕ Fin 2) × (Fin j → Option (Fin k))}
    (h : (pan b □ boxPow (star k) j).Adj u v) :
    2 * (psign u + psign v) ≤ exitw u + exitw v := by
  obtain ⟨x, g⟩ := u
  obtain ⟨y, g'⟩ := v
  have n1 := exitw_nonneg (x, g)
  have n2 := exitw_nonneg (y, g')
  rcases SimpleGraph.boxProd_adj.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h2
    rcases x with x | x <;> rcases y with y | y
    · have : sgn x + sgn y = 0 := by
        apply sgn_adj
        simpa [pan, panRel, StarProduct.star] using h1
      have e : psign (b := b) (.inl x, g) + psign (b := b) (.inl y, g) = 0 := by
        simp only [psign]; rw [← add_mul, this, zero_mul]
      rw [e]; linarith
    · obtain rfl : x = none := by simpa [pan, panRel] using h1
      simp only [psign, exitw, sgn]
      rcases sg_eq g with h | h <;> rw [h] <;> norm_num
    · obtain rfl : y = none := by simpa [pan, panRel] using h1
      simp only [psign, exitw, sgn]
      rcases sg_eq g with h | h <;> rw [h] <;> norm_num
    · simp only [psign]; linarith
  · simp only at h1 h2
    subst h2
    have e := sg_adj h1
    rcases x with x | x
    · have : psign (b := b) (.inl x, g) + psign (b := b) (.inl x, g') = 0 := by
        simp only [psign]; rw [← mul_add, e, mul_zero]
      rw [this]; linarith
    · simp only [psign]; linarith

theorem pan_inequality (h : HasCover (pan b □ boxPow (star k) j)) :
    2 * ((b : ℤ) - 1) * ((k : ℤ) - 1) ^ j ≤ ((k : ℤ) + 1) ^ j - ((k : ℤ) - 1) ^ j := by
  obtain ⟨π, hπ⟩ := h
  have s1 : ∑ u : (Option (Fin b) ⊕ Fin 2) × (Fin j → Option (Fin k)), psign u =
      ((b : ℤ) - 1) * ((k : ℤ) - 1) ^ j := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [psign, sum_const_zero, add_zero]
    simp_rw [← mul_sum]
    rw [← sum_mul, sum_sgn, sum_sg]
  have s2 : ∑ u : (Option (Fin b) ⊕ Fin 2) × (Fin j → Option (Fin k)), exitw u =
      ((k : ℤ) + 1) ^ j - ((k : ℤ) - 1) ^ j := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_option]
    simp only [exitw, sum_const_zero, add_zero]
    rw [sum_sub_distrib, sum_sg]
    simp
  have s3 := sum_le_sum fun u (_ : u ∈ univ) => psign_adj (hπ u)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, Equiv.sum_comp π psign, Equiv.sum_comp π exitw,
    s1, s2] at s3
  linarith
end

/-- The lower bound for covers. -/
theorem cover_lower {m t : ℕ} (hm : 5 ≤ m) (ht : 0 < t) (h : Forces HasCover m t) :
    1 + ⌈Real.log (2 * m - 7) / a m⌉₊ ≤ t := by
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 3 := ⟨m - 3, by omega⟩
  rw [add_comm, Nat.add_le_add_iff_right, ceil_le_iff (by omega) (by linarith)]
  have := h.apply (F := pan b) (K := star (b + 2)) (HasCover.iso) le_rfl
    ⟨pan_connected b, by rw [card_pan]; omega, by rw [card_pan]⟩
    (Or.inl (not_isBipartite_pan b)) ⟨star_connected _, by simp, by simp⟩
  rw [← boxPow_eq] at this
  have key := pan_inequality this
  have key' : 2 * ((b : ℝ) - 1) * (((b + 2 : ℕ) : ℝ) - 1) ^ j ≤
      (((b + 2 : ℕ) : ℝ) + 1) ^ j - (((b + 2 : ℕ) : ℝ) - 1) ^ j := by exact_mod_cast key
  have pos : (0 : ℝ) < (b : ℝ) + 3 := by positivity
  have e : (1 : ℝ) - 2 / ((b + 3 : ℕ) : ℝ) = ((b : ℝ) + 1) / (b + 3) := by
    push_cast; field_simp; ring
  rw [e, div_pow, mul_div_assoc', div_le_one (by positivity)]
  push_cast at key' ⊢
  rw [show (b : ℝ) + 2 - 1 = b + 1 by ring, show (b : ℝ) + 2 + 1 = b + 3 by ring] at key'
  linarith

end ProductCycles
