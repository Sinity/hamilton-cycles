/-
Inequality (2) of the paper.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace Johnson30

theorem choose_ge_mul (x y : ℕ) (hy : 3 ≤ y) (hx : 3 ≤ x) : x * y ≤ (x + y - 1).choose x := by
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 3 := ⟨_, (Nat.sub_add_cancel hy).symm⟩
  induction x, hx using Nat.le_induction with
  | base =>
    have e : 3 + (y + 3) - 1 = y + 5 := by omega
    rw [e]
    have h := Nat.descFactorial_eq_factorial_mul_choose (y + 5) 3
    simp [Nat.descFactorial, Nat.factorial] at h
    have h1 : 18 ≤ (y + 4) * (y + 5) := by nlinarith
    have h2 := Nat.mul_le_mul_left (y + 3) h1
    omega
  | succ x hx ih =>
    have e : x + 1 + (y + 3) - 1 = (x + (y + 3) - 1) + 1 := by omega
    rw [e, Nat.choose_succ_succ]
    have : y + 3 ≤ (x + (y + 3) - 1).choose (x + 1) := by
      have h1 : (x + (y + 3) - 1).choose (x + 1) = (x + (y + 3) - 1).choose (y + 1) := by
        rw [← Nat.choose_symm_of_eq_add]; omega
      rw [h1]
      have h2 : (x + (y + 3) - 1) = (y + x + 1) + 1 := by omega
      rw [h2, Nat.choose_succ_succ']
      have h3 : y + 1 ≤ (y + x + 1).choose y := by
        calc y + 1 = (y + 1).choose y := by simp
          _ ≤ _ := Nat.choose_le_choose y (by omega)
      have h4 : y + 2 ≤ (y + x + 1).choose (y + 1) := by
        calc y + 2 = (y + 2).choose (y + 1) := by simp
          _ ≤ _ := Nat.choose_le_choose (y + 1) (by omega)
      omega
    nlinarith

theorem choose_large {x y : ℕ} (h : (4 ≤ x ∧ 5 ≤ y) ∨ (5 ≤ x ∧ y = 4) ∨ (6 ≤ x ∧ y = 3)) :
    2 * y ^ 2 + y + 1 < (x + y - 1).choose x := by
  have mono : ∀ z ≤ x, 1 ≤ y → (z + y - 1).choose z ≤ (x + y - 1).choose x := by
    intro z hz hy
    have e1 : (z + y - 1).choose z = (z + y - 1).choose (y - 1) := by
      rw [← Nat.choose_symm_of_eq_add]; omega
    have e2 : (x + y - 1).choose x = (x + y - 1).choose (y - 1) := by
      rw [← Nat.choose_symm_of_eq_add]; omega
    rw [e1, e2]
    exact Nat.choose_le_choose _ (by omega)
  rcases h with ⟨hx, hy⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩
  · refine lt_of_lt_of_le ?_ (mono 4 hx (by omega))
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 5 := ⟨_, (Nat.sub_add_cancel hy).symm⟩
    have e : 4 + (y + 5) - 1 = y + 8 := by omega
    rw [e]
    have h := Nat.descFactorial_eq_factorial_mul_choose (y + 8) 4
    simp [Nat.descFactorial, Nat.factorial] at h
    nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 4), Nat.zero_le (y ^ 2)]
  · refine lt_of_lt_of_le ?_ (mono 5 hx (by omega)); decide
  · refine lt_of_lt_of_le ?_ (mono 6 hx (by omega)); decide

/-- Inequality (2): `p = M - f₀` vertices survive in a layer of size `M`, the opposite layer has
`g` faults, `x` is the cross degree and `y` the reverse degree. -/
theorem layer_count {x y f₀ g : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hxy : ¬ (x = 3 ∧ y = 3))
    (h0 : f₀ + 3 ≤ x * (y - 1)) (hg : g + 3 ≤ (x - 1) * y) (hf : f₀ + g + 3 ≤ x * y) :
    3 ≤ (x + y - 1).choose x - f₀ ∧ 2 * (y * g) < x * ((x + y - 1).choose x - f₀ - 1) := by
  have hM := choose_ge_mul x y hy hx
  have key : 2 * y * ((x - 1) * y - 3) + x * (y + 1) < x * (x + y - 1).choose x := by
    by_cases h3 : x = 3
    · subst h3
      obtain ⟨y, rfl⟩ : ∃ z, y = z + 4 := ⟨y - 4, by omega⟩
      have e : 3 + (y + 4) - 1 = y + 6 := by omega
      rw [e]
      have h := Nat.descFactorial_eq_factorial_mul_choose (y + 6) 3
      simp [Nat.descFactorial, Nat.factorial] at h
      have e2 : (3 - 1) * (y + 4) - 3 = 2 * y + 5 := by omega
      rw [e2]
      nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
    · by_cases hl : (4 ≤ x ∧ 5 ≤ y) ∨ (5 ≤ x ∧ y = 4) ∨ (6 ≤ x ∧ y = 3)
      · have hb := choose_large hl
        generalize (x + y - 1).choose x = M at *
        obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
        have e1 : z + 1 - 1 = z := by omega
        rw [e1]
        have : 2 * y * (z * y - 3) ≤ 2 * y * (z * y) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        nlinarith
      · have : (x = 4 ∧ y = 3) ∨ (x = 5 ∧ y = 3) ∨ (x = 4 ∧ y = 4) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  generalize (x + y - 1).choose x = M at *
  obtain ⟨x, rfl⟩ : ∃ z, x = z + 3 := ⟨x - 3, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 3 := ⟨y - 3, by omega⟩
  have e1 : y + 3 - 1 = y + 2 := by omega
  have e2 : x + 3 - 1 = x + 2 := by omega
  rw [e1] at h0; rw [e2] at hg key
  have hp : f₀ + 3 ≤ M := by nlinarith
  refine ⟨by omega, ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, M = f₀ + p + 1 := ⟨M - f₀ - 1, by omega⟩
  have e3 : f₀ + p + 1 - f₀ - 1 = p := by omega
  rw [e3]
  obtain ⟨G, hG⟩ : ∃ G, (x + 2) * (y + 3) = G + 3 := ⟨(x + 2) * (y + 3) - 3, by nlinarith [Nat.sub_add_cancel (show 3 ≤ (x + 2) * (y + 3) by nlinarith)]⟩
  rw [hG] at hg key
  have e4 : G + 3 - 3 = G := by omega
  rw [e4] at key
  have hg' : g ≤ G := by omega
  -- the claim is linear in `g`, true at both ends of `0 ≤ g ≤ G`
  generalize hX : x + 3 = X at *
  generalize hY : y + 3 = Y at *
  have hG' : X * Y = G + 3 + Y := by
    rw [← hG, ← hX]; ring
  obtain ⟨K, hK⟩ : ∃ K, f₀ + p + 1 = X * Y + K := ⟨f₀ + p + 1 - X * Y, by omega⟩
  rw [hK] at key
  have hp1 : K + 2 + g ≤ p := by omega
  have hp2 := Nat.mul_le_mul_left X hp1
  have hX0 : 0 < X := by omega
  rcases Nat.le_total (2 * Y) X with h | h
  · have := Nat.mul_le_mul_right g h
    nlinarith
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have h1 : d * g ≤ d * G := Nat.mul_le_mul_left d hg'
    have h2 : 2 * (Y * g) = X * g + d * g := by rw [← mul_assoc, hd]; ring
    have h3 : 2 * Y * G = X * G + d * G := by rw [hd]; ring
    have h4 : X * (X * Y) = X * (G + 3 + Y) := by rw [hG']
    rw [h2]
    nlinarith

end Johnson30
