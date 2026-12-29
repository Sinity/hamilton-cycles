import Mathlib

/-!
# The cyclic reflected Gray code

`gray t i` is the exclusive or of the binary digits `i` and `i + 1` of `t`.
-/

namespace ProductCycles
open Finset

def gray (t i : ℕ) : Bool := xor (t.testBit i) (t.testBit (i + 1))

theorem gray_succ (t : ℕ) : ∃ k, ∀ i, gray (t + 1) i = if i = k then !gray t i else gray t i := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · refine ⟨0, fun i => ?_⟩
      have h : ∀ j, (2 * s + 1).testBit (j + 1) = (2 * s).testBit (j + 1) := fun j => by
        rw [Nat.testBit_add_one, Nat.testBit_add_one]; congr 1; omega
      cases i with
      | zero => simp [gray, h, Nat.testBit_zero]
      | succ i => simp [gray, h]
    · obtain ⟨k, hk⟩ := ih s (by omega)
      refine ⟨k + 1, fun i => ?_⟩
      have h1 : ∀ j, (2 * s + 1 + 1).testBit (j + 1) = (s + 1).testBit j := fun j => by
        rw [Nat.testBit_add_one]; congr 1; omega
      have h2 : ∀ j, (2 * s + 1).testBit (j + 1) = s.testBit j := fun j => by
        rw [Nat.testBit_add_one]; congr 1; omega
      cases i with
      | zero =>
        have h3 : (2 * s + 1 + 1).testBit 0 = false := by simp [Nat.testBit_zero]; omega
        have h4 : (2 * s + 1).testBit 0 = true := by simp [Nat.testBit_zero]
        have h5 : (s + 1).testBit 0 = !s.testBit 0 := by
          simp only [Nat.testBit_zero]
          rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h, Nat.add_mod]
        simp only [gray, h1, h2, h3, h4, h5]
        simp
      | succ i =>
        have := hk i
        simp only [gray, h1, h2] at this ⊢
        simpa using this

theorem gray_ge {h t : ℕ} (ht : t < 2 ^ h) {i : ℕ} (hi : h ≤ i) : gray t i = false := by
  have key : ∀ j, h ≤ j → t.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by norm_num) hj))
  simp [gray, key i hi, key (i + 1) (by omega)]

theorem gray_injective {h s t : ℕ} (hs : s < 2 ^ h) (ht : t < 2 ^ h)
    (e : ∀ i < h, gray s i = gray t i) : s = t := by
  have key : ∀ k i, i + k = h → s.testBit i = t.testBit i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    | succ k ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 := e i (by omega)
      unfold gray at h2
      rw [h1] at h2
      revert h2
      cases s.testBit i <;> cases t.testBit i <;> cases t.testBit (i + 1) <;> simp
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases le_or_gt h i with hi | hi
  · rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by norm_num) hi))]
  · exact key (h - i) i (by omega)

/-- The sign of a bit. -/
def bs (b : Bool) : ℝ := if b then -1 else 1

theorem bs_xor (a b : Bool) : bs (xor a b) = bs a * bs b := by cases a <;> cases b <;> simp [bs]
theorem bs_not (a : Bool) : bs (!a) = -bs a := by cases a <;> simp [bs]
theorem bs_mul_self (a : Bool) : bs a * bs a = 1 := by cases a <;> simp [bs]
theorem bs_abs (a : Bool) : |bs a| = 1 := by cases a <;> simp [bs]

theorem gray_parity {h t : ℕ} (ht : t < 2 ^ h) : ∏ i : Fin h, bs (gray t i) = (-1) ^ t := by
  have key : ∀ k, ∏ i ∈ range k, bs (gray t i) = bs (t.testBit 0) * bs (t.testBit k) := by
    intro k
    induction k with
    | zero => simp [bs_mul_self]
    | succ k ih =>
      rw [prod_range_succ, ih, gray, bs_xor]
      linear_combination bs (t.testBit 0) * bs (t.testBit (k + 1)) * bs_mul_self (t.testBit k)
  rw [Fin.prod_univ_eq_prod_range (fun i => bs (gray t i)) h, key,
    Nat.testBit_lt_two_pow ht, Nat.testBit_zero]
  rcases Nat.even_or_odd t with h' | h'
  · rw [h'.neg_one_pow]; simp [bs, Nat.even_iff.1 h']
  · rw [h'.neg_one_pow]; simp [bs, Nat.odd_iff.1 h']

/-- Two words differ in exactly one place. -/
def Flip {I : Type*} (x y : I → Bool) : Prop := ∃ i, y i = !x i ∧ ∀ j, j ≠ i → y j = x j

/-- The Gray code as a bijection from the cyclic group. -/
theorem exists_gray {h : ℕ} (hh : 2 ≤ h) : ∃ γ : ZMod (2 ^ h) ≃ (Fin h → Bool),
    (∀ t, Flip (γ t) (γ (t + 1))) ∧ Flip (γ 0) (γ 3) ∧ ∀ t, ∏ i, bs (γ t i) = (-1) ^ t.val := by
  have h4 : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have : NeZero (2 ^ h) := ⟨by omega⟩
  let g : ZMod (2 ^ h) → (Fin h → Bool) := fun t i => gray t.val i
  have hg : Function.Injective g := fun s t e =>
    ZMod.val_injective _ (gray_injective (ZMod.val_lt s) (ZMod.val_lt t) fun i hi =>
      congrFun e ⟨i, hi⟩)
  have hb : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨hg, ?_⟩
    rw [ZMod.card]; simp
  refine ⟨Equiv.ofBijective g hb, fun t => ?_, ?_, fun t => gray_parity (ZMod.val_lt t)⟩
  · change Flip (g t) (g (t + 1))
    have hv : (t + 1).val = (t.val + 1) % 2 ^ h := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ h)]
    have ht := ZMod.val_lt t
    by_cases hw : t.val + 1 = 2 ^ h
    · have hv0 : (t + 1).val = 0 := by rw [hv, hw, Nat.mod_self]
      have hbit : ∀ i, t.val.testBit i = decide (i < h) := fun i => by
        rw [show t.val = 2 ^ h - 1 by omega, Nat.testBit_two_pow_sub_one]
      refine ⟨⟨h - 1, by omega⟩, ?_, fun j hj => ?_⟩
      · simp only [g, hv0, gray, hbit]
        simp; omega
      · have : j.val ≠ h - 1 := fun e => hj (Fin.ext e)
        have h1 := j.2
        simp only [g, hv0, gray, hbit]
        have h2 : j.val + 1 < h := by omega
        simp [h2]
    · have hv1 : (t + 1).val = t.val + 1 := by rw [hv, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨k, hk⟩ := gray_succ t.val
      have hkh : k < h := by
        by_contra hk'
        have e1 := hk k
        rw [ite_eq_left rfl, gray_ge ht (by omega),
          gray_ge (h := h) (t := t.val + 1) (by omega) (by omega)] at e1
        exact absurd e1 (by simp)
      refine ⟨⟨k, hkh⟩, ?_, fun j hj => ?_⟩
      · simp only [g, hv1]; rw [hk]; simp
      · simp only [g, hv1]; rw [hk, ite_eq_right fun e => hj (Fin.ext e)]
  · change Flip (g 0) (g 3)
    have hv : (3 : ZMod (2 ^ h)).val = 3 := by
      have : ((3 : ℕ) : ZMod (2 ^ h)).val = 3 := ZMod.val_cast_of_lt (by omega)
      exact_mod_cast this
    have h3 : ∀ i, gray 3 i = decide (i = 1) := by
      intro i
      rcases i with _ | _ | i
      · decide
      · decide
      · have : ∀ j, (3 : ℕ).testBit (j + 2) = false := fun j =>
          Nat.testBit_lt_two_pow (by
            calc 3 < 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [gray, this]
    have h0 : ∀ i, gray 0 i = false := fun i => by simp [gray]
    refine ⟨⟨1, by omega⟩, ?_, fun j hj => ?_⟩
    · simp only [g, hv, ZMod.val_zero]; rw [h3, h0]; simp
    · simp only [g, hv, ZMod.val_zero]; rw [h3, h0]
      simpa using fun e => hj (Fin.ext e)

end ProductCycles
