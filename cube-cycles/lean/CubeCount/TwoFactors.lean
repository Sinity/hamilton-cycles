import CubeCount.PropPM

/-! # Directed covers without 2-cycles

They are the ordered pairs of disjoint perfect matchings. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} {par : V → Bool}

/-- The graph without the edges of an involution. -/
def minus (Γ : SimpleGraph V) (σ : Perm V) (hσ : ∀ v, σ (σ v) = v) : SimpleGraph V where
  Adj u v := Γ.Adj u v ∧ σ u ≠ v
  symm := ⟨fun u v h => ⟨h.1.symm, fun e => h.2 (by rw [← e, hσ])⟩⟩
  loopless := ⟨fun v h => Γ.irrefl h.1⟩

instance {Γ : SimpleGraph V} [DecidableEq V] [DecidableRel Γ.Adj] {σ : Perm V}
    {hσ : ∀ v, σ (σ v) = v} : DecidableRel (minus Γ σ hσ).Adj := fun u v =>
  inferInstanceAs (Decidable (Γ.Adj u v ∧ σ u ≠ v))

theorem minus_adj {Γ : SimpleGraph V} {σ : Perm V} {hσ : ∀ v, σ (σ v) = v} {u v : V} :
    (minus Γ σ hσ).Adj u v ↔ Γ.Adj u v ∧ σ u ≠ v := Iff.rfl

/-- The permutation of a pair of matchings. -/
def pairFun (e₀ e₁ : {v : V // par v = false} ≃ {v : V // par v = true}) (v : V) : V :=
  if h : par v = false then (e₀ ⟨v, h⟩ : V) else e₁.symm ⟨v, by simpa using h⟩

theorem pairFun_false (e₀ e₁ : {v : V // par v = false} ≃ {v : V // par v = true}) {v : V}
    (h : par v = false) : pairFun e₀ e₁ v = e₀ ⟨v, h⟩ := dite_eq_left h

theorem pairFun_true (e₀ e₁ : {v : V // par v = false} ≃ {v : V // par v = true}) {v : V}
    (h : par v = true) : pairFun e₀ e₁ v = e₁.symm ⟨v, h⟩ := dite_eq_right (by simp [h])

theorem pairFun_inv (e₀ e₁ : {v : V // par v = false} ≃ {v : V // par v = true}) (v : V) :
    pairFun e₁ e₀ (pairFun e₀ e₁ v) = v := by
  cases h : par v
  · rw [pairFun_false _ _ h, pairFun_true _ _ (e₀ ⟨v, h⟩).2]; simp
  · rw [pairFun_true _ _ h, pairFun_false _ _ (e₁.symm ⟨v, h⟩).2]; simp

def pairPerm (e₀ e₁ : {v : V // par v = false} ≃ {v : V // par v = true}) : Perm V :=
  ⟨pairFun e₀ e₁, pairFun e₁ e₀, pairFun_inv e₀ e₁, pairFun_inv e₁ e₀⟩

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {par : V → Bool} {D : ℕ}

variable (Γ) in
/-- Directed covers without 2-cycles. -/
def covers₂ : Finset (Perm V) := univ.filter fun σ => ∀ v, Γ.Adj v (σ v) ∧ σ (σ v) ≠ v

theorem mem_covers₂ {σ : Perm V} : σ ∈ covers₂ Γ ↔ ∀ v, Γ.Adj v (σ v) ∧ σ (σ v) ≠ v := by
  simp [covers₂]

/-- The second matching avoids the first. -/
def rest (Γ : SimpleGraph V) (e : {v : V // par v = false} ≃ {v : V // par v = true}) :
    SimpleGraph V := minus Γ (invol e) (other_other e)

omit [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] in
theorem rest_adj {e : {v : V // par v = false} ≃ {v : V // par v = true}} {u v : V} :
    (rest Γ e).Adj u v ↔ Γ.Adj u v ∧ invol e u ≠ v := Iff.rfl

instance {e : {v : V // par v = false} ≃ {v : V // par v = true}} :
    DecidableRel (rest Γ e).Adj := fun u v =>
  inferInstanceAs (Decidable (Γ.Adj u v ∧ invol e u ≠ v))

theorem card_covers₂ (hpar : ∀ u v, Γ.Adj u v → par v = !par u) :
    (covers₂ Γ).card = ∑ e ∈ pms Γ par, (pms (rest Γ e) par).card := by
  rw [← card_sigma]
  symm
  refine card_nbij (fun p => pairPerm p.1 p.2) ?_ ?_ ?_
  · rintro ⟨e₀, e₁⟩ hp
    obtain ⟨h0, h1⟩ := mem_sigma.mp hp
    have h0 := mem_pms.mp h0
    have h1 := mem_pms.mp h1
    simp only at h0 h1
    refine mem_covers₂.mpr fun v => ?_
    change Γ.Adj v (pairFun e₀ e₁ v) ∧ pairFun e₀ e₁ (pairFun e₀ e₁ v) ≠ v
    cases h : par v
    · rw [pairFun_false _ _ h]
      refine ⟨h0 ⟨v, h⟩, ?_⟩
      rw [pairFun_true _ _ (e₀ ⟨v, h⟩).2]
      intro e
      have h2 := (h1 ⟨v, h⟩).2
      rw [invol_false e₀ h] at h2
      refine h2 ?_
      have h3 : e₁.symm (e₀ ⟨v, h⟩) = ⟨v, h⟩ := Subtype.ext e
      rw [← h3, Equiv.apply_symm_apply, h3]
    · rw [pairFun_true _ _ h]
      have h2 := h1 (e₁.symm ⟨v, h⟩)
      rw [Equiv.apply_symm_apply] at h2
      refine ⟨h2.1.symm, ?_⟩
      rw [pairFun_false _ _ (e₁.symm ⟨v, h⟩).2]
      have h3 := h2.2
      rwa [invol_false e₀ (e₁.symm ⟨v, h⟩).2] at h3
  · rintro ⟨e₀, e₁⟩ _ ⟨e₀', e₁'⟩ _ h
    have h0 : e₀ = e₀' := by
      ext a
      have := congrArg (fun σ : Perm V => σ a) h
      change pairFun e₀ e₁ a = pairFun e₀' e₁' a at this
      rwa [pairFun_false _ _ a.2, pairFun_false _ _ a.2] at this
    have h1 : e₁ = e₁' := by
      rw [← e₁.symm_symm, ← e₁'.symm_symm]
      congr 1
      ext a
      have := congrArg (fun σ : Perm V => σ a) h
      change pairFun e₀ e₁ a = pairFun e₀' e₁' a at this
      rwa [pairFun_true _ _ a.2, pairFun_true _ _ a.2] at this
    rw [h0, h1]
  · intro σ hσ
    have hσ := mem_covers₂.mp hσ
    have p1 : ∀ v, par (σ v) = !par v := fun v => hpar _ _ (hσ v).1
    have p2 : ∀ v, par (σ⁻¹ v) = !par v := fun v => by
      have := p1 (σ⁻¹ v); rw [ap_inv] at this; rw [this, Bool.not_not]
    let e₀ : {v : V // par v = false} ≃ {v : V // par v = true} :=
      ⟨fun a => ⟨σ a, by rw [p1, a.2]; rfl⟩, fun b => ⟨σ⁻¹ b, by rw [p2, b.2]; rfl⟩,
        fun a => Subtype.ext (inv_ap σ a), fun b => Subtype.ext (ap_inv σ b)⟩
    let e₁ : {v : V // par v = false} ≃ {v : V // par v = true} :=
      ⟨fun a => ⟨σ⁻¹ a, by rw [p2, a.2]; rfl⟩, fun b => ⟨σ b, by rw [p1, b.2]; rfl⟩,
        fun a => Subtype.ext (ap_inv σ a), fun b => Subtype.ext (inv_ap σ b)⟩
    refine ⟨⟨e₀, e₁⟩, mem_sigma.mpr ⟨mem_pms.mpr fun a => (hσ a).1, mem_pms.mpr fun a => ?_⟩, ?_⟩
    · refine rest_adj.mpr ⟨?_, ?_⟩
      · have := (hσ (σ⁻¹ (a : V))).1.symm
        rwa [ap_inv] at this
      · rw [invol_false e₀ a.2]
        intro h
        have h2 := (hσ (a : V)).2
        have h3 : σ (a : V) = σ⁻¹ a := h
        rw [h3, ap_inv] at h2
        exact h2 rfl
    · ext v
      change pairFun e₀ e₁ v = σ v
      cases h : par v
      · rw [pairFun_false _ _ h]; rfl
      · rw [pairFun_true _ _ h]; rfl

theorem rest_cubeLike (h : CubeLike Γ par D) (hq : ∃ (q : ℕ) (φ : V → Fin q → Bool),
    q ≤ 4 * (D - 1) ∧ Function.Injective φ ∧ ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a))
    {e : {v : V // par v = false} ≃ {v : V // par v = true}} (he : e ∈ pms Γ par) :
    CubeLike (rest Γ e) par (D - 1) := by
  have h1 : ∀ v, Γ.Adj v (invol e v) := by
    intro v
    have he := mem_pms.mp he
    cases hv : par v
    · rw [invol_false e hv]; exact he ⟨v, hv⟩
    · rw [invol_true e hv]
      have := he (e.symm ⟨v, hv⟩)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
  refine ⟨fun v => ?_, fun u v h' => h.bip u v h'.1, fun a b hab => ?_, ?_⟩
  · have : (univ.filter fun u => (rest Γ e).Adj v u) =
        (univ.filter fun u => Γ.Adj v u).erase (invol e v) := by
      ext u
      simp only [rest_adj, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
    rw [this, card_erase_of_mem (by simpa using h1 v), h.reg]
  · refine le_trans (card_le_card fun u hu => ?_) (h.co a b hab)
    obtain ⟨a1, a2⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, a1.1, a2.1⟩
  · obtain ⟨q, φ, h2, h3, h4⟩ := hq
    exact ⟨q, φ, h2, h3, fun a b hab => h4 a b hab.1⟩

/-- Proposition 2.1 with a power of the degree. -/
theorem pm_upper' [Nonempty V] (h : CubeLike Γ par D) (hD : 3 ≤ D) :
    ((pms Γ par).card : ℝ) ≤ Real.exp (Fintype.card V / 2 * ((D - 1) * Real.log (D - 1) -
      (D - 2) * Real.log D + 2 ^ 29 * ((D : ℝ) - 1) ^ (-(11 / 10) : ℝ))) := by
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hκ0 : (0 : ℝ) < D - 1 := by linarith
  rcases Nat.eq_zero_or_pos (pms Γ par).card with h0 | h0
  · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
  have hu : 0 < ((D : ℝ) - 1) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hκ0 _
  have h1 := pm_upper h hD rfl hu (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num) h0
  have h2 : (((D : ℝ) - 1) ^ (1 / 20 : ℝ)) ^ 22 = ((D : ℝ) - 1) ^ (11 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  have h3 : 2 ^ 29 / ((D : ℝ) - 1) ^ (11 / 10 : ℝ) =
      2 ^ 29 * ((D : ℝ) - 1) ^ (-(11 / 10) : ℝ) := by
    rw [Real.rpow_neg hκ0.le]; ring
  rw [h2, h3] at h1
  exact (Real.log_le_iff_le_exp (by exact_mod_cast h0)).mp h1

theorem schrijver_sum {D : ℝ} (hD : 4 ≤ D) :
    (D - 1) * Real.log (D - 1) - (D - 2) * Real.log D +
      ((D - 2) * Real.log (D - 2) - (D - 3) * Real.log (D - 1)) ≤
        2 * (Real.log D - 1) + 4 / D ^ 2 := by
  have h1 : Real.log (D - 2) ≤ Real.log D - 2 / (D - 1) := by
    have h := Real.le_log_one_add_of_nonneg (show 0 ≤ 2 / (D - 2) by
      exact div_nonneg (by norm_num) (by linarith))
    have e1 : 1 + 2 / (D - 2) = D / (D - 2) := by
      have : D - 2 ≠ 0 := by linarith
      field_simp; ring
    have e2 : 2 * (2 / (D - 2)) / (2 / (D - 2) + 2) = 2 / (D - 1) := by
      have a0 : D - 2 ≠ 0 := by linarith
      have a1 : D - 1 ≠ 0 := by linarith
      have a2 : 2 / (D - 2) + 2 = 2 * (D - 1) / (D - 2) := by field_simp; ring
      rw [a2]; field_simp
    rw [e1, e2, Real.log_div (by linarith) (by linarith)] at h
    linarith
  have h2 : Real.log (D - 1) ≤ Real.log D - 2 / (2 * D - 1) := by
    have h := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / (D - 1) by
      exact div_nonneg (by norm_num) (by linarith))
    have e1 : 1 + 1 / (D - 1) = D / (D - 1) := by
      have : D - 1 ≠ 0 := by linarith
      field_simp; ring
    have e2 : 2 * (1 / (D - 1)) / (1 / (D - 1) + 2) = 2 / (2 * D - 1) := by
      have a0 : D - 1 ≠ 0 := by linarith
      have a1 : 2 * D - 1 ≠ 0 := by linarith
      have a2 : 1 / (D - 1) + 2 = (2 * D - 1) / (D - 1) := by field_simp; ring
      rw [a2]; field_simp
    rw [e1, e2, Real.log_div (by linarith) (by linarith)] at h
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D - 2 by linarith)
  have h4 : (D - 2) * (2 / (D - 1)) + 2 * (2 / (2 * D - 1)) ≥ 2 - 4 / D ^ 2 := by
    have a1 : (D - 2) * (2 / (D - 1)) + 2 * (2 / (2 * D - 1)) =
        2 - 2 / ((D - 1) * (2 * D - 1)) := by
      have a0 : D - 1 ≠ 0 := by linarith
      have b0 : 2 * D - 1 ≠ 0 := by linarith
      rw [eq_sub_iff_add_eq, mul_div_assoc', mul_div_assoc', div_add_div _ _ a0 b0, ← add_div,
        div_eq_iff (mul_ne_zero a0 b0)]
      ring
    have a2 : 2 / ((D - 1) * (2 * D - 1)) ≤ 4 / D ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
      nlinarith
    rw [a1]; linarith
  nlinarith

/-- **Upper bound for directed covers without 2-cycles.** -/
theorem covers₂_upper [Nonempty V] (h : CubeLike Γ par D) (hD : 4 ≤ D)
    (hq : ∃ (q : ℕ) (φ : V → Fin q → Bool), q ≤ 4 * (D - 1) ∧ Function.Injective φ ∧
      ∀ a b, Γ.Adj a b → ∃ i, φ b = flip i (φ a)) :
    ((covers₂ Γ).card : ℝ) ≤ Real.exp (Fintype.card V *
      (Real.log D - 1 + 2 ^ 32 * (D : ℝ) ^ (-(11 / 10) : ℝ))) := by
  have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hc : ((D - 1 : ℕ) : ℝ) = D - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have h1 := pm_upper' h (by omega)
  have h2 : ∀ e ∈ pms Γ par, ((pms (rest Γ e) par).card : ℝ) ≤ Real.exp (N / 2 *
      ((D - 2) * Real.log (D - 2) - (D - 3) * Real.log (D - 1) +
        2 ^ 29 * ((D : ℝ) - 2) ^ (-(11 / 10) : ℝ))) := by
    intro e he
    have h3 := pm_upper' (rest_cubeLike h hq he) (by omega)
    rw [hc] at h3
    refine h3.trans_eq ?_
    rw [show (D : ℝ) - 1 - 1 = D - 2 by ring, show (D : ℝ) - 1 - 2 = D - 3 by ring]
  rw [card_covers₂ h.bip, Nat.cast_sum]
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  have h4 := schrijver_sum hD'
  -- the powers
  set p := (D : ℝ) ^ (-(11 / 10) : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos (by linarith) _
  have b1 : ((D : ℝ) / 2) ^ (-(11 / 10) : ℝ) ≤ 4 * p := by
    rw [Real.div_rpow (by linarith) (by norm_num), hp, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hp0.le
    rw [← Real.rpow_neg (by norm_num), neg_neg]
    calc (2 : ℝ) ^ (11 / 10 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have anti : ∀ y : ℝ, D / 2 ≤ y → y ^ (-(11 / 10) : ℝ) ≤ 4 * p := fun y hy =>
    (Real.rpow_le_rpow_of_nonpos (by linarith) hy (by norm_num)).trans b1
  have b2 := anti (D - 1) (by linarith)
  have b3 := anti (D - 2) (by linarith)
  have b4 : 4 / (D : ℝ) ^ 2 ≤ 4 * p := by
    rw [hp, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hN0 : 0 ≤ N := by positivity
  calc _ = N / 2 * (((D - 1) * Real.log (D - 1) - (D - 2) * Real.log D +
          ((D - 2) * Real.log (D - 2) - (D - 3) * Real.log (D - 1))) +
          2 ^ 29 * (((D : ℝ) - 1) ^ (-(11 / 10) : ℝ) + ((D : ℝ) - 2) ^ (-(11 / 10) : ℝ))) := by ring
    _ ≤ N / 2 * ((2 * (Real.log D - 1) + 4 * p) + 2 ^ 29 * (4 * p + 4 * p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = N * (Real.log D - 1 + (2 + 2 ^ 31) * p) := by ring
    _ ≤ N * (Real.log D - 1 + 2 ^ 32 * p) := by gcongr; norm_num

end
end CubeCount
