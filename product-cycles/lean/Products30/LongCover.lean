import Products30.Long

/-!
# A cover by long cycles: the theorem
-/

namespace ProductCycles
open Finset SimpleGraph

theorem long_cover_ordered {A : Type*} [Fintype A] [LinearOrder A] {F : SimpleGraph A} {m : ℕ}
    (hm : 5 ≤ m) (hF : F.Connected) (hA : Admissible F) (hk : Fintype.card A ≤ m) {h : ℕ}
    (hh : 2 ≤ h) {V : Fin h ⊕ Fin h → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {H : ∀ i, SimpleGraph (V i)} {ρ : Fin h ⊕ Fin h → ℝ} {ε l η : ℝ} (hH : ∀ i, Good (ρ i) (H i))
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ ε) (hε : ε < 1) (hl : ∏ i, ρ i ≤ l)
    (hlm : (4 * m - 11) * l ≤ 1 - η)
    (hη : ((2 ^ h : ℕ) : ℝ) ^ 2 * ((1 + ε) ^ (2 * h) - 1) ≤ η) :
    ∃ π : Equiv.Perm (A × ∀ i, V i), (∀ v, (F □ boxPi H).Adj v (π v)) ∧
      ∀ v, 2 ^ h - 2 ≤ #{w | π.SameCycle v w} := by
  classical
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hne : NeZero (2 ^ h) := ⟨by omega⟩
  have hn : 2 ∣ 2 ^ h := dvd_pow_self 2 (by omega)
  obtain ⟨γ, g1, g2, g3⟩ := exists_gray hh
  obtain ⟨z, z1, z2, z3, z4, -, -⟩ := signed_weights hF hA hm hk
  have z0 : ∀ i, z i i = 0 := fun i => by
    by_contra h0; exact (z2 i i h0).ne rfl
  choose σ W w1 w2 w3 w4 w5 using hH
  have hρ1 : ∀ i, ρ i < 1 := fun i => (hρ i).2.trans_lt hε
  have hD : ∀ i x, 0 < ∑ y, W i x y := fun i x => by
    have := (abs_le.1 (w5 i x)).2; linarith [hρ1 i]
  -- the relation
  let lab : (∀ i, V i) → Lab (2 ^ h) := fun y => pos γ fun i => σ i (y i)
  let Q : A × (∀ i, V i) → A × (∀ i, V i) → Prop := fun v v' =>
    (v.1 = v'.1 ∧ (boxPi H).Adj v.2 v'.2 ∧ Arc (lab v.2) (lab v'.2)) ∨
    (v.2 = v'.2 ∧ F.Adj v.1 v'.1 ∧ Dir hn (lab v.2) v.1 v'.1)
  have hall : ∃ π : Equiv.Perm (A × ∀ i, V i), ∀ v, Q v (π v) := by
    refine hall_perm Q fun S N hN => ?_
    let s : ∀ i, V i × V i → Bool → ℝ := fun i => share (σ i) (W i)
    have hs : ∀ i y, ∑ e : V i × V i, ∑ b, (if ed e b = y then s i e b else 0) = 1 := fun i y =>
      share_sum (hD i) (w3 i) (fun x y hxy => w1 i x y (w4 i x y hxy)) y
    have count : ∀ X : Finset (A × ∀ i, V i), (#X : ℝ) = ∑ f : ∀ i, V i × V i, ∑ a,
        ∑ b : Fin h ⊕ Fin h → Bool, (∏ i, s i (f i) (b i)) *
          if (a, fun i => ed (f i) (b i)) ∈ X then 1 else 0 := by
      intro X
      have e1 : (#X : ℝ) = ∑ a, ∑ y : ∀ i, V i, if (a, y) ∈ X then 1 else 0 := by
        rw [← Fintype.sum_prod_type (f := fun v => if v ∈ X then (1 : ℝ) else 0)]; simp
      rw [e1]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun a _ => (sum_boxes s hs fun y => if (a, y) ∈ X then 1 else 0).symm
    have main : (#S : ℝ) ≤ #N := by
      rw [count S, count N]
      refine sum_le_sum fun f _ => ?_
      let β : Fin h ⊕ Fin h → ℝ := fun i => dev (W i) (f i)
      let C : ℝ := ∏ i, cof (σ i) (W i) (f i)
      have hs' : ∀ b : Fin h ⊕ Fin h → Bool, ∏ i, s i (f i) (b i) =
          C * ∏ i, (1 + β i * bs (b i)) := fun b => by
        simp only [s, C, β, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => share_eq (hD i) _ _
      simp only [hs', mul_assoc, ← mul_sum]
      have wp0 : ∀ i, 0 ≤ wp (σ i) (W i) (f i) := fun i => by
        unfold wp; split_ifs
        · exact w2 i _ _
        · exact le_rfl
      have hcof : ∀ i, 0 ≤ cof (σ i) (W i) (f i) := fun i => by
        unfold cof
        have := hD i (f i).1
        have := hD i (f i).2
        have := wp0 i
        positivity
      by_cases hC : C = 0
      · rw [hC, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hcof i)
      have hf : ∀ i, (σ i (f i).1 = false ∧ σ i (f i).2 = true) ∧ (H i).Adj (f i).1 (f i).2 := by
        intro i
        have h1 : cof (σ i) (W i) (f i) ≠ 0 := prod_ne_zero_iff.1 hC i (mem_univ i)
        have h2 : wp (σ i) (W i) (f i) ≠ 0 := fun h => h1 (by simp [cof, h])
        unfold wp at h2
        by_cases h3 : σ i (f i).1 = false ∧ σ i (f i).2 = true
        · rw [ite_eq_left h3] at h2; exact ⟨h3, w4 i _ _ h2⟩
        · rw [ite_eq_right h3] at h2; exact absurd rfl h2
      have hed : ∀ i b, σ i (ed (f i) b) = b := fun i b => by
        cases b
        · simpa [ed] using (hf i).1.1
        · simpa [ed] using (hf i).1.2
      let pt : Lab (2 ^ h) → ∀ i, V i := fun x i => ed (f i) ((pos γ).symm x i)
      have hpt : ∀ x, lab (pt x) = x := fun x => by simp only [lab, pt, hed]; simp
      let w : Lab (2 ^ h) → ℝ := fun x => ∏ i, (1 + β i * bs ((pos γ).symm x i))
      let R : Finset (A × ∀ i, V i) → Finset (A × Lab (2 ^ h)) := fun X =>
        univ.filter fun v => (v.1, pt v.2) ∈ X
      have trans : ∀ X : Finset (A × ∀ i, V i), ∑ a, ∑ b : Fin h ⊕ Fin h → Bool,
          (∏ i, (1 + β i * bs (b i))) * (if (a, fun i => ed (f i) (b i)) ∈ X then 1 else 0) =
          ∑ v ∈ R X, w v.2 := by
        intro X
        simp only [R]
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp (pos γ).symm]
        refine sum_congr rfl fun x _ => ?_
        simp only [mul_ite, mul_one, mul_zero]; rfl
      rw [trans, trans]
      have hβ : ∀ i, |β i| ≤ ρ i := fun i => dev_le (hρ1 i) (w5 i) _
      obtain ⟨b1, b2⟩ := box_weights hh hn g3 β fun i => (hβ i).trans (hρ i).2
      refine box_cut hn h4 z1 z0 z3 z4 b1 b2 ?_ hη (R S) (R N) fun v hv v' hvv' => ?_
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hlm
        rw [abs_prod]
        exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hβ i).trans hl
      · refine mem_filter.2 ⟨mem_univ _, hN _ (mem_filter.1 hv).2 _ ?_⟩
        rcases hvv' with ⟨e, ha⟩ | ⟨e, hz, hd⟩
        · refine Or.inl ⟨e, ?_, by simp only [hpt]; exact ha⟩
          have ha' : Arc (pos γ ((pos γ).symm v.2)) (pos γ ((pos γ).symm v'.2)) := by simpa using ha
          obtain ⟨i, f1, f2⟩ := arc_flip g1 g2 ha'
          refine ⟨i, ?_, fun j hj => by simp only [pt, f2 j hj]⟩
          simp only [pt, f1]
          cases (pos γ).symm v.2 i
          · simpa [ed] using (hf i).2
          · simpa [ed] using (hf i).2.symm
        · exact Or.inr ⟨by rw [e], z2 _ _ hz, by simp only [hpt]; exact hd⟩
    exact_mod_cast main
  obtain ⟨π, hπ⟩ := hall
  refine ⟨π, fun v => ?_, fun v => ?_⟩
  · rw [boxProd_adj]
    rcases hπ v with ⟨e, h1, -⟩ | ⟨e, h1, -⟩
    · exact Or.inr ⟨h1, e⟩
    · exact Or.inl ⟨h1, e⟩
  · refine long_cycles h4 π (fun v => lab v.2) (fun v => (#{a | a < v.1} : ℤ))
      (fun x => cls hn x.1 = 0) (fun v => ?_) v
    have mono : ∀ a a' : A, a < a' → (#{x | x < a} : ℤ) < #{x | x < a'} := fun a a' ha => by
      have : #{x | x < a} < #{x | x < a'} := by
        refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
        · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.trans ha⟩
        · exact lt_irrefl a (mem_filter.1 (hs (mem_filter.2 ⟨mem_univ _, ha⟩))).2
      exact_mod_cast this
    rcases hπ v with ⟨-, -, h1⟩ | ⟨e, -, h1⟩
    · exact Or.inl h1
    · refine Or.inr ⟨by rw [e], ?_⟩
      unfold Dir at h1
      split_ifs at h1 with hc
      · exact Or.inl ⟨hc, mono _ _ h1⟩
      · exact Or.inr ⟨hc, mono _ _ h1⟩

/-- `long_cover_ordered` without an order. -/
theorem long_cover {A : Type*} [Fintype A] [DecidableEq A] {F : SimpleGraph A} {m : ℕ}
    (hm : 5 ≤ m) (hF : F.Connected) (hA : Admissible F) (hk : Fintype.card A ≤ m) {h : ℕ}
    (hh : 2 ≤ h) {V : Fin h ⊕ Fin h → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {H : ∀ i, SimpleGraph (V i)} {ρ : Fin h ⊕ Fin h → ℝ} {ε l η : ℝ} (hH : ∀ i, Good (ρ i) (H i))
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ ε) (hε : ε < 1) (hl : ∏ i, ρ i ≤ l)
    (hlm : (4 * m - 11) * l ≤ 1 - η)
    (hη : ((2 ^ h : ℕ) : ℝ) ^ 2 * ((1 + ε) ^ (2 * h) - 1) ≤ η) :
    ∃ π : Equiv.Perm (A × ∀ i, V i), (∀ v, (F □ boxPi H).Adj v (π v)) ∧
      ∀ v, 2 ^ h - 2 ≤ #{w | π.SameCycle v w} := by
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  obtain ⟨π, h1, h2⟩ := long_cover_ordered hm hF (by convert hA) hk hh hH hρ hε hl hlm hη
  exact ⟨π, h1, fun v => by convert h2 v⟩

end ProductCycles
