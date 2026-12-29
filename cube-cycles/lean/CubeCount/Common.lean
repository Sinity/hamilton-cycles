import CubeCount.SwitchCount
import CubeCount.TwoFactors
import CubeCount.Opposite
import CubeCount.Growth

/-! # Three counts for the switching bound

`common_rare`: few covers have many edges in common with a given one. `card_mat_le`: the number of
`k`-matchings. `many_cycles_transfer`: covers of the prism are covers of the next cube. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

theorem common_rare {p : ℕ} (σ : Perm (Fin p → Bool)) (a : ℕ)
    (F : Finset (Perm (Fin p → Bool))) (hF : F ⊆ covers₂ (cube p)) :
    (#{σ' ∈ F | a < (edges σ ∩ edges σ').card} : ℝ) ≤
      ((2 ^ p).choose a : ℕ) * Real.exp (a * (Real.log 2 / 2) + (2 ^ p - a) * G p) := by
  classical
  have good : ∀ σ' ∈ F, Good σ' := fun σ' h v => (mem_covers₂.mp (hF h) v).2
  let s : Finset (Fin p → Bool) → (Fin p → Bool) → Finset (Fin p → Bool) := fun A v =>
    if v ∈ A then {σ v, σ⁻¹ v} else univ.filter fun w => (cube p).Adj v w
  have sub : {σ' ∈ F | a < (edges σ ∩ edges σ').card} ⊆ (powersetCard a univ).biUnion fun A =>
      univ.filter fun σ' : Perm (Fin p → Bool) => ∀ v, σ' v ∈ s A v := by
    intro σ' h
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    set B := univ.filter fun v => s(v, σ' v) ∈ edges σ with hB
    have h3 : (edges σ ∩ edges σ').card ≤ B.card := by
      refine (card_le_card (t := B.image fun v => s(v, σ' v)) fun e he => ?_).trans card_image_le
      obtain ⟨e1, e2⟩ := mem_inter.mp he
      obtain ⟨v, _, rfl⟩ := mem_image.mp e2
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, e1⟩, rfl⟩
    obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (h2.le.trans h3)
    refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, cA⟩, mem_filter.mpr
      ⟨mem_univ _, fun v => ?_⟩⟩
    by_cases hv : v ∈ A
    · simp only [s, hv, ite_true, mem_insert, mem_singleton]
      rcases mem_edges.mp (mem_filter.mp (hA hv)).2 with h4 | h4
      · exact Or.inl h4.symm
      · exact Or.inr (Perm.inv_eq_iff_eq.mpr h4.symm).symm
    · simp only [s, hv, ite_false, mem_filter, mem_univ, true_and]
      exact (mem_covers₂.mp (hF h1) v).1
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have key : ∀ A ∈ powersetCard a (univ : Finset (Fin p → Bool)),
      (#{σ' : Perm (Fin p → Bool) | ∀ v, σ' v ∈ s A v} : ℝ) ≤
        Real.exp (a * (Real.log 2 / 2) + (2 ^ p - a) * G p) := by
    intro A hA
    have cA := (mem_powersetCard.mp hA).2
    refine (card_lists_le _).trans (Real.exp_le_exp.mpr ?_)
    have h1 : ∀ v, G (s A v).card ≤ if v ∈ A then Real.log 2 / 2 else G p := by
      intro v
      by_cases hv : v ∈ A
      · simp only [s, hv, ite_true]
        refine (G_mono card_le_two).trans (le_of_eq ?_)
        simp [G, Nat.factorial]
      · simp only [s, hv, ite_false]
        rw [card_nbrs]
    refine (sum_le_sum fun v _ => h1 v).trans (le_of_eq ?_)
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h2 : (univ.filter fun v => v ∈ A) = A := by ext; simp
    have h3 : (univ.filter fun v => v ∉ A) = Aᶜ := by ext; simp
    rw [h2, h3, card_compl, Nat.cast_sub (card_le_univ _), card_cube, cA]
    push_cast; rfl
  refine (sum_le_card_nsmul _ _ _ key).trans_eq ?_
  rw [card_powersetCard, card_univ, card_cube, nsmul_eq_mul]

theorem card_mat_le (p k : ℕ) :
    ((mat (cube p) k).card : ℝ) ≤ ((2 : ℝ) ^ p * p / 2) ^ k / k.factorial := by
  classical
  have h1 : 2 * (cube p).edgeFinset.card = 2 ^ p * p := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have : ∀ v, (cube p).degree v = p := fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Eq.trans ?_ (card_nbrs v)
      congr 1; ext w; simp
    rw [sum_congr rfl fun v _ => this v, sum_const, card_univ, card_cube, smul_eq_mul]
  have h2 : mat (cube p) k ⊆ powersetCard k (cube p).edgeFinset := by
    intro M hM
    obtain ⟨m1, m2, _⟩ := mem_mat.mp hM
    exact mem_powersetCard.mpr ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (m2 e he), m1⟩
  have h3 := (Nat.cast_le (α := ℝ)).mpr (card_le_card h2)
  rw [card_powersetCard] at h3
  refine h3.trans ((Nat.choose_le_pow_div _ _).trans (le_of_eq ?_))
  congr 2
  have : ((2 * (cube p).edgeFinset.card : ℕ) : ℝ) = ((2 ^ p * p : ℕ) : ℝ) := by rw [h1]
  push_cast at this
  linarith

theorem factors_congr {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (e : W ≃ W') (τ : Perm W) : τ.cycleFactorsFinset.card ≤ (e.permCongr τ).cycleFactorsFinset.card := by
  classical
  refine card_le_card_of_injOn (fun c => e.permCongr c) ?_ (e.permCongr.injective.injOn)
  intro c hc
  obtain ⟨h1, h2⟩ := mem_cycleFactorsFinset_iff.mp hc
  refine mem_cycleFactorsFinset_iff.mpr ⟨?_, fun x hx => ?_⟩
  · obtain ⟨x, h3, h4⟩ := h1
    refine ⟨e x, ?_, fun y hy => ?_⟩
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact fun h => h3 (e.injective h)
    · obtain ⟨y, rfl⟩ := e.surjective y
      refine sameCycle_congr e (h4 fun h => hy ?_)
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, h]
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, h2 x ?_]
    rw [mem_supportFinset_iff, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hx
    exact mem_supportFinset_iff.mpr fun h => hx (by rw [h])

theorem many_cycles_transfer (p m : ℕ) :
    {τ : Perm ((Fin p → Bool) × Bool) | (∀ w, prism (cube p) w (τ w)) ∧ Good τ ∧
      m < τ.cycleFactorsFinset.card}.ncard ≤
      #{σ ∈ covers₂ (cube (p + 1)) | m < σ.cycleFactorsFinset.card} := by
  classical
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun τ => (prismEquiv p).permCongr τ) ?_
    ((prismEquiv p).permCongr.injective.injOn) (Set.toFinite _)
  rintro τ ⟨h1, h2, h3⟩
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_covers₂.mpr fun v => ?_, h3.trans_le (factors_congr _ _)⟩)
  obtain ⟨w, rfl⟩ := (prismEquiv p).surjective v
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨prismEquiv_adj (h1 w), fun h => h2 w ((prismEquiv p).injective h)⟩

end CubeCount
