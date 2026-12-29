import CubeCount.TreeClose

/-! # Removing vertices from the monomer-dimer model -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ Γ' : SimpleGraph V} [DecidableRel Γ.Adj]
  [DecidableRel Γ'.Adj]

theorem one_div_q_le {t : ℝ} (ht : 0 < t) (S : Finset V) (v : V) :
    Z Γ t S ≤ Z Γ t (insert v S) * (1 + t ^ 2 * #{u | Γ.Adj v u}) := by
  by_cases hv : v ∈ S
  · rw [insert_eq_of_mem hv]
    have := (Z_pos (Γ := Γ) ht S).le
    have : 0 ≤ t ^ 2 * (#{u | Γ.Adj v u} : ℝ) := by positivity
    nlinarith
  · have h1 := q_rec (Γ := Γ) ht hv
    have h2 : ∑ u with Γ.Adj v u ∧ u ∉ S, q Γ t (insert v S) u ≤ #{u | Γ.Adj v u} := by
      calc _ ≤ ∑ u with Γ.Adj v u ∧ u ∉ S, (1 : ℝ) := sum_le_sum fun u _ => q_le_one ht _ u
        _ = (#{u | Γ.Adj v u ∧ u ∉ S} : ℝ) := by simp
        _ ≤ _ := by
          refine Nat.cast_le.mpr (card_le_card ?_)
          intro u hu
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1⟩
    have h3 : 0 ≤ ∑ u with Γ.Adj v u ∧ u ∉ S, q Γ t (insert v S) u :=
      sum_nonneg fun u _ => (q_pos ht _ u).le
    have h4 : 0 < 1 + t ^ 2 * ∑ u with Γ.Adj v u ∧ u ∉ S, q Γ t (insert v S) u := by positivity
    have p1 := Z_pos (Γ := Γ) ht S
    have p2 := Z_pos (Γ := Γ) ht (insert v S)
    rw [q, div_eq_iff p1.ne'] at h1
    have h5 : Z Γ t S = Z Γ t (insert v S) *
        (1 + t ^ 2 * ∑ u with Γ.Adj v u ∧ u ∉ S, q Γ t (insert v S) u) := by
      rw [h1]; field_simp
    rw [h5]
    gcongr

theorem Z_le_prod {t : ℝ} (ht : 0 < t) (S X : Finset V) :
    Z Γ t S ≤ Z Γ t (X ∪ S) * ∏ v ∈ X, (1 + t ^ 2 * #{u | Γ.Adj v u}) := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert v X hv ih =>
    rw [prod_insert hv, insert_union, ← mul_assoc]
    refine ih.trans ?_
    have h0 : 0 ≤ ∏ v ∈ X, (1 + t ^ 2 * (#{u | Γ.Adj v u} : ℝ)) :=
      prod_nonneg fun v _ => by positivity
    exact mul_le_mul_of_nonneg_right (one_div_q_le ht _ v) h0

theorem Z_univ {t : ℝ} : Z Γ t univ = 1 := by
  have : mats Γ univ = {1} := by
    ext σ
    rw [mem_mats, mem_singleton]
    constructor
    · rintro ⟨_, _, h⟩; ext v; rw [h v (mem_univ v)]; rfl
    · rintro rfl; simp
  rw [Z, this, sum_singleton, wt]; simp

/-- Fewer matchings in a smaller graph. -/
theorem Z_mono {t : ℝ} (ht : 0 < t) {S S' : Finset V}
    (h : ∀ v u, v ∉ S → u ∉ S → Γ.Adj v u → Γ'.Adj v u) (h' : ∀ v ∈ S', ∀ u, ¬Γ.Adj v u) :
    Z Γ t S ≤ Z Γ' t S' := by
  refine sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_) fun σ _ _ => (wt_pos ht σ).le
  obtain ⟨h1, h2, h3⟩ := mem_mats.mp hσ
  refine mem_mats.mpr ⟨h1, fun v hv => h v _ (fun hS => hv (h3 v hS)) (fun hS => ?_) (h2 v hv),
    fun v hv => ?_⟩
  · have := h3 _ hS
    rw [h1] at this; exact hv this.symm
  · by_contra hne
    exact h' v hv _ (h2 v hne)

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem deg_Bg (σ : Perm (V × Fin (d + 1))) (M : Finset V) (v : V) (b : Bool) :
    #{u | (Bg σ M).Adj (v, b) u} ≤ if v ∈ M then (Pt σ M v).card + 1 else 0 := by
  split_ifs with hv
  · calc _ ≤ (insert (v, !b) ((Pt σ M v).image fun c => ((io σ (v, c)).1, !b))).card := by
          refine card_le_card fun u hu => ?_
          obtain ⟨_, h2, _, h3, h4⟩ := mem_filter.mp hu
          rw [mem_insert, mem_image]
          rcases h4 with h4 | ⟨i, h4⟩
          · exact Or.inl (Prod.ext h4.symm h2)
          · refine Or.inr ⟨mk b i, mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext h4 h2.symm⟩
            rw [h4]; exact h3
      _ ≤ (Pt σ M v).card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  · rw [Nat.le_zero, card_eq_zero]
    exact filter_eq_empty_iff.mpr fun u _ h => hv h.2.1

/-- Removing the vertices of large degree. -/
theorem log_Z_prune (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (Z (Bg σ M) t ∅) ≤ Real.log (Z (Bg σ (lowS σ a M)) t ∅) +
      2 * ∑ v ∈ M with a < (Pt σ M v).card, Real.log (1 + t ^ 2 * ((Pt σ M v).card + 1)) := by
  set X : Finset V := M.filter fun v => a < (Pt σ M v).card with hX
  have h1 := Z_le_prod (Γ := Bg σ M) ht ∅ (X ×ˢ (univ : Finset Bool))
  have h2 : Z (Bg σ M) t (X ×ˢ (univ : Finset Bool) ∪ ∅) ≤ Z (Bg σ (lowS σ a M)) t ∅ := by
    refine Z_mono ht (fun x y hx hy h => ?_) fun v hv => absurd hv (notMem_empty v)
    have low : ∀ z : V × Bool, z.1 ∈ M → z ∉ X ×ˢ (univ : Finset Bool) ∪ ∅ → z.1 ∈ lowS σ a M := by
      intro z hz hn
      rw [union_empty, mem_product, hX, mem_filter] at hn
      refine mem_filter.mpr ⟨hz, ?_⟩
      by_contra hlt
      exact hn ⟨⟨hz, not_le.mp hlt⟩, mem_univ _⟩
    exact ⟨h.1, low x h.2.1 hx, low y h.2.2.1 hy, h.2.2.2⟩
  have h3 : ∏ x ∈ X ×ˢ (univ : Finset Bool), (1 + t ^ 2 * (#{u | (Bg σ M).Adj x u} : ℝ)) ≤
      ∏ x ∈ X ×ˢ (univ : Finset Bool), (1 + t ^ 2 * ((Pt σ M x.1).card + 1 : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun x _ => by positivity) fun x hx => ?_
    have h4 := deg_Bg σ M x.1 x.2
    rw [ite_eq_left (mem_filter.mp (mem_product.mp hx).1).1] at h4
    have h5 : (#{u | (Bg σ M).Adj x u} : ℝ) ≤ (Pt σ M x.1).card + 1 := by exact_mod_cast h4
    gcongr
  have p1 := Z_pos (Γ := Bg σ M) ht ∅
  have p2 := Z_pos (Γ := Bg σ (lowS σ a M)) ht ∅
  have p3 := Z_pos (Γ := Bg σ M) ht (X ×ˢ (univ : Finset Bool) ∪ ∅)
  have p4 : 0 < ∏ x ∈ X ×ˢ (univ : Finset Bool), (1 + t ^ 2 * ((Pt σ M x.1).card + 1 : ℝ)) :=
    prod_pos fun x _ => by positivity
  have h6 : Z (Bg σ M) t ∅ ≤ Z (Bg σ (lowS σ a M)) t ∅ *
      ∏ x ∈ X ×ˢ (univ : Finset Bool), (1 + t ^ 2 * ((Pt σ M x.1).card + 1 : ℝ)) :=
    h1.trans (mul_le_mul h2 h3 (prod_nonneg fun x _ => by positivity) p2.le)
  refine (Real.log_le_log p1 h6).trans ?_
  rw [Real.log_mul p2.ne' p4.ne', Real.log_prod fun x _ => by positivity, sum_product]
  refine le_of_eq ?_
  congr 1
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, mul_sum, Nat.cast_ofNat]

theorem Z_low_le (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a : ℕ) {t : ℝ} (ht : 0 < t) :
    Z (Bg σ (lowS σ a M)) t ∅ ≤ Z (Bg σ M) t ∅ :=
  Z_mono ht (fun _ _ _ _ h => ⟨h.1, (mem_filter.mp h.2.1).1, (mem_filter.mp h.2.2.1).1, h.2.2.2⟩)
    fun v hv => absurd hv (notMem_empty v)

theorem one_le_Z {W : Type*} [Fintype W] [DecidableEq W] (Γ : SimpleGraph W) [DecidableRel Γ.Adj]
    {t : ℝ} (ht : 0 < t) : 1 ≤ Z Γ t ∅ := by
  rw [Z]
  have h : (1 : Perm W) ∈ mats Γ ∅ := mem_mats.mpr (by simp)
  have := single_le_sum (f := fun σ => wt t σ) (fun σ _ => (wt_pos ht σ).le) h
  simpa [wt] using this

/-- Small activity. -/
theorem log_Z_small (σ : Perm (V × Fin (d + 1))) (M : Finset V) (a : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (Z (Bg σ (lowS σ a M)) t ∅) ≤ 2 * (a + 1) * t ^ 2 * M.card := by
  have h1 := Z_le_prod (Γ := Bg σ (lowS σ a M)) ht ∅ univ
  rw [union_empty, Z_univ, one_mul] at h1
  refine (Real.log_le_log (Z_pos ht ∅) h1).trans ?_
  rw [Real.log_prod fun x _ => by positivity, Fintype.sum_prod_type]
  have h2 : ∀ v : V, ∑ b : Bool, Real.log (1 + t ^ 2 *
      (#{u | (Bg σ (lowS σ a M)).Adj (v, b) u} : ℝ)) ≤ if v ∈ M then 2 * (a + 1) * t ^ 2 else 0 := by
    intro v
    have h3 : ∀ b : Bool, Real.log (1 + t ^ 2 * (#{u | (Bg σ (lowS σ a M)).Adj (v, b) u} : ℝ)) ≤
        if v ∈ M then (a + 1) * t ^ 2 else 0 := by
      intro b
      have h4 := deg_Bg σ (lowS σ a M) v b
      by_cases hv : v ∈ lowS σ a M
      · obtain ⟨hvM, hva⟩ := mem_filter.mp hv
        rw [ite_eq_left hv] at h4
        rw [ite_eq_left hvM]
        have h5 : (Pt σ (lowS σ a M) v).card ≤ a := le_trans (card_le_card fun c hc =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hc).2).1⟩) hva
        have h6 : (#{u | (Bg σ (lowS σ a M)).Adj (v, b) u} : ℝ) ≤ a + 1 := by
          exact_mod_cast h4.trans (by omega)
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        have := mul_le_mul_of_nonneg_left h6 (sq_nonneg t)
        linarith
      · rw [ite_eq_right hv, Nat.le_zero] at h4
        rw [h4]
        split_ifs
        · simp; positivity
        · simp
    rw [Fintype.sum_bool]
    have := h3 true
    have := h3 false
    split_ifs at * <;> linarith
  refine (sum_le_sum fun v _ => h2 v).trans (le_of_eq ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, mul_comm]

end
end CubeCount
