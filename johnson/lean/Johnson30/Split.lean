/-
A coordinate that splits the faults within both budgets joins the layers.
-/
import Johnson30.Layers
import Johnson30.Numbers

namespace Johnson30

open Finset

variable {α : Type*} [DecidableEq α]

/-- Inequality (1) at a coordinate `i` and Hamilton-connected layers give a Hamilton-connected
whole. -/
theorem split {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hxy : ¬ (x = 3 ∧ y = 3))
    (g₀ : Good α x (y - 1)) (g₁ : Good α (x - 1) y)
    {D : Finset α} (hD : #D = x + y) {F : Finset (Finset α)} (hF : F ⊆ D.powersetCard x)
    (hf : #F + 3 ≤ x * y) {i : α} (hi : i ∈ D)
    (h0 : #{s ∈ F | i ∉ s} + 3 ≤ x * (y - 1)) (h1 : #{s ∈ F | i ∈ s} + 3 ≤ (x - 1) * y) :
    HConn adj (D.powersetCard x \ F) := by
  obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 h1 g₀ g₁
  have hDi : #(D.erase i) = x + y + 1 := by rw [card_erase_of_mem hi]; omega
  have hsum : #{s ∈ F | i ∈ s} + #{s ∈ F | i ∉ s} = #F := card_filter_add_card_filter_not _
  set T₀ := (D.erase i).powersetCard (x + 1) with hT₀
  set T₁ := upper D i x with hT₁
  have cT₀ : #T₀ = (x + y + 1).choose (x + 1) := by rw [hT₀, card_powersetCard, hDi]
  have cT₁ : #T₁ = (x + y + 1).choose x := by
    rw [hT₁, upper, card_image_of_injOn, card_powersetCard, hDi]
    exact (insert_injOn D i).mono fun t ht => (mem_powersetCard.1 (mem_coe.1 ht)).1
  have F₀ : T₀ \ (T₀ \ F) = {s ∈ F | i ∉ s} := by
    rw [sdiff_sdiff_right_self]
    ext s
    simp only [mem_inter, mem_filter, hT₀, mem_powersetCard]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨c, fun h => notMem_erase i D (a h)⟩
    · rintro ⟨a, b⟩
      have := mem_powersetCard.1 (hF a)
      exact ⟨⟨subset_erase.2 ⟨this.1, b⟩, this.2⟩, a⟩
  have F₁ : T₁ \ (T₁ \ F) = {s ∈ F | i ∈ s} := by
    rw [sdiff_sdiff_right_self]
    ext s
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨a, c⟩
      obtain ⟨t, _, _, rfl⟩ := mem_upper.1 a
      exact ⟨c, mem_insert_self _ _⟩
    · rintro ⟨a, b⟩
      have := hF a
      rw [layers hi, mem_union] at this
      refine ⟨this.resolve_left fun h => ?_, a⟩
      exact notMem_erase i D ((mem_powersetCard.1 h).1 b)
  have s₀ : #(T₀ \ F) = (x + y + 1).choose (x + 1) - #{s ∈ F | i ∉ s} := by
    have := card_sdiff_add_card_eq_card (sdiff_subset (s := T₀) (t := F))
    rw [F₀] at this; omega
  have s₁ : #(T₁ \ F) = (x + y + 1).choose x - #{s ∈ F | i ∈ s} := by
    have := card_sdiff_add_card_eq_card (sdiff_subset (s := T₁) (t := F))
    rw [F₁] at this; omega
  have n₀ := layer_count hx hy hxy (f₀ := #{s ∈ F | i ∉ s}) (g := #{s ∈ F | i ∈ s})
    (by simpa using h0) (by simpa using h1) (by omega)
  have n₁ := layer_count hy hx (fun h => hxy ⟨h.2, h.1⟩) (f₀ := #{s ∈ F | i ∈ s})
    (g := #{s ∈ F | i ∉ s}) (by simp only [Nat.add_sub_cancel]; rw [mul_comm]; exact h1)
    (by simp only [Nat.add_sub_cancel]; rw [mul_comm]; exact h0) (by rw [mul_comm]; omega)
  have e₀ : x + 1 + (y + 1) - 1 = x + y + 1 := by omega
  have e₁ : y + 1 + (x + 1) - 1 = x + y + 1 := by omega
  have e₂ : (x + y + 1).choose (y + 1) = (x + y + 1).choose x := by
    rw [← Nat.choose_symm_of_eq_add]; omega
  rw [e₀] at n₀; rw [e₁, e₂] at n₁
  rw [layers hi, union_sdiff_distrib]
  refine HConn.join (T₀ := T₀) (T₁ := T₁) (x := x + 1) (y := y + 1) adj_symm sdiff_subset
    sdiff_subset (layer_disjoint.mono sdiff_subset sdiff_subset) (by omega) (by omega)
    (fun u hu => cross_up hu) (fun w hw => cross_down hi hD hw) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [F₁, s₀]; exact n₀.2
  · rw [F₀, s₁]; exact n₁.2
  · rw [s₀]; exact n₀.1
  · rw [s₁]; exact n₁.1
  · have := g₀ (D.erase i) (by omega) {s ∈ F | i ∉ s} ?_ h0
    · convert this using 1
      ext s
      simp only [mem_sdiff, mem_filter, not_and, not_not]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, fun h => absurd h b⟩
      · rintro ⟨a, b⟩
        exact ⟨a, fun h => notMem_erase i D ((mem_powersetCard.1 a).1 (b h))⟩
    · rw [← F₀]; exact sdiff_subset
  · refine HConn.upper (g₁ (D.erase i) (by omega) _ (filter_subset _ _) ?_)
    rw [card_upper_faults F hF]; exact h1

end Johnson30
