/-
Joining Hamilton paths of two layers (Section 4 of the paper), for abstract layers.
-/
import Johnson30.Paths
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace Johnson30

open Finset

variable {β : Type*} [DecidableEq β]

/-- One layer: both ends lie in the surviving set `S`. The other layer is `T'`, with surviving
part `S'`. Each vertex of `S` has `x` neighbours in `T'`, each of `T'` at most `y` in `S`. -/
theorem join_same {r : β → β → Prop} [DecidableRel r] (hs : ∀ a b, r a b → r b a)
    {S S' T' : Finset β} {x y : ℕ} (hS' : S' ⊆ T') (hd : Disjoint S S') (hx : 2 ≤ x)
    (hdeg : ∀ u ∈ S, #{w ∈ T' | r u w} = x) (hdeg' : ∀ w ∈ T', #{u ∈ S | r u w} ≤ y)
    (hcount : 2 * (y * #(T' \ S')) < x * (#S - 1))
    (h : HConn r S) (h' : HConn r S') {a b : β} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    HP r (S ∪ S') a b := by
  obtain ⟨l, hl⟩ := h a ha b hb hab
  set c : β → ℕ := fun u => #{w ∈ T' \ S' | r u w} with hc
  have hsum : ∑ u ∈ S, c u ≤ y * #(T' \ S') := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T' \ S') r
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [hc, this, mul_comm]
    refine (sum_le_card_nsmul _ _ y fun w hw => hdeg' w (mem_sdiff.1 hw).1).trans (by simp)
  have hlight : 2 * (l.map c).sum < x * (l.length - 1) := by
    rw [hl.sum_eq, hl.length_eq]; omega
  obtain ⟨l₁, u, v, l₂, rfl, huv⟩ := exists_light_step c x l hlight
  have huS : u ∈ S := (hl.mem u).1 (by simp)
  have hvS : v ∈ S := (hl.mem v).1 (by simp)
  have hN : ∀ u ∈ S, x = #{w ∈ S' | r u w} + c u := by
    intro u hu
    rw [← hdeg u hu, hc, ← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset hS']
    exact disjoint_filter_filter (disjoint_sdiff)
  have h1 := hN u huS
  have h2 := hN v hvS
  obtain ⟨u', hu', v', hv', hne⟩ : ∃ u' ∈ S'.filter (fun w => r u w), ∃ v' ∈ S'.filter (fun w => r v w), u' ≠ v' := by
    have p1 : 0 < #(S'.filter (fun w => r u w)) := by omega
    have p2 : 0 < #(S'.filter (fun w => r v w)) := by omega
    by_cases h3 : 1 < #(S'.filter (fun w => r u w))
    · obtain ⟨v', hv'⟩ := card_pos.1 p2
      obtain ⟨u', hu', hne⟩ := exists_mem_ne h3 v'
      exact ⟨u', hu', v', hv', hne⟩
    · have h4 : 1 < #(S'.filter (fun w => r v w)) := by omega
      obtain ⟨u', hu'⟩ := card_pos.1 p1
      obtain ⟨v', hv', hne⟩ := exists_mem_ne h4 u'
      exact ⟨u', hu', v', hv', hne.symm⟩
  rw [mem_filter] at hu' hv'
  exact HP.splice hl (h' u' hu'.1 v' hv'.1 hne) hu'.2 (hs _ _ hv'.2) hd

/-- Enough edges between the layers survive, so one avoids both prescribed ends. -/
theorem join_diff {r : β → β → Prop} [DecidableRel r]
    {S₀ S₁ T₀ T₁ : Finset β} {x y : ℕ} (h₀ : S₀ ⊆ T₀) (h₁ : S₁ ⊆ T₁) (hd : Disjoint S₀ S₁)
    (hdeg : ∀ u ∈ T₀, #{w ∈ T₁ | r u w} = x) (hdeg' : ∀ w ∈ T₁, #{u ∈ T₀ | r u w} = y)
    (hc : 2 * (y * #(T₁ \ S₁)) < x * (#S₀ - 1)) (hc' : 2 * (x * #(T₀ \ S₀)) < y * (#S₁ - 1))
    (c₀ : 3 ≤ #S₀) (c₁ : 3 ≤ #S₁)
    (h : HConn r S₀) (h' : HConn r S₁) {a b : β} (ha : a ∈ S₀) (hb : b ∈ S₁) :
    HP r (S₀ ∪ S₁) a b := by
  set E := (S₀ ×ˢ S₁).filter (fun p => r p.1 p.2) with hE
  have e0 : #E = ∑ u ∈ S₀, #{w ∈ S₁ | r u w} := by
    rw [hE, card_filter, sum_product]
    exact sum_congr rfl fun u _ => by rw [card_filter]
  have e1 : #E = ∑ w ∈ S₁, #{u ∈ S₀ | r u w} := by
    rw [hE, card_filter, sum_product_right]
    exact sum_congr rfl fun u _ => by rw [card_filter]
  have dc0 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S₀) (t := T₁ \ S₁) r
  have dc1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T₀ \ S₀) (t := S₁) r
  simp only [bipartiteAbove, bipartiteBelow] at dc0 dc1
  have b0 : ∑ w ∈ T₁ \ S₁, #{u ∈ S₀ | r u w} ≤ #(T₁ \ S₁) * y := by
    refine (sum_le_card_nsmul _ _ y fun w hw => ?_).trans (by simp)
    rw [← hdeg' w (mem_sdiff.1 hw).1]
    exact card_le_card (filter_subset_filter _ h₀)
  have b1 : ∑ u ∈ T₀ \ S₀, #{w ∈ S₁ | r u w} ≤ #(T₀ \ S₀) * x := by
    refine (sum_le_card_nsmul _ _ x fun w hw => ?_).trans (by simp)
    rw [← hdeg w (mem_sdiff.1 hw).1]
    exact card_le_card (filter_subset_filter _ h₁)
  have t0 : #S₀ * x = #E + ∑ u ∈ S₀, #{w ∈ T₁ \ S₁ | r u w} := by
    rw [e0, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun u hu => ?_
    rw [← hdeg u (h₀ hu), ← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset h₁]
    exact disjoint_filter_filter disjoint_sdiff
  have t1 : #S₁ * y = #E + ∑ w ∈ S₁, #{u ∈ T₀ \ S₀ | r u w} := by
    rw [e1, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun u hu => ?_
    rw [← hdeg' u (h₁ hu), ← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset h₀]
    exact disjoint_filter_filter disjoint_sdiff
  have g0 : 2 * x < #E := by
    obtain ⟨p, hp⟩ : ∃ p, #S₀ = p + 3 := ⟨_, (Nat.sub_add_cancel c₀).symm⟩
    rw [hp] at hc t0
    have : p + 3 - 1 = p + 2 := by omega
    rw [this] at hc
    nlinarith
  have g1 : 2 * y < #E := by
    obtain ⟨p, hp⟩ : ∃ p, #S₁ = p + 3 := ⟨_, (Nat.sub_add_cancel c₁).symm⟩
    rw [hp] at hc' t1
    have : p + 3 - 1 = p + 2 := by omega
    rw [this] at hc'
    nlinarith
  obtain ⟨u, v, hu, hv, huv, hua, hvb⟩ :
      ∃ u v, u ∈ S₀ ∧ v ∈ S₁ ∧ r u v ∧ u ≠ a ∧ v ≠ b := by
    by_contra hcon
    push Not at hcon
    have hsub : E ⊆ (S₁.filter (fun w => r a w)).image (fun w => (a, w)) ∪
        (S₀.filter (fun u => r u b)).image (fun u => (u, b)) := by
      rintro ⟨u, v⟩ huv
      simp only [hE, mem_filter, mem_product] at huv
      by_cases hua : u = a
      · subst hua
        exact mem_union_left _ (mem_image.2 ⟨v, mem_filter.2 ⟨huv.1.2, huv.2⟩, rfl⟩)
      · have := hcon u v huv.1.1 huv.1.2 huv.2 hua
        subst this
        exact mem_union_right _ (mem_image.2 ⟨u, mem_filter.2 ⟨huv.1.1, huv.2⟩, rfl⟩)
    have c1 := (card_le_card hsub).trans (card_union_le _ _)
    have c2 : #((S₁.filter (fun w => r a w)).image (fun w => (a, w))) ≤ x :=
      card_image_le.trans ((card_le_card (filter_subset_filter _ h₁)).trans (hdeg a (h₀ ha)).le)
    have c3 : #((S₀.filter (fun u => r u b)).image (fun u => (u, b))) ≤ y :=
      card_image_le.trans ((card_le_card (filter_subset_filter _ h₀)).trans (hdeg' b (h₁ hb)).le)
    omega
  exact HP.append (h a ha u hu (Ne.symm hua)) (h' v hv b hb hvb) huv hd

/-- **Joining two layers.** -/
theorem HConn.join {r : β → β → Prop} [DecidableRel r] (hs : ∀ a b, r a b → r b a)
    {S₀ S₁ T₀ T₁ : Finset β} {x y : ℕ} (h₀ : S₀ ⊆ T₀) (h₁ : S₁ ⊆ T₁) (hd : Disjoint S₀ S₁)
    (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hdeg : ∀ u ∈ T₀, #{w ∈ T₁ | r u w} = x) (hdeg' : ∀ w ∈ T₁, #{u ∈ T₀ | r u w} = y)
    (hc : 2 * (y * #(T₁ \ S₁)) < x * (#S₀ - 1)) (hc' : 2 * (x * #(T₀ \ S₀)) < y * (#S₁ - 1))
    (c₀ : 3 ≤ #S₀) (c₁ : 3 ≤ #S₁)
    (h : HConn r S₀) (h' : HConn r S₁) : HConn r (S₀ ∪ S₁) := by
  have hdeg₁ : ∀ w ∈ T₁, #{u ∈ T₀ | r w u} = y := by
    intro w hw
    rw [← hdeg' w hw]
    congr 1
    exact filter_congr fun u _ => ⟨hs _ _, hs _ _⟩
  have hdeg₀ : ∀ u ∈ T₀, #{w ∈ T₁ | r w u} = x := by
    intro w hw
    rw [← hdeg w hw]
    congr 1
    exact filter_congr fun u _ => ⟨hs _ _, hs _ _⟩
  intro a ha b hb hab
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact join_same hs h₁ hd hx (fun u hu => hdeg u (h₀ hu))
      (fun w hw => (card_le_card (filter_subset_filter _ h₀)).trans (hdeg' w hw).le)
      hc h h' ha hb hab
  · exact join_diff h₀ h₁ hd hdeg hdeg' hc hc' c₀ c₁ h h' ha hb
  · exact (join_diff h₀ h₁ hd hdeg hdeg' hc hc' c₀ c₁ h h' hb ha).symm hs
  · rw [union_comm]
    exact join_same hs h₀ hd.symm hy (fun u hu => hdeg₁ u (h₁ hu))
      (fun w hw => (card_le_card (filter_subset_filter _ h₁)).trans (hdeg₀ w hw).le)
      hc' h' h ha hb hab

end Johnson30
