import Products30.Win

/-!
# A theorem of Win: the count
-/

set_option linter.unusedSectionVars false

namespace ProductCycles
namespace Win
open Finset SimpleGraph
open Classical

variable {V : Type*} [Fintype V]

/-- The number of components. -/
noncomputable def comps (F : SimpleGraph V) : ℕ := Nat.card F.ConnectedComponent

theorem comps_mono {F F' : SimpleGraph V} (h : ∀ a b, F.Reachable a b → F'.Reachable a b) :
    comps F' ≤ comps F := by
  refine Nat.card_le_card_of_surjective
    (ConnectedComponent.lift F'.connectedComponentMk fun a b p _ =>
      ConnectedComponent.eq.2 (h a b ⟨p⟩)) fun c => ?_
  obtain ⟨v, rfl⟩ := c.exists_rep
  exact ⟨F.connectedComponentMk v, rfl⟩

theorem comps_lt {F F' : SimpleGraph V} (h : ∀ a b, F.Reachable a b → F'.Reachable a b) {v w : V}
    (h1 : F'.Reachable v w) (h2 : ¬ F.Reachable v w) : comps F' < comps F := by
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have : Fintype F'.ConnectedComponent := Fintype.ofFinite _
  rw [comps, comps, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective
    (ConnectedComponent.lift F'.connectedComponentMk fun a b p _ =>
      ConnectedComponent.eq.2 (h a b ⟨p⟩)) (fun c => ?_) fun hi => ?_
  · obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨F.connectedComponentMk v, rfl⟩
  · have := @hi (F.connectedComponentMk v) (F.connectedComponentMk w)
      (ConnectedComponent.eq.2 h1)
    exact h2 (ConnectedComponent.eq.1 this)

theorem total_eq (F : SimpleGraph V) : total F = 2 * F.edgeSet.ncard := by
  have h := F.sum_degrees_eq_twice_card_edges
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← h]
  exact sum_congr rfl fun a _ => by
    rw [← F.card_neighborFinset_eq_degree, F.neighborFinset_eq_filter]; rfl

theorem total_acyclic {F : SimpleGraph V} (h : F.IsAcyclic) :
    total F + 2 * comps F = 2 * Fintype.card V := by
  have := h.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card (α := V)] at this
  rw [total_eq, comps]; omega

theorem total_mono {F F' : SimpleGraph V} (h : F ≤ F') : total F ≤ total F' :=
  sum_le_sum fun _ _ => card_le_card fun _ hb => mem_nb.2 (h (mem_nb.1 hb))

theorem total_ge (F : SimpleGraph V) : 2 * Fintype.card V ≤ total F + 2 * comps F := by
  obtain ⟨T, hT, hac, hr⟩ := F.exists_isAcyclic_reachable_eq_le
  have h1 := total_acyclic hac
  have h2 := total_mono hT
  have h3 : comps T ≤ comps F := comps_mono fun a b h => by rw [hr]; exact h
  omega

theorem total_res {F : SimpleGraph V} (h : F.IsAcyclic) (U : Finset V) :
    total (res F (· ∈ U)) ≤ 2 * #U := by
  have h1 := total_acyclic (h.anti (show res F (· ∈ U) ≤ F from fun _ _ e => e.1))
  have h2 : #Uᶜ ≤ comps (res F (· ∈ U)) := by
    have : Fintype (res F (· ∈ U)).ConnectedComponent := Fintype.ofFinite _
    rw [comps, Nat.card_eq_fintype_card, ← card_univ]
    refine card_le_card_of_injOn (fun v => (res F (· ∈ U)).connectedComponentMk v)
      (fun _ _ => mem_univ _) fun v hv w hw e => ?_
    have hr := ConnectedComponent.eq.1 e
    have : w = v := reach_ind (F := res F (· ∈ U)) (fun x => x = v) (fun _ _ e ha =>
      absurd (ha ▸ e.2.1) (mem_compl.1 (mem_coe.1 hv))) hr rfl
    exact this.symm
  rw [card_compl] at h2
  have := card_le_univ U
  omega

/-- Counting edge ends at `U`. -/
theorem total_cut (F : SimpleGraph V) (U : Finset V) :
    total (cut F U) + 2 * ∑ u ∈ U, #(nb F u) = total F + total (res F (· ∈ U)) := by
  let e : V → V → ℤ := fun a b => if F.Adj a b then 1 else 0
  let i : V → ℤ := fun a => if a ∈ U then 1 else 0
  have es : ∀ a b, e a b = e b a := fun a b => by simp only [e, F.adj_comm]
  have h1 : (total F : ℤ) = ∑ a, ∑ b, e a b := by
    unfold total; push_cast
    exact sum_congr rfl fun a _ => by simp [e, nb]
  have h2 : (total (cut F U) : ℤ) = ∑ a, ∑ b, e a b * (1 - i a) * (1 - i b) := by
    unfold total; push_cast
    refine sum_congr rfl fun a _ => ?_
    rw [nb, card_filter]; push_cast
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : F.Adj a b <;> by_cases h2 : a ∈ U <;> by_cases h3 : b ∈ U <;>
      simp [e, i, cut, h1, h2, h3]
  have h3 : (total (res F (· ∈ U)) : ℤ) = ∑ a, ∑ b, e a b * i a * i b := by
    unfold total; push_cast
    refine sum_congr rfl fun a _ => ?_
    rw [nb, card_filter]; push_cast
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : F.Adj a b <;> by_cases h2 : a ∈ U <;> by_cases h3 : b ∈ U <;>
      simp [e, i, res, h1, h2, h3]
  have h4 : (∑ u ∈ U, #(nb F u) : ℤ) = ∑ a, ∑ b, e a b * i a := by
    rw [← sum_filter_add_sum_filter_not univ (fun a => a ∈ U)]
    rw [sum_eq_zero (s := univ.filter fun a => ¬ a ∈ U) fun a ha => by simp [i, (mem_filter.1 ha).2],
      add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun a ha => ?_
    simp [e, i, ha, nb]
  have h5 : ∑ a, ∑ b, e a b * i b = ∑ a, ∑ b, e a b * i a := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [es]
  have h6 : ∑ a, ∑ b, e a b * (1 - i a) * (1 - i b) = ∑ a, ∑ b, e a b - ∑ a, ∑ b, e a b * i a -
      ∑ a, ∑ b, e a b * i b + ∑ a, ∑ b, e a b * i a * i b := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  zify
  rw [h1, h2, h3, h4, h6, h5]; ring

/-- The number of classes of vertices outside `U`. -/
theorem comps_cut (F : SimpleGraph V) (U : Finset V) :
    comps (cut F U) ≤ #(Uᶜ.image fun v => ((cut F U).connectedComponentMk v).out) + #U := by
  have : Fintype (cut F U).ConnectedComponent := Fintype.ofFinite _
  let f : V → V := fun v => ((cut F U).connectedComponentMk v).out
  have h1 : comps (cut F U) ≤ #(univ.image f) := by
    rw [comps, Nat.card_eq_fintype_card, ← card_univ]
    refine card_le_card_of_injOn (fun c => c.out) (fun c _ => ?_) fun c _ d _ e => ?_
    · refine mem_coe.2 (mem_image.2 ⟨c.out, mem_univ _, ?_⟩)
      have : (cut F U).connectedComponentMk c.out = c := Quot.out_eq c
      simp only [f, this]
    · have h1 : (cut F U).connectedComponentMk c.out = c := Quot.out_eq c
      have h2 : (cut F U).connectedComponentMk d.out = d := Quot.out_eq d
      rw [← h1, ← h2]; exact congrArg _ e
  have h2 : univ.image f = Uᶜ.image f ∪ U.image f := by
    rw [← image_union]; congr 1; ext; simp
  rw [h2] at h1
  exact h1.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- **A theorem of Win**, in the form used here. -/
theorem spanning [Nonempty V] {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ (U : Finset V) (f : V → V), (∀ v w, v ∉ U → w ∉ U → G.Adj v w → f v = f w) →
      #(Uᶜ.image f) ≤ (k - 2) * #U + 1) :
    ∃ T ≤ G, T.Connected ∧ ∀ v, #(nb T v) ≤ k := by
  let P : Set (SimpleGraph V) := {F | F ≤ G ∧ ∀ a, #(nb F a) ≤ k}
  obtain ⟨F, ⟨hFG, hdeg⟩, hmin⟩ := Set.exists_min_image P (fun F => toLex (comps F, total F))
    (Set.toFinite _) ⟨⊥, bot_le, fun a => by simp [nb]⟩
  have o1 : ∀ F' ∈ P, ¬ comps F' < comps F := fun F' hF' hlt =>
    absurd (hmin F' hF') (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))
  have o2 : ∀ F' ∈ P, comps F' ≤ comps F → total F ≤ total F' := fun F' hF' hle => by
    by_contra hlt
    refine absurd (hmin F' hF') (not_le.2 (Prod.Lex.toLex_lt_toLex.2 ?_))
    exact Or.inr ⟨le_antisymm hle (not_lt.1 (o1 F' hF')), not_le.1 hlt⟩
  by_cases hconn : F.Preconnected
  · exact ⟨F, hFG, ⟨hconn⟩, hdeg⟩
  exfalso
  obtain ⟨v₀, w₀, hvw₀⟩ : ∃ v w, ¬ F.Reachable v w := by
    by_contra! h; exact hconn h
  have c2 : 2 ≤ comps F := by
    have : Fintype F.ConnectedComponent := Fintype.ofFinite _
    rw [comps, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.2 ⟨F.connectedComponentMk v₀, F.connectedComponentMk w₀,
      fun e => hvw₀ (ConnectedComponent.eq.1 e)⟩
  -- `F` has no cycles
  have hac : F.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    by_contra hb
    rw [isBridge_iff, not_not] at hb
    let F' := F \ fromEdgeSet {s(a, b)}
    have hle : F' ≤ F := sdiff_le
    have hr : ∀ c d, F.Reachable c d → F'.Reachable c d := fun c d =>
      reach_mono fun c d e => by
        by_cases hs : s(c, d) = s(a, b)
        · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hb
          · exact hb.symm
        · exact Adj.reachable (by
            rw [sdiff_adj, fromEdgeSet_adj]
            exact ⟨e, fun h => hs h.1⟩)
    have hP : F' ∈ P := ⟨hle.trans hFG, fun x => (card_le_card fun y hy =>
      mem_nb.2 (hle (mem_nb.1 hy))).trans (hdeg x)⟩
    have h1 := o2 F' hP (comps_mono hr)
    have h2 : total F' < total F := by
      refine sum_lt_sum (fun x _ => card_le_card fun y hy => mem_nb.2 (hle (mem_nb.1 hy)))
        ⟨a, mem_univ _, card_lt_card ⟨fun y hy => mem_nb.2 (hle (mem_nb.1 hy)), fun hs => ?_⟩⟩
      have := mem_nb.1 (hs (mem_nb.2 hab))
      rw [sdiff_adj, fromEdgeSet_adj] at this
      exact this.2 ⟨rfl, hab.ne⟩
    omega
  -- the smallest set of blocked vertices
  let Q : Set (Finset V) := {U | (∀ u ∈ U, #(nb F u) = k) ∧ ∀ v ∉ U, ∃ F', Free G F k U v F'}
  obtain ⟨U, ⟨hU1, hU2⟩, hUmin⟩ := Set.exists_min_image Q card (Set.toFinite _)
    ⟨univ.filter fun v => #(nb F v) = k, fun u hu => (mem_filter.1 hu).2, fun v hv => ⟨F, hFG, hdeg,
      lt_of_le_of_ne (hdeg v) fun e => hv (mem_filter.2 ⟨mem_univ _, e⟩), le_rfl,
      fun _ _ _ => Iff.rfl, fun a b ha hb => by
        refine reach_mono (fun c d e => ?_) (cut_res ha hb)
        exact Adj.reachable ⟨e.1.1, e.2.1, e.2.2⟩⟩⟩
  have sep : ∀ v w, v ∉ U → w ∉ U → G.Adj v w → (cut F U).Reachable v w := by
    intro v w hv hw hvw
    by_contra hne
    obtain ⟨F₁, h1⟩ := hU2 v hv
    obtain ⟨F₂, h2⟩ := hU2 w hw
    rcases exchange hv hw hvw hne hFG hdeg h1 h2 with ⟨F', a1, a2, a3, a4, a5⟩ | ⟨U', a1, a2⟩
    · exact o1 F' ⟨a1, a2⟩ (comps_lt a3 a4 a5)
    · refine absurd (hUmin U' ⟨fun u hu => hU1 u (a1.1 hu), fun u hu => ?_⟩)
        (not_le.2 (card_lt_card a1))
      by_cases huU : u ∈ U
      · exact a2 u huU hu
      · obtain ⟨F', hF'⟩ := hU2 u huU
        exact ⟨F', hF'.mono a1.1⟩
  have h1 := h U (fun v => ((cut F U).connectedComponentMk v).out) fun v w hv hw hvw => by
    simp only [ConnectedComponent.eq.2 (sep v w hv hw hvw)]
  have h2 := comps_cut F U
  have h3 := total_ge (cut F U)
  have h4 := total_cut F U
  have h5 := total_res hac U
  have h6 := total_acyclic hac
  rw [sum_congr rfl hU1, sum_const, smul_eq_mul] at h4
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have h7 : #U * (j + 2) = j * #U + 2 * #U := by ring
  rw [h7] at h4
  omega

end Win
end ProductCycles
