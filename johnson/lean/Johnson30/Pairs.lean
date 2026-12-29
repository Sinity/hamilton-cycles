/-
Pairs (`k = 2`), by removing one point of the complete graph.

The paper uses two edge-disjoint trees here. This is a different, shorter argument: a point `i`
with at least three surviving pairs `{i, u}`, lying in a surviving triangle and meeting enough
faults, is removed. Its surviving pairs form a clique, which is inserted into a path of the rest.
-/
import Johnson30.Layers

namespace Johnson30

open Finset

variable {α : Type*} [DecidableEq α]

theorem pair_mem {D : Finset α} {s : Finset α} :
    s ∈ D.powersetCard 2 ↔ ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ s = {u, v} := by
  rw [mem_powersetCard, card_eq_two]
  constructor
  · rintro ⟨h, u, v, huv, rfl⟩
    exact ⟨u, h (by simp), v, h (by simp), huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨by intro a; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption,
      u, v, huv, rfl⟩

theorem adj_pair {p u v : α} (h1 : u ≠ v) (h2 : p ≠ u) (h3 : p ≠ v) :
    adj ({p, u} : Finset α) {p, v} := by
  constructor
  · rw [card_eq_one]; refine ⟨u, ?_⟩
    ext b; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (Or.inl h) h'
      · exact h
    · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exacts [h2 h.symm, h1 h]⟩
  · rw [card_eq_one]; refine ⟨v, ?_⟩
    ext b; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (Or.inl h) h'
      · exact h
    · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exacts [h3 h.symm, h1 h.symm]⟩

/-- Two different pairs with a common point are adjacent. -/
theorem adj_of_common {D : Finset α} {e f : Finset α} {p : α} (he : e ∈ D.powersetCard 2)
    (hf : f ∈ D.powersetCard 2) (hpe : p ∈ e) (hpf : p ∈ f) (hne : e ≠ f) : adj e f := by
  have key : ∀ g ∈ D.powersetCard 2, p ∈ g → ∃ u, p ≠ u ∧ g = {p, u} := by
    intro g hg hp
    obtain ⟨u, _, v, _, huv, rfl⟩ := pair_mem.1 hg
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨v, huv, rfl⟩
    · exact ⟨u, huv.symm, pair_comm _ _⟩
  obtain ⟨u, hu, rfl⟩ := key e he hpe
  obtain ⟨v, hv, rfl⟩ := key f hf hpf
  exact adj_pair (by rintro rfl; exact hne rfl) hu hv

/-- Pairs of `E` through one of two points, at most `2 * #E - 3` of them. -/
theorem card_touching (E : Finset α) {v w : α} (hv : v ∈ E) (hw : w ∈ E) (hvw : v ≠ w) :
    #{e ∈ E.powersetCard 2 | v ∈ e ∨ w ∈ e} + 3 = 2 * #E := by
  have e : {e ∈ E.powersetCard 2 | v ∈ e ∨ w ∈ e} =
      (E.erase v).image (fun u => ({v, u} : Finset α)) ∪
        ((E.erase v).erase w).image (fun u => ({w, u} : Finset α)) := by
    ext s
    simp only [mem_filter, mem_union, mem_image, mem_erase, pair_mem]
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, h⟩
      simp only [mem_insert, mem_singleton] at h
      by_cases h1 : v = a
      · subst h1; exact Or.inl ⟨b, ⟨hab.symm, hb⟩, rfl⟩
      by_cases h2 : v = b
      · subst h2; exact Or.inl ⟨a, ⟨hab, ha⟩, pair_comm _ _⟩
      have h3 : w = a ∨ w = b := by tauto
      rcases h3 with rfl | rfl
      · exact Or.inr ⟨b, ⟨hab.symm, Ne.symm h2, hb⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨hab, Ne.symm h1, ha⟩, pair_comm _ _⟩
    · rintro (⟨u, ⟨h1, h2⟩, rfl⟩ | ⟨u, ⟨h1, h2, h3⟩, rfl⟩)
      · exact ⟨⟨v, hv, u, h2, h1.symm, rfl⟩, by simp⟩
      · exact ⟨⟨w, hw, u, h3, h1.symm, rfl⟩, by simp⟩
  have inj : ∀ p : α, ∀ S : Finset α, p ∉ S → Set.InjOn (fun u => ({p, u} : Finset α)) S := by
    intro p S hp a ha b hb hab
    have ha' : a ≠ p := by rintro rfl; exact hp ha
    have : a ∈ ({p, b} : Finset α) := by
      have h : a ∈ ({p, a} : Finset α) := by simp
      simp only at hab; rwa [hab] at h
    simpa [ha'] using this
  rw [e, card_union_of_disjoint, card_image_of_injOn (inj v _ (notMem_erase _ _)),
    card_image_of_injOn (inj w _ (notMem_erase _ _)),
    card_erase_of_mem (mem_erase.2 ⟨hvw.symm, hw⟩), card_erase_of_mem hv]
  · have : 1 < #E := one_lt_card.2 ⟨v, hv, w, hw, hvw⟩
    omega
  · rw [disjoint_left]
    intro s hs hs'
    obtain ⟨a, _, rfl⟩ := mem_image.1 hs
    obtain ⟨b, hb, hab⟩ := mem_image.1 hs'
    have : v ∈ ({w, b} : Finset α) := by rw [show ({w, b} : Finset α) = {v, a} from hab]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact hvw h
    · subst h; exact (mem_erase.1 (mem_erase.1 hb).2).1 rfl

section step

variable {D : Finset α} {i : α} {F : Finset (Finset α)} {U : Finset α} {S₀ : Finset (Finset α)}

/-- The removal step. `U` holds the points `u` with `{i, u}` surviving. -/
theorem pair_step (hi : i ∈ D) (hc : #F + 7 ≤ 2 * #D)
    (hU : U = (D.erase i).filter (fun u => ({i, u} : Finset α) ∉ F)) (hU3 : 3 ≤ #U)
    (hS₀ : S₀ = (D.erase i).powersetCard 2 \ F)
    (h0 : #{s ∈ F | i ∉ s} + 9 ≤ 2 * #D)
    (htri : ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ ({p, q} : Finset α) ∉ F)
    (h : HConn adj S₀) : HConn adj (D.powersetCard 2 \ F) := by
  have hUD : ∀ u ∈ U, u ∈ D.erase i := fun u hu => by rw [hU] at hu; exact (mem_filter.1 hu).1
  have hUi : ∀ u ∈ U, u ≠ i := fun u hu => (mem_erase.1 (hUD u hu)).1
  have hDi : #(D.erase i) + 1 = #D := card_erase_add_one hi
  have hsum : #{s ∈ F | i ∈ s} + #{s ∈ F | i ∉ s} = #F := card_filter_add_card_filter_not _
  set S₁ := U.image (fun u => ({i, u} : Finset α)) with hS₁
  have hS₀m : ∀ e ∈ S₀, e ∈ (D.erase i).powersetCard 2 ∧ e ∉ F := fun e he => by
    rw [hS₀] at he; exact mem_sdiff.1 he
  have hS₀i : ∀ e ∈ S₀, i ∉ e := fun e he h' =>
    notMem_erase i D ((mem_powersetCard.1 (hS₀m e he).1).1 h')
  have hS₀D : ∀ e ∈ S₀, e ∈ D.powersetCard 2 := fun e he =>
    powersetCard_mono (erase_subset _ _) (hS₀m e he).1
  have hS₁D : ∀ u ∈ U, ({i, u} : Finset α) ∈ D.powersetCard 2 := fun u hu =>
    pair_mem.2 ⟨i, hi, u, mem_of_mem_erase (hUD u hu), (hUi u hu).symm, rfl⟩
  have hS : D.powersetCard 2 \ F = S₀ ∪ S₁ := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs, hsF⟩ := mem_sdiff.1 hs
      by_cases his : i ∈ s
      · obtain ⟨a, ha, b, hb, hab, rfl⟩ := pair_mem.1 hs
        simp only [mem_insert, mem_singleton] at his
        refine mem_union_right _ ?_
        rcases his with rfl | rfl
        · exact mem_image.2 ⟨b, by rw [hU]; exact mem_filter.2 ⟨mem_erase.2 ⟨hab.symm, hb⟩, hsF⟩, rfl⟩
        · rw [pair_comm] at hsF ⊢
          exact mem_image.2 ⟨a, by rw [hU]; exact mem_filter.2 ⟨mem_erase.2 ⟨hab, ha⟩, hsF⟩, rfl⟩
      · refine mem_union_left _ ?_
        rw [hS₀]
        have := mem_powersetCard.1 hs
        exact mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_erase.2 ⟨this.1, his⟩, this.2⟩, hsF⟩
    · intro hs
      rcases mem_union.1 hs with hs | hs
      · exact mem_sdiff.2 ⟨hS₀D s hs, (hS₀m s hs).2⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
        refine mem_sdiff.2 ⟨hS₁D u hu, ?_⟩
        rw [hU] at hu; exact (mem_filter.1 hu).2
  have hd : Disjoint S₀ S₁ := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨u, _, rfl⟩ := mem_image.1 hs'
    exact hS₀i _ hs (by simp)
  have star_inj : ∀ u ∈ U, ∀ v ∈ U, ({i, u} : Finset α) = {i, v} → u = v := by
    intro u hu v _ huv
    have : u ∈ ({i, v} : Finset α) := by rw [← huv]; simp
    simpa [hUi u hu] using this
  have clique : ∀ x ∈ S₁, ∀ y ∈ S₁, x ≠ y → adj x y := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
    exact adj_of_common (hS₁D u hu) (hS₁D v hv) (p := i) (by simp) (by simp) hxy
  have cross : ∀ e ∈ S₀, ∀ u ∈ U, u ∈ e → adj e {i, u} := by
    intro e he u hu hue
    refine adj_of_common (hS₀D e he) (hS₁D u hu) hue (by simp) ?_
    rintro rfl; exact hS₀i _ he (by simp)
  -- at least two pairs of the rest touch any two given points
  have touch : ∀ v ∈ D.erase i, ∀ w ∈ D.erase i, v ≠ w →
      2 ≤ #{e ∈ S₀ | v ∈ e ∨ w ∈ e} := by
    intro v hv w hw hvw
    have h1 := card_touching (D.erase i) hv hw hvw
    have h2 : {e ∈ (D.erase i).powersetCard 2 | v ∈ e ∨ w ∈ e} ⊆
        {e ∈ S₀ | v ∈ e ∨ w ∈ e} ∪ {s ∈ F | i ∉ s} := by
      intro e he
      obtain ⟨he, h'⟩ := mem_filter.1 he
      by_cases heF : e ∈ F
      · exact mem_union_right _ (mem_filter.2 ⟨heF, fun hie =>
          notMem_erase i D ((mem_powersetCard.1 he).1 hie)⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨by rw [hS₀]; exact mem_sdiff.2 ⟨he, heF⟩, h'⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    omega
  -- both ends in the rest
  have case_same : ∀ a ∈ S₀, ∀ b ∈ S₀, a ≠ b → HP adj (S₀ ∪ S₁) a b := by
    intro a ha b hb hab
    obtain ⟨l, hl⟩ := h a ha b hb hab
    obtain ⟨p, hp, q, hq, hpq, hpqF⟩ := htri
    have he : ({p, q} : Finset α) ∈ S₀ := by
      rw [hS₀]
      exact mem_sdiff.2 ⟨pair_mem.2 ⟨p, hUD p hp, q, hUD q hq, hpq, rfl⟩, hpqF⟩
    have hlen : 2 ≤ l.length := by
      rw [hl.length_eq]; exact one_lt_card.2 ⟨a, ha, b, hb, hab⟩
    obtain ⟨l₁, u, v, l₂, rfl, huv⟩ := exists_step_at ((hl.mem _).2 he) hlen
    have huS : u ∈ S₀ := (hl.mem u).1 (by simp)
    have hvS : v ∈ S₀ := (hl.mem v).1 (by simp)
    have hadj : adj u v := by
      have := hl.chain
      rw [List.isChain_append_cons_cons] at this
      exact this.2.1
    -- the two members of the step have distinct representatives in `U`
    have rep : ∀ f ∈ S₀, adj ({p, q} : Finset α) f →
        ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x ∈ ({p, q} : Finset α) ∧ y ∈ f := by
      intro f hf hpf
      have hmeet : p ∈ f ∨ q ∈ f := by
        by_contra hcon
        push Not at hcon
        have : ({p, q} : Finset α) \ f = {p, q} := by
          ext b; simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hcon.1⟩
            · exact ⟨Or.inr rfl, hcon.2⟩
        have h1 := hpf.1
        rw [this, card_pair hpq] at h1
        omega
      rcases hmeet with h' | h'
      · exact ⟨q, hq, p, hp, hpq.symm, by simp, h'⟩
      · exact ⟨p, hp, q, hq, hpq, by simp, h'⟩
    obtain ⟨x, hx, y, hy, hxy, hxu, hyv⟩ : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ x ∈ u ∧ y ∈ v := by
      rcases huv with rfl | rfl
      · exact rep v hvS hadj
      · obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := rep u huS (adj_symm _ _ hadj)
        exact ⟨y, hy, x, hx, hxy.symm, h2, h1⟩
    refine HP.splice hl (HP.clique clique (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (fun e => hxy (star_inj x hx y hy e))) (cross u huS x hx hxu)
      (adj_symm _ _ (cross v hvS y hy hyv)) hd
  -- one end in the star
  have case_diff : ∀ u ∈ U, ∀ b ∈ S₀, HP adj (S₀ ∪ S₁) {i, u} b := by
    intro u hu b hb
    obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ : ∃ w₁ ∈ U.erase u, ∃ w₂ ∈ U.erase u, w₁ ≠ w₂ :=
      one_lt_card.1 (by rw [card_erase_of_mem hu]; omega)
    have ht := touch w₁ (hUD _ (mem_of_mem_erase hw₁)) w₂ (hUD _ (mem_of_mem_erase hw₂)) hw
    obtain ⟨e, he, heb⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two ht) b
    obtain ⟨heS, he⟩ := mem_filter.1 he
    obtain ⟨w, hw, hwe⟩ : ∃ w ∈ U.erase u, w ∈ e := by
      rcases he with he | he
      · exact ⟨w₁, hw₁, he⟩
      · exact ⟨w₂, hw₂, he⟩
    obtain ⟨hwu, hwU⟩ := mem_erase.1 hw
    rw [union_comm]
    exact HP.append (HP.clique clique (mem_image_of_mem _ hu) (mem_image_of_mem _ hwU)
      (fun e => hwu (star_inj u hu w hwU e).symm)) (h e heS b hb heb)
      (adj_symm _ _ (cross e heS w hwU hwe)) hd.symm
  -- both ends in the star
  have case_star : ∀ u ∈ U, ∀ w ∈ U, u ≠ w → (∃ e ∈ S₀, u ∈ e) →
      (∃ z ∈ U, z ≠ u ∧ z ≠ w ∧ ∃ e ∈ S₀, z ∈ e) → HP adj (S₀ ∪ S₁) {i, u} {i, w} := by
    rintro u hu w hw huw ⟨e, heS, hue⟩ ⟨z, hz, hzu, hzw, f, hfS, hzf⟩
    obtain ⟨e, heS, hue, f, hfS, hzf, hef⟩ :
        ∃ e ∈ S₀, u ∈ e ∧ ∃ f ∈ S₀, z ∈ f ∧ e ≠ f := by
      by_cases hef : e = f
      · subst hef
        have ht := touch u (hUD _ hu) z (hUD _ hz) hzu.symm
        obtain ⟨g, hg, hge⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two ht) e
        obtain ⟨hgS, hg⟩ := mem_filter.1 hg
        rcases hg with hg | hg
        · exact ⟨g, hgS, hg, e, heS, hzf, hge⟩
        · exact ⟨e, heS, hue, g, hgS, hg, hge.symm⟩
      · exact ⟨e, heS, hue, f, hfS, hzf, hef⟩
    have hS₁e : S₁ = {({i, u} : Finset α)} ∪ S₁.erase {i, u} := by
      rw [← insert_eq]
      exact (insert_erase (mem_image_of_mem (fun u => ({i, u} : Finset α)) hu)).symm
    have hwe : ({i, w} : Finset α) ∈ S₁.erase {i, u} :=
      mem_erase.2 ⟨fun e => huw (star_inj w hw u hu e).symm, mem_image_of_mem _ hw⟩
    have hze : ({i, z} : Finset α) ∈ S₁.erase {i, u} :=
      mem_erase.2 ⟨fun e => hzu (star_inj z hz u hu e), mem_image_of_mem _ hz⟩
    have hsub : S₁.erase {i, u} ⊆ S₁ := erase_subset _ _
    have p1 : HP adj (S₁.erase {i, u}) {i, z} {i, w} :=
      HP.clique (fun x hx y hy => clique x (hsub hx) y (hsub hy)) hze hwe
        (fun e => hzw (star_inj z hz w hw e))
    have p2 := HP.append (h e heS f hfS hef) p1 (cross f hfS z hz hzf) (hd.mono_right hsub)
    have p3 := HP.append (HP.single (r := adj) ({i, u} : Finset α)) p2
      (adj_symm _ _ (cross e heS u hu hue)) (by
        rw [disjoint_singleton_left, mem_union]
        rintro (h' | h')
        · exact disjoint_left.1 hd h' (mem_image_of_mem _ hu)
        · exact notMem_erase _ _ h')
    convert p3 using 1
    ext x
    simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · rintro (h' | h')
      · exact Or.inr (Or.inl h')
      · by_cases hx : x = {i, u}
        · exact Or.inl hx
        · exact Or.inr (Or.inr ⟨hx, h'⟩)
    · rintro (rfl | h' | h')
      · exact Or.inr (mem_image_of_mem _ hu)
      · exact Or.inl h'
      · exact Or.inr h'.2
  -- at most one point is isolated in the rest
  have iso : ∀ v ∈ D.erase i, ∀ w ∈ D.erase i, v ≠ w → (¬ ∃ e ∈ S₀, v ∈ e) → ∃ e ∈ S₀, w ∈ e := by
    intro v hv w hw hvw h1
    have ht := touch v hv w hw hvw
    obtain ⟨e, he⟩ := card_pos.1 (lt_of_lt_of_le two_pos ht)
    obtain ⟨heS, he⟩ := mem_filter.1 he
    rcases he with he | he
    · exact absurd ⟨e, heS, he⟩ h1
    · exact ⟨e, heS, he⟩
  have third : ∀ u ∈ U, ∀ w ∈ U, u ≠ w → ∃ z ∈ U, z ≠ u ∧ z ≠ w ∧ ∃ e ∈ S₀, z ∈ e := by
    intro u hu w hw huw
    have hc2 : #((U.erase u).erase w) + 2 = #U := by
      rw [card_erase_of_mem (mem_erase.2 ⟨huw.symm, hw⟩), card_erase_of_mem hu]; omega
    obtain ⟨z, hz⟩ : ((U.erase u).erase w).Nonempty := card_pos.1 (by omega)
    obtain ⟨hzw, hz'⟩ := mem_erase.1 hz
    obtain ⟨hzu, hzU⟩ := mem_erase.1 hz'
    by_cases hzS : ∃ e ∈ S₀, z ∈ e
    · exact ⟨z, hzU, hzu, hzw, hzS⟩
    -- all pairs at `z` outside `i` are faults, so `U` is larger
    have hz0 : #D ≤ #{s ∈ F | i ∉ s} + 2 := by
      have hsub : ((D.erase i).erase z).image (fun u => ({z, u} : Finset α)) ⊆
          {s ∈ F | i ∉ s} := by
        intro s hs
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
        obtain ⟨hvz, hvD⟩ := mem_erase.1 hv
        have hi' : i ∉ ({z, v} : Finset α) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(hUi z hzU).symm, (mem_erase.1 hvD).1.symm⟩
        refine mem_filter.2 ⟨?_, hi'⟩
        by_contra hF'
        refine hzS ⟨{z, v}, ?_, by simp⟩
        rw [hS₀]
        exact mem_sdiff.2 ⟨pair_mem.2 ⟨z, hUD z hzU, v, hvD, hvz.symm, rfl⟩, hF'⟩
      have := card_le_card hsub
      rw [card_image_of_injOn, card_erase_of_mem (hUD z hzU)] at this
      · omega
      · intro a ha b hb hab
        have ha' : a ≠ z := (mem_erase.1 (mem_coe.1 ha)).1
        have : a ∈ ({z, b} : Finset α) := by
          have h : a ∈ ({z, a} : Finset α) := by simp
          simp only at hab; rwa [hab] at h
        simpa [ha'] using this
    have hUc : #D ≤ #U + #{s ∈ F | i ∈ s} + 1 := by
      have hsub : ((D.erase i) \ U).image (fun u => ({i, u} : Finset α)) ⊆ {s ∈ F | i ∈ s} := by
        intro s hs
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
        obtain ⟨hv, hvU⟩ := mem_sdiff.1 hv
        refine mem_filter.2 ⟨?_, by simp⟩
        by_contra hF'
        exact hvU (by rw [hU]; exact mem_filter.2 ⟨hv, hF'⟩)
      have := card_le_card hsub
      rw [card_image_of_injOn, card_sdiff_of_subset (fun u hu => hUD u hu)] at this
      · omega
      · intro a ha b hb hab
        have ha' : a ≠ i := (mem_erase.1 (mem_sdiff.1 (mem_coe.1 ha)).1).1
        have : a ∈ ({i, b} : Finset α) := by
          have h : a ∈ ({i, a} : Finset α) := by simp
          simp only at hab; rwa [hab] at h
        simpa [ha'] using this
    obtain ⟨z', hz1, hz2⟩ := exists_mem_ne (by omega : 1 < #((U.erase u).erase w)) z
    obtain ⟨h1, h2⟩ := mem_erase.1 hz1
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    exact ⟨z', h4, h3, h1, iso z (hUD z hzU) z' (hUD z' h4) hz2.symm hzS⟩
  rw [hS]
  intro a ha b hb hab
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact case_same a ha b hb hab
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
    exact (case_diff u hu a ha).symm adj_symm
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    exact case_diff u hu b hb
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
    have huw : u ≠ w := by rintro rfl; exact hab rfl
    by_cases h1 : ∃ e ∈ S₀, u ∈ e
    · exact case_star u hu w hw huw h1 (third u hu w hw huw)
    · have h2 := iso u (hUD u hu) w (hUD w hw) huw h1
      exact (case_star w hw u hu huw.symm h2 (third w hw u hu huw.symm)).symm adj_symm

end step

/-- The points `u` with `{i, u}` surviving. -/
def live (D : Finset α) (F : Finset (Finset α)) (i : α) : Finset α :=
  (D.erase i).filter (fun u => ({i, u} : Finset α) ∉ F)

theorem pair_injOn {i : α} {S : Finset α} (hi : i ∉ S) :
    Set.InjOn (fun u => ({i, u} : Finset α)) (S : Set α) := by
  intro a ha b hb hab
  have ha' : a ≠ i := by rintro rfl; exact hi ha
  have : a ∈ ({i, b} : Finset α) := by
    rw [← show ({i, a} : Finset α) = {i, b} from hab]; simp
  simpa [ha'] using this

theorem card_live {D : Finset α} {F : Finset (Finset α)} (hF : F ⊆ D.powersetCard 2) {i : α}
    (hi : i ∈ D) : #(live D F i) + #{s ∈ F | i ∈ s} + 1 = #D := by
  have e : {s ∈ F | i ∈ s} =
      ((D.erase i).filter (fun u => ({i, u} : Finset α) ∈ F)).image (fun u => {i, u}) := by
    ext s
    simp only [mem_filter, mem_image, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := pair_mem.1 (hF h1)
      simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact ⟨b, ⟨⟨hab.symm, hb⟩, h1⟩, rfl⟩
      · exact ⟨a, ⟨⟨hab, ha⟩, by rwa [pair_comm]⟩, pair_comm _ _⟩
    · rintro ⟨u, ⟨_, h⟩, rfl⟩
      exact ⟨h, by simp⟩
  rw [e, card_image_of_injOn (pair_injOn fun h => notMem_erase i D (mem_filter.1 h).1), live,
    add_comm (#_) (#_), card_filter_add_card_filter_not, card_erase_add_one hi]

/-- A point with three surviving pairs that meets enough faults. -/
theorem exists_point {D : Finset α} {F : Finset (Finset α)} (hF : F ⊆ D.powersetCard 2)
    (hD : 7 ≤ #D) (hc : #F + 7 ≤ 2 * #D) :
    ∃ i ∈ D, 3 ≤ #(live D F i) ∧ #{s ∈ F | i ∉ s} + 9 ≤ 2 * #D := by
  have hsum : ∀ i, #{s ∈ F | i ∈ s} + #{s ∈ F | i ∉ s} = #F :=
    fun i => card_filter_add_card_filter_not _
  have inc : ∀ P : Finset α, ∑ i ∈ P, #{s ∈ F | i ∈ s} = ∑ s ∈ F, #(s ∩ P) := by
    intro P
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := F)
      (fun (i : α) (s : Finset α) => i ∈ s)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine sum_congr rfl fun s _ => ?_
    congr 1; ext i; simp only [mem_filter, mem_inter]; tauto
  set B := D.filter (fun i => #(live D F i) ≤ 2) with hB
  have hB2 : #B ≤ 2 := by
    by_contra hcon
    obtain ⟨P, hPB, hP⟩ := exists_subset_card_eq (show 3 ≤ #B by omega)
    have h1 : ∀ i ∈ P, #D ≤ #{s ∈ F | i ∈ s} + 3 := by
      intro i hi
      obtain ⟨hiD, h⟩ := mem_filter.1 (hPB hi)
      have := card_live hF hiD; omega
    have h2 : #P • #D ≤ ∑ i ∈ P, (#{s ∈ F | i ∈ s} + 3) := card_nsmul_le_sum _ _ _ h1
    rw [sum_add_distrib, inc, sum_const, hP] at h2
    have h3 : ∑ s ∈ F, #(s ∩ P) ≤ ∑ s ∈ F, (1 + if s ∈ P.powersetCard 2 then 1 else 0) := by
      refine sum_le_sum fun s hs => ?_
      have hs2 := (mem_powersetCard.1 (hF hs)).2
      have h4 := card_le_card (inter_subset_left (s₁ := s) (s₂ := P))
      by_cases h5 : #(s ∩ P) ≤ 1
      · omega
      · have h6 : s ∩ P = s := eq_of_subset_of_card_le inter_subset_left (by omega)
        have h7 : s ∈ P.powersetCard 2 := mem_powersetCard.2 ⟨inter_eq_left.1 h6, hs2⟩
        simp only [h7, ite_true]; omega
    rw [sum_add_distrib, sum_const, ← card_filter] at h3
    have h4 : #{s ∈ F | s ∈ P.powersetCard 2} ≤ 3 := by
      refine (card_le_card (fun s hs => (mem_filter.1 hs).2)).trans ?_
      rw [card_powersetCard, hP]; decide
    simp only [smul_eq_mul] at h2 h3
    omega
  obtain ⟨P, hBP, hPD, hP⟩ := exists_subsuperset_card_eq (filter_subset _ _ : B ⊆ D) hB2
    (by omega : 2 ≤ #D)
  by_contra hcon
  push Not at hcon
  have hd : ∀ i ∈ D \ P, #{s ∈ F | i ∈ s} + 2 * #D ≤ #F + 8 := by
    intro i hi
    obtain ⟨hiD, hiP⟩ := mem_sdiff.1 hi
    have h1 : 3 ≤ #(live D F i) := by
      by_contra h
      exact hiP (hBP (mem_filter.2 ⟨hiD, by omega⟩))
    have := hcon i hiD h1
    have := hsum i
    omega
  have hcard : #(D \ P) + 2 = #D := by rw [card_sdiff_of_subset hPD]; omega
  have h1 : #(F.erase P) ≤ ∑ s ∈ F.erase P, #(s ∩ (D \ P)) := by
    have := card_nsmul_le_sum (F.erase P) (fun s => #(s ∩ (D \ P))) 1 ?_
    · simpa using this
    · intro s hs
      obtain ⟨hsP, hs⟩ := mem_erase.1 hs
      have hs := mem_powersetCard.1 (hF hs)
      by_contra h
      have h0 : s ∩ (D \ P) = ∅ := card_eq_zero.1 (by omega)
      refine hsP (eq_of_subset_of_card_le (fun b hb => ?_) (by omega))
      by_contra hbP
      have : b ∈ s ∩ (D \ P) := mem_inter.2 ⟨hb, mem_sdiff.2 ⟨hs.1 hb, hbP⟩⟩
      rw [h0] at this; simp at this
  have h2 : ∑ s ∈ F.erase P, #(s ∩ (D \ P)) ≤ ∑ s ∈ F, #(s ∩ (D \ P)) :=
    sum_le_sum_of_subset (erase_subset _ _)
  have h3 := pred_card_le_card_erase (s := F) (a := P)
  rw [← inc] at h2
  obtain ⟨i₀, hi₀⟩ : (D \ P).Nonempty := card_pos.1 (by omega)
  have h4 := hd i₀ hi₀
  have h5 : ∑ i ∈ D \ P, #{s ∈ F | i ∈ s} ≤ #(D \ P) • (#F + 8 - 2 * #D) :=
    sum_le_card_nsmul _ _ _ fun i hi => by have := hd i hi; omega
  rw [smul_eq_mul] at h5
  rcases (show #F + 8 - 2 * #D = 0 ∨ #F + 8 - 2 * #D = 1 by omega) with h6 | h6 <;>
    rw [h6] at h5 <;> omega

/-- As before, and lying in a surviving triangle. -/
theorem exists_point_triangle {D : Finset α} {F : Finset (Finset α)}
    (hF : F ⊆ D.powersetCard 2) (hD : 7 ≤ #D) (hc : #F + 7 ≤ 2 * #D) :
    ∃ i ∈ D, 3 ≤ #(live D F i) ∧ #{s ∈ F | i ∉ s} + 9 ≤ 2 * #D ∧
      ∃ p ∈ live D F i, ∃ q ∈ live D F i, p ≠ q ∧ ({p, q} : Finset α) ∉ F := by
  obtain ⟨i, hi, h3, h9⟩ := exists_point hF hD hc
  by_cases htri : ∃ p ∈ live D F i, ∃ q ∈ live D F i, p ≠ q ∧ ({p, q} : Finset α) ∉ F
  · exact ⟨i, hi, h3, h9, htri⟩
  push Not at htri
  have hsum : ∀ i, #{s ∈ F | i ∈ s} + #{s ∈ F | i ∉ s} = #F :=
    fun i => card_filter_add_card_filter_not _
  have hcl := card_live hF hi
  set U := live D F i with hU
  have hUD : ∀ u ∈ U, u ∈ D.erase i := fun u hu => (mem_filter.1 hu).1
  have hUi : ∀ u ∈ U, ({i, u} : Finset α) ∉ F := fun u hu => (mem_filter.1 hu).2
  set W := (D.erase i) \ U with hW
  have hWc : #W + #U + 1 = #D := by
    have h := card_sdiff_add_card_eq_card (show U ⊆ D.erase i from fun u hu => hUD u hu)
    have := card_erase_add_one hi
    rw [← hW] at h
    omega
  have hiU : i ∉ U := fun h => notMem_erase i D (hUD i h)
  have hiW : i ∉ W := fun h => notMem_erase i D (mem_sdiff.1 h).1
  obtain ⟨u, hu, u₂, hu₂, huu⟩ : ∃ u ∈ U, ∃ u₂ ∈ U, u ≠ u₂ := one_lt_card.1 (by omega)
  have huD : u ∈ D := mem_of_mem_erase (hUD u hu)
  have hui : u ≠ i := fun h => hiU (h ▸ hu)
  have huW : u ∉ W := fun h => (mem_sdiff.1 h).2 hu
  -- a surviving triangle at `u` in `W`
  obtain ⟨w, hw, w', hw', hww, h1, h2, h4⟩ : ∃ w ∈ W, ∃ w' ∈ W, w ≠ w' ∧
      ({u, w} : Finset α) ∉ F ∧ ({u, w'} : Finset α) ∉ F ∧ ({w, w'} : Finset α) ∉ F := by
    by_contra hcon
    push Not at hcon
    obtain ⟨A, hAF, hAc, hAW⟩ : ∃ A ⊆ F, #W ≤ #A + 1 ∧ ∀ s ∈ A, i ∉ s ∧ ∃ w ∈ W, w ∈ s := by
      by_cases hw₀ : ∃ w₀ ∈ W, ({u, w₀} : Finset α) ∉ F
      · obtain ⟨w₀, hw₀, hw₀F⟩ := hw₀
        set g : α → Finset α := fun v => if ({u, v} : Finset α) ∈ F then {u, v} else {w₀, v}
        have hg : ∀ v ∈ W, v ∈ g v ∧ ∀ b ∈ g v, b = v ∨ b = u ∨ b = w₀ := by
          intro v _
          simp only [g]
          split_ifs <;> simp
        refine ⟨(W.erase w₀).image g, ?_, ?_, ?_⟩
        · intro s hs
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
          obtain ⟨hv0, hv⟩ := mem_erase.1 hv
          simp only [g]
          split_ifs with h
          · exact h
          · exact hcon w₀ hw₀ v hv hv0.symm hw₀F h
        · rw [card_image_of_injOn, card_erase_of_mem hw₀]
          · omega
          · intro a ha b hb hab
            obtain ⟨ha0, ha⟩ := mem_erase.1 (mem_coe.1 ha)
            obtain ⟨hb0, hb⟩ := mem_erase.1 (mem_coe.1 hb)
            have h := (hg a ha).1
            rw [hab] at h
            rcases (hg b hb).2 a h with h | h | h
            · exact h
            · exact absurd (h ▸ ha) huW
            · exact absurd h ha0
        · intro s hs
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
          have hv := mem_of_mem_erase hv
          refine ⟨fun h => ?_, v, hv, (hg v hv).1⟩
          rcases (hg v hv).2 i h with h | h | h
          · exact hiW (h ▸ hv)
          · exact hui h.symm
          · exact hiW (h ▸ hw₀)
      · push Not at hw₀
        refine ⟨W.image (fun v => {u, v}), ?_, ?_, ?_⟩
        · intro s hs
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
          exact hw₀ v hv
        · rw [card_image_of_injOn (pair_injOn huW)]; omega
        · intro s hs
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
          refine ⟨?_, v, hv, by simp⟩
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hui.symm, fun h => hiW (h ▸ hv)⟩
    have ht := card_touching U hu hu₂ huu
    set T := {e ∈ U.powersetCard 2 | u ∈ e ∨ u₂ ∈ e} with hT
    have hTU : ∀ s ∈ T, s ⊆ U := fun s hs => (mem_powersetCard.1 (mem_filter.1 hs).1).1
    have hTF : T ⊆ F := by
      intro s hs
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := pair_mem.1 (mem_filter.1 hs).1
      exact htri a ha b hb hab
    have d1 : Disjoint T A := by
      rw [disjoint_left]
      intro s hs hs'
      obtain ⟨_, w, hw, hws⟩ := hAW s hs'
      exact (mem_sdiff.1 hw).2 (hTU s hs hws)
    have hsub : T ∪ A ⊆ {s ∈ F | i ∉ s} := by
      intro s hs
      rcases mem_union.1 hs with hs | hs
      · exact mem_filter.2 ⟨hTF hs, fun h => hiU (hTU s hs h)⟩
      · exact mem_filter.2 ⟨hAF hs, (hAW s hs).1⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint d1] at this
    have := hsum i
    omega
  have hWD : ∀ w ∈ W, w ∈ D ∧ w ≠ i := fun w hw =>
    ⟨mem_of_mem_erase (mem_sdiff.1 hw).1, fun h => hiW (h ▸ hw)⟩
  have m1 : w ∈ live D F u :=
    mem_filter.2 ⟨mem_erase.2 ⟨fun h => huW (h ▸ hw), (hWD w hw).1⟩, h1⟩
  have m2 : w' ∈ live D F u :=
    mem_filter.2 ⟨mem_erase.2 ⟨fun h => huW (h ▸ hw'), (hWD w' hw').1⟩, h2⟩
  have m3 : i ∈ live D F u :=
    mem_filter.2 ⟨mem_erase.2 ⟨hui.symm, hi⟩, by rw [pair_comm]; exact hUi u hu⟩
  refine ⟨u, huD, ?_, ?_, w, m1, w', m2, hww, h4⟩
  · have : ({w, w', i} : Finset α) ⊆ live D F u := by
      intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    have := card_le_card this
    rwa [card_eq_three.2 ⟨w, w', i, hww, (hWD w hw).2, (hWD w' hw').2, rfl⟩] at this
  · have hsub : (U.erase u).image (fun v => ({u, v} : Finset α)) ⊆ {s ∈ F | u ∈ s} := by
      intro s hs
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
      obtain ⟨hvu, hv⟩ := mem_erase.1 hv
      exact mem_filter.2 ⟨htri u hu v hv hvu.symm, by simp⟩
    have := card_le_card hsub
    rw [card_image_of_injOn (pair_injOn (notMem_erase u U)), card_erase_of_mem hu] at this
    have := hsum u
    omega

/-- **Pairs.** The case `k = 2`, `n = 6` gives `k = 2` and every `n ≥ 6`. -/
theorem good_pairs (base : Good α 2 4) : ∀ y, 4 ≤ y → Good α 2 y := by
  intro y hy
  induction y, hy using Nat.le_induction with
  | base => exact base
  | succ y hy ih =>
    intro D hD F hF hc
    obtain ⟨i, hi, h3, h9, htri⟩ := exists_point_triangle hF (by omega) (by omega)
    refine pair_step hi (by omega) rfl h3 rfl h9 htri ?_
    have := ih (D.erase i) (by rw [card_erase_of_mem hi]; omega) {s ∈ F | i ∉ s} ?_ (by omega)
    · convert this using 1
      ext s
      simp only [mem_sdiff, mem_filter, not_and, not_not]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, fun h => absurd h b⟩
      · rintro ⟨a, b⟩
        exact ⟨a, fun h => notMem_erase i D ((mem_powersetCard.1 a).1 (b h))⟩
    · intro s hs
      obtain ⟨hs, his⟩ := mem_filter.1 hs
      have := mem_powersetCard.1 (hF hs)
      exact mem_powersetCard.2 ⟨subset_erase.2 ⟨this.1, his⟩, this.2⟩

end Johnson30
