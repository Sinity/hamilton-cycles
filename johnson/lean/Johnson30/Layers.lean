/-
Sets of fixed size, their exchanges, the complement, and the two layers of a coordinate.
-/
import Johnson30.Join
import Mathlib.Data.Finset.Powerset

namespace Johnson30

open Finset

variable {α : Type*} [DecidableEq α]

/-- One exchange takes `s` to `t`. -/
def adj (s t : Finset α) : Prop := #(s \ t) = 1 ∧ #(t \ s) = 1

instance : DecidableRel (adj (α := α)) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem adj_symm (s t : Finset α) (h : adj s t) : adj t s := ⟨h.2, h.1⟩

/-- After at most `x * y - 3` deletions the `x`-subsets of any `x + y` points are
Hamilton-connected. -/
def Good (α : Type*) [DecidableEq α] (x y : ℕ) : Prop :=
  ∀ D : Finset α, #D = x + y → ∀ F ⊆ D.powersetCard x, #F + 3 ≤ x * y →
    HConn adj (D.powersetCard x \ F)

theorem sdiff_injOn (D : Finset α) : Set.InjOn (fun s => D \ s) {s | s ⊆ D} := by
  intro s hs t ht h
  simp only at h
  rw [← Finset.sdiff_sdiff_eq_self hs, ← Finset.sdiff_sdiff_eq_self ht, h]

theorem Good.compl {x y : ℕ} (h : Good α x y) : Good α y x := by
  intro D hD F hF hc
  have hinj := sdiff_injOn D
  have hFs : ∀ s ∈ F, s ⊆ D := fun s hs => (mem_powersetCard.1 (hF hs)).1
  have h' := h D (by omega) (F.image (fun s => D \ s)) ?_ ?_
  · have := h'.image (r' := adj) (fun s => D \ s)
      (hinj.mono fun s hs => (mem_powersetCard.1 (mem_sdiff.1 hs).1).1) ?_
    · convert this using 1
      ext s
      simp only [mem_sdiff, mem_powersetCard, mem_image, not_exists, not_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨D \ s, ⟨⟨sdiff_subset, ?_⟩, fun t ht e => ?_⟩, Finset.sdiff_sdiff_eq_self h1⟩
        · rw [card_sdiff_of_subset h1]; omega
        · have : t = s := hinj (hFs t ht) h1 e
          exact h3 (this ▸ ht)
      · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        refine ⟨⟨sdiff_subset, ?_⟩, fun ht => h3 _ ht (Finset.sdiff_sdiff_eq_self h1)⟩
        rw [card_sdiff_of_subset h1]; omega
    · intro s hs t ht hst
      have hs := (mem_powersetCard.1 (mem_sdiff.1 hs).1).1
      have ht := (mem_powersetCard.1 (mem_sdiff.1 ht).1).1
      have e1 : (D \ s) \ (D \ t) = t \ s := by
        ext a; have := @ht a; simp only [mem_sdiff]; tauto
      have e2 : (D \ t) \ (D \ s) = s \ t := by
        ext a; have := @hs a; simp only [mem_sdiff]; tauto
      exact ⟨by rw [e1]; exact hst.2, by rw [e2]; exact hst.1⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    have := mem_powersetCard.1 (hF ht)
    refine mem_powersetCard.2 ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset this.1]; omega
  · have := card_image_le (s := F) (f := fun s => D \ s)
    rw [mul_comm x y]; omega

/-! ### The layers of a coordinate -/

section layer

variable {D : Finset α} {i : α} {x : ℕ}

/-- The sets of the layer containing `i`. -/
def upper (D : Finset α) (i : α) (x : ℕ) : Finset (Finset α) :=
  ((D.erase i).powersetCard x).image (insert i)

theorem mem_upper {s : Finset α} : s ∈ upper D i x ↔ ∃ t ⊆ D.erase i, #t = x ∧ insert i t = s := by
  simp [upper, mem_powersetCard, and_assoc]

theorem layers (hi : i ∈ D) :
    D.powersetCard (x + 1) = (D.erase i).powersetCard (x + 1) ∪ upper D i x := by
  conv_lhs => rw [← insert_erase hi]
  rw [powersetCard_succ_insert (notMem_erase i D)]; rfl

theorem insert_injOn (D : Finset α) (i : α) : Set.InjOn (insert i) {t | t ⊆ D.erase i} := by
  intro s hs t ht h
  have hs' : i ∉ s := fun h => notMem_erase i D (hs h)
  have ht' : i ∉ t := fun h => notMem_erase i D (ht h)
  rw [← erase_insert hs', ← erase_insert ht', h]

theorem layer_disjoint : Disjoint ((D.erase i).powersetCard (x + 1)) (upper D i x) := by
  rw [disjoint_left]
  intro s hs hs'
  obtain ⟨t, _, _, rfl⟩ := mem_upper.1 hs'
  exact notMem_erase i D ((mem_powersetCard.1 hs).1 (mem_insert_self i t))

theorem adj_insert {s t : Finset α} (hs : i ∉ s) (ht : i ∉ t) (h : adj s t) :
    adj (insert i s) (insert i t) := by
  have e1 : insert i s \ insert i t = s \ t := by
    ext a; simp only [mem_sdiff, mem_insert]; by_cases h : a = i
    · subst h; simp [hs]
    · simp [h]
  have e2 : insert i t \ insert i s = t \ s := by
    ext a; simp only [mem_sdiff, mem_insert]; by_cases h : a = i
    · subst h; simp [ht]
    · simp [h]
  exact ⟨by rw [e1]; exact h.1, by rw [e2]; exact h.2⟩

/-- From the lower layer there are as many cross neighbours as the size of the set. -/
theorem cross_up {s : Finset α} (hs : s ∈ (D.erase i).powersetCard (x + 1)) :
    #{w ∈ upper D i x | adj s w} = x + 1 := by
  obtain ⟨hsD, hsc⟩ := mem_powersetCard.1 hs
  have his : i ∉ s := fun h => notMem_erase i D (hsD h)
  have : {w ∈ upper D i x | adj s w} = s.image (fun j => insert i (s.erase j)) := by
    ext w
    simp only [mem_filter, mem_upper, mem_image]
    constructor
    · rintro ⟨⟨t, ht, htc, rfl⟩, h1, h2⟩
      have hit : i ∉ t := fun h => notMem_erase i D (ht h)
      obtain ⟨a, ha⟩ := card_eq_one.1 h2
      have hai : a = i := by
        have : i ∈ insert i t \ s := by simp [his]
        rw [ha] at this; exact (mem_singleton.1 this).symm
      subst hai
      have hts : t ⊆ s := by
        intro b hb
        by_contra hbs
        have : b ∈ insert a t \ s := by simp [hb, hbs]
        rw [ha] at this
        rw [mem_singleton.1 this] at hb; exact hit hb
      obtain ⟨j, hj⟩ := card_eq_one.1 h1
      have hjs : j ∈ s ∧ j ∉ insert a t := by
        have : j ∈ s \ insert a t := by rw [hj]; simp
        simpa using this
      refine ⟨j, hjs.1, ?_⟩
      congr 1
      symm
      refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · refine mem_erase.2 ⟨fun e => hjs.2 ?_, hts hb⟩
        subst e; exact mem_insert_of_mem hb
      · rw [card_erase_of_mem hjs.1]; omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨s.erase j, (erase_subset _ _).trans hsD, ?_, rfl⟩, ?_, ?_⟩
      · rw [card_erase_of_mem hj]; omega
      · rw [card_eq_one]; refine ⟨j, ?_⟩
        ext b; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; by_contra h; exact h2 (Or.inr ⟨h, h1⟩)
        · rintro rfl; refine ⟨hj, ?_⟩
          rintro (h | h)
          · subst h; exact his hj
          · exact h.1 rfl
      · rw [card_eq_one]; refine ⟨i, ?_⟩
        ext b; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact absurd h1.2 h2
        · rintro rfl; exact ⟨Or.inl rfl, his⟩
  rw [this, card_image_of_injOn, hsc]
  intro a ha b hb hab
  simp only at hab
  have ha' : a ≠ i := fun h => his (h ▸ ha)
  by_contra hne
  have : a ∈ insert i (s.erase b) := mem_insert_of_mem (mem_erase.2 ⟨hne, ha⟩)
  rw [← hab] at this
  simp [ha'] at this

/-- From the upper layer there are as many as the points left out. -/
theorem cross_down {y : ℕ} (hi : i ∈ D) (hD : #D = x + 1 + y) {w : Finset α}
    (hw : w ∈ upper D i x) :
    #{s ∈ (D.erase i).powersetCard (x + 1) | adj s w} = y := by
  obtain ⟨t, ht, htc, rfl⟩ := mem_upper.1 hw
  have hit : i ∉ t := fun h => notMem_erase i D (ht h)
  have : {s ∈ (D.erase i).powersetCard (x + 1) | adj s (insert i t)} =
      ((D.erase i) \ t).image (fun j => insert j t) := by
    ext s
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hsD, hsc⟩, h1, h2⟩
      have his : i ∉ s := fun h => notMem_erase i D (hsD h)
      obtain ⟨a, ha⟩ := card_eq_one.1 h2
      have hai : a = i := by
        have : i ∈ insert i t \ s := by simp [his]
        rw [ha] at this; exact (mem_singleton.1 this).symm
      subst hai
      have hts : t ⊆ s := by
        intro b hb
        by_contra hbs
        have : b ∈ insert a t \ s := by simp [hb, hbs]
        rw [ha] at this
        rw [mem_singleton.1 this] at hb; exact hit hb
      obtain ⟨j, hj⟩ := card_eq_one.1 h1
      have hjs : j ∈ s ∧ j ∉ insert a t := by
        have : j ∈ s \ insert a t := by rw [hj]; simp
        simpa using this
      have hjt : j ∉ t := fun h => hjs.2 (mem_insert_of_mem h)
      refine ⟨j, mem_sdiff.2 ⟨hsD hjs.1, hjt⟩, ?_⟩
      refine eq_of_subset_of_card_le (insert_subset hjs.1 hts) ?_
      rw [card_insert_of_notMem hjt]; omega
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hjD, hjt⟩ := mem_sdiff.1 hj
      have hji : j ≠ i := (mem_erase.1 hjD).1
      refine ⟨⟨insert_subset hjD ht, by rw [card_insert_of_notMem hjt]; omega⟩, ?_, ?_⟩
      · rw [card_eq_one]; refine ⟨j, ?_⟩
        ext b; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact absurd (Or.inr h1) h2
        · rintro rfl; exact ⟨Or.inl rfl, fun h => h.elim hji hjt⟩
      · rw [card_eq_one]; refine ⟨i, ?_⟩
        ext b; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · exact absurd (Or.inr h1) h2
        · rintro rfl; exact ⟨Or.inl rfl, fun h => h.elim hji.symm hit⟩
  rw [this, card_image_of_injOn, card_sdiff_of_subset ht, card_erase_of_mem hi]
  · omega
  · intro a ha b hb hab
    simp only at hab
    have ha' : a ∉ t := (mem_sdiff.1 ha).2
    have : a ∈ insert b t := hab ▸ mem_insert_self a t
    simpa [ha'] using this

theorem upper_sdiff (F : Finset (Finset α)) :
    ((D.erase i).powersetCard x \ {t ∈ (D.erase i).powersetCard x | insert i t ∈ F}).image
      (insert i) = upper D i x \ F := by
  ext s
  simp only [mem_image, mem_sdiff, mem_filter, mem_upper, mem_powersetCard, not_and]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨t, h1.1, h1.2, rfl⟩, h2 h1⟩
  · rintro ⟨⟨t, h1, h2, rfl⟩, h3⟩
    exact ⟨t, ⟨⟨h1, h2⟩, fun _ => h3⟩, rfl⟩

theorem card_upper_faults (F : Finset (Finset α)) (hF : F ⊆ D.powersetCard (x + 1)) :
    #{t ∈ (D.erase i).powersetCard x | insert i t ∈ F} = #{s ∈ F | i ∈ s} := by
  rw [← card_image_of_injOn (f := insert i) ((insert_injOn D i).mono fun t ht =>
    (mem_powersetCard.1 (mem_filter.1 ht).1).1)]
  congr 1
  ext s
  simp only [mem_image, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨t, ⟨_, h⟩, rfl⟩
    exact ⟨h, mem_insert_self _ _⟩
  · rintro ⟨h1, h2⟩
    have := mem_powersetCard.1 (hF h1)
    refine ⟨s.erase i, ⟨⟨erase_subset_erase _ this.1, ?_⟩, ?_⟩, insert_erase h2⟩
    · rw [card_erase_of_mem h2]; omega
    · rwa [insert_erase h2]

theorem HConn.upper {F : Finset (Finset α)}
    (h : HConn adj ((D.erase i).powersetCard x \
      {t ∈ (D.erase i).powersetCard x | insert i t ∈ F})) :
    HConn adj (Johnson30.upper D i x \ F) := by
  rw [← upper_sdiff]
  have hn : ∀ t ∈ (D.erase i).powersetCard x \
      {t ∈ (D.erase i).powersetCard x | insert i t ∈ F}, t ⊆ D.erase i :=
    fun t ht => (mem_powersetCard.1 (mem_sdiff.1 ht).1).1
  refine HConn.image (insert i) ((insert_injOn D i).mono fun t ht => hn t (mem_coe.1 ht)) ?_ h
  intro s hs t ht hst
  exact adj_insert (fun h => notMem_erase i D (hn s hs h)) (fun h => notMem_erase i D (hn t ht h)) hst

end layer

end Johnson30
