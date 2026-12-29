/-
Section 3 of the paper: a coordinate satisfying (1) exists, except in one configuration.
-/
import Johnson30.Layers

namespace Johnson30

open Finset

variable {α : Type*} [DecidableEq α]

/-- Double counting of the incidences between faults and the coordinates in `L`. -/
theorem incidences (F : Finset (Finset α)) (L : Finset α) :
    ∑ i ∈ L, #{s ∈ F | i ∈ s} = ∑ s ∈ F, #(s ∩ L) := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L) (t := F)
    (fun (i : α) (s : Finset α) => i ∈ s)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this]
  refine sum_congr rfl fun s _ => ?_
  congr 1; ext i; simp only [mem_filter, mem_inter]; tauto

/-- The number of high coordinates cannot be too small. -/
theorem low_count {x y : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hxy : ¬ (x = 3 ∧ y = 3))
    {D C : Finset α} (hD : #D = x + y) {F : Finset (Finset α)} (hF : F ⊆ D.powersetCard x)
    (hf : #F + 3 ≤ x * y) (hC : C ⊆ D) (hc : #C < x)
    (low : ∀ i ∈ D \ C, #{s ∈ F | i ∈ s} + x * y ≤ #F + x + 2) : False := by
  obtain ⟨q, hq⟩ : ∃ q, x = #C + q := ⟨x - #C, by omega⟩
  have hL : #(D \ C) = y + q := by rw [card_sdiff_of_subset hC]; omega
  obtain ⟨s, hs⟩ : ∃ s, x * y = #F + 3 + s := ⟨x * y - (#F + 3), by omega⟩
  obtain ⟨i₀, hi₀⟩ : (D \ C).Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha⟩ : ∃ a, x = a + s + 1 := ⟨x - s - 1, by have := low i₀ hi₀; omega⟩
  have up : ∑ i ∈ D \ C, #{s ∈ F | i ∈ s} ≤ (y + q) * a := by
    refine (sum_le_card_nsmul _ _ a fun i hi => ?_).trans (by simp [hL])
    have := low i hi; omega
  rw [incidences] at up
  have each : ∀ t ∈ F, #C + #(t ∩ (D \ C)) ≥ x := by
    intro t ht
    have ht := mem_powersetCard.1 (hF ht)
    have e : t ∩ (D \ C) = t \ C := by
      ext b; have := @ht.1 b; simp only [mem_inter, mem_sdiff]; tauto
    rw [e, ← ht.2]
    have := card_sdiff_add_card_inter t C
    have := card_le_card (inter_subset_right (s₁ := t) (s₂ := C))
    omega
  have hf' : (a + s + 1) * y = #F + 3 + s := by rw [← ha]; exact hs
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · have hq1 : q = 1 := by omega
    subst hq1
    set I := (D \ C).image (fun j => insert j C) with hI
    have cI : #I ≤ y + 1 := card_image_le.trans hL.le
    have h2 : 2 * #F ≤ ∑ t ∈ F, #(t ∩ (D \ C)) + #{t ∈ F | t ∈ I} := by
      rw [card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun t ht => ?_
      have h1 := each t ht
      by_cases h : 2 ≤ #(t ∩ (D \ C))
      · omega
      · have h3 : #(t ∩ (D \ C)) = 1 := by omega
        obtain ⟨j, hj⟩ := card_eq_one.1 h3
        have ht' := mem_powersetCard.1 (hF ht)
        have hjm : j ∈ t ∩ (D \ C) := by rw [hj]; simp
        have hsub : t ⊆ insert j C := by
          intro b hb
          by_cases hbC : b ∈ C
          · exact mem_insert_of_mem hbC
          · have : b ∈ t ∩ (D \ C) := mem_inter.2 ⟨hb, mem_sdiff.2 ⟨ht'.1 hb, hbC⟩⟩
            rw [hj, mem_singleton] at this
            subst this; exact mem_insert_self _ _
        have hjL := (mem_inter.1 hjm).2
        have : t = insert j C := by
          refine eq_of_subset_of_card_le hsub ?_
          rw [card_insert_of_notMem (mem_sdiff.1 hjL).2]; omega
        have hmem : t ∈ I := mem_image.2 ⟨j, hjL, this.symm⟩
        simp [hmem, h3]
    have h3 : #{t ∈ F | t ∈ I} ≤ y + 1 :=
      (card_le_card (fun t ht => (mem_filter.1 ht).2)).trans cI
    have h4 : 2 * #F ≤ (y + 1) * a + (y + 1) := by omega
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 3 := ⟨y - 3, by omega⟩
    have h5 : a * (z + 2) + 2 * s * (z + 2) + z + 3 ≤ 7 := by nlinarith
    have h6 : 2 ≤ a + s := by omega
    have hz : z = 0 := by
      by_contra hz
      have : 1 ≤ z := by omega
      nlinarith
    subst hz
    omega
  · have h2 : q * #F ≤ ∑ t ∈ F, #(t ∩ (D \ C)) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun t ht => by have := each t ht; omega
    have h3 : q * #F ≤ (y + q) * a := h2.trans up
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 3 := ⟨y - 3, by omega⟩
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have h4 : #F = a + (a * (z + 2) + s * (z + 2) + z) := by nlinarith
    rw [h4] at h3
    have h5 : (p + 2) * (a * (z + 2) + s * (z + 2) + z) ≤ (z + 3) * a := by nlinarith
    have h6 : 2 * (a * (z + 2) + s * (z + 2) + z) ≤ (z + 3) * a :=
      (Nat.mul_le_mul_right _ (by omega)).trans h5
    have h7 : a * (z + 1) + 2 * s * (z + 2) + 2 * z ≤ 0 := by nlinarith
    have h8 : a = 0 := by
      by_contra h; have : 1 ≤ a := by omega
      nlinarith
    have h9 : s = 0 := by
      by_contra h; have : 1 ≤ s := by omega
      nlinarith
    omega

/-- The faults of the exceptional configuration: `C`, and its exchanges `C - j + i` except those
with `j = φ i`. -/
def exceptional (D C : Finset α) (φ : α → α) : Finset (Finset α) :=
  insert C (((D \ C) ×ˢ C).filter (fun p => p.2 ≠ φ p.1) |>.image
    (fun p => insert p.1 (C.erase p.2)))

/-- If the high coordinates are as many as the size of the sets, the faults are determined. -/
theorem exceptional_of_eq {x y : ℕ} (hx : 3 ≤ x) (hy : 4 ≤ y)
    {D C : Finset α} (hD : #D = x + y) {F : Finset (Finset α)} (hF : F ⊆ D.powersetCard x)
    (hf : #F + 3 ≤ x * y) (hC : C ⊆ D) (hc : #C = x)
    (low : ∀ i ∈ D \ C, #{s ∈ F | i ∈ s} + x * y ≤ #F + x + 2)
    (high : ∀ i ∈ C, #{s ∈ F | i ∉ s} + x * y ≤ #F + y + 2) :
    y = 4 ∧ ∃ φ : α → α, (∀ i ∈ D \ C, φ i ∈ C) ∧ (∀ j ∈ C, ∃ i ∈ D \ C, φ i = j) ∧
      F = exceptional D C φ := by
  have hL : #(D \ C) = y := by rw [card_sdiff_of_subset hC]; omega
  obtain ⟨s, hs⟩ : ∃ s, x * y = #F + 3 + s := ⟨x * y - (#F + 3), by omega⟩
  obtain ⟨i₀, hi₀⟩ : (D \ C).Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha⟩ : ∃ a, x = a + s + 1 := ⟨x - s - 1, by have := low i₀ hi₀; omega⟩
  have g_le : ∀ i ∈ D \ C, #{s ∈ F | i ∈ s} ≤ a := fun i hi => by have := low i hi; omega
  have up : ∑ i ∈ D \ C, #{s ∈ F | i ∈ s} ≤ y * a :=
    (sum_le_card_nsmul _ _ a g_le).trans (by simp [hL])
  have hCL : C ∩ (D \ C) = ∅ := by ext b; simp only [mem_inter, mem_sdiff, notMem_empty]; tauto
  have each : ∀ t ∈ F.erase C, 1 ≤ #(t ∩ (D \ C)) := by
    intro t ht
    obtain ⟨htC, ht⟩ := mem_erase.1 ht
    have ht := mem_powersetCard.1 (hF ht)
    by_contra hcon
    have h0 : t ∩ (D \ C) = ∅ := card_eq_zero.1 (by omega)
    refine htC (eq_of_subset_of_card_le (fun b hb => ?_) (by omega))
    by_contra hbC
    have : b ∈ t ∩ (D \ C) := mem_inter.2 ⟨hb, mem_sdiff.2 ⟨ht.1 hb, hbC⟩⟩
    rw [h0] at this; simp at this
  have hsumE : ∑ t ∈ F, #(t ∩ (D \ C)) = ∑ t ∈ F.erase C, #(t ∩ (D \ C)) := by
    by_cases h : C ∈ F
    · rw [← add_sum_erase _ _ h, hCL]; simp
    · rw [erase_eq_of_notMem h]
  have low' : #(F.erase C) ≤ ∑ t ∈ F.erase C, #(t ∩ (D \ C)) := by
    have := card_nsmul_le_sum (F.erase C) (fun t => #(t ∩ (D \ C))) 1 each
    simpa using this
  have hinc := incidences F (D \ C)
  have hce : #F ≤ #(F.erase C) + 1 := by have := pred_card_le_card_erase (s := F) (a := C); omega
  have hf' : (a + s + 1) * y = #F + 3 + s := by rw [← ha]; exact hs
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 4 := ⟨y - 4, by omega⟩
  have hsz : s * (z + 3) + z ≤ 0 := by
    have : #F ≤ (z + 4) * a + 1 := by omega
    nlinarith
  have hz : z = 0 := by omega
  have hs0 : s = 0 := by
    by_contra h; have : 1 ≤ s := by omega
    nlinarith
  subst hz; subst hs0
  have hFc : #F = 4 * a + 1 := by omega
  have hCF : C ∈ F := by
    by_contra h
    rw [erase_eq_of_notMem h] at low'
    omega
  have hEc : #(F.erase C) = 4 * a := by rw [card_erase_of_mem hCF]; omega
  have g_eq : ∀ i ∈ D \ C, #{s ∈ F | i ∈ s} = a := by
    have h1 : ∑ i ∈ D \ C, #{s ∈ F | i ∈ s} = ∑ i ∈ D \ C, a := by
      rw [sum_const, hL, smul_eq_mul]; omega
    exact (sum_eq_sum_iff_of_le g_le).1 h1
  have one : ∀ t ∈ F.erase C, 1 = #(t ∩ (D \ C)) := by
    refine (sum_eq_sum_iff_of_le each).1 ?_
    rw [sum_const, smul_eq_mul, mul_one]; omega
  -- every fault through a low coordinate is a single exchange
  have shape : ∀ t ∈ F, ∀ i ∈ D \ C, i ∈ t → ∃ j ∈ C, t = insert i (C.erase j) := by
    intro t ht i hi hit
    have htC : t ≠ C := by rintro rfl; exact (mem_sdiff.1 hi).2 hit
    have h1 := one t (mem_erase.2 ⟨htC, ht⟩)
    obtain ⟨b, hb⟩ := card_eq_one.1 h1.symm
    have hib : i ∈ t ∩ (D \ C) := mem_inter.2 ⟨hit, hi⟩
    rw [hb, mem_singleton] at hib; subst hib
    have ht' := mem_powersetCard.1 (hF ht)
    have hsub : t.erase i ⊆ C := by
      intro b hb'
      by_contra hbC
      have : b ∈ t ∩ (D \ C) :=
        mem_inter.2 ⟨mem_of_mem_erase hb', mem_sdiff.2 ⟨ht'.1 (mem_of_mem_erase hb'), hbC⟩⟩
      rw [hb, mem_singleton] at this
      exact (mem_erase.1 hb').1 this
    have hc1 : #(t.erase i) = a := by rw [card_erase_of_mem hit]; omega
    obtain ⟨j, hj⟩ : ∃ j, C \ t.erase i = {j} :=
      card_eq_one.1 (by rw [card_sdiff_of_subset hsub]; omega)
    have hjC : j ∈ C \ t.erase i := by rw [hj]; simp
    refine ⟨j, (mem_sdiff.1 hjC).1, ?_⟩
    have : t.erase i = C.erase j := by
      rw [← Finset.sdiff_sdiff_eq_self hsub, hj, sdiff_singleton_eq_erase]
    rw [← this, insert_erase hit]
  have inj : ∀ i ∈ D \ C, Set.InjOn (fun j => insert i (C.erase j)) (C : Set α) := by
    intro i hi j hj k hk hjk
    simp only at hjk
    by_contra hne
    have : j ∈ insert i (C.erase k) := mem_insert_of_mem (mem_erase.2 ⟨hne, hj⟩)
    rw [← hjk] at this
    have hji : j ≠ i := by rintro rfl; exact (mem_sdiff.1 hi).2 hj
    simp [hji] at this
  have miss : ∀ i ∈ D \ C, ∃ k ∈ C, ∀ j ∈ C, insert i (C.erase j) ∈ F ↔ j ≠ k := by
    intro i hi
    set J := C.filter (fun j => insert i (C.erase j) ∈ F) with hJ
    have hJC : J ⊆ C := filter_subset _ _
    have e : {s ∈ F | i ∈ s} = J.image (fun j => insert i (C.erase j)) := by
      ext t
      simp only [mem_filter, mem_image, hJ]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨j, hj, rfl⟩ := shape t h1 i hi h2
        exact ⟨j, ⟨hj, h1⟩, rfl⟩
      · rintro ⟨j, ⟨_, h2⟩, rfl⟩
        exact ⟨h2, mem_insert_self _ _⟩
    have hJa : #J = a := by
      rw [← g_eq i hi, e, card_image_of_injOn ((inj i hi).mono (coe_subset.2 hJC))]
    obtain ⟨k, hk⟩ : ∃ k, C \ J = {k} :=
      card_eq_one.1 (by rw [card_sdiff_of_subset hJC]; omega)
    have hkm : k ∈ C \ J := by rw [hk]; simp
    refine ⟨k, (mem_sdiff.1 hkm).1, fun j hj => ⟨?_, fun hne => ?_⟩⟩
    · rintro h rfl
      exact (mem_sdiff.1 hkm).2 (mem_filter.2 ⟨hj, h⟩)
    · by_contra h
      have : j ∈ C \ J := mem_sdiff.2 ⟨hj, fun h' => h (mem_filter.1 h').2⟩
      rw [hk, mem_singleton] at this
      exact hne this
  choose! φ hφC hφ using miss
  refine ⟨rfl, φ, hφC, ?_, ?_⟩
  · intro j hj
    by_contra hcon
    push Not at hcon
    have hsub : (D \ C).image (fun i => insert i (C.erase j)) ⊆ {s ∈ F | j ∉ s} := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
      refine mem_filter.2 ⟨(hφ i hi j hj).2 (Ne.symm (hcon i hi)), ?_⟩
      have hji : j ≠ i := by rintro rfl; exact (mem_sdiff.1 hi).2 hj
      simp [hji]
    have h1 := card_le_card hsub
    rw [card_image_of_injOn, hL] at h1
    · have := high j hj; omega
    · intro i hi k hk hik
      simp only at hik
      have hi' := (mem_sdiff.1 (mem_coe.1 hi)).2
      have : i ∈ insert k (C.erase j) := hik ▸ mem_insert_self i _
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd (mem_of_mem_erase h) hi'
  · ext t
    simp only [exceptional, mem_insert, mem_image, mem_filter, mem_product, Prod.exists]
    constructor
    · intro ht
      by_cases htC : t = C
      · exact Or.inl htC
      · right
        have h1 := one t (mem_erase.2 ⟨htC, ht⟩)
        obtain ⟨i, hi⟩ := card_eq_one.1 h1.symm
        have hi' : i ∈ t ∩ (D \ C) := by rw [hi]; simp
        obtain ⟨hit, hiL⟩ := mem_inter.1 hi'
        obtain ⟨j, hj, rfl⟩ := shape t ht i hiL hit
        exact ⟨i, j, ⟨⟨hiL, hj⟩, (hφ i hiL j hj).1 ht⟩, rfl⟩
    · rintro (rfl | ⟨i, j, ⟨⟨hi, hj⟩, hne⟩, rfl⟩)
      · exact hCF
      · exact (hφ i hi j hj).2 hne

/-- **Section 3.** Some coordinate satisfies (1), or the faults form the exceptional
configuration. -/
theorem coordinate {x y : ℕ} (hx : 3 ≤ x) (hy : 4 ≤ y)
    {D : Finset α} (hD : #D = x + y) {F : Finset (Finset α)} (hF : F ⊆ D.powersetCard x)
    (hf : #F + 3 ≤ x * y) :
    (∃ i ∈ D, #{s ∈ F | i ∉ s} + 3 ≤ x * (y - 1) ∧ #{s ∈ F | i ∈ s} + 3 ≤ (x - 1) * y) ∨
    (y = 4 ∧ ∃ C ⊆ D, #C = x ∧ ∃ φ : α → α, (∀ i ∈ D \ C, φ i ∈ C) ∧
      (∀ j ∈ C, ∃ i ∈ D \ C, φ i = j) ∧ F = exceptional D C φ) := by
  by_cases hgood : ∃ i ∈ D, #{s ∈ F | i ∉ s} + 3 ≤ x * (y - 1) ∧ #{s ∈ F | i ∈ s} + 3 ≤ (x - 1) * y
  · exact Or.inl hgood
  right
  push Not at hgood
  have hsum : ∀ i, #{s ∈ F | i ∈ s} + #{s ∈ F | i ∉ s} = #F :=
    fun i => card_filter_add_card_filter_not _
  have e1 : x * (y - 1) + x = x * y := by
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    simp; ring
  have e2 : (x - 1) * y + y = x * y := by
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    simp; ring
  set C := D.filter (fun i => #{s ∈ F | i ∉ s} + x * y ≤ #F + y + 2) with hC
  have hCD : C ⊆ D := filter_subset _ _
  have high : ∀ i ∈ C, #{s ∈ F | i ∉ s} + x * y ≤ #F + y + 2 := fun i hi => (mem_filter.1 hi).2
  have low : ∀ i ∈ D \ C, #{s ∈ F | i ∈ s} + x * y ≤ #F + x + 2 := by
    intro i hi
    obtain ⟨hi, hiC⟩ := mem_sdiff.1 hi
    have h1 : ¬ (#{s ∈ F | i ∉ s} + x * y ≤ #F + y + 2) := fun h => hiC (mem_filter.2 ⟨hi, h⟩)
    have h2 := hgood i hi
    have h3 := hsum i
    by_cases h4 : #{s ∈ F | i ∉ s} + 3 ≤ x * (y - 1)
    · have := h2 h4; omega
    · omega
  rcases lt_trichotomy (#C) x with hlt | heq | hgt
  · exact (low_count hx (by omega) (by omega) hD hF hf hCD hlt low).elim
  · obtain ⟨h4, φ, h⟩ := exceptional_of_eq hx hy hD hF hf hCD heq low high
    exact ⟨h4, C, hCD, heq, φ, h⟩
  · exfalso
    have hinj : Set.InjOn (fun s => D \ s) (F : Set (Finset α)) :=
      (sdiff_injOn D).mono fun s hs => (mem_powersetCard.1 (hF (mem_coe.1 hs))).1
    have hc : #(F.image (fun s => D \ s)) = #F := card_image_of_injOn hinj
    refine low_count (x := y) (y := x) (by omega) hx (by omega) (D := D) (C := D \ C) (by omega)
      (F := F.image (fun s => D \ s)) ?_ ?_ sdiff_subset ?_ ?_
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      have := mem_powersetCard.1 (hF ht)
      refine mem_powersetCard.2 ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset this.1]; omega
    · rw [hc, mul_comm]; exact hf
    · rw [card_sdiff_of_subset hCD]; omega
    · intro i hi
      rw [Finset.sdiff_sdiff_eq_self hCD] at hi
      have h1 := high i hi
      have e : {s ∈ F.image (fun s => D \ s) | i ∈ s} =
          {s ∈ F | i ∉ s}.image (fun s => D \ s) := by
        ext t
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨s, hs, rfl⟩, h⟩
          exact ⟨s, ⟨hs, (mem_sdiff.1 h).2⟩, rfl⟩
        · rintro ⟨s, ⟨hs, h⟩, rfl⟩
          exact ⟨⟨s, hs, rfl⟩, mem_sdiff.2 ⟨hCD hi, h⟩⟩
      rw [e, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _))), hc, mul_comm y x]
      exact h1

end Johnson30
