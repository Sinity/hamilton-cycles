/-
The finite cases of the induction: (4,2), (5,2), (6,2), (6,3) and the two exceptions.
-/
import Johnson30.Coordinate
import Johnson30.Data.FourTwoAll
import Johnson30.Data.FiveTwoAll
import Johnson30.Data.SixTwoAll
import Johnson30.Data.SixThreeAll
import Johnson30.Data.SevenThree
import Johnson30.Data.EightFour

namespace Johnson30

open Finset

variable {α : Type*} [DecidableEq α]

theorem good22 : Good α 2 2 := by
  refine good_of_range fun F hF hc => ?_
  change F ⊆ (range 4).powersetCard 2 at hF
  change HConn adj ((range 4).powersetCard 2 \ F)
  have hV : fullB 4 2 FourTwo.full = true := by decide +kernel
  have h0 : ∀ F ⊆ (range 4).powersetCard 2, #F = 0 → Reach 4 FourTwo.level0 F := reach_zero
  have h1 := reach_succ hV FourTwo.step0 h0
  have : #F = 0 ∨ #F = 1 := by omega
  rcases this with h | h
  · exact conn_of_reach hV FourTwo.paths0 hF (h0 F hF h)
  · exact conn_of_reach hV FourTwo.paths1 hF (h1 F hF h)

theorem good23 : Good α 2 3 := by
  refine good_of_range fun F hF hc => ?_
  change F ⊆ (range 5).powersetCard 2 at hF
  change HConn adj ((range 5).powersetCard 2 \ F)
  have hV : fullB 5 2 FiveTwo.full = true := by decide +kernel
  have h0 : ∀ F ⊆ (range 5).powersetCard 2, #F = 0 → Reach 5 FiveTwo.level0 F := reach_zero
  have h1 := reach_succ hV FiveTwo.step0 h0
  have h2 := reach_succ hV FiveTwo.step1 h1
  have h3 := reach_succ hV FiveTwo.step2 h2
  have : #F = 0 ∨ #F = 1 ∨ #F = 2 ∨ #F = 3 := by omega
  rcases this with h | h | h | h
  · exact conn_of_reach hV FiveTwo.paths0 hF (h0 F hF h)
  · exact conn_of_reach hV FiveTwo.paths1 hF (h1 F hF h)
  · exact conn_of_reach hV FiveTwo.paths2 hF (h2 F hF h)
  · exact conn_of_reach hV FiveTwo.paths3 hF (h3 F hF h)

theorem good24 : Good α 2 4 := by
  refine good_of_range fun F hF hc => ?_
  change F ⊆ (range 6).powersetCard 2 at hF
  change HConn adj ((range 6).powersetCard 2 \ F)
  have hV : fullB 6 2 SixTwo.full = true := by decide +kernel
  have h0 : ∀ F ⊆ (range 6).powersetCard 2, #F = 0 → Reach 6 SixTwo.level0 F := reach_zero
  have h1 := reach_succ hV SixTwo.step0 h0
  have h2 := reach_succ hV SixTwo.step1 h1
  have h3 := reach_succ hV SixTwo.step2 h2
  have h4 := reach_succ hV SixTwo.step3 h3
  have h5 := reach_succ hV SixTwo.step4 h4
  have : #F = 0 ∨ #F = 1 ∨ #F = 2 ∨ #F = 3 ∨ #F = 4 ∨ #F = 5 := by omega
  rcases this with h | h | h | h | h | h
  · exact conn_of_reach hV SixTwo.paths0 hF (h0 F hF h)
  · exact conn_of_reach hV SixTwo.paths1 hF (h1 F hF h)
  · exact conn_of_reach hV SixTwo.paths2 hF (h2 F hF h)
  · exact conn_of_reach hV SixTwo.paths3 hF (h3 F hF h)
  · exact conn_of_reach hV SixTwo.paths4 hF (h4 F hF h)
  · exact conn_of_reach hV SixTwo.paths5 hF (h5 F hF h)

theorem good33 : Good α 3 3 := by
  refine good_of_range fun F hF hc => ?_
  change F ⊆ (range 6).powersetCard 3 at hF
  change HConn adj ((range 6).powersetCard 3 \ F)
  have hV : fullB 6 3 SixThree.full = true := by decide +kernel
  have h0 : ∀ F ⊆ (range 6).powersetCard 3, #F = 0 → Reach 6 SixThree.level0 F := reach_zero
  have h1 := reach_succ hV SixThree.step0 h0
  have h2 := reach_succ hV SixThree.step1 h1
  have h3 := reach_succ hV SixThree.step2 h2
  have h4 := reach_succ hV SixThree.step3 h3
  have h5 := reach_succ hV SixThree.step4 h4
  have h6 := reach_succ hV SixThree.step5 h5
  have : #F = 0 ∨ #F = 1 ∨ #F = 2 ∨ #F = 3 ∨ #F = 4 ∨ #F = 5 ∨ #F = 6 := by omega
  rcases this with h | h | h | h | h | h | h
  · exact conn_of_reach hV SixThree.paths0 hF (h0 F hF h)
  · exact conn_of_reach hV SixThree.paths1 hF (h1 F hF h)
  · exact conn_of_reach hV SixThree.paths2 hF (h2 F hF h)
  · exact conn_of_reach hV SixThree.paths3 hF (h3 F hF h)
  · exact conn_of_reach hV SixThree.paths4 hF (h4 F hF h)
  · exact conn_of_reach hV SixThree.paths5 hF (h5 F hF h)
  · exact conn_of_reach hV SixThree.paths6 hF (h6 F hF h)

/-! ### The exceptional configurations -/

theorem exceptional_image {β : Type*} [DecidableEq β] {D C : Finset α} {φ : α → α} (e : α → β)
    (he : Set.InjOn e D) (hC : C ⊆ D) (hφ : ∀ i ∈ D \ C, φ i ∈ C) (φ' : β → β)
    (hφ' : ∀ i ∈ D \ C, φ' (e i) = e (φ i)) :
    (exceptional D C φ).image (fun s => s.image e) =
      exceptional (D.image e) (C.image e) φ' := by
  have hsd : D.image e \ C.image e = (D \ C).image e := by
    ext b
    simp only [mem_sdiff, mem_image, not_exists, not_and]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ⟨ha, fun h' => h a h' rfl⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, fun c hc hca => h (he (hC hc) ha hca ▸ hc)⟩
  have key : ∀ i j, j ∈ C →
      (insert i (C.erase j)).image e = insert (e i) ((C.image e).erase (e j)) := by
    intro i j hj
    rw [image_insert]
    congr 1
    ext b
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨fun h => h1 (he (hC h2) (hC hj) h), a, h2, rfl⟩
    · rintro ⟨h1, a, h2, rfl⟩
      exact ⟨a, ⟨fun h => h1 (by rw [h]), h2⟩, rfl⟩
  ext s
  simp only [exceptional, hsd, mem_image, mem_insert, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨t, (rfl | ⟨i, j, ⟨⟨hi, hj⟩, hne⟩, rfl⟩), rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨e i, e j, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, ?_⟩, (key i j hj).symm⟩
      rw [hφ' i hi]
      exact fun h => hne (he (hC hj) (hC (hφ i hi)) h)
  · rintro (rfl | ⟨_, _, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hne⟩, rfl⟩)
    · exact ⟨C, Or.inl rfl, rfl⟩
    · refine ⟨_, Or.inr ⟨i, j, ⟨⟨hi, hj⟩, ?_⟩, rfl⟩, key i j hj⟩
      rintro rfl; exact hne (hφ' i hi).symm

/-- Normal form of a map of four points onto three. -/
theorem normal3 : ∀ ψ : Fin 4 → Fin 3, (∀ j, ∃ i, ψ i = j) →
    ∃ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 3), ∀ i, (τ (ψ i)).val = (σ i).val % 3 := by
  decide +kernel

theorem normal4 (ψ : Fin 4 → Fin 4) (h : ∀ j, ∃ i, ψ i = j) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 4), ∀ i, (τ (ψ i)).val = (σ i).val % 4 := by
  have hb : Function.Bijective ψ := Finite.surjective_iff_bijective.1 h
  refine ⟨1, (Equiv.ofBijective ψ hb).symm, fun i => ?_⟩
  have : (Equiv.ofBijective ψ hb).symm (ψ i) = i := (Equiv.ofBijective ψ hb).symm_apply_apply i
  rw [this, Equiv.Perm.one_apply, Nat.mod_eq_of_lt i.2]

/-- The coordinates can be named so that `φ (x + i) = i % x`. -/
theorem exceptional_conn {x : ℕ}
    (normal : ∀ ψ : Fin 4 → Fin x, (∀ j, ∃ i, ψ i = j) →
      ∃ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin x), ∀ i, (τ (ψ i)).val = (σ i).val % x)
    (model : HConn adj ((range (x + 4)).powersetCard x \
      exceptional (range (x + 4)) (range x) (fun i => (i - x) % x)))
    {D C : Finset α} (hD : #D = x + 4) (hC : C ⊆ D) (hc : #C = x) {φ : α → α}
    (hφ : ∀ i ∈ D \ C, φ i ∈ C) (hs : ∀ j ∈ C, ∃ i ∈ D \ C, φ i = j)
    (hF : exceptional D C φ ⊆ D.powersetCard x) :
    HConn adj (D.powersetCard x \ exceptional D C φ) := by
  have hL : #(D \ C) = 4 := by rw [card_sdiff_of_subset hC]; omega
  set c := C.equivFinOfCardEq hc with hcdef
  set l := (D \ C).equivFinOfCardEq hL with hldef
  obtain ⟨σ, τ, h⟩ := normal
    (fun i => c ⟨φ (l.symm i), hφ _ (l.symm i).2⟩) (by
      intro j
      obtain ⟨i, hi, hij⟩ := hs (c.symm j) (c.symm j).2
      refine ⟨l ⟨i, hi⟩, ?_⟩
      simp [hij])
  let e : α → ℕ := fun a =>
    if h : a ∈ C then (τ (c ⟨a, h⟩)).val else if h : a ∈ D \ C then x + (σ (l ⟨a, h⟩)).val else 0
  have eC : ∀ a (ha : a ∈ C), e a = (τ (c ⟨a, ha⟩)).val := fun a ha => by simp [e, ha]
  have eL : ∀ a (ha : a ∈ D \ C), e a = x + (σ (l ⟨a, ha⟩)).val := fun a ha => by
    have : a ∉ C := (mem_sdiff.1 ha).2
    have hD' : a ∈ D := (mem_sdiff.1 ha).1
    simp [e, this, hD']
  have he : Set.InjOn e D := by
    intro a ha b hb hab
    by_cases h1 : a ∈ C <;> by_cases h2 : b ∈ C
    · rw [eC a h1, eC b h2] at hab
      exact congrArg Subtype.val (c.injective (τ.injective (Fin.ext hab)))
    · rw [eC a h1, eL b (mem_sdiff.2 ⟨hb, h2⟩)] at hab
      have := (τ (c ⟨a, h1⟩)).2; omega
    · rw [eL a (mem_sdiff.2 ⟨ha, h1⟩), eC b h2] at hab
      have := (τ (c ⟨b, h2⟩)).2; omega
    · rw [eL a (mem_sdiff.2 ⟨ha, h1⟩), eL b (mem_sdiff.2 ⟨hb, h2⟩)] at hab
      exact congrArg Subtype.val (l.injective (σ.injective (Fin.ext (Nat.add_left_cancel hab))))
  have hiC : C.image e = range x := by
    refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      rw [eC a ha]; exact mem_range.2 (τ (c ⟨a, ha⟩)).2
    · rw [card_image_of_injOn (he.mono (coe_subset.2 hC)), card_range, hc]
  have hiD : D.image e = range (x + 4) := by
    refine eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      by_cases h1 : a ∈ C
      · rw [eC a h1]; have := (τ (c ⟨a, h1⟩)).2; exact mem_range.2 (by omega)
      · rw [eL a (mem_sdiff.2 ⟨ha, h1⟩)]
        have := (σ (l ⟨a, mem_sdiff.2 ⟨ha, h1⟩⟩)).2; exact mem_range.2 (by omega)
    · rw [card_image_of_injOn he, card_range, hD]
  refine HConn.transport e he hF ?_
  rw [exceptional_image e he hC hφ (fun i => (i - x) % x), hiC, hiD]
  · exact model
  · intro i hi
    rw [eL i hi, eC _ (hφ i hi)]
    have := h (l ⟨i, hi⟩)
    simp only [Equiv.symm_apply_apply] at this
    rw [this, Nat.add_sub_cancel_left]

theorem model3 : HConn adj ((range (3 + 4)).powersetCard 3 \
    exceptional (range (3 + 4)) (range 3) (fun i => (i - 3) % 3)) := by
  have e : exceptional (range (3 + 4)) (range 3) (fun i => (i - 3) % 3) =
      ds 7 SevenThree.faults := by decide +kernel
  rw [e]
  exact rep_sound (V := SevenThree.full) (by decide +kernel) (by decide +kernel) SevenThree.paths

theorem model4 : HConn adj ((range (4 + 4)).powersetCard 4 \
    exceptional (range (4 + 4)) (range 4) (fun i => (i - 4) % 4)) := by
  have e : exceptional (range (4 + 4)) (range 4) (fun i => (i - 4) % 4) =
      ds 8 EightFour.faults := by decide +kernel
  rw [e]
  exact rep_sound (V := EightFour.full) (by decide +kernel) (by decide +kernel) EightFour.paths

end Johnson30
