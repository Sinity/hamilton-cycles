import Products30.SmallTree

/-!
# Large-cut bound and Lemma `tree` (spanning tree of small degree)
-/

namespace ProductCycles
open Finset SimpleGraph
open scoped Classical

/-- Along any walk in a graph, if the start satisfies `P` and the end does not, some edge crosses. -/
private lemma walk_cross {V : Type*} {G : SimpleGraph V} (P : V → Prop) {u v : V}
    (p : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b, G.Adj a b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hab, hu, hb⟩

/-- Hybrid-walk cut lower bound in a product of connected graphs:
`|S| * |Sᶜ| ≤ |bdy| * N * m`, where `bdy` is the set of ordered edges from `S` to `Sᶜ`. -/
lemma boxPi_large_cut {s m : ℕ} {V : Fin s → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {T : ∀ i, SimpleGraph (V i)} (hT : ∀ i, (T i).Connected) (hm : ∀ i, Fintype.card (V i) ≤ m)
    (S : Finset (∀ i, V i)) :
    #S * #Sᶜ ≤ #((S ×ˢ Sᶜ).filter fun p => (boxPi T).Adj p.1 p.2) *
      Fintype.card (∀ i, V i) * m := by
  let bdy := (S ×ˢ Sᶜ).filter fun p => (boxPi T).Adj p.1 p.2
  have hex : ∀ p ∈ S ×ˢ Sᶜ, ∃ q ∈ bdy, ∃ i : Fin s,
      q.1 i ≠ q.2 i ∧
      (∀ j : Fin s, j < i → p.2 j = q.1 j) ∧ (∀ j : Fin s, i < j → p.1 j = q.1 j) := by
    intro ⟨x, y⟩ hp
    have hx : x ∈ S := (mem_product.1 hp).1
    have hy : y ∉ S := mem_compl.1 (mem_product.1 hp).2
    let hyb (k : ℕ) : ∀ i : Fin s, V i := fun i => if i.1 < k then y i else x i
    have h0 : hyb 0 ∈ S := by convert hx; ext i; simp [hyb]
    have hs : hyb s ∉ S := by convert hy; ext i; simp [hyb, i.2]
    have hstep : ∃ k < s, hyb k ∈ S ∧ hyb (k + 1) ∉ S := by
      by_contra! hall
      have : ∀ k ≤ s, hyb k ∈ S := by
        intro k hk
        induction k with
        | zero => exact h0
        | succ k ih => exact hall k (by omega) (ih (by omega))
      exact hs (this s le_rfl)
    obtain ⟨k, hk, hkin, hkout⟩ := hstep
    let i : Fin s := ⟨k, hk⟩
    obtain ⟨w⟩ := hT i (x i) (y i)
    let lift (u : V i) : ∀ j : Fin s, V j := Function.update (hyb k) i u
    have hl1 : lift (x i) = hyb k := by
      ext j; by_cases hji : j = i
      · subst hji; simp [lift, hyb, i]
      · simp [lift, hji]
    have hl2 : lift (y i) = hyb (k + 1) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [lift, hyb, i]
      · simp only [lift, Function.update_of_ne hji, hyb]
        have hne : j.1 ≠ k := fun h => hji (Fin.ext h)
        have : (j.1 < k + 1) ↔ (j.1 < k) := by omega
        simp [this]
    obtain ⟨a, b, hab, ha, hb⟩ := walk_cross (fun u => lift u ∈ S) w (hl1 ▸ hkin) (hl2 ▸ hkout)
    refine ⟨(lift a, lift b), mem_filter.2 ⟨mem_product.2 ⟨ha, mem_compl.2 hb⟩,
      ⟨i, by simpa [lift] using hab, fun j hji => by simp [lift, hji]⟩⟩, i, by simp [lift, hab.ne], ?_, ?_⟩
    · intro j hji
      have hne : j ≠ i := ne_of_lt hji
      simp [lift, hne, hyb, show j.1 < k from hji]
    · intro j hji
      have hne : j ≠ i := ne_of_gt hji
      have hnot : ¬ j.1 < k := not_lt.2 (le_of_lt hji)
      simp [lift, hne, hyb, hnot]
  choose φ hφ_mem hφ_i hφ_ne hφ_lt hφ_gt using hex
  -- Count S ×ˢ Sᶜ fiberwise over bdy
  have hcard : #(S ×ˢ Sᶜ) = ∑ q ∈ bdy, #((S ×ˢ Sᶜ).filter fun p => ∃ hp : p ∈ S ×ˢ Sᶜ, φ p hp = q) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => if hp : p ∈ S ×ˢ Sᶜ then φ p hp else p)
      (t := bdy) (fun p hp => by
        have hp' : p ∈ S ×ˢ Sᶜ := hp
        simp only [hp', ↓reduceDIte]
        exact hφ_mem p hp')]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1; ext p; simp only [mem_filter, and_congr_right_iff]
    intro hp; simp [hp]
  rw [← card_product, hcard]
  calc ∑ q ∈ bdy, #((S ×ˢ Sᶜ).filter fun p => ∃ hp : p ∈ S ×ˢ Sᶜ, φ p hp = q)
      ≤ ∑ q ∈ bdy, (Fintype.card (∀ i, V i) * m) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨i, hi_adj, hi_eq⟩ := (mem_filter.1 hq).2
        let ψ (p : (∀ j, V j) × (∀ j, V j)) : (∀ j, V j) × V i :=
          (fun j => if j < i then p.1 j else p.2 j, p.1 i)
        have hinj : Set.InjOn ψ ((S ×ˢ Sᶜ).filter fun p => ∃ hp : p ∈ S ×ˢ Sᶜ, φ p hp = q) := by
          intro p1 hp1 p2 hp2 heq
          obtain ⟨hp1_mem, _, hφ1⟩ := mem_filter.1 hp1
          obtain ⟨hp2_mem, _, hφ2⟩ := mem_filter.1 hp2
          have hi1 : hφ_i p1 hp1_mem = i := by
            by_contra hne
            have := hi_eq (hφ_i p1 hp1_mem) hne
            exact (hφ1 ▸ hφ_ne p1 hp1_mem) this
          have hi2 : hφ_i p2 hp2_mem = i := by
            by_contra hne
            have := hi_eq (hφ_i p2 hp2_mem) hne
            exact (hφ2 ▸ hφ_ne p2 hp2_mem) this
          have h1 : ∀ j, (if j < i then p1.1 j else p1.2 j) = (if j < i then p2.1 j else p2.2 j) :=
            congrFun (congrArg Prod.fst heq)
          have h2 : p1.1 i = p2.1 i := congrArg Prod.snd heq
          refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
          · rcases lt_trichotomy j i with hlt | rfl | hgt
            · simpa [hlt] using h1 j
            · exact h2
            · have a1 := hφ_gt p1 hp1_mem j (hi1 ▸ hgt)
              have a2 := hφ_gt p2 hp2_mem j (hi2 ▸ hgt)
              rw [hφ1] at a1; rw [hφ2] at a2; exact a1.trans a2.symm
          · rcases lt_trichotomy j i with hlt | rfl | hgt
            · have a1 := hφ_lt p1 hp1_mem j (hi1 ▸ hlt)
              have a2 := hφ_lt p2 hp2_mem j (hi2 ▸ hlt)
              rw [hφ1] at a1; rw [hφ2] at a2; exact a1.trans a2.symm
            · simpa using h1 j
            · have hnot : ¬ j < i := not_lt.2 (le_of_lt hgt)
              simpa [hnot] using h1 j
        calc #((S ×ˢ Sᶜ).filter fun p => ∃ hp : p ∈ S ×ˢ Sᶜ, φ p hp = q)
            ≤ Fintype.card ((∀ j, V j) × V i) := by
              rw [← Finset.card_univ]
              exact Finset.card_le_card_of_injOn ψ (fun _ _ => mem_univ _) hinj
          _ = Fintype.card (∀ j, V j) * Fintype.card (V i) := Fintype.card_prod _ _
          _ ≤ Fintype.card (∀ j, V j) * m := Nat.mul_le_mul_left _ (hm i)
    _ = #bdy * (Fintype.card (∀ i, V i) * m) := by rw [Finset.sum_const, smul_eq_mul]
    _ = #bdy * Fintype.card (∀ i, V i) * m := by ring

end ProductCycles
