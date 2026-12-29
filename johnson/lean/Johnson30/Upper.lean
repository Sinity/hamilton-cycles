/-
The upper bound, an observation of jamisans on MathOverflow 158635: keep a vertex and exactly two
of its neighbours.
-/
import Johnson30.Statement
import Mathlib.Tactic

namespace Johnson30

open Finset

/-- A vertex whose only neighbours are the two ends lies on no longer path. -/
theorem no_path {β : Type*} {r : β → β → Prop} {l : List β} {a b v w : β}
    (hnd : l.Nodup) (hch : l.IsChain r) (hhd : l.head? = some a) (hlt : l.getLast? = some b)
    (hv : v ∈ l) (hw : w ∈ l) (hav : a ≠ v) (hbv : b ≠ v)
    (hpre : ∀ p ∈ l, r p v → p = a ∨ p = b) (hsuc : ∀ q ∈ l, r v q → q = a ∨ q = b)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwv : w ≠ v) : False := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
  rcases List.eq_nil_or_concat s with rfl | ⟨s', p, rfl⟩
  · simp at hhd; exact hav hhd.symm
  cases t with
  | nil => simp at hlt; exact hbv hlt.symm
  | cons q t =>
    have hpv : r p v ∧ r v q := by
      have e : (s'.concat p ++ v :: q :: t) = s' ++ p :: v :: (q :: t) := by simp
      rw [e, List.isChain_append_cons_cons] at hch
      exact ⟨hch.2.1, by have := hch.2.2; rw [List.isChain_cons_cons] at this; exact this.1⟩
    have hp := hpre p (by simp) hpv.1
    have hq := hsuc q (by simp) hpv.2
    have hpq : p ≠ q := by rintro rfl; simp [List.nodup_append'] at hnd
    simp only [List.concat_eq_append, List.append_assoc, List.singleton_append,
      List.nodup_append', List.nodup_cons, List.mem_cons, not_or, List.disjoint_cons_right] at hnd
    simp only [List.concat_eq_append, List.append_assoc, List.singleton_append, List.head?_append,
      List.head?_cons, List.getLast?_append, List.getLast?_cons_cons, List.mem_append,
      List.mem_cons] at hhd hlt hw
    rcases hp with rfl | rfl
    · have hs' : s' = [] := by
        cases s' with
        | nil => rfl
        | cons x s' =>
          simp only [List.head?_cons, Option.some_or, Option.some.injEq] at hhd
          subst hhd; simp at hnd
      subst hs'
      have hqb : q = b := hq.resolve_left (fun h => hpq h.symm)
      subst hqb
      have ht : t = [] := by
        rcases List.eq_nil_or_concat t with h | ⟨t', y, rfl⟩
        · exact h
        · simp [List.getLast?_cons] at hlt
          subst hlt; simp at hnd
      subst ht
      simp at hw; tauto
    · have hqa : q = a := hq.resolve_right (fun h => hpq h.symm)
      rcases List.eq_nil_or_concat t with rfl | ⟨t', y, rfl⟩
      · simp at hlt; exact hpq hlt.symm
      · simp [List.getLast?_cons] at hlt
        subst hlt; simp at hnd

variable {n k : ℕ}

instance : DecidableRel (johnson n k).Adj := fun s t =>
  inferInstanceAs (Decidable (#(s.1 ∩ t.1) + 1 = k))

/-- The degree of `J(n, k)` is at most `k * (n - k)`. -/
theorem degree_le (v : Vertex n k) :
    #{t : Vertex n k | (johnson n k).Adj v t} ≤ k * (n - k) := by
  have h : #((v.1.powersetCard 1) ×ˢ (v.1ᶜ.powersetCard 1)) = k * (n - k) := by
    rw [card_product, card_powersetCard, card_powersetCard, card_compl, v.2]; simp
  rw [← h]
  refine card_le_card_of_injOn (fun t => (v.1 \ t.1, t.1 \ v.1)) ?_ ?_
  · intro t ht
    have ht : #(v.1 ∩ t.1) + 1 = k := (mem_filter.1 (mem_coe.1 ht)).2
    have h1 := card_sdiff_add_card_inter v.1 t.1
    have h2 := card_sdiff_add_card_inter t.1 v.1
    rw [inter_comm] at h2
    rw [v.2] at h1; rw [t.2] at h2
    refine mem_coe.2 (mem_product.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, by simp only; omega⟩,
      mem_powersetCard.2 ⟨fun a ha => ?_, by simp only; omega⟩⟩)
    exact mem_compl.2 (mem_sdiff.1 ha).2
  · intro s _ t _ hst
    simp only [Prod.mk.injEq] at hst
    refine Subtype.ext ?_
    have key : ∀ u : Finset (Fin n), u = (v.1 \ (v.1 \ u)) ∪ (u \ v.1) := by
      intro u; ext a; simp only [mem_union, mem_sdiff]; tauto
    rw [key s.1, key t.1, hst.1, hst.2]

/-- `k * h - 2` deletions can destroy Hamilton connectivity. -/
theorem upper_bound {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) :
    ∃ F : Finset (Vertex (k + h) k), #F ≤ k * h - 2 ∧
      ¬ HamiltonConnected (deleted (k + h) k F) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin (k + h)), #S = k := by
    obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (k + h)))) (n := k)
      (by simp)
    exact ⟨S, hS⟩
  obtain ⟨j₁, hj₁, j₂, hj₂, hj⟩ : ∃ j₁ ∈ S, ∃ j₂ ∈ S, j₁ ≠ j₂ := one_lt_card.1 (by omega)
  obtain ⟨i₁, hi₁, i₂, hi₂, hi⟩ : ∃ i₁ ∈ Sᶜ, ∃ i₂ ∈ Sᶜ, i₁ ≠ i₂ :=
    one_lt_card.1 (by rw [card_compl, hS]; simp; omega)
  rw [mem_compl] at hi₁ hi₂
  let v : Vertex (k + h) k := ⟨S, hS⟩
  have nb : ∀ i ∉ S, #(insert i (S.erase j₁)) = k := by
    intro i hi
    rw [card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)), card_erase_of_mem hj₁]; omega
  let a : Vertex (k + h) k := ⟨insert i₁ (S.erase j₁), nb i₁ hi₁⟩
  let b : Vertex (k + h) k := ⟨insert i₂ (S.erase j₁), nb i₂ hi₂⟩
  have hi₁' : i₁ ∉ insert i₂ ((S.erase j₁).erase j₂) := by
    simp only [mem_insert, mem_erase, not_or]; exact ⟨hi, fun h => hi₁ h.2.2⟩
  have hi₂' : i₂ ∉ (S.erase j₁).erase j₂ := fun h => hi₂ (mem_of_mem_erase (mem_of_mem_erase h))
  let w : Vertex (k + h) k := ⟨insert i₁ (insert i₂ ((S.erase j₁).erase j₂)), by
    rw [card_insert_of_notMem hi₁', card_insert_of_notMem hi₂',
      card_erase_of_mem (mem_erase.2 ⟨hj.symm, hj₂⟩), card_erase_of_mem hj₁]; omega⟩
  have hab : a ≠ b := by
    intro h
    have h : insert i₁ (S.erase j₁) = insert i₂ (S.erase j₁) := congrArg Subtype.val h
    have : i₁ ∈ insert i₂ (S.erase j₁) := h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_erase] at this
    rcases this with h | h
    · exact hi h
    · exact hi₁ h.2
  have adjS : ∀ i ∉ S, #(S ∩ insert i (S.erase j₁)) + 1 = k := by
    intro i hi
    have : S ∩ insert i (S.erase j₁) = S.erase j₁ := by
      ext c; simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨h1, rfl | h2⟩
        · exact absurd h1 hi
        · exact h2
      · exact fun h => ⟨h.2, Or.inr h⟩
    rw [this, card_erase_of_mem hj₁]; omega
  have hva : (johnson (k + h) k).Adj v a := adjS i₁ hi₁
  have hvb : (johnson (k + h) k).Adj v b := adjS i₂ hi₂
  have hvw : ¬ (johnson (k + h) k).Adj v w := by
    intro h'
    have h' : #(S ∩ insert i₁ (insert i₂ ((S.erase j₁).erase j₂))) + 1 = k := h'
    have : S ∩ insert i₁ (insert i₂ ((S.erase j₁).erase j₂)) = (S.erase j₁).erase j₂ := by
      ext c; simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨h1, rfl | rfl | h2⟩
        · exact absurd h1 hi₁
        · exact absurd h1 hi₂
        · exact h2
      · exact fun h => ⟨h.2.2, Or.inr (Or.inr h)⟩
    rw [this, card_erase_of_mem (mem_erase.2 ⟨hj.symm, hj₂⟩), card_erase_of_mem hj₁] at h'
    omega
  have hwv : w ≠ v := by
    intro h'
    have h' : insert i₁ (insert i₂ ((S.erase j₁).erase j₂)) = S := congrArg Subtype.val h'
    exact hi₁ (h' ▸ mem_insert_self _ _)
  set N : Finset (Vertex (k + h) k) := {t | (johnson (k + h) k).Adj v t} with hN
  have haN : a ∈ N := mem_filter.2 ⟨mem_univ _, hva⟩
  have hbN : b ∈ N := mem_filter.2 ⟨mem_univ _, hvb⟩
  refine ⟨(N.erase a).erase b, ?_, fun hcon => ?_⟩
  · have h1 := degree_le v
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hbN⟩), card_erase_of_mem haN]
    have h2 : k + h - k = h := by omega
    rw [h2] at h1
    change #N ≤ _ at h1
    omega
  set F := (N.erase a).erase b with hF
  have haF : a ∉ F := by simp [hF]
  have hbF : b ∉ F := by simp [hF]
  have hvF : v ∉ F := fun h' =>
    (johnson (k + h) k).loopless.irrefl v
      (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase h'))).2
  have hwF : w ∉ F := fun h' => hvw (mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase h'))).2
  have near : ∀ p : {t // t ∉ F}, (johnson (k + h) k).Adj v p.1 → p = ⟨a, haF⟩ ∨ p = ⟨b, hbF⟩ := by
    rintro ⟨p, hp⟩ hvp
    by_contra h'
    push Not at h'
    refine hp (mem_erase.2 ⟨fun e => h'.2 (Subtype.ext e), mem_erase.2
      ⟨fun e => h'.1 (Subtype.ext e), mem_filter.2 ⟨mem_univ _, hvp⟩⟩⟩)
  obtain ⟨p, hp⟩ := hcon ⟨a, haF⟩ ⟨b, hbF⟩ (fun e => hab (congrArg Subtype.val e))
  have hne : ∀ {s t : Vertex (k + h) k} (hs : s ∉ F) (ht : t ∉ F), s ≠ t →
      (⟨s, hs⟩ : {t // t ∉ F}) ≠ ⟨t, ht⟩ := fun _ _ h' e => h' (congrArg Subtype.val e)
  refine no_path (l := p.support) (v := ⟨v, hvF⟩) (w := ⟨w, hwF⟩) hp.isPath.support_nodup
    p.isChain_adj_support (by rw [List.head?_eq_some_head p.support_ne_nil, p.head_support])
    (by rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]) (hp.mem_support _) (hp.mem_support _)
    (hne _ _ hva.ne') (hne _ _ hvb.ne') (fun q _ hq => near q ?_) (fun q _ hq => near q hq)
    (hne _ _ ?_) (hne _ _ ?_) (hne _ _ hwv)
  · exact SimpleGraph.Adj.symm hq
  · rintro h'; exact hvw (h' ▸ hva)
  · rintro h'; exact hvw (h' ▸ hvb)

end Johnson30
