import Products30.Perms

/-!
# The product of a family of cycles with a tree

`product_with_tree` is the lemma of Batagelj and Pisanski, for all cycles of a permutation at once:
if every cycle of `π` has at least `L ≥ 3` points and `T` is connected with maximum degree at most
`L`, the cycles over `C × V(T)` can be joined to one, for every cycle `C` of `π`.
-/

namespace ProductCycles
open Finset Equiv Equiv.Perm SimpleGraph

/-- In a connected graph every vertex except the root has a neighbour closer to the root. -/
theorem exists_parent {P : Type*} {T : SimpleGraph P} (hT : T.Connected) (ρ : P) :
    ∃ par : P → P, ∀ v, v ≠ ρ → T.Adj (par v) v ∧ T.dist ρ (par v) < T.dist ρ v := by
  have : ∀ v, v ≠ ρ → ∃ u, T.Adj u v ∧ T.dist ρ u < T.dist ρ v := by
    intro v hv
    obtain ⟨p, hp⟩ := (hT v ρ).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hv
    | @cons _ u _ h q =>
      refine ⟨u, h.symm, ?_⟩
      rw [dist_comm (u := ρ) (v := v), ← hp, Walk.length_cons, dist_comm]
      exact Nat.lt_succ_of_le (dist_le q)
  choose! par h using this
  exact ⟨par, h⟩

/-- Colours for the edges `v — par v` with few children at every vertex, proper at every vertex. -/
theorem exists_colours {P : Type*} [Fintype P] [DecidableEq P] {ρ : P} {par : P → P} {rank : P → ℕ}
    (hr : ∀ v, v ≠ ρ → rank (par v) < rank v) {L : ℕ} (hL : 0 < L)
    (h1 : ∀ u, u ≠ ρ → #{v | v ≠ ρ ∧ par v = u} + 1 ≤ L) (h2 : #{v | v ≠ ρ ∧ par v = ρ} ≤ L) :
    ∃ c : P → Fin L, (∀ v w, v ≠ ρ → w ≠ ρ → par v = par w → c v = c w → v = w) ∧
      ∀ v, v ≠ ρ → par v ≠ ρ → c v ≠ c (par v) := by
  suffices H : ∀ U : Finset P, ρ ∉ U → ∃ c : P → Fin L,
      (∀ v ∈ U, ∀ w ∈ U, par v = par w → c v = c w → v = w) ∧
      ∀ v ∈ U, par v ∈ U → c v ≠ c (par v) by
    obtain ⟨c, c1, c2⟩ := H (univ.erase ρ) (by simp)
    exact ⟨c, fun v w hv hw => c1 v (by simp [hv]) w (by simp [hw]),
      fun v hv hp => c2 v (by simp [hv]) (by simp [hp])⟩
  intro U
  induction U using Finset.induction_on_max_value rank with
  | empty => exact fun _ => ⟨fun _ => ⟨0, hL⟩, by simp, by simp⟩
  | insert i U hi hmax ih =>
    intro hU
    have hiρ : i ≠ ρ := fun e => hU (e ▸ mem_insert_self _ _)
    have hUρ : ρ ∉ U := fun e => hU (mem_insert_of_mem e)
    obtain ⟨c, c1, c2⟩ := ih hUρ
    let sib : Finset P := {v ∈ U | par v = par i}
    let bad : Finset (Fin L) := sib.image c ∪ if par i = ρ then ∅ else {c (par i)}
    have hsib : #sib + 1 ≤ #{v | v ≠ ρ ∧ par v = par i} := by
      rw [← card_insert_of_notMem (a := i) (s := sib) (by simp [sib, hi])]
      refine card_le_card fun v hv => ?_
      rcases mem_insert.1 hv with rfl | hv
      · simp [hiρ]
      · obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨mem_univ _, fun e => hUρ (e ▸ hv1), hv2⟩
    have hbad : #bad < L := by
      refine lt_of_le_of_lt (card_union_le _ _) ?_
      have h3 : #(sib.image c) ≤ #sib := card_image_le
      by_cases hp : par i = ρ
      · rw [hp] at hsib
        simp only [hp, ite_true, card_empty]; omega
      · have := h1 _ hp
        simp only [hp, ite_false, card_singleton]; omega
    obtain ⟨b, hb⟩ : ∃ b, b ∉ bad := by
      by_contra! h
      have : bad = univ := eq_univ_iff_forall.2 h
      rw [this, card_univ, Fintype.card_fin] at hbad
      exact lt_irrefl _ hbad
    have b1 : ∀ v ∈ U, par v = par i → c v ≠ b := fun v hv hp e => hb <|
      mem_union_left _ (mem_image.2 ⟨v, mem_filter.2 ⟨hv, hp⟩, e⟩)
    have b2 : par i ≠ ρ → c (par i) ≠ b := fun hp e => hb <| mem_union_right _ (by simp [hp, e])
    have hne : ∀ v ∈ U, v ≠ i := fun v hv e => hi (e ▸ hv)
    have up : ∀ v ∈ U, Function.update c i b v = c v := fun v hv =>
      Function.update_of_ne (hne v hv) _ _
    refine ⟨Function.update c i b, fun v hv w hw e1 e2 => ?_, fun v hv hp => ?_⟩
    · rcases mem_insert.1 hv with e | hv' <;> rcases mem_insert.1 hw with e' | hw'
      · rw [e, e']
      · rw [e, Function.update_self, up w hw'] at e2
        exact absurd e2.symm (b1 w hw' (by rw [← e1, e]))
      · rw [e', Function.update_self, up v hv'] at e2
        exact absurd e2 (b1 v hv' (by rw [e1, e']))
      · rw [up v hv', up w hw'] at e2
        exact c1 v hv' w hw' e1 e2
    · rcases mem_insert.1 hv with rfl | hv
      · have hpU : par v ∈ U := by
          rcases mem_insert.1 hp with e | e
          · have := hr v hiρ; rw [e] at this; exact absurd this (lt_irrefl _)
          · exact e
        rw [Function.update_self, up _ hpU]
        exact (b2 fun e => hUρ (e ▸ hpU)).symm
      · have hvρ : v ≠ ρ := fun e => hUρ (e ▸ hv)
        have hpU : par v ∈ U := by
          rcases mem_insert.1 hp with e | e
          · have := hr v hvρ; rw [e] at this
            exact absurd (hmax v hv) (by omega)
          · exact e
        rw [up v hv, up _ hpU]
        exact c2 v hv hpU

/-- The links `z — σ z` with different `z` are different if the cycle has at least three points. -/
theorem link_injective {W : Type*} {σ : Perm W} {a b : W} (h3 : σ (σ a) ≠ a)
    (h : s(a, σ a) = s(b, σ b)) : a = b := by
  rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact h
  · rw [h2, ← h1] at h3; exact absurd rfl h3

/-- The number of points on the cycle of `x`. -/
theorem three_le_cycle {W : Type*} [Fintype W] [DecidableEq W] {σ : Perm W} {x : W}
    (h : 3 ≤ #{y | σ.SameCycle x y}) : σ (σ x) ≠ x := by
  intro e
  have : ({y | σ.SameCycle x y} : Finset W) ⊆ {x, σ x} := by
    intro y hy
    refine sameCycle_induction (σ := σ) (fun z => z ∈ ({x, σ x} : Finset W)) (fun z hz => ?_)
      (mem_filter.1 hy).2 (by simp)
    rcases mem_insert.1 hz with rfl | hz
    · simp
    · rw [mem_singleton.1 hz, e]; simp
  exact absurd ((card_le_card this).trans card_le_two) (by omega)

theorem product_with_tree {X P : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    {Γ : SimpleGraph X} {T : SimpleGraph P} [DecidableRel T.Adj] (hT : T.Connected) {L : ℕ}
    (hL : 3 ≤ L) (hdeg : ∀ v, T.degree v ≤ L) {π : Perm X} (hπ : ∀ x, Γ.Adj x (π x))
    (hlong : ∀ x, L ≤ #{y | π.SameCycle x y}) :
    ∃ τ : Perm (X × P), (∀ w, (Γ □ T).Adj w (τ w)) ∧
      (∀ x x' p p', π.SameCycle x x' → τ.SameCycle (x, p) (x', p')) ∧
      ∀ w, π.SameCycle w.1 (τ w).1 := by
  classical
  obtain ⟨ρ⟩ := hT.nonempty
  obtain ⟨par, hpar⟩ := exists_parent hT ρ
  have hchild : ∀ u, #{v | v ≠ ρ ∧ par v = u} ≤ T.degree u := fun u => by
    rw [← T.card_neighborFinset_eq_degree]
    refine card_le_card fun v hv => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
    rw [mem_neighborFinset, ← h2]; exact (hpar v h1).1
  obtain ⟨c, c1, c2⟩ := exists_colours (ρ := ρ) (par := par) (rank := T.dist ρ) (L := L)
    (fun v hv => (hpar v hv).2) (by omega) (fun u hu => by
      refine le_trans ?_ (hdeg u)
      rw [← T.card_neighborFinset_eq_degree, ← card_insert_of_notMem (a := par u)]
      · refine card_le_card fun v hv => ?_
        rcases mem_insert.1 hv with rfl | hv
        · rw [mem_neighborFinset]; exact (hpar u hu).1.symm
        · obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
          rw [mem_neighborFinset, ← h2]; exact (hpar v h1).1
      · intro hv
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
        have a1 := (hpar _ h1).2
        have a2 := (hpar _ hu).2
        rw [h2] at a1; omega) ((hchild ρ).trans (hdeg ρ))
  let Q := Quotient (SameCycle.setoid π)
  let cl : X → Q := fun x => Quotient.mk _ x
  have hcl : ∀ x y, cl x = cl y ↔ π.SameCycle x y := fun x y => Quotient.eq
  have hclπ : ∀ x, cl (π x) = cl x := fun x => (hcl _ _).2 (sameCycle_apply_self π x).symm
  -- `L` different points on every cycle
  have hz : ∀ q : Q, ∃ z : Fin L → X, Function.Injective z ∧ ∀ i, cl (z i) = q := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (hlong x)
    refine ⟨fun i => (S.equivFinOfCardEq hcard).symm i,
      Subtype.val_injective.comp (Equiv.injective _), fun i => ?_⟩
    have := hS ((S.equivFinOfCardEq hcard).symm i).2
    exact (hcl _ _).2 (mem_filter.1 this).2.symm
  choose z z1 z2 using hz
  have h3 : ∀ x, π (π x) ≠ x := fun x => three_le_cycle (hL.trans (hlong x))
  let σ : Perm (X × P) := π.prodCongr (Equiv.refl P)
  have hσ : ∀ x p, σ (x, p) = (π x, p) := fun x p => rfl
  have hlink : ∀ x p, Link σ (x, p) (π x, p) := fun x p => Or.inl rfl
  have hcopy : ∀ (x x' : X) (p : P), π.SameCycle x x' → σ.SameCycle (x, p) (x', p) :=
    fun x x' p h => sameCycle_induction (fun z => σ.SameCycle (x, p) (z, p))
      (fun z hz => hz.trans (sameCycle_apply_self σ (z, p))) h (SameCycle.refl _ _)
  let S : Finset (Q × P) := univ.filter fun i => i.2 ≠ ρ
  have hS : ∀ i ∈ S, i.2 ≠ ρ := fun i hi => (mem_filter.1 hi).2
  have hzz : ∀ (i j : Q × P) (p q : P), s((z i.1 (c i.2), p), (π (z i.1 (c i.2)), p)) =
      s((z j.1 (c j.2), q), (π (z j.1 (c j.2)), q)) → p = q ∧ i.1 = j.1 ∧ c i.2 = c j.2 := by
    intro i j p q e
    have e1 : p = q := by
      rcases Sym2.eq_iff.1 e with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Prod.snd h
    have e2 : z i.1 (c i.2) = z j.1 (c j.2) := by
      refine link_injective (h3 _) ?_
      have := congrArg (Sym2.map Prod.fst) e
      simpa using this
    have e3 : i.1 = j.1 := by rw [← z2 i.1 (c i.2), e2, z2]
    rw [e3] at e2
    exact ⟨e1, e3, z1 _ e2⟩
  -- two splices at the same copy use different links
  have n1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s((z i.1 (c i.2), par i.2), (π (z i.1 (c i.2)), par i.2)) ≠
      s((z j.1 (c j.2), par j.2), (π (z j.1 (c j.2)), par j.2)) := fun i hi j hj hij e => by
    obtain ⟨e1, e2, e3⟩ := hzz i j _ _ e
    exact hij (Prod.ext e2 (c1 _ _ (hS i hi) (hS j hj) e1 e3))
  have n2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s((z i.1 (c i.2), par i.2), (π (z i.1 (c i.2)), par i.2)) ≠
      s((z j.1 (c j.2), j.2), (π (z j.1 (c j.2)), j.2)) := fun i hi j hj hij e => by
    obtain ⟨e1, -, e3⟩ := hzz i j _ _ e
    exact c2 _ (hS i hi) (e1 ▸ hS j hj) (e1 ▸ e3)
  obtain ⟨τ, t1, t2, t3, -, t5⟩ := splice_all (A := (Γ □ T).Adj) (fun _ _ h => h.symm) (σ := σ)
    (fun w => by rw [boxProd_adj]; exact Or.inl ⟨hπ w.1, rfl⟩) (fun w => (cl w.1, w.2))
    (fun w => Prod.ext (hclπ w.1) rfl) (fun i => T.dist ρ i.2)
    (fun i => (z i.1 (c i.2), par i.2)) (fun i => (π (z i.1 (c i.2)), par i.2))
    (fun i => (z i.1 (c i.2), i.2)) (fun i => (π (z i.1 (c i.2)), i.2))
    (fun w => cl w.1) (fun w => hclπ w.1) S (fun i _ => Prod.ext (z2 _ _) rfl)
    (fun i _ => hlink _ _) (fun i _ => hlink _ _)
    (fun i hi => by rw [boxProd_adj]; exact Or.inr ⟨(hpar _ (hS i hi)).1, rfl⟩)
    (fun i hi => by rw [boxProd_adj]; exact Or.inr ⟨(hpar _ (hS i hi)).1, rfl⟩)
    (fun i hi => (hpar _ (hS i hi)).2)
    n1 n2 (fun i _ => rfl)
  · refine ⟨τ, t1, ?_, fun w => (hcl _ _).1 (t5 w).symm⟩
    -- every copy of a cycle is joined to the copy over the root
    have key : ∀ d p, T.dist ρ p = d → ∀ x, τ.SameCycle (x, p) (x, ρ) := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro p hp x
        by_cases hpρ : p = ρ
        · rw [hpρ]
        · have h1 := t3 (cl x, p) (mem_filter.2 ⟨mem_univ _, hpρ⟩)
          have h2 : π.SameCycle x (z (cl x) (c p)) := ((hcl _ _).1 (z2 _ _)).symm
          have h4 := ih _ (hp ▸ (hpar p hpρ).2) (par p) rfl x
          exact (t2 _ _ (hcopy _ _ p h2)).trans (h1.symm.trans
            ((t2 _ _ (hcopy _ _ (par p) h2)).symm.trans h4))
    intro x x' p p' h
    exact (key _ p rfl x).trans ((t2 _ _ (hcopy _ _ ρ h)).trans (key _ p' rfl x').symm)

end ProductCycles
