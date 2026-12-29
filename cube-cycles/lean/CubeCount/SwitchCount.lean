import CubeCount.SwitchSet
import CubeCount.Family

/-! # Counting the results of switching

`switch_count`: from a family `F` of covers with common values at `S`, every member of which contains
many matchings that can be recovered from their vertices up to few possibilities, we get many
2-factors of the prism by joining and switching, and from most of these Hamilton cycles. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

open Classical in
/-- The matchings with `k` edges. -/
noncomputable def mat (k : ℕ) : Finset (Finset (Sym2 V)) := univ.filter fun M =>
  M.card = k ∧ (∀ e ∈ M, e ∈ Γ.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

variable {Γ}

theorem mem_mat {k : ℕ} {M : Finset (Sym2 V)} : M ∈ mat Γ k ↔ M.card = k ∧
    (∀ e ∈ M, e ∈ Γ.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f := by
  simp [mat]

/-- The edges both copies of which belong to `E`. -/
def shared (E : Finset (Sym2 (V × Bool))) : Finset (Sym2 V) := univ.filter fun e => ∀ b, lay b e ∈ E

theorem card_filter_subsets {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (m a : ℕ)
    (h : A.card ≤ a) : #{U : Finset α | U ⊆ A ∧ U.card ≤ m} ≤ ∑ i ∈ range (m + 1), a.choose i := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (m + 1)) fun X hX => by
    have := (mem_filter.mp hX).2.2
    simpa using Nat.lt_succ_of_le this]
  refine sum_le_sum fun i hi => ?_
  refine (card_le_card (t := powersetCard i A) fun X hX => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hX
    exact mem_powersetCard.mpr ⟨(mem_filter.mp h1).2.1, h2⟩
  · rw [card_powersetCard]; exact Nat.choose_le_choose i h

variable {par : V → Bool} {S : Finset V} {κ : Perm V}

/-- **Switching.** -/
theorem switch_count (hpar : ∀ u v, Γ.Adj u v → par v = !par u)
    (hκ : ∀ s ∈ S, κ s ∈ S ∧ Γ.Adj s (κ s)) (hκ' : ∀ s ∈ S, ∀ t ∈ S, κ.SameCycle s t)
    (F : Finset (Perm V)) (h1 : ∀ σ ∈ F, ∀ v, Γ.Adj v (σ v)) (hg : ∀ σ ∈ F, Good σ)
    (h2 : ∀ σ ∈ F, ∀ v, ∃ s ∈ S, σ.SameCycle v s)
    (h3 : ∀ σ ∈ F, ∀ σ' ∈ F, ∀ s ∈ S, σ s = σ' s ∧ σ⁻¹ s = σ'⁻¹ s)
    (𝓜 : Perm V → Finset (Finset (Sym2 V))) (k R m a : ℕ)
    (m1 : ∀ σ ∈ F, ∀ M ∈ 𝓜 σ, M ∈ mat Γ k ∧ M ⊆ edges σ)
    (m2 : ∀ σ ∈ F, ∀ M ∈ 𝓜 σ, ∀ e ∈ M, ∀ v ∈ e, ¬(v ∈ S ∨ σ v ∈ S ∨ σ⁻¹ v ∈ S))
    (m3 : ∀ σ ∈ F, ∀ M ∈ 𝓜 σ, #{M' ∈ mat Γ k | verts' M' = verts' M} ≤ R) :
    (∑ σ ∈ F, (𝓜 σ).card) ^ 2 ≤ (mat Γ k).card *
      ((∑ σ ∈ F, #{σ' ∈ F | a < (edges σ ∩ edges σ').card}) * (Fintype.card V).choose k +
        R * ({τ : Perm (V × Bool) | (∀ w, prism Γ w (τ w)) ∧ Good τ ∧
            m + 1 < τ.cycleFactorsFinset.card}.ncard +
          {E : Finset (Sym2 (V × Bool)) | ∃ τ : Perm (V × Bool),
            (∀ w, prism Γ w (τ w)) ∧ (∀ w w', τ.SameCycle w w') ∧ edges τ = E}.ncard *
            ∑ i ∈ range (m + 1), (a + 2 * S.card).choose i)) := by
  classical
  -- the joined cycles
  have ex : ∀ q ∈ F ×ˢ F, ∃ τ : Perm (V × Bool), (∀ w, prism Γ w (τ w)) ∧
      (∀ w w', τ.SameCycle w w') ∧
      (∀ v ∉ S, ∀ u ∉ S, links τ (v, false) (u, false) ↔ links q.1 v u) ∧
      (∀ v ∉ S, ∀ u ∉ S, links τ (v, true) (u, true) ↔ links q.2 v u) ∧
      ∀ v b, links τ (v, b) (v, !b) → v ∈ S ∨ q.1 v ∈ S ∨ q.1⁻¹ v ∈ S := by
    intro q hq
    obtain ⟨a, b⟩ := mem_product.mp hq
    exact join_pair hpar hκ hκ' (h1 _ a) (h1 _ b) (h2 _ a) (h2 _ b) (h3 _ a _ b)
  choose! J j1 j2 j3 j4 j5 using ex
  have near : ∀ σ ∈ F, ∀ σ' ∈ F, ∀ v, (v ∈ S ∨ σ v ∈ S ∨ σ⁻¹ v ∈ S) → 
      (v ∈ S ∨ σ' v ∈ S ∨ σ'⁻¹ v ∈ S) := by
    intro σ hσ σ' hσ' v
    rw [agree_out (h3 σ hσ σ' hσ') v, agree_in (h3 σ hσ σ' hσ') v]
    exact id
  -- all triples
  set Ω : Finset ((Perm V × Perm V) × Finset (Sym2 V)) :=
    ((F ×ˢ F) ×ˢ mat Γ k).filter fun x => x.2 ∈ 𝓜 x.1.1 ∧ x.2 ∈ 𝓜 x.1.2 with hΩ
  have memΩ : ∀ x ∈ Ω, x.1.1 ∈ F ∧ x.1.2 ∈ F ∧ x.2 ∈ 𝓜 x.1.1 ∧ x.2 ∈ 𝓜 x.1.2 := by
    intro x hx
    obtain ⟨h4, h5, h6⟩ := mem_filter.mp hx
    have h7 := mem_product.mp (mem_product.mp h4).1
    exact ⟨h7.1, h7.2, h5, h6⟩
  have cs : (∑ σ ∈ F, (𝓜 σ).card) ^ 2 ≤ (mat Γ k).card * Ω.card := by
    have e1 : ∑ σ ∈ F, (𝓜 σ).card = ∑ M ∈ mat Γ k, #{σ ∈ F | M ∈ 𝓜 σ} := by
      refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := F) (t := mat Γ k) fun σ M => M ∈ 𝓜 σ)
      refine sum_congr rfl fun σ hσ => ?_
      congr 1
      ext M
      simp only [bipartiteAbove, mem_filter]
      exact ⟨fun h => ⟨(m1 σ hσ M h).1, h⟩, fun h => h.2⟩
    have e2 : Ω.card = ∑ M ∈ mat Γ k, #{σ ∈ F | M ∈ 𝓜 σ} ^ 2 := by
      rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := mat Γ k) fun x hx =>
        (mem_product.mp (mem_filter.mp hx).1).2]
      refine sum_congr rfl fun M hM => ?_
      rw [sq, ← card_product]
      refine card_nbij' (fun x => x.1) (fun q => (q, M)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨h4, rfl⟩ := mem_filter.mp hx
        obtain ⟨h5, h6, h7, h8⟩ := memΩ x h4
        exact mem_product.mpr ⟨mem_filter.mpr ⟨h5, h7⟩, mem_filter.mpr ⟨h6, h8⟩⟩
      · intro q hq
        obtain ⟨h4, h5⟩ := mem_product.mp hq
        obtain ⟨h4, h6⟩ := mem_filter.mp h4
        obtain ⟨h5, h7⟩ := mem_filter.mp h5
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h4, h5⟩, hM⟩,
          h6, h7⟩, rfl⟩
      · intro x hx
        obtain ⟨h4, rfl⟩ := mem_filter.mp hx
        rfl
      · intro q _; rfl
    rw [e1, e2]
    have := sum_mul_sq_le_sq_mul_sq (mat Γ k) (fun _ => 1) fun M => #{σ ∈ F | M ∈ 𝓜 σ}
    simpa using this
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  -- pairs with many common edges
  rw [← card_filter_add_card_filter_not (s := Ω) (fun x => a < (edges x.1.1 ∩ edges x.1.2).card)]
  refine Nat.add_le_add ?_ ?_
  · rw [← card_sigma]
    refine (card_le_mul_card_image_of_maps_to (s := Ω.filter _)
      (t := F.sigma fun σ => {σ' ∈ F | a < (edges σ ∩ edges σ').card})
      (f := fun x => ⟨x.1.1, x.1.2⟩) (n := (Fintype.card V).choose k) ?_ ?_).trans_eq
      (mul_comm _ _)
    · intro x hx
      obtain ⟨h4, h5⟩ := mem_filter.mp hx
      obtain ⟨h6, h7, _⟩ := memΩ x h4
      exact mem_sigma.mpr ⟨h6, mem_filter.mpr ⟨h7, h5⟩⟩
    · rintro ⟨σ, σ'⟩ hσ
      have hσF := (mem_sigma.mp hσ).1
      rw [← card_edges (hg σ hσF), ← card_powersetCard]
      refine card_le_card_of_injOn (fun x => x.2) ?_ ?_
      · intro x hx
        obtain ⟨h4, h5⟩ := mem_filter.mp hx
        have h5 : x.1.1 = σ := (Sigma.mk.inj h5).1
        obtain ⟨h6, h7, h8, _⟩ := memΩ x (mem_filter.mp h4).1
        have := m1 _ h6 _ h8
        exact mem_powersetCard.mpr ⟨h5 ▸ this.2, (mem_mat.mp this.1).1⟩
      · intro x hx y hy hxy
        have h4 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        simp only [Sigma.mk.injEq, heq_eq_eq] at h4
        exact Prod.ext (Prod.ext h4.1 h4.2) hxy
  -- the other triples
  set Ω' := Ω.filter fun x => ¬a < (edges x.1.1 ∩ edges x.1.2).card with hΩ'
  have us : ∀ x ∈ Ω, Usable (edges (J x.1)) x.2 := by
    intro x hx
    obtain ⟨f1, f2, f3, f4⟩ := memΩ x hx
    have hq : x.1 ∈ F ×ˢ F := mem_product.mpr ⟨f1, f2⟩
    obtain ⟨g1, g2⟩ := m1 _ f1 _ f3
    obtain ⟨_, g3⟩ := m1 _ f2 _ f4
    obtain ⟨_, g4, g5⟩ := mem_mat.mp g1
    refine ⟨fun e he => SimpleGraph.not_isDiag_of_mem_edgeSet _ (g4 e he), g5, fun e he b => ?_,
      fun e he v hv h => ?_, fun e he u hu v hv huv h => ?_⟩
    · induction e using Sym2.ind with
      | _ u v =>
      have hu : u ∉ S := fun h => m2 _ f1 _ f3 _ he u (Sym2.mem_mk_left u v) (Or.inl h)
      have hv : v ∉ S := fun h => m2 _ f1 _ f3 _ he v (Sym2.mem_mk_right u v) (Or.inl h)
      cases b
      · exact mem_edges.mpr ((j3 _ hq u hu v hv).mpr (mem_edges.mp (g2 he)))
      · exact mem_edges.mpr ((j4 _ hq u hu v hv).mpr (mem_edges.mp (g3 he)))
    · exact m2 _ f1 _ f3 _ he v hv (j5 _ hq v false (mem_edges.mp h))
    · rcases mem_edges.mp h with h | h
      · have := j1 _ hq (u, false)
        rw [h] at this
        rcases this with ⟨_, h5⟩ | ⟨h5, _⟩
        · exact absurd h5 (by simp)
        · exact huv h5.symm
      · have := j1 _ hq (v, true)
        rw [h] at this
        rcases this with ⟨_, h5⟩ | ⟨h5, _⟩
        · exact absurd h5 (by simp)
        · exact huv h5
  have gJ : ∀ q ∈ F ×ˢ F, Good (J q) := by
    intro q hq w hw
    have hσ := hg _ (mem_product.mp hq).1
    have all : ∀ k : ℕ, (J q ^ k) w = w ∨ (J q ^ k) w = J q w := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, hw])
    have h4 : (univ : Finset (V × Bool)) ⊆ {w, J q w} := by
      intro x _
      obtain ⟨k, _, rfl⟩ := (j2 q hq w x).exists_pow_eq'
      simpa using all k
    have h5 := (card_le_card h4).trans card_le_two
    have h6 : ({(w.1, false), (w.1, true), (q.1 w.1, false)} : Finset (V × Bool)).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, by simp, by simp [(hσ.ne w.1).symm], by simp, rfl⟩
    have := card_le_card (subset_univ ({(w.1, false), (w.1, true), (q.1 w.1, false)} :
      Finset (V × Bool)))
    omega
  let out : (Perm V × Perm V) × Finset (Sym2 V) → Finset (Sym2 (V × Bool)) := fun x =>
    sw (edges (J x.1)) x.2
  -- the results determine the triple up to few possibilities
  have fib : ∀ G ∈ Ω'.image out, #{x ∈ Ω' | out x = G} ≤ R := by
    intro G hG
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hG
    have hy' := (mem_filter.mp hy).1
    obtain ⟨y1, y2, y3, y4⟩ := memΩ y hy'
    refine le_trans (card_le_card_of_injOn (fun x => x.2) ?_ ?_) (m3 _ y1 _ y3)
    · intro x hx
      obtain ⟨hx, hxy⟩ := mem_filter.mp hx
      have hx' := (mem_filter.mp hx).1
      obtain ⟨x1, x2, x3, x4⟩ := memΩ x hx'
      refine mem_filter.mpr ⟨(m1 _ x1 _ x3).1, ?_⟩
      -- the vertices are those with rungs
      have key : ∀ x ∈ Ω, ∀ v, v ∈ verts' x.2 ↔
          rung v ∈ out x ∧ ¬(v ∈ S ∨ x.1.1 v ∈ S ∨ x.1.1⁻¹ v ∈ S) := by
        intro x hx v
        obtain ⟨x1, x2, x3, x4⟩ := memΩ x hx
        rw [rung_mem_sw]
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          obtain ⟨e, he, hv⟩ := mem_verts'.mp h
          exact m2 _ x1 _ x3 _ he v hv
        · rintro ⟨h | h, h4⟩
          · exact absurd (j5 _ (mem_product.mpr ⟨x1, x2⟩) v false (mem_edges.mp h)) h4
          · exact h
      ext v
      rw [key x hx' v, key y hy' v, hxy]
      exact and_congr_right fun _ => not_congr ⟨near _ x1 _ y1 v, near _ y1 _ x1 v⟩
    · intro x hx z hz hxz
      obtain ⟨hx, hxy⟩ := mem_filter.mp hx
      obtain ⟨hz, hzy⟩ := mem_filter.mp hz
      obtain ⟨x1, x2, x3, x4⟩ := memΩ x (mem_filter.mp hx).1
      obtain ⟨z1, z2, z3, z4⟩ := memΩ z (mem_filter.mp hz).1
      have hE : ∀ b e, lay b e ∈ edges (J x.1) ↔ lay b e ∈ edges (J z.1) := by
        intro b e
        have a1 := lay_mem_sw (E := edges (J x.1)) (M := x.2) (b := b) (e := e)
        have a2 := lay_mem_sw (E := edges (J z.1)) (M := z.2) (b := b) (e := e)
        have a3 : sw (edges (J x.1)) x.2 = sw (edges (J z.1)) z.2 := hxy.trans hzy.symm
        have hxz : x.2 = z.2 := hxz
        by_cases he : e ∈ x.2
        · exact ⟨fun _ => (us z (mem_filter.mp hz).1).lays e (hxz ▸ he) b,
            fun _ => (us x (mem_filter.mp hx).1).lays e he b⟩
        · rw [a3, a2] at a1
          have he' : e ∉ z.2 := hxz ▸ he
          simp only [he, he', not_false_eq_true, and_true] at a1
          exact a1.symm
      refine Prod.ext (Prod.ext ?_ ?_) hxz
      · refine links_injective (h2 _ x1) (h3 _ x1 _ z1) fun v hv u hu => ?_
        rw [← j3 _ (mem_product.mpr ⟨x1, x2⟩) v hv u hu,
          ← j3 _ (mem_product.mpr ⟨z1, z2⟩) v hv u hu, ← mem_edges, ← mem_edges]
        exact hE false s(v, u)
      · refine links_injective (h2 _ x2) (h3 _ x2 _ z2) fun v hv u hu => ?_
        rw [← j4 _ (mem_product.mpr ⟨x1, x2⟩) v hv u hu,
          ← j4 _ (mem_product.mpr ⟨z1, z2⟩) v hv u hu, ← mem_edges, ← mem_edges]
        exact hE true s(v, u)
  refine (card_le_mul_card_image Ω' R fib).trans (Nat.mul_le_mul_left _ ?_)
  -- results with many cycles, and the others
  set A : Finset (Perm (V × Bool)) := univ.filter fun τ => (∀ w, prism Γ w (τ w)) ∧ Good τ ∧
            m + 1 < τ.cycleFactorsFinset.card with hA
  set B : Finset (Finset (Sym2 (V × Bool))) := univ.filter fun E => ∃ τ : Perm (V × Bool),
            (∀ w, prism Γ w (τ w)) ∧ (∀ w w', τ.SameCycle w w') ∧ edges τ = E with hB
  have cA : {τ : Perm (V × Bool) | (∀ w, prism Γ w (τ w)) ∧ Good τ ∧
            m + 1 < τ.cycleFactorsFinset.card}.ncard = A.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hA]
  have cB : {E : Finset (Sym2 (V × Bool)) | ∃ τ : Perm (V × Bool),
            (∀ w, prism Γ w (τ w)) ∧ (∀ w w', τ.SameCycle w w') ∧ edges τ = E}.ncard = B.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [hB]
  rw [cA, cB]
  have sub : Ω'.image out ⊆ A.image edges ∪ (B.filter fun E => (shared E).card ≤ a + 2 * S.card).biUnion
      fun E => (univ.filter fun U => U ⊆ shared E ∧ U.card ≤ m).image (sw E) := by
    intro G hG
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hG
    obtain ⟨hx', hxa⟩ := mem_filter.mp hx
    obtain ⟨x1, x2, x3, x4⟩ := memΩ x hx'
    have hq := mem_product.mpr ⟨x1, x2⟩
    have hu := us x hx'
    -- edges of the prism only
    have pr : ∀ M ⊆ x.2, ∀ τ : Perm (V × Bool), edges τ = sw (edges (J x.1)) M →
        ∀ w, prism Γ w (τ w) := by
      intro M hM τ hτ w
      have h4 : s(w, τ w) ∈ sw (edges (J x.1)) M := hτ ▸ mem_edges.mpr (Or.inl rfl)
      rcases mem_union.mp h4 with h4 | h4
      · rcases mem_edges.mp (mem_sdiff.mp h4).1 with h5 | h5
        · rw [← h5]; exact j1 _ hq w
        · have := j1 _ hq (τ w)
          rw [h5] at this
          exact prism_symm this
      · obtain ⟨v, _, h5⟩ := mem_image.mp h4
        rcases Sym2.eq_iff.mp h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · rw [← h7, ← h6]; exact Or.inr ⟨rfl, rfl⟩
        · rw [← h6, ← h7]; exact Or.inr ⟨rfl, rfl⟩
    obtain ⟨τ, t1, t2⟩ := sw_exists (gJ _ hq) hu
    by_cases hc : m + 1 < τ.cycleFactorsFinset.card
    · exact mem_union_left _ (mem_image.mpr
        ⟨τ, mem_filter.mpr ⟨mem_univ _, pr _ Subset.rfl τ t2, t1, hc⟩, t2⟩)
    · obtain ⟨X, c1, c2⟩ := exists_markers fun v => t1.ne v
      obtain ⟨U, u1, u2, ρ, r1, r2, r3⟩ := sw_restore (j2 _ hq) m hu t1 t2 (by omega) c2
      refine mem_union_right _ (mem_biUnion.mpr ⟨edges ρ, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, ρ, pr _ sdiff_subset ρ r2, r3, rfl⟩, ?_⟩, mem_image.mpr
        ⟨U, mem_filter.mpr ⟨mem_univ _, ?_, u2⟩, ?_⟩⟩)
      · -- few shared edges
        have h4 : shared (edges ρ) ⊆ (edges x.1.1 ∩ edges x.1.2) ∪ S.biUnion fun s =>
            {s(s, (J x.1 (s, false)).1), s(s, ((J x.1)⁻¹ (s, false)).1)} := by
          intro e he
          have he' : ∀ b, lay b e ∈ edges (J x.1) := fun b =>
            (lay_mem_sw.mp (r2 ▸ (mem_filter.mp he).2 b)).1
          induction e using Sym2.ind with
          | _ u v =>
          have side : ∀ u v, s((u, false), (v, false)) ∈ edges (J x.1) → u ∈ S →
              s(u, v) ∈ S.biUnion fun s =>
                {s(s, (J x.1 (s, false)).1), s(s, ((J x.1)⁻¹ (s, false)).1)} := by
            intro u v h5 h6
            refine mem_biUnion.mpr ⟨u, h6, ?_⟩
            rcases mem_edges.mp h5 with h7 | h7
            · rw [h7]; simp
            · rw [← h7, inv_ap]; simp
          by_cases hu : u ∈ S
          · exact mem_union_right _ (side u v (he' false) hu)
          by_cases hv : v ∈ S
          · rw [Sym2.eq_swap]
            refine mem_union_right _ (side v u ?_ hv)
            rw [Sym2.eq_swap]; exact he' false
          · exact mem_union_left _ (mem_inter.mpr
              ⟨mem_edges.mpr ((j3 _ hq u hu v hv).mp (mem_edges.mp (he' false))),
                mem_edges.mpr ((j4 _ hq u hu v hv).mp (mem_edges.mp (he' true)))⟩)
        refine (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add (not_lt.mp hxa) ?_))
        refine (card_biUnion_le_card_mul _ _ 2 fun s _ => card_le_two).trans_eq (mul_comm _ _)
      · intro e he
        refine mem_filter.mpr ⟨mem_univ _, fun b => ?_⟩
        rw [r2]
        exact lay_mem_sw.mpr ⟨hu.lays e (u1 he) b, fun h => (mem_sdiff.mp h).2 he⟩
      · rw [r2, sw_sw u1]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
  refine (card_biUnion_le_card_mul _ _ (∑ i ∈ range (m + 1), (a + 2 * S.card).choose i)
    fun E hE => card_image_le.trans (card_filter_subsets _ _ _ (mem_filter.mp hE).2)).trans ?_
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

end
end CubeCount
