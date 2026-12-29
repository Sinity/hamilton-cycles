import CubeCount.Upper
import CubeCount.Connector

/-! # Covers of remainders (Lemma 3.1)

`cov₂_le`: the directed covers without 2-cycles of a set `U` of vertices of `Q_q` number at most
`(q/e) ^ #U exp (O (#U q ^ (-11/10)))`. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- The directed cycles of length at least 3. -/
noncomputable def cyc₃ (q : ℕ) : Finset (Perm (Fin q → Bool)) :=
  (graphCycles (cube q)).filter fun c => 3 ≤ c.supportFinset.card

theorem mem_cov₃ {q : ℕ} {U : Finset (Fin q → Bool)} {σ : Perm (Fin q → Bool)} :
    σ ∈ cov (cyc₃ q) U ↔ σ.supportFinset = U ∧ ∀ v ∈ U, (cube q).Adj v (σ v) ∧ σ (σ v) ≠ v := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_cov.mp h
    have h3 : σ ∈ cov (graphCycles (cube q)) U := mem_cov.mpr ⟨h1, h2.trans (filter_subset _ _)⟩
    refine ⟨h1, fun v hv => ⟨(mem_cov_graph.mp h3).2 v hv, fun e => ?_⟩⟩
    rw [← h1] at hv
    have h4 := (mem_filter.mp (h2 (cycleOf_mem_cycleFactorsFinset_iff.mpr hv))).2
    have h5 : (σ.cycleOf v).supportFinset ⊆ {v, σ v} := by
      intro w hw
      obtain ⟨h6, _⟩ := mem_supportFinset_cycleOf_iff.mp hw
      obtain ⟨k, _, rfl⟩ := h6.exists_pow_eq'
      have : ∀ k : ℕ, (σ ^ k) v = v ∨ (σ ^ k) v = σ v := by
        intro k
        induction k with
        | zero => left; rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with ih | ih <;> rw [ih]
          · right; rfl
          · left; exact e
      rcases this k with h | h <;> rw [h] <;> simp
    have h6 := (card_le_card h5).trans (card_insert_le _ _)
    rw [card_singleton] at h6
    omega
  · rintro ⟨h1, h2⟩
    have h3 : σ ∈ cov (graphCycles (cube q)) U := mem_cov_graph.mpr ⟨h1, fun v hv => (h2 v hv).1⟩
    refine mem_cov.mpr ⟨h1, fun c hc => mem_filter.mpr ⟨(mem_cov.mp h3).2 hc, ?_⟩⟩
    obtain ⟨h4, h5⟩ := mem_cycleFactorsFinset_iff.mp hc
    obtain ⟨v, hv⟩ := h4.nonempty_supportFinset
    have hvU : v ∈ U := h1 ▸ mem_cycleFactorsFinset_supportFinset_le hc hv
    obtain ⟨h6, h7⟩ := h2 v hvU
    have hcv : c v ∈ c.supportFinset := apply_mem_supportFinset.mpr hv
    have e1 := h5 v hv
    have e2 := h5 _ hcv
    have h8 : ({v, c v, c (c v)} : Finset _) ⊆ c.supportFinset := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hv
      · exact hcv
      · exact apply_mem_supportFinset.mpr hcv
    refine le_trans (le_of_eq ?_) (card_le_card h8)
    symm
    rw [card_eq_three]
    refine ⟨v, c v, c (c v), ?_, ?_, ?_, rfl⟩
    · rw [e1]; exact h6.ne
    · rw [e2, e1]; exact h7.symm
    · exact fun e => (mem_supportFinset_iff.mp hv) (c.injective e).symm

theorem cov₃_univ (q : ℕ) : cov (cyc₃ q) univ = covers₂ (cube q) := by
  ext σ
  rw [mem_cov₃, mem_covers₂]
  refine ⟨fun h v => h.2 v (mem_univ v), fun h => ⟨?_, fun v _ => h v⟩⟩
  ext v; simpa using (h v).1.ne'

section
variable {q : ℕ} (U : Finset (Fin q → Bool))

/-- Copies of the graph on `U`, joined at the missing edges. -/
def layered : SimpleGraph ({v // v ∈ U} × (Fin q → Bool)) where
  Adj a b := (b.2 = a.2 ∧ (cube q).Adj a.1 b.1) ∨
    (b.1 = a.1 ∧ ∃ i, b.2 = flip i a.2 ∧ flip i (a.1 : Fin q → Bool) ∉ U)
  symm := ⟨by
    rintro a b (⟨h1, h2⟩ | ⟨h1, i, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, i, by rw [h2, flip_flip], by rw [h1]; exact h3⟩⟩
  loopless := ⟨by
    rintro a (⟨_, h⟩ | ⟨_, i, h, _⟩)
    · exact (cube q).irrefl h
    · exact flip_ne_self i _ h.symm⟩

instance : DecidableRel (layered U).Adj := fun a b => inferInstanceAs (Decidable
  ((b.2 = a.2 ∧ (cube q).Adj a.1 b.1) ∨
    (b.1 = a.1 ∧ ∃ i, b.2 = flip i a.2 ∧ flip i (a.1 : Fin q → Bool) ∉ U)))

/-- The embedding in `Q_(2q)`. -/
def layeredEmb (a : {v // v ∈ U} × (Fin q → Bool)) : Fin (q + q) → Bool :=
  Fin.append (a.1 : Fin q → Bool) a.2

theorem layeredEmb_injective : Function.Injective (layeredEmb U) := by
  rintro ⟨u, s⟩ ⟨u', s'⟩ h
  have h1 := (Fin.appendEquiv q q).injective (a₁ := (u.1, s)) (a₂ := (u'.1, s')) h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  exact Prod.ext (Subtype.ext h2) h3

theorem layeredEmb_adj {a b : {v // v ∈ U} × (Fin q → Bool)} (h : (layered U).Adj a b) :
    ∃ i, layeredEmb U b = flip i (layeredEmb U a) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, i, h2, _⟩
  · obtain ⟨i, hi⟩ := cube_adj.mp h2
    exact ⟨Fin.castAdd q i, by rw [layeredEmb, layeredEmb, h1, hi, append_flip_left]⟩
  · exact ⟨Fin.natAdd q i, by rw [layeredEmb, layeredEmb, h1, h2, append_flip_right]⟩

theorem layered_cubeLike (hq : 1 ≤ q) :
    CubeLike (layered U) (fun a => xor (odd (a.1 : Fin q → Bool)) (odd a.2)) q where
  reg a := by
    classical
    let f : Fin q → {v // v ∈ U} × (Fin q → Bool) := fun i =>
      if h : flip i (a.1 : Fin q → Bool) ∈ U then (⟨_, h⟩, a.2) else (a.1, flip i a.2)
    have h1 : (univ.filter fun b => (layered U).Adj a b) = univ.image f := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, i, h2, h3⟩)
        · obtain ⟨i, hi⟩ := cube_adj.mp h2
          refine ⟨i, ?_⟩
          have : flip i (a.1 : Fin q → Bool) ∈ U := hi ▸ b.1.2
          simp only [f, this, dite_true]
          exact Prod.ext (Subtype.ext hi.symm) h1.symm
        · exact ⟨i, by simp only [f, h3, dite_false]; exact Prod.ext h1.symm h2.symm⟩
      · rintro ⟨i, rfl⟩
        by_cases h : flip i (a.1 : Fin q → Bool) ∈ U
        · simp only [f, h, dite_true]
          exact Or.inl ⟨rfl, flip_adj i _⟩
        · simp only [f, h, dite_false]
          exact Or.inr ⟨rfl, i, rfl, h⟩
    rw [h1, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j hij
    by_cases h : flip i (a.1 : Fin q → Bool) ∈ U <;> by_cases h' : flip j (a.1 : Fin q → Bool) ∈ U <;>
      simp only [f, h, h', dite_true, dite_false, Prod.mk.injEq, Subtype.mk.injEq] at hij
    · exact flip_index hij.1
    · exact absurd hij.2.symm (flip_ne_self j _)
    · exact absurd hij.2 (flip_ne_self i _)
    · exact flip_index hij.2
  bip := by
    rintro a b (⟨h1, h2⟩ | ⟨h1, i, h2, _⟩)
    · obtain ⟨i, hi⟩ := cube_adj.mp h2
      simp only [h1, hi, odd_flip]; simp
    · simp only [h1, h2, odd_flip]; simp
  co a b hab := by
    refine le_trans ?_ (cube_co (layeredEmb U a) (layeredEmb U b)
      fun e => hab (layeredEmb_injective U e))
    refine card_le_card_of_injOn (layeredEmb U) (fun u hu => ?_) (layeredEmb_injective U).injOn
    obtain ⟨h1, h2⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, cube_adj.mpr (layeredEmb_adj U h1),
      cube_adj.mpr (layeredEmb_adj U h2)⟩
  emb := ⟨q + q, layeredEmb U, by omega, layeredEmb_injective U, fun _ _ h => layeredEmb_adj U h⟩

theorem cov₂_pow_le : (cov (cyc₃ q) U).card ^ 2 ^ q ≤ (covers₂ (layered U)).card := by
  classical
  have h1 : (Fintype.piFinset fun _ : Fin q → Bool => cov (cyc₃ q) U).card =
      (cov (cyc₃ q) U).card ^ 2 ^ q := by
    simp [Fintype.card_piFinset]
  rw [← h1]
  -- the covers of the layers together
  have hU : ∀ σ ∈ cov (cyc₃ q) U, ∀ v, σ v ∈ U ↔ v ∈ U := fun σ hσ v => by
    rw [← (mem_cov₃.mp hσ).1, apply_mem_supportFinset]
  let F : ((Fin q → Bool) → Perm (Fin q → Bool)) → Perm ({v // v ∈ U} × (Fin q → Bool)) := fun f =>
    if h : ∀ s v, f s v ∈ U ↔ v ∈ U then
      ⟨fun a => (⟨f a.2 a.1, (h _ _).mpr a.1.2⟩, a.2),
       fun a => (⟨(f a.2)⁻¹ a.1, (h a.2 _).mp (by rw [ap_inv]; exact a.1.2)⟩, a.2),
       fun a => Prod.ext (Subtype.ext (inv_ap _ _)) rfl,
       fun a => Prod.ext (Subtype.ext (ap_inv _ _)) rfl⟩
    else 1
  have hF : ∀ f, (∀ s, f s ∈ cov (cyc₃ q) U) → ∀ a, ((F f a).1 : Fin q → Bool) = f a.2 a.1 ∧
      (F f a).2 = a.2 := by
    intro f hf a
    have h : ∀ s v, f s v ∈ U ↔ v ∈ U := fun s v => hU _ (hf s) v
    simp only [F, h, implies_true, dite_true]
    exact ⟨rfl, rfl⟩
  refine card_le_card_of_injOn F ?_ ?_
  · intro f hf
    have hf := Fintype.mem_piFinset.mp hf
    refine mem_covers₂.mpr fun a => ?_
    obtain ⟨h2, h3⟩ := hF f hf a
    obtain ⟨h4, h5⟩ := (mem_cov₃.mp (hf a.2)).2 a.1 a.1.2
    refine ⟨Or.inl ⟨h3, by rw [h2]; exact h4⟩, fun e => h5 ?_⟩
    obtain ⟨h6, _⟩ := hF f hf (F f a)
    rw [e, h3, h2] at h6
    exact h6.symm
  · intro f hf f' hf' h
    have hf := Fintype.mem_piFinset.mp hf
    have hf' := Fintype.mem_piFinset.mp hf'
    funext s
    ext1 v
    by_cases hv : v ∈ U
    · have := congrArg (fun σ : Perm ({v // v ∈ U} × (Fin q → Bool)) =>
        ((σ (⟨v, hv⟩, s)).1 : Fin q → Bool)) h
      simpa only [(hF f hf _).1, (hF f' hf' _).1] using this
    · have a1 := hv; have a2 := hv
      rw [← (mem_cov₃.mp (hf s)).1, mem_supportFinset_iff, not_not] at a1
      rw [← (mem_cov₃.mp (hf' s)).1, mem_supportFinset_iff, not_not] at a2
      rw [a1, a2]

end

/-- The growth factor per vertex. -/
@[irreducible]
noncomputable def gr (q : ℕ) : ℝ := Real.exp (Real.log q - 1 + 2 ^ 32 * (q : ℝ) ^ (-(11 / 10) : ℝ))

theorem gr_pos (q : ℕ) : 0 < gr q := by rw [gr]; exact Real.exp_pos _

/-- **Lemma 3.1.** -/
theorem cov₂_le {q : ℕ} (hq : 4 ≤ q) (U : Finset (Fin q → Bool)) :
    ((cov (cyc₃ q) U).card : ℝ) ≤ gr q ^ U.card := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · rw [card_empty, pow_zero]
    have : (cov (cyc₃ q) ∅).card ≤ 1 := card_le_one.mpr fun σ hσ τ hτ => by
      rw [card_supportFinset_eq_zero.mp (card_eq_zero.mpr (mem_cov₃.mp hσ).1),
        card_supportFinset_eq_zero.mp (card_eq_zero.mpr (mem_cov₃.mp hτ).1)]
    exact_mod_cast this
  · have : Nonempty ({v // v ∈ U} × (Fin q → Bool)) := ⟨(⟨u, hu⟩, u)⟩
    have h1 := covers₂_upper (layered_cubeLike U (by omega)) hq
      ⟨q + q, layeredEmb U, by omega, layeredEmb_injective U, fun _ _ h => layeredEmb_adj U h⟩
    have h2 : Fintype.card ({v // v ∈ U} × (Fin q → Bool)) = U.card * 2 ^ q := by simp
    have h3 : ((cov (cyc₃ q) U).card : ℝ) ^ 2 ^ q ≤ (gr q ^ U.card) ^ 2 ^ q := by
      have h4 : ((cov (cyc₃ q) U).card : ℝ) ^ 2 ^ q ≤ (covers₂ (layered U)).card := by
        exact_mod_cast cov₂_pow_le U
      refine h4.trans (h1.trans_eq ?_)
      rw [h2, gr, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      push_cast
      congr 1; ring
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (pow_nonneg (gr_pos q).le _)
      (by positivity)).mp h3

end CubeCount
