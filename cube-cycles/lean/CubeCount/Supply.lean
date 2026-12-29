import CubeCount.Digraph
import CubeCount.Valid
import CubeCount.SwitchCount

/-! # Matchings that can be used for switching

For a cover `σ` of a bipartite graph, edge number `v` is `{v, σ v}`. `le σ v`, `re σ v` are its ends of
parity `false`, `true`. There is an arc from edge `v` to edge `w` if they have no common vertex and
`le σ v` is adjacent to `re σ w`. Perfect matchings on the vertices of a set `I` of disjoint edges
correspond to permutations of `I` along arcs (`rematch_le`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {par : V → Bool}

/-- The end of parity `false` of the edge `{v, σ v}`. -/
def le (par : V → Bool) (σ : Perm V) (v : V) : V := if par v then σ v else v

/-- The end of parity `true` of the edge `{v, σ v}`. -/
def re (par : V → Bool) (σ : Perm V) (v : V) : V := if par v then v else σ v

/-- The edges that meet the edge `{v, σ v}`. -/
def conf (σ : Perm V) (v : V) : Finset V := {v, σ v, σ⁻¹ v}

/-- The arcs between the edges of a cover. -/
def arc (Γ : SimpleGraph V) (par : V → Bool) (σ : Perm V) (v w : V) : Prop :=
  Γ.Adj (le par σ v) (re par σ w) ∧ w ∉ conf σ v

instance (σ : Perm V) (v w : V) : Decidable (arc Γ par σ v w) := by unfold arc; infer_instance

omit [Fintype V] in
theorem conf_refl (σ : Perm V) (v : V) : v ∈ conf σ v := by simp [conf]

omit [Fintype V] in
theorem conf_symm (σ : Perm V) (v w : V) (h : w ∈ conf σ v) : v ∈ conf σ w := by
  simp only [conf, mem_insert, mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (inv_ap σ v).symm)
  · exact Or.inr (Or.inl (ap_inv σ v).symm)

omit [Fintype V] in
theorem conf_card (σ : Perm V) (v : V) : (conf σ v).card ≤ 3 := card_le_three

omit [Fintype V] in
theorem conf_of_mem {σ : Perm V} {v w x : V} (h1 : x ∈ s(v, σ v)) (h2 : x ∈ s(w, σ w)) :
    w ∈ conf σ v := by
  simp only [conf, mem_insert, mem_singleton]
  rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (by rw [h, inv_ap]))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl (σ.injective h).symm

omit [Fintype V] [DecidableEq V] in
theorem le_mem (σ : Perm V) (v : V) : le par σ v ∈ s(v, σ v) := by
  rw [le]; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem re_mem (σ : Perm V) (v : V) : re par σ v ∈ s(v, σ v) := by
  rw [re]; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] in
theorem par_le (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v))
    (v : V) : par (le par σ v) = false := by
  rw [le]; split_ifs with h1
  · rw [hpar _ _ (h v), h1]; rfl
  · simpa using h1

omit [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] in
theorem par_re (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v))
    (v : V) : par (re par σ v) = true := by
  rw [re]; split_ifs with h1
  · exact h1
  · rw [hpar _ _ (h v)]; simpa using h1

omit [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] in
theorem eq_re (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v))
    {v x : V} (hx : x ∈ s(v, σ v)) (hp : par x = true) : x = re par σ v := by
  rw [re]
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · rw [ite_eq_left hp]
  · rw [hpar _ _ (h v)] at hp
    rw [ite_eq_right (by simpa using hp)]

omit [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj] in
theorem eq_le (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v))
    {v x : V} (hx : x ∈ s(v, σ v)) (hp : par x = false) : x = le par σ v := by
  rw [le]
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · rw [ite_eq_right (by simpa using hp)]
  · rw [hpar _ _ (h v)] at hp
    rw [ite_eq_left (by simpa using hp)]

/-- The edges with numbers in `I`. -/
def eset (σ : Perm V) (I : Finset V) : Finset (Sym2 V) := I.image fun v => s(v, σ v)

omit [DecidableRel Γ.Adj] in
theorem eset_mem_mat {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v)) (hg : Good σ) {T : Finset V} {k : ℕ}
    {I : Finset V} (hI : I ∈ VS T (conf σ) k) : eset σ I ∈ mat Γ k ∧ eset σ I ⊆ edges σ := by
  obtain ⟨h1, _, h3⟩ := mem_VS.mp hI
  refine ⟨mem_mat.mpr ⟨by rw [eset, card_image_of_injective _ hg.edge_inj, h1], ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨v, _, rfl⟩ := mem_image.mp he
    exact h v
  · intro e he f hf x hx hx'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hf
    by_contra hne
    exact h3 v hv w hw (fun e => hne (by rw [e])) (conf_of_mem hx hx')
  · exact image_subset_image (subset_univ _)

omit [DecidableRel Γ.Adj] in
/-- Matchings on the vertices of a set of edges are permutations along arcs. -/
theorem rematch_le (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V}
    (h : ∀ v, Γ.Adj v (σ v)) {T : Finset V} {k : ℕ} {I : Finset V}
    (hI : I ∈ VS T (conf σ) k) [∀ v w, Decidable (arc Γ par σ v w)] :
    #{M' ∈ mat Γ k | verts' M' = verts' (eset σ I)} ≤ (Theta (arc Γ par σ) I).card := by
  classical
  obtain ⟨_, _, h3⟩ := mem_VS.mp hI
  have dis : ∀ v ∈ I, ∀ w ∈ I, ∀ x, x ∈ s(v, σ v) → x ∈ s(w, σ w) → v = w := by
    intro v hv w hw x h4 h5
    by_contra hne
    exact h3 v hv w hw hne (conf_of_mem h4 h5)
  have vI : ∀ x, x ∈ verts' (eset σ I) ↔ ∃ v ∈ I, x ∈ s(v, σ v) := by
    intro x
    rw [mem_verts']
    constructor
    · rintro ⟨e, he, hx⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact ⟨v, hv, hx⟩
    · rintro ⟨v, hv, hx⟩
      exact ⟨_, mem_image_of_mem _ hv, hx⟩
  set PP := {M' ∈ mat Γ k | verts' M' = verts' (eset σ I)} with hPP
  -- the partner of a vertex
  have ex : ∀ M' ∈ PP, ∀ v ∈ I, ∃ w ∈ I, s(le par σ v, re par σ w) ∈ M' := by
    intro M' hM v hv
    obtain ⟨hM, hv'⟩ := mem_filter.mp hM
    obtain ⟨_, m2, _⟩ := mem_mat.mp hM
    have h4 : le par σ v ∈ verts' M' := by
      rw [hv', vI]; exact ⟨v, hv, le_mem σ v⟩
    obtain ⟨e, he, h5⟩ := mem_verts'.mp h4
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h5
    have h6 : y ∈ verts' M' := mem_verts'.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩
    rw [hv', vI] at h6
    obtain ⟨w, hw, h7⟩ := h6
    have h8 := hpar _ _ (m2 _ he)
    rw [par_le hpar h] at h8
    exact ⟨w, hw, eq_re hpar h h7 h8 ▸ he⟩
  have ex' : ∀ M' ∈ PP, ∃ θ ∈ Theta (arc Γ par σ) I, ∀ v ∈ I, s(le par σ v, re par σ (θ v)) ∈ M' := by
    intro M' hM
    choose! g g1 g2 using ex M' hM
    obtain ⟨hM, hv'⟩ := mem_filter.mp hM
    obtain ⟨_, m2, m3⟩ := mem_mat.mp hM
    have inj : Function.Injective fun v => if v ∈ I then g v else v := by
      intro v w hvw
      simp only at hvw
      by_cases hv : v ∈ I <;> by_cases hw : w ∈ I
      · rw [ite_eq_left hv, ite_eq_left hw] at hvw
        have h4 := g2 v hv
        have h5 := g2 w hw
        rw [← hvw] at h5
        have h6 := m3 _ h4 _ h5 _ (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
        have h7 : le par σ v = le par σ w := by
          rcases Sym2.eq_iff.mp h6 with ⟨h7, _⟩ | ⟨h7, _⟩
          · exact h7
          · have := congrArg par h7
            rw [par_le hpar h, par_re hpar h] at this
            exact absurd this (by simp)
        exact dis v hv w hw _ (le_mem σ v) (h7 ▸ le_mem σ w)
      · rw [ite_eq_left hv, ite_eq_right hw] at hvw
        exact absurd (hvw ▸ g1 v hv) hw
      · rw [ite_eq_right hv, ite_eq_left hw] at hvw
        exact absurd (hvw ▸ g1 w hw) hv
      · rwa [ite_eq_right hv, ite_eq_right hw] at hvw
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), mem_Theta.mpr ?_, ?_⟩
    · intro v hv
      simp only [Equiv.ofBijective_apply] at hv ⊢
      by_cases hvI : v ∈ I
      · rw [ite_eq_left hvI] at hv ⊢
        refine ⟨hvI, m2 _ (g2 v hvI), h3 v hvI _ (g1 v hvI) hv.symm⟩
      · exact absurd (ite_eq_right hvI) hv
    · intro v hv
      simp only [Equiv.ofBijective_apply]
      rw [ite_eq_left hv]
      exact g2 v hv
  choose! θ t1 t2 using ex'
  refine card_le_card_of_injOn θ t1 fun M₁ h1 M₂ h2 h12 => ?_
  -- a matching is determined by its permutation
  have det : ∀ M' ∈ PP, M' = I.image fun v => s(le par σ v, re par σ (θ M' v)) := by
    intro M' hM
    have hθ := t2 M' hM
    obtain ⟨hM, hv'⟩ := mem_filter.mp hM
    obtain ⟨_, m2, m3⟩ := mem_mat.mp hM
    ext e
    constructor
    · intro he
      have : ∃ x ∈ e, par x = false := by
        induction e using Sym2.ind with
        | _ x y =>
        have h8 := hpar _ _ (m2 _ he)
        cases hx : par x
        · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
        · exact ⟨y, Sym2.mem_mk_right _ _, by rw [h8, hx]; rfl⟩
      obtain ⟨x, hx, hp⟩ := this
      have h6 : x ∈ verts' M' := mem_verts'.mpr ⟨_, he, hx⟩
      rw [hv', vI] at h6
      obtain ⟨v, hv, h7⟩ := h6
      refine mem_image.mpr ⟨v, hv, m3 _ (hθ v hv) _ he x ?_ hx⟩
      rw [eq_le hpar h h7 hp]; exact Sym2.mem_mk_left _ _
    · intro he
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact hθ v hv
  rw [det M₁ h1, det M₂ h2, h12]

/-! ## Traces -/

theorem fiber_le {σ : Perm V} (x : V) : #{v | le par σ v = x} ≤ 2 ∧ #{v | re par σ v = x} ≤ 2 := by
  constructor
  · refine (card_le_card (t := {x, σ⁻¹ x}) fun v hv => ?_).trans card_le_two
    have := (mem_filter.mp hv).2
    rw [le] at this
    split_ifs at this
    · rw [← this, inv_ap]; simp
    · simp [this]
  · refine (card_le_card (t := {x, σ⁻¹ x}) fun v hv => ?_).trans card_le_two
    have := (mem_filter.mp hv).2
    rw [re] at this
    split_ifs at this
    · simp [this]
    · rw [← this, inv_ap]; simp

theorem card_preim {f : V → V} (hf : ∀ x, #{v | f v = x} ≤ 2) (P : V → Prop) [DecidablePred P] :
    #{v | P (f v)} ≤ 2 * #{x | P x} := by
  refine (card_le_mul_card_image_of_maps_to (f := f) (t := {x | P x}) (fun v hv => ?_) 2
    fun x _ => ?_)
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  · refine (card_le_card fun v hv => ?_).trans (hf x)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩

section
variable (hpar : ∀ u v, Γ.Adj u v → par v = !par u) {σ : Perm V} (h : ∀ v, Γ.Adj v (σ v))
  {D : ℕ} (hreg : ∀ v, #{u | Γ.Adj v u} ≤ D)
  (hco : ∀ a b, a ≠ b → #{u | Γ.Adj a u ∧ Γ.Adj b u} ≤ 2)

include hpar h hreg

theorem arc_row (v : V) : ∑ w, adjD (arc Γ par σ) v w ≤ 2 * D := by
  have h1 : ∑ w, adjD (arc Γ par σ) v w = (#{w | arc Γ par σ v w} : ℝ) := by simp [adjD]
  rw [h1]
  have h2 := card_preim (f := re par σ) (fun x => (fiber_le x).2) fun x => Γ.Adj (le par σ v) x
  have h3 : #{w | arc Γ par σ v w} ≤ #{w | Γ.Adj (le par σ v) (re par σ w)} :=
    card_le_card (monotone_filter_right _ fun w _ hw => hw.1)
  exact_mod_cast h3.trans (h2.trans (Nat.mul_le_mul_left _ (hreg _)))

theorem arc_col (w : V) : ∑ v, adjD (arc Γ par σ) v w ≤ 2 * D := by
  have h1 : ∑ v, adjD (arc Γ par σ) v w = (#{v | arc Γ par σ v w} : ℝ) := by simp [adjD]
  rw [h1]
  have h2 := card_preim (f := le par σ) (fun x => (fiber_le x).1) fun x => Γ.Adj (re par σ w) x
  have h3 : #{v | arc Γ par σ v w} ≤ #{v | Γ.Adj (re par σ w) (le par σ v)} :=
    card_le_card (monotone_filter_right _ fun v _ hv => hv.1.symm)
  exact_mod_cast h3.trans (h2.trans (Nat.mul_le_mul_left _ (hreg _)))

include hco

theorem gram_arc (w w' : V) : ((adjD (arc Γ par σ))ᵀ * adjD (arc Γ par σ)) w w' ≤
    if re par σ w = re par σ w' then (2 * D : ℝ) else 4 := by
  have h1 : ((adjD (arc Γ par σ))ᵀ * adjD (arc Γ par σ)) w w' =
      (#{v | arc Γ par σ v w ∧ arc Γ par σ v w'} : ℝ) := by
    rw [Matrix.mul_apply, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [transpose_apply, adjD, Matrix.of_apply]
    split_ifs <;> simp_all
  rw [h1]
  have h2 : #{v | arc Γ par σ v w ∧ arc Γ par σ v w'} ≤
      #{v | Γ.Adj (re par σ w) (le par σ v) ∧ Γ.Adj (re par σ w') (le par σ v)} :=
    card_le_card (monotone_filter_right _ fun v _ hv => ⟨hv.1.1.symm, hv.2.1.symm⟩)
  have h3 := card_preim (f := le par σ) (fun x => (fiber_le x).1)
    fun x => Γ.Adj (re par σ w) x ∧ Γ.Adj (re par σ w') x
  split_ifs with h4
  · have h5 : #{x | Γ.Adj (re par σ w) x ∧ Γ.Adj (re par σ w') x} ≤ D :=
      (card_le_card (monotone_filter_right _ fun v _ hv => hv.1)).trans (hreg (re par σ w))
    exact_mod_cast h2.trans (h3.trans (Nat.mul_le_mul_left _ h5))
  · exact_mod_cast h2.trans (h3.trans (Nat.mul_le_mul_left _ (hco _ _ h4)))

theorem hs_arc_sq : hs (adjD (arc Γ par σ) * adjD (arc Γ par σ)) ≤ Fintype.card V * (24 * D ^ 2) := by
  set M := adjD (arc Γ par σ) with hM
  refine (hs_sq_le M).trans ?_
  have nn : ∀ w w', 0 ≤ (Mᵀ * M) w w' := fun w w' => by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun v _ => mul_nonneg (adjD_nonneg v w) (adjD_nonneg v w')
  have row : ∀ w, ∑ w', (Mᵀ * M) w w' ≤ (2 * D) * (2 * D) := by
    intro w
    simp only [Matrix.mul_apply, transpose_apply]
    rw [sum_comm]
    calc ∑ v, ∑ w', M v w * M v w' = ∑ v, M v w * ∑ w', M v w' := by simp only [mul_sum]
      _ ≤ ∑ v, M v w * (2 * D) := sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (arc_row hpar h hreg v) (adjD_nonneg v w)
      _ = (∑ v, M v w) * (2 * D) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (arc_col hpar h hreg w) (by positivity)
  rw [hs, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun w _ => ?_
  have key : ∀ w', (Mᵀ * M) w w' ^ 2 ≤
      (if re par σ w' = re par σ w then ((2 : ℝ) * D) ^ 2 else 0) + 4 * (Mᵀ * M) w w' := by
    intro w'
    have h1 := gram_arc hpar h hreg hco w w'
    have h2 := nn w w'
    by_cases h3 : re par σ w = re par σ w'
    · rw [ite_eq_left h3] at h1
      rw [ite_eq_left h3.symm]
      have := pow_le_pow_left₀ h2 h1 2
      linarith
    · rw [ite_eq_right h3] at h1
      rw [ite_eq_right fun e => h3 e.symm, zero_add, sq]
      exact mul_le_mul_of_nonneg_right h1 h2
  refine (sum_le_sum fun w' _ => key w').trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : (#{w' | re par σ w' = re par σ w} : ℝ) ≤ 2 := by
    exact_mod_cast (fiber_le _).2
  have h2 := row w
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((2 : ℝ) * D))
  nlinarith

/-- The number of directed cycles, weighted with `ρ ^ length`. -/
theorem dcyc_sum_le {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hD : 0 < D) (hρD : 2 * D * ρ ≤ 1 - δ) :
    ∑ c ∈ dcyc (arc Γ par σ), ρ ^ c.supportFinset.card ≤
      (#{x : V × V | arc Γ par σ x.1 x.2 ∧ arc Γ par σ x.2 x.1} : ℝ) / (4 * D ^ 2) +
        Fintype.card V * (1 / (D * √D) + 2 / (D ^ 2 * δ)) := by
  classical
  set M := adjD (arc Γ par σ) with hM
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hn0 : 0 ≤ n := by positivity
  have hρ' : ρ ≤ 1 / (2 * D) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1 : ∑ c ∈ dcyc (arc Γ par σ), ρ ^ c.supportFinset.card =
      ∑ s ∈ range (Fintype.card V + 1),
        ρ ^ s * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = s} : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := dcyc (arc Γ par σ)) (t := range (Fintype.card V + 1))
      (g := fun c => c.supportFinset.card) fun c _ => by
        simpa using Nat.lt_succ_of_le (card_le_univ c.supportFinset)]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2], sum_const, nsmul_eq_mul, mul_comm]
  -- the bound for each length
  have small : ∀ s < 2, (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = s} : ℝ) = 0 := by
    intro s hs
    rw [Nat.cast_eq_zero, card_eq_zero]
    refine filter_eq_empty_iff.mpr fun c hc h2 => ?_
    have := (mem_dcyc.mp hc).1.two_le_card_supportFinset
    omega
  have tr : ∀ s, 2 ≤ s → (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = s} : ℝ) ≤
      trace (M ^ s) := by
    intro s hs
    refine le_trans ?_ (card_dcyc_le s)
    have : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    exact le_mul_of_one_le_left (by positivity) this
  have t2 : trace (M ^ 2) = (#{x : V × V | arc Γ par σ x.1 x.2 ∧ arc Γ par σ x.2 x.1} : ℝ) := by
    rw [sq, trace, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun w _ => ?_
    simp only [hM, adjD, Matrix.of_apply]
    split_ifs <;> simp_all
  have hs1 : hs M ≤ n * (2 * D) := by
    have : ∀ v w, M v w ^ 2 = M v w := fun v w => by
      rw [hM, adjD, Matrix.of_apply]; split_ifs <;> simp
    rw [hs, hn, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    simp only [this]
    exact arc_row hpar h hreg v
  have hs2 : hs (M ^ 2) ≤ n * (24 * D ^ 2) := by rw [sq M]; exact hs_arc_sq hpar h hreg hco
  have t3 : trace (M ^ 3) ≤ 8 * n * (D * √D) := by
    have h2 := trace_mul_sq M (M ^ 2)
    rw [← pow_succ'] at h2
    refine abs_le_of_sq_le_sq' (h2.trans ?_) (by positivity) |>.2
    calc hs M * hs (M ^ 2) ≤ n * (2 * D) * (n * (24 * D ^ 2)) :=
          mul_le_mul hs1 hs2 (hs_nonneg _) (by positivity)
      _ ≤ n ^ 2 * (64 * D ^ 3) := by nlinarith [show 0 ≤ n ^ 2 * (D : ℝ) ^ 3 by positivity]
      _ = (8 * n * (D * √D)) ^ 2 := by
          have : √(D : ℝ) ^ 2 = D := Real.sq_sqrt hD'.le
          calc n ^ 2 * (64 * (D : ℝ) ^ 3) = 64 * n ^ 2 * D ^ 2 * D := by ring
            _ = 64 * n ^ 2 * D ^ 2 * √(D : ℝ) ^ 2 := by rw [this]
            _ = _ := by ring
  have t4 : ∀ m, trace (M ^ (m + 4)) ≤ (2 * D) ^ m * (n * (24 * D ^ 2)) := by
    intro m
    have h2 := trace_pow_le (M := M) (fun a b => adjD_nonneg a b) (κ := 2 * D) (by positivity)
      (arc_row hpar h hreg) (arc_col hpar h hreg) 2 m
    rw [show 2 + (2 + m) = m + 4 by ring] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
  rw [h1]
  have nn : ∀ s, 0 ≤ ρ ^ s * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = s} : ℝ) :=
    fun s => by positivity
  calc ∑ s ∈ range (Fintype.card V + 1),
        ρ ^ s * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = s} : ℝ)
      ≤ ∑ s ∈ range (Fintype.card V + 4),
        ρ ^ s * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = s} : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s _ _ => nn s
    _ = ∑ m ∈ range (Fintype.card V),
          ρ ^ (m + 4) * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = m + 4} : ℝ) +
        (ρ ^ 2 * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = 2} : ℝ) +
        ρ ^ 3 * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = 3} : ℝ)) := by
        rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ', small 0 (by norm_num),
          small (0 + 1) (by norm_num)]
        simp only [mul_zero, add_zero, zero_add]
        rw [add_assoc, add_comm (ρ ^ (1 + 1 + 1) * _)]
    _ ≤ ∑ m ∈ range (Fintype.card V), (1 - δ) ^ m * (n * (2 / D ^ 2)) +
        ((1 / (2 * D)) ^ 2 * trace (M ^ 2) + (1 / (2 * D)) ^ 3 * (8 * n * (D * √D))) := by
        refine add_le_add (sum_le_sum fun m _ => ?_) (add_le_add ?_ ?_)
        · calc ρ ^ (m + 4) * (#{c ∈ dcyc (arc Γ par σ) | c.supportFinset.card = m + 4} : ℝ)
              ≤ ρ ^ (m + 4) * ((2 * D) ^ m * (n * (24 * D ^ 2))) :=
                mul_le_mul_of_nonneg_left ((tr _ (by omega)).trans (t4 m)) (by positivity)
            _ = (2 * D * ρ) ^ m * (n * (24 * D ^ 2 * ρ ^ 4)) := by rw [pow_add, mul_pow]; ring
            _ ≤ (1 - δ) ^ m * (n * (24 * D ^ 2 * (1 / (2 * D)) ^ 4)) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hρD m) (by gcongr) (by positivity)
                  (pow_nonneg (le_trans (by positivity) hρD) m)
            _ ≤ _ := by
                have : 0 ≤ 1 - δ := le_trans (by positivity) hρD
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hn0) (pow_nonneg this _)
                rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                have : (0 : ℝ) < D ^ 4 := by positivity
                nlinarith
        · exact mul_le_mul (pow_le_pow_left₀ hρ hρ' 2) (tr 2 le_rfl) (by positivity) (by positivity)
        · exact mul_le_mul (pow_le_pow_left₀ hρ hρ' 3) ((tr 3 (by norm_num)).trans t3) (by positivity)
            (by positivity)
    _ ≤ (1 / δ) * (n * (2 / D ^ 2)) +
        ((1 / (2 * D)) ^ 2 * trace (M ^ 2) + (1 / (2 * D)) ^ 3 * (8 * n * (D * √D))) := by
        rw [← sum_mul]
        gcongr
        have h2 : 0 ≤ 1 - δ := le_trans (by positivity) hρD
        have h3 := geom_sum_mul_neg (1 - δ) (Fintype.card V)
        rw [sub_sub_cancel] at h3
        rw [le_div_iff₀ hδ, h3]
        have : 0 ≤ (1 - δ) ^ Fintype.card V := by positivity
        linarith
    _ = _ := by
        have : √(D : ℝ) ^ 2 = D := Real.sq_sqrt hD'.le
        have hs0 : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hD'
        rw [t2]
        have e1 : (1 / (2 * (D : ℝ))) ^ 3 * (8 * n * (D * √D)) = n * (1 / (D * √D)) := by
          have : √(D : ℝ) * √(D : ℝ) = D := Real.mul_self_sqrt hD'.le
          field_simp
          linear_combination (8 * n) * this
        rw [e1]
        field_simp
        ring

/-- **Supply.** Most sets of `k` disjoint edges of a cover can be recovered from their vertices up to
few possibilities. -/
theorem supply (hg : Good σ) (S : Finset V) {k ν R : ℕ} {δ : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hν0 : 0 < ν) (hν : ν + 4 * S.card + 3 * k ≤ Fintype.card V)
    (hk : 2 * D * ((k : ℝ) / ν) ≤ 1 - δ)
    (hR : 2 * Real.exp ((#{x : V × V | arc Γ par σ x.1 x.2 ∧ arc Γ par σ x.2 x.1} : ℝ) / (4 * D ^ 2) +
        Fintype.card V * (1 / (D * √D) + 2 / (D ^ 2 * δ))) ≤ R) :
    ∃ 𝓜 : Finset (Finset (Sym2 V)), (∀ M ∈ 𝓜, M ∈ mat Γ k ∧ M ⊆ edges σ) ∧
      (∀ M ∈ 𝓜, ∀ e ∈ M, ∀ v ∈ e, ¬(v ∈ S ∨ σ v ∈ S ∨ σ⁻¹ v ∈ S)) ∧
      (∀ M ∈ 𝓜, #{M' ∈ mat Γ k | verts' M' = verts' M} ≤ R) ∧
      ν ^ k ≤ 2 * k.factorial * 𝓜.card := by
  classical
  set T : Finset V := univ.filter fun v => v ∈ S ∨ σ v ∈ S ∨ σ⁻¹ v ∈ S ∨ σ (σ v) ∈ S with hT
  have cT : T.card ≤ 4 * S.card := by
    have : T ⊆ S ∪ ((S.image fun v => σ⁻¹ v) ∪ (S.image σ ∪ S.image fun v => σ⁻¹ (σ⁻¹ v))) := by
      intro v hv
      simp only [mem_union, mem_image]
      rcases (mem_filter.mp hv).2 with h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨_, h1, inv_ap σ v⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, h1, ap_inv σ v⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, h1, by rw [inv_ap, inv_ap]⟩))
    have h1 := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
    have h2 := card_image_le (s := S) (f := fun v => σ⁻¹ v)
    have h3 := card_image_le (s := S) (f := σ)
    have h4 := card_image_le (s := S) (f := fun v => σ⁻¹ (σ⁻¹ v))
    omega
  have hν' : ν + T.card + 3 * k ≤ Fintype.card V := by omega
  have r := conf_refl σ
  have sy := conf_symm σ
  have c3 := conf_card σ
  set 𝒱 := VS T (conf σ) k with h𝒱
  have h1 : ν ^ k ≤ k.factorial * 𝒱.card := VS_card r sy c3 hν'
  have h2 := VS_average r sy c3 hν0 hν' (Theta (arc Γ par σ) univ) fun θ => θ.supportFinset
  have e1 : ∀ I : Finset V, {θ ∈ Theta (arc Γ par σ) univ | θ.supportFinset ⊆ I} =
      Theta (arc Γ par σ) I := by
    intro I
    ext θ
    rw [mem_filter, mem_Theta, mem_Theta]
    constructor
    · rintro ⟨a1, a2⟩ v hv
      exact ⟨a2 (mem_supportFinset_iff.mpr hv), (a1 v hv).2⟩
    · intro a
      exact ⟨fun v hv => ⟨mem_univ _, (a v hv).2⟩, fun v hv => (a v (mem_supportFinset_iff.mp hv)).1⟩
  simp only [e1] at h2
  have hρ : (0 : ℝ) ≤ (k : ℝ) / ν := by positivity
  have h3 := (theta_sum (A := arc Γ par σ) hρ).trans
    (Real.exp_le_exp.mpr (dcyc_sum_le hpar h hreg hco hρ hδ hD hk))
  have h4 : (∑ I ∈ 𝒱, ((Theta (arc Γ par σ) I).card : ℝ)) ≤ (R : ℝ) / 2 * 𝒱.card :=
    h2.trans (mul_le_mul_of_nonneg_right (h3.trans (by linarith)) (by positivity))
  -- Markov's inequality
  set 𝒲 := 𝒱.filter fun I => (Theta (arc Γ par σ) I).card ≤ R with h𝒲
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR
  have h5 : (#{I ∈ 𝒱 | ¬(Theta (arc Γ par σ) I).card ≤ R} : ℝ) * R ≤ (R : ℝ) / 2 * 𝒱.card := by
    refine le_trans ?_ h4
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun I hI => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I _ _ => by positivity)
    exact_mod_cast (not_le.mp (mem_filter.mp hI).2).le
  have h6 : 𝒱.card ≤ 2 * 𝒲.card := by
    have h7 : 𝒲.card + #{I ∈ 𝒱 | ¬(Theta (arc Γ par σ) I).card ≤ R} = 𝒱.card :=
      card_filter_add_card_filter_not _
    have h8 : (#{I ∈ 𝒱 | ¬(Theta (arc Γ par σ) I).card ≤ R} : ℝ) ≤ 𝒱.card / 2 :=
      le_of_mul_le_mul_right (h5.trans_eq (by ring)) hR0
    have h9 : 2 * #{I ∈ 𝒱 | ¬(Theta (arc Γ par σ) I).card ≤ R} ≤ 𝒱.card := by
      have : (2 : ℝ) * #{I ∈ 𝒱 | ¬(Theta (arc Γ par σ) I).card ≤ R} ≤ 𝒱.card := by linarith
      exact_mod_cast this
    omega
  have mem : ∀ M ∈ 𝒲.image (eset σ), ∃ I ∈ 𝒱, (Theta (arc Γ par σ) I).card ≤ R ∧ eset σ I = M := by
    intro M hM
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hM
    exact ⟨I, (mem_filter.mp hI).1, (mem_filter.mp hI).2, rfl⟩
  refine ⟨𝒲.image (eset σ), ?_, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨I, hI, _, rfl⟩ := mem M hM
    exact eset_mem_mat h hg hI
  · intro M hM e he v hv
    obtain ⟨I, hI, _, rfl⟩ := mem M hM
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have h7 := (mem_VS.mp hI).2.1 w hw
    simp only [hT, mem_filter, mem_univ, true_and, not_or] at h7
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · tauto
    · rw [inv_ap]; tauto
  · intro M hM
    obtain ⟨I, hI, h7, rfl⟩ := mem M hM
    exact (rematch_le hpar h hI).trans h7
  · have h7 : (𝒲.image (eset σ)).card = 𝒲.card :=
      card_image_of_injective _ (Finset.image_injective hg.edge_inj)
    rw [h7]
    calc ν ^ k ≤ k.factorial * 𝒱.card := h1
      _ ≤ k.factorial * (2 * 𝒲.card) := Nat.mul_le_mul_left _ h6
      _ = _ := by ring

end
end
end CubeCount
