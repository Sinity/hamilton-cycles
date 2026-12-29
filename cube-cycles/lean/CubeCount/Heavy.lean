import CubeCount.Model

/-! # Matchings by local states, and heavy arcs

A matching of `Bg σ M` gives every vertex a state: unmatched, matched with its own copy, or matched
along the arc of a stub. `Fl σ M b h` is the set of vertices from which there is a walk of length `h`
in `M`, along the arcs (`b = false`) or against them (`b = true`). An arc is heavy if a long walk leads
to it and a long walk leads away from it. A matching with `u` unmatched vertices uses at most `2 h u`
arcs that are not heavy (`light_le`). -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Vertices with a walk of length `h` in `M`. -/
def Fl (σ : Perm (V × Fin (d + 1))) (M : Finset V) (b : Bool) : ℕ → Finset V
  | 0 => univ
  | h + 1 => univ.filter fun v => ∃ i, (io σ (v, mk b i)).1 ∈ M ∧ (io σ (v, mk b i)).1 ∈ Fl σ M b h

theorem Fl_succ_subset (σ : Perm (V × Fin (d + 1))) (M : Finset V) (b : Bool) :
    ∀ h, Fl σ M b (h + 1) ⊆ Fl σ M b h
  | 0 => fun _ _ => mem_univ _
  | h + 1 => fun v hv => by
    obtain ⟨_, i, h1, h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, i, h1, Fl_succ_subset σ M b h h2⟩

theorem Fl_anti (σ : Perm (V × Fin (d + 1))) (M : Finset V) (b : Bool) {h k : ℕ} (hk : k ≤ h) :
    Fl σ M b h ⊆ Fl σ M b k := by
  induction h, hk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ h _ ih => exact (Fl_succ_subset σ M b h).trans ih

/-- States: `none` unmatched, `some none` matched with the own copy, `some (some i)` matched along
the arc at the stub `i`. -/
abbrev Cs (d : ℕ) := Option (Option (Fin (d + 1)))

/-- The states that come from matchings. -/
def Val (σ : Perm (V × Fin (d + 1))) (M : Finset V) (φ : V → Cs d) : Prop :=
  (∀ v i, φ v = some (some i) → v ∈ M ∧ (σ (v, i)).1 ∈ M) ∧ (∀ v, φ v = some none → v ∈ M) ∧
  (∀ v v' i i', φ v = some (some i) → φ v' = some (some i') → (σ (v, i)).1 = (σ (v', i')).1 → v = v') ∧
  ∀ v v' i, φ v = some (some i) → φ v' = some none → (σ (v, i)).1 ≠ v'

/-- Every matching has a state. -/
theorem exists_state (σ : Perm (V × Fin (d + 1))) (M : Finset V) {τ : Perm (V × Bool)}
    (hτ : τ ∈ mats (Bg σ M) ∅) : ∃ φ : V → Cs d, ∀ v,
      (φ v = none ∧ τ (v, false) = (v, false)) ∨ (φ v = some none ∧ τ (v, false) = (v, true) ∧ v ∈ M) ∨
      ∃ i, φ v = some (some i) ∧ τ (v, false) = ((σ (v, i)).1, true) ∧ (σ (v, i)).1 ≠ v ∧ v ∈ M ∧
        (σ (v, i)).1 ∈ M := by
  obtain ⟨_, h2, _⟩ := mem_mats.mp hτ
  have ex : ∀ v, ∃ c : Cs d, (c = none ∧ τ (v, false) = (v, false)) ∨
      (c = some none ∧ τ (v, false) = (v, true) ∧ v ∈ M) ∨
      ∃ i, c = some (some i) ∧ τ (v, false) = ((σ (v, i)).1, true) ∧ (σ (v, i)).1 ≠ v ∧ v ∈ M ∧
        (σ (v, i)).1 ∈ M := by
    intro v
    by_cases h : τ (v, false) = (v, false)
    · exact ⟨none, Or.inl ⟨rfl, h⟩⟩
    · obtain ⟨h3, h4, h5, h6⟩ := h2 _ h
      have h3 : (τ (v, false)).2 = true := h3
      by_cases hv : v = (τ (v, false)).1
      · exact ⟨some none, Or.inr (Or.inl ⟨rfl, Prod.ext hv.symm h3, h4⟩)⟩
      · obtain ⟨i, hi⟩ := h6.resolve_left hv
        have hi : (σ (v, i)).1 = (τ (v, false)).1 := hi
        exact ⟨some (some i), Or.inr (Or.inr ⟨i, rfl, Prod.ext hi.symm h3, fun e => hv (e.symm.trans hi), h4,
          hi ▸ h5⟩)⟩
  choose φ hφ using ex
  exact ⟨φ, hφ⟩

/-- Unmatched vertices. -/
def unm (M : Finset V) (φ : V → Cs d) : Finset V := M.filter fun v => φ v = none

open Classical in
/-- The partition function as a sum over states. -/
theorem Z_le_states (σ : Perm (V × Fin (d + 1))) (M : Finset V) {t : ℝ} (ht : 0 < t) :
    Z (Bg σ M) t ∅ ≤ t ^ (2 * M.card) * ∑ φ : V → Cs d, if Val σ M φ then
      ((t ^ 2)⁻¹) ^ (unm M φ).card else 0 := by
  choose! φ hφ using fun τ => exists_state σ M (τ := τ)
  have inj : Set.InjOn φ (mats (Bg σ M) ∅ : Finset (Perm (V × Bool))) := by
    intro τ hτ τ' hτ' e
    have e1 : ∀ v, τ (v, false) = τ' (v, false) := by
      intro v
      have a := hφ τ hτ v
      have b := hφ τ' hτ' v
      rw [← e] at b
      rcases a with ⟨a1, a2⟩ | ⟨a1, a2, _⟩ | ⟨i, a1, a2, _⟩ <;>
        rcases b with ⟨b1, b2⟩ | ⟨b1, b2, _⟩ | ⟨j, b1, b2, _⟩ <;> rw [a1] at b1
      · rw [a2, b2]
      · cases b1
      · cases b1
      · cases b1
      · rw [a2, b2]
      · cases b1
      · cases b1
      · cases b1
      · obtain rfl := Option.some.inj (Option.some.inj b1)
        rw [a2, b2]
    obtain ⟨i1, i2, _⟩ := mem_mats.mp hτ
    obtain ⟨j1, j2, _⟩ := mem_mats.mp hτ'
    have side : ∀ {τ : Perm (V × Bool)}, (∀ v, τ v ≠ v → (Bg σ M).Adj v (τ v)) → ∀ w,
        τ (w, true) ≠ (w, true) → τ (w, true) = ((τ (w, true)).1, false) := by
      intro τ h w hw
      exact Prod.ext rfl (h _ hw).1
    ext1 ⟨w, b⟩
    cases b
    · exact e1 w
    · by_cases hw : τ (w, true) = (w, true)
      · by_cases hw' : τ' (w, true) = (w, true)
        · rw [hw, hw']
        · have h3 := side j2 w hw'
          have h4 : τ' ((τ' (w, true)).1, false) = (w, true) := by rw [← h3, j1]
          rw [← e1] at h4
          have h5 := i1 ((τ' (w, true)).1, false)
          rw [h4] at h5
          rw [h5, ← h3]
      · have h3 := side i2 w hw
        have h4 : τ ((τ (w, true)).1, false) = (w, true) := by rw [← h3, i1]
        rw [e1] at h4
        have h5 := j1 ((τ (w, true)).1, false)
        rw [h4] at h5
        rw [h5, ← h3]
  have val : ∀ τ ∈ mats (Bg σ M) ∅, Val σ M (φ τ) := by
    intro τ hτ
    have a := hφ τ hτ
    have ar : ∀ v i, φ τ v = some (some i) → τ (v, false) = ((σ (v, i)).1, true) ∧ v ∈ M ∧
        (σ (v, i)).1 ∈ M := by
      intro v i h
      rcases a v with ⟨a1, _⟩ | ⟨a1, _⟩ | ⟨j, a1, a2, _, a3, a4⟩ <;> rw [h] at a1
      · cases a1
      · cases a1
      · obtain rfl := Option.some.inj (Option.some.inj a1)
        exact ⟨a2, a3, a4⟩
    have di : ∀ v, φ τ v = some none → τ (v, false) = (v, true) ∧ v ∈ M := by
      intro v h
      rcases a v with ⟨a1, _⟩ | ⟨_, a2, a3⟩ | ⟨j, a1, _⟩
      · rw [h] at a1; cases a1
      · exact ⟨a2, a3⟩
      · rw [h] at a1; cases a1
    refine ⟨fun v i h => (ar v i h).2, fun v h => (di v h).2, fun v v' i i' h h' e => ?_,
      fun v v' i h h' e => ?_⟩
    · have := (ar v i h).1
      rw [e, ← (ar v' i' h').1] at this
      exact (Prod.mk.inj (τ.injective this)).1
    · have h1 := (ar v i h).1
      rw [e, ← (di v' h').1] at h1
      have h2 := (Prod.mk.inj (τ.injective h1)).1
      subst h2
      rw [h] at h'; cases h'
  -- the number of matched vertices
  have num : ∀ τ ∈ mats (Bg σ M) ∅, τ.supportFinset.card + 2 * (unm M (φ τ)).card = 2 * M.card := by
    intro τ hτ
    obtain ⟨i1, i2, _⟩ := mem_mats.mp hτ
    set F : Finset V := univ.filter fun v => τ (v, false) ≠ (v, false) with hF
    set G : Finset V := univ.filter fun v => τ (v, true) ≠ (v, true) with hG
    have s1 : τ.supportFinset = F.image (fun v => (v, false)) ∪ G.image (fun v => (v, true)) := by
      ext ⟨v, b⟩
      rw [mem_supportFinset_iff, mem_union, mem_image, mem_image]
      cases b <;> simp [hF, hG]
    have cF : (F.image fun v => (v, false)).card = F.card :=
      card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    have cG : (G.image fun v => (v, true)).card = G.card :=
      card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    have fg : F.card = G.card := by
      refine card_nbij' (fun v => (τ (v, false)).1) (fun v => (τ (v, true)).1) ?_ ?_ ?_ ?_
      · intro v hv
        have h1 := (mem_filter.mp hv).2
        have h2 : τ (v, false) = ((τ (v, false)).1, true) := Prod.ext rfl (i2 _ h1).1
        refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
        rw [← h2, i1] at h
        exact h1 h.symm
      · intro v hv
        have h1 := (mem_filter.mp hv).2
        have h2 : τ (v, true) = ((τ (v, true)).1, false) := Prod.ext rfl (i2 _ h1).1
        refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
        rw [← h2, i1] at h
        exact h1 h.symm
      · intro v hv
        have h1 := (mem_filter.mp hv).2
        have h2 : τ (v, false) = ((τ (v, false)).1, true) := Prod.ext rfl (i2 _ h1).1
        change (τ ((τ (v, false)).1, true)).1 = v
        rw [← h2, i1]
      · intro v hv
        have h1 := (mem_filter.mp hv).2
        have h2 : τ (v, true) = ((τ (v, true)).1, false) := Prod.ext rfl (i2 _ h1).1
        change (τ ((τ (v, true)).1, false)).1 = v
        rw [← h2, i1]
    have hu : M = F ∪ unm M (φ τ) := by
      ext v
      rw [mem_union, unm, mem_filter, mem_filter]
      constructor
      · intro hv
        by_cases h : τ (v, false) = (v, false)
        · right
          refine ⟨hv, ?_⟩
          rcases hφ τ hτ v with ⟨a1, _⟩ | ⟨_, a2, _⟩ | ⟨i, _, a2, _⟩
          · exact a1
          · rw [h] at a2; simp at a2
          · rw [h] at a2; simp at a2
        · exact Or.inl ⟨mem_univ _, h⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact (i2 _ h).2.1
        · exact h
    have hdis : Disjoint F (unm M (φ τ)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have h1 := (mem_filter.mp h1).2
      have h2 := (mem_filter.mp h2).2
      rcases hφ τ hτ v with ⟨_, a2⟩ | ⟨a1, _⟩ | ⟨i, a1, _⟩
      · exact h1 a2
      · rw [h2] at a1; cases a1
      · rw [h2] at a1; cases a1
    have e1 : M.card = F.card + (unm M (φ τ)).card := by
      conv_lhs => rw [hu]
      exact card_union_of_disjoint hdis
    have e2 : τ.supportFinset.card = F.card + G.card := by
      rw [s1, card_union_of_disjoint, cF, cG]
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨v, _, rfl⟩ := mem_image.mp h1
      obtain ⟨w, _, h⟩ := mem_image.mp h2
      simp at h
    omega
  have e : ∀ τ ∈ mats (Bg σ M) ∅, wt t τ = t ^ (2 * M.card) * ((t ^ 2)⁻¹) ^ (unm M (φ τ)).card := by
    intro τ hτ
    rw [wt, ← num τ hτ, pow_add, inv_pow, ← pow_mul, mul_assoc,
      mul_inv_cancel₀ (pow_pos ht _).ne', mul_one]
  rw [Z, sum_congr rfl e, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sum_filter, ← sum_image (f := fun φ : V → Cs d => ((t ^ 2)⁻¹) ^ (unm M φ).card) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun ψ hψ => ?_) fun _ _ _ => by positivity
  obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hψ
  exact mem_filter.mpr ⟨mem_univ _, val τ hτ⟩

/-- The heavy stubs. -/
def Ho (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) : Finset (V × Fin (d + 1)) :=
  univ.filter fun s => s.1 ∈ M ∧ (σ s).1 ∈ M ∧ s.1 ∈ Fl σ M true h ∧ (σ s).1 ∈ Fl σ M false h

/-- The vertices that use an arc which is not heavy. -/
def light (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (φ : V → Cs d) : Finset V :=
  univ.filter fun v => ∃ i, φ v = some (some i) ∧ (v, i) ∉ Ho σ M h

/-- **Few arcs are not heavy.** -/
theorem light_le (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {φ : V → Cs d}
    (hφ : Val σ M φ) : (light σ M h φ).card ≤ 2 * h * (unm M φ).card := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  set u := (unm M φ).card with hu
  let hdv : V → V := fun v => match φ v with
    | some (some i) => (σ (v, i)).1
    | _ => v
  have hdv_eq : ∀ v i, φ v = some (some i) → hdv v = (σ (v, i)).1 := fun v i h => by
    simp only [hdv, h]
  set tails : Finset V := univ.filter fun v => ∃ i, φ v = some (some i) with ht
  have hd_inj : Set.InjOn hdv tails := by
    intro v hv v' hv' e
    obtain ⟨_, i, hi⟩ := mem_filter.mp hv
    obtain ⟨_, i', hi'⟩ := mem_filter.mp hv'
    rw [hdv_eq v i hi, hdv_eq v' i' hi'] at e
    exact h3 v v' i i' hi hi' e
  -- tails whose head has no long walk away from it
  have X : ∀ k, (tails.filter fun v => hdv v ∉ Fl σ M false k).card ≤ k * u := by
    intro k
    induction k with
    | zero => simp [Fl]
    | succ k ih =>
      -- the head is unmatched or a tail
      have hs : (tails.filter fun v => hdv v ∉ Fl σ M false (k + 1)).image hdv ⊆
          unm M φ ∪ tails.filter fun v => hdv v ∉ Fl σ M false k := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        obtain ⟨hv, hv2⟩ := mem_filter.mp hv
        obtain ⟨_, i, hi⟩ := mem_filter.mp hv
        have hM : hdv v ∈ M := by rw [hdv_eq v i hi]; exact (h1 v i hi).2
        rw [mem_union]
        cases hc : φ (hdv v) with
        | none => exact Or.inl (mem_filter.mpr ⟨hM, hc⟩)
        | some c => cases c with
          | none => exact absurd (hdv_eq v i hi).symm (h4 v _ i hi hc)
          | some j =>
            refine Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, j, hc⟩, fun h5 => hv2 ?_⟩)
            rw [hdv_eq _ j hc] at h5
            exact mem_filter.mpr ⟨mem_univ _, j, (h1 _ j hc).2, h5⟩
      rw [← card_image_of_injOn (hd_inj.mono (fun v hv => (mem_filter.mp hv).1))]
      calc _ ≤ _ := card_le_card hs
        _ ≤ u + k * u := (card_union_le _ _).trans (Nat.add_le_add_left ih _)
        _ = _ := by ring
  -- tails that are not heads
  have nh : (tails.filter fun v => v ∉ tails.image hdv).card ≤ u := by
    set di : Finset V := univ.filter fun v => φ v = some none with hdi
    have c1 : (tails.image hdv).card = tails.card := card_image_of_injOn hd_inj
    have hd_M : tails.image hdv ⊆ M := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      obtain ⟨_, i, hi⟩ := mem_filter.mp hv
      rw [hdv_eq v i hi]; exact (h1 v i hi).2
    have di_M : di ⊆ M := fun v hv => h2 v (mem_filter.mp hv).2
    have dj : Disjoint (tails.image hdv) di := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      obtain ⟨_, i, hi⟩ := mem_filter.mp hv
      exact h4 v _ i hi (mem_filter.mp hw').2 (hdv_eq v i hi).symm
    have tail_M : tails ⊆ M := fun v hv => by
      obtain ⟨_, i, hi⟩ := mem_filter.mp hv
      exact (h1 v i hi).1
    have M_eq : M = (tails ∪ di) ∪ unm M φ := by
      ext v
      simp only [mem_union, unm, mem_filter, ht, hdi, mem_univ, true_and]
      constructor
      · intro hv
        cases hc : φ v with
        | none => exact Or.inr ⟨hv, rfl⟩
        | some c => cases c with
          | none => exact Or.inl (Or.inr rfl)
          | some j => exact Or.inl (Or.inl ⟨j, rfl⟩)
      · rintro ((⟨i, h⟩ | h) | ⟨h, _⟩)
        · exact (h1 v i h).1
        · exact h2 v h
        · exact h
    have c2 : M.card ≤ tails.card + di.card + u := by
      conv_lhs => rw [M_eq]
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have c3 : (tails.filter fun v => v ∉ tails.image hdv).card + ((tails.image hdv).card + di.card) ≤
        M.card := by
      rw [← card_union_of_disjoint dj, ← card_union_of_disjoint]
      · refine card_le_card (union_subset ?_ (union_subset hd_M di_M))
        exact (filter_subset _ _).trans tail_M
      · rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨hv, hv2⟩ := mem_filter.mp hv
        rcases mem_union.mp hv' with h5 | h5
        · exact hv2 h5
        · obtain ⟨_, i, hi⟩ := mem_filter.mp hv
          have := (mem_filter.mp h5).2
          rw [hi] at this; cases this
    omega
  -- tails without a long walk to them
  have Y : ∀ k, (tails.filter fun v => v ∉ Fl σ M true k).card ≤ k * u := by
    intro k
    induction k with
    | zero => simp [Fl]
    | succ k ih =>
      have hs : (tails.filter fun v => v ∉ Fl σ M true (k + 1)) ⊆
          (tails.filter fun v => v ∉ tails.image hdv) ∪
            (tails.filter fun v => v ∉ Fl σ M true k).image hdv := by
        intro v hv
        obtain ⟨hv, hv2⟩ := mem_filter.mp hv
        rw [mem_union]
        by_cases h5 : v ∈ tails.image hdv
        · right
          obtain ⟨v', hv', rfl⟩ := mem_image.mp h5
          refine mem_image_of_mem _ (mem_filter.mpr ⟨hv', fun h6 => hv2 ?_⟩)
          obtain ⟨_, i, hi⟩ := mem_filter.mp hv'
          have h7 : (io σ (hdv v', mk true (σ (v', i)).2)).1 = v' := by
            rw [hdv_eq v' i hi]
            change (σ⁻¹ ((σ (v', i)).1, (σ (v', i)).2)).1 = v'
            rw [Prod.mk.eta, inv_ap]
          exact mem_filter.mpr ⟨mem_univ _, (σ (v', i)).2, by rw [h7]; exact (h1 v' i hi).1,
            by rw [h7]; exact h6⟩
        · exact Or.inl (mem_filter.mpr ⟨hv, h5⟩)
      calc _ ≤ _ := card_le_card hs
        _ ≤ u + k * u := (card_union_le _ _).trans (Nat.add_le_add nh (card_image_le.trans ih))
        _ = _ := by ring
  have hs : light σ M h φ ⊆ (tails.filter fun v => hdv v ∉ Fl σ M false h) ∪
      tails.filter fun v => v ∉ Fl σ M true h := by
    intro v hv
    obtain ⟨_, i, hi, h5⟩ := mem_filter.mp hv
    have hvt : v ∈ tails := mem_filter.mpr ⟨mem_univ _, i, hi⟩
    refine mem_union.mpr ?_
    by_cases h6 : v ∈ Fl σ M true h
    · left
      refine mem_filter.mpr ⟨hvt, fun h7 => h5 (mem_filter.mpr ⟨mem_univ _, (h1 v i hi).1, (h1 v i hi).2, h6, ?_⟩)⟩
      rwa [hdv_eq v i hi] at h7
    · exact Or.inr (mem_filter.mpr ⟨hvt, h6⟩)
  calc _ ≤ _ := card_le_card hs
    _ ≤ h * u + h * u := (card_union_le _ _).trans (Nat.add_le_add (X h) (Y h))
    _ = _ := by ring

end
end CubeCount
