import Mathlib

/-! # Sets without conflicts

`VS T conf k`: the `k`-sets of points outside `T` of which no two conflict, if every point conflicts
with at most `3` points. They are many, and at most the expected proportion of them contains a given
set. -/

namespace CubeCount
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (conf : V → Finset V)

/-- The `k`-sets outside `T` without conflicts. -/
def VS (k : ℕ) : Finset (Finset V) :=
  univ.filter fun I => I.card = k ∧ (∀ v ∈ I, v ∉ T) ∧ ∀ v ∈ I, ∀ w ∈ I, v ≠ w → w ∉ conf v

variable {T conf}

theorem mem_VS {k : ℕ} {I : Finset V} : I ∈ VS T conf k ↔
    I.card = k ∧ (∀ v ∈ I, v ∉ T) ∧ ∀ v ∈ I, ∀ w ∈ I, v ≠ w → w ∉ conf v := by simp [VS]

theorem VS_erase {k : ℕ} {I : Finset V} {x : V} (h : I ∈ VS T conf (k + 1)) (hx : x ∈ I) :
    I.erase x ∈ VS T conf k := by
  obtain ⟨h1, h2, h3⟩ := mem_VS.mp h
  exact mem_VS.mpr ⟨by rw [card_erase_of_mem hx, h1]; rfl, fun v hv => h2 v (mem_erase.mp hv).2,
    fun v hv w hw => h3 v (mem_erase.mp hv).2 w (mem_erase.mp hw).2⟩

/-- Adding a point. -/
theorem VS_extend (refl : ∀ v, v ∈ conf v) (symm : ∀ v w, w ∈ conf v → v ∈ conf w)
    (c3 : ∀ v, (conf v).card ≤ 3) (k : ℕ) (𝒜 : Finset (Finset V)) (hA : 𝒜 ⊆ VS T conf k) :
    (Fintype.card V - T.card - 3 * k) * 𝒜.card ≤
      (k + 1) * #{I ∈ VS T conf (k + 1) | ∃ u ∈ I, I.erase u ∈ 𝒜} := by
  classical
  set P : Finset (Σ _ : Finset V, V) := 𝒜.sigma fun I => univ \ (T ∪ I.biUnion conf) with hP
  have cP : (Fintype.card V - T.card - 3 * k) * 𝒜.card ≤ P.card := by
    rw [hP, card_sigma, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun I hI => ?_
    have h1 : (I.biUnion conf).card ≤ k * 3 := by
      rw [← (mem_VS.mp (hA hI)).1]
      exact card_biUnion_le_card_mul _ _ _ fun v _ => c3 v
    have h2 := le_card_sdiff (T ∪ I.biUnion conf) univ
    have h3 := card_union_le T (I.biUnion conf)
    rw [card_univ] at h2
    omega
  refine cP.trans ?_
  set Q : Finset (Σ _ : Finset V, V) :=
    ({I ∈ VS T conf (k + 1) | ∃ u ∈ I, I.erase u ∈ 𝒜}).sigma fun I => I with hQ
  have cQ : Q.card = (k + 1) * #{I ∈ VS T conf (k + 1) | ∃ u ∈ I, I.erase u ∈ 𝒜} := by
    rw [hQ, card_sigma, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun I hI => (mem_VS.mp (mem_filter.mp hI).1).1
  rw [← cQ]
  have new : ∀ x ∈ P, x.1 ∈ 𝒜 ∧ x.2 ∉ T ∧ x.2 ∉ x.1 ∧ ∀ v ∈ x.1, x.2 ∉ conf v := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sigma.mp hx
    have h3 := (mem_sdiff.mp h2).2
    rw [mem_union, not_or, mem_biUnion] at h3
    exact ⟨h1, h3.1, fun h => h3.2 ⟨_, h, refl _⟩, fun v hv h => h3.2 ⟨v, hv, h⟩⟩
  refine card_le_card_of_injOn (fun x => ⟨insert x.2 x.1, x.2⟩) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := new x hx
    obtain ⟨h5, h6, h7⟩ := mem_VS.mp (hA h1)
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_VS.mpr ⟨by rw [card_insert_of_notMem h3, h5], ?_, ?_⟩,
      x.2, mem_insert_self _ _, by rwa [erase_insert h3]⟩, mem_insert_self _ _⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact h2
      · exact h6 v hv
    · intro v hv w hw hvw
      rcases mem_insert.mp hv with rfl | hv <;> rcases mem_insert.mp hw with rfl | hw
      · exact absurd rfl hvw
      · exact fun h => h4 w hw (symm _ _ h)
      · exact h4 v hv
      · exact h7 v hv w hw hvw
  · rintro ⟨I, u⟩ hx ⟨I', u'⟩ hy h
    obtain ⟨_, _, h3, _⟩ := new _ hx
    obtain ⟨_, _, h3', _⟩ := new _ hy
    simp only [Sigma.mk.injEq, heq_eq_eq] at h h3 h3'
    obtain ⟨h4, rfl⟩ := h
    have : I = I' := by rw [← erase_insert h3, h4, erase_insert h3']
    rw [this]

/-- There are many sets without conflicts. -/
theorem VS_card (refl : ∀ v, v ∈ conf v) (symm : ∀ v w, w ∈ conf v → v ∈ conf w)
    (c3 : ∀ v, (conf v).card ≤ 3) {ν k : ℕ} (hν : ν + T.card + 3 * k ≤ Fintype.card V) :
    ν ^ k ≤ k.factorial * (VS T conf k).card := by
  induction k with
  | zero =>
    have : ∅ ∈ VS T conf 0 := mem_VS.mpr ⟨rfl, by simp, by simp⟩
    simpa using card_pos.mpr ⟨_, this⟩
  | succ k ih =>
    have h1 := VS_extend (T := T) refl symm c3 k _ Subset.rfl
    have h2 := card_filter_le (VS T conf (k + 1)) fun I => ∃ u ∈ I, I.erase u ∈ VS T conf k
    calc ν ^ (k + 1) = ν * ν ^ k := pow_succ' _ _
      _ ≤ ν * (k.factorial * (VS T conf k).card) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = k.factorial * (ν * (VS T conf k).card) := by ring
      _ ≤ k.factorial * ((Fintype.card V - T.card - 3 * k) * (VS T conf k).card) := by
          gcongr; omega
      _ ≤ k.factorial * ((k + 1) * (VS T conf (k + 1)).card) := by
          refine Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
      _ = _ := by rw [Nat.factorial_succ]; ring

/-- The sets containing a given set. -/
theorem VS_contain (refl : ∀ v, v ∈ conf v) (symm : ∀ v w, w ∈ conf v → v ∈ conf w)
    (c3 : ∀ v, (conf v).card ≤ 3) {ν k : ℕ} (hν : ν + T.card + 3 * k ≤ Fintype.card V)
    (X : Finset V) : ν ^ X.card * #{I ∈ VS T conf k | X ⊆ I} ≤ k ^ X.card * (VS T conf k).card := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X hx ih =>
    rw [card_insert_of_notMem hx]
    cases k with
    | zero =>
      have : #{I ∈ VS T conf 0 | insert x X ⊆ I} = 0 := by
        rw [card_eq_zero]
        refine filter_eq_empty_iff.mpr fun I hI h => ?_
        have h1 := card_eq_zero.mp (mem_VS.mp hI).1
        rw [h1] at h
        exact notMem_empty _ (h (mem_insert_self _ _))
      rw [this]; simp
    | succ k =>
    set 𝒜 := ({I ∈ VS T conf (k + 1) | insert x X ⊆ I}).image fun I => I.erase x with hA
    have cA : 𝒜.card = #{I ∈ VS T conf (k + 1) | insert x X ⊆ I} := by
      refine card_image_of_injOn fun I hI J hJ h => ?_
      have h1 := (mem_filter.mp hI).2 (mem_insert_self _ _)
      have h2 := (mem_filter.mp hJ).2 (mem_insert_self _ _)
      have h : I.erase x = J.erase x := h
      rw [← insert_erase h1, h, insert_erase h2]
    have h1 := VS_extend (T := T) refl symm c3 k 𝒜 fun J hJ => by
      obtain ⟨I, hI, rfl⟩ := mem_image.mp hJ
      obtain ⟨h1, h2⟩ := mem_filter.mp hI
      exact VS_erase h1 (h2 (mem_insert_self _ _))
    have h2 : #{I ∈ VS T conf (k + 1) | ∃ u ∈ I, I.erase u ∈ 𝒜} ≤
        #{I ∈ VS T conf (k + 1) | X ⊆ I} := by
      refine card_le_card fun J hJ => ?_
      obtain ⟨h3, u, _, h4⟩ := mem_filter.mp hJ
      obtain ⟨I, hI, h5⟩ := mem_image.mp h4
      refine mem_filter.mpr ⟨h3, fun y hy => ?_⟩
      have h6 := (mem_filter.mp hI).2 (mem_insert_of_mem hy)
      have h7 : y ∈ I.erase x := mem_erase.mpr ⟨fun e => hx (e ▸ hy), h6⟩
      rw [h5] at h7
      exact (mem_erase.mp h7).2
    rw [cA] at h1
    calc ν ^ (X.card + 1) * #{I ∈ VS T conf (k + 1) | insert x X ⊆ I}
        = ν ^ X.card * (ν * #{I ∈ VS T conf (k + 1) | insert x X ⊆ I}) := by ring
      _ ≤ ν ^ X.card * ((Fintype.card V - T.card - 3 * k) *
          #{I ∈ VS T conf (k + 1) | insert x X ⊆ I}) := by gcongr; omega
      _ ≤ ν ^ X.card * ((k + 1) * #{I ∈ VS T conf (k + 1) | X ⊆ I}) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
      _ = (k + 1) * (ν ^ X.card * #{I ∈ VS T conf (k + 1) | X ⊆ I}) := by ring
      _ ≤ (k + 1) * ((k + 1) ^ X.card * (VS T conf (k + 1)).card) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The average of a sum over subsets. -/
theorem VS_average (refl : ∀ v, v ∈ conf v) (symm : ∀ v w, w ∈ conf v → v ∈ conf w)
    (c3 : ∀ v, (conf v).card ≤ 3) {ν k : ℕ} (hν0 : 0 < ν)
    (hν : ν + T.card + 3 * k ≤ Fintype.card V) {Θ : Type*} (S : Finset Θ) (X : Θ → Finset V) :
    (∑ I ∈ VS T conf k, #{θ ∈ S | X θ ⊆ I} : ℝ) ≤
      (∑ θ ∈ S, ((k : ℝ) / ν) ^ (X θ).card) * (VS T conf k).card := by
  have h1 : (∑ I ∈ VS T conf k, #{θ ∈ S | X θ ⊆ I} : ℝ) =
      ∑ θ ∈ S, (#{I ∈ VS T conf k | X θ ⊆ I} : ℝ) := by
    exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := VS T conf k) (t := S)
      fun I θ => X θ ⊆ I
  rw [h1, sum_mul]
  refine sum_le_sum fun θ _ => ?_
  have h2 := VS_contain refl symm c3 hν (X θ)
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν0
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast h2

end CubeCount
