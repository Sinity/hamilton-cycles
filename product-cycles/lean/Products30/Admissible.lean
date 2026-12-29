import Products30.Signed

/-!
# Signed weights on an admissible graph: the lemma for all graphs
-/

set_option linter.unusedSectionVars false

namespace ProductCycles
open Finset SimpleGraph

namespace Rooted
variable {V : Type*} (t : Rooted V) [Fintype V] [DecidableEq V] (q : V)

/-- Every entry is a tree weight, or `tot / 2`, or zero. -/
theorem Z_cases (hq : t.tot = 0 ∨ q ≠ t.root ∧ t.sg q = 1) (i j : V) :
    (i ≠ t.root ∧ t.par i = j ∧ t.Z q i j = t.z q i) ∨
    (j ≠ t.root ∧ t.par j = i ∧ t.Z q i j = t.z q j) ∨
    (q ≠ t.root ∧ t.sg q = 1 ∧ (i = t.root ∧ j = q ∨ i = q ∧ j = t.root) ∧
      t.Z q i j = t.tot / 2) ∨ t.Z q i j = 0 := by
  classical
  have hsr : t.sg t.root = 1 := by simp [sg, t.dep_root]
  have key : ∀ i, i ≠ t.root → t.tot / 2 * ((if i = t.root ∧ t.par i = q then (1 : ℝ) else 0) +
      if i = q ∧ t.par i = t.root then 1 else 0) = 0 := by
    intro i hi
    rcases hq with h | ⟨h1, h2⟩
    · rw [h]; simp
    · have : ¬ (i = q ∧ t.par i = t.root) := by
        rintro ⟨rfl, h⟩
        have := t.sg_par hi
        rw [h, hsr, h2] at this; norm_num at this
      simp [hi, this]
  by_cases h1 : i ≠ t.root ∧ t.par i = j
  · refine Or.inl ⟨h1.1, h1.2, ?_⟩
    obtain ⟨hi, rfl⟩ := h1
    have : ¬ (t.par i ≠ t.root ∧ t.par (t.par i) = i) := by
      rintro ⟨a, b⟩
      have := t.dep_par _ a
      have := t.dep_par _ hi
      rw [b] at *; omega
    unfold Z
    rw [key i hi]; simp [hi, this]
  by_cases h2 : j ≠ t.root ∧ t.par j = i
  · refine Or.inr (Or.inl ⟨h2.1, h2.2, ?_⟩)
    obtain ⟨hj, rfl⟩ := h2
    unfold Z
    have := key j hj
    simp only [and_comm (a := t.par j = t.root) (b := j = q), and_comm (a := t.par j = q)
      (b := j = t.root)]
    rw [add_comm (ite _ _ _) (ite (j = t.root ∧ _) _ _), this]
    simp only [h1, hj, ne_eq, not_false_iff, true_and, ite_true, ite_false, zero_add, add_zero]
  refine Or.inr (Or.inr ?_)
  rcases hq with h | ⟨hq1, hq2⟩
  · right; unfold Z; simp only [h1, h2, h, ite_false]; ring
  · by_cases h3 : i = t.root ∧ j = q
    · refine Or.inl ⟨hq1, hq2, Or.inl h3, ?_⟩
      have : ¬ (i = q ∧ j = t.root) := fun h => hq1 (h.1.symm.trans h3.1)
      unfold Z; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right this]; ring
    by_cases h4 : i = q ∧ j = t.root
    · refine Or.inl ⟨hq1, hq2, Or.inr h4, ?_⟩
      unfold Z; simp only [h1, h2, h3, ite_false]; rw [ite_eq_left h4]; ring
    · right; unfold Z; simp only [h1, h2, h3, h4, ite_false]; ring

theorem S_int (v : V) : ∃ k : ℤ, t.S v = k := by
  have h : ∀ v, t.sg v = (((-1 : ℤ) ^ t.dep v : ℤ) : ℝ) := fun v => by simp [sg]
  exact ⟨(-1) ^ t.dep v * ∑ w ∈ t.down v, (-1) ^ t.dep w, by simp only [S, h]; push_cast; rfl⟩

theorem tot_int : ∃ k : ℤ, t.tot = k := by rw [← S_root]; exact t.S_int _

theorem z_half (v : V) : ∃ k : ℤ, t.z q v = k / 2 := by
  obtain ⟨a, ha⟩ := t.S_int v
  obtain ⟨b, hb⟩ := t.tot_int
  unfold z be
  rcases t.sg_cases v with h | h <;> split_ifs
  · exact ⟨2 * a - b, by rw [ha, hb, h]; push_cast; ring⟩
  · exact ⟨2 * a, by rw [ha]; push_cast; ring⟩
  · exact ⟨2 * a + b, by rw [ha, hb, h]; push_cast; ring⟩
  · exact ⟨2 * a, by rw [ha]; push_cast; ring⟩

theorem z_small {m : ℕ} (hm : 10 ≤ m) (hk : Fintype.card V ≤ m)
    (hq : t.tot = 0 ∨ q ≠ t.root ∧ t.sg q = 1) {v : V} (hv : v ≠ t.root) :
    |t.z q v| ≤ m - 5 := by
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (Fintype.card V : ℝ) ≤ m := by exact_mod_cast hk
  have key : t.z q v = t.S v - t.sg v * (t.tot / 2) → |t.z q v| ≤ m - 5 := by
    intro h
    have h1 := t.S_abs v
    have h2 := t.S_compl_abs v
    rw [h]
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  by_cases hd : q ∈ t.down v
  · exact key (by simp [z, be, hd])
  · rcases hq with h | ⟨h1, h2⟩
    · exact key (by simp [z, h])
    · have h3 : (t.N v : ℝ) + 3 ≤ Fintype.card V := by exact_mod_cast t.N_le q hv h1 h2 hd
      have h4 : t.z q v = t.S v := by simp [z, be, hd]
      rw [h4]
      rcases le_max_iff.1 (t.S_abs' v) with h | h <;> linarith

theorem tot_small {m : ℕ} (hm : 10 ≤ m) (hk : Fintype.card V ≤ m) : |t.tot / 2| ≤ m - 5 := by
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (Fintype.card V : ℝ) ≤ m := by exact_mod_cast hk
  have h1 := t.S_abs t.root
  rw [S_root] at h1
  have h2 : (t.N t.root : ℝ) = Fintype.card V := by rw [N, down_root, card_univ]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem Z_small {m : ℕ} (hm : 10 ≤ m) (hk : Fintype.card V ≤ m)
    (hq : t.tot = 0 ∨ q ≠ t.root ∧ t.sg q = 1) (i j : V) : |t.Z q i j| ≤ m - 5 := by
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast hm
  rcases t.Z_cases q hq i j with ⟨h, -, e⟩ | ⟨h, -, e⟩ | ⟨-, -, -, e⟩ | e <;> rw [e]
  · exact t.z_small q hm hk hq h
  · exact t.z_small q hm hk hq h
  · exact t.tot_small hm hk
  · rw [abs_zero]; linarith

theorem Z_half (hq : t.tot = 0 ∨ q ≠ t.root ∧ t.sg q = 1) (i j : V) :
    ∃ k : ℤ, t.Z q i j = k / 2 := by
  rcases t.Z_cases q hq i j with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | e <;> rw [e]
  · exact t.z_half q _
  · exact t.z_half q _
  · obtain ⟨b, hb⟩ := t.tot_int
    exact ⟨b, by rw [hb]⟩
  · exact ⟨0, by simp⟩

end Rooted

/-- A connected graph with a chosen root as a rooted tree. -/
theorem exists_rooted {V : Type*} {T : SimpleGraph V} (hT : T.Connected) (ρ : V) :
    ∃ t : Rooted V, t.root = ρ ∧ t.dep = T.dist ρ ∧ ∀ v, v ≠ ρ → T.Adj (t.par v) v := by
  obtain ⟨par, h⟩ := exists_parent hT ρ
  refine ⟨⟨ρ, par, T.dist ρ, dist_self, fun v hv => ?_⟩, rfl, rfl, fun v hv => (h v hv).1⟩
  have h1 := hT.dist_triangle (u := ρ) (v := par v) (w := v)
  rw [dist_eq_one_iff_adj.2 (h v hv).1] at h1
  have := (h v hv).2
  omega

/-- Lemma `signed` of the paper. -/
theorem signed_weights {V : Type*} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    (hF : F.Connected) (hA : Admissible F) {m : ℕ} (hm : 5 ≤ m) (hk : Fintype.card V ≤ m) :
    ∃ z : V → V → ℝ, (∀ i j, z i j = z j i) ∧ (∀ i j, z i j ≠ 0 → F.Adj i j) ∧
      (∀ i, ∑ j, z i j = 1) ∧ (∀ i, ∑ j, |z i j| ≤ 2 * m - 7) ∧
      (∀ i j, ∃ k : ℤ, z i j = k / 2) ∧ (10 ≤ m → ∀ i j, |z i j| ≤ m - 5) := by
  classical
  obtain ⟨T, hTF, hT⟩ := hF.exists_isTree_le
  -- the signs of a rooted spanning tree agree with a 2-colouring
  have sign : ∀ (c : T.Coloring Bool) (t : Rooted V), t.dep = T.dist t.root → ∀ v,
      t.sg v = if c v = c t.root then 1 else -1 := by
    intro c t ht v
    obtain ⟨p, hp⟩ := (hT.connected.preconnected t.root v).exists_walk_length_eq_dist
    have := c.even_length_iff_congr p
    rw [hp, ← ht] at this
    unfold Rooted.sg
    by_cases h : c v = c t.root
    · rw [ite_eq_left h, Even.neg_one_pow (this.2 (by rw [h]))]
    · rw [ite_eq_right h, Odd.neg_one_pow]
      rw [← Nat.not_even_iff_odd, this]
      exact fun h' => h (Bool.eq_iff_iff.2 h'.symm)
  have adjT : ∀ (t : Rooted V) q, (∀ v, v ≠ t.root → T.Adj (t.par v) v) →
      (t.tot = 0 ∨ q ≠ t.root ∧ t.sg q = 1) → (q ≠ t.root → t.sg q = 1 → F.Adj t.root q) →
      ∀ i j, t.Z q i j ≠ 0 → F.Adj i j := by
    intro t q h1 h2 h3 i j h
    rcases t.Z_cases q h2 i j with ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨a, b, c, -⟩ | e
    · exact hTF (h1 i a).symm
    · exact hTF (h1 j a)
    · rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h3 a b
      · exact (h3 a b).symm
    · exact absurd e h
  rcases hA with hA | ⟨s, s', hs, hu, hc⟩
  · -- an edge between two vertices of the same colour
    have c : T.Coloring Bool := hT.colorable_two.toColoring (by simp)
    obtain ⟨a, b, hab, hcab⟩ : ∃ a b, F.Adj a b ∧ c a = c b := by
      by_contra! h
      exact hA (SimpleGraph.Coloring.colorable (Coloring.mk c fun {a b} hab => h a b hab) |>.mono
        (by simp))
    obtain ⟨t, rfl, t2, t3⟩ := exists_rooted hT.connected a
    have hsq : t.sg b = 1 := by rw [sign c t t2, ite_eq_left hcab.symm]
    have hq : t.tot = 0 ∨ b ≠ t.root ∧ t.sg b = 1 := Or.inr ⟨hab.ne.symm, hsq⟩
    exact ⟨t.Z b, t.Z_symm b, adjT t b t3 hq (fun _ _ => hab), t.Z_sum b (Or.inr hsq),
      t.Z_abs_odd b hm hk hab.ne.symm hsq, t.Z_half b hq, fun h => t.Z_small b h hk hq⟩
  · obtain ⟨ρ⟩ := hF.nonempty
    obtain ⟨t, rfl, t2, t3⟩ := exists_rooted hT.connected ρ
    have hdisj : Disjoint s s' := by exact_mod_cast hs.disjoint
    have hin : ∀ v, v ∈ s ∨ v ∈ s' := fun v => by
      rw [← mem_union, hu]; exact mem_univ _
    have hs' : ∀ v, v ∈ s' ↔ v ∉ s := fun v =>
      ⟨fun h h' => Finset.disjoint_left.1 hdisj h' h, fun h => (hin v).resolve_left h⟩
    let c : T.Coloring Bool := Coloring.mk (fun v => decide (v ∈ s)) fun {a b} hab => by
      rcases hs.mem_of_adj (hTF hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := (hs' b).1 (by exact_mod_cast h2)
        have h1 : a ∈ s := by exact_mod_cast h1
        simp [h1, this]
      · have := (hs' a).1 (by exact_mod_cast h1)
        have h2 : b ∈ s := by exact_mod_cast h2
        simp [h2, this]
    have h0 : t.tot = 0 := by
      have e : ∀ v, t.sg v = (if t.root ∈ s then 1 else -1) *
          ((if v ∈ s then 1 else 0) - (if v ∈ s' then 1 else 0)) := fun v => by
        rw [sign c t t2]
        simp only [c, hs']
        change (if decide (v ∈ s) = decide (t.root ∈ s) then (1 : ℝ) else -1) = _
        by_cases h1 : v ∈ s <;> by_cases h2 : t.root ∈ s <;> simp [h1, h2]
      rw [Rooted.tot, sum_congr rfl fun v _ => e v, ← mul_sum, sum_sub_distrib]
      simp [hc]
    have hq : t.tot = 0 ∨ t.root ≠ t.root ∧ t.sg t.root = 1 := Or.inl h0
    refine ⟨t.Z t.root, t.Z_symm _, adjT t _ t3 hq (fun h => absurd rfl h), t.Z_sum _ (Or.inl h0),
      fun i => (t.Z_abs_balanced _ h0 i).trans ?_, t.Z_half _ hq, fun h => t.Z_small _ h hk hq⟩
    have e : Fintype.card V = s.card + s'.card := by
      rw [← card_union_of_disjoint hdisj, hu, card_univ]
    have : Fintype.card V + 6 ≤ 2 * m := by omega
    have : (Fintype.card V : ℝ) + 6 ≤ 2 * m := by exact_mod_cast this
    linarith

end ProductCycles
