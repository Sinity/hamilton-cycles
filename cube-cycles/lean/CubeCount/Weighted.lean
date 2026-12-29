import CubeCount.Bregman

/-! # Brègman's theorem with a weight for opposite pairs

In a bipartite graph in which two rows have at most two common neighbours, call two edges `(i, σ i)`,
`(j, σ j)` of a perfect matching opposite if `i ~ σ j` and `j ~ σ i`. `weighted_bregman`: the sum of
`exp (#opposite pairs / D)` over all perfect matchings is at most
`exp (∑ i, g (r i))`, `g r = log ((r+2)!/2) / r`, `r i` the degrees, `r i ≤ D`. -/

namespace CubeCount
open Finset

/-- `log ((r+2)!/2) / r`. -/
noncomputable def g (r : ℕ) : ℝ := Real.log ((r + 2).factorial / 2) / r

theorem mul_g (r : ℕ) : r * g r = Real.log ((r + 2).factorial / 2) := by
  rcases r.eq_zero_or_pos with rfl | h
  · simp [Nat.factorial]
  · rw [g, mul_div_cancel₀]
    exact_mod_cast h.ne'

theorem g_step (r : ℕ) : Real.log (r + 1 + 2) + r * g r = (r + 1 : ℕ) * g (r + 1) := by
  have hf : (0 : ℝ) < (r + 2).factorial := by exact_mod_cast (r + 2).factorial_pos
  rw [mul_g, mul_g, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  rw [show r + 1 + 2 = (r + 2) + 1 by ring, Nat.factorial_succ (r + 2)]
  push_cast
  ring

/-- The log-sum inequality. -/
theorem log_sum' {κ : Type*} (s : Finset κ) (t a : κ → ℝ) (h : ∀ k ∈ s, 0 ≤ t k)
    (ha : ∀ k ∈ s, 0 < a k) :
    (∑ k ∈ s, t k) * Real.log (∑ k ∈ s, t k) ≤
      (∑ k ∈ s, t k) * Real.log (∑ k ∈ s, a k) + ∑ k ∈ s, t k * (Real.log (t k) - Real.log (a k)) := by
  set T := ∑ k ∈ s, t k with hT
  set S := ∑ k ∈ s, a k with hS
  rcases (sum_nonneg h).eq_or_lt with h0 | hpos
  · have : ∀ k ∈ s, t k = 0 := (sum_eq_zero_iff_of_nonneg h).mp h0.symm
    rw [← hT] at h0
    rw [← h0, sum_congr rfl fun k hk => by rw [this k hk, zero_mul]]
    simp
  · rw [← hT] at hpos
    have hs : s.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      simp [hT, hn] at hpos
    have hS0 : 0 < S := sum_pos ha hs
    have key : ∀ k ∈ s, t k * (Real.log T - Real.log S) + t k - a k * (T / S) ≤
        t k * (Real.log (t k) - Real.log (a k)) := by
      intro k hk
      have hak := ha k hk
      rcases (h k hk).eq_or_lt with h1 | h1
      · rw [← h1]; simp; positivity
      · have h2 := Real.log_le_sub_one_of_pos (show 0 < a k * T / (S * t k) by positivity)
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hak.ne' hpos.ne',
          Real.log_mul hS0.ne' h1.ne'] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 h1.le
        have h4 : t k * (a k * T / (S * t k) - 1) = a k * (T / S) - t k := by field_simp
        rw [h4] at h3
        linarith
    have h5 := sum_le_sum key
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← hT, ← hS] at h5
    have h6 : S * (T / S) = T := by field_simp
    rw [h6] at h5
    linarith

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (adj : ι → κ → Prop) [∀ i k, Decidable (adj i k)]

/-- Ordered pairs of opposite edges with both rows in `A`. -/
def opp (A : Finset ι) (σ : ι ≃ κ) : ℕ :=
  #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ adj p.1 (σ p.2) ∧ adj p.2 (σ p.1)}

/-- Perfect matchings that agree with `σ₀` on `A`. -/
def ext (A : Finset ι) (σ₀ : ι ≃ κ) : Finset (ι ≃ κ) :=
  univ.filter fun σ => (∀ i, adj i (σ i)) ∧ ∀ i ∈ A, σ i = σ₀ i

/-- The neighbours of a row that are not used by `A`. -/
def free (A : Finset ι) (σ₀ : ι ≃ κ) (i : ι) : Finset κ :=
  univ.filter fun k => adj i k ∧ ∀ j ∈ A, σ₀ j ≠ k

variable {adj}

theorem mem_ext {A : Finset ι} {σ₀ σ : ι ≃ κ} :
    σ ∈ ext adj A σ₀ ↔ (∀ i, adj i (σ i)) ∧ ∀ i ∈ A, σ i = σ₀ i := by simp [ext]

theorem mem_free {A : Finset ι} {σ₀ : ι ≃ κ} {i : ι} {k : κ} :
    k ∈ free adj A σ₀ i ↔ adj i k ∧ ∀ j ∈ A, σ₀ j ≠ k := by simp [free]

theorem apply_mem_free {A : Finset ι} {σ₀ σ : ι ≃ κ} (h : σ ∈ ext adj A σ₀) {i : ι} (hi : i ∉ A) :
    σ i ∈ free adj A σ₀ i := by
  obtain ⟨h1, h2⟩ := mem_ext.mp h
  refine mem_free.mpr ⟨h1 i, fun j hj e => hi ?_⟩
  rw [← h2 j hj] at e
  rwa [← σ.injective e]

/-- The number of opposite edges in `A` for a new edge. -/
def crossing (adj : ι → κ → Prop) [∀ i k, Decidable (adj i k)] (A : Finset ι) (σ₀ : ι ≃ κ)
    (i : ι) (k : κ) : ℕ := #{j ∈ A | adj i (σ₀ j) ∧ adj j k}

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem opp_insert {A : Finset ι} {σ₀ σ : ι ≃ κ} {i : ι} (hi : i ∉ A) (h : ∀ j ∈ A, σ j = σ₀ j) :
    opp adj (insert i A) σ = opp adj A σ₀ + 2 * crossing adj A σ₀ i (σ i) := by
  have e : (insert i A ×ˢ insert i A).filter
      (fun p => p.1 ≠ p.2 ∧ adj p.1 (σ p.2) ∧ adj p.2 (σ p.1)) =
      (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ adj p.1 (σ₀ p.2) ∧ adj p.2 (σ₀ p.1)) ∪
      ((A.filter fun j => adj i (σ₀ j) ∧ adj j (σ i)).image (fun j => (i, j)) ∪
      (A.filter fun j => adj i (σ₀ j) ∧ adj j (σ i)).image fun j => (j, i)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | ha, rfl | hb⟩, h1, h2, h3⟩
      · exact absurd rfl h1
      · exact Or.inr (Or.inl ⟨b, ⟨hb, by rw [← h b hb]; exact h2, h3⟩, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, ⟨ha, by rw [← h a ha]; exact h3, h2⟩, rfl, rfl⟩)
      · exact Or.inl ⟨⟨ha, hb⟩, h1, by rw [← h b hb]; exact h2, by rw [← h a ha]; exact h3⟩
    · rintro (⟨⟨ha, hb⟩, h1, h2, h3⟩ | ⟨j, ⟨hj, h2, h3⟩, h4, h5⟩ | ⟨j, ⟨hj, h2, h3⟩, h4, h5⟩)
      · exact ⟨⟨Or.inr ha, Or.inr hb⟩, h1, by rw [h b hb]; exact h2, by rw [h a ha]; exact h3⟩
      · subst h4 h5
        exact ⟨⟨Or.inl rfl, Or.inr hj⟩, fun e => hi (e ▸ hj), by rw [h j hj]; exact h2, h3⟩
      · subst h4 h5
        exact ⟨⟨Or.inr hj, Or.inl rfl⟩, fun e => hi (e ▸ hj), h3, by rw [h j hj]; exact h2⟩
  rw [opp, e, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2,
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, opp, crossing]
  · ring
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨j, hj, e1⟩ := mem_image.mp h1
    obtain ⟨j', hj', e2⟩ := mem_image.mp h2
    rw [Prod.mk.injEq] at e1 e2
    exact hi (by rw [e1.1, ← e2.1]; exact (mem_filter.mp hj').1)
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have h3 := mem_product.mp (mem_filter.mp h1).1
    rcases mem_union.mp h2 with h2 | h2
    · obtain ⟨j', hj', e2⟩ := mem_image.mp h2
      rw [Prod.mk.injEq] at e2
      exact hi (e2.1 ▸ h3.1)
    · obtain ⟨j', hj', e2⟩ := mem_image.mp h2
      rw [Prod.mk.injEq] at e2
      exact hi (e2.2 ▸ h3.2)

/-- The sum of the weights `exp (c / D)` over the free neighbours is at most `r + 2`. -/
theorem sum_weight_le {D : ℕ} (hD : 0 < D) (hrow : ∀ i, #{k | adj i k} ≤ D)
    (hco : ∀ i j, i ≠ j → #{k | adj i k ∧ adj j k} ≤ 2) {A : Finset ι} {σ₀ : ι ≃ κ}
    (h0 : ∀ i, adj i (σ₀ i)) {i : ι} (hi : i ∉ A) :
    ∑ k ∈ free adj A σ₀ i, Real.exp (crossing adj A σ₀ i k / D) ≤ (free adj A σ₀ i).card + 2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have c1 : ∀ k, crossing adj A σ₀ i k ≤ D := by
    intro k
    refine le_trans ?_ (hrow i)
    refine card_le_card_of_injOn σ₀ (fun j hj => ?_) σ₀.injective.injOn
    simpa using (mem_filter.mp hj).2.1
  have c2 : ∑ k ∈ free adj A σ₀ i, crossing adj A σ₀ i k ≤ D := by
    simp only [crossing, card_filter]
    rw [sum_comm]
    have : ∀ j ∈ A, ∑ k ∈ free adj A σ₀ i, (if adj i (σ₀ j) ∧ adj j k then 1 else 0) ≤
        if adj i (σ₀ j) then 1 else 0 := by
      intro j hj
      by_cases h1 : adj i (σ₀ j)
      · simp only [h1, true_and, ite_true]
        rw [← card_filter]
        have h2 : insert (σ₀ j) ((free adj A σ₀ i).filter fun k => adj j k) ⊆
            univ.filter fun k => adj i k ∧ adj j k := by
          intro k hk
          rcases mem_insert.mp hk with rfl | hk
          · simp [h1, h0 j]
          · obtain ⟨a, b⟩ := mem_filter.mp hk
            simp [(mem_free.mp a).1, b]
        have h3 := (card_le_card h2).trans (hco i j fun e => hi (e ▸ hj))
        rw [card_insert_of_notMem] at h3
        · omega
        · intro h
          exact (mem_free.mp (mem_filter.mp h).1).2 j hj rfl
      · simp [h1]
    refine (sum_le_sum this).trans ?_
    rw [← card_filter]
    refine le_trans ?_ (hrow i)
    refine card_le_card_of_injOn σ₀ (fun j hj => ?_) σ₀.injective.injOn
    simpa using (mem_filter.mp hj).2
  have e : ∀ k, Real.exp (crossing adj A σ₀ i k / D) ≤ 1 + 2 * (crossing adj A σ₀ i k / D) := by
    intro k
    have h1 : (crossing adj A σ₀ i k : ℝ) / D ≤ 1 := by
      rw [div_le_one hD']; exact_mod_cast c1 k
    have h2 : (0 : ℝ) ≤ crossing adj A σ₀ i k / D := by positivity
    generalize (crossing adj A σ₀ i k : ℝ) / D = x at h1 h2
    have h3 := Real.exp_bound' h2 h1 (n := 2) (by norm_num)
    simp [sum_range_succ, Nat.factorial] at h3
    nlinarith
  refine (sum_le_sum fun k _ => e k).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, ← sum_div]
  have : (∑ k ∈ free adj A σ₀ i, (crossing adj A σ₀ i k : ℝ)) / D ≤ 1 := by
    rw [div_le_one hD']; exact_mod_cast c2
  linarith

/-- **Weighted Brègman**, with the rows in `A` fixed. -/
theorem weighted_aux {D : ℕ} (hD : 0 < D) (hrow : ∀ i, #{k | adj i k} ≤ D)
    (hco : ∀ i j, i ≠ j → #{k | adj i k ∧ adj j k} ≤ 2) (n : ℕ) :
    ∀ (A : Finset ι) (σ₀ : ι ≃ κ), Aᶜ.card = n → (∀ i, adj i (σ₀ i)) →
    Real.log (∑ σ ∈ ext adj A σ₀, Real.exp (opp adj univ σ / (2 * D))) ≤
      opp adj A σ₀ / (2 * D) + ∑ i ∈ Aᶜ, g (free adj A σ₀ i).card := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  induction n with
  | zero =>
    intro A σ₀ hA h0
    have hA' : A = univ := by simpa using hA
    subst hA'
    have : ext adj univ σ₀ = {σ₀} := by
      ext σ
      rw [mem_ext, mem_singleton]
      exact ⟨fun h => Equiv.ext fun i => h.2 i (mem_univ i), by
        rintro rfl; exact ⟨h0, fun _ _ => rfl⟩⟩
    rw [this, sum_singleton, Real.log_exp]
    simp
  | succ n ih =>
    intro A σ₀ hA h0
    set E := ext adj A σ₀ with hE
    set wt : (ι ≃ κ) → ℝ := fun σ => Real.exp (opp adj univ σ / (2 * D)) with hwt
    have wt0 : ∀ σ, 0 < wt σ := fun σ => Real.exp_pos _
    have hσ₀ : σ₀ ∈ E := mem_ext.mpr ⟨h0, fun _ _ => rfl⟩
    set N := ∑ σ ∈ E, wt σ with hN
    have hN0 : 0 < N := sum_pos (fun σ _ => wt0 σ) ⟨σ₀, hσ₀⟩
    set F := free adj A σ₀ with hF
    set t : ι → κ → ℝ := fun i k => ∑ σ ∈ E with σ i = k, wt σ with ht
    have hsum : ∀ i ∉ A, ∀ f : κ → ℝ, ∑ k ∈ F i, t i k * f k = ∑ σ ∈ E, wt σ * f (σ i) := by
      intro i hi f
      rw [← sum_fiberwise_of_maps_to (s := E) (t := F i) (g := fun σ => σ i)
        (fun σ hσ => apply_mem_free hσ hi)]
      refine sum_congr rfl fun k _ => ?_
      rw [ht, sum_mul]
      exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
    have hsumN : ∀ i ∉ A, ∑ k ∈ F i, t i k = N := by
      intro i hi
      simpa using hsum i hi fun _ => 1
    -- the minors
    have minor : ∀ i ∉ A, ∀ k ∈ F i, t i k * (Real.log (t i k) -
        Real.log (Real.exp (crossing adj A σ₀ i k / D))) ≤
        t i k * (opp adj A σ₀ / (2 * D) + ∑ j ∈ Aᶜ.erase i, g ((F j).erase k).card) := by
      intro i hi k hk
      rcases (E.filter fun σ => σ i = k).eq_empty_or_nonempty with h1 | ⟨σ₁, h1⟩
      · simp [ht, h1]
      refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun σ _ => (wt0 σ).le)
      obtain ⟨h2, h3⟩ := mem_filter.mp h1
      obtain ⟨h4, h5⟩ := mem_ext.mp h2
      have h6 : E.filter (fun σ => σ i = k) = ext adj (insert i A) σ₁ := by
        ext σ
        rw [mem_filter, mem_ext, mem_ext, and_assoc]
        refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h => ⟨fun j hj => ?_, ?_⟩⟩
        · rcases mem_insert.mp hj with rfl | hj
          · rw [h.2, h3]
          · rw [h.1 j hj, h5 j hj]
        · rw [h j (mem_insert_of_mem hj), h5 j hj]
        · rw [h i (mem_insert_self _ _), h3]
      have h7 := ih (insert i A) σ₁ (by
        rw [compl_insert, card_erase_of_mem (mem_compl.mpr hi), hA]; rfl) h4
      rw [← h6, opp_insert hi h5, h3, compl_insert] at h7
      have h8 : ∑ j ∈ Aᶜ.erase i, g (free adj (insert i A) σ₁ j).card =
          ∑ j ∈ Aᶜ.erase i, g ((F j).erase k).card := by
        refine sum_congr rfl fun j _ => ?_
        congr 2
        ext l
        rw [mem_free, mem_erase, mem_free]
        constructor
        · rintro ⟨a, b⟩
          exact ⟨fun e => b i (mem_insert_self _ _) (by rw [h3, e]), a, fun j' hj' => by
            rw [← h5 j' hj']; exact b j' (mem_insert_of_mem hj')⟩
        · rintro ⟨a, b, c⟩
          refine ⟨b, fun j' hj' => ?_⟩
          rcases mem_insert.mp hj' with rfl | hj'
          · rw [h3]; exact fun e => a e.symm
          · rw [h5 j' hj']; exact c j' hj'
      rw [h8] at h7
      rw [Real.log_exp]
      have h9 : ((opp adj A σ₀ + 2 * crossing adj A σ₀ i k : ℕ) : ℝ) / (2 * D) =
          opp adj A σ₀ / (2 * D) + crossing adj A σ₀ i k / D := by
        push_cast; field_simp
      rw [h9] at h7
      change Real.log (∑ σ ∈ E with σ i = k, wt σ) - _ ≤ _
      linarith
    have row : ∀ i ∈ Aᶜ, N * Real.log N ≤ N * Real.log ((F i).card + 2) +
        (N * (opp adj A σ₀ / (2 * D)) +
          ∑ σ ∈ E, wt σ * ∑ j ∈ Aᶜ.erase i, g ((F j).erase (σ i)).card) := by
      intro i hi
      have hi' := mem_compl.mp hi
      have h1 := log_sum' (F i) (t i) (fun k => Real.exp (crossing adj A σ₀ i k / D))
        (fun k _ => sum_nonneg fun σ _ => (wt0 σ).le) fun k _ => Real.exp_pos _
      rw [hsumN i hi'] at h1
      refine h1.trans (add_le_add ?_ ((sum_le_sum (minor i hi')).trans_eq ?_))
      · refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_
          (sum_weight_le hD hrow hco h0 hi')) hN0.le
        exact sum_pos (fun k _ => Real.exp_pos _) ⟨σ₀ i, apply_mem_free hσ₀ hi'⟩
      · simp only [mul_add, sum_add_distrib]
        rw [← sum_mul, hsumN i hi']
        congr 1
        exact hsum i hi' fun k => ∑ j ∈ Aᶜ.erase i, g ((F j).erase k).card
    -- one matching
    have one : ∀ σ ∈ E, ∑ i ∈ Aᶜ, Real.log ((F i).card + 2) +
        ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ.erase i, g ((F j).erase (σ i)).card =
          (n + 1) * ∑ i ∈ Aᶜ, g (F i).card := by
      intro σ hσ
      rw [sum_comm' (s := Aᶜ) (t := fun i => Aᶜ.erase i) (t' := Aᶜ)
        (s' := fun i => Aᶜ.erase i) (by
          intro a b; simp only [mem_erase]; tauto), ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_compl.mp hi
      have hei : σ i ∈ F i := apply_mem_free hσ hi'
      -- the free columns are the images of the free rows
      have hcol : ∀ k ∈ F i, σ.symm k ∈ Aᶜ := by
        intro k hk
        rw [mem_compl]
        intro h
        refine (mem_free.mp hk).2 _ h ?_
        rw [← (mem_ext.mp hσ).2 _ h, Equiv.apply_symm_apply]
      have hFi : F i = (Aᶜ.filter fun j => σ j ∈ F i).map σ.toEmbedding := by
        ext k
        rw [mem_map_equiv, mem_filter, Equiv.apply_symm_apply]
        exact ⟨fun h => ⟨hcol k h, h⟩, fun h => h.2⟩
      have hcard : (Aᶜ.filter fun j => σ j ∈ F i).card = (F i).card := by
        conv_rhs => rw [hFi, card_map]
      rw [← sum_filter_add_sum_filter_not (Aᶜ.erase i) fun j => σ j ∈ F i]
      have h4 : ∑ j ∈ Aᶜ.erase i with σ j ∈ F i, g ((F i).erase (σ j)).card =
          ((F i).card - 1 : ℕ) * g ((F i).card - 1) := by
        rw [sum_congr rfl fun j hj => by rw [card_erase_of_mem (mem_filter.mp hj).2], sum_const,
          nsmul_eq_mul, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hi, hei⟩), hcard]
      have h5 : ∑ j ∈ Aᶜ.erase i with σ j ∉ F i, g ((F i).erase (σ j)).card =
          ((n : ℝ) + 1 - (F i).card) * g (F i).card := by
        rw [sum_congr rfl fun j hj => by rw [erase_eq_of_notMem (mem_filter.mp hj).2], sum_const,
          nsmul_eq_mul, filter_erase, erase_eq_of_notMem (by
            intro h; exact (mem_filter.mp h).2 hei)]
        have h6 := card_filter_add_card_filter_not (s := Aᶜ) (fun j => σ j ∈ F i)
        rw [hcard, hA] at h6
        have h7 := congrArg (Nat.cast (R := ℝ)) h6
        push_cast at h7
        congr 1
        linarith
      rw [h4, h5]
      obtain ⟨r, hr⟩ : ∃ r, (F i).card = r + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (card_pos.mpr ⟨_, hei⟩)).symm⟩
      have h6 := g_step r
      rw [hr, Nat.add_sub_cancel]
      push_cast at h6 ⊢
      linarith
    have total := sum_le_sum row
    rw [sum_const, hA, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, hA,
      nsmul_eq_mul, sum_comm] at total
    have h7 : ∑ σ ∈ E, ∑ i ∈ Aᶜ, wt σ * ∑ j ∈ Aᶜ.erase i, g ((F j).erase (σ i)).card =
        N * ((n + 1) * ∑ i ∈ Aᶜ, g (F i).card - ∑ i ∈ Aᶜ, Real.log ((F i).card + 2)) := by
      rw [hN, sum_mul]
      refine sum_congr rfl fun σ hσ => ?_
      rw [← mul_sum, ← eq_sub_of_add_eq' (one σ hσ)]
    rw [h7] at total
    push_cast at total
    have h8 : N * ((n + 1) * Real.log N) ≤
        N * ((n + 1) * (opp adj A σ₀ / (2 * D) + ∑ i ∈ Aᶜ, g (F i).card)) := by linarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h8 hN0) (by positivity)

theorem weighted_bregman {D : ℕ} (hD : 0 < D) (hrow : ∀ i, #{k | adj i k} ≤ D)
    (hco : ∀ i j, i ≠ j → #{k | adj i k ∧ adj j k} ≤ 2) :
    ∑ σ : ι ≃ κ with ∀ i, adj i (σ i), Real.exp (opp adj univ σ / (2 * D)) ≤
      Real.exp (∑ i, g (#{k | adj i k})) := by
  rcases (univ.filter fun σ : ι ≃ κ => ∀ i, adj i (σ i)).eq_empty_or_nonempty with h | ⟨σ₀, h⟩
  · rw [h, sum_empty]; exact (Real.exp_pos _).le
  · have h0 := (mem_filter.mp h).2
    have h1 := weighted_aux hD hrow hco _ ∅ σ₀ rfl h0
    have e1 : ext adj ∅ σ₀ = univ.filter fun σ : ι ≃ κ => ∀ i, adj i (σ i) := by
      ext σ; simp [ext]
    have e2 : ∀ i, free adj ∅ σ₀ i = univ.filter fun k => adj i k := by
      intro i; ext k; simp [free]
    have e3 : opp adj ∅ σ₀ = 0 := by simp [opp]
    simp only [e1, e2, e3, compl_empty, Nat.cast_zero, zero_div, zero_add] at h1
    rwa [← Real.log_le_iff_le_exp (sum_pos (fun σ _ => Real.exp_pos _) ⟨σ₀, h⟩)]

end

theorem g_mono : Monotone g := by
  refine monotone_nat_of_le_succ fun r => ?_
  have h1 := g_step r
  have h2 : (r : ℝ) * g r ≤ r * Real.log (r + 1 + 2) := by
    rw [mul_g, ← Real.log_pow]
    refine Real.log_le_log (by have := (r + 2).factorial_pos; positivity) ?_
    have : ∀ r : ℕ, (((r + 2).factorial : ℕ) : ℝ) / 2 ≤ ((r : ℝ) + 2) ^ r := by
      intro r
      induction r with
      | zero => simp [Nat.factorial]
      | succ r ih =>
        rw [show r + 1 + 2 = (r + 2) + 1 by ring, Nat.factorial_succ (r + 2)]
        push_cast
        calc ((r : ℝ) + 2 + 1) * (r + 2).factorial / 2 =
            (r + 2 + 1) * ((r + 2).factorial / 2) := by ring
          _ ≤ (r + 2 + 1) * (r + 2) ^ r := by gcongr
          _ ≤ (r + 2 + 1) * (r + 1 + 2) ^ r := by gcongr; linarith
          _ = _ := by ring
    refine (this r).trans ?_
    gcongr
    linarith
  have h3 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  rcases r.eq_zero_or_pos with rfl | hr
  · have : g 0 = 0 := by simp [g]
    rw [this, g]
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    norm_num [Nat.factorial]
  · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have h4 : g r ≤ Real.log (r + 1 + 2) := le_of_mul_le_mul_left h2 hr'
    refine le_of_mul_le_mul_left ?_ h3
    rw [← h1]
    push_cast
    linarith

theorem g_le (r : ℕ) (hr : 0 < r) : g r ≤ G r + 2 * Real.log (r + 2) / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  rw [g, G, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hr'.le
  have h2 : (2 : ℝ) * Real.log (r + 2) = Real.log ((r + 2) ^ 2) := by rw [Real.log_pow]; norm_num
  rw [h2, ← Real.log_mul hf.ne' (by positivity)]
  refine Real.log_le_log (by have := (r + 2).factorial_pos; positivity) ?_
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [mul_pos hf hr', mul_pos (mul_pos hf hr') hr']

end CubeCount
