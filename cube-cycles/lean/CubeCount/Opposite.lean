import CubeCount.Supply
import CubeCount.Weighted
import CubeCount.Upper
import CubeCount.Covers

/-! # Few opposite pairs

`opposite_rare`: all but few covers of `Q_p` have at most `ε p 2^p` pairs of opposite edges. For pairs
in one of the two perfect matchings we use the weighted form of Brègman's theorem. For the other pairs
we split the vertices into `2 p + 1` classes, no vertex having two neighbours in one class. For some
class the edges at its vertices determine those at many other vertices. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

section
variable {p : ℕ}

theorem flip_flip_eq {v : Fin p → Bool} {i j l m : Fin p} (hlj : l ≠ j)
    (h : flip l (flip j v) = flip m (flip i v)) : i = l ∨ i = j := by
  by_contra hn
  push Not at hn
  have h1 := congrFun h i
  have h2 := congrFun h l
  by_cases hm : m = i
  · subst hm
    rw [flip_flip] at h2
    rw [flip_same, flip_ne hlj] at h2
    simp at h2
  · rw [flip_ne hn.1, flip_ne hn.2, flip_ne (Ne.symm hm), flip_same] at h1
    simp at h1

/-- The class of a vertex. -/
def cls (v : Fin p → Bool) : ZMod (2 * p + 1) := ∑ i, if v i then ((i : ℕ) + 1 : ZMod (2 * p + 1)) else 0

theorem cls_flip (v : Fin p → Bool) (i : Fin p) :
    cls (flip i v) = cls v + if v i then -((i : ℕ) + 1 : ZMod (2 * p + 1)) else (i : ℕ) + 1 := by
  rw [cls, cls, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have : ∀ j ∈ univ.erase i, (if flip i v j then ((j : ℕ) + 1 : ZMod (2 * p + 1)) else 0) =
      if v j then ((j : ℕ) + 1 : ZMod (2 * p + 1)) else 0 := fun j hj => by
    rw [flip_ne (mem_erase.mp hj).1]
  rw [sum_congr rfl this, flip_same]
  generalize ∑ j ∈ univ.erase i, (if v j then ((j : ℕ) + 1 : ZMod (2 * p + 1)) else 0) = z
  cases v i
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]; ring
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]; ring

/-- No vertex has two neighbours in the same class. -/
theorem cls_inj {w : Fin p → Bool} {i j : Fin p} (h : cls (flip i w) = cls (flip j w)) : i = j := by
  rw [cls_flip, cls_flip, add_right_inj] at h
  have key : ∀ a b : ℕ, a < 2 * p + 1 → b < 2 * p + 1 → (a : ZMod (2 * p + 1)) = b → a = b := by
    intro a b ha hb hab
    have := (ZMod.natCast_eq_natCast_iff a b _).mp hab
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  have hi := i.2
  have hj := j.2
  have two : ∀ i j : Fin p, ((i : ℕ) + 1 : ZMod (2 * p + 1)) ≠ -((j : ℕ) + 1) := by
    intro i j e
    have hi := i.2
    have hj := j.2
    rw [eq_neg_iff_add_eq_zero] at e
    have h1 : (((i : ℕ) + 1 + (j + 1) : ℕ) : ZMod (2 * p + 1)) = ((0 : ℕ) : ZMod (2 * p + 1)) := by
      push_cast; exact e
    have := key _ _ (by omega) (by omega) h1
    omega
  have one : ((i : ℕ) + 1 : ZMod (2 * p + 1)) = (j : ℕ) + 1 → i = j := by
    intro e
    have h1 : (((i : ℕ) + 1 : ℕ) : ZMod (2 * p + 1)) = (((j : ℕ) + 1 : ℕ) : ZMod (2 * p + 1)) := by
      push_cast; exact e
    have := key _ _ (by omega) (by omega) h1
    exact Fin.ext (by omega)
  cases h1 : w i <;> cases h2 : w j <;>
    simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false] at h
  · exact one h
  · exact absurd h (two i j)
  · exact absurd h.symm (two j i)
  · exact one (neg_inj.mp h)

theorem cls_unique {w t t' : Fin p → Bool} (h : (cube p).Adj w t) (h' : (cube p).Adj w t')
    (hc : cls t = cls t') : t = t' := by
  obtain ⟨i, rfl⟩ := cube_adj.mp h
  obtain ⟨j, rfl⟩ := cube_adj.mp h'
  rw [cls_inj hc]

/-- The vertices of a class. -/
def clsSet (c : ZMod (2 * p + 1)) : Finset (Fin p → Bool) := univ.filter fun v => cls v = c

theorem card_clsSet (c : ZMod (2 * p + 1)) : p * (clsSet c).card ≤ 2 ^ p := by
  classical
  have h1 : ((clsSet c).biUnion fun t => univ.filter fun w => (cube p).Adj t w).card =
      p * (clsSet c).card := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun t _ => card_nbrs t, sum_const, smul_eq_mul, mul_comm]
    · intro t ht t' ht' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      refine hne (cls_unique (mem_filter.mp hw).2.symm (mem_filter.mp hw').2.symm ?_)
      rw [(mem_filter.mp ht).2, (mem_filter.mp ht').2]
  rw [← h1, ← card_cube p]
  exact card_le_univ _

/-- Pairs of adjacent vertices with parallel edges. -/
def par₂ (σ : Perm (Fin p → Bool)) : Finset ((Fin p → Bool) × (Fin p → Bool)) :=
  univ.filter fun x => (cube p).Adj x.1 x.2 ∧ ∃ i, σ x.1 = flip i x.1 ∧ σ x.2 = flip i x.2

theorem arcs_le {σ : Perm (Fin p → Bool)} (h : ∀ v, (cube p).Adj v (σ v)) :
    #{x : (Fin p → Bool) × (Fin p → Bool) | arc (cube p) odd σ x.1 x.2 ∧ arc (cube p) odd σ x.2 x.1} ≤
      opp (cube p).Adj univ σ + (par₂ σ).card := by
  classical
  rw [opp, univ_product_univ]
  refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem_filter.mp hx).2
  obtain ⟨v, w⟩ := x
  simp only at h1 h2 h3 h4
  have hne : v ≠ w := fun e => h2 (e ▸ conf_refl σ v)
  -- parallel edges
  have key : (cube p).Adj v w → (cube p).Adj (σ v) (σ w) →
      ∃ i, σ v = flip i v ∧ σ w = flip i w := by
    intro a1 a2
    obtain ⟨j, rfl⟩ := cube_adj.mp a1
    obtain ⟨i, hi⟩ := cube_adj.mp (h v)
    obtain ⟨l, hl⟩ := cube_adj.mp (h (flip j v))
    obtain ⟨m, hm⟩ := cube_adj.mp a2
    rw [hl, hi] at hm
    have hlj : l ≠ j := by
      rintro rfl
      rw [flip_flip] at hl
      refine h2 ?_
      simp only [conf, mem_insert, mem_singleton]
      exact Or.inr (Or.inr (Perm.inv_eq_iff_eq.mpr hl.symm).symm)
    rcases flip_flip_eq hlj hm with rfl | rfl
    · exact ⟨i, hi, hl⟩
    · refine absurd ?_ h2
      simp only [conf, mem_insert, mem_singleton]
      exact Or.inr (Or.inl hi.symm)
  rw [mem_union]
  cases hv : odd v <;> cases hw : odd w <;> simp only [le, re, hv, hw, ite_true, Bool.false_eq_true,
    ite_false] at h1 h3
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hne, h1, h3⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h1, key h1 h3.symm⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h3.symm, key h3.symm h1⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hne, h3.symm, h1.symm⟩)

theorem opp_rare (hp : 0 < p) (t : ℝ) :
    (#{σ : Perm (Fin p → Bool) | (∀ v, (cube p).Adj v (σ v)) ∧ t ≤ opp (cube p).Adj univ σ} : ℝ) ≤
      Real.exp (2 ^ p * g p - t / (2 * p)) := by
  classical
  have h1 := weighted_bregman (adj := (cube p).Adj) hp (fun v => (card_nbrs v).le) cube_co
  have h2 : ∑ v : Fin p → Bool, g (#{w | (cube p).Adj v w}) = 2 ^ p * g p := by
    rw [sum_congr rfl fun v _ => by rw [card_nbrs v], sum_const, card_univ, card_cube,
      nsmul_eq_mul]
    push_cast; rfl
  rw [h2] at h1
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ h1
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun σ hσ => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ fun σ _ hσ => hσ.1) fun σ _ _ => (Real.exp_pos _).le)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (mem_filter.mp hσ).2.2 (by positivity)

/-- The number of covers with prescribed lists. -/
theorem card_lists_le {V : Type} [Fintype V] [DecidableEq V] (s : V → Finset V) :
    (#{σ : Perm V | ∀ v, σ v ∈ s v} : ℝ) ≤ Real.exp (∑ v, G (s v).card) := bregman s

theorem G_small {r : ℕ} (h : r ≤ 1) : G r = 0 := by
  interval_cases r <;> simp [G]

theorem par₂_rare (hp : 0 < p) (β : ℝ) :
    (#{σ : Perm (Fin p → Bool) | (∀ v, (cube p).Adj v (σ v)) ∧
      β * ((2 * p + 1 : ℕ) * 2 ^ p) ≤ ((par₂ σ).card : ℝ)} : ℝ) ≤
      (2 * p + 1 : ℕ) * ((p : ℝ) ^ ((2 : ℝ) ^ p / p) * (2 ^ 2 ^ p * Real.exp ((1 - β) * 2 ^ p * G p))) := by
  classical
  have : NeZero (2 * p + 1) := ⟨by omega⟩
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  -- the vertices determined by a class
  let A : ZMod (2 * p + 1) → Perm (Fin p → Bool) → Finset (Fin p → Bool) := fun c σ =>
    univ.filter fun w => ∃ t ∈ clsSet c, (cube p).Adj t w ∧ ∃ i, σ t = flip i t ∧ σ w = flip i w
  have sumA : ∀ σ, (par₂ σ).card ≤ ∑ c, (A c σ).card := by
    intro σ
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun x => ⟨cls x.1, x.2⟩) ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, x.1,
        mem_filter.mpr ⟨mem_univ _, rfl⟩, h1, h2⟩⟩
    · intro x hx y hy hxy
      obtain ⟨h1, _⟩ := (mem_filter.mp hx).2
      obtain ⟨h1', _⟩ := (mem_filter.mp hy).2
      simp only [Sigma.mk.injEq, heq_eq_eq] at hxy
      refine Prod.ext (cls_unique h1.symm ?_ hxy.1) hxy.2
      rw [hxy.2]; exact h1'.symm
  -- lists
  let s : ZMod (2 * p + 1) → ((Fin p → Bool) → Fin p → Bool) → Finset (Fin p → Bool) →
      (Fin p → Bool) → Finset (Fin p → Bool) := fun c f W w =>
    if w ∈ W then univ.filter fun x => ∃ t ∈ clsSet c, (cube p).Adj t w ∧ ∃ i, f t = flip i t ∧
      x = flip i w else univ.filter fun x => (cube p).Adj w x
  have cs : ∀ c f W, (#{σ : Perm (Fin p → Bool) | ∀ v, σ v ∈ s c f W v} : ℝ) ≤
      Real.exp ((2 ^ p - W.card) * G p) := by
    intro c f W
    refine (card_lists_le _).trans (Real.exp_le_exp.mpr ?_)
    have h1 : ∀ v, G (s c f W v).card = if v ∈ Wᶜ then G p else 0 := by
      intro v
      by_cases hv : v ∈ W
      · simp only [s, hv, ite_true, mem_compl, not_true, ite_false]
        refine G_small (card_le_one.mpr fun x hx y hy => ?_)
        obtain ⟨_, t, ht, h1, i, h2, rfl⟩ := mem_filter.mp hx
        obtain ⟨_, t', ht', h1', i', h2', rfl⟩ := mem_filter.mp hy
        have := cls_unique h1.symm h1'.symm
          ((mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm)
        subst this
        rw [flip_index (h2.symm.trans h2')]
      · simp only [s, hv, ite_false, mem_compl, not_false_eq_true, ite_true]
        rw [card_nbrs]
    rw [sum_congr rfl fun v _ => h1 v, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_compl,
      Nat.cast_sub (card_le_univ _), card_cube]
    push_cast; exact le_rfl
  -- the lists used
  let nb : ZMod (2 * p + 1) → Finset ((Fin p → Bool) → Fin p → Bool) := fun c =>
    Fintype.piFinset fun v => if v ∈ clsSet c then (univ.filter fun w => (cube p).Adj v w) else {v}
  have cnb : ∀ c, ((nb c).card : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) ^ p / p) := by
    intro c
    have h1 : (nb c).card = p ^ (clsSet c).card := by
      rw [Fintype.card_piFinset]
      have : ∀ v, (if v ∈ clsSet c then (univ.filter fun w => (cube p).Adj v w)
          else {v} : Finset (Fin p → Bool)).card = if v ∈ clsSet c then p else 1 := by
        intro v
        split_ifs
        · exact card_nbrs v
        · simp
      rw [prod_congr rfl fun v _ => this v, prod_ite_mem, univ_inter, prod_const]
    rw [h1, Nat.cast_pow, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hp' ?_
    rw [le_div_iff₀ (by linarith), mul_comm]
    exact_mod_cast card_clsSet c
  let I : Finset (Σ _ : ZMod (2 * p + 1), ((Fin p → Bool) → Fin p → Bool) × Finset (Fin p → Bool)) :=
    univ.sigma fun c => nb c ×ˢ univ.filter fun W => β * 2 ^ p ≤ (W.card : ℝ)
  have sub : (univ.filter fun σ : Perm (Fin p → Bool) => (∀ v, (cube p).Adj v (σ v)) ∧
      β * ((2 * p + 1 : ℕ) * 2 ^ p) ≤ ((par₂ σ).card : ℝ)) ⊆
      I.biUnion fun x => univ.filter fun σ => ∀ v, σ v ∈ s x.1 x.2.1 x.2.2 v := by
    intro σ hσ
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hσ
    obtain ⟨c, _, hc⟩ : ∃ c ∈ (univ : Finset (ZMod (2 * p + 1))), β * 2 ^ p ≤ ((A c σ).card : ℝ) := by
      by_contra hn
      push Not at hn
      have h3 : ((par₂ σ).card : ℝ) ≤ ∑ c, ((A c σ).card : ℝ) := by exact_mod_cast sumA σ
      have h4 := sum_lt_sum_of_nonempty (s := (univ : Finset (ZMod (2 * p + 1)))) univ_nonempty hn
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h4
      linarith
    refine mem_biUnion.mpr ⟨⟨c, fun v => if v ∈ clsSet c then σ v else v, A c σ⟩,
      mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun v => ?_,
        mem_filter.mpr ⟨mem_univ _, hc⟩⟩⟩, mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩⟩
    · by_cases hv : v ∈ clsSet c
      · simp only [hv, ite_true, mem_filter, mem_univ, true_and]; exact h1 v
      · simp only [hv, ite_false, mem_singleton]
    · by_cases hv : v ∈ A c σ
      · simp only [s, hv, ite_true, mem_filter, mem_univ, true_and]
        obtain ⟨_, t, ht, h3, i, h4, h5⟩ := mem_filter.mp hv
        exact ⟨t, ht, h3, i, by rw [ite_eq_left ht, h4], h5⟩
      · simp only [s, hv, ite_false, mem_filter, mem_univ, true_and]; exact h1 v
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have h3 : ∀ x ∈ I, (#{σ : Perm (Fin p → Bool) | ∀ v, σ v ∈ s x.1 x.2.1 x.2.2 v} : ℝ) ≤
      Real.exp ((1 - β) * 2 ^ p * G p) := by
    intro x hx
    refine (cs _ _ _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (G_nonneg p)))
    have := (mem_filter.mp (mem_product.mp (mem_sigma.mp hx).2).2).2
    linarith
  refine (sum_le_card_nsmul _ _ _ h3).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [card_sigma, Nat.cast_sum]
  have h4 : ∀ c ∈ (univ : Finset (ZMod (2 * p + 1))), ((nb c ×ˢ (univ.filter fun
      W : Finset (Fin p → Bool) => β * 2 ^ p ≤ (W.card : ℝ))).card : ℝ) ≤
      (p : ℝ) ^ ((2 : ℝ) ^ p / p) * 2 ^ 2 ^ p := by
    intro c _
    rw [card_product, Nat.cast_mul]
    refine mul_le_mul (cnb c) ?_ (by positivity) (by positivity)
    have h5 := card_filter_le (univ : Finset (Finset (Fin p → Bool))) fun W =>
      β * 2 ^ p ≤ (W.card : ℝ)
    rw [card_univ, Fintype.card_finset, card_cube] at h5
    exact_mod_cast h5
  refine (sum_le_card_nsmul _ _ _ h4).trans_eq ?_
  rw [card_univ, ZMod.card, nsmul_eq_mul]; ring

end
end CubeCount
