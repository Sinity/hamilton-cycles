import Products30.Streets

/-!
# The cut inequality for the streets

Lemma `route` of the paper in the form that Hall's condition needs. No routing is constructed.
-/

namespace ProductCycles
open Finset

section
variable {n : ℕ} [NeZero n] (hn : 2 ∣ n)

/-- The class of a label in one coordinate: even or odd. -/
def cls (t : ZMod n) : ZMod 2 := ZMod.castHom hn (ZMod 2) t

/-- The parity of a label. -/
def par (x : Lab n) : ZMod 2 := cls hn x.1 + cls hn x.2

omit [NeZero n] in
theorem cls_succ (t : ZMod n) : cls hn (t + 1) = cls hn t + 1 := by
  unfold cls; rw [map_add, map_one]
omit [NeZero n] in
theorem cls_zero : cls hn (0 : ZMod n) = 0 := by simp [cls]
omit [NeZero n] in
theorem cls_three : cls hn (3 : ZMod n) = 1 := by
  have : cls hn (3 : ZMod n) = 3 := by unfold cls; exact map_ofNat _ 3
  rw [this]; decide

omit [NeZero n] in
theorem arc_par {x y : Lab n} (h : Arc x y) : par hn y = par hn x + 1 := by
  unfold par
  rcases h with h | h | h
  · rw [h.1, h.2, cls_succ]; ring
  · rw [h.1, h.2, cls_succ]; ring
  · rw [h.1, h.2.1, h.2.2, cls_three, cls_zero]; ring

theorem cls_val (t : ZMod n) : cls hn t = (t.val : ZMod 2) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  simp [cls]

/-- A proper nonempty set of labels of one parity reaches more labels than it has. -/
theorem expand {p : ZMod 2} {S N : Finset (Lab n)} (hS : ∀ x ∈ S, par hn x = p) (h0 : S.Nonempty)
    (h1 : ∃ x, par hn x = p ∧ x ∉ S) (hN : ∀ x ∈ S, ∀ y, Arc x y → y ∈ N) : #S + 1 ≤ #N := by
  classical
  let A : Lab n → Lab n := fun x => (x.1, x.2 + 1)
  have hA : Function.Injective A := fun x y h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (add_right_cancel h2)
  have hsub : S.image A ⊆ N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hN x hx _ (Or.inl ⟨rfl, rfl⟩)
  have hc : #(S.image A) = #S := card_image_of_injective _ hA
  by_contra hlt
  have hEq : S.image A = N := eq_of_subset_of_card_le hsub (by omega)
  have back : ∀ x : Lab n, (x.1, x.2 + 1) ∈ N → x ∈ S := by
    intro x hx
    rw [← hEq] at hx
    obtain ⟨y, hy, e⟩ := mem_image.1 hx
    rwa [hA (a₁ := y) (a₂ := x) e] at hy
  -- closed under the two moves
  have m1 : ∀ x ∈ S, (x.1 + 1, x.2 - 1) ∈ S := fun x hx => back _ (by
    simpa using hN x hx (x.1 + 1, x.2) (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have m2 : ∀ x ∈ S, x.1 = 0 → (3, x.2 - 1) ∈ S := fun x hx h => back _ (by
    simpa using hN x hx (3, x.2) (Or.inr (Or.inr ⟨h, rfl, rfl⟩)))
  have it : ∀ (j : ℕ) (x : Lab n), x ∈ S → (x.1 + j, x.2 - j) ∈ S := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      have := m1 _ (ih x hx)
      simp only at this
      push_cast
      rwa [← add_assoc, ← sub_sub]
  have diag : ∀ x ∈ S, ∀ t : ZMod n, (t, x.1 + x.2 - t) ∈ S := by
    intro x hx t
    have := it (t - x.1).val x hx
    rw [ZMod.natCast_zmod_val] at this
    convert this using 2 <;> ring
  have two : ∀ x ∈ S, ∀ t : ZMod n, (t, x.1 + x.2 + 2 - t) ∈ S := by
    intro x hx t
    have h1 := m2 _ (diag x hx 0) rfl
    have h2 := diag _ h1 t
    convert h2 using 2; ring
  have many : ∀ (j : ℕ) x, x ∈ S → ∀ t : ZMod n, (t, x.1 + x.2 + 2 * j - t) ∈ S := by
    intro j
    induction j with
    | zero => intro x hx t; simpa using diag x hx t
    | succ j ih =>
      intro x hx t
      have := two _ (ih x hx t) t
      convert this using 2; push_cast; ring
  obtain ⟨x, hx⟩ := h0
  obtain ⟨y, hy1, hy2⟩ := h1
  refine hy2 ?_
  have hd : cls hn (y.1 + y.2 - (x.1 + x.2)) = 0 := by
    have e1 : cls hn y.1 + cls hn y.2 = p := hy1
    have e2 : cls hn x.1 + cls hn x.2 = p := hS x hx
    unfold cls at *
    rw [map_sub, map_add, map_add, e1, e2, sub_self]
  rw [cls_val, ZMod.natCast_eq_zero_iff] at hd
  obtain ⟨j, hj⟩ := hd
  have := many j x hx y.1
  have e : (2 : ZMod n) * j = y.1 + y.2 - (x.1 + x.2) := by
    rw [← ZMod.natCast_zmod_val (y.1 + y.2 - (x.1 + x.2)), hj]; push_cast; ring
  rw [e] at this
  convert this using 1
  exact Prod.ext rfl (by simp)

variable (hn4 : 4 ≤ n)
include hn4

/-- **The cut inequality.** Row demands `dr` near `ca (cls x.1)`, column demands `dc` near
`cc (cls y.1)`. -/
theorem cut {p : ZMod 2} {dr dc : Lab n → ℝ} {ca cc : ZMod 2 → ℝ} {η δ : ℝ}
    (hsum : ca 0 + ca 1 = cc 0 + cc 1) (ha : ∀ k, η ≤ ca k) (hc : ∀ k, η ≤ cc k) (hδ : 0 ≤ δ)
    (hηδ : (n : ℝ) ^ 2 * δ ≤ η)
    (h1 : ∀ x, par hn x = p → |dr x - ca (cls hn x.1)| ≤ δ)
    (h2 : ∀ y, par hn y = p + 1 → |dc y - cc (cls hn y.1)| ≤ δ)
    (htot : ∑ x with par hn x = p, dr x = ∑ y with par hn y = p + 1, dc y)
    {S N : Finset (Lab n)} (hS : ∀ x ∈ S, par hn x = p) (hN' : ∀ y ∈ N, par hn y = p + 1)
    (hN : ∀ x ∈ S, ∀ y, Arc x y → y ∈ N) : ∑ x ∈ S, dr x ≤ ∑ y ∈ N, dc y := by
  classical
  have hn0 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    nlinarith
  have hδη : δ ≤ η := by nlinarith
  have hdc : ∀ y ∈ N, 0 ≤ dc y := fun y hy => by
    have := abs_le.1 (h2 y (hN' y hy)); linarith [hc (cls hn y.1), this.1]
  rcases S.eq_empty_or_nonempty with rfl | h0
  · simpa using sum_nonneg hdc
  by_cases hall : ∃ x, par hn x = p ∧ x ∉ S
  swap
  · -- all rows
    push Not at hall
    have e1 : S = univ.filter (fun x => par hn x = p) := by
      ext x; simp only [mem_filter, mem_univ, true_and]; exact ⟨hS x, hall x⟩
    have e2 : N = univ.filter (fun y => par hn y = p + 1) := by
      ext y; simp only [mem_filter, mem_univ, true_and]
      refine ⟨hN' y, fun hy => ?_⟩
      have h3 : par hn (y.1, y.2 - 1) = p := by
        have := arc_par hn (x := (y.1, y.2 - 1)) (y := y) (Or.inl ⟨rfl, by simp⟩)
        rw [hy] at this; exact (add_right_cancel this).symm
      exact hN _ (hall _ h3) _ (Or.inl ⟨rfl, by simp⟩)
    rw [e1, e2, htot]
  have hexp := expand hn hS h0 hall hN
  -- the classes of rows and columns
  have cl2 : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  let Sk : ZMod 2 → Finset (Lab n) := fun k => S.filter fun x => cls hn x.1 = k
  let Nk : ZMod 2 → Finset (Lab n) := fun k => N.filter fun x => cls hn x.1 = k
  have big : ∀ k l, #(Sk k) ≤ #(Nk l) := by
    intro k l
    by_cases hkl : l = k
    · subst hkl
      refine card_le_card_of_injOn (fun x => (x.1, x.2 + 1)) (fun x hx => ?_) ?_
      · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hN x hx1 _ (Or.inl ⟨rfl, rfl⟩), hx2⟩
      · intro x _ y _ h
        have a1 := congrArg Prod.fst h
        have a2 := congrArg Prod.snd h
        exact Prod.ext a1 (add_right_cancel a2)
    · have hl : l = k + 1 := by revert hkl; revert k l; decide
      refine card_le_card_of_injOn (fun x => (x.1 + 1, x.2)) (fun x hx => ?_) ?_
      · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hN x hx1 _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
        simp only [cls_succ, hx2, hl]
      · intro x _ y _ h
        have a1 := congrArg Prod.fst h
        have a2 := congrArg Prod.snd h
        exact Prod.ext (add_right_cancel a1) a2
  have split : ∀ (X : Finset (Lab n)) (f : ZMod 2 → ℝ), ∑ x ∈ X, f (cls hn x.1) =
      #(X.filter fun x => cls hn x.1 = 0) * f 0 + #(X.filter fun x => cls hn x.1 = 1) * f 1 := by
    intro X f
    rw [← sum_filter_add_sum_filter_not X (fun x => cls hn x.1 = 0)]
    congr 1
    · rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
    · have e : (X.filter fun x => ¬ cls hn x.1 = 0) = X.filter fun x => cls hn x.1 = 1 := by
        refine filter_congr fun x _ => ?_
        rcases cl2 (cls hn x.1) with h | h <;> rw [h] <;> decide
      rw [e, sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  have base : ∑ x ∈ S, (ca (cls hn x.1) - η) ≤ ∑ y ∈ N, (cc (cls hn y.1) - η) := by
    rw [split S fun k => ca k - η, split N fun k => cc k - η]
    have b1 : ∀ k l, (#(Sk k) : ℝ) ≤ #(Nk l) := fun k l => by exact_mod_cast big k l
    have a0 := ha 0
    have a1 := ha 1
    have c0 := hc 0
    have c1 := hc 1
    rcases le_total (#(Sk 0) : ℝ) #(Sk 1) with h | h
    · have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ ca 0 - η)
      have := mul_le_mul_of_nonneg_right (b1 1 0) (by linarith : 0 ≤ cc 0 - η)
      have := mul_le_mul_of_nonneg_right (b1 1 1) (by linarith : 0 ≤ cc 1 - η)
      have : (#(Sk 1) : ℝ) * (ca 0 + ca 1) = #(Sk 1) * (cc 0 + cc 1) := by rw [hsum]
      simp only [Sk, Nk] at *
      nlinarith
    · have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ ca 1 - η)
      have := mul_le_mul_of_nonneg_right (b1 0 0) (by linarith : 0 ≤ cc 0 - η)
      have := mul_le_mul_of_nonneg_right (b1 0 1) (by linarith : 0 ≤ cc 1 - η)
      have : (#(Sk 0) : ℝ) * (ca 0 + ca 1) = #(Sk 0) * (cc 0 + cc 1) := by rw [hsum]
      simp only [Sk, Nk] at *
      nlinarith
  have s1 : ∑ x ∈ S, dr x ≤ ∑ x ∈ S, ca (cls hn x.1) + #S * δ := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun x hx => by have := (abs_le.1 (h1 x (hS x hx))).2; linarith
  have s2 : ∑ y ∈ N, cc (cls hn y.1) - #N * δ ≤ ∑ y ∈ N, dc y := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_le_sum fun y hy => by have := (abs_le.1 (h2 y (hN' y hy))).1; linarith
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at base
  have hdis : Disjoint S N := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h3 := hS x hx
    have h4 := hN' x hx'
    rw [h3] at h4
    exact absurd (left_eq_add.1 h4) (by decide)
  have hcard : (#S : ℝ) + #N ≤ (n : ℝ) ^ 2 := by
    have := card_le_univ (S ∪ N)
    rw [card_union_of_disjoint hdis, Fintype.card_prod, ZMod.card] at this
    have : ((#S + #N : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; nlinarith
  have hexp' : (#S : ℝ) + 1 ≤ #N := by exact_mod_cast hexp
  have hη : 0 ≤ η := hδ.trans hδη
  have := mul_le_mul_of_nonneg_right hcard hδ
  have := mul_le_mul_of_nonneg_right hexp' hη
  linarith
end

end ProductCycles
