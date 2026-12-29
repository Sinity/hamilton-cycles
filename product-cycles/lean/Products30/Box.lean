import Products30.Cut

/-!
# One admissible factor over the torus

`box_cut` is Lemma `box` of the paper in the form of Hall's condition: every set of points of
`A × Lab n` has at most the weight of the points that it reaches along allowed arcs.
-/

namespace ProductCycles
open Finset

section
variable {n : ℕ} [NeZero n] (hn : 2 ∣ n)

theorem two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by revert k; decide

omit [NeZero n] in
theorem sum_cls (X : Finset (Lab n)) (f : ZMod 2 → ℝ) : ∑ x ∈ X, f (cls hn x.1) =
    #(X.filter fun x => cls hn x.1 = 0) * f 0 + #(X.filter fun x => cls hn x.1 = 1) * f 1 := by
  rw [← sum_filter_add_sum_filter_not X (fun x => cls hn x.1 = 0)]
  congr 1
  · rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
  · have e : (X.filter fun x => ¬ cls hn x.1 = 0) = X.filter fun x => cls hn x.1 = 1 := by
      refine filter_congr fun x _ => ?_
      rcases two_cases (cls hn x.1) with h | h <;> rw [h] <;> decide
    rw [e, sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]

/-- The four classes of labels have the same size. -/
theorem class_card (p k : ZMod 2) :
    #((univ.filter fun x : Lab n => par hn x = p).filter fun x => cls hn x.1 = k) =
    #((univ.filter fun x : Lab n => par hn x = 0).filter fun x => cls hn x.1 = 0) := by
  have m1 : ∀ p k, #((univ.filter fun x : Lab n => par hn x = p).filter fun x => cls hn x.1 = k) =
      #((univ.filter fun x : Lab n => par hn x = p + 1).filter fun x => cls hn x.1 = k) := by
    intro p k
    refine card_equiv ((Equiv.refl _).prodCongr (Equiv.addRight 1)) fun x => ?_
    simp only [mem_filter, mem_univ, true_and]
    have := arc_par hn (x := x) (y := (x.1, x.2 + 1)) (Or.inl ⟨rfl, rfl⟩)
    change _ ↔ par hn (x.1, x.2 + 1) = p + 1 ∧ _
    rw [this, add_left_inj]; rfl
  have m2 : ∀ p k, #((univ.filter fun x : Lab n => par hn x = p).filter fun x => cls hn x.1 = k) =
      #((univ.filter fun x : Lab n => par hn x = p + 1).filter fun x => cls hn x.1 = k + 1) := by
    intro p k
    refine card_equiv ((Equiv.addRight 1).prodCongr (Equiv.refl _)) fun x => ?_
    simp only [mem_filter, mem_univ, true_and]
    have := arc_par hn (x := x) (y := (x.1 + 1, x.2)) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    change _ ↔ par hn (x.1 + 1, x.2) = p + 1 ∧ cls hn (x.1 + 1) = k + 1
    rw [this, add_left_inj, cls_succ, add_left_inj]
  have t : (1 : ZMod 2) + 1 = 0 := by decide
  have a1 := m1 0 0
  have a2 := m2 0 0
  have a3 := m1 0 1
  rw [zero_add] at a1 a2 a3
  rcases two_cases p with rfl | rfl <;> rcases two_cases k with rfl | rfl
  · rfl
  · rw [a3, ← a2]
  · exact a1.symm
  · exact a2.symm

/-- The sign of a parity. -/
def ps (p : ZMod 2) : ℝ := if p = 0 then 1 else -1

theorem ps_succ (p : ZMod 2) : ps (p + 1) = -ps p := by
  rcases two_cases p with rfl | rfl
  · simp [ps]
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    simp [ps, this]

theorem ps_abs (p : ZMod 2) : |ps p| = 1 := by unfold ps; split_ifs <;> simp

variable {A : Type*} [Fintype A] [LinearOrder A]

/-- Inside the factor an arc goes up in the order if `t` is even and down if `t` is odd. -/
def Dir (x : Lab n) (i j : A) : Prop := if cls hn x.1 = 0 then i < j else j < i

/-- The allowed arcs of the product. -/
def BoxArc (z : A → A → ℝ) (v v' : A × Lab n) : Prop :=
  (v.1 = v'.1 ∧ Arc v.2 v'.2) ∨ (v.2 = v'.2 ∧ z v.1 v'.1 ≠ 0 ∧ Dir hn v.2 v.1 v'.1)

section parts
variable (z : A → A → ℝ)
/-- Positive parts towards larger indices. -/
noncomputable def Up (s : ℝ) (i : A) : ℝ := ∑ j, if i < j then 4 * max (s * z i j) 0 else 0
/-- Positive parts towards smaller indices. -/
noncomputable def Dn (s : ℝ) (i : A) : ℝ := ∑ j, if j < i then 4 * max (s * z i j) 0 else 0

theorem up_nonneg (s : ℝ) (i : A) : 0 ≤ Up z s i := sum_nonneg fun _ _ => by
  split_ifs
  · exact mul_nonneg (by norm_num) (le_max_right _ _)
  · exact le_rfl

theorem dn_nonneg (s : ℝ) (i : A) : 0 ≤ Dn z s i := sum_nonneg fun _ _ => by
  split_ifs
  · exact mul_nonneg (by norm_num) (le_max_right _ _)
  · exact le_rfl

variable {z}
theorem up_add_dn (h0 : ∀ i, z i i = 0) (s : ℝ) (i : A) :
    Up z s i + Dn z s i = 4 * ∑ j, max (s * z i j) 0 := by
  rw [Up, Dn, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.asymm]
  · simp [h, h0]
  · simp [h, h.asymm]

theorem parts_sub (h0 : ∀ i, z i i = 0) (h1 : ∀ i, ∑ j, z i j = 1) (s : ℝ) (i : A) :
    Up z s i + Dn z s i - (Up z (-s) i + Dn z (-s) i) = 4 * s := by
  rw [up_add_dn h0, up_add_dn h0, ← mul_sub, ← sum_sub_distrib]
  have : ∀ j, max (s * z i j) 0 - max (-s * z i j) 0 = s * z i j := fun j => by
    rcases le_total (s * z i j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [sum_congr rfl fun j _ => this j, ← mul_sum, h1, mul_one]

theorem parts_le (h0 : ∀ i, z i i = 0) (h1 : ∀ i, ∑ j, z i j = 1) {m : ℝ}
    (h2 : ∀ i, ∑ j, |z i j| ≤ 2 * m - 7) (s : ℝ) (i : A) :
    Up z s i + Dn z s i ≤ 4 * (m - 3) * |s| := by
  have a1 := parts_sub h0 h1 s i
  have a2 : Up z s i + Dn z s i + (Up z (-s) i + Dn z (-s) i) = 4 * (|s| * ∑ j, |z i j|) := by
    rw [up_add_dn h0, up_add_dn h0, ← mul_add, ← sum_add_distrib]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← abs_mul]
    rcases abs_cases (s * z i j) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, max_eq_left h', max_eq_right (by linarith), add_zero]
    · rw [h, max_eq_right h'.le, max_eq_left (by linarith)]; ring
  have a3 := mul_le_mul_of_nonneg_left (h2 i) (abs_nonneg s)
  have a4 := le_abs_self s
  linarith
end parts

omit [LinearOrder A] in
theorem sum_fibre [DecidableEq (A × Lab n)] (S : Finset (A × Lab n)) (f : A × Lab n → ℝ) :
    ∑ v ∈ S, f v = ∑ i, ∑ p, ∑ x with (i, x) ∈ S ∧ par hn x = p, f (i, x) := by
  classical
  have : ∑ v ∈ S, f v = ∑ v, if v ∈ S then f v else 0 := by simp
  rw [this, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fiberwise univ (fun x => par hn x)]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, filter_filter]
  exact sum_congr (by ext x; simp [and_comm]) fun _ _ => rfl

theorem box_cut (hn4 : 4 ≤ n) {z : A → A → ℝ} (hz : ∀ i j, z i j = z j i) (h0 : ∀ i, z i i = 0)
    (h1 : ∀ i, ∑ j, z i j = 1) {m : ℝ} (h2 : ∀ i, ∑ j, |z i j| ≤ 2 * m - 7)
    {w : Lab n → ℝ} {τ δ η : ℝ} (w1 : ∀ x, |w x - (1 + ps (par hn x) * τ)| ≤ δ)
    (w2 : ∀ p, ∑ x with par hn x = p, (w x - (1 + ps p * τ)) = 0)
    (hτ : (4 * m - 11) * |τ| ≤ 1 - η) (hδ : (n : ℝ) ^ 2 * δ ≤ η) [DecidableEq (A × Lab n)]
    (S N : Finset (A × Lab n)) (hN : ∀ v ∈ S, ∀ v', BoxArc hn z v v' → v' ∈ N) :
    ∑ v ∈ S, w v.2 ≤ ∑ v ∈ N, w v.2 := by
  classical
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (w1 0)
  let E : Lab n → A → A → ℝ := fun x i j =>
    if Dir hn x i j then 4 * max (ps (par hn x) * τ * z i j) 0 else 0
  have E0 : ∀ x i j, 0 ≤ E x i j := fun x i j => by
    simp only [E]; split_ifs
    · exact mul_nonneg (by norm_num) (le_max_right _ _)
    · exact le_rfl
  let O : A × Lab n → ℝ := fun v => ∑ j, E v.2 v.1 j
  let I : A × Lab n → ℝ := fun v => ∑ i, E v.2 i v.1
  have hO : ∀ v, O v = if cls hn v.2.1 = 0 then Up z (ps (par hn v.2) * τ) v.1
      else Dn z (ps (par hn v.2) * τ) v.1 := by
    intro v
    simp only [O, E, Dir, Up, Dn]
    split_ifs <;> rfl
  have hI : ∀ v, I v = if cls hn v.2.1 = 0 then Dn z (ps (par hn v.2) * τ) v.1
      else Up z (ps (par hn v.2) * τ) v.1 := by
    intro v
    simp only [I, E, Dir, Up, Dn]
    split_ifs <;> exact sum_congr rfl fun j _ => by rw [hz]
  -- the arcs inside the factor
  have part1 : ∑ v ∈ S, O v ≤ ∑ v ∈ N, I v := by
    have e1 : ∑ v ∈ S, O v = ∑ x : Lab n, ∑ i, ∑ j, if (i, x) ∈ S then E x i j else 0 := by
      have : ∑ v ∈ S, O v = ∑ v, if v ∈ S then O v else 0 := by simp
      rw [this, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [O]
    have e2 : ∑ v ∈ N, I v = ∑ x : Lab n, ∑ i, ∑ j, if (j, x) ∈ N then E x i j else 0 := by
      have : ∑ v ∈ N, I v = ∑ v, if v ∈ N then I v else 0 := by simp
      rw [this, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [I]
    rw [e1, e2]
    refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hS : (i, x) ∈ S
    · by_cases hE : E x i j = 0
      · simp [hE]
      · have : (j, x) ∈ N := by
          refine hN _ hS _ (Or.inr ⟨rfl, fun h => hE ?_, ?_⟩)
          · have h : z i j = 0 := h
            simp [E, h]
          · by_contra h; exact hE (by simp only [E]; rw [ite_eq_right h])
        rw [ite_eq_left hS, ite_eq_left this]
    · rw [ite_eq_right hS]; split_ifs
      · exact E0 _ _ _
      · exact le_rfl
  -- the arcs of the torus
  have part2 : ∑ v ∈ S, (w v.2 - O v) ≤ ∑ v ∈ N, (w v.2 - I v) := by
    rw [sum_fibre hn, sum_fibre hn]
    refine sum_le_sum fun i _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod 2))
      (fun p => ∑ x with (i, x) ∈ N ∧ par hn x = p, (w (i, x).2 - I (i, x)))]
    refine sum_le_sum fun p _ => ?_
    simp only [Equiv.coe_addRight]
    set s : ℝ := ps p * τ with hs
    have hs' : |s| = |τ| := by rw [hs, abs_mul, ps_abs, one_mul]
    have hs1 := (abs_le.1 hs'.le)
    have b1 := parts_le h0 h1 h2 s i
    have b2 := parts_le h0 h1 h2 (-s) i
    rw [abs_neg] at b2
    rw [hs'] at b1 b2
    have u1 := up_nonneg z s i
    have u2 := dn_nonneg z s i
    have u3 := up_nonneg z (-s) i
    have u4 := dn_nonneg z (-s) i
    have cA : ∀ k : ZMod 2, η ≤ 1 + s - if k = 0 then Up z s i else Dn z s i := fun k => by
      split_ifs <;> linarith
    have cC : ∀ k : ZMod 2, η ≤ 1 - s - if k = 0 then Dn z (-s) i else Up z (-s) i := fun k => by
      split_ifs <;> linarith
    have hsum : (1 + s - if (0 : ZMod 2) = 0 then Up z s i else Dn z s i) +
        (1 + s - if (1 : ZMod 2) = 0 then Up z s i else Dn z s i) =
        (1 - s - if (0 : ZMod 2) = 0 then Dn z (-s) i else Up z (-s) i) +
        (1 - s - if (1 : ZMod 2) = 0 then Dn z (-s) i else Up z (-s) i) := by
      have := parts_sub h0 h1 s i
      simp only [ite_true, one_ne_zero, ite_false]; linarith
    refine cut hn hn4 (p := p) (dr := fun x => w x - O (i, x)) (dc := fun x => w x - I (i, x))
      hsum cA cC hδ0 hδ (fun x hx => ?_) (fun y hy => ?_) ?_ (fun x hx => (mem_filter.1 hx).2.2)
      (fun y hy => (mem_filter.1 hy).2.2) (fun x hx y hxy => ?_)
    · have := w1 x
      rw [hO, hx, ← hs]
      rw [hx, ← hs] at this
      convert this using 2; ring
    · have := w1 y
      rw [hI, hy, ps_succ, neg_mul, ← hs]
      rw [hy, ps_succ, neg_mul, ← hs] at this
      convert this using 2; ring
    · have t1 : ∑ x with par hn x = p, (w x - O (i, x)) = ∑ x with par hn x = p,
          (1 + s - if cls hn x.1 = 0 then Up z s i else Dn z s i) := by
        rw [← sub_eq_zero, ← sum_sub_distrib, ← w2 p]
        refine sum_congr rfl fun x hx => ?_
        rw [hO, (mem_filter.1 hx).2]; ring
      have t2 : ∑ x with par hn x = p + 1, (w x - I (i, x)) = ∑ x with par hn x = p + 1,
          (1 - s - if cls hn x.1 = 0 then Dn z (-s) i else Up z (-s) i) := by
        rw [← sub_eq_zero, ← sum_sub_distrib, ← w2 (p + 1)]
        refine sum_congr rfl fun x hx => ?_
        rw [hI, (mem_filter.1 hx).2, ps_succ, neg_mul, ← hs]; ring
      rw [t1, t2, sum_cls hn _ fun k => 1 + s - if k = 0 then Up z s i else Dn z s i,
        sum_cls hn _ fun k => 1 - s - if k = 0 then Dn z (-s) i else Up z (-s) i,
        class_card, class_card hn p, class_card hn (p + 1), class_card hn (p + 1), ← mul_add,
        ← mul_add, hsum]
    · obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, hN _ hx1 _ (Or.inl ⟨rfl, hxy⟩), by rw [arc_par hn hxy, hx2]⟩
  rw [sum_sub_distrib, sum_sub_distrib] at part2
  linarith
end

end ProductCycles
