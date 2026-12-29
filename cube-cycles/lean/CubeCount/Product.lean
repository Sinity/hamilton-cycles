import CubeCount.Anneal

/-! # The product over the vertices

The bound of `anneal` in terms of the numbers `al`, `be` of arcs of a vertex that go on for `h` steps. -/

namespace CubeCount
open Finset Equiv Equiv.Perm

/-- A quadratic bound for the logarithm. -/
theorem log_quad {y y₀ : ℝ} (h0 : 0 ≤ y₀) (h1 : y₀ < 1) (hy : 0 ≤ y) (hy1 : y < 1) :
    Real.log (1 - y) ≤ Real.log (1 - y₀) - (y - y₀) / (1 - y₀) - (y - y₀) ^ 2 / 2 := by
  let k : ℝ → ℝ := fun y => Real.log (1 - y₀) - (y - y₀) / (1 - y₀) - (y - y₀) ^ 2 / 2 - Real.log (1 - y)
  have der : ∀ z, z < 1 → HasDerivAt k ((z - y₀) * (1 / ((1 - z) * (1 - y₀)) - 1)) z := by
    intro z hz
    have p1 : (1 : ℝ) - z ≠ 0 := by linarith
    have p2 : (1 : ℝ) - y₀ ≠ 0 := by linarith
    have a1 := (((hasDerivAt_id z).sub_const y₀).div_const (1 - y₀)).const_sub (Real.log (1 - y₀))
    have a2 := (((hasDerivAt_id z).sub_const y₀).pow 2).div_const 2
    have a3 := ((hasDerivAt_id z).const_sub 1).log p1
    refine ((a1.sub a2).sub a3).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have sgn : ∀ z, 0 ≤ z → z < 1 → 0 ≤ 1 / ((1 - z) * (1 - y₀)) - 1 := by
    intro z hz hz1
    rw [sub_nonneg, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith
  have k0 : k y₀ = 0 := by simp [k]
  have key : 0 ≤ k y := by
    rcases le_total y₀ y with h | h
    · have mono : MonotoneOn k (Set.Icc y₀ y) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z hz => (der z (by linarith [hz.2])).continuousAt.continuousWithinAt)
          (fun z hz => ?_) fun z hz => ?_
        · rw [interior_Icc] at hz
          exact (der z (by linarith [hz.2])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hz
          rw [(der z (by linarith [hz.2])).deriv]
          exact mul_nonneg (by linarith [hz.1]) (sgn z (by linarith [hz.1]) (by linarith [hz.2]))
      have := mono (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      rwa [k0] at this
    · have anti : AntitoneOn k (Set.Icc y y₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun z hz => (der z (by linarith [hz.2])).continuousAt.continuousWithinAt)
          (fun z hz => ?_) fun z hz => ?_
        · rw [interior_Icc] at hz
          exact (der z (by linarith [hz.2])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hz
          rw [(der z (by linarith [hz.2])).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz.2])
            (sgn z (by linarith [hz.1]) (by linarith [hz.2]))
      have := anti (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      rwa [k0] at this
  simp only [k] at key
  linarith

/-- The logarithm of the factor of a vertex, for `a`, `b` at least 1. -/
noncomputable def ph (y : ℝ) (a b : ℕ) : ℝ := if 1 ≤ a ∧ 1 ≤ b then
  (((a : ℝ) + b) / 2 - 1) * Real.log (1 - y) + Real.log (1 + y * (a * b - 1)) else 0

/-- Its derivative. -/
noncomputable def ph' (y : ℝ) (a b : ℕ) : ℝ := if 1 ≤ a ∧ 1 ≤ b then
  ((a : ℝ) * b - 1) / (1 + y * (a * b - 1)) - (((a : ℝ) + b) / 2 - 1) / (1 - y) else 0

/-- The curvature. -/
noncomputable def pm (a b : ℕ) : ℝ := if 1 ≤ a ∧ 1 ≤ b then ((a : ℝ) + b) / 2 - 1 else 0

theorem ph_le {y y₀ : ℝ} (h0 : 0 ≤ y₀) (h1 : y₀ < 1) (hy : 0 ≤ y) (hy1 : y < 1) (a b : ℕ) :
    ph y a b ≤ ph y₀ a b + ph' y₀ a b * (y - y₀) - pm a b / 2 * (y - y₀) ^ 2 := by
  unfold ph ph' pm
  split_ifs with h
  · have ha : (1 : ℝ) ≤ a := by exact_mod_cast h.1
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast h.2
    have hc : 0 ≤ (a : ℝ) * b - 1 := by nlinarith
    set c := (a : ℝ) * b - 1 with hcdef
    have e1 := mul_le_mul_of_nonneg_left (log_quad h0 h1 hy hy1)
      (by linarith : 0 ≤ ((a : ℝ) + b) / 2 - 1)
    have p0 : 0 < 1 + y₀ * c := by positivity
    have p1 : 0 < 1 + y * c := by positivity
    have e2 := Real.log_le_sub_one_of_pos (div_pos p1 p0)
    rw [Real.log_div p1.ne' p0.ne'] at e2
    have e3 : (1 + y * c) / (1 + y₀ * c) - 1 = c / (1 + y₀ * c) * (y - y₀) := by field_simp; ring
    rw [e3] at e2
    have e4 : (((a : ℝ) + b) / 2 - 1) * (Real.log (1 - y₀) - (y - y₀) / (1 - y₀) - (y - y₀) ^ 2 / 2) =
      (((a : ℝ) + b) / 2 - 1) * Real.log (1 - y₀) - (((a : ℝ) + b) / 2 - 1) / (1 - y₀) * (y - y₀) -
        (((a : ℝ) + b) / 2 - 1) / 2 * (y - y₀) ^ 2 := by ring
    linarith
  · simp

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Arcs out of `v` that go on for `h` steps. -/
def al (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (v : V) : ℕ :=
  #{i : Fin (d + 1) | (io σ (v, mk false i)).1 ∈ M ∧ (io σ (v, mk false i)).1 ∈ Fl σ M false h}

/-- Arcs into `v` that come from `h` steps. -/
def be (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (v : V) : ℕ :=
  #{i : Fin (d + 1) | (io σ (v, mk true i)).1 ∈ M ∧ (io σ (v, mk true i)).1 ∈ Fl σ M true h}

theorem aH_eq (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {v : V} (hv : v ∈ M) :
    aH σ M h v = if v ∈ Fl σ M true h then al σ M h v else 0 := by
  split_ifs with hf
  · rw [aH, al]
    congr 1
    ext i
    rw [mem_filter, mem_filter, Ho, mem_filter]
    change _ ↔ i ∈ univ ∧ (σ (v, i)).1 ∈ M ∧ (σ (v, i)).1 ∈ Fl σ M false h
    simp [hv, hf]
  · rw [aH, card_eq_zero]
    exact filter_eq_empty_iff.mpr fun i _ hi => hf (mem_filter.mp hi).2.2.2.1

theorem bH_eq (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {v : V} (hv : v ∈ M) :
    bH σ M h v = if v ∈ Fl σ M false h then be σ M h v else 0 := by
  split_ifs with hf
  · rw [bH, be]
    congr 1
    ext i
    rw [mem_filter, mem_filter, mem_Hi', Ho, mem_filter, ap_inv]
    change _ ↔ i ∈ univ ∧ (σ⁻¹ (v, i)).1 ∈ M ∧ (σ⁻¹ (v, i)).1 ∈ Fl σ M true h
    simp [hv, hf]
  · rw [bH, card_eq_zero]
    refine filter_eq_empty_iff.mpr fun i _ hi => hf ?_
    have := (mem_filter.mp (mem_Hi'.mp hi)).2.2.2.2
    rwa [ap_inv] at this

theorem ab_pos (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {v : V} (hv : v ∈ M)
    (ha : 1 ≤ al σ M h v) (hb : 1 ≤ be σ M h v) :
    aH σ M h v = al σ M h v ∧ bH σ M h v = be σ M h v := by
  have f1 : v ∈ Fl σ M false h := by
    obtain ⟨i, hi⟩ := card_pos.mp ha
    exact Fl_succ_subset σ M false h (mem_filter.mpr ⟨mem_univ _, i, (mem_filter.mp hi).2⟩)
  have f2 : v ∈ Fl σ M true h := by
    obtain ⟨i, hi⟩ := card_pos.mp hb
    exact Fl_succ_subset σ M true h (mem_filter.mpr ⟨mem_univ _, i, (mem_filter.mp hi).2⟩)
  rw [aH_eq σ M h hv, bH_eq σ M h hv, ite_eq_left f1, ite_eq_left f2]
  exact ⟨rfl, rfl⟩

theorem sum_aH (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) :
    (Hi σ M h).card = ∑ v ∈ M, aH σ M h v := by
  rw [Hi, card_image_of_injective _ σ.injective,
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := M) fun s hs => (mem_filter.mp hs).2.1]
  refine sum_congr rfl fun v _ => ?_
  rw [aH]
  refine card_bij' (fun s _ => s.2) (fun i _ => (v, i)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, rfl⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _, h1⟩
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2, rfl⟩
  · intro s hs
    obtain ⟨_, rfl⟩ := mem_filter.mp hs
    rfl
  · intro i _; rfl

theorem sum_bH (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) :
    (Hi σ M h).card = ∑ v ∈ M, bH σ M h v := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := M) fun s hs => by
    have := (mem_filter.mp (mem_Hi'.mp hs)).2.2.1
    rwa [ap_inv] at this]
  refine sum_congr rfl fun v _ => ?_
  rw [bH]
  refine card_bij' (fun s _ => s.2) (fun i _ => (v, i)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, rfl⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _, h1⟩
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2, rfl⟩
  · intro s hs
    obtain ⟨_, rfl⟩ := mem_filter.mp hs
    rfl
  · intro i _; rfl

theorem card_ports (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) (v : V) :
    aH σ M h v + cH σ M h v + bH σ M h v ≤ (Pt σ M v).card := by
  have h1 : (Pt σ M v).card = #{i : Fin (d + 1) | (σ (v, i)).1 ∈ M} +
      #{j : Fin (d + 1) | (σ⁻¹ (v, j)).1 ∈ M} := by
    rw [Pt, card_filter, card_filter, card_filter, Fintype.sum_sum_type]; rfl
  have h2 : aH σ M h v + cH σ M h v ≤ #{i : Fin (d + 1) | (σ (v, i)).1 ∈ M} := by
    rw [aH, cH, ← card_union_of_disjoint]
    · refine card_le_card fun i hi => ?_
      rcases mem_union.mp hi with hi | hi
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hi).2).2.2.1⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
    · rw [Finset.disjoint_left]
      exact fun i hi hi' => (mem_filter.mp hi').2.2 (mem_filter.mp hi).2
  have h3 : bH σ M h v ≤ #{j : Fin (d + 1) | (σ⁻¹ (v, j)).1 ∈ M} := by
    refine card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (mem_filter.mp (mem_Hi'.mp (mem_filter.mp hj).2)).2.1
  omega

/-- The factor of one vertex. -/
theorem Lv_le (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {θ y : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hy : 0 < y) (hy1 : y < 1) {v : V} (hv : v ∈ M) :
    Lv σ M h θ y v ≤ (1 + √θ * (1 + (Pt σ M v).card) ^ 2) * Real.exp (ph y (al σ M h v) (be σ M h v) -
      ((aH σ M h v : ℝ) + bH σ M h v) / 2 * Real.log (1 - y)) := by
  set a := aH σ M h v with ha
  set b := bH σ M h v with hb
  set c := cH σ M h v with hc
  set D := (Pt σ M v).card with hD
  have hports : a + c + b ≤ D := card_ports σ M h v
  have hports' : (a : ℝ) + c + b ≤ D := by exact_mod_cast hports
  have y1 : 0 < 1 - y := by linarith
  set x := y / (1 - y) with hx
  have x0 : 0 < x := div_pos hy y1
  have X2 : √x ^ 2 = x := Real.sq_sqrt x0.le
  have X0 : 0 ≤ √x := Real.sqrt_nonneg _
  have s0 : 0 < √θ := Real.sqrt_pos.mpr h0
  have s2 : √θ ^ 2 = θ := Real.sq_sqrt h0.le
  have s1 : √θ ≤ 1 := Real.sqrt_le_one.mpr h1
  have ux : 1 + x = (1 - y)⁻¹ := by rw [hx]; field_simp; ring
  have lu : Real.log (1 - y) ≤ 0 := Real.log_nonpos y1.le (by linarith)
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have e : Lv σ M h θ y v = 1 + θ * (1 + c) + √x * (√θ * (a + (1 + c) * b)) + x * (a * b) := by
    rw [Lv, ← ha, ← hb, ← hc, ← hx]
    have : θ * (1 + c) * (√x / √θ * b) = √x * (√θ * ((1 + c) * b)) := by
      nth_rewrite 1 [← s2]; field_simp
    have h3 : √x * √θ * a * (√x / √θ * b) = x * (a * b) := by
      nth_rewrite 3 [← X2]; field_simp
    linear_combination this + h3
  set r := √θ * (1 + (D : ℝ)) ^ 2 with hr
  -- the small terms
  have small : θ * (1 + c) + √θ * (a + (1 + c) * b) ≤ r := by
    have h3 : θ ≤ √θ := by nlinarith
    have h4 : θ * (1 + c) ≤ √θ * (1 + c) := by gcongr
    have h5 : (1 + (c : ℝ)) + (a + (1 + c) * b) ≤ (1 + D) ^ 2 := by nlinarith
    calc _ ≤ √θ * ((1 + (c : ℝ)) + (a + (1 + c) * b)) := by linarith
      _ ≤ r := by rw [hr]; gcongr
  have t0 : 0 ≤ θ * (1 + (c : ℝ)) := by positivity
  have t1 : 0 ≤ √θ * ((a : ℝ) + (1 + c) * b) := by positivity
  have r0 : 0 ≤ r := by positivity
  by_cases hab : 1 ≤ al σ M h v ∧ 1 ≤ be σ M h v
  · obtain ⟨ea, eb⟩ := ab_pos σ M h hv hab.1 hab.2
    have ha1 : (1 : ℝ) ≤ a := by rw [ha, ea]; exact_mod_cast hab.1
    have hb1 : (1 : ℝ) ≤ b := by rw [hb, eb]; exact_mod_cast hab.2
    have hab1 : (1 : ℝ) ≤ a * b := by nlinarith
    have p1 : 0 < 1 + y * ((a : ℝ) * b - 1) := by
      have : 0 ≤ y * ((a : ℝ) * b - 1) := mul_nonneg hy.le (by linarith)
      linarith
    have ex : Real.exp (ph y (al σ M h v) (be σ M h v) - ((a : ℝ) + b) / 2 * Real.log (1 - y)) =
        1 + x * (a * b) := by
      rw [ph, ite_eq_left hab, ← ea, ← eb, ← ha, ← hb]
      have : (((a : ℝ) + b) / 2 - 1) * Real.log (1 - y) + Real.log (1 + y * (a * b - 1)) -
          ((a : ℝ) + b) / 2 * Real.log (1 - y) = Real.log ((1 + y * (a * b - 1)) / (1 - y)) := by
        rw [Real.log_div p1.ne' y1.ne']; ring
      rw [this, Real.exp_log (div_pos p1 y1), hx]
      field_simp; ring
    rw [ex, e]
    have X1 : √x ≤ 1 + x * (a * b) := by
      have : √x ≤ 1 + x := by nlinarith [sq_nonneg (√x - 1)]
      have : x ≤ x * (a * b) := le_mul_of_one_le_right x0.le hab1
      linarith
    have g1 : (1 : ℝ) ≤ 1 + x * (a * b) := by
      have : 0 ≤ x * ((a : ℝ) * b) := by positivity
      linarith
    have k1 : √x * (√θ * (a + (1 + c) * b)) ≤ (1 + x * (a * b)) * (√θ * (a + (1 + c) * b)) := by gcongr
    have k2 : θ * (1 + c) ≤ (1 + x * (a * b)) * (θ * (1 + c)) := le_mul_of_one_le_left t0 g1
    have k3 := mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ 1 + x * ((a : ℝ) * b))
    linarith
  · -- one of the numbers is zero
    have hz : (a : ℝ) * b = 0 := by
      rw [mul_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_zero, ha, hb, aH_eq σ M h hv, bH_eq σ M h hv]
      rw [not_and_or, not_le, not_le, Nat.lt_one_iff, Nat.lt_one_iff] at hab
      rcases hab with h3 | h3
      · left; rw [h3]; simp
      · right; rw [h3]; simp
    rw [ph, ite_eq_right hab, zero_sub, e, hz, mul_zero, add_zero]
    by_cases hs : a + b = 0
    · have ha' : (a : ℝ) = 0 := by exact_mod_cast (by omega : a = 0)
      have hb' : (b : ℝ) = 0 := by exact_mod_cast (by omega : b = 0)
      rw [ha', hb'] at small ⊢
      simp only [mul_zero, add_zero, zero_div, zero_mul, neg_zero, Real.exp_zero, mul_one] at small ⊢
      linarith
    · have hs1 : (1 : ℝ) ≤ a + b := by exact_mod_cast (by omega : 1 ≤ a + b)
      have g1 : √(1 + x) ≤ Real.exp (-(((a : ℝ) + b) / 2 * Real.log (1 - y))) := by
        have h3 : √(1 + x) = Real.exp (-(1 / 2 * Real.log (1 - y))) := by
          rw [ux, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.mpr y1), Real.log_inv]
          congr 1; ring
        rw [h3, Real.exp_le_exp]
        nlinarith
      have g2 : 1 ≤ √(1 + x) := Real.one_le_sqrt.mpr (by linarith)
      have g3 : √x ≤ √(1 + x) := Real.sqrt_le_sqrt (by linarith)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left g1 (by linarith))
      have k1 : √x * (√θ * (a + (1 + c) * b)) ≤ √(1 + x) * (√θ * (a + (1 + c) * b)) := by gcongr
      have k2 : θ * (1 + c) ≤ √(1 + x) * (θ * (1 + c)) := le_mul_of_one_le_left t0 g2
      have k3 := mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ √(1 + x))
      linarith

/-- **The product over the vertices.** -/
theorem prod_Lv_le (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {θ y : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1) (hy : 0 < y) (hy1 : y < 1) :
    (1 - y) ^ (Hi σ M h).card * ∏ v ∈ M, Lv σ M h θ y v ≤
      Real.exp (√θ * ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2 +
        ∑ v ∈ M, ph y (al σ M h v) (be σ M h v)) := by
  have y1 : 0 < 1 - y := by linarith
  have s0 : 0 ≤ √θ := Real.sqrt_nonneg _
  have Lv0 : ∀ v ∈ M, 0 ≤ Lv σ M h θ y v := fun v _ => by
    have : 0 ≤ y / (1 - y) := by positivity
    rw [Lv]; positivity
  have h2 : ∏ v ∈ M, Lv σ M h θ y v ≤ ∏ v ∈ M, Real.exp (√θ * (1 + ((Pt σ M v).card : ℝ)) ^ 2 +
      (ph y (al σ M h v) (be σ M h v) - ((aH σ M h v : ℝ) + bH σ M h v) / 2 * Real.log (1 - y))) := by
    refine Finset.prod_le_prod₀ Lv0 fun v hv => (Lv_le σ M h h0 h1 hy hy1 hv).trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [add_comm]; exact Real.add_one_le_exp _
  have hL : ((Hi σ M h).card : ℝ) = ∑ v ∈ M, ((aH σ M h v : ℝ) + bH σ M h v) / 2 := by
    rw [← sum_div, sum_add_distrib]
    have e1 : ((Hi σ M h).card : ℝ) = ∑ v ∈ M, (aH σ M h v : ℝ) := by exact_mod_cast sum_aH σ M h
    have e2 : ((Hi σ M h).card : ℝ) = ∑ v ∈ M, (bH σ M h v : ℝ) := by exact_mod_cast sum_bH σ M h
    rw [← e1, ← e2]; ring
  have h3 : (1 - y) ^ (Hi σ M h).card = Real.exp ((Hi σ M h).card * Real.log (1 - y)) := by
    rw [Real.exp_natCast_mul, Real.exp_log y1]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_sum, h3, ← Real.exp_add]
  congr 1
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hL]
  ring

/-- **The bound for the average.** -/
theorem anneal_bound (σ : Perm (V × Fin (d + 1))) (M : Finset V) (h : ℕ) {θ y₀ : ℝ} (h0 : 0 < θ)
    (h1 : θ ≤ 1) (hy0 : 0 < y₀) (hy1 : y₀ < 1) (cb mb : ℝ) (hm : 0 < mb) :
    ∑ π ∈ Kp (Hi σ M h), Wh (π * σ) M h θ ≤ (Kp (Hi σ M h)).card * (((Hi σ M h).card + 1) *
      Real.exp (√θ * ∑ v ∈ M, (1 + ((Pt σ M v).card : ℝ)) ^ 2 +
        ∑ v ∈ M, ph y₀ (al σ M h v) (be σ M h v) +
        (|∑ v ∈ M, ph' y₀ (al σ M h v) (be σ M h v) - cb| +
          |∑ v ∈ M, pm (al σ M h v) (be σ M h v) - mb| + cb ^ 2 / (2 * mb)))) := by
  refine anneal σ M h h0 fun y hy => (prod_Lv_le σ M h h0 h1 hy.1 hy.2).trans ?_
  rw [Real.exp_le_exp, add_assoc]
  refine add_le_add le_rfl ?_
  have h2 : ∑ v ∈ M, ph y (al σ M h v) (be σ M h v) ≤ ∑ v ∈ M, ph y₀ (al σ M h v) (be σ M h v) +
      (∑ v ∈ M, ph' y₀ (al σ M h v) (be σ M h v)) * (y - y₀) -
      (∑ v ∈ M, pm (al σ M h v) (be σ M h v)) / 2 * (y - y₀) ^ 2 := by
    rw [sum_mul, sum_div, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun v _ => ph_le hy0.le hy1 hy.1.le hy.2 _ _
  set B := ∑ v ∈ M, ph' y₀ (al σ M h v) (be σ M h v)
  set C := ∑ v ∈ M, pm (al σ M h v) (be σ M h v)
  set u := y - y₀ with hu
  have u1 : |u| ≤ 1 := by rw [abs_le, hu]; constructor <;> linarith [hy.1, hy.2]
  have u2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) u1
  have g1 : (B - cb) * u ≤ |B - cb| := by
    calc (B - cb) * u ≤ |(B - cb) * u| := le_abs_self _
      _ = |B - cb| * |u| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) u1
  have g2 : -((C - mb) / 2 * u ^ 2) ≤ |C - mb| := by
    calc -((C - mb) / 2 * u ^ 2) ≤ |(C - mb) / 2 * u ^ 2| := neg_le_abs _
      _ = |C - mb| / 2 * u ^ 2 := by rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg u), abs_two]
      _ ≤ |C - mb| / 2 * 1 := by gcongr
      _ ≤ _ := by linarith [abs_nonneg (C - mb)]
  have g3 : cb * u - mb / 2 * u ^ 2 ≤ cb ^ 2 / (2 * mb) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (cb - mb * u)]
  linarith

end
end CubeCount
