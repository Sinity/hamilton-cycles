import Products30.Box
import Products30.Gray
import Products30.Weights

/-!
# A cover by long cycles

`long_cover`: one admissible factor and `2 h` bipartite graphs with small residuals have a cover all
of whose cycles have at least `2 ^ h - 2` vertices.
-/

namespace ProductCycles
open Finset SimpleGraph

/-! ### Labels of the cube -/

section cube
variable {h : ℕ} (γ : ZMod (2 ^ h) ≃ (Fin h → Bool))

/-- The words of length `2 h` as pairs of positions on the Gray code. -/
def pos : (Fin h ⊕ Fin h → Bool) ≃ Lab (2 ^ h) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (γ.symm.prodCongr γ.symm)

theorem pos_inl (b : Fin h ⊕ Fin h → Bool) (i : Fin h) : b (.inl i) = γ (pos γ b).1 i := by
  simp [pos, Equiv.sumArrowEquivProdArrow]
theorem pos_inr (b : Fin h ⊕ Fin h → Bool) (i : Fin h) : b (.inr i) = γ (pos γ b).2 i := by
  simp [pos, Equiv.sumArrowEquivProdArrow]

variable {γ}
theorem arc_flip (g1 : ∀ t, Flip (γ t) (γ (t + 1))) (g2 : Flip (γ 0) (γ 3))
    {b b' : Fin h ⊕ Fin h → Bool} (hb : Arc (pos γ b) (pos γ b')) : Flip b b' := by
  rcases hb with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · obtain ⟨i, h1, h2⟩ := g1 (pos γ b).2
    refine ⟨.inr i, by rw [pos_inr γ b', pos_inr γ b, e2, h1], ?_⟩
    rintro (j | j) hj
    · rw [pos_inl γ b', pos_inl γ b, e1]
    · rw [pos_inr γ b', pos_inr γ b, e2, h2 j fun e => hj (by rw [e])]
  · obtain ⟨i, h1, h2⟩ := g1 (pos γ b).1
    refine ⟨.inl i, by rw [pos_inl γ b', pos_inl γ b, e1, h1], ?_⟩
    rintro (j | j) hj
    · rw [pos_inl γ b', pos_inl γ b, e1, h2 j fun e => hj (by rw [e])]
    · rw [pos_inr γ b', pos_inr γ b, e2]
  · obtain ⟨i, h1, h2⟩ := g2
    refine ⟨.inl i, by rw [pos_inl γ b', pos_inl γ b, e0, e1, h1], ?_⟩
    rintro (j | j) hj
    · rw [pos_inl γ b', pos_inl γ b, e0, e1, h2 j fun e => hj (by rw [e])]
    · rw [pos_inr γ b', pos_inr γ b, e2]

theorem ps_cast (k : ℕ) : ps (k : ZMod 2) = (-1) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, (ZMod.natCast_eq_zero_iff _ _).2 h.two_dvd]; simp [ps]
  · obtain ⟨j, rfl⟩ := h
    have : ((2 * j + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide]; ring
    rw [this, Odd.neg_one_pow ⟨j, rfl⟩]; simp [ps]

theorem pos_parity [NeZero (2 ^ h)] (hn : 2 ∣ 2 ^ h) (g3 : ∀ t, ∏ i, bs (γ t i) = (-1) ^ t.val)
    (b : Fin h ⊕ Fin h → Bool) : ∏ i, bs (b i) = ps (par hn (pos γ b)) := by
  rw [Fintype.prod_sum_type]
  simp only [pos_inl γ b, pos_inr γ b, g3]
  rw [par, cls_val, cls_val, ← Nat.cast_add, ps_cast, pow_add]
end cube

/-! ### Products of factors near one -/

theorem prod_near {I : Type*} [Fintype I] [Nonempty I] {x : I → ℝ} {ε : ℝ}
    (hx : ∀ i, |x i| ≤ ε) : |∏ i, (1 + x i) - (1 + ∏ i, x i)| ≤ (1 + ε) ^ Fintype.card I - 1 := by
  classical
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hx (Classical.arbitrary I))
  have e1 : ∏ i, (1 + x i) = ∑ t ∈ (univ : Finset I).powerset, ∏ i ∈ t, x i := prod_one_add _
  have e2 : (1 + ε) ^ Fintype.card I = ∑ t ∈ (univ : Finset I).powerset, ∏ _i ∈ t, ε := by
    rw [← prod_one_add]; simp
  have h0 : (∅ : Finset I) ∈ (univ : Finset I).powerset := by simp
  have h1 : (univ : Finset I) ∈ (univ : Finset I).powerset.erase ∅ := by
    simp [univ_nonempty.ne_empty]
  rw [e1, e2, ← add_sum_erase _ _ h0, ← add_sum_erase _ _ h1, ← add_sum_erase _ _ h0]
  simp only [prod_empty]
  rw [show ∀ a b : ℝ, 1 + (a + b) - (1 + a) = b by intros; ring, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun t _ _ => prod_nonneg fun _ _ => hε))
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hx i

/-! ### Splitting the unit mass of a vertex among its edges -/

section shares
variable {V : Type*} [Fintype V] [DecidableEq V] (ε : V → Bool) (W : V → V → ℝ)

/-- The weight of an edge that is given with its end of sign `false` first. -/
noncomputable def wp (e : V × V) : ℝ := if ε e.1 = false ∧ ε e.2 = true then W e.1 e.2 else 0

/-- The end of an edge. -/
def ed (e : V × V) (b : Bool) : V := if b then e.2 else e.1

/-- The share of an edge at one of its ends. -/
noncomputable def share (e : V × V) (b : Bool) : ℝ := wp ε W e / ∑ y, W (ed e b) y

/-- The mean share and the relative deviation. -/
noncomputable def cof (e : V × V) : ℝ :=
  wp ε W e * (1 / ∑ y, W e.1 y + 1 / ∑ y, W e.2 y) / 2
noncomputable def dev (e : V × V) : ℝ :=
  (∑ y, W e.2 y - ∑ y, W e.1 y) / (∑ y, W e.1 y + ∑ y, W e.2 y)

variable {ε W}
omit [DecidableEq V] in
theorem share_eq (hD : ∀ x, 0 < ∑ y, W x y) (e : V × V) (b : Bool) :
    share ε W e b = cof ε W e * (1 + dev W e * bs b) := by
  have h1 := hD e.1
  have h2 := hD e.2
  have h3 : ∑ y, W e.1 y + ∑ y, W e.2 y ≠ 0 := by positivity
  unfold share cof dev
  cases b
  · simp only [ed, bs]; simp only [Bool.false_eq_true, ite_false]; field_simp; ring
  · simp only [ed, bs]; simp only [ite_true]; field_simp; ring

omit [DecidableEq V] in
theorem dev_le {ρ : ℝ} (hρ : ρ < 1) (hD : ∀ x, |1 - ∑ y, W x y| ≤ ρ) (e : V × V) :
    |dev W e| ≤ ρ := by
  have h1 := abs_le.1 (hD e.1)
  have h2 := abs_le.1 (hD e.2)
  have h3 : 0 < ∑ y, W e.1 y + ∑ y, W e.2 y := by linarith [h1.2, h2.2]
  rw [dev, abs_div, abs_of_pos h3, div_le_iff₀ h3, abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, (abs_nonneg _).trans (hD e.1)]

theorem share_sum (hD : ∀ x, 0 < ∑ y, W x y) (hs : ∀ x y, W x y = W y x)
    (hε : ∀ x y, W x y ≠ 0 → ε y = !ε x) (y : V) :
    ∑ e : V × V, ∑ b, (if ed e b = y then share ε W e b else 0) = 1 := by
  have h1 : ∀ e : V × V, ∑ b, (if ed e b = y then share ε W e b else 0) =
      (if e.1 = y then wp ε W e / ∑ x, W y x else 0) +
      (if e.2 = y then wp ε W e / ∑ x, W y x else 0) := by
    intro e
    rw [Fintype.sum_bool, add_comm]
    simp only [ed, share, Bool.false_eq_true, ite_false, ite_true]
    congr 1
    · split_ifs with h <;> simp [h]
    · split_ifs with h <;> simp [h]
  rw [sum_congr rfl fun e _ => h1 e, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h2 : ∑ x, ∑ x', (if (x, x').1 = y then wp ε W (x, x') / ∑ x, W y x else 0) =
      ∑ x', wp ε W (y, x') / ∑ x, W y x := by
    rw [sum_comm]; exact sum_congr rfl fun x' _ => by simp
  have h3 : ∑ x, ∑ x', (if (x, x').2 = y then wp ε W (x, x') / ∑ x, W y x else 0) =
      ∑ x', wp ε W (x', y) / ∑ x, W y x := by
    exact sum_congr rfl fun x' _ => by simp
  rw [h2, h3, ← sum_add_distrib]
  have h4 : ∀ x', wp ε W (y, x') / ∑ x, W y x + wp ε W (x', y) / ∑ x, W y x =
      W y x' / ∑ x, W y x := by
    intro x'
    rw [← add_div]; congr 1
    by_cases h0 : W y x' = 0
    · simp [wp, h0, hs x' y]
    · have := hε _ _ h0
      unfold wp
      cases hy : ε y <;> simp [hy, this, hs x' y]
  rw [sum_congr rfl fun x' _ => h4 x', ← sum_div]
  exact div_self (hD y).ne'
end shares

/-- Splitting every vertex of a product among the boxes. -/
theorem sum_boxes {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (s : ∀ i, V i × V i → Bool → ℝ)
    (hs : ∀ i y, ∑ e : V i × V i, ∑ b, (if ed e b = y then s i e b else 0) = 1)
    (Φ : (∀ i, V i) → ℝ) : ∑ f : ∀ i, V i × V i, ∑ b : I → Bool,
      (∏ i, s i (f i) (b i)) * Φ (fun i => ed (f i) (b i)) = ∑ y, Φ y := by
  have h1 : ∀ (f : ∀ i, V i × V i) (b : I → Bool), (∏ i, s i (f i) (b i)) *
      Φ (fun i => ed (f i) (b i)) =
      ∑ y : ∀ i, V i, Φ y * ∏ i, (if ed (f i) (b i) = y i then s i (f i) (b i) else 0) := by
    intro f b
    rw [sum_eq_single (fun i => ed (f i) (b i))]
    · simp [mul_comm]
    · intro y _ hy
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ i) (by rw [ite_eq_right fun e => hi e.symm]), mul_zero]
    · simp
  simp only [h1]
  rw [sum_congr rfl fun f _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_sum]
  have h2 : ∀ f : ∀ i, V i × V i, ∑ b : I → Bool, ∏ i,
      (if ed (f i) (b i) = y i then s i (f i) (b i) else 0) =
      ∏ i, ∑ b, (if ed (f i) b = y i then s i (f i) b else 0) := fun f =>
    (Fintype.prod_sum fun i b => if ed (f i) b = y i then s i (f i) b else 0).symm
  rw [sum_congr rfl fun f _ => h2 f,
    ← Fintype.prod_sum fun i (e : V i × V i) => ∑ b, (if ed e b = y i then s i e b else 0),
    prod_congr rfl fun i _ => hs i (y i)]
  simp

/-- The weights of the labels in one box satisfy the hypotheses of `box_cut`. -/
theorem box_weights {h : ℕ} (hh : 2 ≤ h) {γ : ZMod (2 ^ h) ≃ (Fin h → Bool)} [NeZero (2 ^ h)]
    (hn : 2 ∣ 2 ^ h) (g3 : ∀ t, ∏ i, bs (γ t i) = (-1) ^ t.val) (β : Fin h ⊕ Fin h → ℝ) {ε : ℝ}
    (hβ : ∀ i, |β i| ≤ ε) :
    (∀ x, |∏ i, (1 + β i * bs ((pos γ).symm x i)) - (1 + ps (par hn x) * ∏ i, β i)| ≤
      (1 + ε) ^ (2 * h) - 1) ∧
    ∀ p, ∑ x with par hn x = p,
      (∏ i, (1 + β i * bs ((pos γ).symm x i)) - (1 + ps p * ∏ i, β i)) = 0 := by
  have : Nonempty (Fin h ⊕ Fin h) := ⟨.inl ⟨0, by omega⟩⟩
  have hc : Fintype.card (Fin h ⊕ Fin h) = 2 * h := by simp; ring
  have hp : ∀ x, ∏ i, bs ((pos γ).symm x i) = ps (par hn x) := fun x => by
    rw [pos_parity hn g3, Equiv.apply_symm_apply]
  refine ⟨fun x => ?_, ?_⟩
  · have := prod_near (x := fun i => β i * bs ((pos γ).symm x i)) (ε := ε) fun i => by
      rw [abs_mul, bs_abs, mul_one]; exact hβ i
    rw [prod_mul_distrib, hp, hc] at this
    rwa [mul_comm (∏ i, β i)] at this
  · -- the sums over both parities
    let u : Lab (2 ^ h) → ℝ := fun x =>
      ∏ i, (1 + β i * bs ((pos γ).symm x i)) - (1 + ps (par hn x) * ∏ i, β i)
    have t1 : ∑ x : Lab (2 ^ h), ∏ i, (1 + β i * bs ((pos γ).symm x i)) =
        2 ^ Fintype.card (Fin h ⊕ Fin h) := by
      rw [Equiv.sum_comp (pos γ).symm (fun b => ∏ i, (1 + β i * bs (b i))),
        ← Fintype.prod_sum fun i b => 1 + β i * bs b]
      simp only [Fintype.sum_bool, bs]
      rw [prod_congr rfl fun i _ => show _ = (2 : ℝ) by simp; ring]
      simp
    have t2 : ∑ x : Lab (2 ^ h), ps (par hn x) = 0 := by
      simp only [← hp]
      rw [Equiv.sum_comp (pos γ).symm (fun b => ∏ i, bs (b i)), ← Fintype.prod_sum fun _ b => bs b]
      simp only [Fintype.sum_bool, bs]
      rw [prod_congr rfl fun i _ => show _ = (0 : ℝ) by simp]
      simp; omega
    have t3 : ∑ x : Lab (2 ^ h), ps (par hn x) * ∏ i, (1 + β i * bs ((pos γ).symm x i)) =
        2 ^ Fintype.card (Fin h ⊕ Fin h) * ∏ i, β i := by
      simp only [← hp, ← prod_mul_distrib]
      rw [Equiv.sum_comp (pos γ).symm (fun b => ∏ i, bs (b i) * (1 + β i * bs (b i))),
        ← Fintype.prod_sum fun i b => bs b * (1 + β i * bs b)]
      simp only [Fintype.sum_bool, bs]
      rw [prod_congr rfl fun i _ => show _ = 2 * β i by simp; ring, prod_mul_distrib]
      simp
    have t4 : (Fintype.card (Lab (2 ^ h)) : ℝ) = 2 ^ Fintype.card (Fin h ⊕ Fin h) := by
      rw [← Fintype.card_congr (pos γ)]; simp
    have sq : ∀ p, ps p * ps p = 1 := fun p => by unfold ps; split_ifs <;> norm_num
    have a1 : ∑ x, u x = 0 := by
      simp only [u]
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, t1, t2, sum_const, card_univ, nsmul_eq_mul,
        t4]; ring
    have a2 : ∑ x, ps (par hn x) * u x = 0 := by
      have : ∀ x, ps (par hn x) * u x = ps (par hn x) * ∏ i, (1 + β i * bs ((pos γ).symm x i)) -
          ps (par hn x) - ∏ i, β i := fun x => by
        simp only [u]; linear_combination -(∏ i, β i) * sq (par hn x)
      rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, sum_sub_distrib, t3, t2, sum_const,
        card_univ, nsmul_eq_mul, t4]; ring
    have a3 : ∀ f : Lab (2 ^ h) → ℝ, ∑ x, f x = ∑ x with par hn x = 0, f x +
        ∑ x with par hn x = 1, f x := fun f => by
      rw [← sum_filter_add_sum_filter_not univ (fun x => par hn x = 0)]
      congr 1
      refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
      rcases two_cases (par hn x) with h | h <;> rw [h] <;> decide
    rw [a3] at a1 a2
    have a4 : ∑ x with par hn x = 0, ps (par hn x) * u x = ∑ x with par hn x = 0, u x :=
      sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]; simp [ps]
    have a5 : ∑ x with par hn x = 1, ps (par hn x) * u x = -∑ x with par hn x = 1, u x := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]; simp [ps]
    rw [a4, a5] at a2
    intro p
    have a6 : ∑ x with par hn x = p, (∏ i, (1 + β i * bs ((pos γ).symm x i)) -
        (1 + ps p * ∏ i, β i)) = ∑ x with par hn x = p, u x :=
      sum_congr rfl fun x hx => by simp only [u, (mem_filter.1 hx).2]
    rw [a6]
    rcases two_cases p with rfl | rfl <;> linarith

end ProductCycles
