import Products30.Products
import Products30.Admissible

/-!
# Weights with small residuals, and covers

`Good ρ H`: the graph `H` has a sign that changes along edges and nonnegative symmetric weights on
its edges whose sums at the vertices differ from `1` by at most `ρ`. Residuals multiply in products.
-/

namespace ProductCycles
open Finset SimpleGraph

/-- `H` is bipartite with weights of residual at most `ρ`. -/
def Good {V : Type*} [Fintype V] (ρ : ℝ) (H : SimpleGraph V) : Prop :=
  ∃ (ε : V → Bool) (W : V → V → ℝ), (∀ x y, H.Adj x y → ε y = !ε x) ∧ (∀ x y, 0 ≤ W x y) ∧
    (∀ x y, W x y = W y x) ∧ (∀ x y, W x y ≠ 0 → H.Adj x y) ∧ ∀ x, |1 - ∑ y, W x y| ≤ ρ

theorem Good.iso {V V' : Type*} [Fintype V] [Fintype V'] {ρ : ℝ} {G : SimpleGraph V}
    {H : SimpleGraph V'} (e : G ≃g H) (h : Good ρ H) : Good ρ G := by
  obtain ⟨ε, W, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun x => ε (e x), fun x y => W (e x) (e y), fun x y h => h1 _ _ (e.map_adj_iff.2 h),
    fun x y => h2 _ _, fun x y => h3 _ _, fun x y h => e.map_adj_iff.1 (h4 _ _ h), fun x => ?_⟩
  have := e.toEquiv.sum_comp (fun y => W (e x) y)
  refine (le_of_eq ?_).trans (h5 (e x))
  rw [← this]; rfl

/-- The sum in a row of a product. -/
theorem prod_row {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (a : A) (b : B) (f : A → ℝ) (g : B → ℝ) :
    ∑ y : A × B, ((if b = y.2 then f y.1 else 0) + if a = y.1 then g y.2 else 0) =
      ∑ x, f x + ∑ x, g x := by
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · exact sum_congr rfl fun x _ => by simp
  · rw [sum_comm]; exact sum_congr rfl fun x _ => by simp

theorem Good.prod {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {ρ ρ' : ℝ}
    {G : SimpleGraph A} {H : SimpleGraph B} (r1 : ρ ≤ 1) (r2 : ρ' ≤ 1) (h : Good ρ G)
    (h' : Good ρ' H) : Good (ρ * ρ') (G □ H) := by
  obtain ⟨ε, W, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ε', W', h1', h2', h3', h4', h5'⟩ := h'
  set R : A → ℝ := fun x => 1 - ∑ y, W x y with hR
  set R' : B → ℝ := fun x => 1 - ∑ y, W' x y with hR'
  have p1 : ∀ x, 0 ≤ (1 + R x) / 2 := fun x => by have := abs_le.1 ((h5 x).trans r1); linarith
  have p2 : ∀ x, 0 ≤ (1 + R' x) / 2 := fun x => by have := abs_le.1 ((h5' x).trans r2); linarith
  refine ⟨fun x => xor (ε x.1) (ε' x.2),
    fun x y => (if x.2 = y.2 then W x.1 y.1 * ((1 + R' x.2) / 2) else 0) +
      if x.1 = y.1 then W' x.2 y.2 * ((1 + R x.1) / 2) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    beta_reduce
    rcases boxProd_adj.1 hxy with ⟨a, e⟩ | ⟨a, e⟩
    · rw [h1 _ _ a, ← e]; cases ε x.1 <;> cases ε' x.2 <;> rfl
    · rw [h1' _ _ a, ← e]; cases ε x.1 <;> cases ε' x.2 <;> rfl
  · intro x y
    refine add_nonneg ?_ ?_ <;> split_ifs
    · exact mul_nonneg (h2 _ _) (p2 _)
    · exact le_rfl
    · exact mul_nonneg (h2' _ _) (p1 _)
    · exact le_rfl
  · intro x y
    beta_reduce
    congr 1
    · by_cases e : x.2 = y.2
      · simp only [e, ite_true, h3 x.1]
      · simp only [e, Ne.symm e, ite_false]
    · by_cases e : x.1 = y.1
      · simp only [e, ite_true, h3' x.2]
      · simp only [e, Ne.symm e, ite_false]
  · intro x y hxy
    beta_reduce at hxy
    rw [boxProd_adj]
    by_contra! hn
    refine hxy ?_
    have a1 : (if x.2 = y.2 then W x.1 y.1 * ((1 + R' x.2) / 2) else 0) = 0 := by
      split_ifs with e
      · by_cases h0 : W x.1 y.1 = 0
        · rw [h0, zero_mul]
        · exact absurd e (hn.1 (h4 _ _ h0))
      · rfl
    have a2 : (if x.1 = y.1 then W' x.2 y.2 * ((1 + R x.1) / 2) else 0) = 0 := by
      split_ifs with e
      · by_cases h0 : W' x.2 y.2 = 0
        · rw [h0, zero_mul]
        · exact absurd e (hn.2 (h4' _ _ h0))
      · rfl
    rw [a1, a2, add_zero]
  · rintro ⟨a, b⟩
    have e : (1 : ℝ) - ∑ y : A × B, ((if b = y.2 then W a y.1 * ((1 + R' b) / 2) else 0) +
        if a = y.1 then W' b y.2 * ((1 + R a) / 2) else 0) = R a * R' b := by
      rw [prod_row a b (fun y => W a y * ((1 + R' b) / 2)) (fun y => W' b y * ((1 + R a) / 2)),
        ← sum_mul, ← sum_mul, show ∑ y, W a y = 1 - R a by simp [hR],
        show ∑ y, W' b y = 1 - R' b by simp [hR']]
      ring
    rw [e, abs_mul]
    exact mul_le_mul (h5 a) (h5' b) (abs_nonneg _) ((abs_nonneg _).trans (h5 a))

/-- A tree with at most `m` vertices has weights `2/m`. -/
theorem good_tree {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    (h2 : 2 ≤ Fintype.card V) (hk : Fintype.card V ≤ m) : Good (1 - 2 / m) T := by
  classical
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have c : T.Coloring Bool := hT.colorable_two.toColoring (by simp)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 h2
  refine ⟨c, fun x y => if T.Adj x y then 2 / m else 0, fun x y h => ?_, fun x y => ?_,
    fun x y => by simp only [T.adj_comm], fun x y h => ?_, fun x => ?_⟩
  · have := c.valid h
    revert this; cases c x <;> cases c y <;> simp
  · beta_reduce
    split_ifs
    · positivity
    · exact le_rfl
  · by_contra h'; simp [h'] at h
  · have e : ∑ y, (if T.Adj x y then (2 : ℝ) / m else 0) = T.degree x * (2 / m) := by
      rw [← sum_filter, sum_const, ← T.card_neighborFinset_eq_degree, T.neighborFinset_eq_filter,
        nsmul_eq_mul]
    rw [e]
    have d1 : (1 : ℝ) ≤ T.degree x := by
      exact_mod_cast hT.connected.preconnected.degree_pos_of_nontrivial x
    have d2 : (T.degree x : ℝ) + 1 ≤ m := by exact_mod_cast (T.degree_lt_card_verts x).trans_le hk
    have e1 : (2 : ℝ) / m * m = 2 := by field_simp
    have p : (0 : ℝ) < 2 / m := by positivity
    rw [abs_le]
    constructor <;> nlinarith

theorem good_boxPi {m : ℕ} (k : ℕ) (hm : 2 ≤ m) (V : Fin k → Type) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i))
    (hG : ∀ i, (G i).IsTree ∧ 2 ≤ Fintype.card (V i) ∧ Fintype.card (V i) ≤ m) :
    Good ((1 - 2 / (m : ℝ)) ^ k) (boxPi G) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have q0 : 0 ≤ 1 - 2 / (m : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hm'
  have q1 : 1 - 2 / (m : ℝ) ≤ 1 := by have : (0 : ℝ) ≤ 2 / m := by positivity
                                      linarith
  refine boxPi_induction (fun k {X} _ _ G => Good ((1 - 2 / (m : ℝ)) ^ k) G)
    (fun _ {X Y} _ _ _ _ {G H} e h => h.iso e) (fun {X} _ _ _ G => ?_)
    (fun {X} _ _ G => G.IsTree ∧ 2 ≤ Fintype.card X ∧ Fintype.card X ≤ m)
    (fun k {X Y} _ _ _ _ G H h1 h2 => ?_) k V G hG
  · refine ⟨fun _ => true, fun _ _ => 0, fun x y h => ?_, fun _ _ => le_rfl, fun _ _ => rfl,
      fun x y h => absurd rfl h, fun x => by simp⟩
    exact absurd (Subsingleton.elim x y) h.ne
  · rw [pow_succ']
    exact (good_tree h1.1 h1.2.1 h1.2.2).prod q1 (pow_le_one₀ q0 q1) h2

/-- Hall's theorem for a relation on a finite set. -/
theorem hall_perm {X : Type*} [Fintype X] [DecidableEq X] (Q : X → X → Prop)
    (h : ∀ S : Finset X, ∀ N : Finset X, (∀ x ∈ S, ∀ y, Q x y → y ∈ N) → #S ≤ #N) :
    ∃ π : Equiv.Perm X, ∀ x, Q x (π x) := by
  classical
  obtain ⟨f, hf, hQ⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective Q).1 fun S =>
    h S _ fun x hx y hxy => mem_filter.2 ⟨mem_univ _, x, hx, hxy⟩
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), hQ⟩

/-- A symmetric nonnegative matrix with all sums one has a permutation in its support. -/
theorem perm_of_weights {X : Type*} [Fintype X] [DecidableEq X] (w : X → X → ℝ)
    (h0 : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (h1 : ∀ x, ∑ y, w x y = 1) :
    ∃ π : Equiv.Perm X, ∀ x, w x (π x) ≠ 0 := by
  refine hall_perm (fun x y => w x y ≠ 0) fun S N hN => ?_
  have e1 : (#S : ℝ) = ∑ x ∈ S, ∑ y ∈ N, w x y := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.cast_one, ← h1 x]
    exact (sum_subset (subset_univ _) fun y _ hy => by
      by_contra h; exact hy (hN x hx y h)).symm
  have e2 : (#S : ℝ) ≤ #N := by
    rw [e1, sum_comm]
    calc ∑ y ∈ N, ∑ x ∈ S, w x y ≤ ∑ y ∈ N, ∑ x, w x y := sum_le_sum fun y _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h0 _ _
      _ = #N := by simp only [hs _, h1]; simp
  exact_mod_cast e2

/-- One admissible factor and enough others have a cover. -/
theorem cover_of_good {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}
    (hm : 5 ≤ m) {F : SimpleGraph A} (hF : F.Connected) (hA : Admissible F)
    (hk : Fintype.card A ≤ m) {H : SimpleGraph B} {l : ℝ} (hl0 : 0 ≤ l)
    (hl : (2 * m - 7) * l ≤ 1) (hH : Good l H) :
    ∃ π : Equiv.Perm (A × B), ∀ x, (F □ H).Adj x (π x) := by
  obtain ⟨z, z1, z2, z3, z4, -, -⟩ := signed_weights hF hA hm hk
  obtain ⟨-, W, -, w2, w3, w4, w5⟩ := hH
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hl1 : l < 1 := by nlinarith
  have hd : 0 < 1 - l ^ 2 := by nlinarith
  set R : B → ℝ := fun p => 1 - ∑ y, W p y with hR
  let κ : A → A → ℝ := fun i j => (l * |z i j| - l ^ 2 * z i j) / (1 - l ^ 2)
  let κ' : A → ℝ := fun i => ∑ j, κ i j
  have hκ' : ∀ i, κ' i ≤ 1 := by
    intro i
    have : κ' i = (l * ∑ j, |z i j| - l ^ 2) / (1 - l ^ 2) := by
      simp only [κ', κ]
      rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, z3, mul_one]
    rw [this, div_le_one hd]
    have := mul_le_mul_of_nonneg_left (z4 i) hl0
    linarith
  have hpos : ∀ i j p, 0 ≤ κ i j + R p * (z i j - κ i j) := by
    intro i j p
    have h1 := abs_le.1 (w5 p)
    change -l ≤ R p ∧ R p ≤ l at h1
    have e : κ i j + R p * (z i j - κ i j) =
        ((l * |z i j| - l ^ 2 * z i j) * (1 - R p) + R p * z i j * (1 - l ^ 2)) / (1 - l ^ 2) := by
      simp only [κ]; field_simp; ring
    rw [e]
    refine div_nonneg ?_ hd.le
    rcases abs_cases (z i j) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have : (l * z i j - l ^ 2 * z i j) * (1 - R p) + R p * z i j * (1 - l ^ 2) =
          z i j * (1 - l) * (l + R p) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg h' (by linarith)) (by linarith)
    · have : (l * -z i j - l ^ 2 * z i j) * (1 - R p) + R p * z i j * (1 - l ^ 2) =
          -z i j * (1 + l) * (l - R p) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  obtain ⟨π, hπ⟩ := perm_of_weights (X := A × B)
    (fun x y => (if x.2 = y.2 then κ x.1 y.1 + R x.2 * (z x.1 y.1 - κ x.1 y.1) else 0) +
      if x.1 = y.1 then W x.2 y.2 * (1 - κ' x.1) else 0) (fun x y => by
      refine add_nonneg ?_ ?_ <;> split_ifs
      · exact hpos _ _ _
      · exact le_rfl
      · exact mul_nonneg (w2 _ _) (by linarith [hκ' x.1])
      · exact le_rfl) (fun x y => by
      have hκs : κ x.1 y.1 = κ y.1 x.1 := by simp only [κ, z1 x.1]
      congr 1
      · by_cases e : x.2 = y.2
        · simp only [e, ite_true, hκs, z1 x.1]
        · simp only [e, Ne.symm e, ite_false]
      · by_cases e : x.1 = y.1
        · simp only [e, ite_true, w3 x.2]
        · simp only [e, Ne.symm e, ite_false]) (by
      rintro ⟨i, p⟩
      refine (prod_row i p (fun j => κ i j + R p * (z i j - κ i j))
        (fun y => W p y * (1 - κ' i))).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, z3, ← sum_mul,
        show ∑ y, W p y = 1 - R p by simp [hR]]
      ring)
  refine ⟨π, fun x => ?_⟩
  have h := hπ x
  rw [boxProd_adj]
  by_contra! hn
  refine h ?_
  have a1 : (if x.2 = (π x).2 then κ x.1 (π x).1 + R x.2 * (z x.1 (π x).1 - κ x.1 (π x).1)
      else 0) = 0 := by
    split_ifs with e
    · have : z x.1 (π x).1 = 0 := by
        by_contra h0; exact hn.1 (z2 _ _ h0) e
      simp [κ, this]
    · rfl
  have a2 : (if x.1 = (π x).1 then W x.2 (π x).2 * (1 - κ' x.1) else 0) = 0 := by
    split_ifs with e
    · have : W x.2 (π x).2 = 0 := by
        by_contra h0; exact hn.2 (w4 _ _ h0) e
      rw [this, zero_mul]
    · rfl
  rw [a1, a2, add_zero]

end ProductCycles
