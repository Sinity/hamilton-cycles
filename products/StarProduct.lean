import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Products of stars without a spanning family of cycles

`front a` is a star with `a` leaves, joined by one edge (the bridge) to a triangle.
It has `a + 4` vertices. We multiply it with `j` stars that also have `a + 4` vertices.
If the product has a Hamilton cycle, or just a spanning 2-regular subgraph, then
`(4 a - 3) (a + 2) ^ j ≤ (a + 4) ^ j`.
-/

open Finset

namespace StarProduct

/-- The star with centre `none` and `n` leaves. -/
def star (n : ℕ) : SimpleGraph (Option (Fin n)) := .fromRel fun x _ => x = none

/-- Relation for `front`: star edges, triangle edges, and the bridge from the centre to `0`. -/
def frontRel (a : ℕ) : Option (Fin a) ⊕ Fin 3 → Option (Fin a) ⊕ Fin 3 → Prop
  | .inl x, .inl _ => x = none
  | .inl x, .inr t => x = none ∧ t = 0
  | .inr _, .inl _ => False
  | .inr _, .inr _ => True

/-- A star with `a` leaves, a triangle, and an edge from the centre to the triangle. -/
def front (a : ℕ) : SimpleGraph (Option (Fin a) ⊕ Fin 3) := .fromRel (frontRel a)

/-- The Cartesian product of `j` copies of a graph. -/
def boxPow {V : Type*} (G : SimpleGraph V) (j : ℕ) : SimpleGraph (Fin j → V) :=
  .fromRel fun g h => ∃ i, G.Adj (g i) (h i) ∧ ∀ k, k ≠ i → g k = h k

/-- The product of `front a` with `j` stars on `a + 4` vertices. -/
def graph (a j : ℕ) : SimpleGraph ((Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3)))) :=
  front a □ boxPow (star (a + 3)) j

theorem card_front (a : ℕ) : Fintype.card (Option (Fin a) ⊕ Fin 3) = a + 4 := by simp

theorem card_star (a : ℕ) : Fintype.card (Option (Fin (a + 3))) = a + 4 := by simp

theorem star_connected (n : ℕ) : (star n).Connected := by
  have h : ∀ x, (star n).Reachable x none := by
    intro x
    by_cases hx : x = none
    · rw [hx]
    · exact SimpleGraph.Adj.reachable (by simp [star, hx])
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem front_connected (a : ℕ) : (front a).Connected := by
  have h0 : (front a).Reachable (.inr 0) (.inl none) :=
    SimpleGraph.Adj.reachable (by simp [front, frontRel])
  have h : ∀ x, (front a).Reachable x (.inl none) := by
    rintro (x | t)
    · by_cases hx : x = none
      · rw [hx]
      · exact SimpleGraph.Adj.reachable (by simp [front, frontRel, hx])
    · by_cases ht : t = 0
      · rw [ht]; exact h0
      · exact (SimpleGraph.Adj.reachable (by simp [front, frontRel, ht])).trans h0
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- `front a` contains a triangle, so it is not bipartite. -/
theorem front_triangle (a : ℕ) : (front a).Adj (.inr 0) (.inr 1) ∧
    (front a).Adj (.inr 1) (.inr 2) ∧ (front a).Adj (.inr 2) (.inr 0) := by
  simp [front, frontRel]

theorem front_not_colorable (a : ℕ) : ¬ (front a).Colorable 2 := by
  rintro ⟨c⟩
  obtain ⟨h1, h2, h3⟩ := front_triangle a
  have e1 := c.valid h1
  have e2 := c.valid h2
  have e3 := c.valid h3
  revert e1 e2 e3
  generalize c (.inr 0) = x
  generalize c (.inr 1) = y
  generalize c (.inr 2) = z
  revert x y z
  decide

/-- Leaves have sign `1`, centres `-1`. -/
def sgn {n : ℕ} : Option (Fin n) → ℤ
  | none => -1
  | some _ => 1

theorem sgn_adj {n : ℕ} {x y : Option (Fin n)} (h : (star n).Adj x y) : sgn x + sgn y = 0 := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp_all [star, sgn]

theorem sum_sgn (n : ℕ) : ∑ x : Option (Fin n), sgn x = n - 1 := by
  rw [Fintype.sum_option]; simp [sgn]; ring

/-- Product of the signs of a tuple. -/
def sg {n j : ℕ} (g : Fin j → Option (Fin n)) : ℤ := ∏ i, sgn (g i)

theorem sg_eq {n j : ℕ} (g : Fin j → Option (Fin n)) : sg g = 1 ∨ sg g = -1 := by
  unfold sg
  refine Finset.prod_induction _ (fun z : ℤ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) ?_
  · rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _; rcases g i with _ | x <;> simp [sgn]

theorem sum_sg (n j : ℕ) : ∑ g : Fin j → Option (Fin n), sg g = ((n : ℤ) - 1) ^ j := by
  rw [← sum_sgn, Fintype.sum_pow]; rfl

theorem sg_adj {n j : ℕ} {g h : Fin j → Option (Fin n)} (e : (boxPow (star n) j).Adj g h) :
    sg g + sg h = 0 := by
  have key : ∀ g h : Fin j → Option (Fin n),
      (∃ i, (star n).Adj (g i) (h i) ∧ ∀ k, k ≠ i → g k = h k) → sg g + sg h = 0 := by
    rintro g h ⟨i, h1, h2⟩
    have e1 : ∏ k ∈ univ.erase i, sgn (g k) = ∏ k ∈ univ.erase i, sgn (h k) :=
      prod_congr rfl fun k hk => by rw [h2 k (ne_of_mem_erase hk)]
    rw [sg, sg, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun k => sgn (h k)) (mem_univ i), e1, ← add_mul, sgn_adj h1, zero_mul]
  rcases (SimpleGraph.fromRel_adj _ _ _).1 e with ⟨-, e | e⟩
  · exact key g h e
  · rw [add_comm]; exact key h g e

variable {a j : ℕ}

/-- The sign of a vertex, and `0` over the triangle. -/
def sign : (Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3))) → ℤ
  | (.inl x, g) => sgn x * sg g
  | (.inr _, _) => 0

/-- What a pair of vertices can contribute: only the bridges count. -/
def bridge (u v : (Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3)))) : ℤ :=
  if v = (.inr 0, u.2) then (if u.1 = .inl none then 1 - sg u.2 else 0) else 0

theorem bridge_nonneg (u v : (Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3)))) :
    0 ≤ bridge u v := by
  unfold bridge
  split_ifs <;> first | exact le_rfl | (rcases sg_eq u.2 with h | h <;> rw [h] <;> norm_num)

theorem sign_adj {u v : (Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3)))}
    (h : (graph a j).Adj u v) : 2 * (sign u + sign v) ≤ bridge u v + bridge v u := by
  obtain ⟨x, g⟩ := u
  obtain ⟨y, k⟩ := v
  have n1 := bridge_nonneg (x, g) (y, k)
  have n2 := bridge_nonneg (y, k) (x, g)
  rcases SimpleGraph.boxProd_adj.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h2
    rcases x with x | x <;> rcases y with y | y
    · have : sgn x + sgn y = 0 := by
        apply sgn_adj
        simpa [front, frontRel, star] using h1
      have e : sign (a := a) (.inl x, g) + sign (a := a) (.inl y, g) = 0 := by
        simp only [sign]; rw [← add_mul, this, zero_mul]
      rw [e]; linarith
    · obtain ⟨rfl, rfl⟩ : x = none ∧ y = 0 := by simpa [front, frontRel] using h1
      have e : bridge (a := a) (.inl none, g) (.inr 0, g) = 1 - sg g := by simp [bridge]
      rw [e] at n1 ⊢
      simp only [sign, sgn]
      rcases sg_eq g with h | h <;> rw [h] <;> linarith
    · obtain ⟨rfl, rfl⟩ : y = none ∧ x = 0 := by simpa [front, frontRel] using h1
      have e : bridge (a := a) (.inl none, g) (.inr 0, g) = 1 - sg g := by simp [bridge]
      rw [e] at n2 ⊢
      simp only [sign, sgn]
      rcases sg_eq g with h | h <;> rw [h] <;> linarith
    · simp only [sign]; linarith
  · simp only at h1 h2
    subst h2
    have e := sg_adj h1
    rcases x with x | x
    · have : sign (a := a) (.inl x, g) + sign (a := a) (.inl x, k) = 0 := by
        simp only [sign]; rw [← mul_add, e, mul_zero]
      rw [this]; linarith
    · simp only [sign]; linarith

theorem sum_sign : ∑ u : (Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3))), sign u =
    ((a : ℤ) - 1) * ((a : ℤ) + 2) ^ j := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [sign, sum_const_zero, add_zero]
  simp_rw [← mul_sum]
  rw [← sum_mul, sum_sgn, sum_sg]
  push_cast
  congr 2; ring

theorem sum_bridge : ∑ u : (Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3))), ∑ v,
    bridge u v = ((a : ℤ) + 4) ^ j - ((a : ℤ) + 2) ^ j := by
  simp only [bridge, sum_ite_eq', mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp only
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [sum_sub_distrib, sum_sg]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  push_cast
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  congr 2; ring

/-- **Lower bound.** A spanning 2-regular subgraph forces the inequality. -/
theorem two_regular (C : SimpleGraph ((Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3)))))
    [DecidableRel C.Adj] (hC : C ≤ graph a j) (h2 : ∀ v, C.degree v = 2) :
    (4 * (a : ℤ) - 3) * ((a : ℤ) + 2) ^ j ≤ ((a : ℤ) + 4) ^ j := by
  have deg : ∀ u, ∑ v, (if C.Adj u v then (1 : ℤ) else 0) = 2 := by
    intro u
    have := h2 u
    rw [← C.card_neighborFinset_eq_degree, C.neighborFinset_eq_filter, card_filter] at this
    exact_mod_cast this
  have s1 : ∑ u, ∑ v, (if C.Adj u v then (1 : ℤ) else 0) * sign (a := a) (j := j) u =
      2 * ∑ u, sign (a := a) (j := j) u := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [← sum_mul, deg]
  have s2 : ∑ u, ∑ v, (if C.Adj u v then (1 : ℤ) else 0) * sign (a := a) (j := j) v =
      2 * ∑ u, sign (a := a) (j := j) u := by
    rw [sum_comm, ← s1]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [C.adj_comm]
  have le : ∀ u v, 2 * ((if C.Adj u v then (1 : ℤ) else 0) * sign (a := a) (j := j) u
      + (if C.Adj u v then (1 : ℤ) else 0) * sign (a := a) (j := j) v) ≤
        bridge u v + bridge v u := by
    intro u v
    split_ifs with h
    · have := sign_adj (hC h); linarith
    · have := bridge_nonneg u v; have := bridge_nonneg v u; linarith
  have s3 := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => le u v
  simp only [← mul_sum, sum_add_distrib] at s3
  rw [s1, s2, sum_comm (f := fun u v => bridge v u), sum_bridge, sum_sign] at s3
  linarith

/-- A Hamilton cycle forces the inequality. -/
theorem hamilton {w : (Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3)))}
    {p : (graph a j).Walk w w} (hp : p.IsHamiltonianCycle) :
    (4 * (a : ℤ) - 3) * ((a : ℤ) + 2) ^ j ≤ ((a : ℤ) + 4) ^ j := by
  classical
  refine two_regular p.toSubgraph.spanningCoe p.toSubgraph.spanningCoe_le fun v => ?_
  have h := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, ← h]
  rfl

/-- If `(4 a - 3) (a + 2) ^ j > (a + 4) ^ j`, the product of these `j + 1` connected graphs on
`a + 4` vertices, the first of them not bipartite, has no Hamilton cycle. -/
theorem not_hamiltonian (h : ((a : ℤ) + 4) ^ j < (4 * (a : ℤ) - 3) * ((a : ℤ) + 2) ^ j) :
    ¬ (graph a j).IsHamiltonian := by
  intro H
  have hc : Fintype.card ((Option (Fin a) ⊕ Fin 3) × (Fin j → Option (Fin (a + 3)))) ≠ 1 := by
    rw [Fintype.card_prod, card_front]
    intro h1
    have := Nat.eq_one_of_mul_eq_one_right h1
    omega
  obtain ⟨w, p, hp⟩ := H hc
  exact absurd (hamilton hp) (not_le.2 h)

end StarProduct

#print axioms StarProduct.two_regular
#print axioms StarProduct.not_hamiltonian
#print axioms StarProduct.star_connected
#print axioms StarProduct.front_connected
#print axioms StarProduct.front_not_colorable
