import Mathlib

/-!
# How many factors make a Cartesian product Hamiltonian?

Every notion used in the final theorems is defined here from Mathlib only.
Paper: `product-cycles/product-cycles.tex`, commit f0137f90573fb7b2db990ef06f94f85c45e4fb8c
of `Sinity/hamilton-cycles`, Theorems 1.1 (`main`) and 1.2 (`covers`).
-/

namespace ProductCycles

/-- The Cartesian product of a family of graphs. Two tuples are adjacent if they differ in exactly
one coordinate, along an edge of that factor. -/
def boxPi {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (∀ i, V i) where
  Adj x y := ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, h, e⟩ => ⟨i, h.symm, fun j hj => (e j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h.ne rfl⟩

/-- A graph is admissible if it is not bipartite, or bipartite with parts of equal size. -/
def Admissible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ¬ G.IsBipartite ∨
    ∃ s t : Finset V, G.IsBipartiteWith s t ∧ s ∪ t = Finset.univ ∧ s.card = t.card

/-- `Forces P m t`: every Cartesian product of at least `t` connected graphs with between `2` and
`m` vertices, one of them admissible, has property `P`. The products left out are exactly those
in which every factor is bipartite with parts of different sizes. -/
def Forces (P : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop) (m t : ℕ) : Prop :=
  ∀ d ≥ t, ∀ (V : Fin d → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)),
    (∀ i, (G i).Connected ∧ 2 ≤ Fintype.card (V i) ∧ Fintype.card (V i) ≤ m) →
    (∃ i, Admissible (G i)) → P (boxPi G)

/-- A cover: a permutation of the vertices that sends every vertex to a neighbour. -/
def HasCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ π : Equiv.Perm V, ∀ v, G.Adj v (π v)

/-- A `2`-factor: a spanning subgraph in which every vertex has degree two. -/
def HasTwoFactor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ H ≤ G, ∀ v, (H.neighborSet v).ncard = 2

/-- A Hamilton cycle. -/
def HasHamiltonCycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle

/-- `T₁ m`, `T₂ m`, `T m`: the least positive numbers of factors that force a cover, a `2`-factor
and a Hamilton cycle. -/
noncomputable def T₁ (m : ℕ) : ℕ := sInf {t | 0 < t ∧ Forces HasCover m t}
noncomputable def T₂ (m : ℕ) : ℕ := sInf {t | 0 < t ∧ Forces HasTwoFactor m t}
noncomputable def T (m : ℕ) : ℕ := sInf {t | 0 < t ∧ Forces HasHamiltonCycle m t}

/-- `a = -log (1 - 2/m)`. -/
noncomputable def a (m : ℕ) : ℝ := -Real.log (1 - 2 / m)

/-- `h = ⌊√(log₂ m / 8)⌋` and `n = 2 ^ h`. -/
noncomputable def h (m : ℕ) : ℕ := ⌊√(Real.logb 2 m / 8)⌋₊
noncomputable def n (m : ℕ) : ℕ := 2 ^ h m

/-- **Theorem 1.1** (`main`), the two bounds. The first part says that the infimum in the
definition of `T m` is attained. -/
def MainBounds : Prop := ∀ m : ℕ, 2 ^ 128 ≤ m →
  IsLeast {t | 0 < t ∧ Forces HasHamiltonCycle m t} (T m) ∧
  1 + ⌈Real.log (4 * m - 19) / a m⌉₊ ≤ T m ∧
  T m ≤ 4 + ⌈(Real.log (4 * m - 11) + 12 * h m / (n m : ℝ) ^ 2) / a m⌉₊ + ⌈(m : ℝ) / (n m - 5)⌉₊

/-- **Theorem 1.1**, the consequence `T(m) = ½ m log m + (log 2) m + O(m/n)` with `n → ∞`. -/
def MainAsymptotics : Prop :=
  (∃ C : ℝ, ∀ m : ℕ, 2 ^ 128 ≤ m →
    |(T m : ℝ) - (m * Real.log m / 2 + Real.log 2 * m)| ≤ C * (m / n m)) ∧
  ∀ N : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, N ≤ n m

/-- **Theorem 1.2** (`covers`), covers. -/
def CoverThreshold : Prop :=
  (∀ m : ℕ, 5 ≤ m → IsLeast {t | 0 < t ∧ Forces HasCover m t} (T₁ m) ∧
    T₁ m = 1 + ⌈Real.log (2 * m - 7) / a m⌉₊) ∧
  ∀ m : ℕ, 2 ≤ m → m ≤ 4 → IsLeast {t | 0 < t ∧ Forces HasCover m t} (T₁ m) ∧ T₁ m = 1

/-- **Theorem 1.2** (`covers`), `2`-factors. The lower bound for `5 ≤ m` is stated for every
number of factors that suffices, since `T₂ m` is an infimum. -/
def TwoFactorThreshold : Prop :=
  (∀ m : ℕ, 512 ≤ m → IsLeast {t | 0 < t ∧ Forces HasTwoFactor m t} (T₂ m) ∧
    T₂ m = 1 + ⌈Real.log (4 * m - 19) / a m⌉₊) ∧
  ∀ m : ℕ, 5 ≤ m → ∀ t, 0 < t → Forces HasTwoFactor m t →
    1 + ⌈Real.log (4 * m - 19) / a m⌉₊ ≤ t

/-- The excluded products really are exceptions: if every factor is bipartite with parts of
different sizes, there is no cover, no `2`-factor and no Hamilton cycle. -/
def ExcludedProducts : Prop :=
  ∀ (d : ℕ) (V : Fin d → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)), (∀ i, (G i).Connected) → (∀ i, ¬ Admissible (G i)) →
    ¬ HasCover (boxPi G) ∧ ¬ HasTwoFactor (boxPi G) ∧ ¬ HasHamiltonCycle (boxPi G)

end ProductCycles
