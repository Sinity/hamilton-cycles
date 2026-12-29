/-
Statement of the theorem on the first page of johnson/johnson.tex
(public repository hamilton-cycles, commit f0137f90573fb7b2db990ef06f94f85c45e4fb8c).

  Theorem. For k, h ≥ 2, the maximum number of arbitrary vertex deletions
  preserving Hamilton connectivity is kh − 3.   (J(n, k) with n = k + h)
-/
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fintype.Powerset

namespace Johnson30

/-- The vertices of `J(n, k)` are the `k`-subsets of an `n`-set. -/
abbrev Vertex (n k : ℕ) : Type := {s : Finset (Fin n) // s.card = k}

/-- The Johnson graph `J(n, k)`. Two `k`-sets are adjacent when they share exactly `k - 1`
elements, that is, when one exchange takes one to the other. -/
def johnson (n k : ℕ) : SimpleGraph (Vertex n k) where
  Adj s t := (s.1 ∩ t.1).card + 1 = k
  symm := ⟨fun s t h => by rwa [Finset.inter_comm]⟩
  loopless := ⟨fun s h => by have := s.2; simp at h; omega⟩

/-- A graph is Hamilton-connected if every two distinct vertices are the ends of a path
visiting all vertices exactly once (`SimpleGraph.Walk.IsHamiltonian` in Mathlib). -/
def HamiltonConnected {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian

/-- `J(n, k)` after deleting the vertices in `F`. -/
abbrev deleted (n k : ℕ) (F : Finset (Vertex n k)) : SimpleGraph {v // v ∉ F} :=
  (johnson n k).induce {v | v ∉ F}

/-- **The theorem.** For `k, h ≥ 2` the number `k * h - 3` is the greatest `m` such that
`J(k + h, k)` stays Hamilton-connected after deleting any at most `m` vertices. -/
def VertexDeletionTheorem : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h →
    IsGreatest
      {m : ℕ | ∀ F : Finset (Vertex (k + h) k), F.card ≤ m →
        HamiltonConnected (deleted (k + h) k F)}
      (k * h - 3)

end Johnson30
