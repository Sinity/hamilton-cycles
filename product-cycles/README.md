# How many factors make a Cartesian product Hamiltonian?

**Sinity · 28 December 2026 · Research preprint, second edition**

[Paper (PDF)](product-cycles.pdf) · [LaTeX](product-cycles.tex) · [Finite checks](programs/small.py) · [Lean](lean/)

Take the Cartesian product of finite connected graphs, each with between 2 and *m* vertices. If every factor is bipartite with parts of different sizes, the product has no Hamilton cycle. Otherwise a Hamilton cycle exists as soon as there are enough factors.

- **Hamilton cycles** (Theorem 1.1). In the worst case one needs *T*(*m*) = ½ *m* log *m* + (log 2) *m* + o(*m*) factors, with explicit bounds for *m* ≥ 2^128. The factors may be irregular. The exact number is open.
- **Disjoint cycles** (Theorem 1.2). For a family of disjoint cycles through all vertices the exact number of factors is known for *m* ≥ 512. If a cycle may also run back and forth along one edge, it is known for all *m*.

[Geisler](https://arxiv.org/abs/2612.28690) proved in December 2026 that products of many connected *regular* graphs of bounded order are Hamiltonian.

This edition replaces two earlier papers: the [first edition](../products/hamilton-products.pdf), whose upper bound was slightly weaker, and [*Exact thresholds for cycle covers of Cartesian products*](https://sinity.github.io/math/preprints/covers/thresholds.pdf), now Theorem 1.2.

## What Lean proves

The complete Lean 4 proof in [`lean/`](lean/) (Lean 4.37.1, Mathlib `58f6e1ab`) checks the main theorem (Theorem 1.1), the cover threshold (Theorem 1.2 for covers), the 2-factor lower bound, and the excluded products using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no `native_decide`.

| Paper | Declaration in `ProductCycles` | Scope |
| --- | --- | --- |
| Theorem 1.1 (bounds on `T(m)` for `m ≥ 2^128`) | `main_bounds` | complete |
| Theorem 1.1 (asymptotics `T(m) = ½ m log m + (log 2) m + O(m/n)`, `n → ∞`) | `main_asymptotics` | complete |
| Theorem 1.2 (exact cover threshold `T₁(m)` for all `m ≥ 2`) | `coverThreshold` | complete |
| Theorem 1.2 (2-factor lower bound for all `m ≥ 5`) | `twoFactor_lower` | complete |
| Section 1 (excluded non-admissible products) | `excludedProducts` | complete |

**Written proof, not yet in Lean:** the upper bound of Theorem 1.2 for `2`-factors (`m ≥ 512`).

A separate AI session checked the formal statements in `lean/Products30/Statement.lean` against `product-cycles.tex` and verified the complete build and `#print axioms` output (`lean/Products30/Axioms.lean`). There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository:

```sh
python3 -I -B product-cycles/programs/small.py    # a few seconds, no proof depends on it
cd product-cycles/lean && lake exe cache get && lake build Products30.Axioms
```

To typeset the paper, run `pdflatex product-cycles.tex` three times in this folder.

AI systems developed the arguments, the program, the formal proof and the text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
