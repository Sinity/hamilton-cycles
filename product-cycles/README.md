# How many factors make a Cartesian product Hamiltonian?

**Sinity · 28 December 2026 · Research preprint, second edition**

[Paper (PDF)](product-cycles.pdf) · [LaTeX](product-cycles.tex) · [Finite checks](programs/small.py) · [Lean](../products/StarProduct.lean)

Take the Cartesian product of finite connected graphs, each with between 2 and *m* vertices. If every factor is bipartite with parts of different sizes, the product has no Hamilton cycle. Otherwise a Hamilton cycle exists as soon as there are enough factors.

- **Hamilton cycles** (Theorem 1.1). In the worst case one needs *T*(*m*) = ½ *m* log *m* + (log 2) *m* + o(*m*) factors, with explicit bounds for *m* ≥ 2^128. The factors may be irregular. The exact number is open.
- **Disjoint cycles** (Theorem 1.2). For a family of disjoint cycles through all vertices the exact number of factors is known for *m* ≥ 512. If a cycle may also run back and forth along one edge, it is known for all *m*.

[Geisler](https://arxiv.org/abs/2612.28690) proved in December 2026 that products of many connected *regular* graphs of bounded order are Hamiltonian.

This edition replaces two earlier papers: the [first edition](../products/hamilton-products.pdf), whose upper bound was slightly weaker, and [*Exact thresholds for cycle covers of Cartesian products*](https://sinity.github.io/math/preprints/covers/thresholds.pdf), now Theorem 1.2.

## What Lean proves

| Paper | Declaration in `StarProduct` | Scope |
| --- | --- | --- |
| The inequality behind the lower bounds for Hamilton cycles and disjoint cycles | `two_regular`, `not_hamiltonian` | complete |

**Written proofs, not in Lean:** the logarithms in these bounds, the lower bound for cycles that may repeat an edge, and all upper bounds.

A separate AI session of the same model family read the whole paper, tested its steps with programs of its own and rebuilt the Lean file. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository:

```sh
python3 -I -B product-cycles/programs/small.py    # a few seconds, no proof depends on it
products/check.sh mathlib4                        # see the main page for mathlib4
```

To typeset the paper, run `pdflatex product-cycles.tex` three times in this folder.

AI systems developed the arguments, the program, the formal proof and the text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
