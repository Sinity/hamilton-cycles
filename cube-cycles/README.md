# Counting and predicting Hamilton cycles of the hypercube

**Sinity · Second edition, 29 December 2026 · Research preprint**

[Paper (PDF)](cube-cycles.pdf) · [LaTeX](cube-cycles.tex) · [Programs](programs/) · Lean: [count](lean/), [prediction](../prediction/), [counting step](../cube/lean/) · [First edition (PDF)](https://github.com/Sinity/hamilton-cycles/blob/f0137f90573fb7b2db990ef06f94f85c45e4fb8c/cube-cycles/cube-cycles.pdf)

A Hamilton cycle of the *d*-dimensional hypercube visits all words of *d* bits, flips one bit at a time and returns to its start. Let *H*(*d*) be their number.

- **Count** (Theorem 1.1). For all large *d* we have (*d* − 0.2105)/e ≤ *H*(*d*)^(1/2^*d*) ≤ *d*/e + O(*d*^(−1/10)). This answers problem P12 in Section 3.11 of [Mütze's survey of Gray codes](https://www.combinatorics.org/ojs/index.php/eljc/article/view/ds26), which asked for the leading multiplier. It is proved in Lean.
- **Prediction** (Theorem 1.3). Follow a random Hamilton cycle and guess each next step. Remembering all visited words saves one nat per step compared with a uniform guess among the *d* directions. The rest of the past is worth almost nothing.
- **Memory** (Theorems 1.4 and 1.5). A memory of o(2^*d*) bits also saves almost nothing, even if it knows the current word and the time.
- **All finite graphs** (Theorems 1.7 to 1.9). The result on prediction rests on an inequality for the numbers of unvisited neighbours that a random Hamilton cycle finds.

The proof gives no explicit *d* from which the bounds hold. Whether the difference from *d*/e converges is open.

The second edition adds the Lean proof of Theorem 1.1. The theorems are the same.

This paper replaces three earlier ones. Their files stay in place.

| Earlier paper | Now |
| --- | --- |
| [*Counting Hamilton cycles in the hypercube up to a bounded additive term*](../cube/hamilton-cubes.pdf) | Theorem 1.1, Sections 2 to 7 |
| [*Predicting the next step of a random Hamilton cycle*](../prediction/hamilton-prediction.pdf) | Theorems 1.3 and 1.7 to 1.9, Section 8 |
| [*Predicting a random Hamilton cycle of the hypercube takes linear memory*](../memory/hamilton-memory.pdf) | Theorems 1.4 and 1.5, Sections 9 to 14 |

**Correction.** Corollary 2 of the first of these papers states a lower bound for the number of 2-factors of the cube with an error term that its text does not prove. The statement is true, and Section 3 of the new paper has the missing step. The other results do not depend on it.

## What Lean proves

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1.1, the count | `CubeCount.hamilton_bounds`, in [`lean`](lean/) | complete, with constants *C* and *d*₀ that are not given |
| Theorem 1.7, for every finite graph | `TourRank.sum_prod_rank_le` | complete |
| Theorem 1.8, the bound for the loss | `TourRank.avg_abs_loss_le` | complete |
| Counting step of Section 5 | `CubeSwitch.Patch.output_count`, `tour_bound`, `all_switches_bound`, `zero_switch` | conditional: the joining of two layers, the supply of matchings and the short repairs are hypotheses |

**Written proofs, not in Lean:** Corollary 1.2, Theorems 1.3 to 1.5 and 1.9, and their corollaries. Theorem 1.1 has a written proof as well, in which the constant 0.2105 uses a short computation in exact rational arithmetic.

A separate AI session of the same model family read the proofs, tested finite steps with a program of its own and rebuilt the Lean files. It read the Lean statements, not every Lean proof line by line. This was before the Lean proof of Theorem 1.1. Another separate session compared the statement of that proof with the paper. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository:

```sh
python3 -I -B cube-cycles/programs/constant.py    # proves the constant, needed for the written proof of Theorem 1.1
python3 -I -B cube-cycles/programs/small.py       # tests on small cubes, no proof depends on them
prediction/check.sh mathlib4                      # Theorems 1.7 and 1.8, see the main page for mathlib4
```

For the Lean proof of Theorem 1.1 see [`lean`](lean/), for the counting step [`cube/lean`](../cube/lean/). To typeset the paper, run `pdflatex cube-cycles.tex` three times in this folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
