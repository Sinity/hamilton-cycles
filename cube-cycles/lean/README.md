# The number of Hamilton cycles of the hypercube, in Lean

Lean 4 proof of Theorem 1.1 of [*Counting and predicting Hamilton cycles of the hypercube*](../cube-cycles.pdf). It answers problem P12 in Section 3.11 of [Mütze's survey of Gray codes](https://www.combinatorics.org/ojs/index.php/eljc/article/view/ds26).

## Statement

[`CubeCount/Statement.lean`](CubeCount/Statement.lean) has the definitions, with Mathlib only. `cube d` is the graph on the words of *d* bits in which two words are adjacent if they differ in one place. `H d` is the number of its Hamilton cycles, counted as sets of edges. The theorems are in [`CubeCount/Main.lean`](CubeCount/Main.lean).

```lean
theorem hamilton_bounds : ∃ (C : ℝ) (d₀ : ℕ), ∀ d : ℕ, d₀ ≤ d →
    ((d : ℝ) - 0.2105) / Real.exp 1 ≤ (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ∧
      (H d : ℝ) ^ (1 / 2 ^ d : ℝ) ≤ d / Real.exp 1 + C * (d : ℝ) ^ (-(1 / 10) : ℝ)
```

| Lean name | Statement |
|---|---|
| `hamilton_bounds` | Theorem 1.1, both bounds |
| `hamilton_growth`, `hamilton_growth_explicit` | *H*(*d*)^(1/2^*d*) = (1 + o(1)) *d*/e, as a limit and with quantifiers. This alone answers P12 |
| `hamilton_upper`, `hamilton_lower_2105` | the two bounds one by one |
| `hamilton_lower_404`, `hamilton_bounds_404` | the same with the weaker constant 0.404, which has a shorter proof |

Nothing is assumed. The theorems of Brègman and Schrijver that the paper cites are proved here too. **Not in Lean:** explicit values of *C* and *d*₀ (the proof gives very large ones), Corollary 1.2 and the results on prediction and memory for the cube.

## The proof

It follows Sections 2 to 7 of the paper, with these changes. No gap was found in the written proof.

- **Upper bound.** Brègman's inequality with a weight for pairs of opposite edges replaces the entropy argument.
- **Joining two layers** (Section 4). The covers are directed, so Hall's theorem is not needed.
- **Switching** (Section 5). Pairs of covers with many common edges are left out before switching, so a uniform bound is enough.
- **Supply of matchings** (Section 6). There is no limit theorem. The digraph of a cover and a random digraph are both compared with one finite tree, and the errors are bounded by numbers of closed walks.
- **The constant** (Section 7). The point is *y*₀ = 11/45, and Lean's kernel evaluates the rational sums (`decide +kernel`). `native_decide` is not used.

The four files in `RegularPieces` are copies from [independent-transversals](https://github.com/Sinity/independent-transversals/tree/master/RegularPieces). They contain the lower bound for permanents behind Schrijver's theorem.

## Checking it

Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, about 20,000 lines. In this folder run

```sh
lake exe cache get
bash check.sh
```

With Mathlib from its cache the build took 7 minutes on one processor core. All seven theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The author of the proof built it from a fresh copy. A separate AI session compared the statement with the paper and did not repeat the build. AI systems developed the proof under Sinity's direction, and no person has reviewed it. Code is under [Apache 2.0](../../LICENSE).
