# Hamilton cycles

**Sinity · Research preprints**

A Hamilton cycle visits every vertex of a graph exactly once and returns to its
start. On the *d*-dimensional hypercube these are the cyclic binary Gray codes:
closed tours of all words of *d* bits that flip one bit at a time.

| Paper | Question | Answer |
| --- | --- | --- |
| [Counting and predicting Hamilton cycles of the hypercube](cube-cycles/) ([PDF](cube-cycles/cube-cycles.pdf)) | How many Hamilton cycles *H*(*d*) does the *d*-cube have, and how well can one guess the next step of a random one? | (*d* − 0.2105)/e ≤ *H*(*d*)^(1/2^*d*) ≤ *d*/e + O(*d*^(−1/10)) for all large *d*. Remembering all visited vertices saves one nat per step, and the rest of the past almost nothing. A memory of o(2^*d*) bits also saves almost nothing. The bounds for *H*(*d*) are [proved in Lean](cube-cycles/lean/). |
| [How many factors make a Cartesian product Hamiltonian?](product-cycles/) ([PDF](product-cycles/product-cycles.pdf)) | Multiply connected graphs with at most *m* vertices each. How many factors force a Hamilton cycle? | At worst ½ *m* log *m* + (log 2) *m* + o(*m*), if some factor is not bipartite or has two equal parts. Without such a factor there is never one. For families of disjoint cycles the exact number is known for *m* ≥ 512. |
| [The sharp vertex deletion bound for Hamilton paths in Johnson graphs](johnson/johnson.pdf) | How many vertices of *J*(*n*,*k*) can be deleted so that a spanning path between any two others always remains? | Exactly *k*(*n* − *k*) − 3 for 2 ≤ *k* ≤ *n* − 2. That so many can be deleted was proved first by [Carson1903](https://github.com/lefttosolve2/open-math-agents/pull/165640), in Lean |
| [How many Hamilton cycles can a Halin graph have?](halin/halin.pdf) | The maximum for each number *n* of vertices | A recurrence. The maximum grows as the square root of the golden ratio raised to the power *n*. |

[Mütze's survey of Gray codes](https://www.combinatorics.org/ojs/index.php/eljc/article/view/ds26)
(Section 3.11, P12) records *H*(*d*)^(1/2^*d*) = (λ + o(1)) *d*/e with λ between
1/4 and 1, the lower end due to Knuth, and asks for better bounds on λ. The
theorem gives λ = 1. Whether the difference from *d*/e converges is open, and
the proof gives no explicit *d* from which the bounds hold.

[Geisler](https://arxiv.org/abs/2612.28690) proved in December 2026 that products
of many connected *regular* graphs of bounded order are Hamiltonian. The second
paper allows irregular factors and finds the number of factors needed up to a
lower order term, with explicit bounds for *m* ≥ 2^128. The exact number is open.

## Earlier papers

The first paper joins [the count](cube/hamilton-cubes.pdf), [prediction](prediction/hamilton-prediction.pdf) and [memory](memory/hamilton-memory.pdf). The second is a new edition of [this paper](products/hamilton-products.pdf) and contains [the thresholds for cycle covers](https://sinity.github.io/math/preprints/covers/thresholds.pdf). The earlier files stay in place, with their Lean proofs. The paper on the count has a gap in Corollary 2, which the new paper closes, see [its page](cube-cycles/).

## Proof status

AI systems developed, wrote and checked the proofs under Sinity's direction.
There has been no independent human review. The bounds for the number of Hamilton cycles of the cube are [proved in Lean](cube-cycles/lean/) without hypotheses. An [earlier file](cube/lean/) has only the finite counting step, given the patch and supply hypotheses. The results on prediction and memory for the cube have written proofs. In the paper on products Lean verifies the inequality behind the
lower bound; the upper bound has a written proof. For prediction Lean verifies an inequality for all
finite graphs and the resulting bound for the loss (Theorems 1.7 and 1.8). The other results
have written proofs. In the written proof of the count, the constant 0.2105 uses a short computation in exact
rational arithmetic, which needs only the Python standard library:

    python3 cube-cycles/programs/constant.py

A literature search on 27 December 2026 found no earlier proof of these
results. It was not exhaustive, and no claim of priority is made.

## Building

Run `pdflatex` three times on the source with TeX Live 2025.

For the count see [its page](cube-cycles/lean/). The Lean files in `prediction` and `products` need Lean 4.37.1 and Mathlib:

```sh
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && git rev-parse HEAD && lake exe cache get)
prediction/check.sh mathlib4
products/check.sh mathlib4
```

The expected commit is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The scripts
compile the files in a fresh directory and fail unless the main statements use only `propext`, `Classical.choice` and `Quot.sound`.

Code is under the [Apache License 2.0](LICENSE). The papers are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## The sharp vertex deletion bound for Hamilton paths in Johnson graphs

[Preprint](johnson/johnson.pdf) · [LaTeX](johnson/johnson.tex) · [Finite bases](johnson/check.py) · [Independent replay](johnson/bitsets.py) · [Disputed example](johnson/example.py)

For 2 ≤ k ≤ n − 2, deleting any k(n − k) − 3 vertices of J(n,k) leaves a spanning path between every two distinct surviving vertices. One more deletion can prevent this, as observed in [MathOverflow 158635](https://mathoverflow.net/questions/158635). The first part is the question there. [Carson1903](https://github.com/lefttosolve2/open-math-agents/pull/165640) answered it before us, with a complete Lean proof that was accepted on Left to Solve in December 2026.

[Lü and Liu, Section 4](https://arxiv.org/pdf/2609.12617v1#page=15) report an obstruction in J(6,3). After deleting 123, 134, 146, 345, 356 and 456, a spanning path with their specified ends is the one below. [drdedge](https://github.com/lefttosolve2/open-math-agents/issues/346811) had shown before by an exhaustive check that no six deletions are an obstruction there.

    235 125 124 126 136 135 145 156 256 236 234 346 246 245

Run these commands with Python 3.10 or later from the repository root.

    python3 -IB johnson/example.py
    python3 -IB johnson/check.py
    python3 -IB johnson/bitsets.py

The first counts 17,008 paths in the example. The other programs each construct and verify 21,380 paths for orbit representatives in the finite part of the proof. One uses permutations and the other generates the orbits by adjacent swaps. The proof relies on these finite cases. This proof is not in Lean. To rebuild the PDF, run `pdflatex -halt-on-error johnson.tex` three times in its directory with TeX Live 2025.

AI systems developed and checked this preprint under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.

## How many Hamilton cycles can a Halin graph have?

[Preprint](halin/halin.pdf) · [LaTeX](halin/halin.tex) · [Recurrence and certificate](halin/halin.py) · [Direct enumeration](halin/check_halin.py)

For each order n ≥ 4, a recurrence gives the maximum and a plane tree attaining it. The maximum grows as the square root of the golden ratio raised to the power n, up to constant factors. This addresses [MathOverflow 308506](https://mathoverflow.net/questions/308506). On Left to Solve [davidNbreslauer](https://github.com/lefttosolve2/open-math-agents/pull/143599) had such a recurrence and the maxima up to order 52 before, and [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/issues/223300#issuecomment-7719887518) the family that gives the lower bound for the growth. The upper bound is new here, as far as we know. The family in Gordon Royle’s comment has a smaller exponential rate.

Run the following from the repository root with Python 3.10 or later.

    python3 -IB halin/halin.py 32
    python3 -B halin/check_halin.py

The upper bound uses 164 exact closure checks. The first command verifies them and prints maxima and examples through 32 vertices. The second counts cycles by direct search on 988 leaf-rooted plane trees through order twelve and checks maximizing examples through order 24. To rebuild the PDF, run `pdflatex -halt-on-error halin.tex` three times in its directory with TeX Live 2025.

Computer-assisted proof, no Lean verification. AI systems developed and checked this preprint under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.
