# Hamilton cycles

**Sinity · Research preprints**

A Hamilton cycle visits every vertex of a graph exactly once and returns to its
start. On the *d*-dimensional hypercube these are the cyclic binary Gray codes:
closed tours of all words of *d* bits that flip one bit at a time.

| Paper | Question | Answer |
| --- | --- | --- |
| [Counting Hamilton cycles in the hypercube up to a bounded additive term](cube/hamilton-cubes.pdf) ([source](cube/hamilton-cubes.tex)) | How many Hamilton cycles *H*(*d*) does the *d*-cube have? | (*d* − 0.2105)/e ≤ *H*(*d*)^(1/2^*d*) ≤ *d*/e + O(*d*^(−1/10)) for all large *d* |
| [How many factors make a Cartesian product Hamiltonian?](products/hamilton-products.pdf) ([source](products/hamilton-products.tex)) | Multiply connected graphs with at most *m* vertices each. How many factors force a Hamilton cycle? | At worst ½ *m* log *m* + (log 2) *m* + o(*m*), if some factor is not bipartite or has two equal parts. Without such a factor there is never one. |
| [Predicting the next step of a random Hamilton cycle](prediction/hamilton-prediction.pdf) ([source](prediction/hamilton-prediction.tex)) | How well can one guess the next vertex of a random Hamilton cycle from its past? | On graphs with many Hamilton cycles, choosing uniformly among the unvisited neighbours is essentially optimal. On the *d*-cube the loss per step is log *d* − 1 + o(1). |
| [Predicting a random Hamilton cycle of the hypercube takes linear memory](memory/hamilton-memory.pdf) ([source](memory/hamilton-memory.tex)) | How much of this is left with *b* bits of memory? | With *N* = 2^*d* vertices, only O(1/log(*N*/*b*)) of the one nat per step that is gained by remembering all visited vertices. |

[Mütze's survey of Gray codes](https://www.combinatorics.org/ojs/index.php/eljc/article/view/ds26)
(Section 3.11, P12) records *H*(*d*)^(1/2^*d*) = (λ + o(1)) *d*/e with λ between
1/4 and 1, the lower end due to Knuth, and asks for better bounds on λ. The
theorem gives λ = 1. Whether the difference from *d*/e converges is open, and
the proof gives no explicit *d* from which the bounds hold.

[Geisler](https://arxiv.org/abs/2612.28690) proved in December 2026 that products
of many connected *regular* graphs of bounded order are Hamiltonian. The second
paper allows irregular factors and finds the number of factors needed up to a
lower order term, with explicit bounds for *m* ≥ 2^128. The exact number is open.

## Proof status

AI systems developed, wrote and checked the proofs under Sinity's direction.
There has been no independent human review. [Lean](cube/lean/) checks finite switching and counting given the patch and supply hypotheses. The short repairs and asymptotic estimates for the cube and the paper on memory have written proofs. In the paper on products Lean verifies the inequality behind the
lower bound; the upper bound has a written proof. In the paper on prediction Lean verifies Theorem 1 (an inequality for all
finite graphs) and Theorem 2 (the bound for the loss). Its other results,
including those for the cube, have written proofs. The constant 0.2105 uses a short computation in exact
rational arithmetic, which needs only the Python standard library:

    python3 cube/constant.py

A literature search on 27 December 2026 found no earlier proof of these
results. It was not exhaustive, and no claim of priority is made.

## Building

Run `pdflatex` twice on the source with TeX Live 2025.

The Lean files in `prediction` and `products` need Lean 4.37.1 and Mathlib:

```sh
git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git mathlib4
(cd mathlib4 && git rev-parse HEAD && lake exe cache get)
prediction/check.sh mathlib4
products/check.sh mathlib4
```

The expected commit is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The scripts
compile the files in a fresh directory and fail unless the main statements, which are
named in the papers, use only `propext`, `Classical.choice` and `Quot.sound`.

Code is under the [Apache License 2.0](LICENSE). The papers are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## The sharp vertex deletion bound for Hamilton paths in Johnson graphs

[Preprint](johnson/johnson.pdf) · [LaTeX](johnson/johnson.tex) · [Finite bases](johnson/check.py) · [Independent replay](johnson/bitsets.py) · [Disputed example](johnson/example.py)

For 2 ≤ k ≤ n − 2, deleting any k(n − k) − 3 vertices of J(n,k) leaves a spanning path between every two distinct surviving vertices. One more deletion can prevent this, as observed in [MathOverflow 158635](https://mathoverflow.net/questions/158635).

[Lü and Liu, Section 4](https://arxiv.org/pdf/2609.12617v1#page=15) report an obstruction in J(6,3). After deleting 123, 134, 146, 345, 356 and 456, a spanning path with their specified ends is

    235 125 124 126 136 135 145 156 256 236 234 346 246 245

Run these commands with Python 3.10 or later from the repository root.

    python3 -IB johnson/example.py
    python3 -IB johnson/check.py
    python3 -IB johnson/bitsets.py

The first counts 17,008 paths in the example. The other programs each construct and verify 21,380 paths for orbit representatives in the finite part of the proof. One uses permutations and the other generates the orbits by adjacent swaps. The proof relies on these finite cases. No Lean verification. To rebuild the PDF, run `pdflatex -halt-on-error johnson.tex` three times in its directory with TeX Live 2025.

AI systems developed and checked this preprint under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.

## How many Hamilton cycles can a Halin graph have?

[Preprint](halin/halin.pdf) · [LaTeX](halin/halin.tex) · [Recurrence and certificate](halin/halin.py) · [Direct enumeration](halin/check_halin.py)

For each order n ≥ 4, a recurrence gives the maximum and a plane tree attaining it. The maximum grows as the square root of the golden ratio raised to the power n, up to constant factors. This addresses [MathOverflow 308506](https://mathoverflow.net/questions/308506). The family in Gordon Royle’s comment has a smaller exponential rate.

Run the following from the repository root with Python 3.10 or later.

    python3 -IB halin/halin.py 32
    python3 -B halin/check_halin.py

The upper bound uses 164 exact closure checks. The first command verifies them and prints maxima and examples through 32 vertices. The second counts cycles by direct search on 988 leaf-rooted plane trees through order twelve and checks maximizing examples through order 24. To rebuild the PDF, run `pdflatex -halt-on-error halin.tex` three times in its directory with TeX Live 2025.

Computer-assisted proof, no Lean verification. AI systems developed and checked this preprint under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.
