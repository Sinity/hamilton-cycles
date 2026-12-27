# Hamilton cycles

**Sinity · Research preprints**

A Hamilton cycle visits every vertex of a graph exactly once and returns to its
start. On the *d*-dimensional hypercube these are the cyclic binary Gray codes:
closed tours of all words of *d* bits that flip one bit at a time.

| Paper | Question | Answer |
| --- | --- | --- |
| [Counting Hamilton cycles in the hypercube up to a bounded additive term](cube/hamilton-cubes.pdf) ([source](cube/hamilton-cubes.tex)) | How many Hamilton cycles *H*(*d*) does the *d*-cube have? | (*d* − 0.2105)/e ≤ *H*(*d*)^(1/2^*d*) ≤ *d*/e + O(*d*^(−1/10)) for all large *d* |

[Mütze's survey of Gray codes](https://www.combinatorics.org/ojs/index.php/eljc/article/view/ds26)
(Section 3.11, P12) records *H*(*d*)^(1/2^*d*) = (λ + o(1)) *d*/e with λ between
1/4 and 1, the lower end due to Knuth, and asks for better bounds on λ. The
theorem gives λ = 1. Whether the difference from *d*/e converges is open, and
the proof gives no explicit *d* from which the bounds hold.

## Proof status

AI systems developed, wrote and checked the proofs under Sinity's direction.
There has been no independent human review. The proofs are written proofs and
are not formalized. The constant 0.2105 uses a short computation in exact
rational arithmetic, which needs only the Python standard library:

    python3 cube/constant.py

A literature search on 27 December 2026 found no earlier proof of the theorem.
It was not exhaustive, and no claim of priority is made.

## Building

Run `pdflatex` twice on the source with TeX Live 2025.

Code is under the [Apache License 2.0](LICENSE). The papers are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
