# Lean 4 proof: Hamilton paths in Johnson graphs

Complete, unconditional Lean 4.37.1 proof of the main theorem of `johnson.tex`:
for $k, h \ge 2$, the maximum number of arbitrary vertex deletions preserving Hamilton connectivity of $J(k+h, k)$ is $kh - 3$.

- **Statement:** `Johnson30.VertexDeletionTheorem` in `Johnson30/Statement.lean` (Mathlib definitions only).
- **Main theorem:** `Johnson30.johnson_vertex_deletion` and `Johnson30.johnson_vertex_deletion'` in `Johnson30/Main.lean`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `bash check.sh` (verified from a fresh clone with Lean 4.37.1 and pinned Mathlib).
- **Verification scope:** Built from source by the author AI session; statements compared against `johnson.tex` by an independent AI session. No human mathematical review.
