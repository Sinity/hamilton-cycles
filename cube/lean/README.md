# Finite switching for Hamilton cycles in a cube

[Paper, Switching](https://github.com/Sinity/hamilton-cycles/blob/822edaa35e44914705dea130555bc8f92fc2e993/cube/hamilton-cubes.tex#L196-L222). This supplement concerns the finite counting step. It does not certify the asymptotic theorem.

Use Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. In a prepared Lake project with those dependencies built, run `lake env bash /absolute/path/to/check.sh`. The script copies the standalone source into a fresh temporary directory, builds it there, imports it and checks the axiom reports.

## Dictionary

* A vertex is a layer bit and a function from Fin p to Bool. A horizontal edge has a coordinate and the endpoint with that bit zero. Graph stores two horizontal sets and the base vertices with rungs. Hamilton requires valid edges, two distinct neighbours at every vertex, and reachability between every two vertices. Thus tours counts labelled undirected edge sets once each.
* A Patch supplies the preceding joining lemma. For the paper take A to be the horizontal positions disjoint from S, D to be S ∪ S′ and family to consist of restrictions to A. These restrictions retain all the information since the deleted edges R are fixed. The join may be any choice satisfying the lemma.
* Supply counts k-edge subsets of an input with 2k distinct endpoints outside D and at most B completions on those endpoints. Each completion is a k-edge set covering those same 2k vertices, hence a perfect matching of the induced cube graph. The matching itself always counts.
* Write E = p·2^(p−1), F = family size, L = minimum supply, G = number of different outputs and H = number of tours. Patch.output_count proves (FL)² ≤ choose(E,k) B G. For each matching with α eligible inputs there are α² ordered pairs. Cauchy–Schwarz bounds the sum of those squares from below. The rungs outside D recover the support. Once the matching is known both inputs are recovered, so at most B triples contribute per output.
* Patch.tour_bound replaces G on the right by X + H ∑ᵢ₌₀ʳ choose(s+r,i). Outside a set of size at most X each output must have at most s shared edges and admit a repair using at most r switches. The proof encodes it by the repaired tour and a subset of its shared edges. A repair witness only has to undo to a Hamilton cycle with the specified local edge conditions. No bound on how many outputs share a repair is assumed.
* Patch.all_switches_bound needs only the patch and supply. Reversing all switches works with X = 0, s = E−k, r = k. Patch.zero_switch recovers F² ≤ H. The paper improves this loss using few cycles, few shared edges and a spanning tree of links.

The construction of the family and join, matching supply estimates, exceptional counts, existence of short repairs and the limiting analysis remain in the paper.

## Reproduce the check

Run these commands here with Elan and Git installed.

```sh
lake update
lake exe cache get
lake env bash check.sh
```

AI agents developed and checked this supplement under Sinity’s direction. No independent human review is claimed.
