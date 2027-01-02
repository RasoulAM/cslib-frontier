<a id="chandraetal1996"></a>
## chandraetal1996

Ashok K. Chandra, Prabhakar Raghavan, Walter L. Ruzzo, Roman Smolensky, and Prasoon Tiwari.
*The Electrical Resistance of a Graph Captures its Commute and Cover Times*.
*Computational Complexity* 6(4), pp. 312–340, 1996 (bibliography key `ChandraEtAl1996`).
[Author PDF](https://homes.cs.washington.edu/~ruzzo/papers/resist.pdf), §2, Theorem 2.1, printed and PDF page 6 (SHA-256 `76f593c14de03faf9f2ebc0b9b4014e5b8e352d2df1eaf0e3ed464b6a3e961fc`).

[`commuteTime_randomWalk_eq_mul_effectiveResistance`](../../CslibFrontier/Probability/MarkovChain/CoverTime.lean) proves the simple-graph case of Theorem 2.1 for every pair of vertices in a finite connected simple graph.
Section 2 starts on p. 5 with an undirected connected graph and does not explicitly discuss parallel edges there.
On p. 6, equations (2.4) and (2.5) sum over adjacent vertices without multiplicity; Lean uses `SimpleGraph` and does not cover parallel edges.
The source's `m` is `#G.edgeFinset`, and its uniform-neighbor walk and expected passage times are `randomWalk G` and `hittingTime`, with the two directions added by `commuteTime`.
The one-ohm network uses Mathlib's `SimpleGraph.lapMatrix`: [`effectiveResistance`](../../CslibFrontier/Foundations/Combinatorics/SimpleGraph/EffectiveResistance.lean) is the voltage drop in a solution with unit net current into the source and out of the sink, defined independently of the walk.
The proof superposes the two hitting-time potentials and uses uniqueness of voltage differences; coincident endpoints, including the singleton, give zero on both sides.
The identity is stated in `ℝ≥0∞` to match the expected times, which are finite by connectedness.
This does not cover the weighted-network commute-time identity of [Levin–Peres, Proposition 10.7](../../results/levin-peres-2017.md#chapter-10-hitting-times) or the resistance-based cover-time estimates of Chandra et al.
