# Bounded circulation source check

<a id="schrijver-bounded-circulation-cut"></a>
## schrijver-bounded-circulation-cut

Schrijver, *Combinatorial Optimization* (bibliography key `Schrijver2003`).

Independent non-author AI check by Luna (`va-scout-a6e51b`), run `20261231-211453-707258-scout`, recorded on 2026-12-31.

**Inspected edition and locators.**
The extraction’s front matter identifies Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, © 2004, ISBN 3-540-20456-3.
I read §3.2, printed pp. 29–30; §11.1, p. 170; and §11.2, pp. 171–172.
§3.2 permits parallel arcs and loops and defines arcs entering/leaving a vertex set by endpoint membership.
§11.1 defines excess as entering flow minus leaving flow.
§11.2 defines circulation by equality of entering and leaving flow at each vertex.
Suppose that on each arc the lower bound is at most the upper bound.
Theorem 11.2 states that a circulation between the bounds exists if and only if, for every vertex subset, the sum of the lower bounds over arcs entering the subset is at most the sum of the upper bounds over arcs leaving it, as in (11.4).
With integer bounds, the circulation can be chosen integral.
Corollary 11.2a rounds a real circulation between its arcwise floor and ceiling.

**Endpoint 1 — `exists_bounded_circulation_iff` (module at `148c569daaf9c47b2532e2455811675a1fbe37a7`, original PR base `b09732b1c6c5e765b541213b2f7eac4e1879005d`).**
The source headline is faithful for the stated integral specialization: it assumes finite vertices, a finite arc index type, and compatible signed integer bounds; it concludes an integer circulation between those bounds iff the oriented cut inequalities hold.
It does not claim the general real-bound theorem.
Arc IDs preserve parallel arcs; loops contribute to neither cut boundary, consistent with §3.2.
The proof shifts lower bounds and invokes indexed max-flow/min-cut; this is a proof method, not an extra theorem premise.
The concrete parallel-arc/loop feasible witness and infeasible cut witness are present in the module.

Six-point check (non-adversarial result): **(1)** N/A; **(2)** N/A; **(3)** object is an integer-valued circulation on the original indexed arcs; **(4)** every finite vertex subset and every arc are quantified, with integer bounds and `lower ≤ upper`; **(5)** no added mathematical assumption beyond the finite types and compatible bounds; **(6)** accepted deviation is the explicitly named integral specialization, not all real bounds.

**Endpoint 2 — `exists_circulation_floor_ceil` (same module).**
The statement matches Corollary 11.2a for finite indexed digraphs: a real circulation rounds to an integer circulation between floor and ceiling on each original arc.
The bounds are derived from the input, and the proof uses the integral specialization above.
Six-point check: **(1)** N/A; **(2)** N/A; **(3)** the rounded object is a circulation on the same arcs; **(4)** all arcs and vertices are quantified; **(5)** no additional mathematical assumption; **(6)** finite indexed representation is explicit, retaining parallel IDs and loops.

**Inspection limits.**
The reviewer checked text extracted from the electronic edition.
The source pass did not establish broader caller or dependency coverage.
