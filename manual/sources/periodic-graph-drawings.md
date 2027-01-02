<a id="tromino2025"></a>
## tromino2025

MIT–ULB CompGeom Group.
*Undecidability of Tiling with a Tromino*.
[arXiv:2509.07906v1 (2025), Section 2](https://arxiv.org/html/2509.07906v1#S2).
Bibliography key `Tromino2025`.

[PeriodicGraph.lean](../../CslibFrontier/Foundations/Combinatorics/PeriodicGraph.lean) uses a lattice offset from each protoedge's source to its target.
Edge indices retain parallel edges and the two incidences of loops.
[PeriodicDrawing.lean](../../CslibFrontier/Foundations/Geometry/Orthogonal/PeriodicDrawing.lean) uses integer coordinates with period `M` for the paper's coordinates with denominator `M`.

[PeriodicTrackDrawing.lean](../../CslibFrontier/Foundations/Geometry/Orthogonal/PeriodicTrackDrawing.lean) proves Theorem 2.1.
It routes local edges along private tracks between incidence ports in their endpoint cells.
Distinct lifted edges meet only at shared endpoints or proper perpendicular crossings, and every triple contact is a shared endpoint.
The integer period is at most `16 * (|V| + |E| + 1)`, and the vertex fans are orthogonal at degree at most four.

[DegreeThreeFan.lean](../../CslibFrontier/Foundations/Geometry/Orthogonal/DegreeThreeFan.lean) verifies the local square routes used in Lemma 2.3.
It checks each choice of an unused side and a selected incidence against the full real segments.

[PeriodicVertexFan.lean](../../CslibFrontier/Foundations/Geometry/Orthogonal/PeriodicVertexFan.lean) proves Lemma 2.3 for integer drawings with one or two periods.
A selected protoedge end fixes the westward route at every copy of its degree-three vertex.
The graph and its lattice offsets are unchanged.
The period and vertex coordinates grow by 32, preserving the rational placements.
Clipped edge supports and fan contacts give real planarity, including both ends of loops.
Complementary proofs preserve orthogonality and locality.
The construction also allows degree-four vertices, where it restores the old initial directions.
