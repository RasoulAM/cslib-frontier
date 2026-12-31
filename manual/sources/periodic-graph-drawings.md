<a id="tromino2025"></a>
## tromino2025

MIT–ULB CompGeom Group.
*Undecidability of Tiling with a Tromino*.
[arXiv:2509.07906v1 (2025), Section 2](https://arxiv.org/html/2509.07906v1#S2).
Bibliography key `Tromino2025`.

[PeriodicGraph.lean](../../CslibFrontier/Foundations/Combinatorics/PeriodicGraph.lean) uses a lattice offset from each protoedge's source to its target.
Edge indices retain parallel edges and the two incidences of loops.
[PeriodicDrawing.lean](../../CslibFrontier/Foundations/Geometry/Orthogonal/PeriodicDrawing.lean) uses integer coordinates with period `M` for the paper's coordinates with denominator `M`.

[DegreeThreeFan.lean](../../CslibFrontier/Foundations/Geometry/Orthogonal/DegreeThreeFan.lean) verifies the local square routes used in Lemma 2.3.
It checks each choice of an unused side and a selected incidence against the full real segments.
