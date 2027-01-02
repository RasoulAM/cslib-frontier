<a id="maclagansturmfels2014"></a>
## maclagansturmfels2014

Diane Maclagan and Bernd Sturmfels.
*Introduction to Tropical Geometry*, prepublication draft, 11 August 2014 PDF (363 pages, SHA-256 `04f09c4d5b64bd5f6025be901e3972c32a77c617ae9fb8634a0a98ca670abbe0`).
Checked equation (1.2.6) and Remark 1.2.5 on printed p. 14 (PDF 20) and the singularity criterion in §1.3 on pp. 15–16 (PDF 21–22).
[Assignment/Tropical.lean](../../CslibFrontier/Algorithms/Lean/Assignment/Tropical.lean) uses the min-plus permanent for the assignment value and specializes the nonuniqueness criterion to finite integer costs and the matching returned by the Hungarian method.

For §5.2 see printed pp. 226–235 (PDF 232–241).
[TropicalHull.lean](../../CslibFrontier/Algorithms/ShortestPaths/TropicalHull.lean) uses Definition 5.2.1, the type on p. 230 and Propositions 5.2.6, 5.2.7, 5.2.10 and 5.2.17.
[TropicalCell.lean](../../CslibFrontier/Algorithms/ShortestPaths/TropicalCell.lean) realizes the closed cell of (5.2.5) in Proposition 5.2.14 using shortest distances.

For §1.2 see printed pp. 13–14 (PDF 19–20), equations (1.2.4)–(1.2.5), Proposition 1.2.3 and Example 1.2.4.
[TropicalPolynomial.lean](../../CslibFrontier/Algorithms/Lean/Knapsack/TropicalPolynomial.lean) makes the necessary positive common column sum explicit.
[TropicalDP.lean](../../CslibFrontier/Algorithms/Lean/Knapsack/TropicalDP.lean) computes the coefficients and counts candidate terms.

For §5.3 see printed pp. 241–245 and 249 (PDF 247–251 and 255).
[TropicalRank.lean](../../CslibFrontier/Algorithms/Lean/Assignment/TropicalRank.lean) uses Definitions 5.3.1 and 5.3.3 and Proposition 5.3.5.
It proves the outer inequality of (5.3.1) directly.
[TropicalRankSeparation.lean](../../CslibFrontier/Algorithms/Lean/Assignment/TropicalRankSeparation.lean) treats the ordinary identity matrix (5.3.5) from Proposition 5.3.9 and Examples 5.3.10 and 5.3.18.

For §4.4 see pp. 183–184 (PDF 189–190), (4.4.2) and Definition 4.4.1.
[TropicalPlucker.lean](../../CslibFrontier/Algorithms/Lean/Matroid/TropicalPlucker.lean) relates min-plus basis costs to the negated scores of [Murota's exchange axiom](discrete-convex-analysis.md#murota2003).
For uniform rank two it gives the distinct-label quartet inequality in Lemma 4.3.6, p. 173 (PDF 179).
[FourPoint.lean](../../CslibFrontier/Foundations/Combinatorics/SimpleGraph/MetricGraph/FourPoint.lean) proves necessity for finite trees with positive real edge lengths, including interior points and repeated labels.
The separation formula for two attachments is a library consequence of the median coordinates.
The book permits zero edge lengths on p. 172.
[RemovablePair.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/RemovablePair.lean) implements the maximizing triple search in the induction step on p. 173 for rational tables.
It recovers both nonnegative limb lengths and the off-diagonal entries of the deleted row.
An additional bound for every pair of remaining outside labels avoids identifying an arbitrary three-point limb with the length of the first edge of a realizing tree.

[Graft.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Graft.lean) gives an independent version of the attachment step on p. 173.
The retained leaf already marks the intended attachment point, so the algorithm replaces it with two leaves on nonnegative rational limbs.
Each old edge separates the new leaf from exactly the same labels as the retained leaf.
The path length update adds the contributions of the two new edges, including when either length is zero.

[Reconstruct.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Reconstruct.lean) implements the constructive direction of Lemma 4.3.6 on p. 173 (PDF 179) for rational distances.
The input is a nonempty list of distinct labels with a symmetric, zero-diagonal table satisfying the triangle and four-point inequalities.
Unlike the proof on p. 173, the algorithm shortens the retained limb before the recursive call.
The bound for all outside pairs preserves triangles, including when two labels coincide in the reduced table.
Grafting restores every entry and yields exactly the input labels in a rooted binary tree with nonnegative rational lengths.

[Recognition.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Recognition.lean) tests arbitrary rational tables on nonempty lists of distinct labels.
Each ordered quartet checks a diagonal entry, symmetry and the four-point inequality from Lemma 4.3.6.
Repeated endpoints recover the triangle inequality.
On success, all $n^4$ tests pass and reconstruction realizes the table.
On failure, the scan stops within that bound and returns a violating quartet.
[Necessity.lean](../../CslibFrontier/Algorithms/Lean/TreeReconstruction/Necessity.lean) rules out any such binary tree by showing that nested or disjoint leaf sets force the inequality even with zero edge lengths.
The scan and test count are library contributions.
The count excludes reconstruction and gives no machine runtime bound.
Zero-edge contraction and uniqueness remain outside these results.

[Assignment/Valuation.lean](../../CslibFrontier/Algorithms/Lean/Assignment/Valuation.lean) combines the Hungarian certificate for §1.2 with integral transport exchange and the §4.4 characterization.
For a complete integer matrix it evaluates maximal minors and proves the resulting costs satisfy the tropical Plücker relations.
This is a library application of those results.
