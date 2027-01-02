<a id="chendengteng2009"></a>
## chendengteng2009

Xi Chen, Xiaotie Deng, and Shang-Hua Teng.
"Settling the Complexity of Computing Two-Player Nash Equilibria."
Journal of the ACM, 56(3):14:1-14:57, May 2009, doi:10.1145/1516512.1516516, preprint arXiv:0704.1678v1 (53 pages, SHA-256 `c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed`).
Checked firsthand in full against arXiv:0704.1678v1: Section 2 (pp. 10-14, Proposition 2.1, Lemma 2.2, Proposition 2.3), Section 4.1 (pp. 16-18, Theorem 4.1, Definition 4.2, Corollary 4.3, Definitions 4.4-4.5, Theorem 4.6), Section 4.2 (pp. 18-20, Figure 2 constraints `P[T, eps]`, Theorem 4.7, `Poly_c-Gcircuit`), Section 5 (p. 21, Theorems 5.1-5.2, Lemmas 5.6-5.8), Section 6 (pp. 22-26, Figure 3, Definition 6.1, Lemmas 6.2-6.4), Section 7 (pp. 26-34, Property 2, Figures 4-9, Lemmas 7.1-7.3), Section 8 (pp. 34-42, Definition 8.1, Figure 10, Lemmas 8.2-8.10), Appendix B (pp. 50-51, Theorem 4.7 padding), Appendix C (p. 51, Lemma 5.8 padding), and Appendix D (pp. 52-53, gadget proofs).
Four minor typos in arXiv:0704.1678v1 are noted for formalization: Figure 4 line 6 prints `p_t <= r_t` instead of `p_t < r_t` (matching Lemma 7.1's proof); Figures 8 and 9 omit `- 5` when solving `r_t = a(2b + 1) + 5` for `a`; Appendix B (p. 51) writes `K^{1 - b} alpha` for both `G_zeta` and `G_{x zeta}` whereas only `G_zeta` scales by `K^{1 - b}` and `G_{x zeta}` retains its dimensionless multiplier `alpha`; Appendix C (p. 51) writes `max_k a_{i,k}` instead of `max_k b_{i,k}` in the row-max normalization of `B'`.
`CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses/Brouwer/Basic.lean` formalizes `ColoringTriple`, `BrouwerF1Instance`, `Accommodated`, `IsPanchromaticSimplex` (Definition 4.2), the `2d`-bit case encoding of Definition 4.4, totalized `BrouwerF1` (Definition 4.5 for `f_1 = 3`), Property 2 (`boundaryContinuity`), `BrouwerF1_mem_FNP`, `BrouwerF1_isTotalSearch` (via Corollary 4.3 in `Kuhn.lean`), and `BrouwerF1_mem_TFNP`.
`CslibFrontier/Computability/Complexity/Classes/TFNP/Subclasses/GCircuit/Basic.lean` formalizes the nine-gate generalized circuit model (`GateKind`, `GCircuitGate`, `GCircuitCode`, `WellFormed`, `BoolValEps`, `SatGateWith`, `SatGate`, `IsApproxSolutionWith`, `IsApproxSolution`, `Poly3GCircuit` from Section 4.2 and Figure 2), mutual exclusivity of Boolean values, monotonicity, dyadic grid rounding (`roundGrid`), dummy-node padding (`padDummyNodes`, corrected Appendix B), and `Poly3GCircuit_mem_FNP`.
`GCircuitGate.WellFormed` additionally requires `g.in2 != g.out` on subtraction gates beyond Section 4.2 to avoid the column-`2k` collision between `R_{2k_2-1, 2k}` and `R_{2k-1, 2k}` in Figure 3's Class `L` gadget.

<a id="daskalakisgoldbergpapadimitriou2009"></a>
## daskalakisgoldbergpapadimitriou2009

Constantinos Daskalakis, Paul W. Goldberg, and Christos H. Papadimitriou.
"The Complexity of Computing a Nash Equilibrium."
SIAM Journal on Computing, 39(1):195-259, 2009, doi:10.1137/070699652.
DOI verified via Crossref; full journal text paywalled and not separately inspected.
Cited strictly as historical background credit for `PPAD`-completeness of Nash equilibria and arithmetic/generalized-circuit gadgets.

<a id="daskalakisgoldbergpapadimitriou2009cacm"></a>
## daskalakisgoldbergpapadimitriou2009cacm

Constantinos Daskalakis, Paul W. Goldberg, and Christos H. Papadimitriou.
"The Complexity of Computing a Nash Equilibrium."
Communications of the ACM, 52(2):89-97, February 2009, doi:10.1145/1461928.1461951.
Crossref DOI and 6-page author expository manuscript (`simplified.pdf`, SHA-256 `f5fd2c4b041ad20258b362654070dbe884db94ee4045cbe4666fd326cbb0a236`) verified firsthand (Section 2 PPAD and End-of-Line, Section 3 Theorem 3.1, Section 4 Theorem 4.1).
Cited as expository background alongside `ChenDengTeng2009`.

<a id="goldbergpapadimitriou2006"></a>
## goldbergpapadimitriou2006

Paul W. Goldberg and Christos H. Papadimitriou.
"Reducibility Among Equilibrium Problems."
In Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC 2006), pages 61-70, ACM, 2006, doi:10.1145/1132516.1132526.
DOI verified via Crossref; full proceedings text paywalled and not separately inspected.
Cited strictly as historical background credit for reductions among equilibrium search problems.
