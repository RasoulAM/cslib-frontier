<a id="buss1986"></a>
## buss1986

Samuel R. Buss.
*Bounded Arithmetic*.
Studies in Proof Theory, vol. 3, Bibliopolis, Naples, 1986 (revision of 1985 Princeton Ph.D. thesis; bibliography key `Buss1986`), https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/Buss_Thesis_OCR.pdf (228 pp., SHA-256 `5e747a1109071f3370004b1b4f189c59c9c861674456e0b7b05b8c347c6fd788`).
Checked firsthand against the author OCR PDF on 2026-12-30 UTC: §2.1-§2.2 (PDF pp. 34-38, language `L_{S_2}`, `Σ^b_i`/`Π^b_i` hierarchy, 32 open `BASIC` axioms, `S^i_2`, `T^i_2`, and `LIND`), §2.3 Theorem 5 (PDF p. 42, `Π^b_i-IND` in `T^i_2`), §2.4 Theorem 6 (PDF p. 43, equivalence of `Σ^b_i-PIND` and `Σ^b_i-LIND`), §4.7 (TOC PDF p. 3, Parikh's theorem), §5.3 Theorem 6, Corollaries 7-8, and Theorem 9 (PDF pp. 105-106, witnessing for `S^i_2`), and §6.1-§6.2 (PDF pp. 110-113, `PV` and `PV_1`).

<a id="cobham1965"></a>
## cobham1965

Alan Cobham.
"The Intrinsic Computational Difficulty of Functions."
In Yehoshua Bar-Hillel, ed., *Logic, Methodology and Philosophy of Science: Proceedings of the 1964 International Congress*, Studies in Logic and the Foundations of Mathematics, North-Holland, Amsterdam, 1965, pp. 24-30 (bibliography key `Cobham1965`).
Metadata only; primary PDF not inspected (cited alongside Cook and Nguyen, §6B Theorem 6.16).

<a id="cooknguyen2010"></a>
## cooknguyen2010

Stephen Cook and Phuong Nguyen.
*Logical Foundations of Proof Complexity*.
Perspectives in Logic, Cambridge University Press, 2010 (bibliography key `CookNguyen2010`), https://doi.org/10.1017/CBO9780511676277 . Checked firsthand against the author September 3, 2008 draft https://www.cs.toronto.edu/~sacook/homepage/book/main.ps (448 pp., SHA-256 `ae0be978ea5f64bf541c42ba985454c7b459a003996379fccb61e2ed8313e2c4`) and author errata https://www.cs.toronto.edu/~sacook/homepage/corrections.pdf (updated 6 Dec 2013, 2 pp., SHA-256 `12e763f80004a112fa1eb09d29f748255026fc2a91cd2b905654a3733d39b58a`) on 2026-12-30 UTC.
Draft numbering verified: §4B-§4C Definition 4.14 and eq. (47) (PDF pp. 89 and 92, `Σ^B_i`/`Π^B_i` hierarchy and carry-lookahead binary addition), §5A Figure 2, Definitions 5.2-5.5, and Corollary 5.8 (PDF pp. 100-103, `2-BASIC`, `Φ-COMP`, `V^i`, `Φ-IND`/`MIN`/`MAX`), §5C Definition 5.23, Theorem 5.24, and Lemma 5.25 (PDF pp. 109-111, two-sorted Parikh theorem), §6A Corollaries 6.1 and 6.4 (PDF pp. 136-137), §6B Definition 6.17 (PDF p. 145, generalized `gΣ^B_i`/`gΠ^B_i` hierarchy), §8B Definitions 8.17-8.18, Lemma 8.19, Theorem 8.20, Definition 8.26, and Theorems 8.27 and 8.31-8.33 (PDF pp. 209-213, `VPV` and `V^1`), §8C Definitions 8.35-8.36, Lemma 8.37, Definition 8.39, Exercise 8.40, Definition 8.41, Theorem 8.42, Theorem 8.48, Definition 8.51, and Theorem 8.52 (PDF pp. 216-222, `SIND`, `TV^i`, string order, `SMIN`/`SMAX`, `TV^0 <= VPV`, and `Σ^B_0-BIT-REC`), §8F Theorem 8.80 (PDF p. 235, two-sorted KPT witnessing), and §8H Definitions 8.103-8.105, 8.108, 8.110-8.111, Theorem 8.112, Corollaries 8.121-8.122, and Theorem 8.123 (PDF pp. 253-261, `S^i_2`/`T^i_2` and RSUV isomorphism).
Note: the 2008 draft states Theorem 8.42 (`Σ^B_i-SMIN`/`SMAX` in `TV^i`) for `i >= 0`, whereas the `i = 0` case fails (`V^0 + Σ^B_0-SMAX` proves `Σ^B_1-COMP`, while `TV^0 <= VPV`); `Hierarchy.lean` proves `Σ^B_{i+1}-SMAX`/`SMIN` soundly for `TV^{i+1}`.
By contrast, Theorem 8.52 (`TV^0 |- Σ^B_0-BIT-REC`) holds at `i = 0` (only the 2008 draft proof route via Theorem 8.42 fails at `i = 0`); `Hierarchy.lean` proves `Σ^B_0-BIT-REC` for all `TV^i` (`i >= 0`, including `TV^0`) directly via `Σ^B_0-SIND`, derives the `cutStr` form in `VPVModel`, and proves `TV^0 <= VPV`.
Cited by [VPV.lean](../../CslibFrontier/Logics/BoundedArithmetic/VPV.lean), [Models.lean](../../CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean), [Arith.lean](../../CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Arith.lean), and [Hierarchy.lean](../../CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Hierarchy.lean).

<a id="jerabek2004"></a>
## jerabek2004

Emil Jeřábek.
"Dual Weak Pigeonhole Principle, Boolean Complexity, and Derandomization."
*Annals of Pure and Applied Logic* 129(1-3):1-37, 2004 (bibliography key `Jerabek2004`), https://doi.org/10.1016/j.apal.2003.12.003 . Checked firsthand against the author PDF https://users.math.cas.cz/~jerabek/papers/wphp.pdf (35 pp., SHA-256 `bc9aab14c05edd2b55e41a62c872434eeb06a815ba9e3b728dd5026f8e77d472`) on 2026-12-30 UTC: §0 Propositions 0.1-0.2 (p. 2), §3 Definition 3.1, Lemma 3.2, Corollary 3.3, and Lemma 3.4 (pp. 19-20, worst-case and average-case hard truth tables from `dWPHP(PV)`), §4 Definition 4.4, Lemma 4.5, Lemma 4.10, and Proposition 4.11 (pp. 23 and 26-28, `PV`-constructible NW designs, simultaneous hard sequences, and `HARD` conservativity), and Appendix A Proposition A.5 (pp. 32-35, elementary binomial tail bound in `PV`).

<a id="jerabek2007"></a>
## jerabek2007

Emil Jeřábek.
"Approximate Counting in Bounded Arithmetic."
*Journal of Symbolic Logic* 72(3):959-993, 2007 (bibliography key `Jerabek2007`), https://doi.org/10.2178/jsl/1191333850 . Checked firsthand against the author PDF https://users.math.cas.cz/~jerabek/papers/apx.pdf (38 pp., SHA-256 `a747b079065ad26dd5ddfe566d34a639499aff1d0231be5e178ad1973b50c839`) on 2026-12-30 UTC: §1 (pp. 3-5, `S^i_2`, `T^i_2`, `PV_1`, `dPHP`, `dWPHP(PV)`, and `dWPHP(eval)`), §2.1 Definitions 2.1 and 2.3-2.6, Lemmas 2.2 and 2.4, and Theorem 2.7 (pp. 6-9, NW-PRG retraction-pair counting in `APC_1`), §2.2 Definition 2.8, Lemmas 2.10-2.11, Definition 2.12, Theorem 2.13 (`HARD^A` conservativity), Lemma 2.14 (`Size`), Propositions 2.15-2.16, Lemma 2.17, Propositions 2.18-2.19, and Definition 2.20 (pp. 9-17), and §3 Definition 3.9, Lemma 3.10, Proposition 3.11, Corollary 3.12, Definitions 3.17-3.21, Lemma 3.24, Theorem 3.25, Definition 3.27, and Corollary 3.28 (pp. 22-31, `prBPP`, `CAPP`/`APP`, and `prMA`).

<a id="jerabek2009"></a>
## jerabek2009

Emil Jeřábek.
"Approximate Counting by Hashing in Bounded Arithmetic."
*Journal of Symbolic Logic* 74(3):829-860, 2009 (bibliography key `Jerabek2009`), https://doi.org/10.2178/jsl/1245158087 . Checked firsthand against the author PDF https://users.math.cas.cz/~jerabek/papers/hash.pdf (34 pp., SHA-256 `4b3c28dd9b4b7b0d53b575f9b28bb6b18220cf1ae007340613e820f7aae6c985`) on 2026-12-30 UTC: §2 Theorem 2.1 and Observation 2.2 (pp. 3-7, `sWPHP`/`iWPHP`/`rWPHP`, conservativity, and smooth surjections), §3 Definition 3.1, Lemma 3.3, Theorem 3.4, Corollary 3.5, Lemma 3.7, Theorem 3.8, Corollaries 3.9-3.12, and Theorem 3.13 (pp. 9-14, Carter-Wegman `GF(2)` hash separation, Sipser Coding Lemma, coretracted surjection converse, and union bound), and §4 Theorems 4.1-4.2 (pp. 22-24, Ramsey's theorem and Erdős's tournament principle).

<a id="krajicekpudlaktakeuti1991"></a>
## krajicekpudlaktakeuti1991

Jan Krajíček, Pavel Pudlák, and Gaisi Takeuti.
"Bounded Arithmetic and the Polynomial Hierarchy."
*Annals of Pure and Applied Logic* 52(1-2):143-153, 1991 (bibliography key `KrajicekPudlakTakeuti1991`), https://doi.org/10.1016/0168-0072(91)90043-L . Metadata only; primary PDF not inspected (Crossref verified; cited alongside Cook and Nguyen, §8F Theorem 8.80).

<a id="parikh1971"></a>
## parikh1971

Rohit Parikh.
"Existence and Feasibility in Arithmetic."
*Journal of Symbolic Logic* 36(3):494-508, 1971 (bibliography key `Parikh1971`), https://doi.org/10.2307/2269958 . Metadata only; primary PDF not inspected (Crossref verified; cited alongside Buss, §4.7, and Cook and Nguyen, §5C Theorem 5.24).

<a id="takeuti1993"></a>
## takeuti1993

Gaisi Takeuti.
"RSUV Isomorphisms."
In Peter Clote and Jan Krajíček, eds., *Arithmetic, Proof Theory, and Computational Complexity*, Oxford Logic Guides, vol. 23, Oxford University Press, 1993, pp. 364-386 (bibliography key `Takeuti1993`), https://doi.org/10.1093/oso/9780198536901.003.0016 . Metadata only; primary PDF not inspected (Crossref verified; cited alongside Cook and Nguyen, §8H Theorem 8.112).
