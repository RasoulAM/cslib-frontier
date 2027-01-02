<a id="feige1996"></a>
## feige1996

Uriel Feige.
"A Threshold of ln n for Approximating Set Cover (Preliminary Version)."
*Proceedings of the 28th Annual ACM Symposium on Theory of Computing (STOC 1996)*, pp. 314-318, 1996 (BibTeX key `Feige1996`).
DOI: https://doi.org/10.1145/237814.237977 . Metadata checked via Crossref API on 2027-01-01 UTC; the paywalled conference PDF was not inspected firsthand and this entry is cited only as the preliminary version of [Feige1998](../sources.md#feige1998).

<a id="moshkovitz2012"></a>
## moshkovitz2012

Dana Moshkovitz.
"The Projection Games Conjecture and the NP-Hardness of ln n-Approximating Set-Cover."
*Approximation, Randomization, and Combinatorial Optimization.
Algorithms and Techniques (APPROX/RANDOM 2012)*, LNCS, pp. 276-287, 2012 (BibTeX key `Moshkovitz2012`).
DOI: https://doi.org/10.1007/978-3-642-32512-0_24 . Metadata checked via Crossref API on 2027-01-01 UTC; the paywalled proceedings PDF was not inspected firsthand and this entry is cited only as the preliminary conference version of [Moshkovitz2015](#moshkovitz2015).

<a id="moshkovitz2015"></a>
## moshkovitz2015

Dana Moshkovitz.
"The Projection Games Conjecture and the NP-Hardness of ln n-Approximating Set-Cover."
*Theory of Computing* 11(7), 221-235, 2015 (BibTeX key `Moshkovitz2015`).
DOI: https://doi.org/10.4086/toc.2015.v011a007 ; official open-access CC-BY PDF (15 pages), https://theoryofcomputing.org/articles/v011a007/v011a007.pdf . Checked firsthand on 2027-01-01 UTC against the official *Theory of Computing* PDF (SHA-256 `51072837058066469129fdc62ad6b16725bce6ea97dfeb2110172b464cdfa1d7`): Section 1 Definition 1.1 and Theorem 1.2 (p. 222), Section 2 Theorems 2.1 and 2.3 (pp. 223-224), Section 4.1 Definitions 4.1-4.2, Lemmas 4.3-4.4, Definitions 4.5-4.6, Lemma 4.7, and Corollary 4.8 (pp. 225-228), and Section 4.2 Lemma 4.9, Claim 4.10, and Proof of Theorem 1.2 (pp. 228-229).
Cross-checked firsthand on 2027-01-01 UTC against `arXiv:1305.1979v3` (SHA-256 `c9e92f05412fe5f282b3e616f5f655977e3e3842f6930c691ba73f09286ef798`, companion note in [DinurSteurer2014](../sources.md#dinursteurer2014)), Section 6.2 Definition 6.5 and the proof of Corollary 1.5 (pp. 28-29), noting two errata in `arXiv:1305.1979v3`: Section 6.2 (p. 29) prints `|V_1| = D |U_1|` omitting the left-degree factor `D_V` (the true bi-regular identity is `D_V |V_1| = D |U_1|`, matching Moshkovitz Claim 4.10 `D_A |A| = D |B|`, and Footnote 8 on p. 28 notes the reversed projection direction `V_1 -> U_1`), and Section 6.1 Proof of Theorem 6.4 (p. 28) prints `(4 eps_1)^{k/2}` where Corollary 1.3 (p. 4) proves `(4 rho)^{k/4}`.
Cited in [HypergraphPartition/Core.lean](../../CslibFrontier/Computability/PCP/Approximation/SetCover/HypergraphPartition/Core.lean) for Lemma 4.9 (`HypergraphPartitionSystem`) and staged for the companion `SetCover` asymptotic and agreement-reduction modules (`HypergraphPartition.lean`, `AgreementGame.lean`, `AgreementSamplers.lean`, `AgreementReduction.lean`) covering Section 4.1-4.2 (Definitions 4.1-4.2 and 4.5-4.6, Lemmas 4.3-4.4 and 4.7, and Claim 4.10).

<a id="moshkovitzraz2008"></a>
## moshkovitzraz2008

Dana Moshkovitz and Ran Raz.
"Two Query PCP with Sub-Constant Error."
*Proceedings of the 49th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2008)*, pp. 314-323, 2008 (BibTeX key `MoshkovitzRaz2008`).
DOI: https://doi.org/10.1109/FOCS.2008.60 . Metadata checked via Crossref API on 2027-01-01 UTC; the paywalled conference PDF was not inspected firsthand and this entry is cited only as the preliminary version of [MoshkovitzRaz2010](#moshkovitzraz2010).

<a id="moshkovitzraz2010"></a>
## moshkovitzraz2010

Dana Moshkovitz and Ran Raz.
"Two-Query PCP with Subconstant Error."
*Journal of the ACM* 57(5), Art. 29, pp. 1-29, 2010 (BibTeX key `MoshkovitzRaz2010`).
DOI: https://doi.org/10.1145/1754399.1754402 ; open-access full preprint ECCC Technical Report `TR08-071` (139 pages, 2008), https://eccc.weizmann.ac.il/report/2008/071/ . Metadata checked via Crossref API on 2027-01-01 UTC; the paywalled *Journal of the ACM* PDF was not inspected firsthand, while the open-access ECCC `TR08-071` PDF (`https://eccc.weizmann.ac.il/report/2008/071/download/`) was downloaded and hash-verified on 2027-01-01 UTC (SHA-256 `d6fb16e61b0ce0efe033e5e6bc9f8bef74d570296e9e5a0214ecc6217add6a8f`).
Included in this bibliography shard for the optimal Set Cover inapproximability tower.

<a id="naorschulmansrinivasan1995"></a>
## naorschulmansrinivasan1995

Moni Naor, Leonard J. Schulman, and Aravind Srinivasan.
"Splitters and Near-Optimal Derandomization."
*Proceedings of the 36th Annual Symposium on Foundations of Computer Science (FOCS 1995)*, pp. 182-191, 1995 (BibTeX key `NaorSchulmanSrinivasan1995`).
DOI: https://doi.org/10.1109/SFCS.1995.492475 . Metadata checked via Crossref API on 2027-01-01 UTC; the paywalled conference PDF was not inspected firsthand, and [HypergraphPartition/Core.lean](../../CslibFrontier/Computability/PCP/Approximation/SetCover/HypergraphPartition/Core.lean) cites it only as historical background for anti-universal sets and derandomized splitters while implementing a self-contained three-stage construction.

<a id="razsafra1997"></a>
## razsafra1997

Ran Raz and Shmuel Safra.
"A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant Error-Probability PCP Characterization of NP."
*Proceedings of the 29th Annual ACM Symposium on Theory of Computing (STOC 1997)*, pp. 475-484, 1997 (BibTeX key `RazSafra1997`).
DOI: https://doi.org/10.1145/258533.258641 . Metadata checked via Crossref API on 2027-01-01 UTC; the paywalled conference PDF was not inspected firsthand and this entry is staged for the subconstant-error low-degree test modules in the optimal Set Cover inapproximability tower.
