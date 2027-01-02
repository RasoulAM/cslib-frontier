<a id="barrettlindenmassarpironiopopescuroberts2005"></a>
## barrettlindenmassarpironiopopescuroberts2005

Jonathan Barrett, Noah Linden, Serge Massar, Stefano Pironio, Sandu Popescu, and David Roberts.
"Nonlocal correlations as an information-theoretic resource."
*Physical Review A* 71(2), 022101, 2005 (BibTeX key `BarrettLindenMassarPironioPopescuRoberts2005`).
DOI: https://doi.org/10.1103/PhysRevA.71.022101 ; open-access preprint `arXiv:quant-ph/0404097v1` (12 pages), https://arxiv.org/abs/quant-ph/0404097 , https://arxiv.org/pdf/quant-ph/0404097v1.pdf . Checked firsthand on 2026-12-30 UTC against `arXiv:quant-ph/0404097v1` (SHA-256 `165f62a88539dd794b73244e138a59477dcf5598889f33b415bf628650ec12e`): Section I (p. 2, Popescu-Rohrlich box achieving CHSH value 1), Section II.A equations (1)-(4) (p. 2, bipartite non-signaling polytope), and Section III (pp. 7-8, multipartite non-signaling conditions).
Referenced for the multipartite non-signaling strategy hierarchy in `CslibFrontier/Computability/PCP/KPlayerGame/`.

<a id="bavarianvidickyuen2015"></a>
## bavarianvidickyuen2015

Mohammad Bavarian, Thomas Vidick, and Henry Yuen.
"Anchoring Games for Parallel Repetition."
Preprint `arXiv:1509.07466v1` (37 pages, dated 24 September 2015; BibTeX key `BavarianVidickYuen2015`), https://arxiv.org/pdf/1509.07466v1.pdf . Checked firsthand on 2026-12-30 UTC against `arXiv:1509.07466v1` (SHA-256 `21ec75d2f8f67512985b9be01a8bd043e4fbee6e36c8795786c0efcd722b52a7`): Section 3.3 (pp. 12-13, multiplayer games, repeated games, Definition 9 for multiplayer anchored games, and Proposition 10 giving `val(G_perp) = 1 - (1 - alpha)^k (1 - val(G))` and `val*(G_perp) = 1 - (1 - alpha)^k (1 - val*(G))`) and Section 4 Theorem 11 (p. 14).
The revised version `arXiv:1509.07466v2` (SHA-256 `00fa6fc9f7d19f93c3052b09cfa3b5ac0bc2bff4994d92cafb6ed80a02d6c559`, published in *SIAM Journal on Computing* 51(2), 2022, BibTeX key `BavarianVidickYuen2022`) notes in Section 1.1 (p. 5) that multiplayer classical anchoring was omitted because it was subsumed by Dinur, Harsha, Venkat, and Yuen.
Cited in [Basic.lean](../../CslibFrontier/Computability/PCP/KPlayerGame/Basic.lean) for `KPlayerGame.anchored` and `KPlayerGame.value_anchored`.

<a id="buhrmanfehrschaffner2014"></a>
## buhrmanfehrschaffner2014

Harry Buhrman, Serge Fehr, and Christian Schaffner.
"On the Parallel Repetition of Multi-Player Games: The No-Signaling Case."
*9th Conference on the Theory of Quantum Computation, Communication and Cryptography (TQC 2014)*, LIPIcs, pp. 24-35, 2014 (BibTeX key `BuhrmanFehrSchaffner2014`).
DOI: https://doi.org/10.4230/LIPIcs.TQC.2014.24 ; open-access preprint `arXiv:1312.7455v2` (12 pages, dated 18 June 2014), https://arxiv.org/abs/1312.7455 , https://arxiv.org/pdf/1312.7455v2.pdf . Checked firsthand on 2026-12-30 UTC against `arXiv:1312.7455v2` (SHA-256 `97185be5dc4958f45060b7f04949cb57e1c98bd9126e0bde7c8331395956d875`): Section 2.4 Definitions 6-12 (pp. 5-6, `m`-player nonlocal games, classical/local mixed strategies, quantum strategies, non-signaling strategies, and `epsilon`-almost non-signaling strategies), Section 3.1 Definition 13 (p. 6, `t`-out-of-`n` parallel repetition `G^{t/n}`), and Section 3.2 Definition 14 and Theorems 15-16 (p. 7, complete-support non-signaling concentration).
Cited in [Basic.lean](../../CslibFrontier/Computability/PCP/KPlayerGame/Basic.lean) for `KPlayerGame`, `winProb_mixed_le_value`, and `HasCompleteSupport`.

<a id="dinurharshavenkatyuen2017"></a>
## dinurharshavenkatyuen2017

Irit Dinur, Prahladh Harsha, Rakesh Venkat, and Henry Yuen.
"Multiplayer Parallel Repetition for Expander Games."
*8th Innovations in Theoretical Computer Science Conference (ITCS 2017)*, LIPIcs 67, pp. 37:1-37:16, 2017 (BibTeX key `DinurHarshaVenkatYuen2017`).
DOI: https://doi.org/10.4230/LIPIcs.ITCS.2017.37 ; open-access preprint `arXiv:1610.08349v2` (18 pages, dated 26 June 2017), https://arxiv.org/abs/1610.08349 , https://arxiv.org/pdf/1610.08349v2.pdf . Checked firsthand on 2026-12-30 UTC against `arXiv:1610.08349v2` (SHA-256 `cfb1c4507adb0dc763ce21b1102f6d6771cb5f2ee941ee2eb9b4da8232e33e36`): Section 1.2 Definitions 2, 4, and 5, Theorem 6, Corollary 7, and the three-player GHZ game example (pp. 5-8, uniform on `{(1,0,0), (0,1,0), (0,0,1), (1,1,1)}` with winning condition `x and y and z = a xor b xor c` and `val(GHZ) = 3/4`), Section 2.2 Proposition 10 (p. 10), Section 2.3 Claim 11 and Lemma 12 (pp. 11-12), Section 2.4 Lemma 13 (pp. 12-13), Section 2.5 proof of Theorem 6 (pp. 13-14), and Appendix A.1-A.3 Definition 14, Lemma 15, Theorem 16, and Claim 17 (pp. 15-18).
Three source errata were noted during inspection of `arXiv:1610.08349v2`: equation (1) on p. 6 omits the `1/2` factor of the normalized Laplacian Dirichlet form; Appendix A.2 Lemma 15 on p. 16 (proof on pp. 17-18) contains a printed typo `8k / alpha^k` (corrected later on the same page to `alpha^k / 8k`) and omits the `1/k` coordinate-selection factor and the failure of `4k(l + 1)(1 - alpha)^l <= 8k` for small `alpha` and large `l`; and Appendix A.3 on p. 18 claims `lambda(H) >= rho_min` without scaling by graph diameter or support size, which fails on uniform path graphs.
Cited in [Bridges.lean](../../CslibFrontier/Computability/PCP/KPlayerGame/Bridges.lean) for `ghzGame` and `value_ghzGame`.

<a id="hazlaholensteinrao2016"></a>
## hazlaholensteinrao2016

Jan Hazla, Thomas Holenstein, and Anup Rao.
"Forbidden Subgraph Bounds for Parallel Repetition and the Density Hales-Jewett Theorem."
Preprint `arXiv:1604.05757v1` (58 pages, dated 19 April 2016; BibTeX key `HazlaHolensteinRao2016`), https://arxiv.org/abs/1604.05757 , https://arxiv.org/pdf/1604.05757v1.pdf . Checked firsthand on 2026-12-30 UTC against `arXiv:1604.05757v1` (SHA-256 `1b53f46bf8292972c40fe8266112e2df2a0734eeaff0a0a5ce07ada94ab8eaef`): Sections 1.3-1.4 Theorems 1.5 and 1.7-1.9 (pp. 3-5, equivalence between question-set-only forbidden-subgraph parallel repetition bounds for `k >= 3` and the Density Hales-Jewett theorem).
Referenced as background in the `KPlayerGame` parallel-repetition development.

<a id="holmgrenyang2019"></a>
## holmgrenyang2019

Justin Holmgren and Lisa Yang.
"The Parallel Repetition of Non-Signaling Games: Counterexamples and a Dichotomy."
*Proceedings of the 51st Annual ACM SIGACT Symposium on Theory of Computing (STOC 2019)*, pp. 185-192, 2019 (BibTeX key `HolmgrenYang2019`).
DOI: https://doi.org/10.1145/3313276.3316367 ; full version ECCC Technical Report `TR18-121` ("Characterizing Parallel Repetition of Non-Signaling Games: Counterexamples and a Dichotomy Theorem", 25 pages, 2018), https://eccc.weizmann.ac.il/report/2018/121/ . Checked firsthand on 2026-12-31 UTC against ECCC `TR18-121` (SHA-256 `799e3b29bac336e215c7ea085bd184823f9932810dbf810e0972b6955e5ce575`): Section 1.2.1 (pp. 4-6, explicit 3-player pointwise domination in finite `[0, 1]`-payoff games implying `v_ns >= (1/3) v_hr-ns`), Section 2.2 Definitions 2.1-2.6 (pp. 8-9, full no-signaling on all queries), Section 3 Definitions 3.1-3.3 and Propositions 3.5-3.6 (pp. 9-10, honest-referee on supported queries and sub-no-signaling with subprobabilities and coalition majorants), Section 4 Proposition 4.1 and Definition 4.2 (pp. 10-11, `k`-player anti-correlation game uniformly omitting one player with `[k - 1]` answers, strict separation for `k >= 3`, and upper bound `v_ns <= 2 / k`), Section 6 Theorem 4 (p. 20, one `k`-player game per `k >= 3` before quantifying over `n >= 1` with exact `(2/3)^floor(k/3)` value), Section 6.1 Proposition 6.1 and Construction 6.2 (starting on printed p. 20 with proof continuing on p. 21, exact `2/3` for `n >= 1` via one shared random tag across rounds and fresh draws within each round including off-support inputs), and Section 6.2 Definition 6.3, Proposition 6.4, and Proof of Theorem 4 (pp. 21-23, distributed repetition).
Cited in [Bridges.lean](../../CslibFrontier/Computability/PCP/KPlayerGame/Bridges.lean) for `antiCorrelationGame` and `value_antiCorrelationGame`, in [NoSignaling.lean](../../CslibFrontier/Computability/PCP/KPlayerGame/NoSignaling.lean) for Section 3 definitions and Propositions 3.5-3.6, and in [NoSignalingCounterexample.lean](../../CslibFrontier/Computability/PCP/KPlayerGame/NoSignalingCounterexample.lean) for Section 1.2.1, Proposition 4.1, Proposition 6.1 / Construction 6.2, Section 6.2 Definition 6.3 / Proposition 6.4, and Theorem 4.

<a id="mittal2026"></a>
## mittal2026

Kunal Mittal.
"Exponential Parallel Repetition for All Multiplayer Games: An Exposition."
*Electronic Colloquium on Computational Complexity (ECCC)*, Technical Report `TR26-372`, 17 pages, 2026 (BibTeX key `Mittal2026`), https://eccc.weizmann.ac.il/report/2026/372/ . This is an unrefereed ECCC preprint exposing a proof by Gemini (2026).
Checked firsthand on 2026-12-30 UTC against ECCC `TR26-372` (SHA-256 `14e85078610157c33d9a3c4d10ecf156a7816287f2d5ea28a58220aa173edef1`): Section 1 Theorem 1.1 (p. 2), Sections 2.1-2.2 Definition 2.1 and Theorem 2.2 (pp. 3-4), Section 3.1 Definition 3.1, Lemma 3.2, and Proposition 3.3 (pp. 4-5), Section 3.2 Definition 3.4 and Lemma 3.5 (pp. 5-6), Section 3.3 Lemma 3.6, Definition 3.7, and Lemma 3.8 (pp. 6-8), and Appendix A Definition A.1 and Proposition A.2 (pp. 12-13, 3-player anti-correlation game and 3-step refutation).
Cited in [Bridges.lean](../../CslibFrontier/Computability/PCP/KPlayerGame/Bridges.lean) alongside `HolmgrenYang2019` for the 3-player anti-correlation game benchmark.

<a id="rao2011"></a>
## rao2011

Anup Rao.
"Parallel Repetition in Projection Games and a Concentration Bound."
*SIAM Journal on Computing* 40(6), 1871-1891, 2011 (BibTeX key `Rao2011`).
DOI: https://doi.org/10.1137/080734042 ; preliminary version in STOC 2008 and ECCC Technical Report `TR08-013` (22 pages, 16 January 2008), https://eccc.weizmann.ac.il/report/2008/013/ . Checked firsthand on 2026-12-30 UTC against ECCC `TR08-013` (SHA-256 `0add723cbb1f235725154f30640eba5a32735379b980712e465c914f31e3db1d`): Section 1 (p. 1, threshold concentration bound) and Section 1.4 Theorem 1.4 (p. 3, two-player projection parallel repetition).
Referenced as background for parallel repetition concentration in the `KPlayerGame` development.

<a id="verbitsky1996"></a>
## verbitsky1996

Oleg Verbitsky.
"Towards the Parallel Repetition Conjecture."
*Theoretical Computer Science* 157(2), 277-282, 1996 (BibTeX key `Verbitsky1996`).
DOI: https://doi.org/10.1016/0304-3975(95)00165-4 . Metadata only; the paywalled journal article was not inspected firsthand and is cited only as historical background for multiplayer parallel repetition via the Density Hales-Jewett theorem.
