<a id="jerrum1995"></a>
## jerrum1995

Mark Jerrum.
"A Very Simple Algorithm for Estimating the Number of k-Colorings of a Low-Degree Graph."
*Random Structures & Algorithms* 7(2), 157--165, 1995 (bibliography key `Jerrum1995`). https://doi.org/10.1002/rsa.3240070205 . Bibliographic metadata verified via Crossref; the paywalled publisher PDF was not inspected firsthand, so internal page and theorem locators in the 1995 article are not cited directly and the coloring FPRAS formalization follows the verified presentation in Levin and Peres (`LevinPeres2017`, Section 14.4.2, Theorem 14.14 and Lemma 14.16).

<a id="jerrumsinclair1989"></a>
## jerrumsinclair1989

Mark Jerrum and Alistair Sinclair.
"Approximating the Permanent."
*SIAM Journal on Computing* 18(6), 1149--1178, 1989 (bibliography key `JerrumSinclair1989`). https://doi.org/10.1137/0218077 ; author copy of the published journal scan at https://people.eecs.berkeley.edu/~sinclair/perm.pdf (30 pages, SHA-256 `607ee31f4dbea8dd7cc3f59ca27915252334671268c6b4251069a23cd8ada3e9`).
Verified locators in the published journal scan: Section 4 (pp. 1162--1166), covering the monomer-dimer partition function Eq. (9) (p. 1162), Theorem 4.1 (p. 1163), the monomer-dimer Markov chain transitions of Types 0, 1, and 2 (pp. 1163--1164), Theorem 4.2 establishing conductance at least `1 / (8 |E| C_max^2)` via Eqs. (10)--(13) (pp. 1164--1166), Corollary 4.3 (f.p. almost `W`-generator, p. 1166), Corollary 4.4 (unary-weighted monomer-dimer FPRAS, p. 1166), Corollary 4.5 (unweighted matching-count FPRAS, p. 1166), and Section 5 Theorem 5.1 (log-concavity of matching counts, p. 1167).

<a id="jerrumsinclair1996"></a>
## jerrumsinclair1996

Mark Jerrum and Alistair Sinclair.
"The Markov Chain Monte Carlo Method: An Approach to Approximate Counting and Integration."
In *Approximation Algorithms for NP-hard Problems*, Dorit S. Hochbaum ed., PWS Publishing, pp. 482--520, 1996 (bibliography key `JerrumSinclair1996`).
Author copy at https://people.eecs.berkeley.edu/~sinclair/mcmc.pdf (39 pages, SHA-256 `359ed0ebb2b9725862f1cdd400237682f3d07bcfd11c2c1c6f8d2a7a4eb8387c`).
Surveys canonical-path conductance bounds, rejection filtering, and self-reducibility for approximate counting via rapidly mixing Markov chains.

<a id="jerrumsinclairvigoda2004"></a>
## jerrumsinclairvigoda2004

Mark Jerrum, Alistair Sinclair, and Eric Vigoda.
"A Polynomial-Time Approximation Algorithm for the Permanent of a Matrix with Nonnegative Entries."
*Journal of the ACM* 51(4), 671--697, 2004 (bibliography key `JerrumSinclairVigoda2004`). https://doi.org/10.1145/1008731.1008738 (conference version: STOC 2001, pp. 712--721; author copy https://people.eecs.berkeley.edu/~sinclair/perm2.pdf , 10 pages, SHA-256 `86c8b21170e89da3eccead880f5ea2fb44c9853b7b39660d9c4c9ebdd088e9a3`).
Full-proof open-access preprint: ECCC Technical Report `TR00-079` (dated 19 July 2000, published 21 September 2000, 22 pages, https://eccc.weizmann.ac.il/report/2000/079/ , download SHA-256 `da63ce7399ffd5e2ace4c068bee247f9d487f09c949f97b1afba83c61a2f6028`).
The paywalled JACM 2004 PDF was not opened; all theorem, lemma, corollary, figure, and equation locators follow ECCC `TR00-079`.
Theorem, lemma, corollary, and equation numbers (and Figures 1--2) match the STOC 2001 author copy one-to-one, whereas figures after Figure 2 are shifted by +1 in STOC 2001 (`Figure 3` transitions from a matching `M`, `Figure 4` annealing algorithm, `Figure 5` cycle unwinding, `Figure 6` canonical-path encoding, `Figure 7` nonnegative entries).
Verified `TR00-079` locators: Section 1 Theorem 1 (p. 2, FPRAS for the nonnegative permanent); Section 2.2 Figure 1 and Lemma 2 (pp. 4--5, rejection-filter total-variation bound `2 * delta_hat / pi(M) + exp(-(pi(M) - delta_hat) * T)`); Section 2.2 Theorem 3 (p. 6, lazy conductance mixing bound); Section 3 (pp. 6--12, state space `M union bigcup M(u, v)`, Metropolis transitions on p. 8, ideal weights Eq. (1) and factor-2 invariant Eq. (2) on p. 8, Theorem 4 mixing bound on p. 9, ratio identity Eq. (3) on p. 10, factor-6/5 refinement Eq. (5) and Figure 3 annealing algorithm on p. 11); Section 4 (pp. 12--18, Type A and Type B canonical paths, congestion Eq. (6) and Lemma 5 `rho <= 16 m` on p. 13, Lemma 6 and Corollary 7 on pp. 13--14, encoding `eta_t` and Footnote 5 disambiguation on pp. 15--16, Eq. (7) weight inequality on pp. 15--17, Corollary 8 conductance lower bound on pp. 17--18, proof of Theorem 4 on p. 18); Section 5 Figure 6 (pp. 18--19, arbitrary nonnegative weights).
`CslibFrontier/Probability/MarkovChain/Perturbation.lean` formalizes a sharpened form (`delta / p0 + exp(-(p0 - delta) * T)`, improving the printed factor `2` via `Cslib.Probability.PMF.dist_filter_le`) of the abstract rejection-filter total-variation bound of `TR00-079` Section 2.2 Lemma 2 (p. 5) alongside kernel-perturbation drift, slowed Markov chains, and dyadic rational coin approximation.

<a id="sinclair1992"></a>
## sinclair1992

Alistair Sinclair.
"Improved Bounds for Mixing Rates of Markov Chains and Multicommodity Flow."
*Combinatorics, Probability and Computing* 1(4), 351--370, 1992 (bibliography key `Sinclair1992`). https://doi.org/10.1017/S0963548300000390 . Bibliographic metadata verified via Crossref; the paywalled publisher PDF was not inspected firsthand, so internal page and theorem locators are not cited directly.
