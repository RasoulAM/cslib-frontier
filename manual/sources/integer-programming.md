<a id="dadush2012thesis"></a>
## dadush2012thesis

Daniel Nicolas Dadush.
*Integer Programming, Lattice Algorithms, and Deterministic Volume Estimation.*
Ph.D. dissertation, Georgia Institute of Technology, August 2012 (bibliography key `Dadush2012Thesis`).
Open-access dissertation PDF at https://homepages.cwi.nl/~dadush/papers/dadush-thesis.pdf . Checked firsthand on 2027-01-01 UTC (SHA-256 `175e4ee73586698feb93f2997564e08b3bce6110b9b32ab9a7671837d157f34f`): Section 1.1.4 (p. 6, fixed-dimension integer programming overview), Section 2.5.3 Theorem 2.5.10 (p. 48, `Algorithm GLS-Round` for ellipsoid rounding; flatness is in Chapter VI), Chapter 7 Section 7.1 (pp. 221-223, historical comparison of Lenstra 1983 and Kannan 1987 runtime bounds), and Section 7.2 Lemma 7.2.1 (p. 224).
Used as a firsthand primary reference alongside `Regev2004IP` and `ReisRothvoss2023` for the `Algorithms/IntegerProgramming/` pillar, starting with LP optimization and exact rational vertex finding in [LPOptimization.lean](../../CslibFrontier/Algorithms/IntegerProgramming/LPOptimization.lean).

<a id="lenstra1983"></a>
## lenstra1983

Hendrik W. Lenstra Jr. "Integer Programming with a Fixed Number of Variables."
*Mathematics of Operations Research* 8(4), 538-548, 1983, https://doi.org/10.1287/moor.8.4.538 (bibliography key `Lenstra1983`).
Bibliographic metadata was verified via the Crossref API; the paywalled journal PDF was not directly inspected, so no internal theorem numbers from the journal text are claimed.
Cited as the historical origin of polynomial-time fixed-dimension integer programming via polytope rounding and lattice hyperplane branching; verified algorithmic details and locators are drawn from open-access primary sources (`Regev2004IP`, `Dadush2012Thesis`, and `ReisRothvoss2023`).

<a id="regev2004ip"></a>
## regev2004ip

Oded Regev (scribe: Ishay Haviv).
"Lattices in Computer Science, Lecture 5: Integer Programming."
Lecture notes, Tel Aviv University, Fall 2004 (bibliography key `Regev2004IP`).
Open-access 3-page lecture notes PDF at https://cims.nyu.edu/~regev/teaching/lattices_fall_2004/ln/integer_programming.pdf . Checked firsthand on 2027-01-01 UTC (SHA-256 `e4df923d6e1bc675433e56d99974b7134219673cc9e047cdec565565f83f6129`): Section 1 (p. 1: Remark 1 on polynomial-time LP, Remark 2 on equivalent IP forms, and Claim 1 on NP-completeness of IP from SAT) and Section 2 (pp. 2-3: Theorem 2 on John's theorem and LLL hyperplane branching for Lenstra's fixed-dimension algorithm).
Used as a firsthand primary reference for the `Algorithms/IntegerProgramming/` pillar, beginning with polynomial-time LP optimization and exact rational vertex finding in [LPOptimization.lean](../../CslibFrontier/Algorithms/IntegerProgramming/LPOptimization.lean).
