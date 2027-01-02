## Arora-Barak on oracle machines and counting

In the [January 2007 web draft](../sources.md#arorabarak07), Definition 3.6 (§3.5, printed p. 70, PDF p. 86) defines oracle Turing machines and their unit-time membership-query step.
Definition 9.2 (§9.1, printed p. 172, PDF p. 188) defines `#P` by counting fixed-length witnesses accepted by a polynomial-time predicate.
Remark 9.3 on the same page gives the nondeterministic accepting-path formulation.
[NativeReplay.lean](../../CslibFrontier/Computability/Complexity/Classes/SharpP/Oracle/NativeReplay.lean) uses these passages as background for a library-specific bridge, without attributing its exact native model or uniform resource certificate to the book.

<a id="fennerfortnowkurtz1994"></a>
## fennerfortnowkurtz1994

Stephen A. Fenner, Lance J. Fortnow and Stuart A. Kurtz.
"Gap-Definable Counting Classes."
*Journal of Computer and System Sciences* 48(1), 116–148, 1994 (bibliography key `FennerFortnowKurtz1994`). https://doi.org/10.1016/S0022-0000(05)80024-8 . In the [July 12, 1992 author manuscript](https://lance.fortnow.com/papers/files/gaps.pdf), Definition 2.1 (p. 6) requires one nondeterministic polynomial-time machine with all paths halting in acceptance or rejection.
Definition 2.4 (p. 7) requires a polynomial bound on the number of accepting paths on every input and a polynomial-time predicate of the input and that count.
Definition 5.1 (p. 16) requires an exact characteristic gap, and Corollary 5.10 (p. 20) states `Few ⊆ SPP`.
Definition 5.13 (p. 20) requires an input-dependent target whose range excludes zero.
The discussion on p. 21 allows both the signed integer target and the gap to use the same oracle, first discussing an `LWPP` oracle and then explicitly allowing an arbitrary oracle `X` and target in `FP^X`.
These are manuscript, not journal, page numbers.
[Few.lean](../../CslibFrontier/Computability/Complexity/Classes/Few.lean) uses verifier counts with their native machine characterizations and an alternating-binomial proof of the exact-count indicator.
[GapL.lean](../../CslibFrontier/Computability/Complexity/Classes/LogSpace/GapL.lean) cites the counting framework adapted to logspace (`GapL` and `C=L`).
[WPP/Oracle.lean](../../CslibFrontier/Computability/Complexity/Classes/WPP/Oracle.lean) follows that target convention using verifier-based `GapPWithOracle` and strict polynomial-time oracle computation on encoded inputs, without claiming native oracle-machine equivalence.
Definition 2.4 of [Hemaspaandra et al.](../sources.md#hemaspaandraetal2018) (MFCS 2018, p. 51:3) confirms the signed nonzero target convention for ordinary `WPP`.
Complement closure in the verifier model is proved directly, not attributed to either passage.

[Hemaspaandra et al.](../sources.md#hemaspaandraetal2018), full version [arXiv:1711.01250v2](https://arxiv.org/pdf/1711.01250v2), Definition 2.5 (p. 4), restricts the ordinary `LWPP` target to unary input length: members have gap `f(0^{|x|})` and nonmembers gap zero.
In the proof of Theorem 5.6 (p. 14), both the gap machine and the deterministic target machine use the same oracle, and the target machine runs on the unary input length.
[LWPP/Oracle.lean](../../CslibFrontier/Computability/Complexity/Classes/LWPP/Oracle.lean) uses that target convention for encoded verifiers and proves reduction closure directly; it does not formalize the oracle separation.

<a id="spakowskithakurtripathi2005"></a>
## spakowskithakurtripathi2005

Holger Spakowski, Mayur Thakur and Rahul Tripathi.
"Quantum and Classical Complexity Classes: Separations, Collapses, and Closure Properties."
*Information and Computation* 200(1), 1–34, 2005 (bibliography key `SpakowskiThakurTripathi2005`).
The [October 2004 revision of Rochester TR 801](https://hdl.handle.net/1802/518) (SHA-256 `a1b1e33dab2050a297c628467589fbf6681a788f2bbc071c778ca7c04105a01d`) uses a word-dependent FP target with range excluding zero for `WPP` (Definition 2.2(7), p. 5).
Definition 5.2 (p. 22) requires at most one accepting path with the specified oracle `B`, not with every oracle.
Definition 5.3 takes the union over the allowed oracles.
Theorem 5.6(b) (p. 24) puts `UP^WPP` in `coC=P`.
These are report pages, not journal pages.
[WPP/NonzeroGap.lean](../../CslibFrontier/Computability/Complexity/Classes/WPP/NonzeroGap.lean) proves the fixed-oracle containment for encoded verifiers.
[CeqP/Oracle.lean](../../CslibFrontier/Computability/Complexity/Classes/CeqP/Oracle.lean) separately proves the `NP` containment for oracles in `C=P ∩ coC=P` by squaring the query-local reply factors.
This direct result is not attributed to Theorem 5.6(b), and `WPP ⊆ C=P ∩ coC=P` supplies the oracle premise for the sourced UP specialization.
This is not closure of `WPP` under adaptive reductions.
Theorem 5.9 (pp. 25–27) gives a relativized obstruction to such closure.
