<a id="fennerfortnowkurtz1994"></a>
## fennerfortnowkurtz1994

Stephen A. Fenner, Lance J. Fortnow and Stuart A. Kurtz.
"Gap-Definable Counting Classes."
*Journal of Computer and System Sciences* 48(1), 116–148, 1994 (bibliography key `FennerFortnowKurtz1994`). https://doi.org/10.1016/S0022-0000(05)80024-8 . In the [July 12, 1992 author manuscript](https://lance.fortnow.com/papers/files/gaps.pdf), Definition 2.1 (p. 6) requires one nondeterministic polynomial-time machine with all paths halting in acceptance or rejection.
Definition 2.4 (p. 7) requires a polynomial bound on the number of accepting paths on every input and a polynomial-time predicate of the input and that count.
Definition 5.1 (p. 16) requires an exact characteristic gap, and Corollary 5.10 (p. 20) states `Few ⊆ SPP`.
These are manuscript, not journal, page numbers.
[Few.lean](../../CslibFrontier/Computability/Complexity/Classes/Few.lean) uses verifier counts with their native machine characterizations and an alternating-binomial proof of the exact-count indicator.
[GapL.lean](../../CslibFrontier/Computability/Complexity/Classes/LogSpace/GapL.lean) cites the counting framework adapted to logspace (`GapL` and `C=L`).
