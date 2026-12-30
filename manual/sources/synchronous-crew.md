<a id="cookdworkreischuk1986"></a>
## cookdworkreischuk1986

Stephen A. Cook, Cynthia Dwork and Rüdiger Reischuk.
"Upper and Lower Time Bounds for Parallel Random Access Machines without Simultaneous Writes."
*SIAM Journal on Computing* 15(1), 87–97, 1986 (bibliography key `CookDworkReischuk1986`). https://doi.org/10.1137/0215006 . Credit for the conditional-write OR algorithm follows [Kutyłowski](#kutylowski1992), Algorithm 2.1.

<a id="dietzfelbingerkutylowskireischuk1994"></a>
## dietzfelbingerkutylowskireischuk1994

Martin Dietzfelbinger, Mirosław Kutyłowski and Rüdiger Reischuk.
"Exact Lower Time Bounds for Computing Boolean Functions on CREW PRAMs."
*Journal of Computer and System Sciences* 48(2), 231–254, 1994 (bibliography key `DietzfelbingerKutylowskiReischuk1994`). https://doi.org/10.1016/S0022-0000(05)80003-0 . [Basic.lean](../../CslibFrontier/Computability/PRAM/Synchronous/Basic.lean) gives the one-read step of Definition 2.12 with zero-based addresses and optional writes.
[Degree.lean](../../CslibFrontier/Computability/PRAM/Synchronous/Degree.lean) proves the Fibonacci degree bound of Theorem 3.1 via the recurrence of Lemma 3.2.
[Random.lean](../../CslibFrontier/Computability/PRAM/Synchronous/Random.lean) groups tapes by truth table as in Lemmas 6.2 and 6.4.
It follows the argument of Theorem 6.6(a) using the library’s range-sensitive Nisan–Szegedy inequality.
Failure probability at most one third on every input gives $n ≤ 4 F_{2T+1}^2$ for OR.
[Coins.lean](../../CslibFrontier/Computability/PRAM/Synchronous/Coins.lean) samples independent local transitions in advance, as in the proof of Lemma 6.2.
It proves independence from earlier rounds for a fixed draw.
Legality almost surely and measurability of the output are hypotheses on the execution.

<a id="kutylowski1992"></a>
## kutylowski1992

Mirosław Kutyłowski.
"Complexity of Boolean Functions on PRAMs – Lower Bound Techniques."
In *Data Structures and Efficient Algorithms*, LNCS 594, 309–329, Springer, 1992 (bibliography key `Kutylowski1992`). https://doi.org/10.1007/3-540-55488-2_34 . [Or.lean](../../CslibFrontier/Computability/PRAM/Synchronous/Or.lean) realizes the group sizes of [Algorithm 2.1](https://cs.pwr.edu.pl/kutylowski/articles/berlin.pdf#page=2) with adjacent intervals.
The [advantage bound in Section 4.2](https://cs.pwr.edu.pl/kutylowski/articles/berlin.pdf#page=10) is `RandomExecution.advantage_le`.
The survey uses success probability at least $1/2 + δ$ and calls block sensitivity block-critical complexity.
