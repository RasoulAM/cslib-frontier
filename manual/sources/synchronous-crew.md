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

<a id="mackenzie1995"></a>
## mackenzie1995

Philip D. MacKenzie.
"Lower Bounds for Randomized Exclusive Write PRAMs."
Sandia National Laboratories, 2 May 1995 (bibliography key `MacKenzie1995`).
[Theorem 8.1, p. 20](https://www.osti.gov/servlets/purl/80391#page=21) gives a randomized CREW lower bound in terms of block sensitivity for success strictly above $(1+η)/2$.
[Random.lean](../../CslibFrontier/Computability/PRAM/Synchronous/Random.lean) uses a direct average over deterministic truth tables correct on the base input.
For OR with failure probability at most one third per input this gives $n+1 ≤ 2 C(T)$, with $C$ as [below](#parberryyan1990).

<a id="parberryyan1990"></a>
## parberryyan1990

Ian Parberry and Pei Yuan Yan.
"Improved Upper and Lower Time Bounds for Parallel Random Access Machines without Simultaneous Writes."
Author manuscript, 31 January 1990 (bibliography key `ParberryYan1990`).
[Section 4, especially Lemma 4.5](https://ianparberry.com/pubs/cook-dwork.pdf#page=15) counts changes under single-bit flips on predictable machines.
[Sensitivity.lean](../../CslibFrontier/Computability/PRAM/Synchronous/Sensitivity.lean) follows pairs of disjoint block flips on arbitrary synchronous CREW machines.
It records the writer and its state and counts the diagonal pairs separately.
The resulting bound on block sensitivity is $C(0)=1$, $C(1)=2$ and $C(t+2)=7·4^t$.
