<a id="goosharmsriazanovsofronovasokolovyuan2026"></a>
## goosharmsriazanovsofronovasokolovyuan2026

Mika Göös, Nathaniel Harms, Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan.
*Pseudodeterministic Communication Complexity*, [arXiv:2511.04794v2](https://arxiv.org/abs/2511.04794v2) (bibliography key `GoosHarmsRiazanovSofronovaSokolovYuan2026`).
Section 1, printed p. 1, defines Gap Majority and gives the single-query bounded-error algorithm that samples a uniformly random coordinate.
Section 2, printed p. 5, before §2.1 and Theorem 5, gives the linear lower bound for all total completions in ordinary decision trees by restricting to OR at a maximum-weight false input.
[GapMajority.lean](../../CslibFrontier/Computability/QueryComplexity/Randomized/GapMajority.lean) proves the one-query promise bound `promiseRandomizedComplexity_gapMajority_le_one` and the finite `⌊n / 3⌋ + 1 ≤ 3 R₁/₃(f)` lower bound for every total completion at every positive length, using Nisan's bound at the maximum-weight false input.
This does not cover the separate proof of Theorem 5 or any parity decision-tree or communication result.
