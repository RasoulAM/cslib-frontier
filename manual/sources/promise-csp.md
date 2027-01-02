<a id="bartobulinkrokhinoprsal2021"></a>
## bartobulinkrokhinoprsal2021

Libor Barto, Jakub Bulin, Andrei Krokhin, and Jakub Oprsal.
"Algebraic Approach to Promise Constraint Satisfaction."
*Journal of the ACM* 68(4), Article 28, pp. 1-66, July 2021 (bibliography key `BartoBulinKrokhinOprsal2021`). https://doi.org/10.1145/3457606 ; arXiv:1811.00970v3 [cs.CC], 21 June 2019, https://arxiv.org/abs/1811.00970 . Checked directly against arXiv:1811.00970v3 (73 PDF pages, where printed pages 1-73 match PDF pagination): Section 2.1 Definitions 2.2-2.5 and Examples 2.8-2.11 (pp. 8-11), Section 2.2 Definitions 2.14-2.16, 2.19-2.21 and Examples 2.17-2.18 (pp. 11-13), Section 3.1 Definition 3.2, Example 3.3, and Remark 3.11 (pp. 15-18), Section 3.2 `Sigma(A, I)` and Lemma 3.14 (pp. 19-21), Section 4.1 Definition 4.1 and Lemmas 4.3-4.4 (pp. 23-24), Section 4.2 Definition 4.6 and Lemma 4.8(1) (p. 25), and Section 7.2 Example 7.18 (p. 50).
Cited in [Basic.lean](../../CslibFrontier/Logics/PCSP/Basic.lean) (`RelStructure`, `RelHom`, `RelStructure.pow`, `PCSPTemplate`, `IsPromisePolymorphism`, `HomRelaxation`, `oneInThreeVsNAE`, `alternatingThreshold`, `approxColoring`, `approxHypergraphColoring`, `oddCycleVsClique`) and [Minion.lean](../../CslibFrontier/Logics/PCSP/Minion.lean) (`Minion`, `FunctionMinion`, `projMinion`, `polMinion`, `MinionHom`, `BipartiteMinorCondition`, `Minion.Satisfies`, `BipartiteMinorCondition.IsTrivial`, `freeStruct`, `canonicalBMC`, `satisfies_canonicalBMC_freeStruct`, `minionHomEquivRelHomFreeStruct`).

<a id="brakensiekguruswami2021"></a>
## brakensiekguruswami2021

Joshua Brakensiek and Venkatesan Guruswami.
"Promise Constraint Satisfaction: Algebraic Structure and a Symmetric Boolean Dichotomy."
*SIAM Journal on Computing* 50(6), 1663-1700, 2021 (bibliography key `BrakensiekGuruswami2021`). https://doi.org/10.1137/19M128212X ; arXiv:1704.01937v2 [cs.CC], 6 May 2021, https://arxiv.org/abs/1704.01937 . Checked directly against arXiv:1704.01937v2 (39 PDF pages, where printed page `p` corresponds to PDF page `p + 2` after the two unnumbered title and table-of-contents pages): Section 2 Definition 2.1 (PDF p. 10, printed p. 8), Section 2.1 Definitions 2.4-2.6 and the Alternating-Threshold operation `AT_L` (PDF pp. 11-12, printed pp. 9-10), Section 2.3 idempotence and Proposition 2.10 (PDF pp. 12-13, printed pp. 10-11), and Section 6.2 Definition 6.4, Theorem 6.5, Claim 6.6, and Lemma 6.7 (PDF pp. 30-32, printed pp. 28-30).
Cited in [Basic.lean](../../CslibFrontier/Logics/PCSP/Basic.lean) (`PCSPTemplate.ofSubset`, `IsFolded`, `IsIdempotent`, `foldedIdempotentTemplate`, `alternatingThreshold`) and [Minion.lean](../../CslibFrontier/Logics/PCSP/Minion.lean) (`IsMinorClosed`, `IsFinitizableAt`, `IsFinitizable`, `ContainsId`, `isFinitizable_polFamily`, `exists_single_rel_polFamily_eq`, `exists_finite_template_polFamily_iff`).
