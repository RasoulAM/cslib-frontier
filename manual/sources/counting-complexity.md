<a id="greenkoblerreganschwenticktoran1995"></a>
## greenkoblerreganschwenticktoran1995

Frederic Green, Johannes Köbler, Kenneth W. Regan, Thomas Schwentick, and Jacobo Torán, *The Power of the Middle Bit of a #P Function*, Journal of Computer and System Sciences 50(3), 456–467, 1995, [DOI](https://doi.org/10.1006/jcss.1995.1036) (bibliography key `GreenKoblerReganSchwentickToran1995`).
Locators use the [author-hosted manuscript](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.190/Mitarbeiter/toran/midbit.pdf) (27 pages, printed and PDF page numbers agree; SHA-256 `49fd195df932142c984fb7fd82295709540a36ce983a22a076c4b9f47065c158`).
Section 2, p. 5, fixes efficiently framed binary strings and counts accepting computations of a polynomial-time nondeterministic Turing machine; Lean uses its standard `SharpP` verifier model (`mem_SharpP_iff_exists_machine`) and `encProd enc encUnary` for pairs.
Section 4, Definition 4.1, pp. 9–10, puts both uniform witnesses before `∀ x m > 0`; `f` is in `#P`, `u` is in `FP`, and the block above the `m` high zero slots has no value constraint.
Lean implements the arithmetic definition: the block below the `m` low zero slots is bounded by `2 ^ u`, the numeral may have implicit leading zeroes, and no separate upper-block width or symmetry constraint is required.
The BPP half of Proposition 4.2, p. 10, uses majority amplification uniform in unary `m`, then adds `2 ^ (p(n,m) − (m+1))` to the count of accepting draws so that the decision bit is a carry.
Section 4, Proposition 4.7, pp. 13–14, concerns lowness; its proof derives `PH ⊆ AmpMP` on p. 14 using relativized BPP, lowness of parity for AmpMP, and `PH ⊆ BPP^ParityP`.
[AmpMP.lean](../../CslibFrontier/Computability/Complexity/Classes/AmpMP.lean) defines the class and proves this containment using Toda's arbitrary-error parity representation on the unary-padded input and Toda's counting test.
The carry is read from the residue of the shifted count `F + d`, where `d = 2 ^ (R − (m+2))` and `R` is the padded draw width.
The error bound `2 ^ (−(m+2))` leaves strict room below the zero block at the nonmember equality boundary.

<a id="yato2003masterthesis"></a>
## yato2003masterthesis

Takayuki Yato, *Complexity and Completeness of Finding Another Solution and Its Application to Puzzles*, master's thesis, The University of Tokyo, January 2003 ([PDF](https://www.cs.umd.edu/users/gasarch/BLOGPAPERS/msasp.pdf), bibliography key `Yato2003MasterThesis`).
Locators use the 43-page PDF (SHA-256 `b499bcc92f5914ac27ad325271d3dd75b9f67096f9a8b967156234010fb9932a`).
Definitions 2.4–2.5 (printed p. 9, PDF p. 15) remove a given set of solutions and require a polynomial-time instance map and a polynomial-time forward bijection of solution sets.
They do not require a separate polynomial-time inverse.
Theorem 2.9 (printed pp. 12–13, PDF pp. 18–19) concerns ASP-completeness of signed 1-in-3 SAT.
[WitnessBijection.lean](../../CslibFrontier/Computability/Complexity/Problems/OneInThreeSAT/WitnessBijection.lean) instead proves a direct result for the existing nonplanar compiler to positive exact-three exact-one SAT with at most three occurrences: both directions on canonical finite model words are polynomial-time.
It does not formalize Theorem 2.9.
