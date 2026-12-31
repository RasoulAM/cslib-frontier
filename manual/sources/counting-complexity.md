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
