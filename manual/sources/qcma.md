<a id="aharonovnaveh2002"></a>
## aharonovnaveh2002

Dorit Aharonov and Tomer Naveh.
*Quantum NP – A Survey* (bibliography key `AharonovNaveh2002`), [arXiv:quant-ph/0210077v1](https://arxiv.org/pdf/quant-ph/0210077v1#page=3), October 11, 2002.
Section 2, Definition 4, p. 3 defines QCMA for languages with a quantum polynomial-time verifier, classical proofs of polynomial length, completeness at least `2 / 3` and soundness at most `1 / 3`.
Claim 1 on the same page states `MA ⊆ QCMA ⊆ QMA` and obtains the right inclusion by measuring the witness in the basis before verification.
`Cslib.Complexity.QCMA_subset_QMA` implements this measurement by saving the basis label on untouched ancillas in the library's ordinary, polynomial-time uniform Hadamard–Toffoli circuit model.
`Cslib.Complexity.MA_subset_QCMA` simulates the classical verifier without changing its acceptance probability on basis witnesses.
