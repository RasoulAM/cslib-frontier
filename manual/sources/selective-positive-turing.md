<a id="buhrmantorenvlietvanemdeboas1993"></a>
## buhrmantorenvlietvanemdeboas1993

Harry Buhrman, Leen Torenvliet and Peter van Emde Boas, *Twenty Questions to a P-Selector*, *Information Processing Letters* 48(4), 201–204, 1993, [DOI](https://doi.org/10.1016/0020-0190(93)90146-Z).
This is the historical publication; its text was not directly checked for the positive adaptive collapse.
The [author-hosted revision](#buhrmantorenvlietvanemdeboas1995) is the inspected edition.

<a id="buhrmantorenvlietvanemdeboas1995"></a>
## buhrmantorenvlietvanemdeboas1995

Harry Buhrman, Leen Torenvliet and Peter van Emde Boas, *Twenty Questions to a P-Selector*, [author-hosted revision](https://homepages.cwi.nl/~buhrman/OLD/PAPERS/twentyquestions.ps.gz) dated February 1, 1995.
In that revision, §2 (printed p. 2) defines positivity by inclusion of accepted languages under inclusion of arbitrary binary oracles.
Section 3, Theorem 1 (statement on printed p. 2; proof on pp. 3–5), gives a reduction that either decides directly or asks one query and returns its answer.
Theorem 1's statement omits the nonempty, nonuniversal target premise that the proof explicitly uses for the uniform conversion to an ordinary many-one reduction.
The proof gives P-selectivity of the source even for a trivial target.
The locators above use the manuscript pagination.

<a id="eisenstat2005"></a>
## eisenstat2005

David Eisenstat, *Simpler proofs of the power of one query to a p-selective set*, Rochester Computer Science [TR-2005-883](https://www.davideisenstat.com/cv/Eisenstat05.pdf), October 5, 2005 (PDF retyped with minor corrections November 22, 2011).
Printed p. 2 defines polynomial time with one clock for every oracle, positivity as inclusion of accepted languages, and the zero-or-one-query bound on every run.
Theorem 4 on printed p. 3 proves the collapse by answering a simulated request `q` with whether the original machine rejects against the selector-upper comparison set of `q`.
[PositiveTuring.lean](../../CslibFrontier/Computability/Complexity/Classes/Selective/PositiveTuring.lean) uses this proof with deterministic `WordQueryComp` programs, exact one-bit language replies and native multi-tape polynomial-time certificates.
The replay uses one fixed compiled machine and clock, and the final one-query witness is positive for every oracle, but is required to agree with the original reduction only on the selective target.
