<a id="williams2011casualtour"></a>
## williams2011casualtour

Ryan Williams.
*A Casual Tour Around a Circuit Complexity Bound* (bibliography key `Williams2011CasualTour`), [arXiv:1111.1261v1](https://arxiv.org/abs/1111.1261v1), 4 November 2011.
Section 2, p. 4 defines the succinct version of a decision problem by evaluating a single-output AND/OR/NOT circuit on all inputs in lexicographic order and asking whether its output word is a yes-instance of the original problem.
The first sentence of Theorem 2.2, p. 5 states NEXP-completeness of succinct 3-SAT under polynomial-time reductions; the subsequent input-count bound is separate.
[Succinct3SAT.lean](../../CslibFrontier/Computability/Complexity/Problems/Succinct3SAT.lean) fixes a padded formula serialization and proves polynomial-time many-one reductions in both directions with the positive-label-width clause-decoder problem.
In this serialization the designated output must be a gate wire, not an input wire.
The translations reject malformed inputs without expanding the truth table; they do not assert a completeness theorem or the input-count bound.
