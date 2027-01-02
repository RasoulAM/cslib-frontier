<a id="amano2011directional"></a>
## amano2011directional

Kazuyuki Amano, *On Directional vs. General Randomized Decision Tree Complexity for Read-Once Formulas*, Chicago Journal of Theoretical Computer Science 2011, Article 3, pp. 1–11 ([published PDF](https://cjtcs.cs.uchicago.edu/articles/2011/3/cats10-3.pdf), [DOI](https://doi.org/10.4086/cjtcs.2011.003), bibliography key `Amano2011Directional`; PDF SHA-256 `33d55f055962ff0fa2788c623dfb5793bc852b2fadc0455b3d75a827074e7617`).
Section 3, Theorem 3.1, p. 4 (printed and PDF), gives the leaf and binary AND/OR recurrences for the two output-conditioned budgets of read-once formulas, with a single directional algorithm attaining both.
Section 3 fixes the child algorithms before choosing their order and completes one child before evaluating the other, if still needed.
[The Lean result](../../CslibFrontier/Computability/QueryComplexity/AndOrTree/DirectionalGate.lean) represents the binary order distribution by a left-first probability and independently samples each fixed child tree and the order coin.
Its competitor class does not include arbitrary correlated mixtures of deterministic directional trees or order-dependent choices of child algorithms.
Every deterministic tree in the compiled distribution's support computes the formula on all inputs.
Ordinary query cost counts the query nodes visited by the tree on the input.
Expectation is over trees, whereas the maximum is over assignments giving the specified output, not over a distribution of inputs.
Disjoint leaf supports let the lower-bound proof paste together hard inputs for each pair of child outputs, so every directional competitor has a lower-bound witness for each output.
The [registry entry](../../CslibFrontierResults/Entries/DirectionalReadOnceFormulas.lean) covers the binary variable-leaf fragment and makes no claim about unrestricted optimality or unbounded fan-in.
Amano credits [Saks and Wigderson (FOCS 1986)](../sources.md#sakswigderson1986) for the result; their paper is historical credit here, not a separately verified registry endpoint.
