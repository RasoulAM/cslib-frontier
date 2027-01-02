<a id="greenlawhooverruzzo1995"></a>
## greenlawhooverruzzo1995

Raymond Greenlaw, H. James Hoover and Walter L. Ruzzo, *Limits to Parallel Computation: P-Completeness Theory*, Oxford University Press, 1995 (bibliography key `GreenlawHooverRuzzo1995`).
Locators use the [author-hosted PDF](https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf) (327 pages, SHA-256 `3902ed5bc56fd1dc4ad6b7ac6c95d43629ac4e5ba9fe672d8e0211a83dfdba1d`).
Problem A.1.11, printed pp. 125–126 (PDF pp. 141–142), credits Serna and suggests enlarging a circuit so that an approximate count recovers its output.
Given `ε ∈ (0, 1]` as part of the input and `t` true gates, it asks for an integer `d` with `⌊εt⌋ ≤ d < t`.
[TrueGates.lean](../../CslibFrontier/Computability/Complexity/Problems/CircuitValue/TrueGates.lean) instead proves a threshold for a fixed, two-sided additive error measured against the total number of gates, including unused gates but not input wires.
The proof uses the enlargement idea, not the one-sided specification.
