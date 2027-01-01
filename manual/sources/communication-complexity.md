<a id="bravermanrao2011"></a>
## bravermanrao2011

Mark Braverman and Anup Rao, *Information Equals Amortized Communication*.
Locators follow [arXiv:1106.3595v1](https://arxiv.org/abs/1106.3595v1), §3.2 and Definitions 3.9–3.10 (printed pp. 6–7; bibliography key `BravermanRao2011`).
Once the public random choice fixes a tree, the next message is sampled from a distribution depending on the sender's input and the current node.
Outgoing words are prefix-free and leaves carry fixed outputs.
The paper charges the largest reached bit count and includes the public choice in its transcript.

[PrivateRoundTransport.lean](../../CslibFrontier/Computability/Communication/PrivateRoundTransport.lean) and [PrivateMessage.lean](../../CslibFrontier/Computability/Communication/PrivateMessage.lean) give a direct argument in both directions for finite input sets and finite trees, with the public choice fixed.
They preserve the joint law of sent bits and output on every input pair.
The information comparison re-encodes the native leaf number as its bit path.
The forward conversion alternates speakers and bounds even unreachable branches; the reverse conversion preserves reached cost by the law equality, not by a claim about the full binary tree's depth.
Transport of public transcript tags, finiteness from a reached-bit bound, and the amortization theorems remain open.
The conversion is not a claimed source theorem.

<a id="goospitassiwatson2018landscape"></a>
## goospitassiwatson2018landscape

Mika Göös, Toniann Pitassi, and Thomas Watson.
*The Landscape of Communication Complexity Classes*, Computational Complexity 27(2), 245–304, 2018 (bibliography key `GoosPitassiWatson2018Landscape`).
Checked against the [NSF-hosted copy](https://par.nsf.gov/servlets/purl/10090758) (SHA-256 `7d8ccb8d5a9219f1447478eaaa6b6262c51dbcac7afb6ae484b72c2f3906c472`), Observation 7.2 (p. 35), the polylogarithmic class convention (p. 4), and Definitions B.2 and B.9 (pp. 44 and 46).
[RPvsUS.lean](../../CslibFrontier/Computability/Communication/RPvsUS.lean) proves the separation on total two-party Boolean families, which already suffices for the source's separation allowing partial functions.
The `US` rectangle condition rejects inputs hit zero or at least twice, not just inputs hit zero times as required by a partition of the true entries.
The rank argument uses rational coefficients instead of real coefficients, and the bound on witness length is exact for every input length.

For nondeterministic covers and weakly-unbounded error, Definition B.1 (p. 44) indexes rectangles by `k` bits and charges `k`, while Definition B.23 (p. 50) uses uniformly random shared bits and charges their number plus the maximum deterministic communication.
[Nondeterministic/WeaklyUnbounded.lean](../../CslibFrontier/Computability/Communication/Nondeterministic/WeaklyUnbounded.lean) gives a direct argument on total functions: its construction uses `k + 2` shared bits and at most two communicated bits.
Thus the construction has cost at most `k + 4` under Definition B.23, whereas Lean's `k + 3` bound charges `log₂(1 / (2γ))` for bias `γ`, not the number of shared bits.
The equality separation is assembled from existing finite-cost equality theorems in the native measure; it does not bound the number of shared random bits in that equality protocol.

[WhichEq.lean](../../CslibFrontier/Computability/Communication/WhichEq.lean) treats the finite bounds behind Observation 7.3 (pp. 35–36), using the partial-function convention (pp. 43–44) and Definitions B.8 and B.32 (pp. 46 and 52).
With two `m`-bit blocks per party, the relation selects the matching block if exactly one matches.
The explicit depth-six protocol and the `m`-bit parity upper bound supply the constructions implicit in the observation.
For the lower bound, even though parity must agree with the relation only on the promise, all total Boolean completions have an identity or complement-of-identity submatrix of size at least `2^(m-1)` for positive `m`.
Over `ZMod 2` this gives at least `m-1` witness bits for `m ≥ 3`; at `m = 2`, two required hits force a forbidden crossed hit in the single rectangle available with zero witness bits.
At widths zero and one the lower bound is zero, so the bound is `m-1` for every `m` in natural-number arithmetic; the class non-inclusion is not separately formalized.
