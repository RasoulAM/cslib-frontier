/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationPChannel

/-!
# Collected results: Remark 4.1 fails for the P-channels of the 𝓘(X^{≤ω}) model
-/

register_result "channel-remark-4-1-p-channel-counterexample" where
  title := "Remark 4.1 fails for the P-channels of the 𝓘(X^{≤ω}) channel model; it holds up to \
    times over every channel"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark 4.1 (η ∈ {*, ≤ω}), for P-channels restricted to finite and \
        right-infinite word schemata",
      locator := "Section 3, pp. 523–524 (Definitions 3.2, 3.3, remark on time); \
        Section 4, p. 538; Section 2, p. 516" }
  ]
  theorems := [
    Cslib.Language.Channel.exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable,
    Cslib.Language.Channel.exists_isPChannel_not_isAdmissibleForTail_of_isRightDecodableLeOmega
  ]
  corollaries := [
    Cslib.Language.Channel.IsRightDecodable.mem_outputs,
    Cslib.Language.Channel.IsRightDecodableLeOmega.mem_outputs,
    Cslib.Language.Channel.IsRightDecodableLeOmega.isAdmissibleForTail,
    Cslib.Language.Channel.isPChannel_timedInsertion,
    Cslib.Language.Channel.isPChannel_onesLateEven,
    Cslib.Language.Channel.isCorrecting_onesLateEven,
    Cslib.Language.Channel.isRightDecodable_onesLateEven,
    Cslib.Language.Channel.isCorrectingLeOmega_onesLateEven,
    Cslib.Language.Channel.isRightDecodableLeOmega_onesLateEven
  ]
  review := .recorded
  scope := "Original counterexample and corrected statement, on the channel model of \
    p-channels-error-correcting-codes and the definitions of \
    channel-synchronization-decodability (η = *), channel-decodability-example43 and \
    channel-synchronization-le-omega (η = ≤ω). Remark 4.1 of the source (p. 538, no proof \
    given) says that, with K, η, γ, x, u, w and w' as in Definition 4.4, if K is right \
    (γ, η)-decodable then (x)(w') is γ-admissible for (u)(w); the source assumes P-channels \
    throughout §4 (Definition 3.3, p. 524). Admissibility (Definition 3.2, p. 523) requires the \
    relation for every block at all times at which x w' is received for u w. Counterexample: \
    the channel onesLateEven over Bool outputs every input unchanged at any time, and inserts \
    into a nonempty input words of 1s at the time of sending and words of 1s of even length one \
    time unit late. It is a P-channel (stationary, accepts every input, P0–P3 as formalized) \
    on the channel model 𝓘(X^{≤ω}) (Channel.IsPChannel), which covers finite and \
    right-infinite word schemata only, as is \
    every timedInsertion Q₀ Q₁ with Q₀ λ, Q₁ λ and Q₁ ⊆ Q₀. The code {0} is (γ, *)- and \
    (γ, ≤ω)-correcting and right (γ, *)- and \
    (γ, ≤ω)-decodable with every positive delay; for every d ≥ 1, u = u' = 0, x = 01, v = 0^d \
    (d codewords), y = 1 0^d 1, w = 0^d and w' = 1 0^d 1 1 satisfy all hypotheses of \
    Definition 4.4, but x w' = 0 11 0^d 11 is received one time unit late while 01 is never \
    received one time unit late for 0, so (x)(w') is not γ-admissible for (u)(w); the same \
    data refute the η = ≤ω reading (Channel.IsAdmissibleForTail). Definition 4.4 takes \
    d ∈ ℕ, the positive integers (p. 516); for d = 0 the code {0} is not right decodable over \
    this channel, and d = 0 is not covered. What holds over every channel (no \
    P-channel conditions): under the hypotheses of Definition 4.4, right (γ, η)-decodability \
    gives u = u' and that x, w' and x w' are outputs on u, w and u w at some times, the \
    reading of the paragraph after the remark. Over channels that ignore times the remark \
    holds as stated: channel-synchronization-decodability for η = *, \
    Channel.IsRightDecodableLeOmega.isAdmissibleForTail for η = ≤ω (original proof). This \
    narrows the open question in channel-remark-4-1-time-limitation, whose channel is not \
    a P-channel; it refutes the remark for Channel.IsPChannel only. Limitation: Definition 3.3 \
    lets P-channels act on instances of all word types (𝓘(X^♦)), and since the P-channel \
    occurs existentially, restricting it to finite and right-infinite schemata weakens the \
    hypothesis: Remark 4.1 for Definition 3.3 P-channels stays open here. onesLateEven has no \
    extension to a Definition 3.3 P-channel on 𝓘(X^♦) (argument in the module documentation, \
    not formalized): from ([01, 0] | [0, 0]), P2 with contexts 0^{-ω} and 0^ω gives \
    ([0^{-ω} 0 1 0^ω, 0] | [0^ζ, m]) for every m, since [0^ζ, m] does not depend on m; P1 for \
    the factorization ⋯(0)(0)⋯ of 0^ζ and admissibility on the factor holding the 1, at input \
    time one less, give ([z, 1] | [0, 0]) with an odd number of 1s in z, which onesLateEven \
    excludes. The source notes (p. 524) \
    that time should not be interpreted as physical time and that insertion and deletion \
    channels do not depend on the output time; channels that ignore times are likely the \
    intended setting of the remark, but Definition 3.3 does not require it."
