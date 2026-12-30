/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingComposition

/-!
# Collected results: snapshot erasing adaptive composition step for the sampled DH-OTP channel
-/

register_result "uc-adaptive-otp-erasing-sampling-composition" where
  title := "Single-session composition step in the pull-only snapshot erasing adaptive UC word \
    model: fair-coin sampled DH-OTP channel with a strict-PPT composed simulator"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.advantage_composeAdaptive_bhOTPChannelSampled_fsmt_le_ddh,
    Cslib.Crypto.Protocols.UC.close_composeAdaptive_bhOTPChannelSampled_fsmt_of_ddh,
    Cslib.Crypto.Protocols.UC.adaptiveHybridSim_bhOTPSimSampled_isReplyBounded,
    Cslib.Crypto.Protocols.UC.adaptiveHybridSim_bhOTPSimSampled_isPPT,
    Cslib.Crypto.Protocols.UC.isPPT_compAdaptiveSim_adaptiveHybridSim_bhOTPSimSampled
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) in this library's \
    single-session, pull-only, snapshot, erasing adaptive UC word model (not Canetti's ITM UC \
    model and not write-once non-erasing storage). Covers (1) the pointwise DDH + 5 / 2^κ \
    reduction for composing any view-stable outer adaptive hybrid protocol ρ with \
    bhOTPChannelSampled F d against fsmtGroupAdaptive F d under \
    compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A \
    with zero call-bound or efficiency hypotheses, (2) sampled Computational.Close under \
    PrimeOrderGroupFamily.DDH for erasing reply-bounded strict-PPT callers (with a \
    Computational.ReplyCapOn hypothesis on the lifted outer adversary) with no computability \
    hypothesis on d or A.initial (quantifying over uniform strict-PPT auxiliary-input samplers, \
    not non-uniform advice), (3) global Machine.IsReplyBounded for \
    adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀) assuming only polynomially bounded \
    group-element encoding lengths, (4) uniform strict-PPT certification of \
    adaptiveHybridSim .adaptive C₀ (bhOTPSimSampled F d C₀) when d and C₀ are computable in \
    polynomial time from unary κ, and (5) uniform strict-PPT certification of \
    compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A \
    for every uniform strict-PPT outer adaptive adversary A without an admissibility premise. \
    Does not certify generic composeAdaptive router strict PPT or address non-erasing storage."
