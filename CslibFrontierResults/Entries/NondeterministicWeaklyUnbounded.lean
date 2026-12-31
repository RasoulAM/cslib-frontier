/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.Nondeterministic.WeaklyUnbounded

/-! # Nondeterministic covers and weakly-unbounded two-party communication -/

register_result "one-cover-weakly-unbounded-communication" where
  title := "Nondeterministic covers give two-bit protocols with guaranteed positive bias"
  topic := "communication complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Communication.Nondeterministic.HasCover.exists_publicCoin,
    Cslib.Communication.Nondeterministic.HasCover.ppComplexityFun_le,
    Cslib.Communication.polylog_oneCover_ssubset_PPCC
  ]
  scope := "Independent formulation on total two-party Boolean inputs. A cover with k witness \
    bits gives a public-coin protocol of depth at most two and bias at least 2^(-k-2), hence \
    native PP cost at most k+3. The native cost charges for inverse bias, whereas Definition \
    B.23 of Göös–Pitassi–Watson charges for shared random bits. The class endpoint uses the \
    existing equality lower bound for 1-covers and upper bound for PP. No historical novelty \
    or exact source coverage is claimed."
