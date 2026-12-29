/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.Nondeterministic.TwoCoverProtocol

/-!
# Collected results: deterministic protocols from overlapping rectangle covers

Registers deterministic communication protocol bounds from overlapping `false`- and
`true`-covers (`original := true`, `sources := []`). The halving argument follows classical
communication complexity; the scope credits the literature and records this library's exact
cover and two-announcement-per-round protocol conventions.
-/

register_result "communication-two-cover-deterministic-protocol" where
  title := "Deterministic protocols from overlapping monochromatic rectangle covers"
  topic := "communication complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Communication.Nondeterministic.exists_protocol_of_hasCover,
    Cslib.Communication.Nondeterministic.ecomplexityFun_le_of_nondeterministic,
    Cslib.Communication.Nondeterministic.ecomplexityFun_le_two_mul_nondeterministic
  ]
  corollaries := [
    Cslib.Communication.Nondeterministic.exists_protocol_of_isCover,
    Cslib.Communication.Nondeterministic.ecomplexityFun_le_of_coverNumberFun
  ]
  review := .recorded
  scope := "Library-original statement over Cslib.Communication.Nondeterministic and \
    Cslib.Communication.Protocol. For any total Boolean function f : X → Y → Bool on arbitrary \
    input types X and Y (specializing immediately to finite domains) with possibly overlapping \
    false- and true-covers (HasCover, IsCover, coverNumberFun, and ENat-valued ecomplexityFun), \
    proves under Protocol's two-announcement-per-round depth convention the explicit bounds \
    D(f) ≤ 2 * (a + 1) * (b + 1), D(f) ≤ 2 * (N⁰(f) + 1) * (N¹(f) + 1) in ℕ∞, and \
    D(f) ≤ 2 * ⌈log₂ (m₀ + 1)⌉ * ⌈log₂ (m₁ + 1)⌉ for arbitrary finite covers of sizes m₀ and \
    m₁. Totality is essential because opposite-color covers of a partial relation can overlap on \
    unspecified inputs. Historical credit: the halving technique follows \
    AhoUllmanYannakakis1983, LovaszSaks1988, LovaszSaks1993, KushilevitzNisan1997, \
    RaoYehudayoff2020, and Mark Bun's Communication Complexity Lecture 2 notes; no exact \
    primary-source theorem-number or page correspondence is claimed."
