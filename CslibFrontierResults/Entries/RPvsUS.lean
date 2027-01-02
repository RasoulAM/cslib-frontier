/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.RPvsUS

/-! # One-sided randomized communication versus exactly-one rectangle witnesses -/

register_result "goos-pitassi-watson-rp-not-subset-us" where
  title := "Non-equality separates public-coin RP from US in communication complexity"
  topic := "communication complexity"
  sources := [
    { paper := GoosPitassiWatson2018Landscape, theorem := "Observation 7.2",
      locator := "NSF-hosted 2018 copy (par.nsf.gov/servlets/purl/10090758), p. 35; \
        class convention p. 4, Definition B.2 p. 44 and Definition B.9 p. 46" }
  ]
  theorems := [
    Cslib.Communication.Nondeterministic.usComplexityFun_not_equality,
    Cslib.Communication.RPCC_not_subset_USCC
  ]
  corollaries := [
    Cslib.Communication.exists_rpProtocol_not_equality,
    Cslib.Communication.Nondeterministic.IsExactOneCover.card_sub_one_le
  ]
  scope := "Total two-party Boolean families on two n-bit inputs. The public-coin witness \
    has depth at most two, never errs on equal inputs, and accepts unequal inputs with \
    probability at least one half. The US lower bound permits equal inputs to hit multiple \
    rectangles, as in the source; the rank argument is over the rationals rather than \
    the reals. The source's linear US cost is sharpened to exact witness length n. \
    The class separation uses a total witness, with no promise needed."
