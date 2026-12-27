/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.TribesAsymptotics

/-!
# Collected results: sharp asymptotics of Tribes
-/

register_result "odonnell-tribes-parameters" where
  title := "Sharp parameter estimates for nearly balanced Tribes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 4.12",
      locator := "arXiv:2105.10386v1, §4.2, printed p. 97, using Definition 4.11 on p. 96" }
  ]
  theorems := [
    Cslib.BitString.tribesSize_gap,
    Cslib.BitString.tribes_length_gap,
    Cslib.BitString.tendsto_tribes_length_ratio,
    Cslib.BitString.tendsto_tribes_width_sub,
    Cslib.BitString.tendsto_tribes_length_div_log_mul_inv_pow,
    Cslib.BitString.tribes_bias_le
  ]
  scope := "At every width w ≥ 0 the deficit of the maximal tribe count s from (ln 2) 2^w lies \
    between 1/4 and 1 + ln 2. The length deficit lies between w/4 and (1 + ln 2) w. \
    For every w ≥ 1 and n = s w, the shortfall in true probability from one half lies \
    between zero and ln(n)/n. As w grows, consecutive lengths have ratio tending to two, \
    w = log₂ n − log₂(ln n) + o(1) and n/(2^w ln n) tends to one."

register_result "odonnell-tribes-influences" where
  title := "Leading constants for individual and total influence of Tribes"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 4.13",
      locator := "arXiv:2105.10386v1, §4.2, printed p. 97" }
  ]
  theorems := [
    Cslib.BitString.eventually_influence_tribes_div_log,
    Cslib.BitString.tendsto_totalInfluence_tribes_div_log
  ]
  scope := "For Tribes at the maximal tribe count of Definition 4.11, as the width tends to \
    infinity, each influence divided by ln(n)/n tends to one uniformly in the coordinate, \
    and the total influence divided by ln(n) tends to one."
