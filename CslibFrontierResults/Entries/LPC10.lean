/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.LPC10.Frame

/-!
# The LPC-10 speech codec
-/

register_result "lpc10-stable-synthesis" where
  title := "Every decoded synthesis filter of the speech codec LPC-10 is stable"
  topic := "signal processing"
  original := true
  sources := [
    { paper := FEDSTD1015,
      theorem := "The tables of Sections 3.4 to 3.6",
      locator := "Sections 3.4 to 3.6, pp. 3-7" }
  ]
  theorems := [
    Cslib.LPC10.aeval_errorFilter_ne_zero_of_value_eq,
    Cslib.LPC10.value_toInt_eq_none_iff
  ]
  corollaries := [
    Cslib.LPC10.tendsto_sub_of_errorFilter,
    Cslib.LPC10.errorFilter_one_eq_levinson,
    Cslib.LPC10.isSome_value_index,
    Cslib.LPC10.index_of_value_eq,
    Cslib.LPC10.exists_amplitude_value_index,
    Cslib.LPC10.decodeVoicing_of_mem,
    Cslib.LPC10.decodeVoicing_xor_ne,
    Cslib.LPC10.decodeVoicing_of_cpop_le_one,
    Cslib.LPC10.decodeVoicing_double_error
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions, the tables and the entry at commit d323a124de57 \
    against the page images of the standard. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23454#issuecomment-8128955708 \
    It then checked the later changes at commit b1e4028d2b10. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23454#issuecomment-8128971139"
  scope := "The tables are those of the standard; the theorems are not stated there. The filter \
    of a frame has no zero of its inverse in the closed unit disc, for all received codes with a \
    decoded value. The only codes without one are the codes 10000 of RC(1) and RC(2). The \
    corollaries say that the filter forgets its initial state, that the sign convention is that \
    of Section 3.6.1, that encoding a decoded coefficient gives the same index, that the decoded \
    amplitude is within 11 percent for amplitudes up to 511, and what one or two wrong bits do \
    to the pitch and voicing field. The analysis of the speech, the excitation, the \
    interpolation between frames and the de-emphasis are not included."

register_result "lpc10-nonvoiced-burst" where
  title := "Bursts of four wrong bits in a nonvoiced frame of the speech codec LPC-10"
  topic := "signal processing"
  original := true
  sources := [
    { paper := FEDSTD1015,
      theorem := "The tables of Sections 3.3.2, 3.3.3 and 3.7",
      locator := "Section 3.3, pp. 2-3; Section 3.7, p. 8" }
  ]
  theorems := [
    Cslib.LPC10.receive_encode_of_burst
  ]
  corollaries := [
    Cslib.LPC10.protect_xor,
    Cslib.LPC10.four_le_weight_protect,
    Cslib.LPC10.voicedOrder_perm,
    Cslib.LPC10.nonvoicedOrder_perm,
    Cslib.LPC10.idxOf_voicedOrder_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions, the tables and the entry at commit d323a124de57 \
    against the page images of the standard. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23454#issuecomment-8128955708 It then \
    checked the later changes at commit b1e4028d2b10. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23454#issuecomment-8128971139 It then \
    checked the weaker hypothesis of the theorem at commit 1db907c15c62. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23708#issuecomment-8138757052"
  scope := "The tables are those of the standard; the theorem is not stated there. If all wrong \
    bits of a nonvoiced frame are among four consecutive ones, the receiver finds the voicing \
    decision and the four most significant bits of the amplitude and of RC(1) to RC(4). The least \
    significant bits have no protection. The corollaries say that the error control code is linear \
    with minimum distance at least 4, that both orders have each bit of \
    the allocation once, and that the pitch and voicing field has the same places in both. The \
    receiver knows where a frame starts; synchronization is not included."
