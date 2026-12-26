/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.G711

/-!
# The speech codec G.711
-/

register_result "g711" where
  title := "The speech codec G.711"
  topic := "signal processing"
  sources := [
    { paper := ITUTG711,
      theorem := "Tables 1 and 2; Tables 3 and 4 with Note 2",
      locator := "Section 3, p. 1; Tables 1 and 2, pp. 3-6; Tables 3 and 4 and notes, pp. 7-10" }
  ]
  theorems := [
    Cslib.G711.aLaw_index_spec,
    Cslib.G711.muLaw_index_spec,
    Cslib.G711.aToMu_muToA,
    Cslib.G711.muToA_aToMu
  ]
  corollaries := [
    Cslib.G711.abs_aLaw_decode_encode_sub_le,
    Cslib.G711.abs_muLaw_decode_encode_sub_le,
    Cslib.G711.aLaw_encode_decode,
    Cslib.G711.muLaw_encode_decode
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-93 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    statements on 2026-12-25 against ITU-T Recommendation G.711 (11/88), Section 3 (p. 1) and \
    Tables 1 to 4 with their notes (pp. 3-10), read as page images, and compared the evaluated \
    definitions with the tables. Accepted deviations: integer samples in table units, the choice \
    at decision values, and the last interval for magnitudes beyond the tables. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22662#issuecomment-8079457006"
  scope := "The first two theorems say that the encoder chooses the interval of Table 1 or 2 that \
    contains the magnitude of a sample. The tables print the first and last rows of each segment. \
    The others follow from the number and the size of the intervals in column 2. Samples are \
    integers in the units of the tables. Magnitudes beyond the tables, which the theorems \
    exclude, are encoded as the last interval. A sample equal to a decision value, which the \
    source leaves open, belongs to the interval further from zero. The other two theorems are the \
    claims of Note 2 to Tables 3 and 4 about converting to the other law and back. The \
    corollaries, a bound on the error and what happens when a decoded value is encoded again, are \
    not in the source. The optional suppression of the all-zero character signal in Section 3.2, \
    the audio levels of Section 5 and the statement that the conversion tables are close to \
    optimal are not included."
