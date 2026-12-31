/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Selective.OneBit

/-!
# Collected result: P-selectivity and one-bit advice
-/

register_result "hemaspaandra-torenvliet-psel-one-bit-nonimmunity" where
  title := "Every infinite P-selective binary language has an infinite subset in Π₂ᴾ/1"
  topic := "complexity classes"
  sources := [
    { paper := HemaspaandraTorenvliet2005OneBit,
      theorem := "Theorem 3.2",
      locator := "arXiv:cs/0504096v1 (25 April 2005), §3, pp. 5–6" }
  ]
  theorems := [
    Cslib.Complexity.exists_infinite_subset_mem_PiP_two_withAdvice_one_of_mem_PSel
  ]
  scope := "Hypotheses: an infinite language of binary words with a deterministic \
    polynomial-time selector (PSel encBits). Conclusion: an infinite subset in \
    WithAdvice (PiP 2) encBits with one bit of arbitrary nonuniform advice at each length. \
    The uniform pair language uses advice-first framing; the two quantified words have \
    the length of the original input word. The proof compares both selector argument \
    orders instead of symmetrizing the selector. No bound on deciding the original \
    language with one bit is claimed."
