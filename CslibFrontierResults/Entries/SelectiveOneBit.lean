/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Selective.EXPImmune
import CslibFrontier.Computability.Complexity.Classes.Selective.OneBit

/-!
# Collected results: P-selectivity and one-bit advice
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
  review := .agentReviewed
  reviewNote := "Outside-fleet agent source check by coordinator-codex-edemaine at \
    76ba932bfeafb5ca763088397a746a6b97e9e752 against Hemaspaandra–Torenvliet, \
    arXiv:cs/0504096v1 (25 April 2005), Theorem 3.2: \
    https://github.com/cslib-community/cslib-frontier/pull/25083#pullrequestreview-6575638646"

register_result "hemaspaandra-torenvliet-psel-one-bit-exp-immunity" where
  title := "An infinite associatively P-selective language in P/1 has no infinite EXP subset"
  topic := "complexity classes"
  sources := [
    { paper := HemaspaandraTorenvliet2005OneBit,
      theorem := "EXP consequence of Theorem 3.1",
      locator := "arXiv:cs/0504096v1 (25 April 2005), §3, printed p. 9" }
  ]
  theorems := [
    Cslib.Complexity.exists_associatively_PSelective_mem_PWithAdvice_one_isImmune_EXP
  ]
  scope := "Binary words with the identity encoding, native deterministic multitape EXP, \
    and advice of exactly one bit at every input length. The slice construction discharges \
    only the least eligible requirement instead of all ready requirements and uses fixed \
    double-exponential gaps rather than gaps depending on a recursive bound. The selector \
    prefers the longer unmarked word, breaking equal-length ties by lexicographic minimum \
    rather than the paper's maximum. Only the EXP consequence is registered: no generic \
    recursive-bound theorem or equivalence between machine models is claimed."
  review := .agentReviewed
  reviewNote := "Agent source check by coordinator-codex-edemaine at \
    d0d764a754f67f568fb0db8d02db7990e5a5d26d against Hemaspaandra–Torenvliet, \
    arXiv:cs/0504096v1 (25 April 2005), EXP consequence of Theorem 3.1: \
    https://github.com/cslib-community/cslib-frontier/pull/25179#pullrequestreview-6578324494"
