/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PRAM.Synchronous.Or
import CslibFrontier.Computability.PRAM.Synchronous.Coins

/-!
# Synchronous concurrent-read exclusive-write PRAMs
-/

register_result "synchronous-crew-degree" where
  title := "Fibonacci degree bound for synchronous CREW PRAMs"
  topic := "algorithms"
  sources := [
    { paper := DietzfelbingerKutylowskiReischuk1994,
      theorem := "Theorem 3.1 (degree lower bound via Lemma 3.2)",
      locator := "JCSS 48(2), 1994, pp. 240–241. Definitions 1.1–1.2 on p. 232 and \
        Definition 2.12 on pp. 239–240." }
  ]
  theorems := [
    Cslib.PRAM.Synchronous.Execution.degree_le,
    Cslib.PRAM.Synchronous.Computes.degree_le
  ]
  review := .agentReviewed
  reviewNote := "The non-author AI agent crew_or_source_1 checked e91c0271c3 on 2026-12-29 \
    against the JCSS publisher text, including the degree definition and Lemma 3.2. \
    Six-point check at \
    https://github.com/cslib-community/cslib-frontier/pull/24379#issuecomment-8198589274."
  scope := "Every legal T-step execution on the full Boolean cube has output of real degree \
    at most F(2T+1). Each processor reads one old word, updates its state and optionally \
    writes one word. Cell zero determines the answer. The bound allows arbitrary processor \
    types, unrestricted local functions and even coincident input and blank symbols."

register_result "synchronous-crew-or" where
  title := "Exact deterministic time for OR on synchronous CREW PRAMs"
  topic := "algorithms"
  sources := [
    { paper := DietzfelbingerKutylowskiReischuk1994,
      theorem := "Theorem 1.4(a) (Fibonacci upper bound) and Corollary 4.2 (OR case)",
      locator := "JCSS 48(2), 1994, pp. 233 and 242, with the threshold in Definition 1.1(b)." },
    { paper := Kutylowski1992,
      theorem := "Algorithm 2.1 (conditional-write OR)",
      locator := "Author PDF https://cs.pwr.edu.pl/kutylowski/articles/berlin.pdf, \
        Section 2, PDF pp. 2–3." }
  ]
  theorems := [
    Cslib.PRAM.Synchronous.or_iff,
    Cslib.PRAM.Synchronous.Or.correct
  ]
  review := .agentReviewed
  reviewNote := "The non-author AI agent crew_or_source_1 checked e91c0271c3 on 2026-12-29 \
    against the JCSS publisher text and the survey author PDF. The original Cook–Dwork–Reischuk \
    algorithm text was not checked separately. Six-point check at \
    https://github.com/cslib-community/cslib-frontier/pull/24379#issuecomment-8198589274."
  scope := "For every length n and horizon T, OR is computable iff n ≤ F(2T+1). \
    The first bit starts in the output cell for n > 0. The interval construction uses n \
    processors and a distinct blank. For n = 0 it decodes the blank as false. \
    The construction follows the survey's description of Cook, Dwork and Reischuk. \
    No rounded logarithmic estimates or other cases of Corollary 4.2 are claimed."

register_result "synchronous-crew-random" where
  title := "Acceptance degree and block sensitivity on randomized synchronous CREW PRAMs"
  topic := "algorithms"
  sources := [
    { paper := DietzfelbingerKutylowskiReischuk1994,
      theorem := "Lemmas 6.2 and 6.4 (presampled transition tables)",
      locator := "JCSS 48(2), 1994, pp. 248–250, with the machine on p. 247." },
    { paper := Kutylowski1992,
      theorem := "Key lemma following Theorem 4.2 (advantage bound)",
      locator := "Author PDF https://cs.pwr.edu.pl/kutylowski/articles/berlin.pdf, \
        Section 4.2, PDF p. 10. Definitions on PDF pp. 3 and 9." }
  ]
  theorems := [
    Cslib.PRAM.Synchronous.RandomExecution.total_mass,
    Cslib.PRAM.Synchronous.RandomExecution.computes_of_mass_ne_zero,
    Cslib.PRAM.Synchronous.RandomExecution.accept_lowDegree,
    Cslib.PRAM.Synchronous.RandomExecution.accept_mem_Icc,
    Cslib.PRAM.Synchronous.RandomExecution.distance,
    Cslib.PRAM.Synchronous.RandomExecution.advantage_le
  ]
  corollaries := [
    Cslib.PRAM.Synchronous.LocalCoins.fresh
  ]
  review := .agentReviewed
  reviewNote := "The non-author AI agent crew_or_source_2 checked the presampled model on \
    2026-12-29 against the JCSS publisher text and the survey author PDF. The proof cases \
    of Lemma 6.4 resolve an obscured error formula. See the bounded-error source check at \
    https://github.com/cslib-community/cslib-frontier/issues/24323."
  scope := "A single tape law gives a distribution on T-step deterministic truth tables. \
    Success at least 1/2 + δ on every input implies δ times block sensitivity is at most \
    F(2T+1)². The general theorem also allows correlated tapes. For independent local draws \
    we use the product model from the proof of Lemma 6.2, with measurable output and \
    almost-sure legality per input. A fixed draw is independent of all other table \
    entries. Equivalence to an arbitrary online stochastic process is outside the claim."

register_result "synchronous-crew-sensitivity" where
  title := "Finite block sensitivity bound for synchronous CREW PRAMs"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    Cslib.PRAM.Synchronous.Computes.blockSensitivity_le,
    Cslib.PRAM.Synchronous.Computes.card_sensitiveFamily_lt_of_avoids_first
  ]
  scope := "Every T-step deterministic computation has block sensitivity at most C(T), \
    where C(0) = 1, C(1) = 2 and C(t+2) = 7 · 4^t. Disjoint sensitive blocks avoiding \
    the first input bit number at most C(T) − 1. The proof adapts the single-bit \
    argument of Parberry and Yan (1990), Section 4, to disjoint blocks and tracks \
    the multiplicity of write histories in the proof."

register_result "synchronous-crew-or-bounded-error" where
  title := "Block sensitivity and OR with bounded error on synchronous CREW PRAMs"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    Cslib.PRAM.Synchronous.RandomExecution.blockSensitivity_le,
    Cslib.PRAM.Synchronous.RandomExecution.or_lower,
    Cslib.PRAM.Synchronous.RandomExecution.or_clog_le
  ]
  scope := "With per-input failure probability at most ε ≤ 1/2, \
    (1 − 2ε) bs(f) + ε ≤ (1 − ε) C(T), where C is the deterministic sensitivity bound. \
    For OR at error 1/3, n + 1 ≤ 2 C(T) and ⌈log₂ n⌉ ≤ 2T. This allows arbitrary \
    input-independent tape laws. MacKenzie (1995), Theorem 8.1, gives the leading \
    logarithmic lower bound for fixed advantage. The finite inequality here follows \
    by averaging over deterministic tables correct on a chosen input."
