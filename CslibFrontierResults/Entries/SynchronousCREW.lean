/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PRAM.Synchronous.Or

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
  scope := "For every length n and horizon T, OR is computable iff n ≤ F(2T+1). \
    The first bit starts in the output cell for n > 0. The interval construction uses n \
    processors and a distinct blank. For n = 0 it decodes the blank as false. \
    The construction follows the survey's description of Cook, Dwork and Reischuk. \
    No rounded logarithmic estimates or other cases of Corollary 4.2 are claimed."
