/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.CoverTime

/-!
# Collected results: random walk commute time and cover time
-/

register_result "akllr-random-walk-commute-and-cover-time" where
  title := "Aleliunas–Karp–Lipton–Lovász–Rackoff commute-time and cover-time upper bounds"
  topic := "probability"
  sources := [
    { paper := AleliunasEtAl1979,
      theorem := "Lemma 2 (adjacent commute time ≤ 2e) and Theorem 4 (cover time ≤ 2e(n - 1))",
      locator := "UC Berkeley Memo UCB/ERL M79/54 (Aug 1979, 8 pp., SHA-256 f29765eb), §2 \
        printed p. 2 (PDF p. 4)" },
    { paper := LevinPeres2017,
      theorem := "Theorem 11.5 (outer spanning-tree cover-time bound t_cov ≤ 2(n - 1)|E|)",
      locator := "2nd ed. mcmt2e.pdf (UOregon, 461 pp., SHA-256 9ef39f94), §11.4 printed \
        pp. 154–155 (PDF pp. 170–171)" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.commuteTime_randomWalk_le_of_adj,
    Cslib.Probability.MarkovChain.coverTime_randomWalk_le,
    Cslib.Probability.MarkovChain.mul_coverSurvival_le_coverTime,
    Cslib.Probability.MarkovChain.visitTime_insert_le
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against AleliunasEtAl1979 \
    https://www2.eecs.berkeley.edu/Pubs/TechRpts/1979/Archive/ERL-m-79-54.pdf (8 pp., SHA-256 \
    f29765eb, §2 Lemma 2 & Thm. 4 printed p. 2 / PDF p. 4) and LevinPeres2017 \
    https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf (461 pp., SHA-256 9ef39f94, §11.4 Thm. \
    11.5 printed pp. 154–155 / PDF pp. 170–171). Verified visitTime, commuteTime, coverTime, \
    and all 4 registered theorems."
  scope := "Simple random walk G.randomWalk on finite connected SimpleGraph V with exact \
    ℝ≥0∞-valued tail-sum visit, commute, and cover times (visitTime, commuteTime, coverTime). \
    Proves subadditivity visitTime_insert_le, Markov's inequality mul_coverSurvival_le_coverTime, \
    the sharp adjacent commute-time bound ≤ 2 |E|, and the spanning-tree cover-time bound \
    ≤ 2 |E| (|V| - 1) from any start vertex s. The exact unit-resistor identity is registered \
    separately below; the weighted-network identity (LevinPeres2017 Proposition 10.7) is open."

register_result "chandra-unit-resistor-commute-time" where
  title := "Chandra et al.'s unit-resistor commute-time identity on simple graphs"
  topic := "probability"
  sources := [
    { paper := ChandraEtAl1996,
      theorem := "Theorem 2.1 (C_uv = 2m R_uv)",
      locator := "Author PDF resist.pdf (SHA-256 76f593c1), §2, printed and PDF p. 6" }
  ]
  theorems := [Cslib.Probability.MarkovChain.commuteTime_randomWalk_eq_mul_effectiveResistance]
  review := .agentReviewed
  reviewNote := "chandra-source-check (Copilot research agent in a separate context, not human \
    review) checked the simple-graph case on 2027-01-01 at commit \
    cb94a767992546c6c658e26756f9fc307d6e1578 against the author PDF resist.pdf, §2 p. 6 \
    (SHA-256 76f593c14de03faf9f2ebc0b9b4014e5b8e352d2df1eaf0e3ed464b6a3e961fc). Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/25833#issuecomment-8293913143"
  scope := "Simple-graph case of Theorem 2.1: for every pair of vertices in a finite connected \
    simple graph with a one-ohm resistor on each edge, commute time is exactly twice the edge \
    count times the unit-current voltage drop. This does not cover parallel edges, weighted \
    networks (LevinPeres2017 Proposition 10.7), or the resistance-based cover-time estimates."
