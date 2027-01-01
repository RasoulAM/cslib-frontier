/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.Permanent.BipartiteMatching

/-!
# Collected results: JSV bipartite-matching activity and ideal-weight inequalities
-/

register_result "jsv-bipartite-matching-inequalities" where
  title := "Jerrum-Sinclair-Vigoda bipartite-matching activity and ideal-weight inequalities"
  topic := "probability"
  sources := [
    { paper := JerrumSinclairVigoda2004,
      theorem := "Section 4 Lemma 6(i)--(ii) and Corollary 7(i)--(iii)",
      locator := "ECCC TR00-079 (dated 19 July 2000, published 21 September 2000, 22 pp., \
        SHA-256 da63ce7399ffd5e2ace4c068bee247f9d487f09c949f97b1afba83c61a2f6028; full-proof \
        preprint of J. ACM 51(4):671--697, 2004, DOI 10.1145/1008731.1008738; paywalled JACM \
        PDF not opened): Section 4 Lemma 6(i)--(ii) pp. 13--14, Corollary 7(i)--(iii) p. 14" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.Permanent.mul_totalNearActivity_le_totalPerfectActivity,
    Cslib.Probability.MarkovChain.Permanent.mul_totalNearActivity_mul_le_totalPerfectActivity_mul,
    Cslib.Probability.MarkovChain.Permanent.le_idealWeight,
    Cslib.Probability.MarkovChain.Permanent.mul_idealWeight_le_idealWeight_mul,
    Cslib.Probability.MarkovChain.Permanent.mul_le_idealWeight_mul
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.Permanent.totalPerfectActivity_eq_permanent,
    Cslib.Probability.MarkovChain.Permanent.exists_inj_near_pair_to_perfect_near
  ]
  review := .recorded
  reviewNote := "Recorded against the open-access full-proof preprint ECCC TR00-079 (dated \
    19 July 2000, published 21 September 2000, 22 pp., \
    https://eccc.weizmann.ac.il/report/2000/079/, SHA-256 \
    da63ce7399ffd5e2ace4c068bee247f9d487f09c949f97b1afba83c61a2f6028; also matching the STOC 2001 \
    author copy perm2.pdf, SHA-256 \
    86c8b21170e89da3eccead880f5ea2fb44c9853b7b39660d9c4c9ebdd088e9a3, one-to-one on theorem, \
    lemma, and corollary numbering), as documented in manual/sources/jsv-permanent.md. The \
    paywalled JACM 2004 PDF (J. ACM 51(4):671--697, 2004, DOI 10.1145/1008731.1008738) was not \
    opened. Not yet separately human-reviewed."
  scope := "Complete bipartite graph K_{n,n} (Fin n × Fin n) with real edge activities \
    lam : Fin n → Fin n → ℝ, perfect matchings perfectMatchings n (totalPerfectActivity lam = \
    (Matrix.of lam).permanent via totalPerfectActivity_eq_permanent), near-perfect matchings \
    nearPerfectMatchings n u v with holes (u, v), and ideal hole weights idealWeight lam u v = \
    totalPerfectActivity lam / totalNearActivity lam u v (ECCC TR00-079 Section 3, Eq. (1), \
    p. 8). Lemma 6(i)--(ii) (mul_totalNearActivity_le_totalPerfectActivity, \
    mul_totalNearActivity_mul_le_totalPerfectActivity_mul, via the activity-preserving injection \
    exists_inj_near_pair_to_perfect_near) hold for all nonnegative edge activities \
    (∀ i j, 0 ≤ lam i j). Corollary 7(i)--(iii) (le_idealWeight, \
    mul_idealWeight_le_idealWeight_mul, mul_le_idealWeight_mul) hold for all strictly positive \
    edge activities (∀ i j, 0 < lam i j), ensuring strictly positive totalNearActivity lam u v \
    denominators. Purely mathematical combinatorial foundation (standard Lean axioms only); does \
    not include the JSV Markov chain transitions, canonical-path congestion, mixing bound, or \
    permanent FPRAS."
