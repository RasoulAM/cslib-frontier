/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.SmallDB

/-!
# Collected results: the SmallDB algorithm (Blum–Ligett–Roth)
-/

register_result "vadhan2016-smalldb" where
  title := "The SmallDB algorithm answers exponentially many counting queries via a small \
    synthetic dataset"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 4.1 Theorem 4.1",
      locator := "August 9, 2016 tutorial manuscript, §4.1, printed pp. 26–28 (PDF pp. 27–29)" }
  ]
  theorems := [
    Cslib.Privacy.smallDB_cube_root_accuracy
  ]
  corollaries := [
    Cslib.Privacy.exists_synthetic_dataset_approx,
    Cslib.Privacy.pointwiseSensitivity_smallDBUtility,
    Cslib.Privacy.differentiallyPrivate_smallDB,
    Cslib.Privacy.smallDB_accuracy_of_size
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) by tholop-source-20469 on PR #20469 at commit f9e1c6de85bc \
    (https://github.com/cslib-community/cslib-frontier/pull/20469#issuecomment-7965864045): \
    SOURCE PASS against Salil Vadhan, The Complexity of Differential Privacy, August 9, 2016 \
    tutorial manuscript PDF (SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §1.2–§1.4 printed pp. 4–6 \
    / PDF pp. 5–7 and §4.1 Theorem 4.1 printed pp. 26–28 / PDF pp. 27–29), opening queryAvg, \
    smallDBUtility, smallDB, exponentialMechanism, PointwiseSensitivity, optUtility, \
    HammingAdjacent, and DifferentiallyPrivate; 2017 Springer chapter and Blum–Ligett–Roth [14] \
    not directly inspected."
  scope := "Discrete PMF mechanism smallDB releasing a finite synthetic dataset y : Fin m → X via \
    exponentialMechanism over [0, 1]-valued counting queries q : Q → X → ℝ under HammingAdjacent. \
    Proves exact (ε, 0)-DP (matching Dwork–Roth scaling, avoiding the manuscript's 2ε factor) and \
    explicit unconditional error 2 α + 2 (ln |X| + ln (1 / β)) / (ε |ι|) with \
    α = ((ln (2 |Q|) · ln |X|) / (ε |ι|)) ^ (1 / 3) and (m : ℝ) ≤ ln (2 |Q|) / (2 α²) + 1 \
    (witnessed in the proof by ⌊ln (2 |Q|) / (2 α²)⌋₊ + 1) for all |ι| ≥ 1, |Q| ≥ 1, |X| ≥ 2, \
    ε > 0, and β > 0. The VC-dimension refinement mentioned in the remark below Theorem 4.1 is \
    not formalized here."
