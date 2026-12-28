/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.HadamardPowerSeries

/-!
# Hadamard Three Circles Theorem and Extremal Power Series Bounds
-/

register_result "hadamard-three-circles" where
  title := "Hadamard's Three Circles Theorem on complex annuli"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1896, theorem := "Three Circles Theorem",
      locator := "Bull. Soc. Math. France 24, pp. 186–187 (1896)" },
    { paper := DeNadimpalliServedio2020, theorem := "Theorem 12",
      locator := "arXiv:2012.12216v1, §2.2 (conference: Theorem 11)" }
  ]
  theorems := [Cslib.Analysis.hadamard_three_circles_rpow, Cslib.Analysis.hadamard_three_circles]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Hadamard (BSMF \
    24, 1896, pp. 186-187, NUMDAM scan) and De, Nadimpalli, and Servedio (arXiv:2012.12216v1, §2.2 \
    Theorem 12, p. 10; ITCS 2021 LIPIcs 185:69, Theorem 11, p. 69:8): verified both sources and \
    locators against hadamard_three_circles_rpow and hadamard_three_circles in \
    HadamardPowerSeries.lean, including boundary zero-value handling. Pinned source: \
    https://www.numdam.org/article/BSMF_1896__24__184_1.pdf (Bull. Soc. Math. France 24, 1896, pp. \
    186-187; SHA-256 ad2e8503ffde6ca7) and https://arxiv.org/pdf/2012.12216v1.pdf \
    (arXiv:2012.12216v1; SHA-256 e388bc4e05ac6b9a) / ITCS 2021 LIPIcs 185:69 (SHA-256 \
    e5c2101f3d6780fe)."
  scope := "Pointwise annular formulation derived from Mathlib's Hadamard Three Lines Theorem \
    via the exponential strip map; provides both the multiplicative form (handling zero values \
    without Real.log 0 junk) and the logarithmic form."

register_result "extremal-power-series-sup-bounds" where
  title := "Sharp Θ(1 / (log M)^2) [0, 1] sup-norm bounds for bounded-length power series"
  topic := "complex analysis"
  sources := [
    { paper := DeNadimpalliServedio2020, theorem := "Lemma 13 and Claim 14",
      locator := "arXiv:2012.12216v1, §3 and Appendix A, pp. 33–34 \
        (conference: Lemma 12, Claim 13)" }
  ]
  theorems := [Cslib.Analysis.power_series_sup_lower_bound_exists,
               Cslib.Analysis.best_possible_power_series]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against De, \
    Nadimpalli, and Servedio (arXiv:2012.12216v1, §3 pp. 10-12 and Appendix A pp. 33-34; ITCS 2021 \
    LIPIcs 185:69, Lemma 12 p. 69:9 and Claim 13 p. 69:10): verified both Lemma 13 / Lemma 12 and \
    Claim 14 / Claim 13 statements, parameters (M >= 3/2, c_0 = 0, c_1 = 1), and absolute-value \
    bound in Appendix A against power_series_sup_lower_bound_exists and best_possible_power_series \
    in HadamardPowerSeries.lean. Pinned source: https://arxiv.org/pdf/2012.12216v1.pdf \
    (arXiv:2012.12216v1, Dec 2020; SHA-256 e388bc4e05ac6b9a) and \
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.69/\
    LIPIcs.ITCS.2021.69.pdf \
    (ITCS 2021 LIPIcs 185:69; SHA-256 e5c2101f3d6780fe)."
  scope := "Lower bound proves existence of a universal constant c₀ > 0 and witness t ∈ [0, 1] \
    with |∑ c_i t^i| ≥ c₀ / (log M)^2 for complex power series with c 0 = 0, c 1 = 1, and \
    ∑ ‖c_i‖ ≤ M (M ≥ 3/2). Upper bound constructs matching real polynomials via products of \
    rescaled Chebyshev polynomials, including the absolute-value bound from Appendix A."
