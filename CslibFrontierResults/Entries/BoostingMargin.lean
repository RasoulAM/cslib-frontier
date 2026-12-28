/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Boosting.Margin
import CslibFrontier.MachineLearning.Rademacher.ConvexHull
import CslibFrontier.MachineLearning.Rademacher.UniformMargin

/-!
# Collected results: convex-hull Rademacher complexity, uniform margin bounds,
and AdaBoost margin generalization
-/

register_result "rademacher-convex-hull-invariance" where
  title := "Rademacher complexity is invariant under taking convex hulls"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018, theorem := "Lemma 7.4",
      locator := "§7.3.3, printed p. 157 (PDF p. 174)" },
    { paper := ShalevShwartzBenDavid2014, theorem := "Lemma 26.7",
      locator := "§26.1, printed p. 380 (PDF p. 380)" }
  ]
  theorems := [
    Cslib.MachineLearning.rademacherAverage_convexHull,
    Cslib.MachineLearning.empiricalRademacherComplexity_convexHull,
    Cslib.MachineLearning.rademacherComplexity_convexHull
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MohriRostamizadehTalwalkar2018 (2nd ed., official PDF via https://cs.nyu.edu/~mohri/mlbook/ \
    -> https://www.dropbox.com/s/38p0j6ds5q9c8oe/10290.pdf?dl=1, SHA-256 1a986e0040287866, \
    §7.3.3 Lemma 7.4 printed p. 157 / PDF p. 174) and ShalevShwartzBenDavid2014 (CUP 2014 author \
    PDF via Wayback \
    https://web.archive.org/web/2020id_/https://www.cs.huji.ac.il/~shais/\
    UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf, \
    SHA-256 5ad0c69c922e47e4, §26.1 Lemma 26.7 printed/PDF p. 380): populated verified locator \
    for ShalevShwartzBenDavid2014; all three theorems and scope match both sources."
  scope := "One-sided Rademacher complexity of uniformly bounded vector families and function \
    classes. Every pointwise |f x| ≤ B bound transfers from F to convexHull ℝ F (∑ μ_k = 1; \
    Mohri-Rostamizadeh-Talwalkar eq. (7.12) writes ∑ μ_k ≤ 1), and exact equality \
    R̂_S(conv F) = R̂_S(F) holds on any sample (including empty F). The population form \
    R_m(conv F) = R_m(F) assumes a finite domain Z equipped with a discrete PMF."

register_result "uniform-rademacher-margin-bound" where
  title := "Uniform-in-margin Rademacher generalization bounds"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018, theorem := "Theorem 5.9",
      locator := "§5.4, p. 96, eqs. (5.41)-(5.42)" },
    { paper := KoltchinskiiPanchenko2002, theorem := "Theorem 2",
      locator := "§2, arXiv:math/0405343 p. 8" }
  ]
  theorems := [
    Cslib.MachineLearning.uniform_rademacherComplexity_margin_bound,
    Cslib.MachineLearning.uniform_empiricalRademacherComplexity_margin_bound
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MohriRostamizadehTalwalkar2018 (2nd ed., official PDF \
    https://www.dropbox.com/s/38p0j6ds5q9c8oe/10290.pdf?dl=1, SHA-256 1a986e0040287866, §5.4 \
    Theorem 5.9 p. 96 / PDF p. 113, eqs. (5.41)-(5.42)) and KoltchinskiiPanchenko2002 \
    (https://arxiv.org/pdf/math/0405343.pdf, SHA-256 d73905b70b313e4e, §2 Theorem 2 p. 8; Annals \
    of Statistics 30(1) journal pagination not checked): populated verified theorem and locator \
    for KoltchinskiiPanchenko2002; verified both theorems including the valid factor-3 repair to \
    Mohri eq. (5.42)."
  scope := "Uniformly bounded real-valued hypothesis classes on a finite domain α with discrete \
    labeled distribution D : PMF (α × Bool) and scale r > 0. Holds simultaneously for all h ∈ H \
    and all margin thresholds ρ ∈ (0, r] via a dyadic union bound with ρₙ = r / 2^(n+1) and \
    telescoping failure budgets δₙ = δ / ((n+1)(n+2)). The data-dependent variant carries \
    3 * √(log (log₂ (2 r / ρ)) / m) + 3 * √(log (4 / δ) / (2 m)) from substituting δₙ into the \
    fixed-ρ bound's 3 * √(log (2 / δₙ) / (2 m)) (Mohri-Rostamizadeh-Talwalkar eq. (5.42) omits \
    the leading factor 3 on the log-log term). Koltchinskii-Panchenko (2002, §2 Theorem 2, \
    arXiv:math/0405343 p. 8; journal pagination not checked) states the two-sided Rademacher \
    counterpart with constant 8 L(φ) / δ and r = 1."

register_result "convex-hull-margin-bound" where
  title := "Fixed-margin Rademacher generalization bound for convex combinations"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018, theorem := "Corollary 7.5",
      locator := "§7.3.3, p. 158, eq. (7.13)" }
  ]
  theorems := [
    Cslib.MachineLearning.Boosting.convexHull_margin_bound
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MohriRostamizadehTalwalkar2018 Corollary 7.5 (Section 7.3.3, p. 158, eq. (7.13)): \
    convexHull_margin_bound matches eq. (7.13) verbatim on uniformly bounded classes over finite \
    domains with standard convexHull (sum mu_k = 1). Pinned source: Mohri, Rostamizadeh & \
    Talwalkar, Foundations of Machine Learning 2nd ed. (MIT Press 2018), author link on \
    https://cs.nyu.edu/~mohri/mlbook/ -> https://www.dropbox.com/s/38p0j6ds5q9c8oe/10290.pdf?dl=1 \
    (SHA-256 1a986e0040287866)."
  scope := "Fixed-ρ margin generalization bound for convexHull ℝ H over a uniformly bounded base \
    class H on a finite domain α with discrete labeled distribution D : PMF (α × Bool), \
    independent of the number of combined hypotheses."

register_result "adaboost-uniform-margin-bound" where
  title := "Uniform-in-margin generalization bounds for convex combinations and AdaBoost"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 5.9, Lemma 7.4, and Corollary 7.6 (fixed-ρ VC bound with uniform-in-ρ \
        remark)",
      locator := "§5.4, p. 96 and §7.3.3, pp. 157-158" },
    { paper := SchapireFreundBartlettLee1998, theorem := "Theorem 2",
      locator := "§2.3, author PDF pp. 9-10" }
  ]
  theorems := [
    Cslib.MachineLearning.Boosting.convexHull_uniform_margin_bound,
    Cslib.MachineLearning.Boosting.convexHull_uniform_empirical_margin_bound,
    Cslib.MachineLearning.Boosting.convexHull_signClass_vc_uniform_margin_bound,
    Cslib.MachineLearning.Boosting.adaBoost_uniform_margin_bound_vc,
    Cslib.MachineLearning.Boosting.adaBoost_generalization_bound_of_edge
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MohriRostamizadehTalwalkar2018 (2nd ed., official PDF \
    https://www.dropbox.com/s/38p0j6ds5q9c8oe/10290.pdf?dl=1, SHA-256 1a986e0040287866, §5.4 \
    Theorem 5.9 p. 96 and §7.3.3 Lemma 7.4 p. 157, Corollary 7.6 and uniform-in-rho remark \
    p. 158, Theorem 7.7 pp. 159-160) and SchapireFreundBartlettLee1998 (author PDF \
    https://www.schapire.net/papers/SchapireFrBaLe98.pdf, SHA-256 da0f8e5f52394255, §2.3 Theorem \
    2 pp. 9-10; Annals of Statistics 26(5) journal pagination not checked): moved journal \
    pagination caveat out of locator into scope/reviewNote; all five theorems verified."
  scope := "Uniform-in-ρ (simultaneous over ρ ∈ (0, r] / (0, 1]) margin generalization bounds over \
    convexHull ℝ H (via Theorem 5.9 + Lemma 7.4, uniform counterpart of Corollary 7.5; \
    convexHull_uniform_empirical_margin_bound carries the repaired factor 3 on \
    √(log (log₂ (2 r / ρ)) / m) matching corrected Mohri eq. (5.42)) and VC margin bounds over \
    convexHull ℝ (signClass C) and AdaBoost's normalizedScore S A T (matching fixed-ρ Corollary \
    7.6, eq. (7.15), upgraded uniformly via the p. 158 remark / Theorem 5.9, where Mohri p. 158 \
    prints a typo 2/δ for 2/ρ, and sharpening Schapire-Freund-Bartlett-Lee Theorem 2's \
    log²(m/d) to log(e m / d); Annals of Statistics journal pagination not checked) for \
    0 < d ≤ m, on finite domains α with deterministic weak learners and independent of T. The \
    end-to-end bound adaBoost_generalization_bound_of_edge combines this with empirical margin \
    decay (Theorem 5 / Theorem 7.7) for ρ ∈ (0, γ] under εₜ ≤ 1/2 - γ (0 < γ < 1/2). Early \
    stopping on εₜ = 0 yields margin +1 everywhere on S; vote ties predict false."

register_result "adaboost-empirical-margin-decay" where
  title := "Exponential decay of AdaBoost's empirical margin distribution"
  topic := "statistical learning"
  sources := [
    { paper := SchapireFreundBartlettLee1998, theorem := "Theorem 5",
      locator := "§3, author PDF p. 12, eq. (11), and p. 15 (simplified edge form)" },
    { paper := MohriRostamizadehTalwalkar2018, theorem := "Theorem 7.7",
      locator := "§7.3.3, pp. 159-160, eq. (7.18)" }
  ]
  theorems := [
    Cslib.MachineLearning.Boosting.marginCount_normalizedScore_le_prod,
    Cslib.MachineLearning.Boosting.marginCount_normalizedScore_le_pow,
    Cslib.MachineLearning.Boosting.marginCount_normalizedScore_le_exp
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    SchapireFreundBartlettLee1998 (author PDF \
    https://rob.schapire.net/papers/SchapireFrBaLe98.pdf, \
    30 pp., SHA-256 da0f8e5f52394255, §3 Theorem 5 p. 12 eq. (11) and p. 15 simplified edge \
    form; Annals of Statistics 26(5) journal pagination not checked) and \
    MohriRostamizadehTalwalkar2018 (2nd ed., official PDF \
    https://www.dropbox.com/s/38p0j6ds5q9c8oe/10290.pdf?dl=1, 505 pp., SHA-256 1a986e0040287866, \
    §7.3.3 Theorem 7.7 pp. 159-160 eq. (7.18)): moved journal pagination caveat out of locator \
    and added p. 15 for Schapire's simplified edge form; all three theorems verified."
  scope := "Empirical margin distribution bounds for AdaBoost's normalizedScore S A T on nonempty \
    finite labelled samples S : Fin m → α × Bool (0 < m) with deterministic weak learners: product \
    form for all ρ < 1 assuming εₜ < 1/2, edge form for ρ ∈ [0, 2 γ], and exponential form \
    exp(-2 γ (γ - ρ) T) for ρ ∈ [0, γ] (recovering exp(-2 γ² T) at ρ = 0), assuming round errors \
    εₜ ≤ 1/2 - γ with 0 < γ < 1/2. Early stopping on εₜ = 0 yields margin +1 everywhere on S. \
    SchapireFreundBartlettLee1998 is pinned to the author PDF (Annals of Statistics journal \
    pagination not checked)."
