/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.PACLearning.LinearPseudoDimension

/-!
# Collected results: pseudo-dimension of real function spaces and linear/affine classes
-/

register_result "linear-function-space-pseudo-dimension" where
  title := "Pseudo-dimension of real vector spaces of functions and affine or linear classes"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorems 11.6 and 11.7 and Exercise 11.2",
      locator := "Ch. 11, printed pp. 272, 292 (2nd ed. author PDF pp. 289, 309)" }
  ]
  theorems := [
    Cslib.MachineLearning.PACLearning.exists_pseudoShatters_iff_surjective_evalMap,
    Cslib.MachineLearning.PACLearning.pseudoDim_submodule,
    Cslib.MachineLearning.PACLearning.pseudoDim_submodule_eq_top,
    Cslib.MachineLearning.PACLearning.pseudoDim_range_linearMap,
    Cslib.MachineLearning.PACLearning.exists_pseudoShatters_affineLine_iff,
    Cslib.MachineLearning.PACLearning.pseudoDim_range_affineForm,
    Cslib.MachineLearning.PACLearning.pseudoDim_range_homogeneousForm
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet agent primary-source check by \
    reviewer-codex-edemaine-23995-source (posted under @edemaine, 2026-12-28; agent review, \
    not human review, 0 human reviews) at commit e8dd8fed0c5e2436f0527260e3193f5651a52c75: \
    SOURCE PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23995#issuecomment-8160983625). \
    Verified Mohri, Rostamizadeh, and Talwalkar (2nd ed., 2018) Definitions 11.4-11.5, \
    eq. (11.3), Theorems 11.6-11.7 (printed pp. 271-272), and Exercise 11.2 (printed p. 292) \
    against the registered declarations and opened definitions (PseudoShatters, pseudoDim, \
    evalMap, affineLineForm, affineForm, homogeneousForm). All Lean definitions, statements, \
    and proofs in CslibFrontier/ are unchanged since e8dd8fed0c5e2436f0527260e3193f5651a52c75."
  scope := "Arbitrary domain α (finite, infinite, or empty) and arbitrary real function subspace \
    H : Submodule ℝ (α → ℝ). Proves without finite-dimensionality that a finite tuple \
    x : Fin n → α is pseudo-shattered at some threshold vector iff the evaluation map \
    evalMap H x : H →ₗ[ℝ] (Fin n → ℝ) is surjective \
    (exists_pseudoShatters_iff_surjective_evalMap). For finite-dimensional H, establishes \
    pseudoDim (H : Set (α → ℝ)) = (Module.finrank ℝ H : ℕ∞) (Mohri Theorem 11.7); for \
    infinite-dimensional H, proves pseudoDim (H : Set (α → ℝ)) = ⊤, demonstrating sharpness of \
    [FiniteDimensional ℝ H] against Mathlib's finrank = 0 default. Specializes to \
    finite-dimensional linear parameterizations Φ : V →ₗ[ℝ] (α → ℝ) (handling redundant \
    parameterizations via LinearMap.range Φ), affine functions on ℝ (pseudo-shattering iff n ≤ 2 \
    and injective), homogeneous linear functions on Fin d → ℝ (pseudo-dimension d for all d : ℕ, \
    Mohri Exercise 11.2), and affine functions on Fin d → ℝ (pseudo-dimension d + 1 for all \
    d : ℕ, Mohri Theorem 11.6). Threshold convention: equation (11.3) in Mohri et al. uses \
    strict positive tests whereas Lean's PseudoShatters uses weak θ i ≤ h (x i), which yields \
    the exact same shattered finite sets and pseudo-dimension by infinitesimal threshold \
    perturbation across the finitely many sign patterns (cf. exists_pseudoShatters_iff_strict). \
    No surrounding regression bound is covered."
