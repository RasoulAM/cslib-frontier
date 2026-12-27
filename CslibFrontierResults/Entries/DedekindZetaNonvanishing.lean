/-
Copyright (c) 2026 Abdulrahman Diaa, Axiom Math, The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Axiom Math, The FLT Project
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.Nonvanishing

open Cslib.ForMathlib.NumberTheory.DedekindZeta

/-!
# Collected results: unconditional non-vanishing of Dedekind zeta on Re(s) = 1
-/

register_result "dedekind-zeta-nonvanishing" where
  title := "Unconditional non-vanishing of the Dedekind zeta function on Re(s) = 1"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem := "Part II, Introduction, fact 2 (ζ_K(s) ≠ 0 on Re(s) = 1, s ≠ 1) and fact 1 \
        (continuation holomorphic away from a simple pole at s = 1 in Re(s) > 1 - 1/[K:ℚ])",
      locator := "Math. Ann. 56 (1903), Part II, Introduction, facts 1 and 2, p. 666 \
        (PDF p. 23)" }
  ]
  theorems := [
    exists_zetaContinuation_ne_zero_of_re_eq_one,
    dedekindZeta_continuation_ne_zero_of_re_eq_one
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent six-point source check by coordinator-codex-edemaine, outside the \
    authoring fleet. Landau1903, Part II, Introduction, facts 1 and 2, p. 666 \
    (GDZ PDF p. 23, SHA-256 d893fa8837a60f9409293cc28372d6e255417ed82e23c5541fd736c2cd7b618d). \
    https://github.com/cslib-community/cslib-frontier/pull/21084#issuecomment-7975172210 \
    Attribution rechecked at 013774c48415db11b985d36520ea6e289040d005. \
    https://github.com/cslib-community/cslib-frontier/pull/21084#pullrequestreview-6523363573"
  scope := "For any number field K, exists_zetaContinuation_ne_zero_of_re_eq_one composes \
    zetaContinuation with dedekindZeta_extension_ne_zero_of_re_eq_one to obtain a meromorphic \
    continuation f : ℂ → ℂ of NumberField.dedekindZeta K that is holomorphic on {1}ᶜ, \
    meromorphic at 1 with entire g agreeing with (s - 1) * f s away from 1 and nonzero residue \
    g 1 = (NumberField.dedekindZeta_residue K : ℂ) ≠ 0 (hence nonzero on a punctured \
    neighborhood of 1 and genuinely discontinuous at 1), and satisfies f s ≠ 0 for every s with \
    s.re = 1 and s ≠ 1. Non-vanishing on Re(s) = 1 (s ≠ 1) matches Landau1903 Part II, \
    Introduction, fact 2 (p. 666 / PDF p. 23), and the simple pole at s = 1 matches Landau1903 \
    Part II, Introduction, fact 1 (p. 666 / PDF p. 23, which states continuation holomorphic \
    away from a simple pole at s = 1 in Re(s) > 1 - 1/[K:ℚ]). As additional conclusions beyond \
    Landau1903 facts 1 and 2, Hecke1917Zeta (via zetaContinuation) supplies the whole-plane \
    meromorphic continuation to ℂ, and Mathlib's class number formula \
    (NumberField.dedekindZeta_residue) supplies the exact residue identification \
    g 1 = (NumberField.dedekindZeta_residue K : ℂ). \
    dedekindZeta_continuation_ne_zero_of_re_eq_one proves the same Re(s) = 1 non-vanishing for \
    any extension holomorphic on {1}ᶜ."
