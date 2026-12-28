/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.OmegaKleeneClosure

/-!
# Closure properties of ω-Kleene closures of language families
-/

register_result "staiger-omega-kleene-closure-afl" where
  title := "Closure properties of ω-Kleene closures of abstract families of languages"
  topic := "automata theory"
  sources := [
    { paper := Staiger1997, theorem := "Theorem 4.1", locator := "Section 4.1, p. 369" }
  ]
  theorems := [
    Cslib.Language.AbstractFamily.omegaKleene_sup,
    Cslib.Language.AbstractFamily.omegaKleene_inf_regular,
    Cslib.Language.AbstractFamily.omegaKleene_homImage_epsFree,
    Cslib.Language.AbstractFamily.omegaKleene_homPreimage,
    Cslib.Language.AbstractFamily.omegaKleene_hmul,
    Cslib.Language.AbstractFamily.omegaKleene_homImage
  ]
  scope := "For any abstract family of finite-word languages `F : Cslib.Language.AbstractFamily` \
    over finite alphabets (closed under union, concatenation, Kleene plus `l * l∗`, ε-free \
    homomorphism, inverse homomorphism, and intersection with regular languages; Ginsburg and \
    Greibach's non-emptiness axiom is omitted since Theorem 4.1 does not need it), the ω-Kleene \
    closure `F.omegaKleene α` over finite inhabited alphabets `α` is closed under union, \
    intersection with ω-regular languages (`Cslib.ωLanguage.IsRegular`), ε-free homomorphism, \
    inverse homomorphism (including erasing homomorphisms), and left multiplication by \
    finite-word languages in `F`. Under the additional hypothesis `F.IsFull` (closure of `F` \
    under arbitrary homomorphisms), `F.omegaKleene` is closed under arbitrary homomorphisms via \
    `Cslib.ωLanguage.homImage h p` (`h(p) ∩ β^ω`, dropping ω-words erased to finite words). \
    Reuses CSLib's `ωLanguage`, `omegaPow`, `HMul`, `Language.Hom`, and \
    `IsRegular.eq_fin_iSup_hmul_omegaPow`."
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    Staiger1997 (Handbook of Formal Languages Vol. 3 Ch. 6, Section 4.1 Theorem 4.1 p. 369, DOI \
    10.1007/978-3-642-59126-6_6) is paywalled on Springer and no open-access copy was found. \
    Line-by-line inspection of all 6 Lean theorems and helper definitions in \
    OmegaKleeneClosure.lean found no internal Lean defects, vacuity, or boundary issues."
