/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.LSystem.Basic
import CslibFrontier.Computability.Languages.D0L.Decidable

/-!
# Collected results: decidability of D0L sequence equivalence
-/

register_result "d0l-sequence-equivalence-decidable" where
  title := "Decidability of the D0L sequence equivalence problem"
  topic := "computability"
  sources := [
    { paper := CulikFris1977, theorem := unverified, locator := unverified },
    { paper := KariRozenbergSalomaa1997, theorem := unverified,
      locator := "Volume 1, Chapter 5, Section 4.2" },
    { paper := Honkala2000, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.computablePred_d0lSeqEquiv,
    Cslib.Language.computablePred_seqEquiv_fin,
    Cslib.Language.D0LSeqEquivProblem.decide_eq_true_iff,
    Cslib.Language.D0LSystem.decideSeqEquiv_eq_true_iff
  ]
  corollaries := [Cslib.Language.D0LSystem.exists_langEquiv_not_seqEquiv]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): none of \
    CulikFris1977 (DOI 10.1016/S0019-9958(77)90512-5), KariRozenbergSalomaa1997 (DOI \
    10.1007/978-3-642-59136-5_5, Vol. 1 Ch. 5 Section 4.2), or Honkala2000 (DOI \
    10.1016/S0304-3975(00)00158-4) could be retrieved and read directly (ScienceDirect returned \
    HTTP 403 and SpringerLink is paywalled). Line-by-line inspection of all Lean definitions, \
    theorems, encodings, and boundary witnesses across LSystem/Basic.lean, D0L/Algebraic.lean, and \
    D0L/Decidable.lean found no internal Lean defects."
  scope := "Finite-alphabet D0L systems defined over Language.Hom with erasing rules permitted. \
    Sequence equivalence (G₁.SeqEquiv G₂, pointwise equality at every iterate of G.morphism on \
    G.axiomWord) is formalized separately from language equivalence (G₁.LangEquiv G₂) and shown \
    strictly stronger by exists_langEquiv_not_seqEquiv. Both formal recursion-theoretic \
    decidability (ComputablePred uniformly across all finite alphabets and for every fixed Fin k) \
    and computable Boolean decision procedures / Decidable instances for arbitrary \
    [Fintype α] [DecidableEq α] are proved via Honkala's Hilbert-basis ideal-stabilization method \
    over a faithful 2x2 integer matrix representation of free monoids. Internal theorem numbers \
    in CulikFris1977, KariRozenbergSalomaa1997, and Honkala2000 were not inspected firsthand."
