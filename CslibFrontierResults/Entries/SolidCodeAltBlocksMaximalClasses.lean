/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidAltBlocksMaximalClasses

/-!
# Collected results: classes of maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`

Finiteness, regularity, recursiveness and product decomposition of the maximal solid codes in
`0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` (Theorems 11.10(1)–(4), 11.10(6) and 11.11).
-/

register_result "maximal-solid-codes-two-or-four-blocks-classes" where
  title := "Finite, regular and context-free maximal solid codes in 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺; C = PS"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorems 11.10(1)–(3) and 11.11",
      locator := "Section 11, pp. 594–595" }
  ]
  theorems := [
    Cslib.Language.finite_iff_of_nonExtendableType_holds,
    Cslib.Language.isRegular_iff_of_maximal_isSolid,
    Cslib.Language.infinite_setOf_maximal_isSolid_infinite_isRegular,
    Cslib.Language.infinite_setOf_maximal_isSolid_isContextFree_not_isRegular,
    Cslib.Language.exists_eq_image2_of_maximal_isSolid
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-solid-classes-22631 checked Jürgensen and Konstantinidis, Codes \
    (Springer, 1997), printed pp. 594–595. coordinator-codex-edemaine verified that the check \
    carries forward to the declarations landed in commit d473de964b. See the source check and \
    its carry-forward at \
    https://github.com/cslib-community/cslib-frontier/pull/22631#issuecomment-8080048870 and \
    https://github.com/cslib-community/cslib-frontier/pull/22830#issuecomment-8119536803"
  scope := "For letters `a`, `b` (the source's `0`, `1`; a maximal code here forces `a ≠ b`) \
    and `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` of type `τ` (Theorem 11.8, `τ.Holds (N, f, g)`; in 11.10(1) the \
    maps `f`, `g` give the words of `C` as in Lemma 11.1(3)): Theorem 11.10(1), `C` is finite \
    iff `τ` is `O` or `FF` (for every such `C`, maximal or not); Theorem 11.10(2), a maximal \
    solid code `C` is regular (Mathlib's `Language.IsRegular`) iff `τ ≠ II` (the type is \
    determined by the sets `N_k`, so any `f`, `g` witnessing it may be used); the \
    first sentence of Theorem 11.10(3) is the contrapositive of (2) and is not stated \
    separately; the \"moreover\" parts of (2) and (3), over the alphabet `{a, b}`: infinitely \
    many infinite regular, and infinitely many context-free (Mathlib's \
    `Language.IsContextFree`) non-regular, maximal solid codes in `a⁺b⁺a⁺b⁺`, with the \
    examples `{a b^j a^i b^m | 0 < j < m, 0 < i}` (type `IF`) and \
    `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}` (type `II`), which are not in the \
    source; Theorem 11.11, an infinite maximal solid code `C` is `PS` (`Set.image2 (· ++ ·)`) \
    for a suffix-free `P ⊆ a⁺b⁺` and a prefix-free `S ⊆ a⁺b⁺`, infinite or finite by type as \
    stated. Theorems 11.10(2) and 11.11 hold over any alphabet (over a larger one there is no \
    such maximal code). Theorem 11.10(4) and (6) are the entry \
    maximal-solid-codes-two-or-four-blocks-recursive; not formalized: Theorem 11.10(5) \
    (context-sensitive codes). The chapter credits \
    Theorems 11.10 and 11.11 to its reference [55] and gives no proofs; the proofs here are \
    original, and [55] was not consulted."

register_result "maximal-solid-codes-two-or-four-blocks-recursive" where
  title := "Recursive and non-r.e. maximal solid codes in 0⁺1⁺0⁺1⁺"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.10(4) and (6)",
      locator := "Section 11, pp. 594–595" }
  ]
  theorems := [
    Cslib.Language.tfae_computable_of_maximal_isSolid,
    Cslib.Language.exists_maximal_isSolid_not_rePred
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    coordinator-codex-edemaine at bc2da4449f1a08b886ab1d9ae8de8fe52377f72f \
    (https://github.com/cslib-community/cslib-frontier/pull/23887#pullrequestreview-6567549257) \
    against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan SHA-256 \
    10c9ada5…a83bab), printed pp. 593–595, Theorems 11.8, 11.9(2b) and 11.10(4), (6): PASS. \
    Earlier separate-context author-fleet checks: #23887 issuecomment-8151356241 and -8184135313."
  scope := "For letters `a`, `b` (the source's `0`, `1`) of an alphabet with a `Primcodable` \
    instance: Theorem 11.10(4), if `C = {a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}` is a \
    maximal solid code (Mathlib's `Maximal IsSolid C`), then `φ` is computable (Mathlib's \
    `Computable`, the source's \"recursive\") iff `γ` is computable iff `C` is recursively \
    enumerable (`REPred`) iff `C` is recursive (`ComputablePred`), as a `List.TFAE`. \
    Solidity alone makes the exponents positive, so `C ⊆ a⁺b⁺a⁺b⁺` is not assumed. The \
    source's standing assumption that `C` is of type `II` follows from the form of `C`, and \
    its `j, i ∈ ℕ` are read as positive, as in Theorem 11.8; the values `φ(0)`, `γ(0)` do not \
    enter `C` and are arbitrary. Theorem 11.10(6), over the alphabet `{a, b}`: there is a \
    maximal solid code in `a⁺b⁺a⁺b⁺` that is not \
    recursively enumerable, and it is of type `II` and of the form \
    `{a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}` with `γ(i) = min {l > 0 | i < φ(l)}` (the \
    standing assumption of (4)–(6)); the witness `φ(j) = 2j + 1 + [program j halts on input 0]`, \
    `γ(i) = min {l > 0 | i < φ(l)}` is not in the source. Not formalized: Theorem 11.10(5) \
    (infinitely many context-sensitive, non-context-free maximal solid codes), which needs a \
    context-sensitive grammar for a code with a non-linear exponent. The chapter credits \
    Theorem 11.10 to its reference [55] and gives no proof; the proofs here are original, and \
    [55] was not consulted."
