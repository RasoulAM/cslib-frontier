/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidAltBlocksMaximalBinary

/-!
# Collected results: maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`

The characterization of the maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` over `{0, 1}`
(Theorem 11.9).
-/

register_result "maximal-solid-codes-two-or-four-blocks" where
  title := "Maximal solid codes in 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺ over {0, 1}"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.9",
      locator := "Section 11, pp. 593–594" }
  ]
  theorems := [
    Cslib.Language.maximal_isSolid_iff_of_subset_twoOrFourBlocks,
    Cslib.Language.NonExtendableType.solidityCondition_of_maximalHolds
  ]
  corollaries := [
    Cslib.Language.NonExtendableType.maximalHolds_of_maximal
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-solid-classes-22631 checked Jürgensen and Konstantinidis, Codes \
    (Springer, 1997), printed pp. 592–595. See the source check and its carry-forward at \
    https://github.com/cslib-community/cslib-frontier/pull/22631#issuecomment-8080048870 and \
    https://github.com/cslib-community/cslib-frontier/pull/22631#pullrequestreview-6519939069"
  scope := "For distinct letters `a`, `b` (the source's `0`, `1`) that are the only letters of \
    the alphabet and `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` (`twoOrFourBlocks`): `C` is a maximal solid code \
    (Mathlib's `Maximal IsSolid C`) iff there are `f`, `g` as in Lemma 11.1 such that \
    `(N, f, g)` is of one of the types `O`, `FF`, `II`, `IF`, `FI` of Theorem 11.8 \
    (`NonExtendableType.Holds`) and satisfies the corresponding conditions (2a)–(2d) of \
    Theorem 11.9 (`NonExtendableType.MaximalHolds`, with the monotonicity clauses \
    `ShapeMapsMonotone`); the last paragraph of Theorem 11.9 (these conditions imply \
    `Sol(N, f, g)`) is `NonExtendableType.solidityCondition_of_maximalHolds`. \
    Interpretations: \"increasing\" is read as non-decreasing, as the source itself requires: \
    the finite limits `g₁(j, l) → m` in (2c) and `f₁(l, i) → n` in (2d) are impossible for \
    strictly increasing maps, and the remark on p. 594 gives type-`FF` codes with `n = 2` and \
    `m = k`, where `f₁` takes values in `{1, 2}` on `k - 1` values of `j`, so for `k ≥ 4` it is \
    not strictly increasing (the strict reading \
    also fails for type `II`, with `f₁(j, i) = ⌈j / 2⌉` and `g₁(j, i) = 2i + 1`); \
    \"`g₁(j, i) = min G_i`\" is `IsLeast`; the clause that `f₁` and `g₁` \"determine each other \
    uniquely\" is what the `min` formulas express and is not a separate condition; the \
    hypothesis `C ≠ ∅` is not needed. The chapter credits Theorem 11.9 to its reference [55] and \
    gives no proof; the proof here is original, and [55] was not consulted. The remark after \
    the theorem (the dual formula for `f₁`, and the sizes of type-`O` and type-`FF` codes) is \
    not formalized."
