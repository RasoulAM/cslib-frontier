/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Gradel
public import CslibFrontier.Logics.SecondOrder.Horn.BitElimination

/-!
# BIT-free Grädel characterizations of polynomial time

On canonically ordered finite structures (`Fin n` with `2 ≤ n`),
`Ordered.hornDefinable_iff_encodedLanguage_mem_P` in
`CslibFrontier.Computability.Complexity.Gradel` characterizes native `P` over the full ordered
successor vocabulary `Ordered.language (Ordered.succLanguage L)` (which includes `≤`, `BIT`, `0`,
`1`, `max`, and `succ`).

This module removes built-in `BIT` (and unnecessary numeric symbols), establishing both BIT-free
forms of Grädel's capture theorem for native `P` under the exact source-only encoding
`encStructure` and universe-size convention (`2 ≤ n`, rejecting malformed relation tables and
universes of size `0` or `1`) of `CslibFrontier.Computability.Complexity.Gradel`:

* **Quantifier-free successor-plus-endpoints form ([Gradel2007, Exercise 3.2.20]; [Gradel1992]):**
  `SuccHornDefinable` uses quantifier-free SO∃-Horn over `succEndpointLanguage L`
  (`(L, succ, 0, max)`, without built-in `BIT`, `≤`, or `1`).
* **Order-only first-order-guard form ([Gradel2007, Theorem 3.2.18]):** `OrderHornDefinable` uses
  SO∃-Horn with arbitrary first-order guards over the canonical order-only vocabulary
  `orderLanguage L` (`(L, ≤)`, shared directly with
  `CslibFrontier.Logics.FirstOrder.Ordered.BitElimination.LFP`).

Both equivalences follow from `Cslib.Logic.ESO.Horn.Sentence.elimBit` and
`Cslib.Logic.ESO.Horn.Sentence.toOrderOnly` in
`CslibFrontier.Logics.SecondOrder.Horn.BitElimination` (building on
`CslibFrontier.Logics.FirstOrder.Ordered.BitReachability` from PR #23642) composed with
`Cslib.Logic.FO.Ordered.hornDefinable_iff_encodedLanguage_mem_P`.

## Main definitions

* `Cslib.Logic.FO.Ordered.SuccHornDefinable`: definability by one quantifier-free SO∃-Horn
  sentence over `succEndpointLanguage L` (`(L, succ, 0, max)` without `BIT`, `≤`, or `1`).
* `Cslib.Logic.FO.Ordered.OrderHornDefinable`: definability by one SO∃-Horn sentence with
  first-order guards over `orderLanguage L` (`(L, ≤)` without `BIT`, successor, or constants).

## Main results

* `Cslib.Logic.FO.Ordered.succHornDefinable_iff_hornDefinable`,
  `Cslib.Logic.FO.Ordered.orderHornDefinable_iff_hornDefinable`: equivalence of both BIT-free
  SO∃-Horn fragments with `HornDefinable` on `Fin n` (`2 ≤ n`).
* `Cslib.Logic.FO.Ordered.succHornDefinable_iff_encodedLanguage_mem_P`: **Grädel's theorem
  (BIT-free successor-plus-endpoints form)**: quantifier-free SO∃-Horn over `(L, succ, 0, max)`
  captures native `P` under `encStructure`.
* `Cslib.Logic.FO.Ordered.orderHornDefinable_iff_encodedLanguage_mem_P`: **Grädel's theorem
  (BIT-free order-only form)**: SO∃-Horn with first-order guards over `(L, ≤)` captures native
  `P` under `encStructure`.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], Theorem 3.2.18
  (p. 148) for SO∃-Horn over ordered structures without `BIT`, and Exercise 3.2.20 (p. 148) for
  quantifier-free SO∃-Horn over successor and endpoint constants without `BIT`.
* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992],
  for quantifier-free SO∃-Horn on successor structures. Section and theorem locators are
  unverified.
* [N. Immerman, *Languages That Capture Complexity Classes*][Immerman1987], Lemma 3.2 (background
  on defining `BIT` from successor via reachability; used through `BitReachability` from PR #23642).
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity

variable {L : Language}

/-- An ordered query is `SuccHornDefinable` when one quantifier-free SO∃-Horn sentence over
`succEndpointLanguage L` (`(L, succ, 0, max)`, without built-in `BIT`, `≤`, or `1`) defines it
on every canonical ordered structure (`Fin n`, `2 ≤ n`). This is the quantifier-free successor
fragment of [Gradel2007, Exercise 3.2.20] and [Gradel1992]. -/
@[expose] def SuccHornDefinable (K : Query L) : Prop :=
  ∃ Φ : ESO.Horn.Sentence (succEndpointLanguage L),
    Φ.IsQF ∧ ∀ M : Structure L, M ∈ K ↔ Φ.Realize M

/-- An ordered query is `OrderHornDefinable` when one SO∃-Horn sentence with arbitrary
first-order guards over `orderLanguage L` (`(L, ≤)`, without built-in `BIT`, successor, or
constants) defines it on every canonical ordered structure (`Fin n`, `2 ≤ n`). This is the
order-only fragment of [Gradel2007, Theorem 3.2.18]. -/
@[expose] def OrderHornDefinable (K : Query L) : Prop :=
  ∃ Φ : ESO.Horn.Sentence (orderLanguage L),
    ∀ M : Structure L, M ∈ K ↔ Φ.Realize M

/-- **BIT elimination for quantifier-free SO∃-Horn:** quantifier-free SO∃-Horn over
`(L, succ, 0, max)` defines the same ordered queries on `Fin n` (`2 ≤ n`) as `HornDefinable`
over `language (succLanguage L)`. -/
theorem succHornDefinable_iff_hornDefinable {K : Query L} :
    SuccHornDefinable K ↔ HornDefinable K := by
  constructor
  · rintro ⟨Φ, _, hΦ⟩
    exact HornDefinable.of_succSentence (Φ.mapGuards (succEndpointToOrdered L).onFormula) fun M =>
      (hΦ M).trans (Φ.realize_mapGuards _ (fun _ _ => LHom.realize_onFormula _ _)).symm
  · rintro ⟨Φ, hqf, hΦ⟩
    exact ⟨Φ.elimBit, Φ.isQF_elimBit, fun M => (hΦ M).trans (Φ.realize_elimBit hqf).symm⟩

/-- **Order-only SO∃-Horn coincides with `HornDefinable`:** arbitrary first-order guards over
`(L, ≤)` (without `BIT`, successor, or constants) define the same ordered queries on `Fin n`
(`2 ≤ n`) as `HornDefinable`. -/
theorem orderHornDefinable_iff_hornDefinable {K : Query L} :
    OrderHornDefinable K ↔ HornDefinable K := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact HornDefinable.of_sentence (Φ.mapGuards (orderInclusion L).onFormula) fun M =>
      (hΦ M).trans (Φ.realize_mapGuards _ (fun _ _ => LHom.realize_onFormula _ _)).symm
  · intro hK
    obtain ⟨Φ, _, hΦ⟩ := succHornDefinable_iff_hornDefinable.mpr hK
    exact ⟨Φ.toOrderOnly, fun M => (hΦ M).trans Φ.realize_toOrderOnly.symm⟩

/-- **Grädel's theorem (BIT-free successor-plus-endpoints form, [Gradel2007, Exercise 3.2.20] /
[Gradel1992]):** on canonically ordered finite structures (`Fin n`, `2 ≤ n`), an ordered query
is `SuccHornDefinable` (quantifier-free SO∃-Horn over `(L, succ, 0, max)` with no built-in
`BIT`, `≤`, or `1`) if and only if its source-only encoded language under `encStructure` belongs
to native polynomial time `P`. -/
theorem succHornDefinable_iff_encodedLanguage_mem_P [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    SuccHornDefinable K ↔ K.encodedLanguage v ∈ P encStructure :=
  succHornDefinable_iff_hornDefinable.trans (hornDefinable_iff_encodedLanguage_mem_P v K)

/-- **Grädel's theorem (BIT-free order-only form, [Gradel2007, Theorem 3.2.18]):** on canonically
ordered finite structures (`Fin n`, `2 ≤ n`), an ordered query is `OrderHornDefinable` (SO∃-Horn
with first-order guards over `(L, ≤)` and no built-in `BIT`, successor, or constants) if and only
if its source-only encoded language under `encStructure` belongs to native polynomial time `P`. -/
theorem orderHornDefinable_iff_encodedLanguage_mem_P [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    OrderHornDefinable K ↔ K.encodedLanguage v ∈ P encStructure :=
  orderHornDefinable_iff_hornDefinable.trans (hornDefinable_iff_encodedLanguage_mem_P v K)

end Cslib.Logic.FO.Ordered
