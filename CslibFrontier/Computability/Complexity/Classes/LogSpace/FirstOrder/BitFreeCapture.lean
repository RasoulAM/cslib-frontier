/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.DeterministicTransitiveClosure.Converse
public import CslibFrontier.Logics.FirstOrder.Ordered.Successor
import CslibFrontier.Logics.FirstOrder.Ordered.BitElimination.TC

/-!
# BIT-free successor-only captures of L and NL

This module removes the built-in `BIT`, `≤`, `0`, `1`, and `max` numeric vocabulary from the
library's `L = FO(DTC)` and `NL = FO(TC) = FO(positive TC)` capture theorems while keeping the
existing `Ordered.language`-based theorems intact.

The definability predicates `SuccDTCDefinable`, `SuccTCDefinable`, and `SuccPosTCDefinable`
quantify over sentences in `Ordered.succLanguage L = L.sum succSymbols`, whose only logical
relation beyond equality is non-wrapping successor `y = x + 1` on `Fin M.size` (with no built-in
`BIT`, `≤`, `0`, `1`, or `max`). Equivalences with `DTCDefinable`, `TCDefinable`, and
`PosTCDefinable` follow from `Cslib.Logic.FO.Ordered.BitElimination.elimNumericToSucc` (which
lifts the positive three-register BIT test of
`CslibFrontier.Logics.FirstOrder.Ordered.BitReachability` and
`CslibFrontier.Logics.FirstOrder.Ordered.BitReachability.Formula`, merged in PR #23642) and
`Cslib.Logic.FO.Ordered.BitElimination.succToOrdered`.

All capture theorems preserve the exact source-only encoding `encStructure`
(`Query.encodedLanguage`) and the canonical universe-size convention `2 ≤ n`
(`Ordered.Structure.size_ge_two`), rejecting malformed relation tables and universes of size zero
or one.

## Main definitions

* `Cslib.Logic.FO.Ordered.SuccDTCDefinable`: definability by one `FO(DTC)` sentence over the pure
  successor vocabulary `succLanguage L` (no `BIT`, `≤`, `0`, `1`, or `max`).
* `Cslib.Logic.FO.Ordered.SuccTCDefinable`: definability by one `FO(TC)` sentence over
  `succLanguage L`.
* `Cslib.Logic.FO.Ordered.SuccPosTCDefinable`: definability by one `FO(positive TC)` sentence over
  `succLanguage L`.

## Main results

* `Cslib.Logic.FO.Ordered.succDTCDefinable_iff_dtcDefinable`,
  `Cslib.Logic.FO.Ordered.succTCDefinable_iff_tcDefinable`,
  `Cslib.Logic.FO.Ordered.succPosTCDefinable_iff_posTCDefinable`: built-in `BIT`, `≤`, `0`, `1`,
  and `max` add no expressive power to `FO(DTC)`, `FO(TC)`, or `FO(positive TC)` over successor on
  canonical structures `Fin n` with `2 ≤ n`.
* `Cslib.Logic.FO.Ordered.succDTCDefinable_iff_encodedLanguage_mem_L`: `FO(DTC)` over
  `succLanguage L` captures native `L` at `encStructure`.
* `Cslib.Logic.FO.Ordered.succTCDefinable_iff_encodedLanguage_mem_NL`,
  `Cslib.Logic.FO.Ordered.succPosTCDefinable_iff_encodedLanguage_mem_NL`: `FO(TC)` and
  `FO(positive TC)` over `succLanguage L` capture native `NL` at `encStructure`.
* `Cslib.Logic.FO.Ordered.succTCDefinable_iff_succPosTCDefinable`: negated closures add nothing
  over `succLanguage L`.

## References

* [N. Immerman, *Languages That Capture Complexity Classes*][Immerman1987], Lemma 3.2 (defining
  order and BIT from successor), Theorem 3.1 (`NL = FO(positive TC)` over successor, `0`, and
  `max`), and Theorem 4.2 (`L = FO(DTC)` over successor, `0`, and `max`). Here `succLanguage L`
  omits `0` and `max` as well, since both are first-order definable from non-wrapping successor on
  `Fin n` (`2 ≤ n`).
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988],
  Corollary 3 (`FO(positive TC) = FO(TC) = NL`).
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity

/-- One `FO(DTC)` sentence over the BIT-free pure successor vocabulary `succLanguage L` defines the
query uniformly over all canonical structures `Fin n` (`2 ≤ n`). -/
@[expose] def SuccDTCDefinable {L : Language} (K : Query L) : Prop :=
  ∃ φ : Operator.Formula (succLanguage L) TC.shape [] Empty,
    ∀ M : Structure L,
      M ∈ K ↔ φ.Realize (M := M) DTC.interpretation ScopedEnv.empty Empty.elim

/-- One `FO(TC)` sentence over the BIT-free pure successor vocabulary `succLanguage L` defines the
query uniformly over all canonical structures `Fin n` (`2 ≤ n`). -/
@[expose] def SuccTCDefinable {L : Language} (K : Query L) : Prop :=
  ∃ φ : Operator.Formula (succLanguage L) TC.shape [] Empty,
    ∀ M : Structure L,
      M ∈ K ↔ φ.Realize (M := M) TC.interpretation ScopedEnv.empty Empty.elim

/-- One `FO(TC)` sentence over the BIT-free pure successor vocabulary `succLanguage L` whose
closure operators all occur positively defines the query uniformly over all canonical structures
`Fin n` (`2 ≤ n`). -/
@[expose] def SuccPosTCDefinable {L : Language} (K : Query L) : Prop :=
  ∃ φ : Operator.Formula (succLanguage L) TC.shape [] Empty, TC.Positive φ true ∧
    ∀ M : Structure L,
      M ∈ K ↔ φ.Realize (M := M) TC.interpretation ScopedEnv.empty Empty.elim

/-- On canonical structures `Fin n` (`2 ≤ n`), `FO(DTC)` over pure successor `succLanguage L` has
the same expressive power as `FO(DTC)` over the full numeric vocabulary `Ordered.language L`. -/
theorem succDTCDefinable_iff_dtcDefinable {L : Language} (K : Query L) :
    SuccDTCDefinable K ↔ DTCDefinable K := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨BitElimination.succToOrdered φ, fun M => ?_⟩
    exact (hφ M).trans (BitElimination.realize_succToOrdered DTC.interpretation φ _ _).symm
  · rintro ⟨φ, hφ⟩
    refine ⟨BitElimination.elimNumericToSucc φ, fun M => ?_⟩
    exact (hφ M).trans (BitElimination.realize_elimNumericToSucc_dtc φ _ _).symm

/-- On canonical structures `Fin n` (`2 ≤ n`), `FO(TC)` over pure successor `succLanguage L` has
the same expressive power as `FO(TC)` over the full numeric vocabulary `Ordered.language L`. -/
theorem succTCDefinable_iff_tcDefinable {L : Language} (K : Query L) :
    SuccTCDefinable K ↔ TCDefinable K := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨BitElimination.succToOrdered φ, fun M => ?_⟩
    exact (hφ M).trans (BitElimination.realize_succToOrdered TC.interpretation φ _ _).symm
  · rintro ⟨φ, hφ⟩
    refine ⟨BitElimination.elimNumericToSucc φ, fun M => ?_⟩
    exact (hφ M).trans (BitElimination.realize_elimNumericToSucc_tc φ _ _).symm

/-- On canonical structures `Fin n` (`2 ≤ n`), `FO(positive TC)` over pure successor
`succLanguage L` has the same expressive power as `FO(positive TC)` over `Ordered.language L`. -/
theorem succPosTCDefinable_iff_posTCDefinable {L : Language} (K : Query L) :
    SuccPosTCDefinable K ↔ PosTCDefinable K := by
  constructor
  · rintro ⟨φ, hpos, hφ⟩
    refine ⟨BitElimination.succToOrdered φ, (BitElimination.positive_succToOrdered φ true).mpr hpos,
      fun M => ?_⟩
    exact (hφ M).trans (BitElimination.realize_succToOrdered TC.interpretation φ _ _).symm
  · rintro ⟨φ, hpos, hφ⟩
    refine ⟨BitElimination.elimNumericToSucc φ, BitElimination.positive_elimNumericToSucc hpos,
      fun M => ?_⟩
    exact (hφ M).trans (BitElimination.realize_elimNumericToSucc_tc φ _ _).symm

/-- **BIT-free `FO(DTC)` captures `L`** ([Immerman1987], Theorem 4.2 and Lemma 3.2): a single
`FO(DTC)` sentence over `succLanguage L` (without built-in `BIT`, `≤`, `0`, `1`, or `max`) defines
an ordered query on canonical structures `Fin n` (`2 ≤ n`) if and only if its source-only encoded
language at `encStructure` belongs to native `L`. -/
theorem succDTCDefinable_iff_encodedLanguage_mem_L {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    SuccDTCDefinable K ↔ K.encodedLanguage v ∈ Complexity.L encStructure :=
  (succDTCDefinable_iff_dtcDefinable K).trans (dtcDefinable_iff_encodedLanguage_mem_L v K)

/-- **BIT-free `FO(TC)` captures `NL`** ([Immerman1987], Theorem 3.1 and Lemma 3.2; [Immerman1988],
Corollary 3): a single `FO(TC)` sentence over `succLanguage L` (without built-in `BIT`, `≤`, `0`,
`1`, or `max`) defines an ordered query on canonical structures `Fin n` (`2 ≤ n`) if and only if
its source-only encoded language at `encStructure` belongs to native `NL`. -/
theorem succTCDefinable_iff_encodedLanguage_mem_NL {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    SuccTCDefinable K ↔ K.encodedLanguage v ∈ Complexity.NL encStructure :=
  (succTCDefinable_iff_tcDefinable K).trans (tcDefinable_iff_encodedLanguage_mem_NL v K)

/-- **BIT-free `FO(positive TC)` captures `NL`** ([Immerman1987], Theorem 3.1 and Lemma 3.2): a
single positive `FO(TC)` sentence over `succLanguage L` (without built-in `BIT`, `≤`, `0`, `1`, or
`max`) defines an ordered query on canonical structures `Fin n` (`2 ≤ n`) if and only if its
source-only encoded language at `encStructure` belongs to native `NL`. -/
theorem succPosTCDefinable_iff_encodedLanguage_mem_NL {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    SuccPosTCDefinable K ↔ K.encodedLanguage v ∈ Complexity.NL encStructure :=
  (succPosTCDefinable_iff_posTCDefinable K).trans (posTCDefinable_iff_encodedLanguage_mem_NL v K)

/-- **Negated closures add nothing over pure successor** ([Immerman1988], Corollary 3): on
canonical structures `Fin n` (`2 ≤ n`) over a finite relational vocabulary, every `FO(TC)` query
over `succLanguage L` is definable by a positive `FO(TC)` sentence over `succLanguage L`. -/
theorem succTCDefinable_iff_succPosTCDefinable {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    SuccTCDefinable K ↔ SuccPosTCDefinable K :=
  (succTCDefinable_iff_encodedLanguage_mem_NL v K).trans
    (succPosTCDefinable_iff_encodedLanguage_mem_NL v K).symm

end Cslib.Logic.FO.Ordered
