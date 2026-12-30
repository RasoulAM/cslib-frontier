/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.ImmermanVardi
public import CslibFrontier.Logics.FirstOrder.Ordered.BitElimination.LFP
import CslibFrontier.Logics.FirstOrder.Operator.Relabel

/-!
# Order-only (BIT-free) Immerman-Vardi characterization of polynomial time

On canonically ordered finite structures (`Fin n` with `2 ≤ n`),
`Ordered.lfpDefinable_iff_encodedLanguage_mem_P` and
`Ordered.ifpDefinable_iff_encodedLanguage_mem_P` in
`CslibFrontier.Computability.Complexity.ImmermanVardi` characterize native `P` over the full
numeric vocabulary `Ordered.language L` (which includes `≤`, `BIT`, and the constants `0`, `1`,
and `max`).

This module removes `BIT` and the built-in numeric constants `0`, `1`, `max`, establishing the
exact order-only capture theorems `P = FO(LFP, ≤)` and `P = FO(IFP, ≤)` over
`Ordered.orderLanguage L` (the input vocabulary `L` adjoined with only the single binary weak
order relation `≤`). The encoding (`encStructure` applied to `Ordered.Query.encodedLanguage v`)
and the universe size convention (`2 ≤ n`, rejecting malformed relation tables and universes of
size `0` or `1`) match `CslibFrontier.Computability.Complexity.ImmermanVardi` verbatim, and all
existing theorems over `Ordered.language L` remain untouched.

In the forward direction, an order-only sentence pushes into `Ordered.language L` via
`Operator.Formula.mapLHom (orderInclusion L)`. In the reverse direction,
`BitElimination.LFP.elimBitFormula` (building on the three-register reachability construction in
`CslibFrontier.Logics.FirstOrder.Ordered.BitReachability` from PR #23642) eliminates `BIT`, `0`,
`1`, and `max` while preserving syntactic positivity at every nested fixed-point binder. Combining
with the existing `Ordered.lfpDefinable_iff_encodedLanguage_mem_P` and Gurevich-Shelah
(`IFP.exists_lfp_iff_ifp`, `IFP.realize_lfp_eq_ifp`) yields both order-only capture theorems.

## Main definitions

* `Cslib.Logic.FO.Ordered.OrderLFPDefinable`: definability by one checked `FO(LFP)` sentence over
  `orderLanguage L` (`≤` only, no `BIT` and no built-in constants `0`, `1`, `max`).
* `Cslib.Logic.FO.Ordered.OrderIFPDefinable`: definability by one `FO(IFP)` sentence over
  `orderLanguage L` (`≤` only).

## Main results

* `Cslib.Logic.FO.Ordered.Definable.orderLFPDefinable`: ordered first-order definable queries
  (even with `BIT`, `0`, `1`, `max`) are definable in order-only `FO(LFP, ≤)`.
* `Cslib.Logic.FO.Ordered.orderLFPDefinable_iff_lfpDefinable`: on canonical ordered structures
  (`2 ≤ n`), order-only `FO(LFP, ≤)` has the exact same expressive power as
  `FO(LFP, ≤, BIT, 0, 1, max)`.
* `Cslib.Logic.FO.Ordered.orderLFPDefinable_iff_encodedLanguage_mem_P`: order-only Immerman-Vardi
  theorem (`P = FO(LFP, ≤)` without `BIT` or built-in constants) under `encStructure`.
* `Cslib.Logic.FO.Ordered.orderIFPDefinable_iff_orderLFPDefinable`: order-only Gurevich-Shelah
  equivalence (`FO(IFP, ≤) = FO(LFP, ≤)`).
* `Cslib.Logic.FO.Ordered.orderIFPDefinable_iff_encodedLanguage_mem_P`: order-only `FO(IFP, ≤)`
  captures native polynomial time under `encStructure`.

## References

* [N. Immerman, *Relational Queries Computable in Polynomial Time*][Immerman1986], Theorem 1.
* [N. Immerman, *Languages That Capture Complexity Classes*][Immerman1987], Lemma 3.2 (background
  on defining `BIT` from successor by reachability; used through `BitReachability` from PR #23642).
-/

public section

open FirstOrder Language

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity

/-- One checked least-fixed-point sentence over `orderLanguage L` (adjoining only `≤`, with no
`BIT` and no built-in constants `0`, `1`, `max`) defines the query uniformly over all canonically
ordered finite structures (`2 ≤ M.size`). -/
@[expose] def OrderLFPDefinable {L : Language} (K : Query L) : Prop :=
  ∃ φ : LFP.Formula (orderLanguage L) [] Empty,
    ∀ M : Structure L, M ∈ K ↔ φ.Realize (M := M) ScopedEnv.empty Empty.elim

/-- Ordered first-order definability (even with `BIT`, `0`, `1`, `max`) embeds directly into
order-only `FO(LFP, ≤)` definability via `BitElimination.LFP.elimBitFOFormula`. -/
theorem Definable.orderLFPDefinable {L : Language} {K : Query L} (hK : Definable K) :
    OrderLFPDefinable K := by
  obtain ⟨φ, hφ⟩ := hK
  refine ⟨BitElimination.LFP.elimBitFOFormula φ, fun M => ?_⟩
  rw [BitElimination.LFP.realize_elimBitFOFormula, Unique.eq_default (Empty.elim : Empty → M)]
  exact hφ M

/-- Order-only `FO(LFP, ≤)` definability is closed under complement. -/
theorem OrderLFPDefinable.compl {L : Language} {K : Query L} (hK : OrderLFPDefinable K) :
    OrderLFPDefinable Kᶜ :=
  let ⟨φ, hφ⟩ := hK
  ⟨⟨.neg φ.val, φ.property⟩, fun M => not_congr (hφ M)⟩

/-- Every order-only `FO(LFP, ≤)` definable query is `FO(LFP)` definable over the full ordered
vocabulary `Ordered.language L`, by pushing the sentence along `orderInclusion L`. -/
theorem OrderLFPDefinable.lfpDefinable {L : Language} {K : Query L} (hK : OrderLFPDefinable K) :
    LFPDefinable K := by
  obtain ⟨φ, hφ⟩ := hK
  refine ⟨⟨φ.val.mapLHom (orderInclusion L), by
    rw [Operator.Formula.wellFormed_mapLHom]
    exact φ.property⟩, fun M => ?_⟩
  exact (hφ M).trans
    (Operator.Formula.realize_mapLHom LFP.interpretation φ.val (orderInclusion L)
      ScopedEnv.empty Empty.elim).symm

/-- Every `FO(LFP)` definable query over the full ordered vocabulary `Ordered.language L` (with `≤`,
`BIT`, `0`, `1`, `max`) is already definable in order-only `FO(LFP, ≤)` over `orderLanguage L`. -/
theorem LFPDefinable.orderLFPDefinable {L : Language} {K : Query L} (hK : LFPDefinable K) :
    OrderLFPDefinable K := by
  obtain ⟨φ, hφ⟩ := hK
  exact ⟨BitElimination.LFP.elimBitFormula φ, fun M =>
    (hφ M).trans (BitElimination.LFP.realize_elimBitFormula φ ScopedEnv.empty Empty.elim).symm⟩

/-- On canonically ordered finite structures (`2 ≤ n`), order-only `FO(LFP, ≤)` over
`orderLanguage L` has the exact same expressive power as `FO(LFP)` over `Ordered.language L`. -/
theorem orderLFPDefinable_iff_lfpDefinable {L : Language} (K : Query L) :
    OrderLFPDefinable K ↔ LFPDefinable K :=
  ⟨OrderLFPDefinable.lfpDefinable, LFPDefinable.orderLFPDefinable⟩

/-- **Order-only Immerman-Vardi (`P = FO(LFP, ≤)`):** over a finite relational vocabulary `L` on
canonically ordered finite structures (`Fin n`, `2 ≤ n`), a query is definable by one checked
`FO(LFP)` sentence using only `≤` (no `BIT`, no built-in constants `0`, `1`, `max`) if and only if
its source-only encoded language `K.encodedLanguage v` belongs to native `P encStructure`. -/
theorem orderLFPDefinable_iff_encodedLanguage_mem_P {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    OrderLFPDefinable K ↔ K.encodedLanguage v ∈ P encStructure :=
  (orderLFPDefinable_iff_lfpDefinable K).trans (lfpDefinable_iff_encodedLanguage_mem_P v K)

/-- One inflationary-fixed-point sentence over `orderLanguage L` (adjoining only `≤`, with no `BIT`
and no built-in constants `0`, `1`, `max`) defines the query uniformly over all canonically ordered
finite structures (`2 ≤ M.size`). -/
@[expose] def OrderIFPDefinable {L : Language} (K : Query L) : Prop :=
  ∃ φ : IFP.Formula (orderLanguage L) [] Empty,
    ∀ M : Structure L, M ∈ K ↔
      φ.Realize (M := M) IFP.interpretation ScopedEnv.empty Empty.elim

/-- Order-only `FO(IFP, ≤)` definability is closed under complement. -/
theorem OrderIFPDefinable.compl {L : Language} {K : Query L} (hK : OrderIFPDefinable K) :
    OrderIFPDefinable Kᶜ :=
  let ⟨φ, hφ⟩ := hK
  ⟨.neg φ, fun M => not_congr (hφ M)⟩

/-- On canonically ordered finite structures (`2 ≤ n`), order-only `FO(IFP, ≤)` and order-only
`FO(LFP, ≤)` define the same queries, by Gurevich-Shelah (`IFP.exists_lfp_iff_ifp` and
`IFP.realize_lfp_eq_ifp`). -/
theorem orderIFPDefinable_iff_orderLFPDefinable {L : Language} (K : Query L) :
    OrderIFPDefinable K ↔ OrderLFPDefinable K := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, hψ⟩ := IFP.exists_lfp_iff_ifp φ
    exact ⟨ψ, fun M => (hφ M).trans (hψ (M := M) ScopedEnv.empty Empty.elim).symm⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.val, fun M => (hφ M).trans
      (IFP.realize_lfp_eq_ifp φ.val φ.property ScopedEnv.empty Empty.elim)⟩

/-- **Order-only `FO(IFP, ≤)` captures polynomial time:** over a finite relational vocabulary `L` on
canonically ordered finite structures (`Fin n`, `2 ≤ n`), a query is definable by one `FO(IFP)`
sentence using only `≤` (no `BIT`, no built-in constants `0`, `1`, `max`) if and only if its
source-only encoded language `K.encodedLanguage v` belongs to native `P encStructure`. -/
theorem orderIFPDefinable_iff_encodedLanguage_mem_P {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : Query L) :
    OrderIFPDefinable K ↔ K.encodedLanguage v ∈ P encStructure :=
  (orderIFPDefinable_iff_orderLFPDefinable K).trans
    (orderLFPDefinable_iff_encodedLanguage_mem_P v K)

end Cslib.Logic.FO.Ordered
