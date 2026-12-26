/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Immune.Construction
import CslibFrontier.Computability.Complexity.Classes.Immune.DelayedDiagonal
import CslibFrontier.Computability.Complexity.Classes.Immune.RecursiveCore
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Splice
import CslibFrontierTests.Halting

/-! Immunity boundary witnesses on small classes, `even_length` in `P`, `[] ∉ BiImmune.language`,
bounded word-index search (`Ladner.searchIndex?`), the capped-clock gate (`Ladner.capPow_gate_iff`),
decider splicing (`exists_decider_ite_of_indicator_eq`), and `module`-mode clients of
`DelayedDiagonal` and `RecursiveCore`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Immune

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

example {A : Set ℕ} (hA : A.Infinite) (C : Set (Set ℕ)) :
    IsImmune {B | B.Finite} A ∧
    ¬ IsImmune C ∅ ∧
    ¬ IsImmune ({Set.univ} : Set (Set ℕ)) Set.univ ∧
    ¬ IsBiImmune C Set.univ ∧
    ¬ IsImmune (P encBits) (Set.univ : Set (List Bool)) :=
  ⟨isImmune_iff.mpr ⟨hA, fun _ hB _ => hB⟩,
   fun h => h.infinite Set.finite_empty,
   fun h => h.notMem rfl,
   fun h => h.isImmune_compl.infinite (by simp),
   fun h => h.notMem univ_mem_P⟩

theorem even_length_mem_P : {w : List Bool | w.length % 2 = 0} ∈ P encBits :=
  ⟨fun w => decide (w.length % 2 = 0), by fun_prop, fun _ => by simp⟩

theorem even_length_infinite : {w : List Bool | w.length % 2 = 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => List.replicate (2 * n) false)
    (fun m n h => by simpa using congrArg List.length h) fun n => by simp

/-- The empty word, at stage `0`, lies outside `BiImmune.language`. -/
example : [] ∉ BiImmune.language := by
  have h0 : Ladner.index [] = 0 := by decide
  rw [BiImmune.mem_language_iff, h0]
  have := BiImmune.act_le 0
  omega

/-- `BiImmune.language` meets both the infinite `P`-language `even_length` and its complement. -/
example : ∃ w ∈ BiImmune.language, w.length % 2 = 0 ∧
    ∃ w' ∉ BiImmune.language, w'.length % 2 = 0 := by
  obtain ⟨⟨w, hw, hwL⟩, ⟨w', hw', hw'L⟩⟩ :=
    isBiImmune_P_iff.mp BiImmune.isBiImmune_language _ even_length_mem_P even_length_infinite
  exact ⟨w, hwL, hw, w', hw'L, hw'⟩

/-- `Ladner.searchIndex?` returns `none` on empty or undersized ranges and recovers `some (index y)`
once `index y < 2 * N` (in particular at `2 ^ y.length`). -/
example (y : List Bool) :
    Ladner.searchIndex? ([true], 0) = none ∧
    Ladner.searchIndex? ([true, false], 2) = none ∧
    Ladner.searchIndex? ([true, false], 3) = some 4 ∧
    Ladner.searchIndex? (y, 2 ^ y.length) = some (Ladner.index y) :=
  ⟨by decide, by decide, by decide, Ladner.searchIndex?_two_pow y⟩

/-- The capped-clock gate rejects runs whose clock exceeds the stage bound (`n = 15 < 16`) and
passes once the clock fits (`n = 16`). -/
example :
    (decide (Ladner.capPow (2 * 1 + 2) 2 (15 + 1) ≤ 15) &&
      decide (Ladner.capPow (2 * 1 + 2) 2 (15 + 1) = 16)) = false ∧
    (decide (Ladner.capPow (2 * 1 + 2) 2 (16 + 1) ≤ 16) &&
      decide (Ladner.capPow (2 * 1 + 2) 2 (16 + 1) = 16)) = true ∧
    ∀ (p : ℕ → Bool) (e l n : ℕ),
      ((decide (Ladner.capPow (2 * l + 2) e (n + 1) ≤ n) &&
          p (Ladner.capPow (2 * l + 2) e (n + 1))) = true ↔
        Ladner.clock e l ≤ n ∧ p (Ladner.clock e l) = true) :=
  ⟨by decide, by decide, fun p _ _ _ => Ladner.capPow_gate_iff p⟩

/-- `exists_decider_ite_of_indicator_eq` splices a fast singleton test `{[]}` into a decider of
`even_length`. -/
example :
    ∃ (Tc Sc : List Bool → ℕ) (k k' : ℕ) (State : Type) (_ : Finite State)
        (tm : MultiTapeTM k' Bool State),
      (∀ a, tm.Computes a [indicator {w : List Bool | w.length % 2 = 0} a]) ∧
      tm.ComputesInTimeAndSpace [] [true] (k * (Tc [] + 1)) (k * (Sc [] + 1)) := by
  have hc : ComputableInPolyTime (fun w : List Bool => w.isEmpty) encBits encBool := by fun_prop
  obtain ⟨Tc, Sc, -, -, hcO⟩ := hc.exists_computableInO
  have hdec : IsDecidable {w : List Bool | w.length % 2 = 0} encBits :=
    isDecidable_of_mem_P even_length_mem_P
  obtain ⟨k, k', State, _, tm, htm, hBts⟩ :=
    exists_decider_ite_of_indicator_eq hdec hcO (B := {[]})
      (fun w => by simp [List.isEmpty_iff]) (b := true)
      (fun w hw => by simp [indicator, Set.mem_singleton_iff.mp hw])
  exact ⟨Tc, Sc, k, k', State, inferInstance, tm, htm,
    by simpa [indicator] using hBts [] (Set.mem_singleton [])⟩

/-- Concrete and external `module`-mode clients of `DelayedDiagonal` and `RecursiveCore`. -/
theorem delayedDiagonal_and_recursiveCore_client
    {memReq : ℕ → ℕ → List Bool → Bool} {req : ℕ → Set (List Bool)} {C : Set (Set (List Bool))}
    (hmemP : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (hmemS : ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (hmemSpec : ∀ {e n w}, memReq e n w = true ↔ Ladner.clock e w.length ≤ n ∧ w ∈ req e)
    (hreq : ∀ e, req e ∈ C) (hex : ∀ B ∈ C, ∃ e, req e = B)
    (hfinC : ∀ F : Set (List Bool), F.Finite → F ∈ C)
    (hunion : ∀ B ∈ C, ∀ B' ∈ C, B ∪ B' ∈ C)
    (hunivC : Set.univ ∈ C) (hcomplUniv : (Set.univ : Set (List Bool))ᶜ ∈ C)
    {A : Set (List Bool)} (hdecA : IsDecidable A encBits) (hnotP : A ∉ P encBits)
    (hnotC : A ∉ C) (dA : Universal.Desc)
    (hcA : ∀ w, ∃ T, ∀ t, T ≤ t → Universal.runBool dA w t = some (indicator A w)) :
    let dUniv := Universal.desc Halting.unitNum Universal.eBit (Halting.answer true)
    ComputableInPolyTime (DelayedDiagonal.selects memReq dUniv) encUnary encBool ∧
    ComputableInPolySpace (DelayedDiagonal.selects memReq dUniv) encUnary encBool ∧
    (DelayedDiagonal.core memReq dUniv Set.univ).Finite ∧
    (DelayedDiagonal.core memReq dA A ⊆ A ∧ (DelayedDiagonal.core memReq dA A).Infinite ∧
      IsComplexityCore C A (DelayedDiagonal.core memReq dA A)) ∧
    RecursiveCore.requirement 0 ∈ P encBits ∧
    (∃ e, RecursiveCore.requirement e = {w : List Bool | w.length % 2 = 0}) ∧
    RecursiveCore.selected dUniv ∈ E encBits ∧
    IsDecidable (RecursiveCore.selected dUniv) encBits ∧
    (RecursiveCore.core dUniv Set.univ).Finite ∧
    (RecursiveCore.core dA A ⊆ A ∧ (RecursiveCore.core dA A).Infinite ∧
      IsDecidable (RecursiveCore.core dA A) encBits ∧
      IsComplexityCore (P encBits) A (RecursiveCore.core dA A)) ∧
    (∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolyTimeCore encBits A X) ∧
    (∀ X, IsPolyTimeCore encBits A X ↔ IsComplexityCore (P encBits) A X) := by
  let dUniv := Universal.desc Halting.unitNum Universal.eBit (Halting.answer true)
  have hcUniv :
      ∀ w, ∃ T, ∀ t, T ≤ t → Universal.runBool dUniv w t = some (indicator Set.univ w) := by
    choose T hT using Halting.answer_computes true
    intro w
    refine ⟨T w, fun t ht => Universal.runBool_eq_some_iff.mpr ?_⟩
    simpa [dUniv, indicator] using
      Ladner.universal_desc_of_halted Halting.unitNum (Halting.answer true) (t := T) hT ht
  obtain ⟨e, -, he⟩ := RecursiveCore.exists_requirement_eq even_length_mem_P 0
  refine ⟨DelayedDiagonal.computableInPolyTime_selects hmemP dUniv,
    DelayedDiagonal.computableInPolySpace_selects hmemS dUniv,
    (DelayedDiagonal.isComplexityCore_core hmemSpec hex hcUniv).finite_of_mem hunivC hcomplUniv,
    ⟨DelayedDiagonal.core_subset memReq dA A,
      DelayedDiagonal.infinite_core hmemSpec hreq hfinC hunion hcA hnotC,
      DelayedDiagonal.isComplexityCore_core hmemSpec hex hcA⟩,
    RecursiveCore.requirement_mem_P 0, ⟨e, he⟩,
    RecursiveCore.selected_mem_E dUniv, RecursiveCore.isDecidable_selected dUniv,
    (RecursiveCore.isComplexityCore_core hcUniv).finite_of_mem univ_mem_P (compl_mem_P univ_mem_P),
    ⟨RecursiveCore.core_subset dA A, RecursiveCore.infinite_core hcA hnotP,
      RecursiveCore.isDecidable_core dA hdecA, RecursiveCore.isComplexityCore_core hcA⟩,
    exists_infinite_isDecidable_isPolyTimeCore hdecA hnotP,
    fun _ => isPolyTimeCore_iff_isComplexityCore hdecA⟩

end CslibFrontierTests.Immune
