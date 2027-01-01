/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Decidable
import CslibFrontier.Computability.Complexity.Classes.Immune.Construction
import CslibFrontier.Computability.Complexity.Classes.Immune.CoreSize
import CslibFrontier.Computability.Complexity.Classes.Immune.DelayedDiagonal
import CslibFrontier.Computability.Complexity.Classes.Immune.PolySpaceCore
import CslibFrontier.Computability.Complexity.Classes.Immune.RecursiveCore
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Complexity.Classes.P.Countable
import CslibFrontier.Computability.Complexity.Classes.Space.Countable
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Problems.TQBF.Paddable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Splice
import CslibFrontierTests.Halting

/-! Immunity and polynomial-space complexity-core boundary witnesses on small classes,
`even_length` in `P ⊆ PSPACE`, `[] ∉ BiImmune.language`, bounded word-index search
(`Ladner.searchIndex?`), the capped-clock gate (`Ladner.capPow_gate_iff`), decider splicing
(`exists_decider_ite_of_indicator_eq`), `TQBF`, `EXPSPACE \ PSPACE`, `haltingProblem`, and
`module`-mode clients of `DelayedDiagonal`, `RecursiveCore`, `RecursiveSpaceCore`, `CoreDensity`,
`CoreSize`, `APT`, `IsPPrintable`, `DenseCore`, `TQBF_paddable`, `IsMaximalCore`, `census`,
`IsExpDense`, `IsPIncompressible`, and `Incompressible.language`. -/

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
    by simpa [indicator] using hBts [] (Set.mem_singleton_self [])⟩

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

section PolySpaceCore

open Cslib.Logic.PL

/-- `PSPACE` boundary witnesses: `PSPACE` is countable and `even_length` is a decidable member of
`PSPACE` with only finite `PSPACE`-cores. -/
theorem pspace_core_finite_boundaries (X : Set (List Bool))
    (hX : IsPolySpaceCore encBits {w : List Bool | w.length % 2 = 0} X) :
    (PSPACE encBits).Countable ∧
    IsDecidable {w : List Bool | w.length % 2 = 0} encBits ∧
    X.Finite := by
  have hevenPS : {w : List Bool | w.length % 2 = 0} ∈ PSPACE encBits :=
    P_subset_PSPACE even_length_mem_P
  exact ⟨countable_PSPACE encBits, isDecidable_of_mem_PSPACE hevenPS,
    hX.finite_of_mem_PSPACE hevenPS⟩

/-- No machine decides the halting problem, so every set is vacuously a machine-level
polynomial-space core of it. -/
theorem haltingProblem_isPolySpaceCore (X : Set (List Bool × List Bool)) :
    IsPolySpaceCore (encProd encBits encBits) haltingProblem X := by
  refine isPolySpaceCore_iff.mpr fun k State _ tm htm => ?_
  exact absurd (isDecidable_iff_isComputable_indicator.mpr
    (isComputable_iff.mpr ⟨k, State, inferInstance, tm, htm⟩)) not_isDecidable_haltingProblem

/-- The description of a machine that halts at once on every input, with output `[true]`. -/
noncomputable def answerDesc : List Bool :=
  Universal.eDesc (Universal.desc Halting.unitNum Universal.eBit (Halting.answer true))

/-- The instances pairing `answerDesc` with every input. -/
def answerInstances : Set (List Bool × List Bool) := {p | p.1 = answerDesc}

/-- **Decidability is essential in `isPolySpaceCore_iff_isComplexityCore`**: `answerInstances` is
an infinite `PSPACE` subset of the halting problem, so it is a machine-level polynomial-space core
of the halting problem but not a complexity core of it for `PSPACE`. -/
theorem answerInstances_isPolySpaceCore_not_isComplexityCore :
    answerInstances ⊆ haltingProblem ∧ answerInstances.Infinite ∧
    answerInstances ∈ PSPACE (encProd encBits encBits) ∧
    IsPolySpaceCore (encProd encBits encBits) haltingProblem answerInstances ∧
    ¬ IsComplexityCore (PSPACE (encProd encBits encBits)) haltingProblem answerInstances := by
  have hsub : answerInstances ⊆ haltingProblem := by
    rintro ⟨_, x⟩ rfl
    exact (desc_mem_haltingProblem_iff Halting.unitNum (Halting.answer true) x).mpr
      (Halting.answer_computes true x).halts
  have hinf : answerInstances.Infinite :=
    Set.infinite_of_injective_forall_mem (Prod.mk_right_injective _) fun _ => rfl
  have hPS : answerInstances ∈ PSPACE (encProd encBits encBits) :=
    P_subset_PSPACE
      ⟨fun p => decide (p.1 = answerDesc), by fun_prop, fun _ => by simp [answerInstances]⟩
  refine ⟨hsub, hinf, hPS, haltingProblem_isPolySpaceCore _, fun h => hinf ?_⟩
  simpa using isComplexityCore_iff.mp h _ hPS (.inl hsub)

/-- Unconditional `EXPSPACE \ PSPACE` core witness, and both sides of `TQBF`: its
polynomial-space cores are finite, and under `P ≠ PSPACE` it has an infinite polynomial-time
core. -/
theorem expspace_and_tqbf_core_witnesses :
    (∃ A ∈ EXPSPACE encBits, ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧
      IsPolySpaceCore encBits A X ∧ IsComplexityCore (PSPACE encBits) A X ∧
      IsPolyTimeCore encBits A X) ∧
    (∀ Y, IsPolySpaceCore encQBF TQBF Y → Y.Finite) ∧
    (P encBits ≠ PSPACE encBits → ∃ Y ⊆ TQBF, Y.Infinite ∧ IsPolyTimeCore encQBF TQBF Y) := by
  obtain ⟨A, hA, X, hXA, hinf, hdec, hcore⟩ :=
    exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore
  exact ⟨⟨A, hA, X, hXA, hinf, hdec, hcore,
    hcore.isComplexityCore (isDecidable_of_mem_EXPSPACE hA), hcore.isPolyTimeCore⟩,
    fun _ hY => hY.finite_of_mem_PSPACE TQBF_pspaceComplete.1,
    fun hne => TQBF.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE hne⟩

/-- An undecidable bit-string superset containing both `Set.range (List.replicate · false)` and
`{w | ∃ v, w = true :: v}`: the `haltingProblem` instances sit behind the disjoint prefix
`[false, true]`. -/
def undecidableCoreSuperset : Set (List Bool) :=
  (fun p => false :: true :: encProd encBits encBits p) '' haltingProblem ∪
    Set.range (List.replicate · false) ∪ {w : List Bool | ∃ v, w = true :: v}

/-- `undecidableCoreSuperset` is undecidable because `haltingProblem` reduces to it by prepending
`[false, true]`. -/
theorem not_isDecidable_undecidableCoreSuperset :
    ¬ IsDecidable undecidableCoreSuperset encBits := by
  intro hdec
  obtain ⟨f, hf, hfmem⟩ := isDecidable_iff.mp hdec
  let g : List Bool × List Bool → List Bool := fun p => false :: true :: encProd encBits encBits p
  have hge : ComputableInPolyTime (fun p : List Bool × List Bool => encProd encBits encBits p)
      (encProd encBits encBits) encBits := .of_eq fun _ => rfl
  have hg : IsComputable g (encProd encBits encBits) encBits :=
    ((show ComputableInPolyTime (fun w : List Bool => false :: true :: w) encBits encBits by
      fun_prop).comp hge).isComputable
  refine not_isDecidable_haltingProblem (isDecidable_iff.mpr ⟨f ∘ g, hf.comp hg, fun p => ?_⟩)
  rw [Function.comp_apply, ← hfmem]
  constructor
  · exact fun hp => .inl (.inl ⟨p, hp, rfl⟩)
  · rintro ((⟨q, hq, hEq⟩ | ⟨n, hn⟩) | ⟨v, hv⟩)
    · have htail : encProd encBits encBits q = encProd encBits encBits p := by
        simpa [g] using hEq
      exact (encProd encBits encBits).injective htail ▸ hq
    · dsimp only at hn
      have hmem : true ∈ List.replicate n false := by
        rw [hn]
        exact List.mem_cons_of_mem false (List.mem_cons_self ..)
      exact Bool.noConfusion (List.eq_of_mem_replicate hmem)
    · exact Bool.noConfusion (List.cons.inj hv).1

/-- Positive decidable hardness-core witnesses (`BoundedHalting` for `E`/`EXP`, `TQBF` under
`P ≠ PSPACE`, and arbitrary `EXPSPACE`-hard problems) alongside negative vacuity boundaries on
`undecidableCoreSuperset`, where `IsPolyTimeCore` and `IsPolySpaceCore` hold vacuously on easy
`P`/`PSPACE` subsets `Set.range (List.replicate · false)` and `{w | ∃ v, w = true :: v}` while
`IsComplexityCore (P encBits)` and `IsComplexityCore (PSPACE encBits)` fail. -/
theorem hardness_core_positive_and_undecidable_boundaries
    {A : Set (List Bool)} (hEXPS : PolyTimeHard @EXPSPACE encBits A) :
    (IsDecidable BoundedHalting encBits ∧
      (∃ X ⊆ BoundedHalting, X.Infinite ∧ IsComplexityCore (P encBits) BoundedHalting X) ∧
      (∃ X ⊆ BoundedHalting, X.Infinite ∧ IsComplexityCore (P encBits) BoundedHalting X) ∧
      (∃ X ⊆ BoundedHalting, X.Infinite ∧ IsComplexityCore (P encBits) BoundedHalting X ∧
        IsPolyTimeCore encBits BoundedHalting X) ∧
      (∃ X ⊆ BoundedHalting, X.Infinite ∧ IsComplexityCore (P encBits) BoundedHalting X ∧
        IsPolyTimeCore encBits BoundedHalting X) ∧
      (P encBits ≠ PSPACE encBits → ∃ X ⊆ TQBF, X.Infinite ∧
        IsComplexityCore (P encQBF) TQBF X ∧ IsPolyTimeCore encQBF TQBF X) ∧
      (∃ X ⊆ A, X.Infinite ∧ IsComplexityCore (PSPACE encBits) A X ∧
        IsPolySpaceCore encBits A X)) ∧
    (Set.range (List.replicate · false) ⊆ undecidableCoreSuperset ∧
      IsPolyTimeCore encBits undecidableCoreSuperset (Set.range (List.replicate · false)) ∧
      IsPolySpaceCore encBits undecidableCoreSuperset (Set.range (List.replicate · false)) ∧
      ¬ IsComplexityCore (P encBits) undecidableCoreSuperset (Set.range (List.replicate · false)) ∧
      ¬ IsComplexityCore (PSPACE encBits) undecidableCoreSuperset
        (Set.range (List.replicate · false))) ∧
    ({w : List Bool | ∃ v, w = true :: v} ⊆ undecidableCoreSuperset ∧
      IsPolyTimeCore encBits undecidableCoreSuperset {w : List Bool | ∃ v, w = true :: v} ∧
      IsPolySpaceCore encBits undecidableCoreSuperset {w : List Bool | ∃ v, w = true :: v} ∧
      ¬ IsComplexityCore (P encBits) undecidableCoreSuperset {w : List Bool | ∃ v, w = true :: v} ∧
      ¬ IsComplexityCore (PSPACE encBits) undecidableCoreSuperset
        {w : List Bool | ∃ v, w = true :: v}) := by
  have hvacT (X : Set (List Bool)) : IsPolyTimeCore encBits undecidableCoreSuperset X :=
    isPolyTimeCore_iff.mpr fun k State _ tm htm =>
      absurd (isDecidable_iff_isComputable_indicator.mpr
        (isComputable_iff.mpr ⟨k, State, inferInstance, tm, htm⟩))
        not_isDecidable_undecidableCoreSuperset
  have hvacS (X : Set (List Bool)) : IsPolySpaceCore encBits undecidableCoreSuperset X :=
    isPolySpaceCore_iff.mpr fun k State _ tm htm =>
      absurd (isDecidable_iff_isComputable_indicator.mpr
        (isComputable_iff.mpr ⟨k, State, inferInstance, tm, htm⟩))
        not_isDecidable_undecidableCoreSuperset
  have hAF_sub : Set.range (List.replicate · false) ⊆ undecidableCoreSuperset :=
    fun _ hw => .inl (.inr hw)
  have hLT_sub : {w : List Bool | ∃ v, w = true :: v} ⊆ undecidableCoreSuperset :=
    fun _ hw => .inr hw
  have hAF_inf : (Set.range (List.replicate · false)).Infinite :=
    Set.infinite_range_of_injective fun m n h => by
      simpa using congrArg List.length h
  have hLT_inf : {w : List Bool | ∃ v, w = true :: v}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => true :: List.replicate n false)
      (fun m n h => by simpa using congrArg List.length h) fun n => ⟨List.replicate n false, rfl⟩
  have hAF_P : Set.range (List.replicate · false) ∈ P encBits := by
    refine ⟨fun w => w.all (!·), by fun_prop, fun w => ?_⟩
    simp only [Set.mem_range, List.all_eq_true, Bool.not_eq_true']
    refine ⟨fun ⟨n, hn⟩ b hb => ?_, fun h => ⟨w.length, (List.eq_replicate_iff.mpr ⟨rfl, h⟩).symm⟩⟩
    rw [← hn] at hb
    exact List.eq_of_mem_replicate hb
  have hLT_P : {w : List Bool | ∃ v, w = true :: v} ∈ P encBits := by
    refine ⟨fun w => w.getD 0 false, by fun_prop, fun w => ?_⟩
    cases w with
    | nil => simp
    | cons b v => cases b <;> simp
  refine ⟨⟨BoundedHalting.isDecidable,
      BoundedHalting.polyTimeComplete_E.2.exists_infinite_isComplexityCore_E,
      BoundedHalting.polyTimeComplete_EXP.2.exists_infinite_isComplexityCore_EXP,
      BoundedHalting.polyTimeComplete_E.2.exists_infinite_isPolyTimeCore_E,
      BoundedHalting.polyTimeComplete_EXP.2.exists_infinite_isPolyTimeCore_EXP,
      fun hne => TQBF_pspaceHard.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE hne,
      hEXPS.exists_infinite_isPolySpaceCore_EXPSPACE⟩,
    ⟨hAF_sub, hvacT _, hvacS _,
      fun h => hAF_inf
        (by simpa [Set.inter_self] using isComplexityCore_iff.mp h _ hAF_P (.inl hAF_sub)),
      fun h => hAF_inf (by simpa [Set.inter_self] using
        isComplexityCore_iff.mp h _ (P_subset_PSPACE hAF_P) (.inl hAF_sub))⟩,
    ⟨hLT_sub, hvacT _, hvacS _,
      fun h => hLT_inf
        (by simpa [Set.inter_self] using isComplexityCore_iff.mp h _ hLT_P (.inl hLT_sub)),
      fun h => hLT_inf (by simpa [Set.inter_self] using
        isComplexityCore_iff.mp h _ (P_subset_PSPACE hLT_P) (.inl hLT_sub))⟩⟩

/-- Concrete requirement and core checks and external `module`-mode client exercise of the
`RecursiveSpaceCore` interface. -/
theorem recursiveSpaceCore_client
    (d : Universal.Desc)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → Universal.runBool d w t = some (indicator Set.univ w))
    {A : Set (List Bool)} (hdecA : IsDecidable A encBits) (hnotPS : A ∉ PSPACE encBits)
    (dA : Universal.Desc)
    (hcA : ∀ w, ∃ T, ∀ t, T ≤ t → Universal.runBool dA w t = some (indicator A w)) :
    RecursiveSpaceCore.requirement 0 ∈ PSPACE encBits ∧
    (∃ e, RecursiveSpaceCore.requirement e = {w : List Bool | w.length % 2 = 0}) ∧
    RecursiveSpaceCore.selected d ∈ EXPSPACE encBits ∧
    IsDecidable (RecursiveSpaceCore.selected d) encBits ∧
    (RecursiveSpaceCore.core d Set.univ).Finite ∧
    (RecursiveSpaceCore.core dA A ⊆ A ∧ (RecursiveSpaceCore.core dA A).Infinite ∧
      IsDecidable (RecursiveSpaceCore.core dA A) encBits ∧
      IsComplexityCore (PSPACE encBits) A (RecursiveSpaceCore.core dA A)) := by
  obtain ⟨e, -, he⟩ := RecursiveSpaceCore.exists_requirement_eq
    (P_subset_PSPACE even_length_mem_P) 0
  have hfin : (RecursiveSpaceCore.core d Set.univ).Finite :=
    (RecursiveSpaceCore.isComplexityCore_core hc).finite_of_mem
      (P_subset_PSPACE univ_mem_P) (P_subset_PSPACE (compl_mem_P univ_mem_P))
  have hcoreA : RecursiveSpaceCore.core dA A ⊆ A ∧ (RecursiveSpaceCore.core dA A).Infinite ∧
      IsDecidable (RecursiveSpaceCore.core dA A) encBits ∧
      IsComplexityCore (PSPACE encBits) A (RecursiveSpaceCore.core dA A) :=
    ⟨RecursiveSpaceCore.core_subset dA A, RecursiveSpaceCore.infinite_core hcA hnotPS,
      RecursiveSpaceCore.isDecidable_core dA hdecA, RecursiveSpaceCore.isComplexityCore_core hcA⟩
  exact ⟨RecursiveSpaceCore.requirement_mem_PSPACE 0, ⟨e, he⟩,
    RecursiveSpaceCore.selected_mem_EXPSPACE d, RecursiveSpaceCore.isDecidable_selected d,
    hfin, hcoreA⟩

end PolySpaceCore

section CoreDensity

open Cslib.Logic.PL

/-- External `module`-mode checks for `TQBF_paddable`, `union_mem_SPARSE`, `APT`, `IsPPrintable`,
and `P ⊊ APT`. -/
theorem coreDensity_apt_and_tqbf_paddable :
    (TQBF.unpad (TQBF.pad QBF.top []) = [] ∧
      TQBF.unpad (TQBF.pad QBF.bot [true, false, true]) = [true, false, true] ∧
      TQBF.pad QBF.top [false, true] ∈ TQBF ∧
      TQBF.pad QBF.bot [false, true] ∉ TQBF ∧
      ¬ IsImmune (P encQBF) TQBF) ∧
    ({w : List Bool | ∀ b ∈ w, b = true} ∪ {[]} ∈ SPARSE encBits) ∧
    ({w : List Bool | w.length % 2 = 0} ∈ APT encBits ∧
      {w : List Bool | w.length % 2 = 0}ᶜ ∈ APT encBits ∧
      IsPPrintable {w : List Bool | ∀ b ∈ w, b = true} ∧
      {w : List Bool | ∀ b ∈ w, b = true} ∈ APT encBits ∧
      ∃ A : Set (List Bool), A ∈ EXP encBits ∧ A ∈ TALLY ∧ A ∈ APT encBits ∧ A ∉ P encBits) := by
  have hTQBF : TQBF.unpad (TQBF.pad QBF.top []) = [] ∧
      TQBF.unpad (TQBF.pad QBF.bot [true, false, true]) = [true, false, true] ∧
      TQBF.pad QBF.top [false, true] ∈ TQBF ∧
      TQBF.pad QBF.bot [false, true] ∉ TQBF ∧
      ¬ IsImmune (P encQBF) TQBF :=
    ⟨TQBF.unpad_pad QBF.top [], TQBF.unpad_pad QBF.bot [true, false, true],
      (TQBF.pad_mem_TQBF_iff QBF.top _).mpr (by
        simp only [mem_TQBF]
        decide),
      fun h => (by
        simp only [mem_TQBF]
        decide : QBF.bot ∉ TQBF) ((TQBF.pad_mem_TQBF_iff QBF.bot [false, true]).mp h),
      TQBF_paddable.not_isImmune_P⟩
  have hSp : {w : List Bool | ∀ b ∈ w, b = true} ∪ {[]} ∈ SPARSE encBits :=
    union_mem_SPARSE isPPrintable_allTrue.mem_SPARSE
      (Set.finite_singleton ([] : List Bool)).mem_SPARSE
  have hAPT : {w : List Bool | w.length % 2 = 0} ∈ APT encBits :=
    P_subset_APT even_length_mem_P
  have hTallyDec : IsDecidable {w : List Bool | ∀ b ∈ w, b = true} encBits :=
    isDecidable_of_mem_P isPPrintable_allTrue.mem_P
  exact ⟨hTQBF, hSp, hAPT, compl_mem_APT hAPT, isPPrintable_allTrue,
    mem_APT_of_mem_TALLY hTallyDec fun _ hw => hw, exists_mem_APT_notMem_P⟩

/-- External `module`-mode client of core-density equivalences, `DenseCore`, conditional
non-sparse `P`-cores (`SAT`, `ThreeSAT`, `TQBF`), and maximal-core boundaries. -/
theorem coreDensity_client
    {A : Set (List Bool)} (hdecA : IsDecidable A encBits) (hnotAPT : A ∉ APT encBits)
    (dA : Universal.Desc)
    (hcA : ∀ w, ∃ T, ∀ t, T ≤ t → Universal.runBool dA w t = some (indicator A w)) :
    (∃ X : Set (List Bool), X ∉ SPARSE encBits ∧ IsPolyTimeCore encBits A X) ∧
    (DenseCore.selected dA ∈ E encBits ∧
      DenseCore.selected dA ∉ SPARSE encBits ∧
      IsComplexityCore (P encBits) A (DenseCore.selected dA)) ∧
    (∃ X ∈ E encBits, X ∉ SPARSE encBits ∧ IsComplexityCore (P encBits) A X) ∧
    (P encBits ≠ NP encBits →
      (∃ X, X ∉ SPARSE encCNF ∧ IsPolyTimeCore encCNF SAT X) ∧
      (∃ X, X ∉ SPARSE encCNF ∧ IsPolyTimeCore encCNF ThreeSAT X) ∧
      ¬ ∃ X : Set (CNF ℕ), IsMaximalCore (P encCNF) SAT X) ∧
    (P encBits ≠ PSPACE encBits →
      ∃ X, X ∉ SPARSE encQBF ∧ IsPolyTimeCore encQBF TQBF X) ∧
    (IsMaximalCore (P encBits) (∅ : Set (List Bool)) ∅ ∧
      ¬ IsMaximalCore (P encBits) (∅ : Set (List Bool)) Set.univ ∧
      IsMaximalCore (P encBits) BiImmune.language Set.univ) := by
  have hmax : IsMaximalCore (P encBits) (∅ : Set (List Bool)) ∅ ∧
      ¬ IsMaximalCore (P encBits) (∅ : Set (List Bool)) Set.univ ∧
      IsMaximalCore (P encBits) BiImmune.language Set.univ :=
    ⟨(isMaximalCore_P_iff_of_mem_P empty_mem_P).mpr Set.finite_empty,
      fun h => Set.infinite_univ ((isMaximalCore_P_iff_of_mem_P empty_mem_P).mp h),
      BiImmune.isBiImmune_language.isMaximalCore_univ⟩
  exact ⟨(notMem_APT_iff_exists_notMem_SPARSE_isPolyTimeCore hdecA).mp hnotAPT,
    ⟨DenseCore.selected_mem_E dA, DenseCore.notMem_SPARSE_selected hcA hnotAPT,
      DenseCore.isComplexityCore_selected hcA hnotAPT⟩,
    exists_mem_E_notMem_SPARSE_isComplexityCore_P_of_notMem_APT hdecA hnotAPT,
    fun hne => ⟨SAT.exists_notMem_SPARSE_isPolyTimeCore_of_P_ne_NP hne,
      ThreeSAT.exists_notMem_SPARSE_isPolyTimeCore_of_P_ne_NP hne,
      SAT.not_exists_isMaximalCore_of_P_ne_NP hne⟩,
    fun hne => TQBF.exists_notMem_SPARSE_isPolyTimeCore_of_P_ne_PSPACE hne,
    hmax⟩

end CoreDensity

section CoreSize

/-- Concrete positive, negative, and boundary witnesses for `census`, `IsExpDense`, `collisionSet`,
`IsPIncompressible`, and `Incompressible.language`. -/
theorem coreSize_census_and_incompressible :
    (census encBits Set.univ 0 = 1 ∧ census encBits Set.univ 3 = 15) ∧
    (IsExpDense encBits Set.univ ∧ ¬ IsExpDense encBits ∅ ∧
      ¬ IsExpDense encBits {w : List Bool | ∀ b ∈ w, b = true}) ∧
    ([] ∉ collisionSet (fun _ => []) ∧ [false] ∈ collisionSet (fun _ => []) ∧
      ¬ IsPIncompressible ∅ ∧ ¬ IsPIncompressible Set.univ) ∧
    (Incompressible.language ∈ E encBits ∧
      IsBiImmune (P encBits) Incompressible.language ∧
      IsPIncompressible Incompressible.language) := by
  have hconst : ComputableInPolyTime (fun _ : List Bool => ([] : List Bool)) encBits encBits :=
    .const []
  have hcoll_inf : (collisionSet fun _ => []).Infinite := by
    refine (Set.infinite_univ.sdiff (Set.finite_singleton ([] : List Bool))).mono fun w hw => ?_
    refine mem_collisionSet_iff.mpr ⟨[], ?_, rfl⟩
    have h0 : Ladner.index [] = 0 := by decide
    have hne : Ladner.index w ≠ 0 :=
      fun h => hw.2 (Function.LeftInverse.injective Ladner.word_index (h.trans h0.symm))
    omega
  have hno_empty : [] ∉ collisionSet (fun _ => []) := fun h => by
    obtain ⟨_, hlt, -⟩ := mem_collisionSet_iff.mp h
    have h0 : Ladner.index [] = 0 := by decide
    omega
  have hhas_false : [false] ∈ collisionSet (fun _ => []) :=
    mem_collisionSet_iff.mpr ⟨[], by decide, rfl⟩
  exact ⟨⟨by simp [census_univ_encBits], by simp [census_univ_encBits]⟩,
    ⟨isExpDense_univ_encBits, fun h => h.notMem_SPARSE Set.finite_empty.mem_SPARSE,
      fun h => h.notMem_SPARSE isPPrintable_allTrue.mem_SPARSE⟩,
    ⟨hno_empty, hhas_false,
      fun h => hcoll_inf (isPIncompressible_iff.mp h _ hconst fun _ _ _ => Iff.rfl),
      fun h => hcoll_inf (isPIncompressible_iff.mp h _ hconst fun _ _ _ => Iff.rfl)⟩,
    ⟨Incompressible.language_mem_E, Incompressible.isBiImmune_language,
      Incompressible.isPIncompressible_language⟩⟩

/-- External `module`-mode client of exponential-density core lower bounds, `E`-decidable
exponentially dense cores for `BoundedHalting`, `EXP`-hard and `EXP`-complete results, and the
infinite-complement contrast with `BiImmune.language`. -/
theorem coreSize_client {α : Type} {encA : α ↪ List Bool} {A : Set α}
    (hhard : PolyTimeHard @EXP encA A) (hcomp : PolyTimeComplete @EXP encA A)
    {B : Set (List Bool)} (hcompB : PolyTimeComplete @EXP encBits B)
    {Y : Set (List Bool)} (hY : IsPolyTimeCore encBits B Y) :
    (BoundedHalting ∉ APT encBits ∧
      ∃ X ∈ E encBits, IsExpDense encBits X ∧ IsPolyTimeCore encBits BoundedHalting X ∧
        (BoundedHalting ∩ Xᶜ).Infinite ∧ (BoundedHaltingᶜ ∩ Xᶜ).Infinite) ∧
    (A ∉ APT encA ∧
      (∃ X, IsExpDense encA X ∧ IsComplexityCore (P encA) A X) ∧
      (∃ X ∈ E encA, IsExpDense encA X ∧ IsPolyTimeCore encA A X)) ∧
    ((B ∩ Yᶜ).Infinite ∧ (Bᶜ ∩ Yᶜ).Infinite) ∧
    (IsMaximalCore (P encBits) BiImmune.language Set.univ ∧ IsExpDense encBits Set.univ) := by
  obtain ⟨X, hXE, hXd, hXc⟩ := BoundedHalting.exists_mem_E_isExpDense_isPolyTimeCore
  obtain ⟨h1, h0⟩ := hXc.compl_infinite_of_polyTimeComplete_E BoundedHalting.polyTimeComplete_E
  exact ⟨⟨BoundedHalting.polyTimeComplete_E.2.notMem_APT_of_E, X, hXE, hXd, hXc, h1, h0⟩,
    ⟨hhard.notMem_APT_of_EXP, hhard.exists_isExpDense_isComplexityCore_P_EXP,
      hcomp.exists_mem_E_isExpDense_isPolyTimeCore_EXP⟩,
    hY.compl_infinite_of_polyTimeComplete_EXP hcompB,
    ⟨BiImmune.isBiImmune_language.isMaximalCore_univ, isExpDense_univ_encBits⟩⟩

end CoreSize

end CslibFrontierTests.Immune
