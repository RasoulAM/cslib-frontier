/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (executable Moore minimization and witness tests)

public import CslibFrontier.Computability.Automata.DA.Brzozowski
public import CslibFrontier.Computability.Automata.DA.MooreMinimization

/-!
# Executable Tests for Moore DFA Minimization and Shortest Distinguishing Words

Kernel-checked strict-`module` tests (`decide`, without `sorry`, custom axioms, or
`native_decide`) exercising `CslibFrontier.Computability.Automata.DA.MooreMinimization`:

1. **`demoDFA` (6 states, binary alphabet `Fin 2`):** combines an unreachable accepting state (`5`),
   two equivalent reachable states (`1` and `2`), a round-0 acceptance separation (`0` vs `4`,
   `some []`), a round-1 separation (`1` vs `3`, `some [1]`), and a pair separated only after two
   letters (`0` vs `3`, `some [0, 1]`), verifying `mooreMinStates = 4`, final partition agreement,
   and quotient acceptance.
2. **Boundary DFAs (`b = 1`, `Empty` alphabet, tight `n - 2`):**
   * `unreachOnlyAccDFA`: all reachable states rejecting with an unreachable accepting state
     (`mooreInitialBlocks = 1`, `mooreStrictRefinements = 0`, `mooreMinStates = 1`).
   * `allAccDFA`: all reachable states accepting, verifying canonical block renumbering to `0`
     (`mooreInitialBlocks = 1`, `mooreStrictRefinements = 0`, `mooreMinStates = 1`).
   * `allAcc4DFA`: 4-state all-accepting reachable cycle (`fuel = 3`), verifying immediate
     round-0 stabilization (`mooreTrace.length = 1`, `mooreStrictRefinements = 0`,
     `mooreMinStates = 1`).
   * `emptyAlphaDFA`: empty alphabet (`Empty`) boundary.
   * `chain4DFA`: tight 4-state unary chain hitting `mooreStrictRefinements = 4 - 2 = 2`.
3. **Direct `RegularExpression.reachableDerivDA` integration:**
   * Strict state reduction (`4 -> 3`) and `none` distinguishing word on equivalent derivatives of
     `char 0 * (char 0).star + char 1 * (1 + char 0 * (char 0).star)`.
   * Length-2 minimal distinguishing word `some [0, 1]` on `char 0 * char 1`.
   * Minimization and concrete word acceptance/rejection on
     `(char 0 + char 1).star * char 0 * char 1`.
-/

public section

namespace CslibFrontierTests.Computability.Automata.DA.MooreMinimization

open Cslib Cslib.Automata Cslib.Automata.DA Cslib.Automata.DA.FinAcc RegularExpression

/-- Six-state binary DFA with unreachable accepting state `5`, equivalent reachable states `1`
and `2`, and pair `(0, 3)` separated only after two letters (`[0, 1]`). -/
@[expose] def demoDFA : DA.FinAcc (Fin 6) (Fin 2) where
  tr q a :=
    match q.val, a.val with
    | 0, 0 => 1
    | 0, _ => 2
    | 1, 0 => 3
    | 1, _ => 4
    | 2, 0 => 3
    | 2, _ => 4
    | 3, _ => 3
    | 4, _ => 4
    | _, _ => 5
  start := 0
  accept := { q | q = 4 ∨ q = 5 }

instance : DecidablePred (· ∈ demoDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = 4 ∨ q = 5))

/-- All-reachable-rejecting binary DFA with an unreachable accepting state `1`. -/
@[expose] def unreachOnlyAccDFA : DA.FinAcc (Fin 2) (Fin 2) where
  tr q _ := q
  start := 0
  accept := { q | q = 1 }

instance : DecidablePred (· ∈ unreachOnlyAccDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- Two-state all-accepting binary DFA checking `b = 1` canonical renumbering to block `0`. -/
@[expose] def allAccDFA : DA.FinAcc (Fin 2) (Fin 2) where
  tr q a := if a = 0 then ⟨1 - q.val, by omega⟩ else q
  start := 0
  accept := Set.univ

instance : DecidablePred (· ∈ allAccDFA.accept) :=
  fun _ => isTrue trivial

/-- Four-state all-accepting reachable cycle (`n = 4`, `b = 1`, `fuel = 3`) verifying immediate
round-0 stabilization with multiple unused fuel levels. -/
@[expose] def allAcc4DFA : DA.FinAcc (Fin 4) (Fin 1) where
  tr q _ := ⟨(q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  start := 0
  accept := Set.univ

instance : DecidablePred (· ∈ allAcc4DFA.accept) :=
  fun _ => isTrue trivial

/-- Empty-alphabet DFA with an unreachable accepting state. -/
@[expose] def emptyAlphaDFA : DA.FinAcc (Fin 2) Empty where
  tr _ a := a.elim
  start := 0
  accept := { q | q = 1 }

instance : DecidablePred (· ∈ emptyAlphaDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- Four-state unary chain `0 -> 1 -> 2 -> 3 -> 3` (only `3` accepting), attaining the tight
`n - 2 = 2` strict-refinement bound. -/
@[expose] def chain4DFA : DA.FinAcc (Fin 4) (Fin 1) where
  tr q _ :=
    match q.val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | _ => 3
  start := 0
  accept := { q | q = 3 }

instance : DecidablePred (· ∈ chain4DFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = 3))

-- Numbering-independent partition comparison under arbitrary block relabeling.
example :
    Setoid.ker (fun i : Fin 4 => i.val % 2) =
      Setoid.ker (fun i : Fin 4 => 7 + 5 * (1 - i.val % 2)) :=
  Setoid.ext fun i j => by
    change i.val % 2 = j.val % 2 ↔ 7 + 5 * (1 - i.val % 2) = 7 + 5 * (1 - j.val % 2)
    revert i j
    decide

example : blockCount (fun i : Fin 4 => 7 + 5 * (1 - i.val % 2)) = 2 := by
  decide

-- `demoDFA`: unreachable pruning, round/block counts, final partition agreement, and
-- distinguishing words at lengths 0/1/2 and `none`.
example :
    (5 : Fin 6) ∉ demoDFA.reachableList ∧
      demoDFA.reachableList.length = 5 ∧
      demoDFA.mooreInitialBlocks = 2 ∧
      demoDFA.mooreStrictRefinements = 2 ∧
      blockCount demoDFA.reachableFinDA.mooreFinalVec.get = 4 ∧
      demoDFA.mooreFinalPartition 1 (by decide) = demoDFA.mooreFinalPartition 2 (by decide) ∧
      demoDFA.distinguishingWord 1 2 (by decide) (by decide) = none ∧
      demoDFA.distinguishingWord 0 4 (by decide) (by decide) = some [] ∧
      demoDFA.distinguishingWord 1 3 (by decide) (by decide) = some [1] ∧
      demoDFA.distinguishingWord 0 3 (by decide) (by decide) = some [0, 1] := by
  decide

-- Boundary cases: all-reachable-rejecting with unreachable accepting state, all-reachable-accepting
-- canonical renumbering to block `0`, and empty alphabet.
example :
    unreachOnlyAccDFA.reachableList = [0] ∧
      unreachOnlyAccDFA.mooreInitialBlocks = 1 ∧
      unreachOnlyAccDFA.mooreStrictRefinements = 0 ∧
      blockCount unreachOnlyAccDFA.reachableFinDA.mooreFinalVec.get = 1 ∧
      allAccDFA.reachableList.length = 2 ∧
      allAccDFA.mooreInitialBlocks = 1 ∧
      allAccDFA.mooreStrictRefinements = 0 ∧
      blockCount allAccDFA.reachableFinDA.mooreFinalVec.get = 1 ∧
      allAccDFA.mooreFinalPartition 0 (by decide) = 0 ∧
      allAccDFA.mooreFinalPartition 1 (by decide) = 0 ∧
      allAccDFA.distinguishingWord 0 1 (by decide) (by decide) = none ∧
      allAcc4DFA.reachableList.length = 4 ∧
      allAcc4DFA.reachableFinDA.mooreTrace.length = 1 ∧
      allAcc4DFA.mooreInitialBlocks = 1 ∧
      allAcc4DFA.mooreStrictRefinements = 0 ∧
      blockCount allAcc4DFA.reachableFinDA.mooreFinalVec.get = 1 ∧
      allAcc4DFA.distinguishingWord 0 3 (by decide) (by decide) = none ∧
      emptyAlphaDFA.reachableList = [0] ∧
      emptyAlphaDFA.mooreInitialBlocks = 1 ∧
      emptyAlphaDFA.mooreStrictRefinements = 0 ∧
      blockCount emptyAlphaDFA.reachableFinDA.mooreFinalVec.get = 1 := by
  decide

-- Tight `n - 2` unary chain witness.
example :
    chain4DFA.reachableList.length = 4 ∧
      chain4DFA.mooreInitialBlocks = 2 ∧
      chain4DFA.mooreStrictRefinements = 2 ∧
      blockCount chain4DFA.reachableFinDA.mooreFinalVec.get = 4 ∧
      chain4DFA.distinguishingWord 0 1 (by decide) (by decide) = some [0, 0] ∧
      chain4DFA.distinguishingWord 1 2 (by decide) (by decide) = some [0] ∧
      chain4DFA.distinguishingWord 2 3 (by decide) (by decide) = some [] := by
  decide

-- Quotient minimization checks (`mooreMinStates`, `mooreBlock`, and minimized DFA acceptance).
example :
    demoDFA.mooreMinStates = 4 ∧
      demoDFA.mooreBlock 1 (by decide) = demoDFA.mooreBlock 2 (by decide) ∧
      demoDFA.mooreMinimize.mtr demoDFA.mooreMinimize.start [0, 1] ∈ demoDFA.mooreMinimize.accept ∧
      demoDFA.mooreMinimize.mtr demoDFA.mooreMinimize.start [1, 1] ∈ demoDFA.mooreMinimize.accept ∧
      demoDFA.mooreMinimize.mtr demoDFA.mooreMinimize.start [0, 0] ∉ demoDFA.mooreMinimize.accept ∧
      demoDFA.mooreMinimize.mtr demoDFA.mooreMinimize.start [] ∉ demoDFA.mooreMinimize.accept ∧
      unreachOnlyAccDFA.mooreMinStates = 1 ∧
      unreachOnlyAccDFA.mooreMinimize.start ∉ unreachOnlyAccDFA.mooreMinimize.accept ∧
      allAccDFA.mooreMinStates = 1 ∧
      allAccDFA.mooreMinimize.start ∈ allAccDFA.mooreMinimize.accept ∧
      allAcc4DFA.mooreMinStates = 1 ∧
      allAcc4DFA.mooreMinimize.start ∈ allAcc4DFA.mooreMinimize.accept ∧
      emptyAlphaDFA.mooreMinStates = 1 ∧
      chain4DFA.mooreMinStates = 4 := by
  decide

/-- Regex with 4 reachable normalized Brzozowski derivatives that collapses to 3 minimal states. -/
@[expose] def rShrink : RegularExpression (Fin 2) :=
  char (0 : Fin 2) * (char (0 : Fin 2)).star +
    char (1 : Fin 2) * (1 + char (0 : Fin 2) * (char (0 : Fin 2)).star)

/-- Two-letter regex `01` whose start and dead derivative states separate only at length 2. -/
@[expose] def rTwoStep : RegularExpression (Fin 2) :=
  char (0 : Fin 2) * char (1 : Fin 2)

/-- Regex `(0 + 1)* 0 1` recognizing binary words ending in `01`. -/
@[expose] def rEnd01 : RegularExpression (Fin 2) :=
  (char (0 : Fin 2) + char (1 : Fin 2)).star * char (0 : Fin 2) * char (1 : Fin 2)

-- Direct `RegularExpression.reachableDerivDA` minimization and distinguishing words.
example :
    rShrink.reachableDerivFinset.card = 4 ∧
      rShrink.reachableDerivDA.mooreMinStates = 3 ∧
      rShrink.reachableDerivDA.tr rShrink.reachableDerivDA.start 0 ≠
        rShrink.reachableDerivDA.tr rShrink.reachableDerivDA.start 1 ∧
      rShrink.reachableDerivDA.distinguishingWord
        (rShrink.reachableDerivDA.tr rShrink.reachableDerivDA.start 0)
        (rShrink.reachableDerivDA.tr rShrink.reachableDerivDA.start 1)
        (mem_reachableList_reachableDerivDA rShrink _)
        (mem_reachableList_reachableDerivDA rShrink _) = none := by
  decide

example :
    rTwoStep.reachableDerivDA.mooreMinStates = 4 ∧
      rTwoStep.reachableDerivDA.distinguishingWord
        rTwoStep.reachableDerivDA.start
        (rTwoStep.reachableDerivDA.tr rTwoStep.reachableDerivDA.start 1)
        (mem_reachableList_reachableDerivDA rTwoStep _)
        (mem_reachableList_reachableDerivDA rTwoStep _) = some [0, 1] ∧
      rEnd01.reachableDerivDA.mooreMinStates = 3 ∧
      rEnd01.reachableDerivDA.mooreMinimize.mtr rEnd01.reachableDerivDA.mooreMinimize.start
        [0, 1, 0, 1] ∈ rEnd01.reachableDerivDA.mooreMinimize.accept ∧
      rEnd01.reachableDerivDA.mooreMinimize.mtr rEnd01.reachableDerivDA.mooreMinimize.start
        [0, 1, 0] ∉ rEnd01.reachableDerivDA.mooreMinimize.accept := by
  decide

/-- Combining the general minimality theorem with the `decide` evaluation on `rShrink` certifies
that `rShrink.matches'` has exactly `3` Myhill-Nerode classes. -/
theorem card_nerodeQuotient_rShrink : Nat.card rShrink.matches'.NerodeQuotient = 3 := by
  have hmin := (isMinimalAutomaton_mooreMinimize_reachableDerivDA rShrink).2
  have hcard : rShrink.reachableDerivDA.mooreMinStates = 3 := by decide
  rw [← hmin, Nat.card_eq_fintype_card, Fintype.card_fin, hcard]

end CslibFrontierTests.Computability.Automata.DA.MooreMinimization
