/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Immune.Complete
public import CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Immune.PriorityDiagonal
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# A `P`-bi-immune problem in `E`

Exponential time contains `P`-bi-immune problems [Balcázar and Schöning][BalcazarSchoening1985].
This module constructs one by a priority (slow) diagonalization over all machines,
`Cslib.Complexity.BiImmune.language`, and proves that it is in `E`
(`Cslib.Complexity.BiImmune.language_mem_E`) and `P`-bi-immune
(`Cslib.Complexity.BiImmune.isBiImmune_language`).

Words are enumerated by index (`Cslib.Complexity.Ladner.word`), as are machines: the machine with
index `i` is the one described at the start of the `i`-th word, run by the universal function
(`Cslib.Complexity.Ladner.runIndexed`). Requirement `e` concerns the machine with index `e / 2`.
It asks for a word accepted by that machine inside the language when `e` is even, and outside it
when `e` is odd. At stage `n`, requirement `e` is *eligible* (`Cslib.Complexity.BiImmune.Eligible`)
when `e < n`, it has not acted before, and the machine accepts the `n`-th word within `n` steps.
The least eligible requirement `e`, if any, acts (`Cslib.Complexity.BiImmune.act` is `e + 1`). The
`n`-th word belongs to the language exactly when the requirement acting at stage `n` is even.
Otherwise the word stays outside.

Each requirement acts at most once. If the machine of requirement `e` accepts at infinitely many
stages, then `e` eventually acts: past the finitely many actions of smaller requirements, `e` is
the least eligible requirement (`Cslib.Complexity.BiImmune.exists_act_eq_succ`). Let `B` be an
infinite problem in `P`, decided by a machine within a polynomial time bound, and let `i` be an
index of that machine. The words of `B` have unboundedly large indices, and from some point on
the time bound is below the index. So both requirements `2 i` and `2 i + 1` act, at stages whose
words the machine accepts. These words are in `B`, one inside the language and one outside
(`Cslib.Complexity.BiImmune.exists_act_mem`). Hence the language is `P`-bi-immune
(`Cslib.Complexity.isBiImmune_P_iff`).

Stage `n` runs at most `n` machines for `n` steps each, so the table of the first `n` actions is
polynomial-time in `n` in unary (`Cslib.Complexity.BiImmune.computableInPolyTime_table`). The word
`y` has index below `2 ^ (|y| + 1)`, so its membership is computed in polynomial time from
`(y, 2 ^ |y|)`, and the language is in `E`
(`Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`).

By Berman's theorem (`CslibFrontier.Computability.Complexity.Classes.Immune.Complete`), the language
is
not complete for `E` or `EXP` (`Cslib.Complexity.BiImmune.not_polyTimeComplete_E_language`,
`Cslib.Complexity.BiImmune.not_polyTimeComplete_EXP_language`).

The problem is decidable, so every machine deciding it runs in superpolynomial time on almost every
instance (`Cslib.Complexity.BiImmune.isPolyTimeCore_univ_language`): the universe is a polynomial
complexity core (`CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore`).

## Main definitions

* `Cslib.Complexity.BiImmune.accepts`: the machine of a requirement accepts at a stage.
* `Cslib.Complexity.BiImmune.actStep`, `Cslib.Complexity.BiImmune.table`,
  `Cslib.Complexity.BiImmune.act`: the requirement acting at each stage.
* `Cslib.Complexity.BiImmune.language`: the `P`-bi-immune problem.

## Main results

* `Cslib.Complexity.BiImmune.act_eq_succ_iff`, `Cslib.Complexity.BiImmune.act_eq_zero_iff`: the
  least eligible requirement acts.
* `Cslib.Complexity.BiImmune.exists_act_eq_succ`: a requirement whose machine accepts at
  infinitely many stages acts.
* `Cslib.Complexity.BiImmune.language_mem_E`: the problem is in `E`.
* `Cslib.Complexity.BiImmune.isBiImmune_language`: the problem is `P`-bi-immune.
* `Cslib.Complexity.BiImmune.exists_mem_E_isBiImmune_P`,
  `Cslib.Complexity.BiImmune.exists_mem_EXP_isBiImmune_P`: `E`, and so `EXP`, contain
  `P`-bi-immune problems.
* `Cslib.Complexity.BiImmune.not_polyTimeComplete_E_language`,
  `Cslib.Complexity.BiImmune.not_polyTimeComplete_EXP_language`: the problem is not complete for
  `E` or `EXP` under polynomial-time many-one reductions.
* `Cslib.Complexity.BiImmune.isPolyTimeCore_univ_language`,
  `Cslib.Complexity.BiImmune.exists_mem_E_isPolyTimeCore_univ`: every machine deciding the problem
  runs in superpolynomial time almost everywhere.

## References

* [J. L. Balcázar, U. Schöning, *Bi-immune sets for complexity classes*][BalcazarSchoening1985]
-/

public section

namespace Cslib.Complexity.BiImmune

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Ladner

/-! ### The construction -/

/-- The machine of requirement `e` accepts at stage `n`: the machine with index `e / 2` accepts the
`n`-th word within `n` steps. -/
def accepts (e n : ℕ) : Bool :=
  decide (runIndexed (e / 2) (word n) n = ([eBit true], true))

/-- The action at stage `T.length`, from the table `T` of the earlier actions: `e + 1` for the
least requirement `e < T.length` that has not acted and whose machine accepts, or `0`. -/
def actStep (T : List ℕ) : ℕ := PriorityDiagonal.actStep accepts T

/-- The table of the actions at the first `n` stages. -/
def table (n : ℕ) : List ℕ := PriorityDiagonal.table accepts n

/-- The action at stage `n`: `e + 1` if requirement `e` acts, `0` if none does. -/
def act (n : ℕ) : ℕ := PriorityDiagonal.act accepts n

/-- **The `P`-bi-immune problem**: the words whose stage is used by an even requirement. -/
def language : Set (List Bool) := {w | act (index w) % 2 = 1}

theorem mem_language_iff {w : List Bool} : w ∈ language ↔ act (index w) % 2 = 1 := Iff.rfl

theorem word_mem_language_iff {n : ℕ} : word n ∈ language ↔ act n % 2 = 1 := by
  rw [mem_language_iff, index_word]

theorem table_succ (n : ℕ) : table (n + 1) = table n ++ [act n] :=
  PriorityDiagonal.table_succ accepts n

theorem table_eq (n : ℕ) : table n = (List.range n).map act :=
  PriorityDiagonal.table_eq accepts n

@[simp]
theorem length_table (n : ℕ) : (table n).length = n :=
  PriorityDiagonal.length_table accepts n

theorem actStep_le (T : List ℕ) : actStep T ≤ T.length :=
  PriorityDiagonal.actStep_le accepts T

theorem act_le (n : ℕ) : act n ≤ n :=
  PriorityDiagonal.act_le accepts n

/-! ### The least eligible requirement acts -/

/-- Requirement `e` is eligible at stage `n`: `e < n`, it has not acted before, and its machine
accepts at stage `n`. -/
def Eligible (e n : ℕ) : Prop := PriorityDiagonal.Eligible accepts e n

/-- **The least eligible requirement acts.** -/
theorem act_eq_succ_iff {n e : ℕ} :
    act n = e + 1 ↔ Eligible e n ∧ ∀ e' < e, ¬ Eligible e' n :=
  PriorityDiagonal.act_eq_succ_iff

/-- **No requirement acts exactly when none is eligible.** -/
theorem act_eq_zero_iff {n : ℕ} : act n = 0 ↔ ∀ e, ¬ Eligible e n :=
  PriorityDiagonal.act_eq_zero_iff

/-- **Each requirement acts at most once.** -/
theorem eq_of_act_eq_succ {m n e : ℕ} (hm : act m = e + 1) (hn : act n = e + 1) : m = n :=
  PriorityDiagonal.eq_of_act_eq_succ hm hn

/-- **A requirement whose machine accepts at infinitely many stages acts**: past the finitely many
actions of smaller requirements, it is the least eligible requirement. -/
theorem exists_act_eq_succ {e : ℕ} (h : ∀ N, ∃ n ≥ N, accepts e n = true) :
    ∃ n, act n = e + 1 :=
  PriorityDiagonal.exists_act_eq_succ h

/-! ### The problem is in `E` -/

private theorem computableInPolyTime_accepts :
    ComputableInPolyTime (fun p : ℕ × ℕ => accepts p.1 p.2) (encProd encUnary encUnary)
      encBool := by
  unfold accepts
  fun_prop

/-- **The tables of actions are polynomial-time** in their length, in unary. -/
theorem computableInPolyTime_table : ComputableInPolyTime table encUnary (encList encUnary) :=
  PriorityDiagonal.computableInPolyTime_table computableInPolyTime_accepts

/-- **The actions are polynomial-time** in the stage, in unary. -/
theorem computableInPolyTime_act : ComputableInPolyTime act encUnary encUnary :=
  PriorityDiagonal.computableInPolyTime_act computableInPolyTime_accepts

/-- **The problem is in `E`**: the decision at each stage is polynomial-time in the stage
(`Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`). -/
theorem language_mem_E : language ∈ E encBits := by
  have h := computableInPolyTime_act
  change {w | act (index w) % 2 = 1} ∈ E encBits
  simpa only [decide_eq_true_eq] using
    setOf_index_mem_E_of_computableInPolyTime (sel := fun n => decide (act n % 2 = 1)) (by fun_prop)

theorem language_mem_EXP : language ∈ EXP encBits := E_subset_EXP language_mem_E

/-! ### The problem is `P`-bi-immune -/

/-- **Every infinite problem in `P` is met by requirements of both parities**: for `r < 2`, some
requirement `2 * i + r` acts at a stage whose word is in the problem. -/
theorem exists_act_mem {B : Set (List Bool)} (hB : B ∈ P encBits) (hinf : B.Infinite) {r : ℕ}
    (hr : r < 2) : ∃ i n, word n ∈ B ∧ act n = 2 * i + r + 1 :=
  PriorityDiagonal.exists_act_mem_of_P
    (fun i _ => by simp only [accepts, show (2 * i + r) / 2 = i by omega]) hB hinf

/-- **The problem is `P`-bi-immune.** -/
theorem isBiImmune_language : IsBiImmune (P encBits) language := by
  rw [isBiImmune_P_iff]
  intro B hB hinf
  obtain ⟨i, n, hn, hact⟩ := exists_act_mem hB hinf (r := 0) (by omega)
  obtain ⟨i', n', hn', hact'⟩ := exists_act_mem hB hinf (r := 1) (by omega)
  exact ⟨⟨word n, hn, by rw [word_mem_language_iff, hact]; omega⟩,
    ⟨word n', hn', by rw [word_mem_language_iff, hact']; omega⟩⟩

/-- **`E` contains a `P`-bi-immune problem** [Balcázar and Schöning][BalcazarSchoening1985]. -/
theorem exists_mem_E_isBiImmune_P : ∃ A ∈ E encBits, IsBiImmune (P encBits) A :=
  ⟨language, language_mem_E, isBiImmune_language⟩

/-- **`EXP` contains a `P`-bi-immune problem.** -/
theorem exists_mem_EXP_isBiImmune_P : ∃ A ∈ EXP encBits, IsBiImmune (P encBits) A :=
  ⟨language, language_mem_EXP, isBiImmune_language⟩

/-! ### The problem is not complete -/

/-- **The problem is not complete for `E`** under polynomial-time many-one reductions. -/
theorem not_polyTimeComplete_E_language : ¬ PolyTimeComplete @E encBits language :=
  fun h => not_isBiImmune_P_of_polyTimeComplete_E h isBiImmune_language

/-- **The problem is not hard for `E`** under polynomial-time many-one reductions. -/
theorem not_polyTimeHard_E_language : ¬ PolyTimeHard @E encBits language :=
  fun h => not_polyTimeComplete_E_language ⟨language_mem_E, h⟩

/-- **The problem is not complete for `EXP`** under polynomial-time many-one reductions. -/
theorem not_polyTimeComplete_EXP_language : ¬ PolyTimeComplete @EXP encBits language :=
  fun h => not_isBiImmune_P_of_polyTimeComplete_EXP h isBiImmune_language

/-- **The problem is not hard for `EXP`** under polynomial-time many-one reductions. -/
theorem not_polyTimeHard_EXP_language : ¬ PolyTimeHard @EXP encBits language :=
  fun h => not_polyTimeComplete_EXP_language ⟨language_mem_EXP, h⟩

/-! ### Every decider is slow almost everywhere -/

/-- The problem is decidable: it is decided within time `c₁ 2 ^ (k n) + c₂`. -/
theorem isDecidable_language : IsDecidable language encBits :=
  isDecidable_of_mem_E language_mem_E

/-- **Every machine deciding the problem runs in superpolynomial time almost everywhere**: for every
polynomially bounded `p`, it halts within `p |x|` steps on only finitely many `x`. -/
theorem isPolyTimeCore_univ_language : IsPolyTimeCore encBits language Set.univ :=
  isBiImmune_language.isPolyTimeCore_univ

/-- **`E` contains a decidable problem on which every decider runs in superpolynomial time almost
everywhere** [Balcázar and Schöning][BalcazarSchoening1985]. -/
theorem exists_mem_E_isPolyTimeCore_univ :
    ∃ A ∈ E encBits, IsDecidable A encBits ∧ IsPolyTimeCore encBits A Set.univ :=
  ⟨language, language_mem_E, isDecidable_language, isPolyTimeCore_univ_language⟩

end Cslib.Complexity.BiImmune
