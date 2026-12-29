/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Basic
public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Hardness.Construction
import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Hardness.Avoider
import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Hardness.Enforcer
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Rename

/-! # The reduction from TQBF to avoider-enforcer games

The gadget game of a closed alternating prenex CNF formula, as an `AvoiderEnforcerInstance`: the
cells are numbered by `Nat.pair tag index`, the avoider sets are lists of these numbers, and the
enforcer moves first. The avoider wins the instance exactly when the formula is true. This is the
correctness of an adaptation of the gadget reduction in the proof of [Gledel and Oijid, Theorem
2][GledelOijid2023], with the enforcer moving first, existential-first formulas in any CNF, and
`10n + 2` cells, as described in the construction module. Its polynomial time and the hardness
statements are in `Cslib.Complexity.AvoiderEnforcer_pspaceComplete` and the results after it.

## Main results

* `Cslib.Complexity.AvoiderEnforcerReduction.mem_AvoiderEnforcer_gameInstance_iff`: the avoider
  wins the gadget game exactly when the formula game is a win for the satisfier.
* `Cslib.Complexity.AvoiderEnforcerReduction.reduce_mem_iff`: correctness of the reduction
  from `TQBFCNF`.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.Complexity.AvoiderEnforcerReduction

open GameTheory.Positional NCL.QBF

variable {n : ℕ} {ms : List (List Bool)}

/-- Numbers the cells by `Nat.pair tag index`. -/
@[expose] def Cell.code : Cell → ℕ
  | .s i => Nat.pair 0 i
  | .a i => Nat.pair 1 i
  | .b i => Nat.pair 2 i
  | .c i => Nat.pair 3 i
  | .lit i p => Nat.pair (if p then 4 else 5) i

theorem Cell.code_injective : Function.Injective Cell.code := by
  intro x y h
  cases x <;> cases y <;> simp_all [Cell.code, Nat.pair_eq_pair] <;> grind

/-- The numbering of the cells, as an embedding. -/
@[expose] def Cell.codeEmb : Cell ↪ ℕ := ⟨Cell.code, Cell.code_injective⟩

/-- The gadget game for a formula with `n` rounds and clause masks `ms`, with the enforcer
moving first. -/
@[expose] def gameInstance (n : ℕ) (ms : List (List Bool)) : AvoiderEnforcerInstance :=
  ⟨(cells n).map Cell.code, (setList n ms).map (·.map Cell.code), false⟩

/-- The avoider sets lie on the board. -/
private theorem mem_cells_of_mem_setList {S : List Cell} (hS : S ∈ setList n ms) {x : Cell}
    (hx : x ∈ S) : x ∈ cells n := by
  rcases mem_setList.1 hS with ⟨i, hi, hS⟩ | rfl | ⟨m, -, rfl⟩
  · simp only [gadgetSets, kind] at hS
    split_ifs at hS <;> simp only [lsets, emb, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hS <;>
      rcases hS with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl | rfl <;> simp [mem_cells] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [mem_cells]
  · obtain ⟨i, hi, p, -, rfl | rfl⟩ := mem_clauseSet.1 hx
    · simpa [mem_cells] using hi
    · unfold clauseCell
      split_ifs <;> simp [mem_cells] <;> omega

private theorem avoiderSets_gameInstance (j : Fin (gameInstance n ms).sets.length) :
    (gameInstance n ms).avoiderSets j =
      (sets n ms ⟨j, by simpa [gameInstance] using j.isLt⟩).map Cell.codeEmb := by
  have hjl : j.val < (setList n ms).length := by simpa [gameInstance] using j.isLt
  have hS := List.getElem_mem hjl
  have hj : (gameInstance n ms).sets[j] = (setList n ms)[j.val].map Cell.code :=
    List.getElem_map ..
  ext v
  rw [AvoiderEnforcerInstance.avoiderSets, hj]
  simp only [AvoiderEnforcerInstance.board, gameInstance, sets, Finset.mem_inter,
    List.mem_toFinset, Finset.mem_map, Cell.codeEmb, Function.Embedding.coeFn_mk, List.mem_map]
  exact ⟨fun h => h.1, fun ⟨x, hx, e⟩ => ⟨⟨x, hx, e⟩, x, mem_cells_of_mem_setList hS hx, e⟩⟩

/-- **The avoider wins the gadget game exactly when the satisfier wins the formula game.** -/
theorem mem_AvoiderEnforcer_gameInstance_iff :
    gameInstance n ms ∈ AvoiderEnforcer ↔ Win n ms [] := by
  rw [mem_AvoiderEnforcer, avoiderWins_iff_avoiderWinsAt]
  have hboard : (gameInstance n ms).board = (cells n).toFinset.map Cell.codeEmb := by
    ext v
    simp [AvoiderEnforcerInstance.board, gameInstance, Cell.codeEmb]
  have hsets (M : Finset ℕ) : (∀ j, ¬ (gameInstance n ms).avoiderSets j ⊆ M) ↔
      ∀ j, ¬ (sets n ms j).map Cell.codeEmb ⊆ M := by
    simp only [avoiderSets_gameInstance]
    exact ⟨fun h j => h ⟨j, by simp [gameInstance]⟩, fun h j => h _⟩
  rw [show (gameInstance n ms).first = .enforcer from rfl, hboard,
    show (∅ : Finset ℕ) = (∅ : Finset Cell).map Cell.codeEmb from rfl]
  rw [show AvoiderWinsAt (gameInstance n ms).avoiderSets _ _ _ ↔
      AvoiderWinsAt (fun j => (sets n ms j).map Cell.codeEmb) _ _ _ from
    ⟨.of_sets fun M => (hsets M).1, .of_sets fun M => (hsets M).2⟩, avoiderWinsAt_map_iff]
  exact ⟨fun h => by_contra fun hw => (enforcerWinsAt_of_not_win hw).not_avoiderWinsAt h,
    avoiderWinsAt_of_win⟩

/-- **The reduction** from `TQBFCNF`: the gadget game of the normalized formula. -/
@[expose] def reduce (x : PrenexCNF) : AvoiderEnforcerInstance :=
  gameInstance (Source.normalize x).rounds.length
    (Source.masks (Source.normalize x).rounds (Source.normalize x).matrix)

/-- **Correctness of the reduction.** -/
theorem reduce_mem_iff (x : PrenexCNF) : reduce x ∈ AvoiderEnforcer ↔ x ∈ TQBFCNF := by
  rw [reduce, mem_AvoiderEnforcer_gameInstance_iff,
    ← mem_TQBFCNF_iff_win _ (Source.normalize_closed x), Source.normalize_mem_iff]

end Cslib.Complexity.AvoiderEnforcerReduction
