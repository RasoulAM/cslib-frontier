/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount

/-!
# Positive acceptance probability in logarithmic space

The native nondeterministic transition relation can offer more than two actions or none.
`Turing.MultiTapeNTM.choiceTable` scans the available actions with fair coins, rejecting if
there are none. Each legal move is possible, but the moves need not be equally likely.
Conversely, the nondeterministic view of a fair-coin machine can follow any accepting coin string.

## Main results

* `Turing.MultiTapeNTM.accepts_iff_choiceTable_acceptCoins_pos`: the table has a positive
  accepting count at any halting clock exactly when the original machine accepts.
* `Cslib.Complexity.mem_NL_iff_exists_acceptCoins_pos`: an independent characterization of
  native `NL` by positive acceptance probability, with no constant success guarantee.
-/

public section

namespace Turing.MultiTapeNTM

/-- At any clock bounding all branches of the choice table, its accepting coin strings
detect precisely the existence of an accepting computation of the source machine. -/
theorem accepts_iff_choiceTable_acceptCoins_pos {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM k Bool State) {input : List Bool} {t : ℕ}
    (ht : ntm.choiceTable.toNTM.RunsInTime input t) :
    ntm.Accepts input ↔ 0 < ntm.choiceTable.acceptCoins input t := by
  rw [← ntm.choiceTable.accepts_toNTM_iff ht]
  constructor
  · rintro ⟨p, hh, hout⟩
    obtain ⟨coins, -, hcoins⟩ := exists_runClosedCoins_choiceTable p hh hout
    let bits := coins ++ List.replicate t false
    obtain ⟨q, hhead, -, hlast⟩ := (ntm.choiceTable.exists_runPath_toNTM_iff
      (c := ntm.choiceTable.toNTM.initCfg input)).mpr ⟨bits, rfl, rfl⟩
    refine ⟨⟨q, hhead⟩, hlast ▸ ntm.choiceTable.halted_stepCoins ht (by simp [bits]), ?_⟩
    have h := hcoins (List.replicate t false)
    rw [MultiTapePTM.runClosedCoins_eq_output_stepCoins] at h
    exact hlast ▸ h
  · rintro ⟨p, -, hout⟩
    obtain ⟨coins, -, hcoins⟩ := (ntm.choiceTable.exists_runPath_toNTM_iff
      (c := ntm.choiceTable.toNTM.initCfg input)).mp ⟨p.toRunPath, p.head_eq, rfl, rfl⟩
    apply accepts_of_runClosedCoins_choiceTable (coins := coins)
    rw [MultiTapePTM.runClosedCoins_eq_output_stepCoins]
    exact hcoins.symm ▸ hout

end Turing.MultiTapeNTM

namespace Cslib.Complexity

open _root_.Turing

/-- **`NL` is positive-probability logspace.** One finite-state fair-coin machine, using
logarithmic space and halting within a polynomial clock on every branch, accepts some coin
string exactly on members. A single accepting string out of `2 ^ t` suffices at time `t`;
unlike `RL` or `BPL`, no fixed fraction is required on members. -/
theorem mem_NL_iff_exists_acceptCoins_pos {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NL enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c d : ℕ),
        M.RunsInLogSpace enc c d ∧
          ∀ a, a ∈ A ↔ 0 < M.acceptCoins (enc a) (polyClock d (enc a).length) := by
  constructor
  · rintro ⟨k, State, _, N, c, hN⟩
    have hhalt (a : α) : ∃ t, N.choiceTable.toNTM.RunsInTime (enc a) t := by
      obtain ⟨_, ht⟩ := hN.exists_runsInTime a
      exact ⟨_, N.runsInTime_choiceTable ht⟩
    obtain ⟨d, hd⟩ := N.choiceTable.exists_runsInLogSpace
      (fun a => N.runsInSpace_choiceTable (hN.recognizesInSpace a).1) hhalt
    exact ⟨k, _, inferInstance, N.choiceTable, c, d, hd, fun a =>
      (hN.recognizesInSpace a).2.trans
        (N.accepts_iff_choiceTable_acceptCoins_pos (hd.runsInTime a))⟩
  · rintro ⟨k, State, hfin, M, c, d, hM, ha⟩
    exact ⟨k, State, hfin, M.toNTM, c, fun a =>
      ⟨hM.runsInSpace a, (ha a).trans (M.accepts_toNTM_iff (hM.runsInTime a)).symm⟩,
      fun a => ⟨_, hM.runsInTime a⟩⟩

end Cslib.Complexity
