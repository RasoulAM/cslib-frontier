/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.AcceptingSpace
import CslibFrontier.Computability.Circuit.Boolean.Tableau.GuessHorizon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.AlternatingQueryMachine.Compiler
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Deterministic time to accepting-tree alternating space

In [Chandra, Kozen and Stockmeyer, Definition 2.5][ChandraKozenStockmeyer1981], the machine
recognizes the language by ordinary acceptance, and each positive input has a finite accepting
tree within the space bound. There need not be a bound on every branch. Here a bound of radius
`r` means that the heads of all work tapes stay in `[-r, r]` at every node of that tree. For a
fixed machine with `k` work tapes this costs at most `k * (2 * r + 1)` visited cells on each branch.
The source measures nonblank work-tape contents in a model that cannot erase a cell to blank.

A deterministic computation taking at most `T(n)` steps has an alternating accepting tree in
space `O(log (T(n) + 1) + 1)` when `T(n) ≥ n`
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981]. This module treats
the native `DTIME` decider model, which bounds the running time on negative inputs too. The
machine guesses a horizon and checks the output in its local tableau game, keeping only one
wire claim at once.
The deadline is only used to prove there is a good guess. It is not computed by the simulator,
and branches that never stop guessing need not halt or have bounded space. This theorem therefore
does not assert the stronger all-branch `ASPACE` inclusion.

## Main definitions

* `Cslib.Complexity.AcceptingTreeASPACE`: languages recognized by a bounded accepting tree.

## Main results

* `Cslib.Complexity.DTIME_subset_acceptingTreeASPACE`: deterministic time is logarithmic
  accepting-tree space without constructibility.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM
open Circuits.Boolean.Tableau.ValueGame

variable {α : Type} {enc : α ↪ List Bool}

/-- Alternating space bounded on an accepting tree. One binary multitape machine recognizes
the language by ordinary acceptance; each positive input has an accepting tree within radius
`c * s n`, where `n` is the encoded input length. Negative inputs have no accepting tree,
even without the bound.

If `s n = 0`, all work heads must stay at the origin at every node of the accepting tree.
This applies at lengths zero and one for `s := Nat.log2`; use `fun n => Nat.log2 n + 1`
to allow a positive radius at these lengths. -/
def AcceptingTreeASPACE (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State) (c : ℕ),
    (∀ a, a ∈ A ↔ atm.Accepts (enc a)) ∧
      ∀ a ∈ A, atm.AcceptsInWindow (c * s (enc a).length) (atm.toPTM.toNTM.initCfg (enc a))}

/-- **Native deterministic deciders use logarithmic accepting-tree space**, with no
constructibility assumption on `T`. This is the decider case of
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981]: `DTIME` bounds the
running time on both positive and negative inputs. Its affine constants affect only the
constant in the space bound. -/
theorem DTIME_subset_acceptingTreeASPACE (T : ℕ → ℕ) (hT : ∀ n, n ≤ T n) :
    DTIME enc T ⊆ AcceptingTreeASPACE enc (fun n => Nat.size (T n) + 1) := by
  intro A hA
  obtain ⟨c₁, c₂, k, State, hState, tm, htm⟩ := hA
  classical
  let : Fintype State := Fintype.ofFinite State
  obtain ⟨d, hd⟩ := exists_accepts_horizonMachineWithin (tm := tm)
  let S (a : α) := Nat.log2 (enc a).length + 1
  obtain ⟨k', State', hState', atm, c, hcompile⟩ :=
    AlternatingQueryMachine.exists_acceptingWindowCompiler (horizonMachine tm)
      horizonQuery_inSpace horizonNext_inSpace horizonHalted_inSpace horizonAccept_inSpace
      horizonUniversal_inSpace (fun a => horizonStart (enc a).length) S (fun _ => le_rfl)
      (horizonInit_inSpace enc)
  have hcorrect (a : α) : a ∈ A ↔ atm.Accepts (enc a) :=
    ((hcompile a).1.trans ((accepts_horizonMachine_iff (htm a)).trans
      (by by_cases ha : a ∈ A <;> simp [indicator, ha]))).symm
  let E := 21 + 12 * (Nat.size (c₁ + 1) + Nat.size (c₂ + 1)) + d
  refine ⟨k', State', hState', atm, c * E, hcorrect, fun a ha => ?_⟩
  have hy : tm.ComputesInTimeAndSpace (enc a) [true] (c₁ * T (enc a).length + c₂)
      (c₁ * T (enc a).length + c₂) := by simpa [indicator, ha] using htm a
  refine ((hcompile a).2 _ (hd hy)).mono ?_
  let n := (enc a).length
  let H := max (n + 1) (c₁ * T n + c₂)
  have hn := Nat.size_le_size (hT n)
  have hs : Nat.log2 n + 1 ≤ Nat.size (T n) + 1 :=
    Nat.succ_le_succ ((Nat.log2_le_size n).trans hn)
  have hH : H ≤ (c₁ + 1) * T n + (c₂ + 1) := by
    change max (n + 1) (c₁ * T n + c₂) ≤ _
    rw [Nat.add_mul, one_mul]
    exact max_le (by have := hT n; omega) (by omega)
  have hsize : Nat.size H ≤ Nat.size (c₁ + 1) + Nat.size (T n) + Nat.size (c₂ + 1) + 1 := by
    have hadd := (Nat.size_le_size hH).trans (Nat.size_add_le _ _)
    have hmul := Nat.size_mul_le (c₁ + 1) (T n)
    omega
  change c * (Nat.log2 n + 1 + (8 * Nat.size n + 12 * Nat.size H + d)) ≤
    c * E * (Nat.size (T n) + 1)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hconst := Nat.mul_le_mul_left (12 * (Nat.size (c₁ + 1) + Nat.size (c₂ + 1)) + d)
    (show 1 ≤ Nat.size (T n) + 1 from Nat.succ_le_succ (Nat.zero_le _))
  dsimp only [E]
  nlinarith only [hn, hs, hsize, hconst]

end Cslib.Complexity
