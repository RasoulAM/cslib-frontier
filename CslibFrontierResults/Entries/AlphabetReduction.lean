/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction.TimeSpace

/-!
# Collected results: alphabet reduction for multitape Turing machines

Registers the library-original alphabet-reduction theorem in the native multitape model
(`original := true`, `sources := []`). The construction is classical; the scope credits it and
says what is specific to this model. No correspondence with a cited endpoint is claimed (#4711).
-/

register_result "multitape-alphabet-reduction" where
  title := "Alphabet reduction: a deterministic k-tape machine over Γ, on binary inputs and \
    outputs embedded in Γ, is simulated by a k-tape machine whose work tapes hold only the blank \
    and one symbol, in 3⌈log₂ (|Γ| + 1)⌉ times the time and 2⌈log₂ (|Γ| + 1)⌉ + 1 times the space"
  topic := "time complexity"
  original := true
  sources := []
  theorems := [Turing.MultiTapeTM.exists_computesFunInTimeAndSpace_of_finite_alphabet]
  corollaries := [Turing.MultiTapeTM.ComputableInTimeAndSpace.of_finite_alphabet,
    Turing.MultiTapeTM.ComputesInTimeAndSpace.alphabetReduce]
  scope := "Library-original statement in the native multitape model; the construction is \
    classical. The model is this library's: a deterministic tm : Turing.MultiTapeTM k Γ Q has a \
    read-only input tape holding the input between two blank end cells, its head moving both \
    ways; k work tapes, infinite in both directions and initially blank, with heads starting at \
    cell 0; and a write-only output tape receiving at most one symbol per step. One alphabet Γ \
    serves all tapes, the blank is not in Γ, there is no start symbol, and k counts the work \
    tapes only. Time is the number of steps to halting; space is the number of distinct \
    work-tape cells the heads occupy, start cells included, summed over the tapes; both bounds \
    are per input. Statement: if tm, with Γ and Q finite, computes f within time t a and space \
    s a on inputs and outputs given by binary encodings embedded in Γ by ι : Bool ↪ Γ, then a \
    machine with k work tapes over Bool and finitely many states computes f, reading the input \
    unencoded, within 3 * w * t a steps and (2 * w + 1) * s a cells for \
    w = Nat.clog 2 (card Γ + 1), and its work tapes only ever hold the blank and true. Each \
    symbol, the blank included, is written as a block of w cells with the blank in place of \
    false; the simulator's heads use cells left of their start cells. Historical credit: the \
    block coding is the construction of Reischuk1999, Theorem 1.4.10 (Alphabet-Reduktion), \
    p. 54, whose proof writes the blank in place of 0, and of AroraBarak07, Claim 1.8. No \
    correspondence with either is claimed: Reischuk's text does not fix whether the machines of \
    Theorem 1.4.10 have a separate input tape (by his general rule, Section 1.1.2, the input is \
    on the first of the counted tapes), and Arora and Barak's k tapes are one-way with a start \
    symbol and include the input tape and a read-write output tape. The comparison is in the \
    module docstring of TimeSpace.lean and tracked in #4711."
