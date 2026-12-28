/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProgData

/-!
# The clocked run of the checking program

[Fortnow2026, Section 5.3]. The clocked query `lazyAccepts qClock e s (vOf d ++ π)` runs the
machine described by `e` on `delimit s ++ vOf d ++ π`, which is the encoding `pinEnc ⟨s, d, π⟩` of
the data, for `2 ^ |s|` steps. For the description `e` of a machine for the checking program
`Cslib.Complexity.TwoQueries.Pfun`, this clocked query is the checking program on the data whenever
`2 ^ |s|` is at least the time bound of the machine on `pinEnc ⟨s, d, π⟩`:
`Cslib.Complexity.TwoQueries.nonempty_progCode`. This is a statement about the clocked query only.
The tableau of `Cslib.Complexity.TwoQueries.exists_qMachine` decides the clocked query only when it
also has room for the input and enough steps for the simulation (`TabData.sat_iff`); the layer that
proves the numeric facts provides these bounds.

## Main definitions

* `Cslib.Complexity.TwoQueries.ProgCode`: a description of a machine for the checking program,
  with a time bound and the equivalence of the clocked query with the program.

## Main results

* `Cslib.Complexity.TwoQueries.nonempty_progCode`: such a description exists.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
  _root_.Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity.Diagonal

variable {E A : Set Str}

/-- **The description of a machine for the checking program** with a time bound: the clocked query
on the description is the checking program on the data whenever the clock is at least the time
bound on the encoded data. -/
structure ProgCode (I : PIngr E A) where
  /-- The description of the machine. -/
  e : Str
  /-- The time bound. -/
  T : ℕ → ℕ
  /-- The time bound is polynomial. -/
  T_poly : PolynomiallyBounded T
  /-- The clocked query on `pinEnc ⟨s, d, π⟩` is the checking program, given enough clock. -/
  spec : ∀ (s : Str) (d : PDat) (π : Str), T (pinEnc ⟨s, d, π⟩).length ≤ 2 ^ s.length →
    (lazyAccepts qClock e s (vOf d ++ π) = true ↔ Pfun I ⟨s, d, π⟩ = true)

/-- **A machine for the checking program has a description** whose clocked query is the checking
program for every clock of at least its polynomial time bound. -/
theorem nonempty_progCode (I : PIngr E A) : Nonempty (ProgCode I) := by
  obtain ⟨t, sp, ht, hs, k, State, hfin, tm, htm⟩ := Pfun_polyTime I
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  refine ⟨⟨eDesc (desc eS eBit tm), t, ht, fun s d π hT => ?_⟩⟩
  rw [lazyAccepts_desc_iff eS tm qClock s (vOf d ++ π)]
  have hrun := (htm ⟨s, d, π⟩).runFrom_of_le (J := qClock s (vOf d ++ π))
    (by simpa [qClock] using hT)
  have hin : delimit s ++ (vOf d ++ π) = pinEnc ⟨s, d, π⟩ := rfl
  rw [hin]
  rw [hrun.2]
  simp only [encBool_apply, List.cons.injEq, and_true]
  exact ⟨fun h => h.2, fun h => ⟨hrun.1, h⟩⟩

end Cslib.Complexity.TwoQueries
