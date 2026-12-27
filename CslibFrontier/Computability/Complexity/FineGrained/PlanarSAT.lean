/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.PlanarPositiveOneInThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.SATWidthGuard
import Mathlib.Tactic.Linarith

/-!
# SH and randomized SH lower bounds for planar satisfiability

Quadratic planarization and exponent transfer [MITHardnessGroup2026SH, Theorem 3.1]
rule out fixed powers below one half in the number of occurring variables. The planar
languages use the native binary CNF encoding and require an orthogonal incidence drawing
to exist. The input consists of the formula. The same reductions transfer randomized SH
through one call to the bounded-error target solver, using the randomized transfer
framework of [MITHardnessGroup2026SH, Theorem 7.1(b)].

## Main results

* `Cslib.Complexity.SH.not_decidableInPowerExpTime_planarThreeSATThree`: planar 3SAT
  with at most three literal occurrences per variable.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_planarPositiveOneInExactThreeSATThree`:
  planar positive exact-one SAT with exactly three distinct variables per clause and
  at most three occurrences per variable.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_planarPositiveOneInThreeSATThree`:
  the positive exact-one variant allowing shorter clauses.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_planarThreeSATThree`,
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_planarPositiveOneInExactThreeSATThree`,
  and `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_planarPositiveOneInThreeSATThree`:
  bounded-error lower bounds for the same three languages.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

/-- Under SH, formula-only planar 3SAT with at most three occurrences per variable
admits no fixed exponent power below one half in the number of occurring variables. -/
theorem SH.not_decidableInPowerExpTime_planarThreeSATThree (h : SH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬DecidableInPowerExpTime PlanarThreeSATThree encCNF CNF.numVars p :=
  h.not_decidable_of_widthGuard (d := 2) two_pos hp (by
      rw [Nat.cast_two]
      linarith)
    computableInPolyTime_toPlanarThreeSAT
    (fun φ => (mem_PlanarThreeSATThree_toPlanarThreeSAT_iff φ).symm)
    fun _ => numVars_toPlanarThreeSAT_le

/-- Under SH, formula-only planar positive exact-one SAT with three distinct variables per clause
and at most three occurrences per variable admits no fixed exponent power below one half in the
number of occurring variables. -/
theorem SH.not_decidableInPowerExpTime_planarPositiveOneInExactThreeSATThree (h : SH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬DecidableInPowerExpTime PlanarPositiveOneInExactThreeSATThree encCNF CNF.numVars p :=
  h.not_decidable_of_widthGuard (d := 2) two_pos hp (by
      rw [Nat.cast_two]
      linarith)
    computableInPolyTime_toPlanarPositiveOneInExactThreeSATThree
    (fun φ => (mem_PlanarPositiveOneInExactThreeSATThree_toPlanar_iff φ).symm)
    fun _ => numVars_toPlanarPositiveOneInExactThreeSATThree_le

/-- Under SH, formula-only planar positive exact-one SAT of width and occurrence at most three
admits no fixed exponent power below one half in the number of occurring variables. -/
theorem SH.not_decidableInPowerExpTime_planarPositiveOneInThreeSATThree (h : SH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬DecidableInPowerExpTime PlanarPositiveOneInThreeSATThree encCNF CNF.numVars p :=
  h.not_decidable_of_widthGuard (d := 2) two_pos hp (by
      rw [Nat.cast_two]
      linarith)
    computableInPolyTime_toPlanarPositiveOneInExactThreeSATThree
    (fun φ => (mem_PlanarPositiveOneInThreeSATThree_toPlanar_iff φ).symm)
    fun _ => numVars_toPlanarPositiveOneInExactThreeSATThree_le

/-- Under randomized SH, planar 3SAT with at most three occurrences per variable has no
bounded-error formula-only solver at any positive variable-count power below one half. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_planarThreeSATThree (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬SolvesWithErrorInPowerExpTime (ofSet PlanarThreeSATThree) encCNF ErrorModel.bounded
      CNF.numVars p :=
  h.not_solves_of_widthGuard (d := 2) two_pos hp (by
      rw [Nat.cast_two]
      linarith)
    computableInPolyTime_toPlanarThreeSAT
    (fun φ => (mem_PlanarThreeSATThree_toPlanarThreeSAT_iff φ).symm)
    fun _ => numVars_toPlanarThreeSAT_le

/-- Under randomized SH, planar positive exact-one SAT with exactly three distinct variables per
clause and at most three occurrences per variable has no bounded-error formula-only solver at any
positive variable-count power below one half. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_planarPositiveOneInExactThreeSATThree
    (h : rSH) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬SolvesWithErrorInPowerExpTime (ofSet PlanarPositiveOneInExactThreeSATThree) encCNF
      ErrorModel.bounded CNF.numVars p :=
  h.not_solves_of_widthGuard (d := 2) two_pos hp (by
      rw [Nat.cast_two]
      linarith)
    computableInPolyTime_toPlanarPositiveOneInExactThreeSATThree
    (fun φ => (mem_PlanarPositiveOneInExactThreeSATThree_toPlanar_iff φ).symm)
    fun _ => numVars_toPlanarPositiveOneInExactThreeSATThree_le

/-- Under randomized SH, planar positive exact-one SAT with width and occurrence at most three
has no bounded-error formula-only solver at any positive variable-count power below one half. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_planarPositiveOneInThreeSATThree
    (h : rSH) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬SolvesWithErrorInPowerExpTime (ofSet PlanarPositiveOneInThreeSATThree) encCNF
      ErrorModel.bounded CNF.numVars p :=
  h.not_solves_of_widthGuard (d := 2) two_pos hp (by
      rw [Nat.cast_two]
      linarith)
    computableInPolyTime_toPlanarPositiveOneInExactThreeSATThree
    (fun φ => (mem_PlanarPositiveOneInThreeSATThree_toPlanar_iff φ).symm)
    fun _ => numVars_toPlanarPositiveOneInExactThreeSATThree_le

end Cslib.Complexity
