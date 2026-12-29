/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the refutation for circuits with several supply rails)

import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Languages.Electrical.SeveralClampsRefutation
import CslibFrontier.Tactic.DecideParse

/-! # Tests for circuits with several supply rails that almost never settle

The circuit and its values are invented: the two-stage amplifier of the tests of `SeveralClamps`
with a hundred times the gain in its first stage. Its stages run into
supply rails at `a` and at `lim`. The certificate is the output of an untrusted generator and is
checked by the kernel (`decide +kernel`).

* **Unstable between the rails**: almost no trajectory comes to rest there, for any constant input.
* **No rest anywhere** with `1` V at the input: no other combination of states has a rest state, so
  almost no trajectory has a limit.
* **Rejections**: the certificate for a state in which a clamp conducts, a rate of zero, a rate that
  is too large, rails in the wrong order, another input, missing data, and a rest state exactly at a
  rail.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SeveralClampsRefutation

open Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

def ampText : String := "Two-stage amplifier with supply rails and too much gain
Vin in 0 dc 0 ac 1
G1 0 a in out 100m
R1 a 0 1meg
C1 a 0 10n
G2 0 lim a 0 1m
R2 lim 0 2k
C2 lim 0 1n
R3 lim out 1k
C3 out 0 100p
.end
"

/-- The netlist of `ampText`: the nodes are `in`, `a`, `out`, `lim`. -/
def amp : Netlist where
  nodes := 4
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨0, 2, .vccs (1 / 10) 1 3⟩,
    ⟨2, 0, .resistor 1000000⟩, ⟨2, 0, .capacitor (1 / 100000000)⟩, ⟨0, 4, .vccs (1 / 1000) 2 0⟩,
    ⟨4, 0, .resistor 2000⟩, ⟨4, 0, .capacitor (1 / 1000000000)⟩, ⟨4, 3, .resistor 1000⟩,
    ⟨3, 0, .capacitor (1 / 10000000000)⟩]

example : parse ampText = .ok ⟨amp, [], ["in", "a", "out", "lim"].map String.toList,
    ["Vin", "G1", "R1", "C1", "G2", "R2", "C2", "R3", "C3"].map String.toList⟩ := by decide_parse

/-- The rails at `a` and at `lim`. -/
def places : List Clamp := [⟨2, 0, 1⟩, ⟨4, 0, 1⟩]

/-- Rails at `-3` V and `5` V behind 1 Ω, at both places. -/
def rails (_ : Fin places.length) : Rails := ⟨-3, 5, 1⟩

def ampCert : UnstableModeCert where
  dec := {
    k := 3
    r := 12
    T := [[(7, 1)], [(10, 1)], [(12, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5,
      1)], [(8, 1)], [(13, 1)], [(14, 1)], [(11, 1)], [(9, 1)], [(6, 1)]]
    Tᵢ := [[(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(14, 1)], [(0, 1)], [(9,
      1)], [(13, 1)], [(1, 1)], [(12, 1)], [(2, 1)], [(10, 1)], [(11, 1)]]
    U := [[(7, 1)], [(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(8, 1)], [(14, 1)], [(4, 1)], [(9,
      1)], [(13, 1)], [(6, 1)], [(12, 1)], [(5, 1)], [(10, 1)], [(11, 1)]]
    Uᵢ := [[(1, 1)], [(3, 1)], [(2, 1)], [(4, 1)], [(7, 1)], [(12, 1)], [(10, 1)], [(0, 1)], [(5,
      1)], [(8, 1)], [(13, 1)], [(14, 1)], [(11, 1)], [(9, 1)], [(6, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, 1 / 100000000)], [(1, 1 / 1000000000)], [(2, 1 / 10000000000)]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(4, -1 / 10), (5, 1)], [(6, 1)],
      [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)]]
    UF := [[(0, -1)], [(1, -1), (5, 1), (7, -1), (11, -1)], [(2, -1), (9, 1)], [(3, -1), (6, 1),
      (8, -1), (9, -1), (10, -1)], [(4, -1)], [(5, -1)], [(6, -1)], [(7, -1)], [(8, -1)], [(9,
      -1000)], [(10, -2000)], [(11, -1000000)]]
    K := [[], [(0, 1 / 1000000), (2, 1 / 10)], [(1, -1 / 1000), (2, 1 / 1000)], [(0, -1 / 1000),
      (1, 3 / 2000), (2, -1 / 1000)], [], [(2, 1 / 10)], [(0, -1 / 1000)], [], [], [(1, -1 /
      1000), (2, 1 / 1000)], [(1, -1 / 2000)], [(0, -1 / 1000000)]]
    A := [[-100, 0, -10000000], [1000000, -1500000, 1000000], [0, 10000000, -10000000]] }
  real := {
    W := [[], [(0, -1 / 10), (1, 1)], [], [(2, 1)], [(0, -1)], [(0, -1 / 10)], [], [(1, -1)], [(2,
      -1)], [], [], []]
    B := [[(0, 10000000), (1, -100000000)], [(2, -1000000000)], []] }
  P := [[-33 / 2, -2, 55 / 4], [-2, -140, -24], [55 / 4, -24, -31 / 2]]
  inst := ⟨73728, [-11 / 64, 47 / 4096, 45 / 256], ⟨[[1], [-198778 / 390919, 1], [528895 /
    1563676, -834613379613 / 7613509968952, 1]], [1563676, 15227019937904 / 390919,
    9581078775975809364 / 951688746119]⟩⟩

theorem ampCert_check : ampCert.check amp places rails (fun _ => .between) = true := by
  decide +kernel

/-- For every constant input, almost no trajectory comes to rest between the rails. -/
example (u : Fin amp.inputs → ℝ) := ampCert.ae_not_tendsto_of_check ampCert_check u

example :
    ampCert.check amp places rails (fun k => if k.val = 0 then .above else .between) = false ∧
      { ampCert with inst.rate := 0 }.check amp places rails (fun _ => .between) = false ∧
      { ampCert with inst.rate := 200000 }.check amp places rails (fun _ => .between) = false ∧
      ampCert.check amp places (fun _ => ⟨5, -3, 1⟩) (fun _ => .between) = false := by
  decide +kernel

/-! ### No rest state at all -/

/-- With `1` V at the input: the rest state between the rails, and the data that there is none in
any other combination of states. -/
def ampNoRest : NoRestCert where
  toClampLoopCert := ampCert.toClampLoopCert
  z₀ := [1, 100000 / 200001, 200000 / 200001, 200000 / 200001, 0, 1 / 2000010, 1 / 2000010, 0, 100
    / 200001, 100 / 200001, 0, 0, 0, 0, 0]
  w₀ := [0, 0]
  modes := [
    ([.below, .below], ⟨[[2001 / 200120200100, -1 / 10006010005, -2003 / 200120200100], [1 /
      100060100050, 1000001 / 1000601000500000, 900001 / 10006010005000000]], none⟩),
    ([.below, .between], ⟨[[1 / 120000100, -1 / 6000005, -3 / 120000100], [1 / 60000050, 1000001 /
      600000500000, 900001 / 6000005000000]], none⟩),
    ([.below, .above], ⟨[[2001 / 200120200100, -1 / 10006010005, -2003 / 200120200100], [1 /
      100060100050, 1000001 / 1000601000500000, 900001 / 10006010005000000]], none⟩),
    ([.between, .below], ⟨[[2001 / 20200100, -1 / 1010005, -2003 / 20200100], [1 / 10100050, 1 /
      101000500000, -99999 / 1010005000000]], none⟩),
    ([.between, .between], ⟨[[1 / 20000100, -1 / 1000005, -1 / 6666700], [1 / 10000050, 1 /
      100000500000, -33333 / 333335000000]], some (ampCert.P, ampCert.inst)⟩),
    ([.between, .above], ⟨[[2001 / 20200100, -1 / 1010005, -2003 / 20200100], [1 / 10100050, 1 /
      101000500000, -99999 / 1010005000000]], none⟩),
    ([.above, .below], ⟨[[2001 / 200120200100, -1 / 10006010005, -2003 / 200120200100], [1 /
      100060100050, 1000001 / 1000601000500000, 900001 / 10006010005000000]], none⟩),
    ([.above, .between], ⟨[[1 / 120000100, -1 / 6000005, -3 / 120000100], [1 / 60000050, 1000001 /
      600000500000, 900001 / 6000005000000]], none⟩),
    ([.above, .above], ⟨[[2001 / 200120200100, -1 / 10006010005, -2003 / 200120200100], [1 /
      100060100050, 1000001 / 1000601000500000, 900001 / 10006010005000000]], none⟩)]

theorem ampNoRest_check : ampNoRest.check amp places rails [1] = true := by decide +kernel

/-- With `1` V at the input, almost no trajectory comes to rest anywhere. -/
example := ampNoRest.ae_not_tendsto_of_check ampNoRest_check

/-- Within `10⁻¹⁸` coulombs of every start, in each charge, starts a trajectory without a limit. -/
example (φ₀ i₀) := ampNoRest.exists_not_tendsto_of_check ampNoRest_check φ₀ i₀
  (ε := 1 / 10 ^ 18) (by positivity)

/-- No certificate of recovery is accepted for this circuit and these clamps. -/
example (settle : SeveralClampsCert) : settle.check amp places = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  have hG : ∀ k : Fin places.length, places[k].conductance ≤ (rails k).conductance := by
    decide +kernel
  exact Bool.false_ne_true ((ampNoRest.check_eq_false hG h).symm.trans ampNoRest_check)

/-- The data `r` without its growing mode. -/
def noGrowth (r : ModeRestCert) : ModeRestCert := { r with growing := none }

/-- Rejected: another input; data missing for one combination; no growing mode for the rest state; a
rest state exactly at a rail. -/
example :
    ampNoRest.check amp places rails [2] = false ∧
      { ampNoRest with modes := ampNoRest.modes.tail }.check amp places rails [1] = false ∧
      { ampNoRest with modes := ampNoRest.modes.map (Prod.map id noGrowth) }.check
        amp places rails [1] = false ∧
      ampNoRest.check amp places (fun _ => ⟨-3, 100000 / 200001, 1⟩) [1] = false := by
  decide +kernel

end CslibFrontierTests.SeveralClampsRefutation
