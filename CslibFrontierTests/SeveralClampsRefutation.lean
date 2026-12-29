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
* **Rejections**: the certificate for a state in which a clamp conducts, a rate of zero, a rate that
  is too large, and rails in the wrong order.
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

end CslibFrontierTests.SeveralClampsRefutation
