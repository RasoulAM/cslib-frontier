/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the refutations for circuits with rails)

import CslibFrontier.Languages.Electrical.ClampedNetlistRefutation
import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Tactic.DecideParse

/-! # Tests for circuits with supply rails that need not settle

The circuits and their values are invented. Each is read from netlist text, and its certificate, the
output of an untrusted generator, is checked by the kernel (`decide +kernel`).

* **An output stage with positive feedback** (`latchText`), with rails at `±5` V behind 1 Ω: it has
  a steady state at each rail, so it can stay stuck at either.
* **Three lags in a ring** (`ringText`, loop gain `-27`), with the same rails at the last stage: the
  rest state between the rails has a growing mode. Almost no trajectory converges to it, and the
  starts of those that do not are dense. That the circuit then oscillates is not claimed.
* **Rejections**: the certificates with other rails, another conductance, another input or another
  node, one steady state listed twice, a wrong steady state, a rate of zero, one that is too large,
  a rest state at a rail, and rails in the wrong order.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ClampedNetlistRefutation

open Set Filter Topology Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-- Rails at `±5` V behind 1 Ω. -/
def rails : Rails := ⟨-5, 5, 1⟩

/-! ### An output stage with positive feedback -/

/-- The output is fed back to the input of its own stage through a divider. -/
def latchText : String := "Comparator with hysteresis
Vin in 0 dc 0 ac 1
R1 in x 10k
R2 out x 100k
G1 0 out x 0 100m
Rout out 0 1k
Cout out 0 1n
.end
"

/-- The netlist of `latchText`: the nodes are `in`, `x`, `out`. -/
def latch : Netlist where
  nodes := 3
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 10000⟩,
    ⟨3, 2, .resistor 100000⟩, ⟨0, 3, .vccs (1 / 10) 2 0⟩, ⟨3, 0, .resistor 1000⟩,
    ⟨3, 0, .capacitor (1 / 1000000000)⟩]

example : parse latchText = .ok ⟨latch, [], ["in", "x", "out"].map String.toList,
    ["Vin", "R1", "R2", "G1", "Rout", "Cout"].map String.toList⟩ := by decide_parse

/-- The steady state with the output at the upper rail, about `5.04` V, and the source at `0` V. -/
def high : List ℚ := [0, 50000 / 109111, 550000 / 109111, 5 / 109111, -5 / 109111, 5 / 109111,
  5000 / 109111, 550 / 109111, 0, 4445 / 109111]

/-- The steady state with the output at the lower rail. -/
def low : List ℚ := high.map fun x => -x

theorem latch_check : (ClampRefutation.latch high low).check latch 3 0 rails [0] = true := by
  decide +kernel

/-- **The comparator need not settle** with these rails and the source at `0` V. -/
theorem latch_needNotSettle : latch.NeedNotSettle 3 0 rails.current fun j => ([0].getD j 0 : ℚ) :=
  ClampRefutation.needNotSettle_of_check latch_check

/-- So it has no certificate that it settles, whatever the generator tries. -/
example (cert : ClampCert) : cert.check latch 3 0 = false :=
  Bool.eq_false_iff.2 fun h => absurd latch_check (by simp [ClampRefutation.check_eq_false h])

/-- One steady state listed twice shows nothing. -/
example : (ClampRefutation.latch high high).check latch 3 0 rails [0] = false := by
  decide +kernel

/-- The statement is about these rails, this conductance, this input and this node. -/
example : (ClampRefutation.latch high low).check latch 3 0 ⟨-5, 6, 1⟩ [0] = false ∧
    (ClampRefutation.latch high low).check latch 3 0 ⟨-5, 5, 2⟩ [0] = false ∧
    (ClampRefutation.latch high low).check latch 3 0 rails [1] = false ∧
    (ClampRefutation.latch high low).check latch 2 0 rails [0] = false := by decide +kernel

/-! ### Three lags in a ring -/

/-- Three stages with a gain of `3` and a time constant of 1 µs each, and one inversion. -/
def ringText : String := "Three stages in a ring
Vin in 0 dc 0.1 ac 1
G1 a 0 c in 3m
R1 a 0 1k
C1 a 0 1n
G2 0 b a 0 3m
R2 b 0 1k
C2 b 0 1n
G3 0 c b 0 3m
R3 c 0 1k
C3 c 0 1n
.end
"

/-- The netlist of `ringText`: the nodes are `in`, `a`, `c`, `b`. -/
def ring : Netlist where
  nodes := 4
  inputs := 1
  branches := [⟨1, 0, .voltageSource (1 / 10) (some 0)⟩, ⟨2, 0, .vccs (3 / 1000) 3 1⟩,
    ⟨2, 0, .resistor 1000⟩, ⟨2, 0, .capacitor (1 / 1000000000)⟩, ⟨0, 4, .vccs (3 / 1000) 2 0⟩,
    ⟨4, 0, .resistor 1000⟩, ⟨4, 0, .capacitor (1 / 1000000000)⟩, ⟨0, 3, .vccs (3 / 1000) 4 0⟩,
    ⟨3, 0, .resistor 1000⟩, ⟨3, 0, .capacitor (1 / 1000000000)⟩]

example : parse ringText = .ok ⟨ring, [], ["in", "a", "c", "b"].map String.toList,
    ["Vin", "G1", "R1", "C1", "G2", "R2", "C2", "G3", "R3", "C3"].map String.toList⟩ := by
  decide_parse

/-- The rest state between the rails, with `27 / 280` V across the clamp. -/
def rest : List ℚ := [1 / 10, 3 / 280, 27 / 280, 9 / 280, 0, -3 / 280000, 3 / 280000, 0,
  9 / 280000, 9 / 280000, 0, 27 / 280000, 27 / 280000, 0, 0]

/-- The decoupling of the ring with a clamp from `c` to the ground. -/
def ringDec : SparseDecouplingCert where
  k := 3
  r := 12
  T := [[(7, 1)], [(10, 1)], [(13, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)],
    [(5, 1)], [(8, 1)], [(11, 1)], [(14, 1)], [(6, 1)], [(9, 1)], [(12, 1)]]
  Tᵢ := [[(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(12, 1)], [(0, 1)],
    [(9, 1)], [(13, 1)], [(1, 1)], [(10, 1)], [(14, 1)], [(2, 1)], [(11, 1)]]
  U := [[(7, 1)], [(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(8, 1)], [(12, 1)], [(4, 1)],
    [(9, 1)], [(13, 1)], [(6, 1)], [(10, 1)], [(14, 1)], [(5, 1)], [(11, 1)]]
  Uᵢ := [[(1, 1)], [(3, 1)], [(2, 1)], [(4, 1)], [(7, 1)], [(13, 1)], [(10, 1)], [(0, 1)],
    [(5, 1)], [(8, 1)], [(11, 1)], [(14, 1)], [(6, 1)], [(9, 1)], [(12, 1)]]
  LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
  UE := [[(0, 1 / 1000000000)], [(1, 1 / 1000000000)], [(2, 1 / 1000000000)]]
  LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(4, 3 / 1000), (5, 1)], [(6, 1)],
    [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)]]
  UF := [[(0, -1)], [(1, -1), (5, -1), (9, -1)], [(2, -1), (7, 1), (8, -1), (11, -1)],
    [(3, -1), (6, 1), (10, -1)], [(4, -1)], [(5, -1)], [(6, -1)], [(7, -1)], [(8, -1)],
    [(9, -1000)], [(10, -1000)], [(11, -1000)]]
  K := [[], [(0, 1 / 1000), (2, 3 / 1000)], [(1, -3 / 1000), (2, 1 / 1000)],
    [(0, -3 / 1000), (1, 1 / 1000)], [], [(2, -3 / 1000)], [(0, -3 / 1000)], [(1, -3 / 1000)],
    [], [(0, -1 / 1000)], [(1, -1 / 1000)], [(2, -1 / 1000)]]
  A := [[-1000000, 0, -3000000], [3000000, -1000000, 0], [0, 3000000, -1000000]]

/-- The input data of `ringDec`. -/
def ringReal : SparseRealizationCert where
  W := [[], [(0, -3 / 1000)], [(1, 1)], [], [(0, -1)], [(0, 3 / 1000)], [], [], [(1, -1)], [], [],
    []]
  B := [[(0, 3000000)], [], [(1, -1000000000)]]

/-- The matrix of the growing mode. -/
def ringP : List (List ℚ) := [[-15 / 4, -2, 2], [-2, -15 / 4, -2], [2, -2, -15 / 4]]

/-- The growing mode of the ring at rest: at least `245760` per second. -/
def ringInst : InstabilityCert where
  rate := 245760
  x₀ := [97 / 256, 15 / 256, -41 / 128]
  Q := ⟨[[1], [3337 / 33210, 1], [-3337 / 33210, 3337 / 29873, 1]],
    [2656800, 8734148248 / 3321, 77584895360 / 29873]⟩

theorem ring_check :
    (ClampRefutation.unstable ringDec ringReal rest ringP ringInst).check ring 3 0 rails [] =
      true := by decide +kernel

/-- **The ring need not settle** with these rails and the source at its `0.1` V. -/
theorem ring_needNotSettle : ring.NeedNotSettle 3 0 rails.current fun j => ([].getD j 0 : ℚ) :=
  ClampRefutation.needNotSettle_of_check ring_check

/-- For almost every choice of potentials and currents, the trajectories of the ring from their
charges do not converge to the rest state. -/
example := ClampRefutation.ae_not_tendsto_of_check ring_check

/-- Within `10⁻¹⁸` coulombs, in each capacitor charge, of every start there is a trajectory that
does not converge to the rest state. -/
example (φ₀ i₀) := ClampRefutation.exists_not_tendsto_of_check ring_check φ₀ i₀
  (ε := 1 / 10 ^ 18) (by positivity)

/-- A rate of zero, a rate above that of the mode, and a wrong rest state are rejected. -/
example :
    (ClampRefutation.unstable ringDec ringReal rest ringP { ringInst with rate := 0 }).check
        ring 3 0 rails [] = false ∧
      (ClampRefutation.unstable ringDec ringReal rest ringP { ringInst with rate := 600000 }).check
        ring 3 0 rails [] = false ∧
      (ClampRefutation.unstable ringDec ringReal (rest.set 1 0) ringP ringInst).check
        ring 3 0 rails [] = false := by decide +kernel

/-- A rest state at a rail does not count, although the clamp carries no current there; and rails in
the wrong order are rejected. -/
example :
    (ClampRefutation.unstable ringDec ringReal rest ringP ringInst).check
        ring 3 0 ⟨-5, 27 / 280, 1⟩ [] = false ∧
      (ClampRefutation.unstable ringDec ringReal rest ringP ringInst).check
        ring 3 0 ⟨5, -5, 1⟩ [] = false := by decide +kernel

end CslibFrontierTests.ClampedNetlistRefutation
