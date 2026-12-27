/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of supplies that cannot collapse)

import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Languages.Electrical.SupplyFloor
import CslibFrontier.Tactic.DecideParse

/-! # Tests for supplies that cannot collapse under a load

The circuits and their values are invented. Each is read from netlist text, and its certificate, the
output of an untrusted generator, is checked by the kernel (`decide +kernel`).

* **A converter behind a cable** (`cableText`): 12 V behind 0.2 Ω and 2 µH, with 100 µF at the bus.
  A load of 10 W and 0.5 A, which may also feed back 0.5 A, leaves the bus above 9 V. The claim is
  not vacuous: the circuit has a trajectory with the converter at full power.
* **A damped input filter** (`dampedText`): 10 µH and 22 µF with a series damping branch.
* **Rejections**: a higher floor, a greater power, a wider range of currents, another node, limits
  that are out of order, a wrong rest state and a wrong rate.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SupplyFloor

open Set Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### A converter behind a cable -/

/-- A source behind a cable, with the capacitor of the converter at its end. -/
def cableText : String := "Converter behind a cable
Vs in 0 12
Rc in m 0.2
Lc m bus 2u
Cin bus 0 100u
.end
"

/-- The netlist of `cableText`: the nodes are `in`, `m`, `bus`. -/
def cable : Netlist where
  nodes := 3
  inputs := 0
  branches := [⟨1, 0, .voltageSource 12 none⟩, ⟨1, 2, .resistor (1 / 5)⟩,
    ⟨2, 3, .inductor (1 / 500000)⟩, ⟨3, 0, .capacitor (1 / 10000)⟩]

example : parse cableText = .ok ⟨cable, [], ["in", "m", "bus"].map String.toList,
    ["Vs", "Rc", "Lc", "Cin"].map String.toList⟩ := by decide_parse

/-- A floor of 9 V under 10 W and 0.5 A, or down to −0.5 A. -/
def cableLoad : SupplyLoad := ⟨9, -1 / 2, 1 / 2, 10⟩

/-- The decoupling of `cable` with its load. -/
def cableDec : SparseDecouplingCert where
  k := 2
  r := 6
  T := [[(6, 1)], [(5, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(7, 1)]]
  Tᵢ := [[(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(1, 1)], [(0, 1)], [(7, 1)]]
  U := [[(5, 1)], [(6, 1)], [(0, 1)], [(2, 1)], [(3, 1)], [(1, 1)], [(4, 1)], [(7, 1)]]
  Uᵢ := [[(2, 1)], [(5, 1)], [(3, 1)], [(4, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(7, 1)]]
  LE := [[(0, 1)], [(1, 1)]]
  UE := [[(0, 1 / 10000)], [(1, 1 / 500000)]]
  LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, -1 / 5), (3, -1), (4, 1)], [(5, 1)]]
  UF := [[(0, -1), (1, -1)], [(1, 1)], [(2, -1), (5, -1)], [(3, -1)], [(4, -1)], [(5, -1)]]
  K := [[(1, 1)], [(1, -1)], [(1, -1)], [], [(1, 1 / 5)], []]
  A := [[0, 10000], [-500000, -100000]]

/-- For a floor of 9 V, 10 W and 0.5 A, and up to 0.5 A fed back into the bus. -/
def cableCert : SupplyFloorCert where
  dec := cableDec
  real := ⟨[[], [], [(0, 1)], [], [], [(0, -1)]], [[(0, -10000)], []]⟩
  rate := 13700
  rest := [12, 107 / 9, 107 / 9, -5 / 9, 5 / 9, 5 / 9, 0, 5 / 9]
  P := [[11 / 4, 13 / 32], [13 / 32, 23 / 256]]
  margin := ⟨[[1], [13 / 88, 1], [-4 / 11, 104 / 21, 1]], [11 / 4, 21 / 704, 4111 / 567]⟩
  lmi := ⟨[[1], [15013 / 105888, 1], [5225 / 59562, 52630000 / 222693831, 1]], [330900, 618593975
      / 847104, 1841884989800 / 74231277]⟩

theorem cable_check : cableCert.check cable 3 0 cableLoad [] = true := by decide +kernel

/-- **The bus stays above 9 V** for every such load, from every start at rest. -/
theorem cable_holdsUp : cable.HoldsUp 3 0 cableLoad fun j => ([].getD j 0 : ℚ) :=
  SupplyFloorCert.holdsUp_of_check cable_check

/-- **The claim is not vacuous**: from the rest state without a load there is a trajectory with the
converter at `0.5 A + 10 W / v`, and its bus stays above 9 V. -/
example : ∃ w φ i, cable.IsLoadedTrajectoryOn 3 0 (fun j => ([].getD j 0 : ℚ)) w φ i (Ici 0) ∧
    ∀ t ≥ 0, w t = (1 / 2 : ℚ) + (10 : ℚ) / (potential (φ t) 3 - potential (φ t) 0) ∧
      (9 : ℚ) < potential (φ t) 3 - potential (φ t) 0 := by
  obtain ⟨φ₁, i₁, h₁⟩ := SupplyFloorCert.exists_rest cable_check 0
  have h₀ : cable.IsRestStart 3 0 cableLoad (fun j => ([].getD j 0 : ℚ)) φ₁ i₁ :=
    ⟨0, by constructor <;> norm_num [cableLoad, SupplyLoad.peak], φ₁, i₁, h₁, rfl⟩
  obtain ⟨w, φ, i, -, hφ, -, hw⟩ := SupplyFloorCert.exists_constantPower cable_check h₀
  exact ⟨w, φ, i, hφ, fun t ht => (hw t ht).symm⟩

/-- The statement is about this floor, power, range of currents and node. -/
example : cableCert.check cable 3 0 ⟨10, -1 / 2, 1 / 2, 10⟩ [] = false ∧
    cableCert.check cable 3 0 ⟨9, -1 / 2, 1 / 2, 11⟩ [] = false ∧
    cableCert.check cable 3 0 ⟨9, -1, 1 / 2, 10⟩ [] = false ∧
    cableCert.check cable 2 0 cableLoad [] = false := by decide +kernel

/-- Limits that are out of order. -/
example : (⟨0, 0, 0, 10⟩ : SupplyLoad).check = false ∧ (⟨9, 0, 0, -10⟩ : SupplyLoad).check = false ∧
    (⟨9, 1, 0, 10⟩ : SupplyLoad).check = false := by decide +kernel

/-- Altered certificates: the rate, and the rest state for the middle load. -/
example : { cableCert with rate := 0 }.check cable 3 0 cableLoad [] = false ∧
    { cableCert with rate := 100000 }.check cable 3 0 cableLoad [] = false ∧
    { cableCert with rest := [12, 12, 12, 0, 0, 0, 0, 0] }.check cable 3 0 cableLoad [] =
      false := by decide +kernel

/-! ### A damped input filter -/

/-- An input filter with a damping branch beside its capacitor. -/
def dampedText : String := "Damped input filter
Vs in 0 12
Rs in m 50m
Lf m bus 10u
Cf bus 0 22u
Rd bus d 1
Cd d 0 100u
.end
"

/-- The netlist of `dampedText`: the nodes are `in`, `m`, `bus`, `d`. -/
def damped : Netlist where
  nodes := 4
  inputs := 0
  branches := [⟨1, 0, .voltageSource 12 none⟩, ⟨1, 2, .resistor (1 / 20)⟩,
    ⟨2, 3, .inductor (1 / 100000)⟩, ⟨3, 0, .capacitor (11 / 500000)⟩, ⟨3, 4, .resistor 1⟩,
    ⟨4, 0, .capacitor (1 / 10000)⟩]

example : parse dampedText = .ok ⟨damped, [], ["in", "m", "bus", "d"].map String.toList,
    ["Vs", "Rs", "Lf", "Cf", "Rd", "Cd"].map String.toList⟩ := by decide_parse

/-- The decoupling of `damped` with its load. -/
def dampedDec : SparseDecouplingCert where
  k := 3
  r := 8
  T := [[(9, 1)], [(6, 1)], [(7, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)],
      [(8, 1)], [(10, 1)]]
  Tᵢ := [[(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(1, 1)], [(2, 1)], [(9, 1)],
      [(0, 1)], [(10, 1)]]
  U := [[(7, 1)], [(8, 1)], [(2, 1)], [(0, 1)], [(3, 1)], [(4, 1)], [(1, 1)], [(5, 1)], [(9, 1)],
      [(6, 1)], [(10, 1)]]
  Uᵢ := [[(3, 1)], [(6, 1)], [(2, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(9, 1)], [(0, 1)], [(1, 1)],
      [(8, 1)], [(10, 1)]]
  LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
  UE := [[(0, 1 / 10000)], [(1, 1 / 100000)], [(2, 11 / 500000)]]
  LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(1, -1 / 20), (4, -1), (5, 1)], [(6,
      1)], [(7, 1)]]
  UF := [[(0, -1), (1, -1)], [(1, 1)], [(2, -1), (6, -1), (7, -1)], [(3, -1), (6, 1)], [(4, -1)],
      [(5, -1)], [(6, -1)], [(7, -1)]]
  K := [[(1, 1)], [(1, -1)], [(0, -1), (1, -1), (2, 1)], [(0, 1), (2, -1)], [], [(1, 1 / 20)],
      [(0, 1), (2, -1)], []]
  A := [[-10000, 0, 10000], [0, -5000, -100000], [500000 / 11, 500000 / 11, -500000 / 11]]

/-- For a floor of 9 V and 10 W. -/
def dampedCert : SupplyFloorCert where
  dec := dampedDec
  real := ⟨[[], [], [(0, 1)], [], [], [], [], [(0, -1)]], [[], [], [(0, -500000 / 11)]]⟩
  rate := 5270
  rest := [12, 431 / 36, 431 / 36, 431 / 36, -5 / 9, 5 / 9, 5 / 9, 0, 0, 0, 5 / 9]
  P := [[3, 7 / 16, -1 / 16], [7 / 16, 3 / 16, -1 / 32], [-1 / 16, -1 / 32, 21 / 64]]
  margin := ⟨[[1], [7 / 48, 1], [-1 / 48, -17 / 95, 1], [0, 0, -6080 / 1963, 1]], [3, 95 / 768,
      1963 / 6080, 14594707 / 2544048]⟩
  lmi := ⟨[[1], [54671 / 299744, 1], [-34953 / 299744, -2803008553 / 4237609855, 1], [-15625 /
      337212, -2380025000 / 7627697739, 948320412125000 / 2465887136600619, 1]], [374680 / 11,
      21188049275 / 13188736, 273987459622291 / 13560351536, 54166887445835010280 /
      7397661409801857]⟩

/-- **The bus of the damped filter stays above 9 V** under every load of up to 10 W. -/
theorem damped_holdsUp : damped.HoldsUp 3 0 ⟨9, 0, 0, 10⟩ fun j => ([].getD j 0 : ℚ) :=
  SupplyFloorCert.holdsUp_of_check (cert := dampedCert) (by decide +kernel)

end CslibFrontierTests.SupplyFloor
