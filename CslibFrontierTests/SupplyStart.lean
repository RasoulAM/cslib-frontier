/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of supplies that are turned on and then loaded)

import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Languages.Electrical.SupplyStart
import CslibFrontier.Tactic.DecideParse

/-! # Tests for supplies that are turned on and then loaded

The circuit and its values are invented. It is read from netlist text, and its certificate, the
output of an untrusted generator, is checked by the kernel (`decide +kernel`).

* **A damped input filter** (`filterText`): 12 V behind 50 mΩ and 10 µH, with 22 µF at the bus and a
  damping branch of 1 Ω and 100 µF. All capacitors start without charge. If no load is drawn for
  200 µs, the bus is above 9 V from then on, under every load of up to 30 W. The fast and the slow
  states have their own quadratic forms and exponentials.
* **Rejections**: an earlier time, a standby current, and altered levels.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SupplyStart

open Set Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-- An input filter with a damping branch beside its capacitor. -/
def filterText : String := "Damped input filter
Vs in 0 12
Rs in m 50m
Lf m bus 10u
Cf bus 0 22u
Rd bus d 1
Cd d 0 100u
.end
"

/-- The netlist of `filterText`: the nodes are `in`, `m`, `bus`, `d`. -/
def filter : Netlist where
  nodes := 4
  inputs := 0
  branches := [⟨1, 0, .voltageSource 12 none⟩, ⟨1, 2, .resistor (1 / 20)⟩,
    ⟨2, 3, .inductor (1 / 100000)⟩, ⟨3, 0, .capacitor (11 / 500000)⟩, ⟨3, 4, .resistor 1⟩,
    ⟨4, 0, .capacitor (1 / 10000)⟩]

example : parse filterText = .ok ⟨filter, [], ["in", "m", "bus", "d"].map String.toList,
    ["Vs", "Rs", "Lf", "Cf", "Rd", "Cd"].map String.toList⟩ := by decide_parse

/-- The decoupling of `filter` with its load. -/
def filterDec : SparseDecouplingCert where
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
  K := [[(1, 1)], [(1, -1)], [(0, -1), (1, -1), (2, 1)], [(0, 1), (2, -1)], [], [(1, 1 / 20)], [(0,
      1), (2, -1)], []]
  A := [[-10000, 0, 10000], [0, -5000, -100000], [500000 / 11, 500000 / 11, -500000 / 11]]

/-- For a floor of 9 V and 30 W. -/
def filterRegion : SupplyRegionCert where
  dec := filterDec
  real := ⟨[[], [], [(0, 1)], [], [], [], [], [(0, -1)]], [[], [], [(0, -500000 / 11)]]⟩
  rest := [12, 143 / 12, 143 / 12, 143 / 12, -5 / 3, 5 / 3, 5 / 3, 0, 0, 0, 5 / 3]
  forms :=
    [{ P := [[1207 / 4096, 63 / 2048, -1 / 256], [63 / 2048, 13 / 4096, -1 / 2048], [-1 / 256, -1 /
          2048, 0]],
        rate := 10220,
        gain := 4717 / 10,
        coupling := [0, 140],
        weight := 441 / 10000,
        lmi := ⟨[[1], [59681 / 277977, 1], [-11240 / 277977, -1179289453 / 3106063768, 1],
          [-1000000 / 833931, 3116734375 / 2329547826, -180129387500 / 1764701020203, 1]],
          [1389885 / 5632, 1941289855 / 97847904, 14705841835025 / 795152324608,
          117070520409594349 / 211764122424360]⟩ },
      { P := [[39 / 512, 301 / 4096, -19 / 2048], [301 / 4096, 73 / 1024, -35 / 2048], [-19 / 2048,
          -35 / 2048, 151 / 1024]],
        rate := 15110,
        gain := 11240,
        coupling := [58, 0],
        weight := 2387 / 2500,
        lmi := ⟨[[1], [941839 / 1116273, 1], [-3947114 / 1116273, -2256528206489 / 263900407015,
          1], [-23750000 / 3348819, -2646826750000 / 158340244209, 40328311396250000 /
          21148750283153517, 1]], [1116273 / 11264, 263900407015 / 6286849536,
          190338752548381653 / 135117008391680, 54460269168439639265 / 84595001132614068]⟩ }]
  margin := ⟨[[1], [418502 / 501609, 1], [-52840 / 501609, -25843184374 / 25051739159, 1], [0, 0,
    -51305961797632000 / 6708844245172769, 1]], [3511263 / 40960000, 175362174113 /
    20545904640000, 6708844245172769 / 51305961797632000, 830275701477634025 /
    966073571304878736]⟩

/-- For a floor of 9 V, 30 W, and no load before 200 µs. -/
def filterCert : SupplyStartCert where
  region := filterRegion
  settled := [369 / 4096, 3185 / 4096]
  modes :=
    [{ decay := 20030,
        steps := 64,
        excess := [21855 / 512, 9867 / 2048] },
      { decay := 29610,
        steps := 64,
        excess := [-813 / 1024, 106491 / 4096] }]

theorem filter_check : filterCert.check filter 3 0 ⟨9, 0, 0, 30⟩ [] 0 (1 / 5000) = true := by
  decide +kernel

/-- **After a power-up without a load for 200 µs, the bus stays above 9 V** under every load of up
to 30 W. -/
theorem filter_holdsUpAfter :
    filter.HoldsUpAfter 3 0 ⟨9, 0, 0, 30⟩ (fun j => ([].getD j 0 : ℚ)) (0 : ℚ) (1 / 5000 : ℚ) :=
  SupplyStartCert.holdsUpAfter_of_check filter_check

/-- **The claim is not vacuous**: there is a trajectory from zero charge without a load until 200
µs, and one that continues it with 30 W at all times, on which the bus is above 9 V. -/
example : ∃ φ₀ i₀ w φ i, (filter.withClamp 3 0).stored (φ₀ 0) (i₀ 0) = 0 ∧
    filter.IsLoadedTrajectoryOn 3 0 (fun j => ([].getD j 0 : ℚ)) (fun _ => (0 : ℚ)) φ₀ i₀
      (Icc 0 (1 / 5000 : ℚ)) ∧
    filter.IsLoadedTrajectoryOn 3 0 (fun j => ([].getD j 0 : ℚ)) w φ i (Ici (1 / 5000 : ℚ)) ∧
    ∀ t ≥ ((1 / 5000 : ℚ) : ℝ),
      w t = (0 : ℚ) + (30 : ℚ) / (potential (φ t) 3 - potential (φ t) 0) ∧
        (9 : ℚ) < potential (φ t) 3 - potential (φ t) 0 := by
  obtain ⟨φ₀, i₀, w, φ, i, hφ₀, h₀, hφ, hs, hw⟩ := SupplyStartCert.exists_start filter_check
  refine ⟨φ₀, i₀, w, φ, i, h₀, hφ₀, hφ, fun t ht => ⟨hw t ht, ?_⟩⟩
  refine filter_holdsUpAfter.floor_lt hφ₀ h₀ hs hφ (fun t ht hv => ?_) t ht
  have hv' : (0 : ℝ) ≤ potential (φ t) 3 - potential (φ t) 0 := le_trans (by norm_num) hv
  rw [hw t ht]
  exact ⟨by
    simp only [Rat.cast_zero, zero_add]
    positivity, le_rfl⟩

/-- The statement is about this time, this standby current, this power and this floor. -/
example : filterCert.check filter 3 0 ⟨9, 0, 0, 30⟩ [] 0 (1 / 20000) = false ∧
    filterCert.check filter 3 0 ⟨9, 0, 0, 30⟩ [] 10 (1 / 5000) = false ∧
    filterCert.check filter 3 0 ⟨9, 0, 0, 31⟩ [] 0 (1 / 5000) = false ∧
    filterCert.check filter 3 0 ⟨10, 0, 0, 30⟩ [] 0 (1 / 5000) = false := by decide +kernel

/-- Altered certificates: the settled levels, and no exponentials. -/
example :
    { filterCert with settled := [0, 0] }.check filter 3 0 ⟨9, 0, 0, 30⟩ [] 0 (1 / 5000) = false ∧
    { filterCert with modes := [] }.check filter 3 0 ⟨9, 0, 0, 30⟩ [] 0 (1 / 5000) = false := by
  decide +kernel

end CslibFrontierTests.SupplyStart
