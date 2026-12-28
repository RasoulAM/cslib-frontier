/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of supplies that a load can bring down)

import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Languages.Electrical.SupplyFloorFailure
import CslibFrontier.Tactic.DecideParse

/-! # Tests for supplies that a load can bring down to the floor

The circuit and its values are invented. It is read from netlist text, and its certificate, the
output of an untrusted generator, is checked by the kernel (`decide +kernel`).

* **An underdamped input filter** (`filterText`): 12 V behind 50 mΩ and 10 µH, with 22 µF at the
  bus. A load of at most 20 W that steps at the wrong times brings the bus down to 9 V.
* **A rest state below the floor**: the failure is a single constant piece.
* **Rejections**: a smaller power, a lower floor, altered certificates, malformed netlists with a
  dangling clamp port, ill-formed loads, zero-volt rest starts, and negative-voltage pieces.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SupplyFloorFailure

open Cslib.Electrical Cslib.Electrical.Text

/-- An input filter without a damping branch. -/
def filterText : String := "Underdamped input filter
Vs in 0 12
Rs in m 50m
Lf m bus 10u
Cf bus 0 22u
.end
"

/-- The netlist of `filterText`: the nodes are `in`, `m`, `bus`. -/
def filter : Netlist where
  nodes := 3
  inputs := 0
  branches := [⟨1, 0, .voltageSource 12 none⟩, ⟨1, 2, .resistor (1 / 20)⟩,
    ⟨2, 3, .inductor (1 / 100000)⟩, ⟨3, 0, .capacitor (11 / 500000)⟩]

example : parse filterText = .ok ⟨filter, [], ["in", "m", "bus"].map String.toList,
    ["Vs", "Rs", "Lf", "Cf"].map String.toList⟩ := by decide_parse

/-- A load of at most 20 W that steps up and down with the resonance of `filter`. -/
def filterCert : SupplyFailureCert where
  current := 2275 / 1024
  rest := [12, 48697 / 4096, 48697 / 4096, -2275 / 1024, 2275 / 1024, 2275 / 1024, 0, 2275 / 1024]
  time := 7 / 8
  pieces := [
    ⟨25 / 1048576, [[12], [48697 / 4096, 0, 375809 / 2621440, -14961 / 2621440, -10027 / 327680,
      193 / 163840, 25 / 8192, -39 / 81920], [48697 / 4096, 375809 / 156250, -10888951 /
      40960000000, -42290051833 / 40960000000, 19259417 / 1024000000, 3169853 / 20480000,
      -15938203 / 640000000, -39 / 81920], [-2275 / 1024, 0, 375809 / 131072, -14961 / 131072,
      -10027 / 16384, 193 / 8192, 125 / 2048, -39 / 4096], [2275 / 1024, 0, -375809 / 131072,
      14961 / 131072, 10027 / 16384, -193 / 8192, -125 / 2048, 39 / 4096], [2275 / 1024, 0,
      -375809 / 131072, 14961 / 131072, 10027 / 16384, -193 / 8192, -125 / 2048, 39 / 4096],
      [67729801216 / 30517578125, -119778461 / 244140625000, -1395571710489 / 488281250000,
      423707174 / 6103515625, 34868383 / 48828125, -4207685592 / 30517578125, -6006 / 1953125],
      [72173789191 / 31250000000000, 119778461 / 244140625000, -36257065252237 /
      4000000000000000, 35778550555097 / 800000000000000, -81683977697 / 800000000000,
      28579467791539 / 250000000000000, -231840337 / 4000000000, 39 / 4096]]⟩,
    ⟨49 / 1048576, [[12], [3932069 / 327680, 863527 / 2621440, -426425 / 1048576, -2819761 /
      5242880, 49987 / 163840, 106729 / 327680, -34973 / 163840, 4281 / 163840], [2746278357 /
      204800000, -2024130989 / 642252800, -167724495643 / 22937600000, 107469645081 /
      22937600000, 1042966017 / 143360000, -51739197047 / 10035200000, 408112357 / 716800000,
      4281 / 163840], [-91 / 16384, 863527 / 131072, -2132125 / 262144, -2819761 / 262144, 49987
      / 8192, 106729 / 16384, -34973 / 8192, 4281 / 8192], [91 / 16384, -863527 / 131072,
      2132125 / 262144, 2819761 / 262144, -49987 / 8192, -106729 / 16384, 34973 / 8192, -4281 /
      8192], [91 / 16384, -863527 / 131072, 2132125 / 262144, 2819761 / 262144, -49987 / 8192,
      -106729 / 16384, 34973 / 8192, -4281 / 8192], [-22265440879 / 15006250000, -1844969452073
      / 267968750000, 3546498287673 / 535937500000, 45890504748 / 3349609375, -569131167517 /
      46894531250, 26935415562 / 16748046875, 47091 / 546875], [22885159506971 / 15366400000000,
      651599077553891 / 2195200000000000, 6656015470742159 / 4390400000000000, -2584822595800337
      / 878080000000000, 1159102795352757 / 192080000000000, -2228812143489683 /
      274400000000000, 18740089903 / 4480000000, -4281 / 8192]]⟩,
    ⟨49 / 1048576, [[12], [968959 / 81920, -363139 / 1048576, 1170431 / 1310720, 2592499 /
      5242880, -234841 / 327680, -57021 / 163840, 148507 / 327680, -34197 / 327680], [105942147
      / 10240000, 1171680196881 / 160563200000, 41528210153 / 5734400000, -1890593809453 /
      160563200000, -16386114149 / 2007040000, 56649060387 / 5017600000, -3832551059 /
      1433600000, -34197 / 327680], [-14081 / 4096, -1815695 / 262144, 1170431 / 65536, 2592499
      / 262144, -234841 / 16384, -57021 / 8192, 148507 / 16384, -34197 / 16384], [14081 / 4096,
      1815695 / 262144, -1170431 / 65536, -2592499 / 262144, 234841 / 16384, 57021 / 8192,
      -148507 / 16384, 34197 / 16384], [14081 / 4096, 1815695 / 262144, -1170431 / 65536,
      -2592499 / 262144, 234841 / 16384, 57021 / 8192, -148507 / 16384, 34197 / 16384],
      [12888482165691 / 3751562500000, 456810311683 / 66992187500, -62389595711949 /
      3751562500000, -360494511278 / 23447265625, 623139664257 / 23447265625, -126474184947 /
      16748046875, -376167 / 1093750], [1079019119677 / 480200000000000, 471824384246037 /
      4390400000000000, -9443140745600323 / 7683200000000000, 33714460478913157 /
      6146560000000000, -4703140952546063 / 384160000000000, 1991066903945199 / 137200000000000,
      -78133205561 / 8960000000, 34197 / 16384]]⟩,
    ⟨13 / 524288, [[12], [3982421 / 327680, 212069 / 1310720, -171975 / 524288, -196703 /
      2621440, 2407 / 32768, 587 / 65536, -63 / 8192, 37 / 40960], [2756285317 / 204800000,
      -437037659 / 85196800, -3512297523 / 1638400000, 9776047353 / 4259840000, 23146191 /
      53248000, -193411489 / 532480000, 14414449 / 332800000, 37 / 40960], [50261 / 16384,
      212069 / 65536, -859875 / 131072, -196703 / 131072, 12035 / 8192, 2935 / 16384, -315 /
      2048, 37 / 2048], [-50261 / 16384, -212069 / 65536, 859875 / 131072, 196703 / 131072,
      -12035 / 8192, -2935 / 16384, 315 / 2048, -37 / 2048], [-50261 / 16384, -212069 / 65536,
      859875 / 131072, 196703 / 131072, -12035 / 8192, -2935 / 16384, 315 / 2048, -37 / 2048],
      [-4807414249 / 1056250000, -38635272753 / 10156250000, 322609562649 / 52812500000,
      509216202 / 330078125, -2127526379 / 1320312500, 1902707268 / 8251953125, 5698 / 1015625],
      [1604780862851 / 1081600000000, 23635965868163 / 41600000000000, 97720870061571 /
      216320000000000, -1816628606669 / 43264000000000, 384683789817 / 2704000000000,
      -55393438300787 / 135200000000000, 308252371 / 2080000000, -37 / 2048]]⟩]

theorem filter_check : filterCert.check filter 3 0 ⟨9, 0, 0, 20⟩ [] = true := by decide +kernel

/-- **The filter does not hold up**: some load of at most 20 W brings its bus down to 9 V. -/
example : ¬filter.HoldsUp 3 0 ⟨9, 0, 0, 20⟩ fun j => ([].getD j 0 : ℚ) :=
  (SupplyFailureCert.dropsToFloor_of_check filter_check).not_holdsUp

/-- So no certificate that it holds up is ever accepted. -/
example (cert : SupplyFloorCert) : cert.check filter 3 0 ⟨9, 0, 0, 20⟩ [] = false :=
  SupplyFailureCert.check_eq_false filter_check cert

/-- With a load of 60 A at rest the bus is at 9 V. -/
example : filter.DropsToFloor 3 0 ⟨9, 0, 61, 0⟩ fun j => ([].getD j 0 : ℚ) :=
  SupplyFailureCert.dropsToFloor_of_check (cert :=
    ⟨60, [12, 9, 9, -60, 60, 60, 0, 60],
      [⟨1, [[12], [9], [9], [-60], [60], [60], [], [60]]⟩], 0⟩) (by decide +kernel)

/-- The statement is about this power, floor and node. -/
example : filterCert.check filter 3 0 ⟨9, 0, 0, 10⟩ [] = false ∧
    filterCert.check filter 3 0 ⟨8, 0, 0, 20⟩ [] = false ∧
    filterCert.check filter 2 0 ⟨9, 0, 0, 20⟩ [] = false := by decide +kernel

/-- Altered certificates: another start, a missing piece, another duration and time. -/
example : { filterCert with current := 1 / 2 }.check filter 3 0 ⟨9, 0, 0, 20⟩ [] = false ∧
    { filterCert with pieces := filterCert.pieces.eraseIdx 1 }.check filter 3 0 ⟨9, 0, 0, 20⟩ [] =
      false ∧
    { filterCert with pieces := [⟨1 / 1000, (filterCert.piece 0).unknowns⟩] }.check filter 3 0
      ⟨9, 0, 0, 20⟩ [] = false ∧
    { filterCert with pieces := [] }.check filter 3 0 ⟨9, 0, 0, 20⟩ [] = false ∧
    { filterCert with time := 1 }.check filter 3 0 ⟨9, 0, 0, 20⟩ [] = false := by decide +kernel

/-- Well-formed 5 V / 1 Ω resistive supply. -/
def divider : Netlist where
  nodes := 2
  inputs := 0
  branches := [⟨1, 0, .voltageSource 5 none⟩, ⟨1, 2, .resistor 1⟩]

/-- Malformed variant of `divider` whose dangling current source references port `0` (`inputs = 0`),
which would otherwise read the clamp load current after `Netlist.withClamp`. -/
def danglingSupply : Netlist where
  nodes := 2
  inputs := 0
  branches := [⟨1, 0, .voltageSource 5 none⟩, ⟨1, 2, .resistor 1⟩,
    ⟨2, 0, .currentSource 0 (some 0)⟩]

/-- Ramp certificate on `divider` bringing node 2 from 5 V down to 31/8 V under a 3/2 A ramp. -/
def dividerCert : SupplyFailureCert where
  current := 0
  rest := [5, 5, 0, 0, 0]
  pieces := [⟨1, [[5], [5, -3 / 2], [0, -3 / 2], [0, 3 / 2], [0, 3 / 2]]⟩]
  time := 3 / 4

/-- Positive witness: `divider` fails under `⟨4, 0, 3 / 2, 0⟩` from a 5 V rest start. -/
theorem divider_check : dividerCert.check divider 2 0 ⟨4, 0, 3 / 2, 0⟩ [] = true := by
  decide +kernel

example : divider.DropsToFloor 2 0 ⟨4, 0, 3 / 2, 0⟩ fun j => ([].getD j 0 : ℚ) :=
  SupplyFailureCert.dropsToFloor_of_check divider_check

/-- Negative witness: a malformed netlist whose dangling port hijacks the clamp current is rejected
even though `(danglingSupply.withClamp 2 0).check = true` and the rest state starts above the floor.
-/
example : danglingSupply.check = false ∧ (danglingSupply.withClamp 2 0).check = true ∧
    ({ current := 0
       rest := [5, 5, 0, 0, 0, 0]
       pieces := [⟨1, [[5], [5, -3 / 2], [0, -3 / 2], [0, 3 / 2], [0, 3 / 4], [0, 3 / 4]]⟩]
       time := 3 / 4 } : SupplyFailureCert).check danglingSupply 2 0 ⟨4, 0, 3 / 4, 0⟩ [] =
      false := by decide +kernel

/-- Negative witnesses: ill-formed loads with negative `maxPower` or `minCurrent > maxCurrent` are
rejected on a well-formed netlist starting at positive voltage. -/
example : (⟨4, 0, 2, -1⟩ : SupplyLoad).check = false ∧
    dividerCert.check divider 2 0 ⟨4, 0, 2, -1⟩ [] = false ∧
    (⟨4, 3, 2, 10⟩ : SupplyLoad).check = false ∧
    ({ current := 4
       rest := [5, 1, -4, 4, 4]
       pieces := [⟨1, [[5], [1], [-4], [4], [4]]⟩]
       time := 0 } : SupplyFailureCert).check divider 2 0 ⟨4, 3, 2, 10⟩ [] = false := by
  decide +kernel

/-- Well-formed 1-node switched-off 0 V voltage source. -/
def zeroSupply : Netlist where
  nodes := 1
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩]

/-- Negative witnesses: a 0 V rest start (under arbitrary overload, unloaded, and on `divider`
with a positive-voltage piece isolating the positive rest-voltage guard) and a negative-voltage
piece flipping the sign of `(w - maxCurrent) * v ≤ maxPower` are rejected. -/
example : zeroSupply.check = true ∧ zeroSupply.nodeVoltage [0, 0, 0] 1 0 = 0 ∧
    ({ current := 0
       rest := [0, 0, 0]
       pieces := [⟨1, [[0], [-1000000], [1000000]]⟩]
       time := 0 } : SupplyFailureCert).check zeroSupply 1 0 ⟨2, 0, 1, 1⟩ [0] = false ∧
    ({ current := 0
       rest := [0, 0, 0]
       pieces := [⟨1, [[0], [0], [0]]⟩]
       time := 0 } : SupplyFailureCert).check zeroSupply 1 0 ⟨2, -1, 1, 1⟩ [0] = false ∧
    ({ current := 5
       rest := [5, 0, -5, 5, 5]
       pieces := [⟨1, [[5], [2], [-3], [3], [3]]⟩]
       time := 0 } : SupplyFailureCert).check divider 2 0 ⟨4, 0, 6, 0⟩ [] = false ∧
    ({ current := 0
       rest := [5, 5, 0, 0, 0]
       pieces := [⟨1, [[5], [-1], [-6], [6], [6]]⟩]
       time := 0 } : SupplyFailureCert).check divider 2 0 ⟨4, 0, 1, 1⟩ [] = false := by
  decide +kernel

end CslibFrontierTests.SupplyFloorFailure
