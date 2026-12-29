/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DCDissipation
import CslibFrontier.Languages.Electrical.DCEnclosure
import CslibFrontier.Languages.Electrical.ThermalTolerance

/-!
# Tests for element values that share one temperature

Synthetic clients of `CslibFrontier.Languages.Electrical.ThermalTolerance`: a divider from `12 V`
with two copper resistors, `1 %` at `25 °C`, coefficients in `[0.38, 0.40] %/K`, from `-40 °C` to
`85 °C`. The coefficients nearly cancel in the ratio.

* On the box of the whole temperature range one resistor can be cold and the other hot: the output
  ranges over `[1.955, 4.361] V`, and `[2.65, 3.38] V` fails (`whole_box_fails`). With the range cut
  into five pieces the corner check accepts, so the bounds hold at every instance with a common
  temperature (`divider_holdsAt`).
* On three pieces, the enclosure shows the wider bounds `[2.42, 3.58] V` (`enclosure_holdsAt`), and
  the product bound shows `1.46 mW` for the lower resistor (`power_holdsAt`).
* **Signs.** A negative coefficient, a coefficient of either sign, and temperatures on both sides of
  the reference: the ends of the boxes, and instances that attain them (`signs_box`,
  `signs_attained`).
* Rejected: cuts that miss an end of the temperature range, descending cuts, and empty ranges
  (`rejected`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThermalTolerance

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra

/-- A divider from the supply `vin`, which is an input port. -/
def dividerNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 1, branches := [⟨1, 0, .voltageSource 0 (some 0)⟩,
    ⟨1, 2, .resistor 30000⟩, ⟨2, 0, .resistor 10000⟩] }
  probes := []
  nodeNames := ["vin".toList, "mid".toList]
  branchNames := ["V1".toList, "R1".toList, "R2".toList]

/-- A copper resistor of nominal value `r`. -/
def copperPart (n : String) (r : ℚ) : ThermalPart :=
  ⟨[(n.toList, r)], ⟨-1 / 100, 1 / 100⟩, ⟨38 / 10000, 40 / 10000⟩⟩

/-- Both resistors at one temperature between `-40 °C` and `85 °C`. -/
def copper : ThermalDecl := ⟨[copperPart "R1" 30000, copperPart "R2" 10000], 25, ⟨-40, 85⟩⟩

/-- Cuts of the temperature range into five pieces of `25 K`. -/
def cuts5 : List ℚ := [-40, -15, 10, 35, 60, 85]

/-- Cuts of the temperature range into three pieces. -/
def cuts3 : List ℚ := [-40, 0, 40, 85]

/-! ### Corners -/

/-- The output is required within `[2.65, 3.38] V`. -/
def divider : DCRange where
  tol := copper.box copper.temp
  nominal := [1, 1]
  reading := .voltage 2 0
  sources := [⟨12, 12⟩]
  lo := some (265 / 100)
  hi := some (338 / 100)

/-- **The whole box fails**: with one resistor cold and the other hot the bounds do not hold. -/
theorem whole_box_fails : ¬ divider.Holds dividerNet := fun h => by
  have := (DCRange.holds_iff_violations (S := divider) (P := dividerNet) (by decide +kernel)).1 h
  exact absurd (congrArg List.isEmpty this) (by decide +kernel)

/-- **The accepted case**: at every instance with a common temperature there is exactly one
operating point, and the output is within `[2.65, 3.38] V`. -/
theorem divider_holdsAt {θ : List ℚ} (hθ : copper.Admits θ) : divider.HoldsAt dividerNet θ :=
  DCRange.holdsAt_of_checkOn (Ds := copper.pieces cuts5) (by decide +kernel)
    (ThermalDecl.exists_admits_pieces (by decide +kernel) hθ)

/-- There are such instances: both parts at `85 °C` with their greatest values. -/
theorem copper_admits : copper.Admits [5 / 4, 5 / 4] :=
  ⟨85, by decide +kernel, .cons ⟨1 / 100, 40 / 10000, by decide +kernel⟩
    (.cons ⟨1 / 100, 40 / 10000, by decide +kernel⟩ .nil)⟩

/-! ### Enclosures -/

/-- The boxes of the three pieces, each with the instance at its middle. -/
def copperPieces : List EnclosurePiece :=
  [⟨copper.box ⟨-40, 0⟩, [329 / 400, 329 / 400],
    ⟨[[0, 0, -1, 0, 0], [0, -24675/4, -1/4, -1/4, 3/4], [-1, -1/4, 1/32900, 1/32900, 1/32900],
      [0, 1/4, -1/32900, -1/32900, -1/32900], [0, -3/4, -1/32900, -1/32900, -1/32900]],
      [1, 1],
      [410959317/1000000000000, 410959317/1000000000000]⟩⟩,
   ⟨copper.box ⟨0, 40⟩, [49 / 50, 49 / 50],
    ⟨[[0, 0, -1, 0, 0], [0, -7350, -1/4, -1/4, 3/4], [-1, -1/4, 1/39200, 1/39200, 1/39200],
      [0, 1/4, -1/39200, -1/39200, -1/39200], [0, -3/4, -1/39200, -1/39200, -1/39200]],
      [1, 1],
      [33707899/100000000000, 33707899/100000000000]⟩⟩,
   ⟨copper.box ⟨40, 85⟩, [2297 / 2000, 2297 / 2000],
    ⟨[[0, 0, -1, 0, 0], [0, -34455/4, -1/4, -1/4, 3/4], [-1, -1/4, 1/45940, 1/45940, 1/45940],
      [0, 1/4, -1/45940, -1/45940, -1/45940], [0, -3/4, -1/45940, -1/45940, -1/45940]],
      [1, 1],
      [286533239/1000000000000, 286533239/1000000000000]⟩⟩]

/-- The output is required within `[2.42, 3.58] V`. -/
def loose : DCRange := { divider with lo := some (242 / 100), hi := some (358 / 100) }

/-- **The claim from enclosures** of three pieces: at every instance with a common temperature the
output is within `[2.42, 3.58] V`. -/
theorem enclosure_holdsAt {θ : List ℚ} (hθ : copper.Admits θ) : loose.HoldsAt dividerNet θ :=
  DCRange.holdsAt_of_checkEnclosureOn (pieces := copperPieces) (by decide +kernel) <| by
    obtain ⟨D, hD, h⟩ :=
      ThermalDecl.exists_admits_pieces (cuts := cuts3) (by decide +kernel) hθ
    rw [show copper.pieces cuts3 = copperPieces.map (·.part) from rfl] at hD
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hD
    exact ⟨π, hπ, h⟩

/-! ### Power -/

/-- The power of the lower resistor is at most `1.46 mW`. -/
def lower : Dissipation where
  tol := copper.box copper.temp
  nominal := [1, 1]
  branch := 2
  sources := [⟨12, 12⟩]
  maxPower := 146 / 100000

/-- Three pieces show the bound; the whole box does not. -/
theorem power_holdsAt {θ : List ℚ} (hθ : copper.Admits θ) : lower.HoldsAt dividerNet θ :=
  Dissipation.holdsAt_of_checkOn (Ds := copper.pieces cuts3) (by decide +kernel)
    (ThermalDecl.exists_admits_pieces (by decide +kernel) hθ)

theorem power_whole_box : lower.check dividerNet = false := by decide +kernel

/-! ### Signs -/

/-- Exact parts: `A` with the coefficient `-1 %/K`, and `B` with a coefficient in
`[-1, 2] %/K`. -/
def signs : ThermalDecl :=
  ⟨[⟨[("A".toList, 1)], ⟨0, 0⟩, ⟨-1 / 100, -1 / 100⟩⟩,
    ⟨[("B".toList, 1)], ⟨0, 0⟩, ⟨-1 / 100, 2 / 100⟩⟩], 25, ⟨5, 35⟩⟩

/-- The ranges of the factors below the reference temperature, above it, and across it. -/
theorem signs_box :
    (signs.box ⟨5, 15⟩).map (fun t => (t.lo, t.hi)) = [(11 / 10, 6 / 5), (3 / 5, 6 / 5)] ∧
    (signs.box ⟨30, 35⟩).map (fun t => (t.lo, t.hi)) = [(9 / 10, 19 / 20), (9 / 10, 6 / 5)] ∧
    (signs.box ⟨5, 35⟩).map (fun t => (t.lo, t.hi)) = [(9 / 10, 6 / 5), (3 / 5, 6 / 5)] := by
  decide +kernel

/-- The ends for the whole range are attained: at `5 °C` both greatest factors and the least of `B`,
and at `35 °C` the least of `A`. So no smaller box contains the instances. -/
theorem signs_attained : signs.Admits [6 / 5, 6 / 5] ∧ signs.Admits [6 / 5, 3 / 5] ∧
    signs.Admits [9 / 10, 6 / 5] :=
  ⟨⟨5, by decide +kernel, .cons ⟨0, -1 / 100, by decide +kernel⟩
      (.cons ⟨0, -1 / 100, by decide +kernel⟩ .nil)⟩,
    ⟨5, by decide +kernel, .cons ⟨0, -1 / 100, by decide +kernel⟩
      (.cons ⟨0, 2 / 100, by decide +kernel⟩ .nil)⟩,
    ⟨35, by decide +kernel, .cons ⟨0, -1 / 100, by decide +kernel⟩
      (.cons ⟨0, 2 / 100, by decide +kernel⟩ .nil)⟩⟩

/-! ### Rejected data -/

/-- Cuts that miss an end of the temperature range, descending cuts and empty ranges are rejected.
For the cuts `5, 35, 5, 35` the middle box is computed from the reversed interval: it is not empty,
although no temperature lies between them. -/
theorem rejected : copper.cutsCover [-40, 20] = false ∧ copper.cutsCover [0, 85] = false ∧
    signs.cutsCover [5, 35, 5, 35] = false ∧ signs.cutsCover [35, 5, 35] = false ∧
    (signs.pieces [5, 35, 5, 35])[1]?.any (fun D => D.admits [1, 1]) = true ∧
    signs.cutsCover [5, 20, 20, 35] = true ∧
    ({ copper with temp := ⟨85, -40⟩ } : ThermalDecl).cutsCover cuts5 = false ∧
    ({ signs with parts := [⟨[], ⟨1, 0⟩, ⟨0, 0⟩⟩] } : ThermalDecl).cutsCover [5, 35] = false ∧
    ({ signs with parts := [⟨[], ⟨0, 0⟩, ⟨1, 0⟩⟩] } : ThermalDecl).cutsCover [5, 35] = false := by
  decide +kernel

end CslibFrontierTests.ThermalTolerance
