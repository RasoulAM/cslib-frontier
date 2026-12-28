/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DCRange
import CslibFrontier.Tactic.DecideParse

/-!
# Tests for DC ranges of a netlist

Synthetic clients of `CslibFrontier.Languages.Electrical.DCRange`.

* `dividerText` is a divider from a supply to a feedback pin that also draws a bias current. The
  two resistors have `1 %` tolerance, the supply is anywhere in `[11, 13] V` and the bias current
  in `[-0.1, 0.5] µA`. `divider` requires the pin to stay in `[2.7, 3.3] V`: accepted, so
  `divider_range` holds at every operating point of every admitted instance, and there is exactly
  one (`divider_unique`).
* `tightDivider` asks for at most `3.25 V`: rejected, and `tightDivider_violated` gives an admitted
  instance with inputs in their ranges whose pin is above `3.25 V`; so the claim fails
  (`tightDivider_fails`).
* The corner readings are the hand formula `(u₀ / R1 - u₁) R1 R2 / (R1 + R2)`, with the supply and
  the bias current at opposite ends (`divider_readings`), and each is attained at an operating
  point (`divider_attained`).
* `lowerCurrent` bounds the current of the lower resistor from above only.
* Two supplies of different values in parallel have no operating point, and a node behind a
  capacitor has no determined voltage, although the required reading has: both claims fail
  (`clash_fails`, `floating_fails`).
* On the network with the floating node the data are not well posed, and the computed readings are
  not certified: they are `0`, since the determinant vanishes (`floating_readings`).
* Data outside the scope is rejected: two elements that share one parameter, a probe at a node
  that does not exist, and a reversed source range.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DCRange

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra

/-- A divider from the supply `vin` to the pin `fb`; the pin draws the current of `I1`. Both
sources are input ports. -/
def dividerText : String := "Divider to a feedback pin
V1 vin 0 dc 0 ac 1
R1 vin fb 30k
R2 fb 0 10k
I1 fb 0 dc 0 ac 1
.end
"

/-- The netlist read from `dividerText`. -/
def dividerNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 2, branches := [⟨1, 0, .voltageSource 0 (some 0)⟩,
    ⟨1, 2, .resistor 30000⟩, ⟨2, 0, .resistor 10000⟩, ⟨2, 0, .currentSource 0 (some 1)⟩] }
  probes := []
  nodeNames := ["vin".toList, "fb".toList]
  branchNames := ["V1".toList, "R1".toList, "R2".toList, "I1".toList]

theorem dividerText_parse : parse dividerText = .ok dividerNet := by decide_parse

/-- One element of nominal value `r` with relative tolerance `1 %`: the parameter is the factor. -/
def onePercent (n : String) (r : ℚ) : Tolerance := ⟨[(n.toList, r)], 99 / 100, 101 / 100⟩

/-- The requirement: the pin voltage within `[2.7, 3.3] V`, for a supply in `[11, 13] V` and a
bias current in `[-0.1, 0.5] µA`. -/
def divider : DCRange where
  tol := [onePercent "R1" 30000, onePercent "R2" 10000]
  nominal := [1, 1]
  reading := .voltage 2 0
  sources := [⟨11, 13⟩, ⟨-1 / 10 ^ 7, 5 / 10 ^ 7⟩]
  lo := some (27 / 10)
  hi := some (33 / 10)

theorem divider_check : divider.check dividerNet = true := by decide +kernel

/-- **The accepted case.** At every operating point of every netlist obtained from `dividerText`
within the tolerances, with the supply and the bias current in their ranges, the pin is between
`2.7 V` and `3.3 V`. -/
theorem divider_range {θ : List ℚ} (hθ : divider.tol.Admits θ)
    {u : Fin (divider.circuit dividerNet θ).inputs → ℝ}
    (hu : (divider.circuit dividerNet θ).InputsWithin divider.sources u)
    {φ : Fin (divider.circuit dividerNet θ).nodes → ℝ}
    {i : Fin (divider.circuit dividerNet θ).branches.length → ℝ}
    (h : (divider.circuit dividerNet θ).IsOperatingPoint u φ i) :
    potential φ 2 ∈ Set.Icc (27 / 10 : ℝ) (33 / 10) := by
  have := ((DCRange.holds_of_check divider_check) θ hθ u hu).2 φ i h
  simpa [DCRange.Within, divider, Probe.eval, potential] using this

/-- **The accepted case is not empty**: every admitted instance has exactly one operating point,
for all inputs in their ranges. -/
theorem divider_unique {θ : List ℚ} (hθ : divider.tol.Admits θ)
    {u : Fin (divider.circuit dividerNet θ).inputs → ℝ}
    (hu : (divider.circuit dividerNet θ).InputsWithin divider.sources u) :
    ∃! z : (Fin (divider.circuit dividerNet θ).nodes → ℝ) ×
        (Fin (divider.circuit dividerNet θ).branches.length → ℝ),
      (divider.circuit dividerNet θ).IsOperatingPoint u z.1 z.2 :=
  ((DCRange.holds_of_check divider_check) θ hθ u hu).1

/-- Every corner reading is `(u₀ / R1 - u₁) R1 R2 / (R1 + R2)`, and the least and the greatest
reading at a corner have the supply and the bias current at opposite ends of their ranges. -/
theorem divider_readings : (divider.readings dividerNet).length = 8 ∧
    (divider.readings dividerNet).all (fun w =>
      let r₁ := w.θ.getD 0 0 * 30000
      let r₂ := w.θ.getD 1 0 * 10000
      decide (w.value = (w.inputs.getD 0 0 / r₁ - w.inputs.getD 1 0) * (r₁ * r₂ / (r₁ + r₂))) &&
        (w.inputs == [11, 5 / 10 ^ 7] || w.inputs == [13, -1 / 10 ^ 7])) = true := by
  decide +kernel

/-- **The computed readings are attained**: each of the eight is the pin voltage at an operating
point of an admitted instance with the supply and the bias current in their ranges. -/
theorem divider_attained {w : CornerReading} (h : w ∈ divider.readings dividerNet) :
    divider.tol.Admits w.θ ∧ ∃ u, (divider.circuit dividerNet w.θ).InputsWithin divider.sources u ∧
      ∃ φ i, (divider.circuit dividerNet w.θ).IsOperatingPoint u φ i ∧ potential φ 2 = w.value := by
  obtain ⟨hθ, hu, φ, i, hop, he⟩ :=
    DCRange.exists_of_mem_readings (by decide +kernel : divider.wellPosed dividerNet = true) h
  exact ⟨hθ, _, hu, φ, i, hop, by simpa [divider, Probe.eval, potential] using he⟩

/-- The same divider with at most `3.25 V` required at the pin. -/
def tightDivider : DCRange := { divider with hi := some (13 / 4) }

/-- **The rejected case**: the data are well posed, and at the corner with `R1` low and `R2` high,
the greatest supply and the least bias current, the pin is above `3.25 V`. -/
theorem tightDivider_check : tightDivider.check dividerNet = false ∧
    tightDivider.wellPosed dividerNet = true ∧
    ∃ w ∈ tightDivider.violations dividerNet,
      (w.θ = [99 / 100, 101 / 100] ∧ w.inputs = [13, -1 / 10 ^ 7]) ∧ 13 / 4 < w.value := by
  decide +kernel

/-- **The requirement fails at a real operating point**: some admitted instance with inputs in
their ranges has an operating point whose pin is above `3.25 V`. -/
theorem tightDivider_violated : ∃ θ, tightDivider.tol.Admits θ ∧
    ∃ u, (tightDivider.circuit dividerNet θ).InputsWithin tightDivider.sources u ∧
      ∃ φ i, (tightDivider.circuit dividerNet θ).IsOperatingPoint u φ i ∧
        13 / 4 < tightDivider.reading.eval φ i := by
  obtain ⟨-, hw, w, hm, -, hs⟩ := tightDivider_check
  obtain ⟨hθ, hu, ⟨φ, i, hop, he⟩, -⟩ := DCRange.exists_of_mem_violations hw hm
  exact ⟨w.θ, hθ, _, hu, φ, i, hop, by
    simpa [he] using show ((13 / 4 : ℚ) : ℝ) < w.value from Rat.cast_lt.2 hs⟩

/-- So the claim of `tightDivider` is false. -/
theorem tightDivider_fails : ¬ tightDivider.Holds dividerNet := by
  obtain ⟨-, hw, w, hm, -⟩ := tightDivider_check
  exact fun h => List.ne_nil_of_mem hm ((DCRange.holds_iff_violations hw).1 h)

/-- An upper bound alone, on a current: the lower resistor (branch `2`) carries at most
`0.34 mA`. -/
def lowerCurrent : DCRange :=
  { divider with
    reading := .current 2
    lo := none
    hi := some (34 / 10 ^ 5) }

/-- Accepted; with `0.32 mA` it is rejected, since the current reaches `13 V / 39.6 kΩ`. -/
theorem lowerCurrent_check : lowerCurrent.check dividerNet = true ∧
    ({ lowerCurrent with hi := some (32 / 10 ^ 5) } : DCRange).check dividerNet = false := by
  decide +kernel

/-! ### Netlists without a determined operating point -/

/-- Two supplies of `1 V` and `2 V` in parallel across a resistor, and a node `b` that is
connected only through a capacitor. -/
def clashNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 0, branches := [⟨1, 0, .voltageSource 1 none⟩,
    ⟨1, 0, .voltageSource 2 none⟩, ⟨1, 0, .resistor 1000⟩, ⟨1, 2, .capacitor (1 / 10 ^ 9)⟩] }
  probes := []
  nodeNames := ["a".toList, "b".toList]
  branchNames := ["V1".toList, "V2".toList, "R1".toList, "C1".toList]

/-- A requirement on the voltage of the node `a`. -/
def clash : DCRange where
  tol := [onePercent "R1" 1000]
  nominal := [1]
  reading := .voltage 1 0
  hi := some 3

/-- **No operating point**: the two source equations clash at the nominal instance, so the claim
fails although the bound is generous. -/
theorem clash_fails : ¬ clash.Holds clashNet :=
  DCRange.not_holds_of_checkDCContradiction (θ := [1]) (u₀ := []) (w := [0, 0, 1, -1, 0, 0])
    (by decide +kernel) (by decide +kernel) (fun j => j.elim0) (by decide +kernel)

/-- The same network with one supply. The node `b` is connected only through the capacitor. -/
def floatingNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 0, branches := [⟨1, 0, .voltageSource 1 none⟩,
    ⟨1, 0, .resistor 1000⟩, ⟨1, 2, .capacitor (1 / 10 ^ 9)⟩] }
  probes := []
  nodeNames := ["a".toList, "b".toList]
  branchNames := ["V1".toList, "R1".toList, "C1".toList]

/-- **The operating point is not unique**: the required reading, at the node `a`, is `1 V` at
every operating point, but the potential of `b` is arbitrary at DC. So the claim fails, by an
ambiguity certificate for a probe at `b`. -/
theorem floating_fails : ¬ clash.Holds floatingNet :=
  DCRange.not_holds_of_checkDCAmbiguity (θ := [1]) (u₀ := []) (p := .voltage 2 0)
    (a := ⟨[1, 0, -1 / 1000, 1 / 1000, 0], [0, 1, 0, 0, 0]⟩)
    (by decide +kernel) (by decide +kernel) (fun j => j.elim0) (by decide +kernel)

/-- **Outside the scope of the corner check**: the determinant of this instance vanishes, so the
data are not well posed, and the computed readings are uncertified and equal to `0`, although the
node `a` is at `1 V` at every operating point. The check rejects such data before it reads
them. -/
theorem floating_readings : clash.wellPosed floatingNet = false ∧
    (clash.readings floatingNet).all (fun w => w.value == 0) = true ∧
    clash.check floatingNet = false := by
  decide +kernel

/-! ### Data outside the scope -/

/-- One parameter that sets two resistors, a probe at a node that does not exist, and a source
range with its ends reversed: all are rejected as not well posed. -/
theorem outOfScope : ({ divider with
      tol := [⟨[("R1".toList, 30000), ("R2".toList, 10000)], 99 / 100, 101 / 100⟩]
      nominal := [1] } : DCRange).wellPosed dividerNet = false ∧
    ({ divider with reading := .voltage 3 0 } : DCRange).wellPosed dividerNet = false ∧
    ({ divider with sources := [⟨13, 11⟩] } : DCRange).wellPosed dividerNet = false := by
  decide +kernel

end CslibFrontierTests.DCRange
