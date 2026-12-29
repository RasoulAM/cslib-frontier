/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DCDissipation
import CslibFrontier.Tactic.DecideParse

/-!
# Tests for the DC dissipation of an element

Synthetic clients of `CslibFrontier.Languages.Electrical.DCDissipation`.

* `dividerText` is a divider from a supply in `[10, 14] V` with two `1 %` resistors. `upper` bounds
  the power of the upper resistor by `126 mW`: accepted, so `upper_power` holds at every operating
  point of every admitted instance. The product bound is `125.6 mW` and the largest corner power
  `124.97 mW`. With `120 mW` a corner power refutes the claim (`upper_fails`).
* **A series pass element.** `passText` has a `10 V` supply, `100 Ω`, and a part whose resistance
  ranges from `1 mΩ` to `10 MΩ`: fully on to off. Its power is largest in between, `0.25 W` at
  `100 Ω`, while at the corners of the box it is `10 µW` (`pass_corner_powers`). The product bound
  on the whole box is `1.00 W` (`pass_bound`). With the range cut into `8` pieces it is `0.3125 W`
  and with `32` pieces `0.2656 W`, and these claims are proved for the whole box (`pass_holds_8`,
  `pass_holds_32`). A bound of `0.2 W` is refuted by the power at `100 Ω`, a corner of a piece
  (`pass_fails`), although no corner of the whole box comes near it.
* Data outside the scope is rejected: a branch that does not exist.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DCDissipation

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra

/-- A divider from the supply `vin`; the supply is an input port. -/
def dividerText : String := "Divider
V1 vin 0 dc 0 ac 1
R1 vin mid 100
R2 mid 0 300
.end
"

/-- The netlist read from `dividerText`. -/
def dividerNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 1, branches := [⟨1, 0, .voltageSource 0 (some 0)⟩,
    ⟨1, 2, .resistor 100⟩, ⟨2, 0, .resistor 300⟩] }
  probes := []
  nodeNames := ["vin".toList, "mid".toList]
  branchNames := ["V1".toList, "R1".toList, "R2".toList]

theorem dividerText_parse : parse dividerText = .ok dividerNet := by decide_parse

/-- One element of nominal value `r` with relative tolerance `1 %`: the parameter is the factor. -/
def onePercent (n : String) (r : ℚ) : Tolerance := ⟨[(n.toList, r)], 99 / 100, 101 / 100⟩

/-- The power of the upper resistor (branch `1`) is at most `p`, for a supply in `[10, 14] V`. -/
def upper (p : ℚ) : Dissipation where
  tol := [onePercent "R1" 100, onePercent "R2" 300]
  nominal := [1, 1]
  branch := 1
  sources := [⟨10, 14⟩]
  maxPower := p

/-- Accepted with `126 mW`. The product bound is `4949 / 39402 W`, a little above the largest
corner power `4949 / 39601 W`; with `125 mW`, between the two, the check does not accept. -/
theorem upper_check : (upper (126 / 1000)).check dividerNet = true ∧
    (upper 0).boundOn dividerNet (upper 0).tol = 4949 / 39402 ∧
    (upper (125 / 1000)).check dividerNet = false ∧
    ((upper (125 / 1000)).violationsOn dividerNet (upper 0).tol).isEmpty = true := by
  decide +kernel

/-- **The accepted case.** At every operating point of every netlist obtained from `dividerText`
within the tolerances, with the supply in its range, the upper resistor dissipates at most
`126 mW`: its voltage `φ₁ - φ₂` times its current. -/
theorem upper_power {θ : List ℚ} (hθ : (upper (126 / 1000)).tol.Admits θ)
    {u : Fin ((upper (126 / 1000)).circuit dividerNet θ).inputs → ℝ}
    (hu : ((upper (126 / 1000)).circuit dividerNet θ).InputsWithin [⟨10, 14⟩] u)
    {φ : Fin ((upper (126 / 1000)).circuit dividerNet θ).nodes → ℝ}
    {i : Fin ((upper (126 / 1000)).circuit dividerNet θ).branches.length → ℝ}
    (h : ((upper (126 / 1000)).circuit dividerNet θ).IsOperatingPoint u φ i) :
    (potential φ 1 - potential φ 2) * (Probe.current 1).eval φ i ≤ 126 / 1000 := by
  have := ((Dissipation.holds_of_check upper_check.1) θ hθ u hu).2 φ i h
  simpa [Dissipation.power, Dissipation.voltage, Dissipation.current, upper, dividerNet,
    Netlist.branch, Probe.eval] using this

/-- **A proved failure**: with `120 mW` a corner power, `124.97 mW`, is above the bound, so the
claim is false. -/
theorem upper_fails : ¬ (upper (120 / 1000)).Holds dividerNet := by
  have h : ∃ w ∈ (upper (120 / 1000)).violationsOn dividerNet (upper 0).tol,
      w.value = 4949 / 39601 := by decide +kernel
  obtain ⟨w, hw, -⟩ := h
  exact Dissipation.not_holds_of_mem_violationsOn (by decide +kernel)
    (fun θ hθ => ToleranceDecl.admits_iff.1 (by revert θ; decide +kernel)) hw

/-! ### A series pass element -/

/-- A `10 V` supply, `100 Ω`, and the part `RT` in series. -/
def passText : String := "Series pass element
V1 vin 0 dc 10
R1 vin mid 100
RT mid 0 100
.end
"

/-- The netlist read from `passText`. -/
def passNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 0, branches := [⟨1, 0, .voltageSource 10 none⟩,
    ⟨1, 2, .resistor 100⟩, ⟨2, 0, .resistor 100⟩] }
  probes := []
  nodeNames := ["vin".toList, "mid".toList]
  branchNames := ["V1".toList, "R1".toList, "RT".toList]

theorem passText_parse : parse passText = .ok passNet := by decide_parse

/-- The power of `RT` (branch `2`) is at most `p`, for a resistance of `RT` from `1 mΩ` to
`10 MΩ`: `100 Ω` times a factor in `[10⁻⁵, 10⁵]`. -/
def pass (p : ℚ) : Dissipation where
  tol := [⟨[("RT".toList, 100)], 1 / 100000, 100000⟩]
  nominal := [1]
  branch := 2
  maxPower := p

/-- **The corners say nothing about the power.** At both corners of the box the part dissipates
`10 µW`, more than four orders of magnitude below a bound of `0.2 W`, and that bound is false
(`pass_fails`). -/
theorem pass_corner_powers : ((pass (1 / 5)).powersOn passNet (pass 0).tol).all
    (fun w => w.value == 100000 / 10000200001) = true := by
  decide +kernel

/-- **One piece**: the product bound is `10 V` times `0.1 A`, to five digits: `1.00 W` against a
largest power of `0.25 W`. -/
theorem pass_bound : (pass 0).boundOn passNet (pass 0).tol = 10000000000 / 10000200001 ∧
    (pass 1).check passNet = true ∧ (pass (99 / 100)).check passNet = false := by
  decide +kernel

/-- Cuts of the factor at which the current is `j / 8` of its largest value. -/
def cuts8 : List ℚ := [1 / 100000, 1 / 7, 1 / 3, 3 / 5, 1, 5 / 3, 3, 7, 100000]

/-- Cuts of the factor at which the current is `j / 32` of its largest value. -/
def cuts32 : List ℚ :=
  1 / 100000 :: ((List.range 31).map fun m => (32 : ℚ) / (31 - m) - 1) ++ [100000]

/-- **Eight pieces**: the product bounds of the pieces, the largest being `0.3125 W`. -/
theorem pass_bounds_8 : ((pass 0).tol.cut 0 cuts8).map (fun D' => (pass 0).boundOn passNet D') =
    [12500 / 100001, 7 / 32, 9 / 32, 5 / 16, 5 / 16, 9 / 32, 7 / 32, 12500 / 100001] := by
  decide +kernel

/-- **The claim with eight pieces**, for the whole range of the part: at most `0.3125 W`. -/
theorem pass_holds_8 : (pass (5 / 16)).Holds passNet :=
  Dissipation.holds_of_check_cut (k := 0) (cuts := cuts8) (by decide +kernel)
    (by decide +kernel) (by decide)

/-- **The claim with `32` pieces**: at most `17 / 64 W`, which is `0.2656 W`. With `0.26 W` the
check over these pieces does not accept; that claim is neither proved nor refuted by it. -/
theorem pass_holds_32 : (pass (17 / 64)).Holds passNet ∧
    (pass (26 / 100)).checkOn passNet ((pass 0).tol.cut 0 cuts32) = false :=
  ⟨Dissipation.holds_of_check_cut (k := 0) (cuts := cuts32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel), by decide +kernel⟩

/-- **A proved failure inside the box**: at `100 Ω`, a corner of the piece `[60 Ω, 100 Ω]`, the
part dissipates `0.25 W`, so a bound of `0.2 W` is false. -/
theorem pass_fails : ¬ (pass (1 / 5)).Holds passNet := by
  have h : ∃ w ∈ (pass (1 / 5)).violationsOn passNet ((pass 0).tol.withRange 0 (3 / 5) 1),
      w.θ = [1] ∧ w.value = 1 / 4 := by decide +kernel
  obtain ⟨w, hw, -⟩ := h
  exact Dissipation.not_holds_of_mem_violationsOn (by decide +kernel)
    (fun θ hθ => ToleranceDecl.admits_iff.1 (by revert θ; decide +kernel)) hw

/-! ### Data outside the scope -/

/-- A branch that does not exist is rejected as not well posed, and so is every check with it. -/
theorem outOfScope : ({ pass 1 with branch := 3 } : Dissipation).wellPosed passNet = false ∧
    ({ pass 1 with branch := 3 } : Dissipation).check passNet = false := by
  decide +kernel

end CslibFrontierTests.DCDissipation
