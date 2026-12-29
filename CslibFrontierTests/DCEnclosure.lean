/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.DCEnclosure

/-!
# Tests for the enclosure of a DC reading

Synthetic clients of `CslibFrontier.Languages.Electrical.DCEnclosure`. Every acceptance and
rejection is closed by `decide +kernel`.

* `dividerNet` is a divider from a supply to a feedback pin that also draws a bias current, with a
  capacitor at the pin. The two resistors have `1 %` tolerance and the capacitor `10 %`, the supply
  is anywhere in `[11, 13] V` and the bias current in `[-0.1, 0.5] µA`. The enclosure of the pin
  voltage around the nominal instance is `[2.69694, 3.30006] V` (`divider_enclosure`); the exact
  range is `[2.7052, 3.2998] V`. So `[2.69, 3.31] V` is accepted, and `divider_range` holds at every
  operating point of every admitted instance.
* **Inside the slack.** `[2.7, 3.3] V` holds, as the corner check of
  `CslibFrontier.Languages.Electrical.DCRange` shows, but the enclosure does not reach it and is
  rejected (`tight_rejected`).
* **A parameter that sets two elements.** One factor for both resistors is outside the scope of
  the corner check. The enclosure treats the two values as independent and accepts
  (`shared_check`).
* **Another centre.** The enclosure around an instance at a corner of the box is wider
  (`corner_centre`).
* **Rejected data**: a wrong inverse, a `t` that is too small, a tolerance on a source, a probe at
  a node that does not exist, and a reversed source range.
* **Pieces.** With `R1` within `20 %` one enclosure for the whole box is too wide for
  `[2.25, 3.9] V` (`wide_rejected`). Two pieces along `R1` pass (`wide_pieces`), so the claim holds
  (`wide_holds`); a piece with a rejected certificate fails the check, and so do parts with other
  parameters than the declaration (`wide_bad_piece`).
* **Pieces along two parameters.** With both resistors within `20 %`, two pieces along `R1` do not
  show `[1.85, 4.375] V`; the four pieces along both do (`both_pieces`, `both_holds`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DCEnclosure

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra

/-- A divider from the supply `vin` to the pin `fb`, with a capacitor at the pin; the pin draws
the current of `I1`. Both sources are input ports. -/
def dividerNet : ParsedNetlist where
  netlist := { nodes := 2, inputs := 2, branches := [⟨1, 0, .voltageSource 0 (some 0)⟩,
    ⟨1, 2, .resistor 30000⟩, ⟨2, 0, .resistor 10000⟩, ⟨2, 0, .currentSource 0 (some 1)⟩,
    ⟨2, 0, .capacitor (1 / 10 ^ 7)⟩] }
  probes := []
  nodeNames := ["vin".toList, "fb".toList]
  branchNames := ["V1".toList, "R1".toList, "R2".toList, "I1".toList, "C1".toList]

/-- One element of nominal value `r` whose factor is within `p` of `1`. -/
def within (n : String) (r p : ℚ) : Tolerance := ⟨[(n.toList, r)], 1 - p, 1 + p⟩

/-- The requirement: the pin voltage within `[2.69, 3.31] V`, for a supply in `[11, 13] V` and a
bias current in `[-0.1, 0.5] µA`. -/
def divider : DCRange where
  tol := [within "R1" 30000 (1 / 100), within "R2" 10000 (1 / 100),
    within "C1" (1 / 10 ^ 7) (1 / 10)]
  nominal := [1, 1, 1]
  reading := .voltage 2 0
  sources := [⟨11, 13⟩, ⟨-1 / 10 ^ 7, 5 / 10 ^ 7⟩]
  lo := some (269 / 100)
  hi := some (331 / 100)

/-- The inverse of the DC matrix of the nominal instance. -/
def inverse : List (List ℚ) :=
  [[0, 0, -1, 0, 0, 0, 0], [0, -7500, -1/4, -1/4, 3/4, 7500, -7500],
    [-1, -1/4, 1/40000, 1/40000, 1/40000, 1/4, -1/4],
    [0, 1/4, -1/40000, -1/40000, -1/40000, -1/4, 1/4],
    [0, -3/4, -1/40000, -1/40000, -1/40000, 3/4, -3/4], [0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 1]]

/-- The certificate: the inverse, `v = 1`, and bounds `t` for the currents of the two resistors
(about `0.33 mA`); the capacitor carries none. -/
def cert : RankOneCert :=
  ⟨inverse, [1, 1, 1], [2629899/8000000000, 13147493/40000000000, 0]⟩

/-- The enclosure of the pin voltage. -/
theorem divider_enclosure : divider.enclosureOn dividerNet divider.tol [1, 1, 1] cert =
    some ⟨1078777259/400000000, 1320022741/400000000⟩ := by decide +kernel

theorem divider_check : divider.checkEnclosure dividerNet [1, 1, 1] cert = true := by
  decide +kernel

/-- **The accepted case.** At every operating point of every netlist obtained from `dividerNet`
within the tolerances, with the supply and the bias current in their ranges, the pin is between
`2.69 V` and `3.31 V`. -/
theorem divider_range {θ : List ℚ} (hθ : divider.tol.Admits θ)
    {u : Fin (divider.circuit dividerNet θ).inputs → ℝ}
    (hu : (divider.circuit dividerNet θ).InputsWithin divider.sources u)
    {φ : Fin (divider.circuit dividerNet θ).nodes → ℝ}
    {i : Fin (divider.circuit dividerNet θ).branches.length → ℝ}
    (h : (divider.circuit dividerNet θ).IsOperatingPoint u φ i) :
    potential φ 2 ∈ Set.Icc (269 / 100 : ℝ) (331 / 100) := by
  have := ((DCRange.holds_of_checkEnclosure divider_check) θ hθ u hu).2 φ i h
  simpa [DCRange.Within, divider, Probe.eval, potential] using this

/-- **The accepted case is not empty**: every admitted instance has exactly one operating point,
for all inputs in their ranges. -/
theorem divider_unique {θ : List ℚ} (hθ : divider.tol.Admits θ)
    {u : Fin (divider.circuit dividerNet θ).inputs → ℝ}
    (hu : (divider.circuit dividerNet θ).InputsWithin divider.sources u) :
    ∃! z : (Fin (divider.circuit dividerNet θ).nodes → ℝ) ×
        (Fin (divider.circuit dividerNet θ).branches.length → ℝ),
      (divider.circuit dividerNet θ).IsOperatingPoint u z.1 z.2 :=
  ((DCRange.holds_of_checkEnclosure divider_check) θ hθ u hu).1

/-- **Inside the slack.** The pin stays within `[2.7, 3.3] V`: the corner check accepts. The
enclosure is `[2.69694, 3.30006] V` and does not show it. -/
theorem tight_rejected :
    ({ divider with lo := some (27 / 10), hi := some (33 / 10) } : DCRange).check dividerNet =
      true ∧
    ({ divider with lo := some (27 / 10), hi := some (33 / 10) } : DCRange).checkEnclosure
      dividerNet [1, 1, 1] cert = false := by
  decide +kernel

/-- **A parameter that sets two elements.** One factor for both resistors: the corner check
rejects the data, the enclosure accepts the same bounds as for independent values. -/
def shared : DCRange :=
  { divider with
    tol := [⟨[("R1".toList, 30000), ("R2".toList, 10000)], 99 / 100, 101 / 100⟩]
    nominal := [1] }

theorem shared_check : shared.wellPosed dividerNet = false ∧
    shared.checkEnclosure dividerNet [1]
      ⟨inverse, [1, 1], [2629899/8000000000, 13147493/40000000000]⟩ = true := by
  decide +kernel

/-- **Another centre.** Around the instance with `R1` at its lower end the enclosure is
`[2.6916, 3.3508] V`: valid, and wider than around the nominal instance. -/
theorem corner_centre : divider.enclosureOn dividerNet divider.tol [99 / 100, 1, 1]
    ⟨[[0, 0, -1, 0, 0, 0, 0],
      [0, -2970000/397, -100/397, -100/397, 297/397, 2970000/397, -2970000/397],
      [-1, -100/397, 1/39700, 1/39700, 1/39700, 100/397, -100/397],
      [0, 100/397, -1/39700, -1/39700, -1/39700, -100/397, 100/397],
      [0, -297/397, -1/39700, -1/39700, -1/39700, 297/397, -297/397], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]], [1, 1, 1],
      [33379487/100000000000, 166871843/500000000000, 0]⟩ =
    some ⟨5342875601629/1985000000000, 6651184398371/1985000000000⟩ := by decide +kernel

/-! ### Rejected data -/

/-- A wrong entry of the inverse, and a `t` that is too small for the currents. -/
theorem wrong_certificate :
    divider.enclosureOn dividerNet divider.tol [1, 1, 1]
      ⟨inverse.set 1 [0, -7500, -1/4, -1/4, 3/4, 7500, 7500], cert.v, cert.t⟩ = none ∧
    divider.enclosureOn dividerNet divider.tol [1, 1, 1]
      ⟨inverse, [1, 1, 1], [3/10000, 3/10000, 0]⟩ = none := by
  decide +kernel

/-- A tolerance on the supply, a probe at a node that does not exist, and a source range with its
ends reversed. -/
theorem outOfScope :
    ({ divider with tol := [within "V1" 1 (1 / 100)], nominal := [1] } : DCRange).checkEnclosure
      dividerNet [1] ⟨inverse, [1], [1]⟩ = false ∧
    ({ divider with reading := .voltage 3 0 } : DCRange).checkEnclosure dividerNet [1, 1, 1]
      cert = false ∧
    ({ divider with sources := [⟨13, 11⟩] } : DCRange).checkEnclosure dividerNet [1, 1, 1]
      cert = false := by
  decide +kernel

/-! ### Pieces of the box -/

/-- The divider with `R1` within `20 %`: the pin voltage is required within `[2.25, 3.9] V`. -/
def wide : DCRange :=
  { divider with
    tol := [within "R1" 30000 (1 / 5), within "R2" 10000 (1 / 100),
      within "C1" (1 / 10 ^ 7) (1 / 10)]
    lo := some (225 / 100)
    hi := some (39 / 10) }

/-- **One enclosure for the whole box fails.** Around the nominal instance the enclosure is
`[2.1414, 3.8556] V`; the exact range is `[2.3687, 3.8512] V`. -/
theorem wide_rejected : wide.enclosureOn dividerNet wide.tol [1, 1, 1]
      ⟨inverse, [1, 1, 1], [384011801/1000000000000, 383961751/1000000000000, 0]⟩ =
      some ⟨85657406687/40000000000, 154222593313/40000000000⟩ ∧
    wide.checkEnclosure dividerNet [1, 1, 1]
      ⟨inverse, [1, 1, 1], [384011801/1000000000000, 383961751/1000000000000, 0]⟩ = false := by
  decide +kernel

/-- The two pieces of the box along `R1`, cut at its nominal value, each with the instance at the
middle of its range of `R1` and the certificate for it. -/
def widePieces : List EnclosurePiece :=
  [⟨wide.tol.withRange 0 (4 / 5) 1, [9 / 10, 1, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -270000/37, -10/37, -10/37, 27/37, 270000/37, -270000/37],
      [-1, -10/37, 1/37000, 1/37000, 1/37000, 10/37, -10/37],
      [0, 10/37, -1/37000, -1/37000, -1/37000, -10/37, 10/37],
      [0, -27/37, -1/37000, -1/37000, -1/37000, 27/37, -27/37], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]], [1, 1, 1],
      [76802353/200000000000, 383949541/1000000000000, 0]⟩⟩,
   ⟨wide.tol.withRange 0 1 (6 / 5), [11 / 10, 1, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -330000/43, -10/43, -10/43, 33/43, 330000/43, -330000/43],
      [-1, -10/43, 1/43000, 1/43000, 1/43000, 10/43, -10/43],
      [0, 10/43, -1/43000, -1/43000, -1/43000, -10/43, 10/43],
      [0, -33/43, -1/43000, -1/43000, -1/43000, 33/43, -33/43], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]], [1, 1, 1],
      [81566423/250000000000, 326226117/1000000000000, 0]⟩⟩]

/-- **The two pieces pass**: the enclosures are `[2.6299, 3.8537] V` and `[2.3016, 3.2767] V`. -/
theorem wide_pieces : wide.checkEnclosureOn dividerNet widePieces = true := by decide +kernel

/-- So the claim holds on the whole box: the pieces are those of `ToleranceDecl.cut` along `R1`,
and the cuts start and finish at the ends of its range. -/
theorem wide_holds : wide.Holds dividerNet :=
  DCRange.holds_of_checkEnclosureOn_cut (k := 0) (cuts := [4 / 5, 1, 6 / 5]) wide_pieces rfl
    (by decide +kernel) (by decide)

/-- A piece whose certificate is rejected fails the whole check, and so do parts that do not have
the parameters of the declaration. -/
theorem wide_bad_piece : wide.checkEnclosureOn dividerNet
      (widePieces.set 1 ⟨wide.tol.withRange 0 1 (6 / 5), [11 / 10, 1, 1],
        ⟨inverse, [1, 1, 1], [1/1000, 1/1000, 0]⟩⟩) = false ∧
    wide.checkEnclosureOn dividerNet
      (widePieces.map fun π => { π with part := π.part ++ π.part }) = false := by
  decide +kernel

/-! ### Pieces along two parameters -/

/-- The divider with both resistors within `20 %`: the pin voltage is required within
`[1.85, 4.375] V`. -/
def wideBoth : DCRange :=
  { divider with
    tol := [within "R1" 30000 (1 / 5), within "R2" 10000 (1 / 5), within "C1" (1 / 10 ^ 7) (1 / 10)]
    lo := some (185 / 100)
    hi := some (4375 / 1000) }

/-- The cuts of both resistors at their nominal values. -/
def bothCuts : List (ℕ × List ℚ) := [(0, [4 / 5, 1, 6 / 5]), (1, [4 / 5, 1, 6 / 5])]

/-- The two pieces along `R1` alone, each with the instance at its middle. -/
def halfPieces : List EnclosurePiece :=
  [⟨wideBoth.tol.withRange 0 (4 / 5) 1, [9 / 10, 1, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -270000/37, -10/37, -10/37, 27/37, 270000/37, -270000/37],
      [-1, -10/37, 1/37000, 1/37000, 1/37000, 10/37, -10/37],
      [0, 10/37, -1/37000, -1/37000, -1/37000, -10/37, 10/37],
      [0, -27/37, -1/37000, -1/37000, -1/37000, 27/37, -27/37], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]],
      [1, 1, 1],
      [406402773/1000000000000, 406340611/1000000000000, 0]⟩⟩,
   ⟨wideBoth.tol.withRange 0 1 (6 / 5), [11 / 10, 1, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -330000/43, -10/43, -10/43, 33/43, 330000/43, -330000/43],
      [-1, -10/43, 1/43000, 1/43000, 1/43000, 10/43, -10/43],
      [0, 10/43, -1/43000, -1/43000, -1/43000, -10/43, 10/43],
      [0, -33/43, -1/43000, -1/43000, -1/43000, 33/43, -33/43], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]],
      [1, 1, 1],
      [68447021/200000000000, 34219557/100000000000, 0]⟩⟩]

/-- The four pieces along `R1` and `R2`, each with the instance at its middle. -/
def bothPieces : List EnclosurePiece :=
  [⟨(wideBoth.tol.withRange 0 (4 / 5) 1).withRange 1 (4 / 5) 1, [9 / 10, 9 / 10, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -6750, -1/4, -1/4, 3/4, 6750, -6750],
      [-1, -1/4, 1/36000, 1/36000, 1/36000, 1/4, -1/4],
      [0, 1/4, -1/36000, -1/36000, -1/36000, -1/4, 1/4],
      [0, -3/4, -1/36000, -1/36000, -1/36000, 3/4, -3/4], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]],
      [1, 1, 1],
      [40638947/100000000000, 40633947/100000000000, 0]⟩⟩,
   ⟨(wideBoth.tol.withRange 0 (4 / 5) 1).withRange 1 1 (6 / 5), [9 / 10, 11 / 10, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -148500/19, -11/38, -11/38, 27/38, 148500/19, -148500/19],
      [-1, -11/38, 1/38000, 1/38000, 1/38000, 11/38, -11/38],
      [0, 11/38, -1/38000, -1/38000, -1/38000, -11/38, 11/38],
      [0, -27/38, -1/38000, -1/38000, -1/38000, 27/38, -27/38], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]],
      [1, 1, 1],
      [382512923/1000000000000, 191219619/500000000000, 0]⟩⟩,
   ⟨(wideBoth.tol.withRange 0 1 (6 / 5)).withRange 1 (4 / 5) 1, [11 / 10, 9 / 10, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -49500/7, -3/14, -3/14, 11/14, 49500/7, -49500/7],
      [-1, -3/14, 1/42000, 1/42000, 1/42000, 3/14, -3/14],
      [0, 3/14, -1/42000, -1/42000, -1/42000, -3/14, 3/14],
      [0, -11/14, -1/42000, -1/42000, -1/42000, 11/14, -11/14], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]],
      [1, 1, 1],
      [85555819/250000000000, 68438941/200000000000, 0]⟩⟩,
   ⟨(wideBoth.tol.withRange 0 1 (6 / 5)).withRange 1 1 (6 / 5), [11 / 10, 11 / 10, 1],
    ⟨[[0, 0, -1, 0, 0, 0, 0], [0, -8250, -1/4, -1/4, 3/4, 8250, -8250],
      [-1, -1/4, 1/44000, 1/44000, 1/44000, 1/4, -1/4],
      [0, 1/4, -1/44000, -1/44000, -1/44000, -1/4, 1/4],
      [0, -3/4, -1/44000, -1/44000, -1/44000, 3/4, -3/4], [0, 0, 0, 0, 0, -1, 0],
      [0, 0, 0, 0, 0, 0, 1]],
      [1, 1, 1],
      [325136577/1000000000000, 325086577/1000000000000, 0]⟩⟩]

/-- **One parameter is not enough**: the two pieces along `R1` cover the box, their certificates
are accepted, and their enclosures `[2.0468, 4.4368] V` and `[1.7903, 3.7880] V` are too wide. The
four pieces along both resistors pass. -/
theorem both_pieces : wideBoth.checkEnclosureOn dividerNet halfPieces = false ∧
    (halfPieces.all fun π =>
      (wideBoth.enclosureOn dividerNet π.part π.centre π.cert).isSome) = true ∧
    wideBoth.checkEnclosureOn dividerNet bothPieces = true := by
  decide +kernel

/-- So the claim holds on the whole box. -/
theorem both_holds : wideBoth.Holds dividerNet :=
  DCRange.holds_of_checkEnclosureOn_cutAll (cs := bothCuts) both_pieces.2.2 rfl (by decide +kernel)

/-- Cuts that miss an end of a range, a single cut, descending cuts, and a parameter that does not
exist are rejected; cutting along no parameter leaves the whole box. A second cut of the same
parameter undoes the first one: two copies of the box. -/
theorem bad_cuts : wideBoth.tol.cutsCover [(0, [4 / 5, 1])] = false ∧
    wideBoth.tol.cutsCover [(0, [9 / 10, 6 / 5])] = false ∧
    wideBoth.tol.cutsCover [(0, [1])] = false ∧
    wideBoth.tol.cutsCover [(3, [4 / 5, 6 / 5])] = false ∧
    wideBoth.tol.cutsCover [(0, [4 / 5, 6 / 5, 4 / 5, 6 / 5])] = false ∧
    wideBoth.tol.cutsCover [] = true ∧ wideBoth.tol.cutAll [] = [wideBoth.tol] ∧
    wideBoth.tol.cutAll [(0, [4 / 5, 1, 6 / 5]), (0, [4 / 5, 6 / 5])] =
      [wideBoth.tol, wideBoth.tol] := by
  decide +kernel

end CslibFrontierTests.DCEnclosure
