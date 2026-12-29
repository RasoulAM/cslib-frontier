/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the certificates for circuits with several clamps)

import CslibFrontier.Languages.Electrical.ClampRegion
import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Languages.Electrical.SeveralClamps
import CslibFrontier.Tactic.DecideParse

/-! # Tests for circuits with several clamps

The circuit and its values are invented: a two-stage amplifier whose first stage runs into its
supply rails at `a`, with a limiter at `lim` behind it, inside one feedback loop. The certificate is
the output of an untrusted generator and is checked by the kernel (`decide +kernel`).

* **Recovery** with rails at `-3` V and `5` V at both places (`rails`): every trajectory converges
  to one steady state, and one exists from a start far beyond the rails.
* **Rejections**: altered certificates, a certificate for other places, and a clamp at a node whose
  voltage follows the clamp current at once.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SeveralClamps

open Set Filter Topology Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open Cslib.ForMathlib (IsClippingLaw)

def ampText : String := "Two-stage amplifier with supply rails inside and a limiter behind
Vin in 0 dc 0 ac 1
G1 0 a in out 1m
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
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨0, 2, .vccs (1 / 1000) 1 3⟩,
    ⟨2, 0, .resistor 1000000⟩, ⟨2, 0, .capacitor (1 / 100000000)⟩, ⟨0, 4, .vccs (1 / 1000) 2 0⟩,
    ⟨4, 0, .resistor 2000⟩, ⟨4, 0, .capacitor (1 / 1000000000)⟩, ⟨4, 3, .resistor 1000⟩,
    ⟨3, 0, .capacitor (1 / 10000000000)⟩]

example : parse ampText = .ok ⟨amp, [], ["in", "a", "out", "lim"].map String.toList,
    ["Vin", "G1", "R1", "C1", "G2", "R2", "C2", "R3", "C3"].map String.toList⟩ := by decide_parse

/-- The rails at `a` and the limiter at `lim`, with at least 1 mS beyond their ranges. -/
def places : List Clamp := [⟨2, 0, 1 / 1000⟩, ⟨4, 0, 1 / 1000⟩]

def ampCert : SeveralClampsCert where
  dec := {
    k := 3
    r := 12
    T := [[(7, 1)], [(10, 1)], [(12, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5,
      1)], [(8, 1)], [(13, 1)], [(14, 1)], [(11, 1)], [(9, 1)], [(6, 1)]]
    Tᵢ := [[(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(14, 1)], [(0, 1)], [(9,
      1)], [(13, 1)], [(1, 1)], [(12, 1)], [(2, 1)], [(10, 1)], [(11, 1)]]
    U := [[(7, 1)], [(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(8, 1)], [(14, 1)], [(4, 1)], [(9, 1)],
      [(13, 1)], [(6, 1)], [(12, 1)], [(5, 1)], [(10, 1)], [(11, 1)]]
    Uᵢ := [[(1, 1)], [(3, 1)], [(2, 1)], [(4, 1)], [(7, 1)], [(12, 1)], [(10, 1)], [(0, 1)], [(5,
      1)], [(8, 1)], [(13, 1)], [(14, 1)], [(11, 1)], [(9, 1)], [(6, 1)]]
    LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
    UE := [[(0, 1 / 100000000)], [(1, 1 / 1000000000)], [(2, 1 / 10000000000)]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(4, -1 / 1000), (5, 1)], [(6, 1)],
      [(7, 1)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)]]
    UF := [[(0, -1)], [(1, -1), (5, 1), (7, -1), (11, -1)], [(2, -1), (9, 1)], [(3, -1), (6, 1), (8,
      -1), (9, -1), (10, -1)], [(4, -1)], [(5, -1)], [(6, -1)], [(7, -1)], [(8, -1)], [(9, -1000)],
      [(10, -2000)], [(11, -1000000)]]
    K := [[], [(0, 1 / 1000000), (2, 1 / 1000)], [(1, -1 / 1000), (2, 1 / 1000)], [(0, -1 / 1000),
      (1, 3 / 2000), (2, -1 / 1000)], [], [(2, 1 / 1000)], [(0, -1 / 1000)], [], [], [(1, -1 /
      1000), (2, 1 / 1000)], [(1, -1 / 2000)], [(0, -1 / 1000000)]]
    A := [[-100, 0, -100000], [1000000, -1500000, 1000000], [0, 10000000, -10000000]] }
  real := {
    W := [[], [(0, -1 / 1000), (1, 1)], [], [(2, 1)], [(0, -1)], [(0, -1 / 1000)], [], [(1, -1)],
      [(2, -1)], [], [], []]
    B := [[(0, 100000), (1, -100000000)], [(2, -1000000000)], []] }
  feedback := {
    P := [[1048576 / 78125, 0, 0], [0, 2097152 / 1953125, 0], [0, 0, 15 / 128]]
    storage := ⟨[[1], [0, 1], [0, 0, 1]], [1048576 / 78125, 2097152 / 1953125, 15 / 128]⟩
    mu := [1342177280, 1073741824]
    gamma := [1 / 1000, 1 / 1000]
    decay := ⟨[[1], [-400 / 1001, 1], [500 / 1001, -71291313701 / 206024212480, 1]], [8396996608 /
      3125, 123614527488 / 25025, 27861235622699850797 / 25753026560000]⟩
    Q := [[140960, -3700, -11605 / 8, -1788672, -3653632], [-3700, 9210, 829, 154880, -1669632],
      [-11605 / 8, 829, 9217 / 32, -4096, 78784], [-1788672, 154880, -4096, 359071744, -63569920],
      [-3653632, -1669632, 78784, -63569920, 3648520192]]
    eps := [1 / 134217728, 1 / 1073741824]
    sigma := [2097152, 1048576]
    sector := [13743895347200, 13743895347200]
    popov := [6758400, 5324800]
    filter := [3865470566400, 5153960755200]
    rate := ⟨[[1], [-520445565146 / 15212514316433, 1], [5039329355572 / 15212514316433,
      -44281487449494663528138841 / 171996944419875774729110629, 1], [-83376073605120 /
      15212514316433, 9295071902011721106493931520 / 171996944419875774729110629,
      -38076292314787071729664660708241143365632 / 399018309137154371723178026036547365047, 1],
      [-4427454869405696 / 15212514316433, 575949209227078166458662912 /
      171996944419875774729110629, 510828238514986801891113620632110239318016 /
      399018309137154371723178026036547365047, 20793183737064048663587165694145994424477316 /
      479946736306107967094235596969743595366912889, 1], [488308785038112 / 15212514316433,
      -10696365107947329537758587744 / 171996944419875774729110629,
      49949449680627008577112841334784450316128 / 399018309137154371723178026036547365047,
      -4689080565974156188213398416442648619363171338515 /
      7863447327639272932871956020752279066491500773376,
      -47444889290439913228384760493225600207381961195513049 /
      322851871775279103436174532245030584426312718188937216, 1], [-10636675424190464 /
      15212514316433, -1987701992219465206802675128 / 171996944419875774729110629,
      -46285454399134698791754248526870763478888 / 36274391739741306520288911457867942277,
      -3696233220102081540734693829101082895308346121323 /
      70771025948753456395847604186770511598423506960384,
      -241849276284042664748222446301783521684557235097648293 /
      242138903831459327577130899183772938319734538641702912,
      -1952899805313128617712988649825737681269651034989963918436596 /
      133555099521580813880722543758319549952823928068048945460422773, 1]], [15212514316433 / 2048,
      171996944419875774729110629 / 15577614660027392, 399018309137154371723178026036547365047 /
      176124871085952793322609284096, 579756244572188314794783573498024031014285369019465728 /
      399018309137154371723178026036547365047,
      528960506716617283069828353630258109524070757480754734694400 /
      159982245435369322364745198989914531788970963,
      3338877488039520347018063593957988748820598201701223636510569325 /
      4926328609852281241396706119461526251622203341506,
      91955526579245435080292347754774441092674491109247788120102584879613902082800 /
      3605987687082681974779508681474627848726246057837321527431414871]⟩ }

theorem ampCert_check : ampCert.check amp places = true := by decide +kernel

/-- Rails at `-3` V and `5` V behind 1 Ω: no current between them, then 1 A for each volt beyond. -/
noncomputable def rails (v : ℝ) : ℝ := max (v - 5) 0 + min (v + 3) 0

theorem rails_isClippingLaw : IsClippingLaw ((1 / 1000 : ℚ) : ℝ) rails where
  monotone _ _ h := add_le_add (max_le_max_right _ (by linarith)) (min_le_min_right _ (by linarith))
  continuous := by unfold rails; fun_prop
  exists_range := by
    refine ⟨-3, 5, fun v hv => ?_, fun v hv => ?_⟩
    · rw [rails, max_eq_left (by linarith), min_eq_right (by linarith)]
      push_cast
      linarith
    · rw [rails, max_eq_right (by linarith), min_eq_left (by linarith)]
      push_cast
      linarith

theorem rails_locallyLipschitz : LocallyLipschitz rails := by
  have h₁ : LipschitzWith 1 fun v : ℝ => v - 5 := LipschitzWith.of_dist_le_mul fun x y => by simp
  have h₂ : LipschitzWith 1 fun v : ℝ => v + 3 := LipschitzWith.of_dist_le_mul fun x y => by simp
  exact ((h₁.max_const 0).add (h₂.min_const 0)).locallyLipschitz

theorem rails_places (k : Fin places.length) :
    IsClippingLaw (places[k].conductance : ℝ) rails := by
  have h : places[k].conductance = 1 / 1000 := by revert k; decide +kernel
  exact h ▸ rails_isClippingLaw

/-- **Recovery from far beyond the rails**: from the charges of 100 V at every node there is a
trajectory, and it converges to the steady state of the input voltage `u`. -/
example (u : Fin 1 → ℝ) : ∃ φ₀, ∃ φ i,
    amp.IsClippedTrajectoryOn places (fun _ => rails) u φ i (Ici 0) ∧
      (amp.withClamps places).stored (φ 0) (i 0) =
        (amp.withClamps places).stored (fun _ => 100) 0 ∧ Tendsto φ atTop (𝓝 φ₀) := by
  obtain ⟨φ₀, i₀, -, h⟩ := SeveralClampsCert.exists_steady_of_check ampCert_check rails_places u
  obtain ⟨φ, i, hφ, hs⟩ := SeveralClampsCert.exists_trajectory_of_check ampCert_check rails_places
    (fun _ => rails_locallyLipschitz) u (fun _ => 100) 0
  exact ⟨φ₀, φ, i, hφ, hs, (h φ i hφ).1⟩

/-- Every trajectory is bounded, whatever the laws within their class. -/
example {g : Fin places.length → ℝ → ℝ} (hg : ∀ k, IsClippingLaw (places[k].conductance : ℝ) (g k))
    (u : Fin 1 → ℝ) (φ i) (h : amp.IsClippedTrajectoryOn places g u φ i (Ici 0)) :
    ∃ M, ∀ t ≥ 0, ‖φ t‖ ≤ M ∧ ‖i t‖ ≤ M :=
  SeveralClampsCert.exists_norm_le_of_check ampCert_check hg h

/-- Altered certificates are rejected: the conductance that is used is greater than the one that is
given, a factor or a filter rate is not positive, or one entry of a matrix is wrong. -/
example : ampCert.check amp [⟨2, 0, 1 / 2000⟩, ⟨4, 0, 1 / 1000⟩] = false ∧
    ({ ampCert with feedback := { ampCert.feedback with popov := [-1, 1] } }).check amp places =
      false ∧
    ({ ampCert with feedback := { ampCert.feedback with sigma := [0, 0] } }).check amp places =
      false ∧
    ({ ampCert with feedback := { ampCert.feedback with
      P := ampCert.feedback.P.set 0 [15, 0, 0] } }).check amp places = false ∧
    ({ ampCert with feedback := { ampCert.feedback with
      Q := ampCert.feedback.Q.set 1 [0, 0, 0, 0, 0] } }).check amp places = false := by
  decide +kernel

/-- The certificate is about these two places. At the node `in` of a source a clamp current cannot
change the voltage. -/
example : ampCert.check amp [⟨2, 0, 1 / 1000⟩, ⟨3, 0, 1 / 1000⟩] = false ∧
    ampCert.check amp [⟨2, 0, 1 / 1000⟩] = false ∧
    ampCert.check amp [⟨2, 0, 1 / 1000⟩, ⟨1, 0, 1 / 1000⟩] = false := by decide +kernel

end CslibFrontierTests.SeveralClamps

/-! ### Recovery from a stated set of starts

An invented unstable plant, `p' = p / 2 + v`, held at the set value by an amplifier whose output `v`
has supply rails at `± 1` V. It does not recover from every start, but from `|p| ≤ 2`, `|v| ≤ 1`,
from power-on, and after a step of the input from any value between `-1 / 2` and `1 / 2` to zero. -/

namespace CslibFrontierTests.ClampRegion

open Set Filter Topology Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text
open Cslib.ForMathlib (IsRailLaw)

def plantText : String := "An unstable plant held by an amplifier with supply rails
Vin in 0 dc 0 ac 1
G1 0 p p 0 500m
G2 0 p v 0 1
C1 p 0 1
G3 0 v in p 20
R1 v 0 100m
C2 v 0 1
.end
"

/-- The netlist of `plantText`: the nodes are `in`, `p`, `v`. -/
def plant : Netlist where
  nodes := 3
  inputs := 1
  branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨0, 2, .vccs (1 / 2) 2 0⟩, ⟨0, 2, .vccs 1 3 0⟩,
    ⟨2, 0, .capacitor 1⟩, ⟨0, 3, .vccs 20 1 2⟩, ⟨3, 0, .resistor (1 / 10)⟩, ⟨3, 0, .capacitor 1⟩]

example : parse plantText = .ok ⟨plant, [], ["in", "p", "v"].map String.toList,
    ["Vin", "G1", "G2", "C1", "G3", "R1", "C2"].map String.toList⟩ := by decide_parse

def output : List Clamp := [⟨3, 0, 0⟩]

/-- The rails, and at most 100 S beyond them. -/
def rails (_ : Fin output.length) : Rails := ⟨-1, 1, 100⟩

def cert : ClampRegionCert where
  dec := {
    k := 2
    r := 9
    T := [[(6, 1)], [(9, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(7, 1)],
      [(10, 1)], [(8, 1)]]
    Tᵢ := [[(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(0, 1)], [(8, 1)], [(10,
      1)], [(1, 1)], [(9, 1)]]
    U := [[(5, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(6, 1)], [(7, 1)], [(3, 1)], [(8, 1)], [(10, 1)],
      [(4, 1)], [(9, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(3, 1)], [(6, 1)], [(9, 1)], [(0, 1)], [(4, 1)], [(5, 1)], [(7, 1)],
      [(10, 1)], [(8, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, 1)], [(1, 1)]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(3, -20), (6, 1)], [(7, 1)],
      [(8, 1)]]
    UF := [[(0, -1)], [(1, -1), (4, 1), (5, 1)], [(2, -1), (6, 1), (7, -1), (8, -1)], [(3, -1)],
      [(4, -1)], [(5, -1)], [(6, -1)], [(7, -1)], [(8, -1 / 10)]]
    K := [[], [(0, -1 / 2), (1, -1)], [(0, 20), (1, 10)], [], [(0, -1 / 2)], [(1, -1)], [(0, 20)],
      [], [(1, -10)]]
    A := [[1 / 2, 1], [-20, -10]] }
  real := {
    W := [[], [], [(0, -20), (1, 1)], [(0, -1)], [], [], [(0, -20)], [(1, -1)], []]
    B := [[], [(0, 20), (1, -1)]] }
  region := {
    P := [[2547 / 20000, 259 / 80000], [259 / 80000, 10761 / 2560000]]
    H := [[3521 / 10000, 160509 / 160000]]
    energy := [0]
    sector := [7617 / 1000000]
    storage := ⟨[[1], [259 / 10188, 1]], [2547 / 20000, 26871619 / 6520320000]⟩
    rails := [⟨[[1], [3387811 / 5400944, 1]], [337559 / 50000000, 4952001099 / 864151040000]⟩]
    rate := ⟨[[1], [-8015 / 1376, 1], [5555543 / 21500000, -2775294413 / 63957984375, 1]], [43 /
      20000, 4093311 / 880640000, 87724469529943 / 2558319375000000000000]⟩ }
  rest := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  corners := [[0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0], [0, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The same region, for the starts from which the input steps. -/
def stepCert : ClampRegionCert :=
  { cert with
    corners := [[-1 / 2, -2 / 3, 1 / 3, 0, -1 / 3, 1 / 3, 0, 10 / 3, 10 / 3, 0, 0],
      [1 / 2, 2 / 3, -1 / 3, 0, 1 / 3, -1 / 3, 0, -10 / 3, -10 / 3, 0, 0]] }

/-- Branch by branch: `C1` holds at most 2 C, `C2` at most 1 C, the others store nothing. -/
def ranges : List SignalRange :=
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩]

theorem cert_check : cert.check plant output rails [0] = true ∧
    cert.checkRanges plant output ranges = true ∧ stepCert.check plant output rails [0] = true ∧
    stepCert.checkRests plant output rails [⟨-1 / 2, 1 / 2⟩] = true ∧
    { cert with corners := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] }.checkRanges plant output
      (List.replicate 8 ⟨0, 0⟩) = true := by decide +kernel

/-- The law of the rails is one of the laws that the certificate covers. -/
theorem isRailLaw_current (k : Fin output.length) :
    IsRailLaw (1 / (rails k).conductance : ℚ) (rails k).lo (rails k).hi (rails k).current where
  continuous := (rails k).lipschitzWith_current.continuous
  eq_zero v hv := by
    norm_num [rails] at hv
    simp [Rails.current, rails, max_eq_right (by linarith : v - 1 ≤ 0),
      min_eq_right (by linarith : 0 ≤ v + 1)]
  nonneg v hv := by
    norm_num [rails] at hv
    simp [Rails.current, rails, max_eq_left (by linarith : 0 ≤ v - 1),
      min_eq_right (by linarith : 0 ≤ v + 1)]
    linarith
  mul_le v hv := by
    norm_num [rails] at hv
    simp [Rails.current, rails, max_eq_left (by linarith : 0 ≤ v - 1),
      min_eq_right (by linarith : 0 ≤ v + 1)]
  nonpos v hv := by
    norm_num [rails] at hv
    simp [Rails.current, rails, max_eq_right (by linarith : v - 1 ≤ 0),
      min_eq_left (by linarith : v + 1 ≤ 0)]
    linarith
  le_mul v hv := by
    norm_num [rails] at hv
    simp [Rails.current, rails, max_eq_right (by linarith : v - 1 ≤ 0),
      min_eq_left (by linarith : v + 1 ≤ 0)]

/-- The energy counts beyond the rail only: at the output 2 V, which is 1 V beyond, the factor `1`
adds `1 * 100 * 1 ^ 2`, and at 1 V nothing. -/
example : let cert' := { cert with region := { cert.region with energy := [1] } }
    let x := cert.offset [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
    let y := cert.offset [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    cert'.level plant output rails x = cert.level plant output rails x + 100 ∧
      cert'.level plant output rails y = cert.level plant output rails y := by decide +kernel

/-- From every start in the ranges, and so from power-on: `C1` between -2 V and 2 V. -/
example {φ₀ : Fin plant.nodes → ℝ} {i₀ : Fin (plant.withClamps output).branches.length → ℝ}
    (hs : ∀ b : Fin (plant.withClamps output).branches.length,
      (plant.withClamps output).stored φ₀ i₀ b ∈ (ranges.getD b default).toSet) :=
  cert.recovers_of_ranges cert_check.1 cert_check.2.1 isRailLaw_current hs

/-- After a step of the input to zero from any value between `-1 / 2` and `1 / 2`. -/
example {w : Fin plant.inputs → ℝ} (hw : plant.InputsWithin [⟨-1 / 2, 1 / 2⟩] w) :=
  stepCert.recovers_of_rests cert_check.2.2.1 cert_check.2.2.2.1 isRailLaw_current hw

/-- Rejected: a start that is too far, a missing corner, a wrong steady state, rails that are too
close, and corners that are not steady states for the ends of the input range. -/
example :
    { cert with corners := [[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0]] }.check plant output rails [0] =
      false ∧
    { cert with corners := cert.corners.tail }.checkRanges plant output ranges = false ∧
    cert.check plant output rails [1] = false ∧
    cert.check plant output (fun _ => ⟨-1 / 2, 1 / 2, 100⟩) [0] = false ∧
    stepCert.checkRests plant output rails [⟨-1, 1⟩] = false := by decide +kernel

end CslibFrontierTests.ClampRegion
