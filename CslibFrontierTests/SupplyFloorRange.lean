/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of supplies with varying sources and component tolerances)

import CslibFrontier.Languages.Electrical.SupplyFloorRangeExistence
import CslibFrontier.Tactic.DecideParse

/-! # Tests for supplies with real capacitors, varying sources and component tolerances

The circuits and their values are invented. Each certificate, the output of an untrusted generator,
is checked by the kernel (`decide +kernel`).

* **All three at once** (`esrText`): a converter of 10 W behind a cable, whose capacitor has a
  series resistance. The source varies between 11 V and 13 V, and all components are within 10 %.
  The bus stays above 9 V, while its voltage is continuous.
* **A varying source** (`cable`): the same with an ideal capacitor and exact components. The
  load may jump, and there is a trajectory with the converter at full power.
* **Rejections**: jumps with a series resistance, a greater power, a wider range of the source, a
  greater tolerance, empty ranges, and altered certificates.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SupplyFloorRange

open Set Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-- A load of 10 W, for a floor of 9 V. -/
def load : SupplyLoad := ⟨9, 0, 0, 10⟩

/-! ### Series resistance, a varying source and tolerances -/

/-- A source behind a cable, with a capacitor that has a series resistance. The source is an input
port, so that its whole voltage is the signal. -/
def esrText : String := "Converter behind a cable
Vs in 0 dc 0 ac 1
Rc in m 0.2
Lc m bus 2u
Resr bus e 20m
Cin e 0 100u
.end
"

/-- The netlist of `esrText`: the nodes are `in`, `m`, `bus`, `e`. -/
def esr : ParsedNetlist where
  netlist := { nodes := 4, inputs := 1, branches := [⟨1, 0, .voltageSource 0 (some 0)⟩,
    ⟨1, 2, .resistor (1 / 5)⟩, ⟨2, 3, .inductor (1 / 500000)⟩, ⟨3, 4, .resistor (1 / 50)⟩,
    ⟨4, 0, .capacitor (1 / 10000)⟩] }
  probes := []
  nodeNames := ["in", "m", "bus", "e"].map String.toList
  branchNames := ["Vs", "Rc", "Lc", "Resr", "Cin"].map String.toList

example : parse esrText = .ok esr := by decide_parse

/-- A relative tolerance `t` for each of the four components. -/
def tolerance (t : ℚ) : ToleranceDecl :=
  [("Rc", 1 / 5), ("Lc", 1 / 500000), ("Resr", 1 / 50), ("Cin", 1 / 10000)].map fun e =>
    ⟨[(e.1.toList, e.2)], 1 - t, 1 + t⟩

/-- For 10 W and a floor of 9 V, a source between 11 V and 13 V, and 10 % for all components. -/
def esrCert : Text.SupplyBoxCert where
  centre := [1, 1, 1, 1]
  dec := {
    k := 2
    r := 8
    T := [[(8, 1)], [(6, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(2,
        1)], [(9, 1)]]
    Tᵢ := [[(2, 1)], [(3, 1)], [(8, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(1, 1)], [(7, 1)], [(0,
        1)], [(9, 1)]]
    U := [[(5, 1)], [(6, 1)], [(7, 1)], [(0, 1)], [(2, 1)], [(3, 1)], [(1, 1)], [(8, 1)], [(4,
        1)], [(9, 1)]]
    Uᵢ := [[(3, 1)], [(6, 1)], [(4, 1)], [(5, 1)], [(8, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(7,
        1)], [(9, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, 1 / 10000)], [(1, 1 / 500000)]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(1, -1 / 5), (3, -1), (4, 1)], [(5, 1)], [(6,
        1)], [(7, 1)]]
    UF := [[(0, -1), (1, -1)], [(1, 1)], [(2, -1), (6, 1)], [(3, -1)], [(4, -1)], [(5, 1), (6, -1
        / 50)], [(6, -1), (7, -1)], [(7, -1)]]
    K := [[(1, 1)], [(1, -1)], [(1, -1)], [], [(1, 1 / 5)], [(0, -1), (1, -1 / 50)], [(1, -1)],
        []]
    A := [[0, 10000], [-500000, -110000]] }
  real := ⟨[[], [], [(1, 1)], [(0, -1)], [(0, -1), (2, -1)], [(1, 1 / 50), (4, 1)], [(1, 1)], [(1,
      -1)]], [[(1, -10000), (5, 10000)], [(0, 500000), (1, 10000), (2, 500000), (3, 500000), (4,
      500000)]]⟩
  rest := [12, 107 / 9, 107 / 9, 107 / 9, -5 / 9, 5 / 9, 5 / 9, 0, 0, 5 / 9]
  ellipsoid := {
    P := [[313 / 1024, 67 / 4096], [67 / 4096, 61 / 8192]]
    rate := 11776
    decayMult := [10048, 4072, 119808, 142336, 4636672, 4544]
    decay := ⟨[[1], [458715587 / 1990437650, 1], [-67202609 / 79617506, -14726646972991676250 /
        3452781792776608081, 1], [1869484891 / 3980875300, -7083420003394736987 /
        6905563585553216162, 4565400281296342160510177 / 42210310042838693455970850, 1],
        [-67202609 / 79617506, -14726646972991676250 / 3452781792776608081,
        -13542067340071641949321571 / 4221031004283869345597085, 587176217938760269168720108748800
        / 1651010331372042082856557115380349, 1], [-67202609 / 79617506, -14726646972991676250 /
        3452781792776608081, -13542067340071641949321571 / 4221031004283869345597085,
        587176217938760269168720108748800 / 1651010331372042082856557115380349,
        -467540791466153256013561511415779291 / 1249509953160770510157257888579783669, 1],
        [-67202609 / 79617506, -14726646972991676250 / 3452781792776608081,
        -13542067340071641949321571 / 4221031004283869345597085, 587176217938760269168720108748800
        / 1651010331372042082856557115380349, -467540791466153256013561511415779291 /
        1249509953160770510157257888579783669, -5415524987552453164405082986728971527653 /
        11952663361382256926780801664530021471447, 1], [-19366875 / 39808753, 7079103977550640625
        / 6905563585553216162, -13056412116969463988500 / 93800688984085985457713,
        556437536830057282726052756671875 / 1651010331372042082856557115380349,
        -455288553621362634692465752318856875 / 22491179156893869182830641994436106042,
        -585956368510693710849203423234368798125 / 23905326722764513853561603329060042942894,
        -2938237201406436717461734337286337046875 / 3811521293655532451729186775069746811554194,
        1], [0, -419707822989312000 / 3452781792776608081, -4461024699834941308928 /
        93800688984085985457713, -8119364873340452128901114757120 /
        1651010331372042082856557115380349, -60948560812637790715172640617332736 /
        11245589578446934591415320997218053021, -78440797765864836650427188474507231232 /
        11952663361382256926780801664530021471447, -2753351234710912195557924039888006348800 /
        13340324527794363581052153712744113840439679,
        -227750306686062075989685638809867921408000000 /
        72615695196561404410714860968473899318324952879, 1]], [39808753 / 6336,
        3452781792776608081 / 7882133094000000, 4221031004283869345597085 / 883912138950811668736,
        1651010331372042082856557115380349 / 270145984274167638118213440000,
        1439435466041207627701161087643910786688 / 8255051656860210414282785576901745,
        24479054564110862186047081808957483973523456 / 123701485362916280505568530969398583231,
        109283938531691426455979243214799780580881850368 /
        11952663361382256926780801664530021471447,
        1161851123144982470571437775495582389093199246064 /
        188670304035948856360594745365952467171932603,
        5183818929843527759989837462084527944775480617281744 /
        5881871310921473757267903738446385844784321183199]⟩
    gain := 217 / 256
    outputMult := [239 / 2048, 421 / 2048, 107 / 32, 429 / 256, 325, 233 / 2048]
    output := ⟨[[1], [3881 / 88700, 1], [52 / 887, 536524560 / 411397781, 1], [26 / 22175,
        2255974112 / 2056988905, -382336482476 / 9993512761975, 1], [52 / 887, 536524560 /
        411397781, -91879837816 / 399740510479, -571115120698525 / 25611484587193181, 1], [52 /
        887, 536524560 / 411397781, -91879837816 / 399740510479, -571115120698525 /
        25611484587193181, -353039835877558973 / 43493821777397166899, 1], [52 / 887, 536524560 /
        411397781, -91879837816 / 399740510479, -571115120698525 / 25611484587193181,
        -353039835877558973 / 43493821777397166899, -17434736510260989282 /
        1069910807924668183193, 1], [0, -206671000 / 411397781, 6313647600 / 399740510479,
        1262223593848125 / 102445938348772724, 99564968282747175 / 173975287109588667596,
        2458488832212449475 / 2139821615849336366386, 273165425801383275 /
        45645653418894673374172, 1], [1302 / 887, -1944219112 / 411397781, -226388709664 /
        1998702552395, 5691476430030085 / 461006722569477258, -3106969284369640001 /
        782888791993149004182, -25572747186734729239 / 3209732423774004549579,
        -2156024950562387257797329 / 1602162435003203035433437200, -104587206077845580557600 /
        2246855296039945204135889, 1]], [887 / 1536, 411397781 / 89920512000, 399740510479 /
        2106356638720, 25611484587193181 / 63958481676640000, 43493821777397166899 /
        6556540054321454336, 13908840503020686381509 / 4175406890630128022304,
        11126128020855576634954425 / 17118572926794690931088, 523517283977307232563662137 /
        2313686880496933203990030336, 861672857816104607791795370236649 /
        726816346131475138546203991142400]⟩ }

theorem esr_check : esrCert.check (tolerance (1 / 10)) esr 3 0 load [⟨11, 13⟩] false = true := by
  decide +kernel

/-- **The bus of every instance stays above 9 V**, whatever the source does between 11 V and 13 V.
-/
theorem esr_holdsUp {θ : List ℚ} (hθ : (tolerance (1 / 10)).Admits θ) :
    ((tolerance (1 / 10)).substitute θ esr).netlist.HoldsUpWithin 3 0 load [⟨11, 13⟩] false :=
  SupplyBoxCert.holdsUpWithin_of_check esr_check hθ

/-- **The claim is not vacuous**, although the load current changes the voltage at once: for every
instance, with the source at 12 V, there is a rest state without a load, and from it a trajectory
with the converter at 10 W, a continuous current, and the bus above 9 V. -/
example {θ : List ℚ} (hθ : (tolerance (1 / 10)).Admits θ) :
    let c := ((tolerance (1 / 10)).substitute θ esr).netlist
    ∃ w φ i, Continuous w ∧ c.IsLoadedTrajectoryOn 3 0 (fun _ => 12) w φ i (Ici 0) ∧
      ∀ t ≥ 0, w t = (0 : ℚ) + (10 : ℚ) / (potential (φ t) 3 - potential (φ t) 0) ∧
        (9 : ℚ) < potential (φ t) 3 - potential (φ t) 0 := by
  intro c
  have hu : c.InputsWithin [⟨11, 13⟩] fun _ => 12 := fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    constructor <;> norm_num
  have h := esr_check
  simp only [SupplyBoxCert.check, Bool.and_eq_true] at h
  obtain ⟨hv, hmem⟩ := ToleranceDecl.variesTo_substitute (P := esr) esrCert.centre hθ
  obtain ⟨φ₁, i₁, h₁⟩ := SupplyRangeCert.exists_rest h.2 hv hmem (fun _ => 12) 0
  obtain ⟨w, φ, i, hc, hφ, -, hw⟩ := SupplyRangeCert.exists_constantPower h.2 hv hmem hu
    ⟨0, by constructor <;> norm_num [load, SupplyLoad.peak], φ₁, i₁, h₁, rfl⟩
  exact ⟨w, φ, i, hc, hφ, fun t ht => (hw t ht).symm⟩

/-- Jumps of the load, a greater power, a wider range of the source, a greater tolerance, another
node, and altered certificates are rejected. -/
example : esrCert.check (tolerance (1 / 10)) esr 3 0 load [⟨11, 13⟩] true = false ∧
    esrCert.check (tolerance (1 / 10)) esr 3 0 { load with maxPower := 11 } [⟨11, 13⟩] false =
      false ∧
    esrCert.check (tolerance (1 / 10)) esr 3 0 load [⟨11, 14⟩] false = false ∧
    esrCert.check (tolerance (1 / 5)) esr 3 0 load [⟨11, 13⟩] false = false ∧
    esrCert.check (tolerance (1 / 10)) esr 4 0 load [⟨11, 13⟩] false = false := by decide +kernel
example : { esrCert with ellipsoid.rate := 0 }.check (tolerance (1 / 10)) esr 3 0 load [⟨11, 13⟩]
      false = false ∧
    { esrCert with ellipsoid.decayMult := [] }.check (tolerance (1 / 10)) esr 3 0 load
      [⟨11, 13⟩] false = false ∧
    { esrCert with rest := [] }.check (tolerance (1 / 10)) esr 3 0 load [⟨11, 13⟩] false =
      false := by decide +kernel

/-- Limits in the wrong order are rejected, for the source, for a tolerance and for the values of a
branch. Nothing is within such limits, so the claim would be empty. -/
example : esrCert.check (tolerance (1 / 10)) esr 3 0 load [⟨13, 11⟩] false = false ∧
    esrCert.check (tolerance (-1 / 10)) esr 3 0 load [⟨11, 13⟩] false = false ∧
    esrCert.toSupplyRangeCert.check esr.netlist (((tolerance (1 / 10)).valueRanges esr).map fun r =>
      { r with lo := r.hi, hi := r.lo }) 3 0 load [⟨11, 13⟩] false = false := by decide +kernel

/-- Two ranges for the same branch are rejected, for every certificate. No resistance is in both. -/
example (cert : SupplyRangeCert) :
    cert.check esr.netlist [⟨1, 9 / 50, 11 / 50⟩, ⟨1, 100, 100⟩] 3 0 load [⟨11, 13⟩] false =
      false := by
  simp [SupplyRangeCert.check]

/-! ### A varying source -/

/-- The netlist of a cable with an ideal capacitor: the nodes are `in`, `m`, `bus`. -/
def cable : ParsedNetlist where
  netlist := { nodes := 3, inputs := 1, branches := [⟨1, 0, .voltageSource 0 (some 0)⟩,
    ⟨1, 2, .resistor (1 / 5)⟩, ⟨2, 3, .inductor (1 / 500000)⟩, ⟨3, 0, .capacitor (1 / 10000)⟩] }
  probes := []
  nodeNames := ["in", "m", "bus"].map String.toList
  branchNames := ["Vs", "Rc", "Lc", "Cin"].map String.toList

/-- For 10 W and a floor of 9 V, and a source between 11 V and 13 V. -/
def cableCert : Text.SupplyBoxCert where
  centre := []
  dec := {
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
    A := [[0, 10000], [-500000, -100000]] }
  real := ⟨[[], [], [(1, 1)], [(0, -1)], [(0, -1)], [(1, -1)]], [[(1, -10000)], [(0, 500000)]]⟩
  rest := [12, 107 / 9, 107 / 9, -5 / 9, 5 / 9, 5 / 9, 0, 5 / 9]
  ellipsoid := {
    P := [[49 / 128, 101 / 4096], [101 / 4096, 161 / 16384]]
    rate := 14976
    decayMult := [12064, 6816]
    decay := ⟨[[1], [1439981 / 6754408, 1], [-1578125 / 1688602, -7901677562500 / 1999727481671,
        1], [245000 / 844301, -1969618750000 / 1999727481671, 169858261142578125 /
        457811107110879832, 1], [0, 0, 0, 0, 1]], [844301 / 64, 1999727481671 / 3458256896,
        57226388388859979 / 15997819853368, 336004494313416081809361 / 29299910855096309248, 43648
        / 27]⟩
    gain := 207 / 256
    outputMult := [455 / 8192, 23 / 128]
    output := ⟨[[1], [101 / 1568, 1], [0, 0, 1], [0, 0, 0, 1], [207 / 196, -18584 / 5879, 0, 0,
        1]], [49 / 64, 52911 / 3211264, 455 / 4096, 23 / 64, 2791681679 / 1950511104]⟩ }

theorem cable_check : cableCert.toSupplyRangeCert.check cable.netlist [] 3 0 load [⟨11, 13⟩] true =
    true := by decide +kernel

private theorem cable_variesTo : cable.netlist.VariesTo [] 0 cable.netlist :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

/-- **The bus stays above 9 V**, also for a load that jumps. -/
theorem cable_holdsUp : cable.netlist.HoldsUpWithin 3 0 load [⟨11, 13⟩] true :=
  SupplyRangeCert.holdsUpWithin_of_check cable_check cable_variesTo (by simp)

/-- **The claim is not vacuous**: with the source at 12 V there is a rest state without a load, and
from it a trajectory with the converter at 10 W. -/
example : ∃ w φ i, cable.netlist.IsLoadedTrajectoryOn 3 0 (fun _ => 12) w φ i (Ici 0) ∧
    ∀ t ≥ 0, w t = (0 : ℚ) + (10 : ℚ) / (potential (φ t) 3 - potential (φ t) 0) := by
  have hu : cable.netlist.InputsWithin [⟨11, 13⟩] fun _ => 12 := fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    constructor <;> norm_num
  obtain ⟨φ₁, i₁, h₁⟩ := SupplyRangeCert.exists_rest cable_check cable_variesTo (by simp)
    (fun _ => 12) 0
  obtain ⟨w, φ, i, -, hφ, -, hw⟩ := SupplyRangeCert.exists_constantPower cable_check cable_variesTo
    (by simp) hu ⟨0, by constructor <;> norm_num [load, SupplyLoad.peak], φ₁, i₁, h₁, rfl⟩
  exact ⟨w, φ, i, hφ, fun t ht => (hw t ht).2⟩

/-- For inputs at zero and exact components this is `Netlist.HoldsUp`. -/
example {c : Netlist} {p q : ℕ} {L : SupplyLoad} (h : c.HoldsUp p q L 0) :
    c.HoldsUpWithin p q L [] true := h.holdsUpWithin

end CslibFrontierTests.SupplyFloorRange
