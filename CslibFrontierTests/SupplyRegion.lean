/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of supplies with slow side branches)

import CslibFrontier.Languages.Electrical.NetlistText
import CslibFrontier.Languages.Electrical.SupplyRegion
import CslibFrontier.Tactic.DecideParse

/-! # Tests for supplies with slow side branches

The circuits and their values are invented. Each is read from netlist text, and its certificate, the
output of an untrusted generator, is checked by the kernel (`decide +kernel`).

* **A bulk capacitor** (`bulkText`): 12 V behind 0.2 Ω and 2 µH, with 100 µF at the bus and 4700 µF
  behind a series resistance of 0.5 Ω beside it. The bulk capacitor settles about 200 times more
  slowly than the rest. Two quadratic forms show that the bus stays above 9 V under 100 W. The
  best single ellipsoid found reaches only 35 W, and the limit at rest is 135 W.
* **Rejections**: a greater power, a higher floor, a coupling that is left out, a rate and a weight.
* **Parallel capacitors** (`parallelText`) at the load are accepted as drawn, by the certificate
  with one ellipsoid. -/

set_option linter.privateModule false

namespace CslibFrontierTests.SupplyRegion

open Cslib.LinearAlgebra Cslib.Electrical Cslib.Electrical.Text

/-! ### A bulk capacitor behind its series resistance -/

/-- A source behind a cable, the capacitor of a converter, and a bulk capacitor. -/
def bulkText : String := "Bulk capacitor
Vs in 0 12
Rc in m 0.2
Lc m bus 2u
Cin bus 0 100u
Rb bus x 500m
Cb x 0 4700u
.end
"

/-- The netlist of `bulkText`: the nodes are `in`, `m`, `bus`, `x`. -/
def bulk : Netlist where
  nodes := 4
  inputs := 0
  branches := [⟨1, 0, .voltageSource 12 none⟩, ⟨1, 2, .resistor (1 / 5)⟩,
    ⟨2, 3, .inductor (1 / 500000)⟩, ⟨3, 0, .capacitor (1 / 10000)⟩, ⟨3, 4, .resistor (1 / 2)⟩,
    ⟨4, 0, .capacitor (47 / 10000)⟩]

example : parse bulkText = .ok ⟨bulk, [], ["in", "m", "bus", "x"].map String.toList,
    ["Vs", "Rc", "Lc", "Cin", "Rb", "Cb"].map String.toList⟩ := by decide_parse

/-- The decoupling of `bulk` with its load. -/
def bulkDec : SparseDecouplingCert where
  k := 3
  r := 8
  T := [[(7, 1)], [(6, 1)], [(9, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)],
      [(10, 1)], [(8, 1)]]
  Tᵢ := [[(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(1, 1)], [(0, 1)], [(10, 1)],
      [(2, 1)], [(9, 1)]]
  U := [[(7, 1)], [(8, 1)], [(0, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(1, 1)], [(5, 1)], [(10, 1)],
      [(6, 1)], [(9, 1)]]
  Uᵢ := [[(2, 1)], [(6, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(9, 1)], [(0, 1)], [(1, 1)],
      [(10, 1)], [(8, 1)]]
  LE := [[(0, 1)], [(1, 1)], [(2, 1)]]
  UE := [[(0, 1 / 10000)], [(1, 1 / 500000)], [(2, 47 / 10000)]]
  LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(1, -1 / 5), (4, -1), (5, 1)], [(6, 1)],
      [(7, 1)]]
  UF := [[(0, -1), (1, -1)], [(1, 1)], [(2, -1), (6, -1), (7, -1)], [(3, -1), (7, 1)], [(4, -1)],
      [(5, -1)], [(6, -1)], [(7, -1 / 2)]]
  K := [[(1, 1)], [(1, -1)], [(0, 2), (1, -1), (2, -2)], [(0, -2), (2, 2)], [], [(1, 1 / 5)], [],
      [(0, -2), (2, 2)]]
  A := [[-20000, 10000, 20000], [-500000, -100000, 0], [20000 / 47, 0, -20000 / 47]]

/-- For a floor of 9 V and 100 W: a form for the fast states and one for the bulk capacitor. -/
def bulkCert : SupplyRegionCert where
  dec := bulkDec
  real := ⟨[[], [], [(0, 1)], [], [], [], [(0, -1)], []], [[(0, -10000)], [], []]⟩
  rest := [12, 98 / 9, 98 / 9, 98 / 9, -50 / 9, 50 / 9, 50 / 9, 0, 0, 0, 50 / 9]
  forms :=
    [{ P := [[697 / 512, 5891 / 32768, -539 / 4096], [5891 / 32768, 12057 / 262144, 955 / 65536],
          [-539 / 4096, 955 / 65536, 15 / 256]],
        rate := 33370,
        gain := 20380,
        coupling := [0, 1600],
        weight := 1867 / 2500,
        lmi := ⟨[[1], [729714913 / 5524675944, 1], [-266849453 / 2762337972, 18290857352354576 /
          12873210525898123, 1], [3275900000 / 6215260437, -6176802275000000 /
          115858894733083107, -448124101584389000000 / 290540473155748187110359, 1]],
          [3452922465 / 24064, 64366052629490615 / 2127132830662656,
          161411373975415659505755 / 105457340628157423616, 37556896904229380255027482085
          / 41837828134427738943891696]⟩ },
      { P := [[0, 0, 3 / 1024], [0, 0, 19 / 65536], [3 / 1024, 19 / 65536, 3911 / 8192]],
        rate := 744 / 5,
        gain := 9089 / 100,
        coupling := [36 / 5, 0],
        weight := 2521 / 10000,
        lmi := ⟨[[1], [76553 / 531264, 1], [-540979 / 8234592, 53041017718 / 157016955209, 1], [0,
          0, 97350512229580000000 / 88390643854297099689, 1]], [257331 / 15040,
          157016955209 / 511373475840, 29463547951432366563 / 199373849046179840,
          33426195995138548469963 / 13258596578144564953350]⟩ }]
  margin := ⟨[[1], [5891 / 44608, 1], [-29375 / 306188, 87103872264 / 60725950517, 1], [-1280000 /
    1301299, 482590720000 / 60725950517, -141959026226176000 / 59978359136956367, 1]], [1301299 /
    1280000, 60725950517 / 3654287360000, 59978359136956367 / 497466986635264000,
    7794719940946624919621 / 9070347317204500512309]⟩

theorem bulk_check : bulkCert.check bulk 3 0 ⟨9, 0, 0, 100⟩ [] = true := by decide +kernel

/-- **The bus stays above 9 V** under every load of up to 100 W, from every start at rest. -/
theorem bulk_holdsUp : bulk.HoldsUp 3 0 ⟨9, 0, 0, 100⟩ fun j => ([].getD j 0 : ℚ) :=
  SupplyRegionCert.holdsUp_of_check bulk_check

/-- **The claim is not vacuous**: from the rest state without a load there is a trajectory on which
the load draws 100 W at all times. -/
example : ∃ w φ i, bulk.IsLoadedTrajectoryOn 3 0 (fun j => ([].getD j 0 : ℚ)) w φ i (Set.Ici 0) ∧
    ∀ t ≥ 0, w t = (0 : ℚ) + (100 : ℚ) / (potential (φ t) 3 - potential (φ t) 0) := by
  obtain ⟨φ₁, i₁, h₁⟩ := SupplyRegionCert.exists_rest bulk_check 0
  obtain ⟨w, φ, i, -, hφ, -, hw⟩ := SupplyRegionCert.exists_constantPower bulk_check
    ⟨0, by constructor <;> norm_num [SupplyLoad.peak], φ₁, i₁, h₁, rfl⟩
  exact ⟨w, φ, i, hφ, fun t ht => (hw t ht).2⟩

/-- The statement is about this power and this floor. -/
example : bulkCert.check bulk 3 0 ⟨9, 0, 0, 101⟩ [] = false ∧
    bulkCert.check bulk 3 0 ⟨10, 0, 0, 100⟩ [] = false := by decide +kernel

/-- `bulkCert` with its first form altered. -/
def altered (f : SupplyForm → SupplyForm) : SupplyRegionCert :=
  { bulkCert with forms := bulkCert.forms.modifyHead f }

/-- Altered certificates: the coupling, the rate and the weight of the first form, and a form
that is left out. -/
example :
    (altered fun f => { f with coupling := [0, 0] }).check bulk 3 0 ⟨9, 0, 0, 100⟩ [] = false ∧
    (altered fun f => { f with rate := 50000 }).check bulk 3 0 ⟨9, 0, 0, 100⟩ [] = false ∧
    (altered fun f => { f with weight := 1 }).check bulk 3 0 ⟨9, 0, 0, 100⟩ [] = false ∧
    { bulkCert with forms := bulkCert.forms.take 1 }.check bulk 3 0 ⟨9, 0, 0, 100⟩ [] = false := by
  decide +kernel

/-! ### Parallel capacitors -/

/-- A source behind a cable, with two capacitors in parallel at its end. -/
def parallelText : String := "Parallel capacitors
Vs in 0 12
Rc in m 0.2
Lc m bus 2u
Cin bus 0 100u
Cc bus 0 1u
.end
"

/-- The netlist of `parallelText`: the nodes are `in`, `m`, `bus`. -/
def parallel : Netlist where
  nodes := 3
  inputs := 0
  branches := [⟨1, 0, .voltageSource 12 none⟩, ⟨1, 2, .resistor (1 / 5)⟩,
    ⟨2, 3, .inductor (1 / 500000)⟩, ⟨3, 0, .capacitor (1 / 10000)⟩,
    ⟨3, 0, .capacitor (1 / 1000000)⟩]

example : parse parallelText = .ok ⟨parallel, [], ["in", "m", "bus"].map String.toList,
    ["Vs", "Rc", "Lc", "Cin", "Cc"].map String.toList⟩ := by decide_parse

/-- The decoupling of `parallel` with its load. A row combines the currents of the capacitors. -/
def parallelDec : SparseDecouplingCert where
  k := 2
  r := 7
  T := [[(6, 1)], [(5, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(4, 1)], [(8, 1)], [(2, 1)], [(6, -1 /
      100), (7, 1)]]
  Tᵢ := [[(2, 1)], [(3, 1)], [(7, 1)], [(4, 1)], [(5, 1)], [(1, 1)], [(0, 1)], [(0, 1 / 100), (8,
      1)], [(6, 1)]]
  U := [[(4, 1)], [(5, 1)], [(0, 1)], [(2, 1)], [(3, 1)], [(1, 1)], [(7, 1)], [(8, 1)], [(6, 1)]]
  Uᵢ := [[(2, 1)], [(5, 1)], [(3, 1)], [(4, 1)], [(0, 1)], [(1, 1)], [(8, 1)], [(6, 1)], [(7, 1)]]
  LE := [[(0, 1)], [(1, 1)]]
  UE := [[(0, 1 / 10000)], [(1, 1 / 500000)]]
  LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(1, -1 / 5), (2, -1), (3, 1)], [(4, 1)], [(4, 1), (5, 1)],
      [(5, 1 / 100), (6, 1)]]
  UF := [[(0, -1), (1, -1)], [(1, 1)], [(2, -1)], [(3, -1)], [(4, -1)], [(5, -1), (6, -1)], [(6, 101
      / 100)]]
  K := [[(1, 1)], [(1, -1)], [], [(1, 1 / 5)], [], [(1, -100 / 101)], [(1, -1 / 101)]]
  A := [[0, 1000000 / 101], [-500000, -100000]]

/-- For a floor of 9 V and 10 W. -/
def parallelCert : SupplyFloorCert where
  dec := parallelDec
  real := ⟨[[], [], [], [], [(0, -1)], [(0, 100 / 101)], [(0, 1 / 101)]], [[(0, -1000000 / 101)],
    []]⟩
  rate := 13700
  rest := [12, 107 / 9, 107 / 9, -5 / 9, 5 / 9, 5 / 9, 0, 0, 5 / 9]
  P := [[21 / 4, 3 / 4], [3 / 4, 11 / 64]]
  margin := ⟨[[1], [1 / 7, 1], [-4 / 21, 64 / 29, 1]], [21 / 4, 29 / 448, 18416 / 2349]⟩
  lmi := ⟨[[1], [714331 / 4897692, 1], [175000 / 3673269, -5131250000 / 113964575817, 1]], [606150,
    949704798475 / 494666892, 2965395002385800 / 113964575817]⟩

/-- **Parallel capacitors are no obstacle.** -/
theorem parallel_holdsUp : parallel.HoldsUp 3 0 ⟨9, 0, 0, 10⟩ fun j => ([].getD j 0 : ℚ) :=
  SupplyFloorCert.holdsUp_of_check (cert := parallelCert) (by decide +kernel)

end CslibFrontierTests.SupplyRegion
