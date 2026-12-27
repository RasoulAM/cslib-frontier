/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.InvariantEllipsoidCertificate
public import CslibFrontier.Languages.Electrical.NetlistValueGains
public import CslibFrontier.Languages.Electrical.SupplyFloor

/-!
# A loaded circuit with uncertain sources and components as a linear loop

A circuit with a load, as in `CslibFrontier.Languages.Electrical.SupplyFloor`, whose sources vary
within ranges and whose resistors, capacitors and inductors have unknown values in ranges, is
reduced to one linear system with bounded inputs (`SupplyRangeCert.loop`), a
`Cslib.LinearAlgebra.SectorLoop`:

* the reduction uses the values in the netlist, and is checked once;
* the inputs are the ports (the varying sources and the load current), as distances from the middle
  of their ranges, and one input per varying component, a constant gain times a branch current or a
  branch voltage (`Netlist.isSolutionOn_gainSystem_iff`);
* the output is the distance of the voltage at the load from the floor.

`SupplyRangeCert.exists_coordinates` is the exact correspondence between the solutions of the
circuit and those of the loop, for all component values in the ranges. `SupplyRangeCert.check`
checks the reduction and an ellipsoid for the loop. What an accepted certificate proves about the
circuit is in `CslibFrontier.Languages.Electrical.SupplyFloorRange` and
`CslibFrontier.Languages.Electrical.SupplyFloorRangeExistence`.

## Main definitions

* `Cslib.Electrical.SignalRange`: the range of an input signal.
* `Cslib.Electrical.SupplyRangeCert`, `Cslib.Electrical.SupplyRangeCert.loop`,
  `Cslib.Electrical.SupplyRangeCert.check`: the certificate.

## Main results

* `Cslib.Electrical.SupplyRangeCert.exists_coordinates`: the solutions of the circuit are those of
  the loop.
* `Cslib.Electrical.SupplyRangeCert.exists_loopInput`: the inputs of the loop are an affine function
  of the state and the ports, and there is a rest state.
* `Cslib.Electrical.SupplyRangeCert.transport_of_check`: the same for each circuit `c₁` that differs
  from `c` in the varying values.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.LinearAlgebra.SectorLoop (affine affineRow affine_affineRow)

namespace Cslib.Electrical

/-- The range of an input signal. -/
structure SignalRange where
  /-- The least value. -/
  lo : ℚ
  /-- The greatest value. -/
  hi : ℚ
  deriving @[expose] DecidableEq, Repr

instance : Inhabited SignalRange := ⟨⟨0, 0⟩⟩

namespace SignalRange

/-- The range as a set of real numbers. -/
@[expose] def toSet (r : SignalRange) : Set ℝ := Icc (r.lo : ℝ) r.hi

end SignalRange

/-- An untrusted certificate that the voltage at a load stays above a floor, for sources and
component values in ranges. -/
structure SupplyRangeCert where
  /-- The index-one decoupling of the modified nodal equations with the load. -/
  dec : SparseDecouplingCert
  /-- The input data of its realization, for the ports, the load and the varying values. -/
  real : SparseRealizationCert
  /-- The potentials and currents at rest with every signal in the middle of its range. -/
  rest : List ℚ
  /-- The ellipsoid, and the witnesses that it is invariant and above the floor. -/
  ellipsoid : InvariantEllipsoidCert

namespace SupplyRangeCert

variable (cert : SupplyRangeCert) (c : Netlist) (rs : List ValueRange) (p q : ℕ) (L : SupplyLoad)
  (U : List SignalRange)

/-- The range of port `j` of `c.withClamp p q`: that of the source, or of the load current while the
voltage is not below the floor. Ports without a range are at `0`. -/
@[expose] def portRange (j : ℕ) : SignalRange :=
  if j < c.inputs then U.getD j default else ⟨L.minCurrent, L.peak⟩

/-- The middle of the range of port `j`. -/
@[expose] def portMiddle (j : ℕ) : ℚ := ((portRange c L U j).lo + (portRange c L U j).hi) / 2

/-- **The loaded circuit about the rest state** in the middle of the ranges, in the coordinates of
the decoupling. The inputs are the ports, the load current, and the products of the varying values.
The output is the distance of the voltage from the floor. -/
@[expose] def loop : SectorLoop cert.dec.k ((c.withClamp p q).inputs + rs.length) :=
  let c' := c.withClamp p q
  let n := cert.dec.k
  let m := c'.inputs + rs.length
  let H := vSparse c'.nodes p q :: rs.map fun r => c'.valueSignal r.branch
  let C := SparseRealizationCert.outputRows cert.dec H
  let D := cert.real.feedthroughRows cert.dec H
  let e := sparseMul H (colSparse cert.rest)
  let row (o : ℕ) (a : ℚ) : List ℚ := affineRow n m (sparseGet (C.getD o []))
    (sparseGet (D.getD o [])) (sparseGet (e.getD o []) 0 - a)
  { state := List.ofFn fun i : Fin n => affineRow n m (rowsEntry cert.dec.A i)
      (sparseGet (cert.real.B.getD i [])) 0
    signals := List.ofFn fun k : Fin m => if (k : ℕ) < c'.inputs then
      affineRow n m (fun _ => 0) (fun _ => 0) 1 else row (k - c'.inputs + 1) 0
    lo := List.ofFn fun k : Fin m => if (k : ℕ) < c'.inputs then
      (portRange c L U k).lo - portMiddle c L U k else
        let r := rs.getD (k - c'.inputs) default
        valueGain (c'.branch r.branch).elem.isReactive (c'.value r.branch) r.hi
    hi := List.ofFn fun k : Fin m => if (k : ℕ) < c'.inputs then
      (portRange c L U k).hi - portMiddle c L U k else
        let r := rs.getD (k - c'.inputs) default
        valueGain (c'.branch r.branch).elem.isReactive (c'.value r.branch) r.lo
    output := row 0 L.floor }

/-- **The checker** for the circuits with the components of `c`, except for the branches of `rs`,
whose values are in their ranges. It rejects limits in the wrong order and a branch with two ranges:
there might be no value within them, and the claim would be empty. -/
@[expose] def check (jumps : Bool) : Bool :=
  let c' := c.withClamp p q
  c.check && c'.check && L.check && (U.all fun u => decide (u.lo ≤ u.hi)) &&
    decide (rs.map (·.branch)).Nodup &&
    (rs.all fun r => decide (r.branch < c.branches.length) &&
      (c'.branch r.branch).elem.value?.isSome && decide (0 < r.lo) && decide (r.lo ≤ r.hi)) &&
    cert.dec.check c'.size c'.eSparse c'.fSparse &&
    cert.real.check cert.dec c'.size c'.eSparse c'.fSparse (c'.gainInputs rs) &&
    isEquilibriumSparse c'.size c'.fSparse (c'.sourceList (portMiddle c L U)) cert.rest &&
    cert.ellipsoid.check (cert.loop c rs p q L U) &&
    (!jumps || (cert.loop c rs p q L U).isStateOutput)

variable {cert c rs p q L U}

/-- The ports `ω` as inputs of the loop: their distances from the middle of the ranges. -/
@[expose] noncomputable def portInputs (c : Netlist) (rs : List ValueRange) (p q : ℕ)
    (L : SupplyLoad) (U : List SignalRange) (ω : Fin (c.withClamp p q).inputs → ℝ) :
    Fin ((c.withClamp p q).inputs + rs.length) → ℝ :=
  Fin.append (fun j => ω j - portMiddle c L U j) 0

/-- The gains of the inputs of the loop, for the component values `v`: `0` for the ports. -/
@[expose] noncomputable def gains (c : Netlist) (rs : List ValueRange) (p q : ℕ) (v : ℕ → ℝ) :
    Fin ((c.withClamp p q).inputs + rs.length) → ℝ :=
  let c' := c.withClamp p q
  Fin.append 0 fun k => valueGain (c'.branch (rs.getD k default).branch).elem.isReactive
    (c'.value (rs.getD k default).branch : ℝ) (v (rs.getD k default).branch)

/-- The inputs of the loop at the ports `ω` and the unknowns `z`: each value contributes its gain
times its signal. -/
private noncomputable def deviation (c : Netlist) (rs : List ValueRange) (p q : ℕ) (L : SupplyLoad)
    (U : List SignalRange) (v : ℕ → ℝ) (ω : Fin (c.withClamp p q).inputs → ℝ)
    (z : Fin (c.withClamp p q).size → ℝ) : Fin ((c.withClamp p q).inputs + rs.length) → ℝ :=
  let c' := c.withClamp p q
  Fin.append (fun j => ω j - portMiddle c L U j) fun k =>
    valueGain (c'.branch (rs.getD k default).branch).elem.isReactive
      (c'.value (rs.getD k default).branch : ℝ) (v (rs.getD k default).branch) *
        ∑ j : Fin c'.size, (sparseGet (c'.valueSignal (rs.getD k default).branch) j : ℚ) * z j

/-- The rows of the loop for the ports `ω`, the state `x` and the inputs `w` solve its equations. -/
@[expose] def IsLoopInput (cert : SupplyRangeCert) (c : Netlist) (rs : List ValueRange) (p q : ℕ)
    (L : SupplyLoad) (U : List SignalRange) (v : ℕ → ℝ) (ω : Fin (c.withClamp p q).inputs → ℝ)
    (x : Fin cert.dec.k → ℝ) (w : Fin ((c.withClamp p q).inputs + rs.length) → ℝ) : Prop :=
  ∀ k, w k = portInputs c rs p q L U ω k +
    gains c rs p q v k * affine ((cert.loop c rs p q L U).signals.getD k []) x w

/-- A row of the state equation, as an affine function. -/
private theorem affine_stateRow {n m : ℕ} (A : List (List ℚ)) (B : List (List (ℕ × ℚ)))
    (x : Fin n → ℝ) (w : Fin m → ℝ) (i : Fin n) :
    affine (affineRow n m (rowsEntry A i) (sparseGet (B.getD i [])) 0) x w =
      (realOfRows n n A *ᵥ x + realOfSparse n m B *ᵥ w) i := by
  rw [affine_affineRow]
  simp [mulVec, dotProduct, ofLists_apply, ofList_apply, ofSparse_apply, rowsEntry]

/-- A row of the loop is an output of the circuit: if `C x + D w` is the change of the outputs `H z`
from the point `z₀`, it is the output less the constant `a`. -/
private theorem affine_row {N n m r : ℕ} {H C D : List (List (ℕ × ℚ))} {z₀ : List ℚ}
    (hN : z₀.length ≤ N) {x : Fin n → ℝ} {w : Fin m → ℝ} {z : Fin N → ℝ}
    (h : realOfSparse r N H *ᵥ z - realOfSparse r N H *ᵥ realOfList N z₀ =
      realOfSparse r n C *ᵥ x + realOfSparse r m D *ᵥ w) {o : ℕ} (ho : o < r) (a : ℚ) :
    affine (affineRow n m (sparseGet (C.getD o [])) (sparseGet (D.getD o []))
      (sparseGet ((sparseMul H (colSparse z₀)).getD o []) 0 - a)) x w =
      ∑ j : Fin N, (sparseGet (H.getD o []) j : ℚ) * z j - a := by
  have h₁ := congrFun h ⟨o, ho⟩
  have h₂ : (sparseGet ((sparseMul H (colSparse z₀)).getD o []) 0 : ℚ) =
      (realOfSparse r N H *ᵥ realOfList N z₀) ⟨o, ho⟩ := by
    have := congrFun (congrFun (SparseDecouplingCert.realOfSparse_mul (l := r) (m := N) (n := 1) H
      (colSparse z₀) (by simpa [colSparse] using hN)) ⟨o, ho⟩) 0
    simp only [Matrix.mul_apply, realOfSparse_colSparse] at this
    exact this
  rw [affine_affineRow, Rat.cast_sub, h₂]
  simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, map_apply, ofSparse_apply] at h₁ ⊢
  linarith

/-- The voltage from `p` to `q`, read from the unknowns `z`. -/
@[expose] noncomputable def voltage (c : Netlist) (p q : ℕ) {N : ℕ} (z : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (vrow c.nodes p q j : ℝ) * z j

/-- The equations of the loaded circuit with one input per port and per varying value, with the
middle of the ranges of the ports among the constant sources. -/
private noncomputable def middleSystem (c : Netlist) (rs : List ValueRange) (p q : ℕ)
    (L : SupplyLoad) (U : List SignalRange) :
    DescriptorSystem (Fin (c.withClamp p q).size) (Fin ((c.withClamp p q).inputs + rs.length)) :=
  { (c.withClamp p q).gainSystem rs with
    b := (c.withClamp p q).mna.G *ᵥ (fun j => (portMiddle c L U j : ℝ)) + (c.withClamp p q).mna.b }

private theorem state_getD (i : Fin cert.dec.k) : (cert.loop c rs p q L U).state.getD i [] =
    affineRow cert.dec.k ((c.withClamp p q).inputs + rs.length) (rowsEntry cert.dec.A i)
      (sparseGet (cert.real.B.getD i [])) 0 := by
  simp [loop, List.getD_eq_getElem?_getD]

private theorem signals_getD (k : Fin rs.length) :
    let H := vSparse (c.withClamp p q).nodes p q ::
      rs.map fun r => (c.withClamp p q).valueSignal r.branch
    (cert.loop c rs p q L U).signals.getD ((c.withClamp p q).inputs + k) [] =
      affineRow cert.dec.k ((c.withClamp p q).inputs + rs.length)
        (sparseGet ((SparseRealizationCert.outputRows cert.dec H).getD (k + 1) []))
        (sparseGet ((cert.real.feedthroughRows cert.dec H).getD (k + 1) []))
        (sparseGet ((sparseMul H (colSparse cert.rest)).getD (k + 1) []) 0 - 0) := by
  simp [loop, List.getD_eq_getElem?_getD]

variable (hd : cert.dec.check (c.withClamp p q).size (c.withClamp p q).eSparse
    (c.withClamp p q).fSparse = true)
  (he : cert.real.check cert.dec (c.withClamp p q).size (c.withClamp p q).eSparse
    (c.withClamp p q).fSparse ((c.withClamp p q).gainInputs rs) = true)
  (hz₀ : isEquilibriumSparse (c.withClamp p q).size (c.withClamp p q).fSparse
    ((c.withClamp p q).sourceList (portMiddle c L U)) cert.rest = true)

include hd he hz₀

/-- **The loop describes the circuit.** The differential coordinates `Q (z - z₀)` about the rest
state `z₀` of the solutions `z` of `middleSystem` are the solutions of the state equation of the
loop. Its outputs are the signals of the values and the distance of the voltage from the floor. -/
private theorem exists_loop : ∃ Q : Matrix (Fin cert.dec.k) (Fin (c.withClamp p q).size) ℝ,
    (∀ z, Q *ᵥ z = 0 ↔ (c.withClamp p q).mna.E *ᵥ z = 0) ∧
    ∀ {w : ℝ → Fin ((c.withClamp p q).inputs + rs.length) → ℝ} {s : Set ℝ}, UniqueDiffOn ℝ s →
      (∀ {z}, (middleSystem c rs p q L U).IsSolutionOn w z s → ∀ t ∈ s,
        let x := fun t => Q *ᵥ (z t - realOfList (c.withClamp p q).size cert.rest)
        HasDerivWithinAt x
            (fun i : Fin cert.dec.k =>
              affine ((cert.loop c rs p q L U).state.getD i []) (x t) (w t)) s t ∧
          affine (cert.loop c rs p q L U).output (x t) (w t) = voltage c p q (z t) - L.floor ∧
          ∀ k : Fin rs.length, affine ((cert.loop c rs p q L U).signals.getD
              ((c.withClamp p q).inputs + k) []) (x t) (w t) =
            ∑ j : Fin (c.withClamp p q).size, (sparseGet ((c.withClamp p q).valueSignal
              (rs.getD k default).branch) j : ℚ) * z t j) ∧
      ∀ {y}, (∀ t ∈ s, HasDerivWithinAt y
          (fun i : Fin cert.dec.k =>
            affine ((cert.loop c rs p q L U).state.getD i []) (y t) (w t)) s t) →
        ∃ z, (middleSystem c rs p q L U).IsSolutionOn w z s ∧
          ∀ t, Q *ᵥ (z t - realOfList (c.withClamp p q).size cert.rest) = y t := by
  set c' := c.withClamp p q with hc'
  set z₀ := realOfList c'.size cert.rest with hz₀'
  have hS₀ : (middleSystem c rs p q L U).IsEquilibrium z₀ := isEquilibrium_of_isEquilibriumSparse
    Netlist.mna_F_eq (Netlist.realOfList_sourceList (c := c') _).symm hz₀
  set D := SparseDecouplingCert.toDecoupling (S := middleSystem c rs p q L U) Netlist.mna_E_eq
    Netlist.mna_F_eq hd
  set H := vSparse c'.nodes p q :: rs.map fun r => c'.valueSignal r.branch with hH
  have hreal := SparseRealizationCert.realization_toDecoupling (S := middleSystem c rs p q L U)
    Netlist.mna_E_eq Netlist.mna_F_eq rfl hd he (rs.length + 1) H
  have hstate (x : Fin cert.dec.k → ℝ) (w : Fin (c'.inputs + rs.length) → ℝ) :
      D.A *ᵥ x + D.B *ᵥ w = fun i : Fin cert.dec.k =>
        affine ((cert.loop c rs p q L U).state.getD i []) x w := funext fun i => by
    rw [state_getD, affine_stateRow, show D.A = _ from congrArg LTISystem.A hreal,
      show D.B = _ from congrArg LTISystem.B hreal]
  have hN : cert.rest.length ≤ c'.size := by
    simp only [isEquilibriumSparse, Bool.and_eq_true, Nat.ble_eq] at hz₀
    exact hz₀.1
  refine ⟨D.Q₁', fun z => ⟨fun hz => ?_, fun hz => ?_⟩, fun {w s} hs =>
    ⟨fun {z} hz t ht => ?_, fun {y} hy => ?_⟩⟩
  · rw [show c'.mna.E = _ from D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec, hz, mulVec_zero]
  · rw [← D.P₁_mul_E, ← mulVec_mulVec, show (middleSystem c rs p q L U).E = c'.mna.E from rfl, hz,
      mulVec_zero]
  · obtain ⟨hrec, hx⟩ := (D.isSolutionOn_iff_realization (realOfSparse (rs.length + 1) _ H) hS₀
      hs).1 hz
    have hout := D.output_eq (realOfSparse (rs.length + 1) _ H) (hrec t ht)
    rw [hreal] at hout
    refine ⟨(hx t ht).congr_deriv (hstate _ _), ?_, fun k => ?_⟩
    · refine (affine_row hN hout rs.length.succ_pos L.floor).trans ?_
      simp only [hH, List.getD_cons_zero, sparseGet_vSparse]
      rfl
    · have hrow : H.getD (k + 1) [] = c'.valueSignal (rs.getD k default).branch := by
        simp [hH, List.getD_eq_getElem?_getD]
      rw [signals_getD]
      refine (affine_row hN hout (Nat.succ_lt_succ k.is_lt) 0).trans ?_
      rw [hrow, Rat.cast_zero, sub_zero]
  · refine ⟨fun t => D.deviation.reconstruct (y t) (w t) + z₀, hS₀.isSolutionOn_iff.2 ?_,
      fun t => ?_⟩
    · simp only [add_sub_cancel_right]
      refine DescriptorSystem.IndexOneDecoupling.isSolutionOn_reconstruct (D := D.deviation)
        fun t ht => (hy t ht).congr_deriv ?_
      rw [← hstate, show D.deviation.c = 0 from mulVec_zero _, add_zero]
      rfl
    · rw [add_sub_cancel_right]
      exact DescriptorSystem.IndexOneDecoupling.Q₁'_mulVec_reconstruct (D := D.deviation) _ _

omit hd he hz₀

/-! ### The ranges -/

private theorem cast_valueGain (b : Bool) (r x : ℚ) :
    ((valueGain b r x : ℚ) : ℝ) = valueGain b (r : ℝ) (x : ℝ) := by
  cases b <;> simp [valueGain]

private theorem valueGain_antitone (b : Bool) {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hxy : x ≤ y) :
    valueGain b r y ≤ valueGain b r x := by
  cases b with
  | false => exact sub_le_sub_left hxy r
  | true =>
    simp only [valueGain, Bool.cond_true]
    gcongr

private theorem lo_getD_castAdd (j : Fin (c.withClamp p q).inputs) :
    (cert.loop c rs p q L U).lo.getD (Fin.castAdd rs.length j) 0 =
      (portRange c L U j).lo - portMiddle c L U j := by
  simp [loop, List.getD_eq_getElem?_getD, j.is_lt.trans_le (Nat.le_add_right _ rs.length)]

private theorem hi_getD_castAdd (j : Fin (c.withClamp p q).inputs) :
    (cert.loop c rs p q L U).hi.getD (Fin.castAdd rs.length j) 0 =
      (portRange c L U j).hi - portMiddle c L U j := by
  simp [loop, List.getD_eq_getElem?_getD, j.is_lt.trans_le (Nat.le_add_right _ rs.length)]

private theorem lo_getD_natAdd (k : Fin rs.length) :
    (cert.loop c rs p q L U).lo.getD (Fin.natAdd (c.withClamp p q).inputs k) 0 =
      valueGain ((c.withClamp p q).branch (rs.getD k default).branch).elem.isReactive
        ((c.withClamp p q).value (rs.getD k default).branch) (rs.getD k default).hi := by
  simp [loop, List.getD_eq_getElem?_getD]

private theorem hi_getD_natAdd (k : Fin rs.length) :
    (cert.loop c rs p q L U).hi.getD (Fin.natAdd (c.withClamp p q).inputs k) 0 =
      valueGain ((c.withClamp p q).branch (rs.getD k default).branch).elem.isReactive
        ((c.withClamp p q).value (rs.getD k default).branch) (rs.getD k default).lo := by
  simp [loop, List.getD_eq_getElem?_getD]

/-- The gains of values in their ranges are in the limits of the loop, if the ranges of the ports
are not empty. -/
private theorem gains_mem {v : ℕ → ℝ} (hrs : ∀ r ∈ rs, 0 < r.lo ∧
      0 ≤ (c.withClamp p q).value r.branch ∧ (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi)
    (hU : ∀ j : Fin (c.withClamp p q).inputs, (portRange c L U j).lo ≤ (portRange c L U j).hi)
    (k : Fin ((c.withClamp p q).inputs + rs.length)) :
    ((cert.loop c rs p q L U).lo.getD k 0 : ℚ) ≤ gains c rs p q v k ∧
      gains c rs p q v k ≤ ((cert.loop c rs p q L U).hi.getD k 0 : ℚ) := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) k
  · have := hU j
    simp only [gains, Fin.append_left, Pi.zero_apply]
    rw [lo_getD_castAdd, hi_getD_castAdd, portMiddle]
    constructor
    · exact_mod_cast (by linarith : _ ≤ (0 : ℚ))
    · exact_mod_cast (by linarith : (0 : ℚ) ≤ _)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hrs (rs.getD k default) (by simp [List.getD_eq_getElem?_getD])
    simp only [gains, Fin.append_right]
    rw [lo_getD_natAdd, hi_getD_natAdd, cast_valueGain, cast_valueGain]
    exact ⟨valueGain_antitone _ (Rat.cast_nonneg.2 h₂) ((Rat.cast_pos.2 h₁).trans_le h₃) h₄,
      valueGain_antitone _ (Rat.cast_nonneg.2 h₂) (Rat.cast_pos.2 h₁) h₃⟩

/-- **The inputs of the loop are in their sectors**, if the ports and the values are in their
ranges. -/
private theorem isAdmissible {v : ℕ → ℝ} (hrs : ∀ r ∈ rs, 0 < r.lo ∧
      0 ≤ (c.withClamp p q).value r.branch ∧ (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi)
    {ω : Fin (c.withClamp p q).inputs → ℝ} (hω : ∀ j : Fin (c.withClamp p q).inputs,
      ω j ∈ (portRange c L U j).toSet) {x : Fin cert.dec.k → ℝ}
    {w : Fin ((c.withClamp p q).inputs + rs.length) → ℝ}
    (hw : IsLoopInput cert c rs p q L U v ω x w) : (cert.loop c rs p q L U).IsAdmissible x w := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_)
  · have hj := j.is_lt.trans_le (Nat.le_add_right _ rs.length)
    have hsig : affine ((cert.loop c rs p q L U).signals.getD (Fin.castAdd rs.length j) []) x w =
        1 := by
      simp [loop, List.getD_eq_getElem?_getD, affine_affineRow, hj]
    have hwj := hw (Fin.castAdd rs.length j)
    simp only [portInputs, gains, Fin.append_left, Pi.zero_apply, zero_mul, add_zero] at hwj
    rw [hsig, lo_getD_castAdd, hi_getD_castAdd]
    refine SectorLoop.mul_sub_nonneg_of_gain (h := ω j - portMiddle c L U j)
      (by rw [hwj, mul_one]) ?_ ?_
    · push_cast
      linarith [(hω j).1]
    · push_cast
      linarith [(hω j).2]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hrs (rs.getD k default) (by simp [List.getD_eq_getElem?_getD])
    have hwk := hw (Fin.natAdd _ k)
    simp only [portInputs, gains, Fin.append_right, Pi.zero_apply, zero_add] at hwk
    rw [lo_getD_natAdd, hi_getD_natAdd, cast_valueGain, cast_valueGain]
    refine SectorLoop.mul_sub_nonneg_of_gain hwk
      (valueGain_antitone _ (Rat.cast_nonneg.2 h₂) ?_ h₄)
      (valueGain_antitone _ (Rat.cast_nonneg.2 h₂) (Rat.cast_pos.2 h₁) h₃)
    exact (Rat.cast_pos.2 h₁).trans_le h₃

/-! ### The correspondence, for the equations -/

/-- `middleSystem` with the inputs `deviation` is the system with the values `v`. -/
private theorem isSolutionOn_middleSystem_iff
    (hrs : ∀ b ∈ rs.map (·.branch), ((c.withClamp p q).branch b).elem.value?.isSome)
    (hc : ∀ b ∈ rs.map (·.branch), (c.withClamp p q).value b ≠ 0) {v : ℕ → ℝ}
    (hv : ∀ b ∈ rs.map (·.branch), v b ≠ 0) {ω : ℝ → Fin (c.withClamp p q).inputs → ℝ}
    {z : ℝ → Fin (c.withClamp p q).size → ℝ}
    {w : ℝ → Fin ((c.withClamp p q).inputs + rs.length) → ℝ} {s : Set ℝ}
    (hw : ∀ t ∈ s, w t = deviation c rs p q L U v (ω t) (z t)) :
    (middleSystem c rs p q L U).IsSolutionOn w z s ↔
      ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v).IsSolutionOn ω z s := by
  rw [← Netlist.isSolutionOn_gainSystem_iff hrs (fun b hb _ => hc b hb) fun b hb _ => hv b hb]
  refine forall₂_congr fun t ht => ?_
  rw [hw t ht]
  let μ : Fin (c.withClamp p q).inputs → ℝ := fun j => portMiddle c L U j
  set g : Fin rs.length → ℝ := fun k =>
    valueGain ((c.withClamp p q).branch (rs.getD k default).branch).elem.isReactive
      ((c.withClamp p q).value (rs.getD k default).branch : ℝ) (v (rs.getD k default).branch) *
        ∑ j : Fin (c.withClamp p q).size, (sparseGet ((c.withClamp p q).valueSignal
          (rs.getD k default).branch) j : ℚ) * z t j
  have hrhs : ((c.withClamp p q).gainSystem rs).F *ᵥ z t +
      ((c.withClamp p q).gainSystem rs).G *ᵥ deviation c rs p q L U v (ω t) (z t) +
        ((c.withClamp p q).mna.G *ᵥ μ + ((c.withClamp p q).gainSystem rs).b) =
      ((c.withClamp p q).gainSystem rs).F *ᵥ z t +
        ((c.withClamp p q).gainSystem rs).G *ᵥ Fin.append (ω t) g +
          ((c.withClamp p q).gainSystem rs).b := by
    rw [show deviation c rs p q L U v (ω t) (z t) = Fin.append (ω t - μ) g from rfl,
      ← Netlist.gainSystem_G_mulVec_sub (ω t) μ g, ← add_assoc, ← add_assoc]
  exact iff_of_eq (congrArg (HasDerivWithinAt (fun τ => ((c.withClamp p q).gainSystem rs).E *ᵥ z τ)
    · s t) hrhs)

/-- The branches of an accepted certificate have positive values in `c` and in their ranges. -/
theorem values_of_check {jumps : Bool} (h : cert.check c rs p q L U jumps = true) :
    ∀ r ∈ rs, 0 < r.lo ∧ ((c.withClamp p q).branch r.branch).elem.value?.isSome ∧
      0 < (c.withClamp p q).value r.branch := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hc'⟩, -⟩, -⟩, -⟩, hrs⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact fun r hr => ⟨(hrs r hr).1.2, (hrs r hr).1.1.2, Netlist.value_pos hc'
    ((hrs r hr).1.1.1.trans_le (by simp [Netlist.withClamp])) (hrs r hr).1.1.2⟩

/-- **The coordinates of an accepted certificate**, for nonzero values `v`: a function
`x` of the charges and fluxes that turns the solutions of the equations into the solutions of the
loop, in both directions, and the output of the loop into the distance of the voltage from the
floor. -/
theorem exists_coordinates {jumps : Bool} (h : cert.check c rs p q L U jumps = true)
    {v : ℕ → ℝ} (hv : ∀ r ∈ rs, v r.branch ≠ 0) :
    let T := (c.withClamp p q).mnaWithValues (rs.map (·.branch)) v
    ∃ x : (Fin (c.withClamp p q).size → ℝ) → Fin cert.dec.k → ℝ,
      (∀ {z z'}, x z = x z' ↔ T.E *ᵥ z = T.E *ᵥ z') ∧
      ∀ {ω : ℝ → Fin (c.withClamp p q).inputs → ℝ} {s : Set ℝ}, UniqueDiffOn ℝ s →
        (∀ {z}, T.IsSolutionOn ω z s →
          ∃ w : ℝ → Fin ((c.withClamp p q).inputs + rs.length) → ℝ, ∀ t ∈ s,
          HasDerivWithinAt (fun t => x (z t)) (fun i : Fin cert.dec.k =>
            affine ((cert.loop c rs p q L U).state.getD i []) (x (z t)) (w t)) s t ∧
          affine (cert.loop c rs p q L U).output (x (z t)) (w t) = voltage c p q (z t) - L.floor ∧
          IsLoopInput cert c rs p q L U v (ω t) (x (z t)) (w t)) ∧
        ∀ {y} {w : ℝ → Fin ((c.withClamp p q).inputs + rs.length) → ℝ},
          (∀ t ∈ s, HasDerivWithinAt y (fun i : Fin cert.dec.k =>
            affine ((cert.loop c rs p q L U).state.getD i []) (y t) (w t)) s t) →
          (∀ t ∈ s, IsLoopInput cert c rs p q L U v (ω t) (y t) (w t)) →
          ∃ z, T.IsSolutionOn ω z s ∧ ∀ t, x (z t) = y t := by
  have hval := values_of_check h
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hd⟩, he⟩, hz₀⟩, -⟩ := h.1
  have hrs : ∀ b ∈ rs.map (·.branch), ((c.withClamp p q).branch b).elem.value?.isSome ∧
      (c.withClamp p q).value b ≠ 0 ∧ v b ≠ 0 := fun b hb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact ⟨(hval r hr).2.1, (hval r hr).2.2.ne', hv r hr⟩
  obtain ⟨Q, hQ, hloop⟩ := exists_loop (L := L) (U := U) hd he hz₀
  have hiff {ω z w s} := isSolutionOn_middleSystem_iff (L := L) (U := U) (ω := ω) (z := z) (w := w)
    (s := s) (fun b hb => (hrs b hb).1) (fun b hb => (hrs b hb).2.1) fun b hb => (hrs b hb).2.2
  refine ⟨fun z => Q *ᵥ (z - realOfList _ cert.rest), fun {z z'} => ?_, fun {ω s} hs =>
    ⟨fun {z} hz => ⟨fun t => deviation c rs p q L U v (ω t) (z t), fun t ht => ?_⟩,
      fun {y w} hy hw => ?_⟩⟩
  · rw [← sub_eq_zero, ← mulVec_sub, sub_sub_sub_cancel_right, hQ, ← sub_eq_zero (a := _ *ᵥ z),
      ← mulVec_sub, ← Netlist.mnaWithValues_value (rs.map (·.branch))]
    exact ⟨Netlist.mnaWithValues_E_mulVec_eq_zero fun b hb => Rat.cast_ne_zero.2 (hrs b hb).2.1,
      Netlist.mnaWithValues_E_mulVec_eq_zero fun b hb => (hrs b hb).2.2⟩
  · obtain ⟨h₁, h₂, h₃⟩ := (hloop hs).1 ((hiff fun _ _ => rfl).2 hz) t ht
    refine ⟨h₁, h₂, Fin.addCases (fun j => ?_) fun k => ?_⟩
    · simp [deviation, portInputs, gains]
    · simp only [deviation, portInputs, gains, Fin.append_right, Pi.zero_apply, zero_add,
        Fin.val_natAdd]
      exact congrArg _ (h₃ k).symm
  · obtain ⟨z, hz, hy'⟩ := (hloop hs).2 hy
    refine ⟨z, (hiff fun t ht => ?_).1 hz, hy'⟩
    have h₃ := ((hloop hs).1 hz t ht).2.2
    refine funext (Fin.addCases (fun j => ?_) fun k => ?_)
    · simpa [deviation, portInputs, gains] using hw t ht (Fin.castAdd rs.length j)
    · have := hw t ht (Fin.natAdd _ k)
      simp only [portInputs, gains, Fin.append_right, Pi.zero_apply, zero_add, Fin.val_natAdd]
        at this
      rw [this, ← hy' t, h₃ k]
      simp only [deviation, Fin.append_right]

/-- The inputs of the loop are in their sectors if the ports are in their ranges, for the values `v`
in their ranges. -/
theorem isAdmissible_of_check {jumps : Bool} (h : cert.check c rs p q L U jumps = true) {v : ℕ → ℝ}
    (hv : ∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi)
    {ω : Fin (c.withClamp p q).inputs → ℝ} (hω : ∀ j : Fin (c.withClamp p q).inputs,
      ω j ∈ (portRange c L U j).toSet) {x : Fin cert.dec.k → ℝ}
    {w : Fin ((c.withClamp p q).inputs + rs.length) → ℝ}
    (hw : IsLoopInput cert c rs p q L U v ω x w) : (cert.loop c rs p q L U).IsAdmissible x w :=
  isAdmissible (fun r hr => ⟨(values_of_check h r hr).1, (values_of_check h r hr).2.2.le, hv r hr⟩)
    hω hw

/-- The ranges of the ports of an accepted certificate are not empty. -/
private theorem portRange_le {jumps : Bool} (h : cert.check c rs p q L U jumps = true)
    (j : Fin (c.withClamp p q).inputs) : (portRange c L U j).lo ≤ (portRange c L U j).hi := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hL⟩, hU⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [portRange]
  split_ifs with hj
  · rw [List.getD_eq_getElem?_getD]
    cases hu : U[(j : ℕ)]? with
    | none => exact le_rfl
    | some u => exact hU u (List.mem_of_getElem? hu)
  · simp only [SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact hL.2.trans (le_add_of_nonneg_right (div_nonneg hL.1.2 hL.1.1.le))

/-- **The inputs of the loop are an affine function of the state and the ports**, for the values `v`
in their ranges. -/
theorem exists_loopInput {jumps : Bool} (h : cert.check c rs p q L U jumps = true)
    {v : ℕ → ℝ} (hv : ∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) :
    (∃ (w₀ : _) (K : ((Fin cert.dec.k → ℝ) × (Fin ((c.withClamp p q).inputs + rs.length) → ℝ)) →L[ℝ]
        (Fin ((c.withClamp p q).inputs + rs.length) → ℝ)),
      ∀ ω x w, IsLoopInput cert c rs p q L U v ω x w ↔
        w = w₀ + K (x, portInputs c rs p q L U ω)) ∧
    ∀ ω, ∃ x w, IsLoopInput cert c rs p q L U v ω x w ∧
      ∀ i : Fin cert.dec.k, affine ((cert.loop c rs p q L U).state.getD i []) x w = 0 := by
  have hg := gains_mem (cert := cert) (fun r hr =>
    ⟨(values_of_check h r hr).1, (values_of_check h r hr).2.2.le, hv r hr⟩) (portRange_le h)
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨w₀, K, hK⟩ := InvariantEllipsoidCert.exists_input h.1.2 hg
  exact ⟨⟨w₀, K, fun ω x w => hK x _ w⟩, fun ω => InvariantEllipsoidCert.exists_rest h.1.2 hg _⟩

/-! ### The circuits with values in the ranges -/

/-- The load is added to an instance as it is to the netlist. -/
private theorem variesTo_withClamp {v : ℕ → ℚ} {c₁ : Netlist} (h : c.VariesTo rs v c₁)
    (hrs : ∀ r ∈ rs, r.branch < c.branches.length) :
    (c.withClamp p q).VariesTo rs v (c₁.withClamp p q) where
  inputs := congrArg (· + 1) h.inputs
  nodes := h.nodes
  length := by simp [Netlist.withClamp, h.length]
  branch b hb := by
    have hl := h.length
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa [Netlist.withClamp] using hb) with hb | rfl
    · have := h.branch b hb
      simpa [Netlist.branch, Netlist.withClamp, List.getD_eq_getElem?_getD,
        List.getElem?_append_left, hb, hl] using this
    · rw [ite_eq_right fun hm => by
        obtain ⟨r, hr, he⟩ := List.mem_map.1 hm
        exact (hrs r hr).ne he]
      simp [Netlist.branch, Netlist.withClamp, List.getD_eq_getElem?_getD, ← hl, h.inputs]

private theorem branch_of_check {jumps : Bool} (h : cert.check c rs p q L U jumps = true) :
    (c.withClamp p q).check = true ∧ ∀ r ∈ rs, r.branch < c.branches.length := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.2, fun r hr => (h.1.1.1.1.1.2 r hr).1.1.1⟩

/-- The circuits of an accepted certificate with positive values are well formed. -/
theorem check_withClamp {jumps : Bool} (h : cert.check c rs p q L U jumps = true)
    {v : ℕ → ℚ} {c₁ : Netlist} (hc₁ : c.VariesTo rs v c₁) (hv : ∀ r ∈ rs, 0 < v r.branch) :
    (c₁.withClamp p q).check = true := by
  obtain ⟨hc', hrs⟩ := branch_of_check h
  refine (variesTo_withClamp hc₁ hrs).check hc' fun b hb => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
  exact hv r hr

/-- The equations of a circuit `c₁` with other values are those of `c` with these values. -/
theorem transport_of_check {jumps : Bool} (h : cert.check c rs p q L U jumps = true)
    {v : ℕ → ℚ} {c₁ : Netlist} (hc₁ : c.VariesTo rs v c₁)
    (motive : ∀ N m, DescriptorSystem (Fin N) (Fin m) → Prop) :
    motive _ _ (c₁.withClamp p q).mna ↔
      motive _ _ ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) fun b => v b) := by
  have hV := variesTo_withClamp (p := p) (q := q) hc₁ (branch_of_check h).2
  have hsome : ∀ b ∈ rs.map (·.branch), ((c.withClamp p q).branch b).elem.value?.isSome :=
    fun b hb => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      exact (values_of_check h r hr).2.1
  have hN : (c₁.withClamp p q).size = (c.withClamp p q).size := by
    simp only [Netlist.size, hV.nodes, hV.length]
  have hent (r : Fin (c₁.withClamp p q).size) := hV.entries hsome (r.is_lt.trans_eq hN)
  exact Netlist.mnaWithValues_transport (c := c.withClamp p q) motive hN hV.inputs
    (fun r j => (Netlist.E_apply r j).trans ((hent r).1 j))
    (fun r j => (Netlist.F_apply r j).trans ((hent r).2.1 j (j.is_lt.trans_eq hN)))
    (fun r j => (Netlist.G_apply r j).trans (by rw [(hent r).2.2.1 j]))
    fun r => (Netlist.b_apply r).trans (by rw [(hent r).2.2.2])

/-- The voltage from `p` to `q` of an instance. -/
theorem voltage_append {v : ℕ → ℚ} {c₁ : Netlist} (hc₁ : c.VariesTo rs v c₁)
    (φ : Fin c₁.nodes → ℝ) (i : Fin (c₁.withClamp p q).branches.length → ℝ) :
    voltage c p q (Fin.append φ i) = potential φ p - potential φ q := by
  rw [voltage, ← hc₁.nodes]
  exact sum_vrow φ i p q

end SupplyRangeCert

end Cslib.Electrical
