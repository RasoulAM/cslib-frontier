/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.CircuitState
public import CslibFrontier.Languages.Electrical.ClampedNetlist
public import CslibFrontier.Languages.Electrical.Rails
public import CslibFrontier.Languages.Electrical.SeveralClamps
import CslibFrontier.Foundations.Analysis.ODE.Autonomous
import CslibFrontier.Foundations.Analysis.ODE.UnstableEquilibrium
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Circuits with several supply rails that almost never settle

The refutation counterpart of `CslibFrontier.Languages.Electrical.SeveralClamps`, for clamps whose
law is that of stated `Rails`: no current between the rails, a finite conductance beyond them. Each
clamp is then in one of three states (`RailMode`): below its lower rail, between the rails, or above
the upper one. While every clamp stays in its state the circuit is linear.

`UnstableModeCert` certifies that this linear circuit has a growing mode. Then **almost no
trajectory comes to rest with the clamps strictly in these states**
(`UnstableModeCert.ae_not_tendsto_of_check`). It is not needed to know the rest state, or whether
there is one, and the result holds for every constant input.

`NoRestCert` treats all combinations of states, for given input values. In each one the clamp
voltages at rest are determined and lie strictly outside the states, so there is no rest state, or
they lie strictly inside and the circuit has a growing mode. Then **almost no trajectory comes to
rest anywhere**: its charges and fluxes have no limit (`NoRestCert.ae_not_tendsto_of_check`). Such
trajectories exist, near every start (`NoRestCert.exists_not_tendsto_of_check`). Not covered are
circuits with a rest state exactly at a rail, and combinations of states whose equations do not
determine the clamp voltages. There are `3 ^ K.length` combinations; for each one the checker does a
lookup in the certificate and a few matrix products.

No circuit has both this certificate and a `SeveralClampsCert` for clamps that ask for at most the
conductance of the rails (`NoRestCert.check_eq_false`).

## What is not claimed

* "Almost every" is in the sense of Lebesgue measure on the starts. It does not decide any one
  start, such as the state in which all charges and fluxes are zero.
* After an `UnstableModeCert` the trajectories may come to rest with the clamps in other states,
  oscillate, or grow for ever; after a `NoRestCert`, oscillate or grow for ever.
* The law of the clamps is fixed. Nothing is said about other rails or conductances.
-/

public section

open MeasureTheory Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib.ClippedFeedback (field)
open scoped NNReal

namespace Cslib.Electrical

/-! ### The states of a clamp -/

/-- The state of a clamp with supply rails. -/
inductive RailMode where
  /-- Below the lower rail, conducting. -/
  | below
  /-- Between the rails, without a current. -/
  | between
  /-- Above the upper rail, conducting. -/
  | above
  deriving DecidableEq, Fintype, Repr

namespace Rails

variable (R : Rails)

variable {R} in
/-- The law of the rails is a clipping law for every conductance `G` up to its own. -/
theorem isClippingLaw_current (h : R.check = true) {G : ℚ} (hG : G ≤ R.conductance) :
    Cslib.ForMathlib.IsClippingLaw (G : ℝ) R.current where
  monotone := monotone_current h
  continuous := R.lipschitzWith_current.continuous
  exists_range := by
    have hR : (R.lo : ℝ) < R.hi := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Rat.cast_lt.2 h.1
    have hG : (G : ℝ) ≤ R.conductance := Rat.cast_le.2 hG
    refine ⟨R.lo, R.hi, fun v hv => ?_, fun v hv => ?_⟩
    · rw [current, max_eq_left (by linarith), min_eq_right (by linarith), add_zero]
      exact mul_le_mul_of_nonneg_right hG (by linarith)
    · rw [current, max_eq_right (by linarith), min_eq_left (by linarith), zero_add]
      exact mul_le_mul_of_nonpos_right hG (by linarith)

/-- The voltages strictly inside the state `m` of the clamp. -/
@[expose] def interior : RailMode → Set ℝ
  | .below => Iio R.lo
  | .between => Ioo R.lo R.hi
  | .above => Ioi R.hi

/-- The conductance of the clamp in the state `m`. -/
@[expose] def slope : RailMode → ℚ
  | .between => 0
  | _ => R.conductance

/-- The current at zero volts of the line that the law follows in the state `m`. -/
@[expose] def offset : RailMode → ℚ
  | .below => -R.conductance * R.lo
  | .between => 0
  | .above => -R.conductance * R.hi

variable {R}

private theorem isOpen_interior (m : RailMode) : IsOpen (R.interior m) := by
  cases m
  exacts [isOpen_Iio, isOpen_Ioo, isOpen_Ioi]

private theorem lo_lt_hi (h : R.check = true) : (R.lo : ℝ) < R.hi := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Rat.cast_lt.2 h.1

/-- In each state, up to the rails, the law is a line. -/
private theorem current_eq_of_mem (h : R.check = true) {m : RailMode} {v : ℝ}
    (hv : v ∈ closure (R.interior m)) : R.current v = R.slope m * v + R.offset m := by
  have hR := lo_lt_hi h
  cases m
  · rw [interior, closure_Iio, mem_Iic] at hv
    rw [current, max_eq_right (by linarith), min_eq_left (by linarith), slope, offset]
    · push_cast
      ring
    · simp
  · rw [interior, closure_Ioo hR.ne, mem_Icc] at hv
    rw [current, max_eq_right (by linarith), min_eq_right (by linarith), slope, offset]
    simp
  · rw [interior, closure_Ioi, mem_Ici] at hv
    rw [current, max_eq_left (by linarith), min_eq_right (by linarith), slope, offset]
    · push_cast
      ring
    · simp

/-- Whether the voltage `v` is strictly inside the state `m`. -/
@[expose] def isInside (R : Rails) (v : ℚ) : RailMode → Bool
  | .below => v < R.lo
  | .between => R.lo < v && v < R.hi
  | .above => R.hi < v

/-- Whether the voltage `v` is strictly outside the state `m`: not in it, nor at its end. -/
@[expose] def isOutside (R : Rails) (v : ℚ) : RailMode → Bool
  | .below => R.lo < v
  | .between => v < R.lo || R.hi < v
  | .above => v < R.hi

private theorem mem_interior_of_isInside {m : RailMode} {v : ℚ} (h : R.isInside v m = true) :
    (v : ℝ) ∈ R.interior m := by
  cases m <;> simpa [isInside, interior] using h

private theorem notMem_closure_of_isOutside (hR : R.check = true) {m : RailMode} {v : ℚ}
    (h : R.isOutside v m = true) : (v : ℝ) ∉ closure (R.interior m) := by
  cases m
  · simpa [isOutside, interior] using h
  · rw [interior, closure_Ioo (lo_lt_hi hR).ne, mem_Icc, not_and_or, not_le, not_le]
    simpa [isOutside] using h
  · simpa [isOutside, interior] using h

/-- Every voltage is in some state, or at its end. -/
private theorem exists_mem_closure (hR : R.check = true) (v : ℝ) :
    ∃ m, v ∈ closure (R.interior m) := by
  rcases le_total v R.lo with h | h
  · exact ⟨.below, by simpa [interior] using h⟩
  rcases le_total v R.hi with h' | h'
  · refine ⟨.between, ?_⟩
    rw [interior, closure_Ioo (lo_lt_hi hR).ne]
    exact ⟨h, h'⟩
  · exact ⟨.above, by simpa [interior] using h'⟩

end Rails

/-! ### The certificate -/

/-- An untrusted certificate that a circuit has a growing mode while its clamps stay in given
states. -/
structure UnstableModeCert extends ClampLoopCert where
  /-- A symmetric matrix for the instability certificate. -/
  P : List (List ℚ)
  /-- The growing mode of the state matrix of `modeRows`. -/
  inst : InstabilityCert

namespace ClampLoopCert

variable (cert : ClampLoopCert) (c : Netlist) (K : List Clamp)

/-- The rows of the state matrix `A - B diag γ C` when clamp `k` has the conductance `γ k`. -/
@[expose] def modeRows (γ : Fin K.length → ℚ) : List (List ℚ) :=
  rowsMap₂ (· - ·) cert.dec.k cert.dec.k (cert.model c K).A
    (rowsMul cert.dec.k K.length cert.dec.k (cert.model c K).B
      (List.ofFn fun k : Fin K.length => List.ofFn fun j : Fin cert.dec.k =>
        γ k * rowsEntry (cert.model c K).C k j))

variable {cert c K}

private theorem ofLists_modeRows (γ : Fin K.length → ℚ) :
    (ofLists cert.dec.k cert.dec.k (cert.modeRows c K γ)).map ((↑) : ℚ → ℝ) =
      (cert.model c K).toSystem.A - (cert.model c K).toSystem.B *
        (diagonal (fun k => (γ k : ℝ)) * (cert.model c K).toSystem.C) := by
  have hC : (ofLists K.length cert.dec.k (List.ofFn fun k : Fin K.length =>
      List.ofFn fun j : Fin cert.dec.k => γ k * rowsEntry (cert.model c K).C k j)).map
        ((↑) : ℚ → ℝ) = diagonal (fun k => (γ k : ℝ)) * (cert.model c K).toSystem.C := by
    ext k j
    simp [ofLists_apply, ofList_apply, rowsEntry, RatLTI.toSystem, diagonal_mul,
      List.getD_eq_getElem?_getD]
  rw [← hC, modeRows, ofLists_rowsMap₂, ofLists_rowsMul]
  simp only [RatLTI.toSystem, ← Matrix.map_mul_ratCast]
  ext i j
  simp

/-- Almost no solution of the system converges to a state where every clamp is strictly inside its
state `m k`, if the matrix of these states has a growing mode. -/
private theorem volume_mode_eq_zero {R : Fin K.length → Rails} (hR : ∀ k, (R k).check = true)
    {m : Fin K.length → RailMode} {P : List (List ℚ)} {inst : InstabilityCert}
    (hinst : inst.check cert.dec.k (cert.modeRows c K fun k => (R k).slope (m k)) P = true)
    (hrate : 0 < inst.rate) (f : Fin cert.dec.k → ℝ) (e : Fin K.length → ℝ) :
    volume {a | ∃ x : ℝ → Fin cert.dec.k → ℝ, x 0 = a ∧
      IsIntegralCurveOn x (fun _ => field (cert.model c K).toSystem.A (cert.model c K).toSystem.B
        (cert.model c K).toSystem.C (fun k => (R k).current) f e) (Ici 0) ∧
      ∃ z, (∀ k, e k - ((cert.model c K).toSystem.C *ᵥ z) k ∈ (R k).interior (m k)) ∧
        Tendsto x atTop (𝓝 z)} = 0 := by
  obtain ⟨Kf, hf⟩ := Cslib.ForMathlib.ClippedFeedback.exists_lipschitzWith_field
    (A := (cert.model c K).toSystem.A)
    (B := (cert.model c K).toSystem.B) (C := (cert.model c K).toSystem.C)
    fun k => (R k).lipschitzWith_current
  have hgrow := Cslib.ForMathlib.exists_lt_norm_of_tendsto_norm_toLp
    (InstabilityCert.tendsto_norm_of_check hinst hrate)
  have hopen : IsOpen {z : Fin cert.dec.k → ℝ | ∀ k,
      e k - ((cert.model c K).toSystem.C *ᵥ z) k ∈ (R k).interior (m k)} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => (Rails.isOpen_interior (m k)).preimage (by fun_prop)
  refine Cslib.ForMathlib.volume_setOf_tendsto_eq_zero hf hopen
    (A := (ofLists cert.dec.k cert.dec.k (cert.modeRows c K fun k => (R k).slope (m k))).map (↑))
    (f := (cert.model c K).toSystem.B *ᵥ (fun k => ((R k).slope (m k) : ℝ) * e k +
      (R k).offset (m k)) + f) (fun x hx => ?_)
    hgrow
  have hw : (fun k => (R k).current (e k - ((cert.model c K).toSystem.C *ᵥ x) k)) =
      (fun k => ((R k).slope (m k) : ℝ) * e k + (R k).offset (m k)) -
        (diagonal (fun k => ((R k).slope (m k) : ℝ)) * (cert.model c K).toSystem.C) *ᵥ x := by
    funext k
    rw [Rails.current_eq_of_mem (hR k) (subset_closure (hx k)), Pi.sub_apply, ← mulVec_mulVec,
      mulVec_diagonal]
    ring
  rw [field, hw, ofLists_modeRows, mulVec_sub, sub_mulVec, mulVec_mulVec]
  abel

/-- **A trajectory from every start**, that is, from the charges and fluxes of any node potentials
`φ₀` and branch currents `i₀`, for Lipschitz clamp laws such as those of rails. The circuit need not
recover, unlike in `SeveralClampsCert.exists_trajectory_of_check`. -/
theorem exists_trajectory_of_check (h : cert.check c K = true) {g : Fin K.length → ℝ → ℝ}
    {L : Fin K.length → ℝ≥0} (hg : ∀ k, LipschitzWith (L k) (g k)) (u : Fin c.inputs → ℝ)
    (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin (c.withClamps K).branches.length → ℝ) :
    ∃ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) ∧
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored φ₀ i₀ := by
  obtain ⟨S⟩ := nonempty_coordinates h (fun k => (hg k).continuous) u
  obtain ⟨Kf, hf⟩ := Cslib.ForMathlib.ClippedFeedback.exists_lipschitzWith_field
    (A := (cert.model c K).toSystem.A) (B := (cert.model c K).toSystem.B)
    (C := (cert.model c K).toSystem.C) (f := S.f) (e := S.e) hg
  obtain ⟨x, hx₀, hx⟩ :=
    Cslib.ForMathlib.exists_isIntegralCurve_of_lipschitzWith hf (S.state (φ₀, i₀))
  exact ⟨_, _, S.isClippedTrajectoryOn x fun t _ => (hx t).hasDerivWithinAt,
    by rw [hx₀, S.stored_state]⟩

end ClampLoopCert

namespace UnstableModeCert

variable (cert : UnstableModeCert) (c : Netlist) (K : List Clamp)

/-- Whether `cert` is accepted for the circuit `c` with the clamps `K`, whose laws are those of the
rails `R`, in the states `m`. -/
@[expose] def check (R : Fin K.length → Rails) (m : Fin K.length → RailMode) : Bool :=
  cert.toClampLoopCert.check c K && (List.finRange K.length).all (fun k => (R k).check) &&
    cert.inst.check cert.dec.k (cert.modeRows c K fun k => (R k).slope (m k)) cert.P &&
    0 < cert.inst.rate

variable {cert c K} {R : Fin K.length → Rails} {m : Fin K.length → RailMode}

/-- **Almost no trajectory comes to rest with the clamps in the states `m`.** Let the certificate be
accepted, and let the inputs have any constant values `u`. For almost every choice of node
potentials and branch currents, no trajectory on `[0, ∞)` that starts with their charges and fluxes
converges, in all potentials and currents, to values at which each clamp voltage is strictly inside
its state `m k`. "Almost every" does not decide any one start, such as all zeros. -/
theorem ae_not_tendsto_of_check (h : cert.check c K R m = true) (u : Fin c.inputs → ℝ) :
    ∀ᵐ s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ), ∀ φ i,
      c.IsClippedTrajectoryOn K (fun k => (R k).current) u φ i (Ici 0) →
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored s.1 s.2 →
      ¬∃ φ₁ i₁, (∀ k, Netlist.clampVoltage φ₁ k ∈ (R k).interior (m k)) ∧
        Tendsto φ atTop (𝓝 φ₁) ∧ Tendsto i atTop (𝓝 i₁) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hR⟩, hinst⟩, hrate⟩ := h
  obtain ⟨S⟩ :=
    ClampLoopCert.nonempty_coordinates hc (fun k => (R k).lipschitzWith_current.continuous) u
  filter_upwards [Netlist.ae_notMem_of_volume_eq_zero S.surjective_state
    (ClampLoopCert.volume_mode_eq_zero hR hinst hrate S.f S.e)]
    with s hs φ i hφ h₀ ⟨φ₁, i₁, hm, hφ₁, hi₁⟩
  have hlim := (S.state.continuous_of_finiteDimensional.tendsto _).comp (hφ₁.prodMk_nhds hi₁)
  have hφX : φ₁ = S.potentials (S.state (φ₁, i₁)) := tendsto_nhds_unique hφ₁
    (((S.continuous_potentials.tendsto _).comp hlim).congr' ((eventually_ge_atTop 0).mono
      fun t ht => (S.eq_of_isClippedTrajectoryOn φ i hφ t ht).1.symm))
  refine hs ⟨_, by rw [S.state_eq_ofStored, h₀, ← S.state_eq_ofStored],
    S.hasDerivWithinAt_state φ i hφ, S.state (φ₁, i₁), fun k => ?_, hlim⟩
  rw [← S.clampVoltage_potentials, ← hφX]
  exact hm k

end UnstableModeCert

/-! ### No rest state in any combination of states -/

/-- Untrusted data about the rest states with the clamps in given states: there is none, or none
that is stable. -/
structure ModeRestCert where
  /-- One row `y` for each clamp. The products of these rows and the state matrix of the states are
  the voltage rows of the clamps, so the clamp voltages at rest are determined. -/
  Y : List (List ℚ)
  /-- A growing mode, needed only if these voltages are inside the states: the symmetric matrix of
  the instability certificate, and the certificate. -/
  growing : Option (List (List ℚ) × InstabilityCert)

/-- An untrusted certificate that almost no trajectory of a circuit with supply rails comes to
rest. -/
structure NoRestCert extends ClampLoopCert where
  /-- Node potentials, then branch currents, of the circuit at rest with the clamp currents `w₀`.
  This need not be a rest state of the circuit with the rails. -/
  z₀ : List ℚ
  /-- The clamp currents of `z₀`. -/
  w₀ : List ℚ
  /-- The data for every combination of states. -/
  modes : List (List RailMode × ModeRestCert)

namespace NoRestCert

variable (cert : NoRestCert) (c : Netlist) (K : List Clamp) (R : Fin K.length → Rails)

/-- The voltage of clamp `k` in `z₀`. -/
@[expose] def voltage (k : Fin K.length) : ℚ :=
  (c.withClamps K).nodeVoltage cert.z₀ K[k].pos K[k].neg

/-- The voltages at which the clamps are at rest in the states `m`. -/
@[expose] def restVoltage (m : Fin K.length → RailMode) (Y : List (List ℚ)) (k : Fin K.length) :
    ℚ :=
  cert.voltage c K k + (rowsMulVec K.length cert.dec.k Y (rowsMulVec cert.dec.k K.length
    (cert.model c K).B (List.ofFn fun k => (R k).slope (m k) * cert.voltage c K k +
      (R k).offset (m k) - cert.w₀.getD k 0))).getD k 0

/-- Whether `r` shows that the circuit has no rest state with the clamps in the states `m`, or that
it has a growing mode there and no rest state at a rail. -/
@[expose] def checkMode (m : Fin K.length → RailMode) (r : ModeRestCert) : Bool :=
  (rowsMul K.length cert.dec.k cert.dec.k r.Y (cert.modeRows c K fun k => (R k).slope (m k)) ==
    List.ofFn fun k : Fin K.length => List.ofFn fun j : Fin cert.dec.k =>
      rowsEntry (cert.model c K).C k j) &&
  ((List.finRange K.length).any (fun k =>
      (R k).isOutside (cert.restVoltage c K R m r.Y k) (m k)) ||
    (List.finRange K.length).all (fun k =>
      (R k).isInside (cert.restVoltage c K R m r.Y k) (m k)) &&
    match r.growing with
    | none => false
    | some (P, inst) => inst.check cert.dec.k (cert.modeRows c K fun k => (R k).slope (m k)) P &&
        0 < inst.rate)

/-- Whether `cert` is accepted for the circuit `c` with the clamps `K`, whose laws are those of the
rails `R`, and the constant input values `u`. A rest state at a rail, and a combination of states
that does not determine the clamp voltages, are rejected. -/
@[expose] def check (u : List ℚ) : Bool :=
  let c' := c.withClamps K
  cert.toClampLoopCert.check c K && (List.finRange K.length).all (fun k => (R k).check) &&
    isEquilibriumSparse c'.size c'.fSparse (c'.sourceList fun j =>
      if j < c.inputs then u.getD j 0 else cert.w₀.getD (j - c.inputs) 0) cert.z₀ &&
    decide (∀ m : Fin K.length → RailMode, (match cert.modes.lookup (List.ofFn m) with
      | none => false
      | some r => cert.checkMode c K R m r) = true)

variable {cert c K R}

/-- The clamp voltages of a rest state in the states `m` are those of `restVoltage`. -/
private theorem eq_restVoltage (hR : ∀ k, (R k).check = true) {m : Fin K.length → RailMode}
    {Y : List (List ℚ)}
    (hY : rowsMul K.length cert.dec.k cert.dec.k Y (cert.modeRows c K fun k => (R k).slope (m k)) =
      List.ofFn fun k : Fin K.length => List.ofFn fun j : Fin cert.dec.k =>
        rowsEntry (cert.model c K).C k j)
    {f : Fin cert.dec.k → ℝ} {e : Fin K.length → ℝ} {x₀ x : Fin cert.dec.k → ℝ}
    (hx₀ : (cert.model c K).toSystem.A *ᵥ x₀ + (cert.model c K).toSystem.B *ᵥ
      (fun k : Fin K.length => ((cert.w₀.getD k 0 : ℚ) : ℝ)) + f = 0)
    (hv₀ : ∀ k, (cert.voltage c K k : ℝ) = e k - ((cert.model c K).toSystem.C *ᵥ x₀) k)
    (hx : field (cert.model c K).toSystem.A (cert.model c K).toSystem.B
      (cert.model c K).toSystem.C (fun k => (R k).current) f e x = 0)
    (hm : ∀ k, e k - ((cert.model c K).toSystem.C *ᵥ x) k ∈ closure ((R k).interior (m k)))
    (k : Fin K.length) :
    e k - ((cert.model c K).toSystem.C *ᵥ x) k = cert.restVoltage c K R m Y k := by
  set A := (cert.model c K).toSystem.A
  set B := (cert.model c K).toSystem.B with hB
  set C := (cert.model c K).toSystem.C with hC
  set γ : Fin K.length → ℚ := fun k => (R k).slope (m k)
  let h : Fin K.length → ℝ := fun k => γ k * cert.voltage c K k + (R k).offset (m k) -
    ((cert.w₀.getD k 0 : ℚ) : ℝ)
  have hw : (fun k => (R k).current (e k - (C *ᵥ x) k)) = h +
      (fun k : Fin K.length => ((cert.w₀.getD k 0 : ℚ) : ℝ)) -
        (diagonal (fun k => (γ k : ℝ)) * C) *ᵥ (x - x₀) := by
    funext k
    simp only [Rails.current_eq_of_mem (hR k) (hm k), Pi.sub_apply, Pi.add_apply, h, hv₀,
      ← mulVec_mulVec, mulVec_diagonal, mulVec_sub]
    ring
  have hM : (A - B * (diagonal (fun k => (γ k : ℝ)) * C)) *ᵥ (x - x₀) = -(B *ᵥ h) := by
    rw [field, hw, ← hx₀] at hx
    simp only [mulVec_sub, mulVec_add, sub_mulVec, ← mulVec_mulVec] at hx ⊢
    rw [← sub_eq_zero] at hx ⊢
    rw [← hx]
    abel
  have hCY : C = realOfRows K.length cert.dec.k Y *
      (A - B * (diagonal (fun k => (γ k : ℝ)) * C)) := by
    rw [← ClampLoopCert.ofLists_modeRows γ]
    refine Eq.trans ?_ (realOfRows_mul K.length cert.dec.k cert.dec.k Y _).symm
    rw [hY]
    ext k j
    simp [realOfRows, hC, ofLists_apply, ofList_apply, rowsEntry, RatLTI.toSystem,
      List.getD_eq_getElem?_getD]
  have hCx : C *ᵥ (x - x₀) = -(realOfRows K.length cert.dec.k Y *ᵥ (B *ᵥ h)) := by
    rw [← mulVec_neg, ← hM, mulVec_mulVec, ← hCY]
  have hh : realOfList cert.dec.k (rowsMulVec cert.dec.k K.length (cert.model c K).B
      (List.ofFn fun k => (R k).slope (m k) * cert.voltage c K k + (R k).offset (m k) -
        cert.w₀.getD k 0)) = B *ᵥ h := by
    rw [← realOfRows_mulVec]
    refine congrArg (B *ᵥ ·) (funext fun k => ?_)
    simp [realOfList, ofList_apply, h, γ, List.getD_eq_getElem?_getD]
  have := congrFun hCx k
  rw [mulVec_sub, Pi.sub_apply, Pi.neg_apply] at this
  rw [restVoltage, Rat.cast_add, cast_getD_rowsMulVec, hv₀, hh]
  linarith

/-- For almost every start, no solution of the system converges to a rest state in the states `m`,
or at their ends. -/
private theorem ae_not_tendsto_mode (hR : ∀ k, (R k).check = true) {m : Fin K.length → RailMode}
    {r : ModeRestCert} (hm : cert.checkMode c K R m r = true) {f : Fin cert.dec.k → ℝ}
    {e : Fin K.length → ℝ} {x₀ : Fin cert.dec.k → ℝ}
    (hx₀ : (cert.model c K).toSystem.A *ᵥ x₀ + (cert.model c K).toSystem.B *ᵥ
      (fun k : Fin K.length => ((cert.w₀.getD k 0 : ℚ) : ℝ)) + f = 0)
    (hv₀ : ∀ k, (cert.voltage c K k : ℝ) = e k - ((cert.model c K).toSystem.C *ᵥ x₀) k)
    {X : ((Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)) →ₗ[ℝ]
      Fin cert.dec.k → ℝ} (hX : Function.Surjective X) :
    ∀ᵐ s, ∀ x : ℝ → Fin cert.dec.k → ℝ, x 0 = X s →
      IsIntegralCurveOn x (fun _ => field (cert.model c K).toSystem.A (cert.model c K).toSystem.B
        (cert.model c K).toSystem.C (fun k => (R k).current) f e) (Ici 0) →
      ∀ z, field (cert.model c K).toSystem.A (cert.model c K).toSystem.B
          (cert.model c K).toSystem.C (fun k => (R k).current) f e z = 0 →
        (∀ k, e k - ((cert.model c K).toSystem.C *ᵥ z) k ∈ closure ((R k).interior (m k))) →
        ¬Tendsto x atTop (𝓝 z) := by
  rw [checkMode, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true] at hm
  obtain ⟨hY, hout | ⟨hin, hgrow⟩⟩ := hm
  · refine .of_forall fun s x _ _ z hz hzm _ => ?_
    obtain ⟨k, -, hk⟩ := List.any_eq_true.1 hout
    exact Rails.notMem_closure_of_isOutside (hR k) hk
      (eq_restVoltage hR hY hx₀ hv₀ hz hzm k ▸ hzm k)
  · split at hgrow
    · simp at hgrow
    rw [Bool.and_eq_true, decide_eq_true_eq] at hgrow
    filter_upwards [Netlist.ae_notMem_of_volume_eq_zero hX
      (ClampLoopCert.volume_mode_eq_zero hR hgrow.1 hgrow.2 f e)]
      with s hs x hx₁ hx z hz hzm hlim
    refine hs ⟨x, hx₁, hx, z, fun k => ?_, hlim⟩
    rw [eq_restVoltage hR hY hx₀ hv₀ hz hzm k]
    exact Rails.mem_interior_of_isInside (List.all_eq_true.1 hin k (List.mem_finRange k))

/-- What an accepted `z₀` proves. -/
private theorem exists_reference {u : List ℚ} (h : cert.check c K R u = true) :
    (c.withClamps K).mna.F *ᵥ realOfList _ cert.z₀ + (c.withClamps K).mna.G *ᵥ
      (Fin.append (fun j => (u.getD j 0 : ℝ)) fun k => ((cert.w₀.getD k 0 : ℚ) : ℝ) :
        Fin (c.inputs + K.length) → ℝ) + (c.withClamps K).mna.b = 0 := by
  simp only [check, Bool.and_eq_true] at h
  have hz : (c.withClamps K).mna.F *ᵥ realOfList _ cert.z₀ +
      realOfList _ ((c.withClamps K).sourceList _) = 0 := isEquilibrium_of_isEquilibriumSparse
    (S := { (c.withClamps K).mna with b := realOfList _ ((c.withClamps K).sourceList _) })
    Netlist.mna_F_eq rfl h.1.2
  rw [Netlist.realOfList_sourceList, ← add_assoc] at hz
  rw [← hz]
  congr 3
  refine funext (Fin.addCases (m := c.inputs) (fun j => ?_) fun k => ?_)
  · exact (Fin.append_left _ _ j).trans (by simp)
  · exact (Fin.append_right _ _ k).trans (by simp)

/-- **Almost no trajectory comes to rest.** Let the certificate be accepted. For almost every choice
of node potentials and branch currents, the charges and fluxes of a trajectory on `[0, ∞)` that
starts with theirs have no limit at all. The trajectory may oscillate or grow for ever. "Almost
every" does not decide any one start, such as all zeros. -/
theorem ae_not_tendsto_of_check {u : List ℚ} (h : cert.check c K R u = true) :
    ∀ᵐ s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ), ∀ φ i,
      c.IsClippedTrajectoryOn K (fun k => (R k).current) (fun j => (u.getD j 0 : ℝ)) φ i (Ici 0) →
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored s.1 s.2 →
      ¬∃ q, Tendsto (fun t => (c.withClamps K).stored (φ t) (i t)) atTop (𝓝 q) := by
  have hz := exists_reference h
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hR⟩, -⟩, hall⟩ := h
  obtain ⟨S⟩ :=
    ClampLoopCert.nonempty_coordinates hc (fun k => (R k).lipschitzWith_current.continuous)
      fun j => (u.getD j 0 : ℝ)
  obtain ⟨x₀, hx₀, hv₀⟩ := S.exists_state_eq _ _ hz
  replace hv₀ k : (cert.voltage c K k : ℝ) = S.e k - ((cert.model c K).toSystem.C *ᵥ x₀) k :=
    (Netlist.nodeVoltage_cast (c := c.withClamps K) cert.z₀ _ _).symm.trans (hv₀ k)
  obtain ⟨Kf, hf⟩ := Cslib.ForMathlib.ClippedFeedback.exists_lipschitzWith_field
    (A := (cert.model c K).toSystem.A)
    (B := (cert.model c K).toSystem.B) (C := (cert.model c K).toSystem.C)
    fun k => (R k).lipschitzWith_current
  have key (m : Fin K.length → RailMode) := by
    have hm := hall m
    split at hm
    · simp at hm
    exact ae_not_tendsto_mode hR hm hx₀ hv₀ S.surjective_state
  filter_upwards [ae_all_iff.2 key] with s hs φ i hφ h₀ ⟨q, hq⟩
  have hx := S.hasDerivWithinAt_state φ i hφ
  have hlim : Tendsto (fun t => S.state (φ t, i t)) atTop (𝓝 (S.ofStored q)) := by
    simpa only [S.state_eq_ofStored, Function.comp_def] using
      (S.continuous_ofStored.tendsto q).comp hq
  choose m hm using fun k => Rails.exists_mem_closure (hR k)
    (S.e k - ((cert.model c K).toSystem.C *ᵥ S.ofStored q) k)
  refine hs m _ (by rw [S.state_eq_ofStored, h₀, ← S.state_eq_ofStored]) hx (S.ofStored q) ?_ hm
    hlim
  obtain ⟨y, hy₀, hy⟩ :=
    Cslib.ForMathlib.exists_isIntegralCurve_of_lipschitzWith hf (S.state (φ 0, i 0))
  exact hy.apply_eq_zero_of_tendsto hf.continuous (hlim.congr' ((eventually_ge_atTop 0).mono
    fun t ht => (IsIntegralCurveOn.eqOn_Ici hf hx (hy.isIntegralCurveOn _)
      hy₀.symm) ht))

/-- **A trajectory without a limit starts near every start.** Let the certificate be accepted.
Within every distance `ε > 0`, in the charges and fluxes, of every choice of node potentials `φ₀`
and branch currents `i₀` there starts a trajectory on `[0, ∞)` whose charges and fluxes have no
limit. So `ae_not_tendsto_of_check` is not a statement about circuits without trajectories. -/
theorem exists_not_tendsto_of_check {u : List ℚ} (h : cert.check c K R u = true)
    (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin (c.withClamps K).branches.length → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ i,
      c.IsClippedTrajectoryOn K (fun k => (R k).current) (fun j => (u.getD j 0 : ℝ)) φ i (Ici 0) ∧
      dist ((c.withClamps K).stored (φ 0) (i 0)) ((c.withClamps K).stored φ₀ i₀) < ε ∧
      ¬∃ q, Tendsto (fun t => (c.withClamps K).stored (φ t) (i t)) atTop (𝓝 q) := by
  obtain ⟨s, hs, hnear⟩ := (Measure.dense_of_ae (ae_not_tendsto_of_check h)).inter_nhds_nonempty
    (((Netlist.continuous_stored (c.withClamps K)).tendsto (φ₀, i₀)).eventually
      (Metric.ball_mem_nhds _ hε))
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨φ, i, hφ, h₀⟩ := ClampLoopCert.exists_trajectory_of_check h.1.1.1
    (fun k => (R k).lipschitzWith_current) (fun j => (u.getD j 0 : ℝ)) s.1 s.2
  exact ⟨φ, i, hφ, h₀ ▸ hnear, hs φ i hφ h₀⟩

/-- **Consistency with `SeveralClampsCert`.** If the rails conduct at least as well as the clamps
`K` ask for, the two checkers never both accept the circuit: a circuit that almost never comes to
rest does not recover from every start. -/
theorem check_eq_false {settle : SeveralClampsCert} {u : List ℚ}
    (hG : ∀ k : Fin K.length, K[k].conductance ≤ (R k).conductance)
    (h : settle.check c K = true) : cert.check c K R u = false := by
  refine Bool.eq_false_iff.2 fun hf => ?_
  obtain ⟨φ, i, hφ, -, hn⟩ := exists_not_tendsto_of_check hf 0 0 one_pos
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hf
  obtain ⟨φ₁, i₁, -, hlim⟩ := SeveralClampsCert.exists_steady_of_check h
    (fun k => Rails.isClippingLaw_current (hf.1.1.2 k) (hG k)) fun j => (u.getD j 0 : ℝ)
  obtain ⟨h₁, h₂⟩ := hlim φ i hφ
  exact hn ⟨_, ((Netlist.continuous_stored (c.withClamps K)).tendsto (φ₁, i₁)).comp
    (h₁.prodMk_nhds h₂)⟩

end NoRestCert

end Cslib.Electrical
