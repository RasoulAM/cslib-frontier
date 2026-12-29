/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ClampedNetlistRefutation
public import CslibFrontier.Languages.Electrical.SeveralClamps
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

## What is not claimed

* "Almost every" is in the sense of Lebesgue measure on the starts. It does not decide any one
  start, such as the state in which all charges and fluxes are zero.
* The trajectories may come to rest with the clamps in other states, oscillate, or grow for ever.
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
  deriving DecidableEq, Repr

namespace Rails

variable (R : Rails)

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
private def offset : RailMode → ℚ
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

/-- The field of the system is Lipschitz when the laws of the clamps are. -/
private theorem exists_lipschitzWith_field {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {g : m → ℝ → ℝ} {L : m → ℝ≥0}
    (hg : ∀ k, LipschitzWith (L k) (g k)) (f : n → ℝ) (e : m → ℝ) :
    ∃ Kf, LipschitzWith Kf (field A B C g f e) := by
  let LA := A.mulVecLin.toContinuousLinearMap
  let LB := B.mulVecLin.toContinuousLinearMap
  let LC := C.mulVecLin.toContinuousLinearMap
  have hw : LipschitzWith (Finset.univ.sup L * ‖LC‖₊) fun x k => g k (e k - LC x k) := by
    refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun k => ?_
    refine ((hg k).dist_le_mul _ _).trans ?_
    rw [dist_sub_left, NNReal.coe_mul, mul_assoc]
    refine mul_le_mul (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ k))) ?_ dist_nonneg
      (NNReal.coe_nonneg _)
    exact (dist_le_pi_dist _ _ k).trans (LC.lipschitzWith.dist_le_mul x y)
  exact ⟨_, (LA.lipschitzWith.add (LB.lipschitzWith.comp hw)).add (LipschitzWith.const f)⟩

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
  obtain ⟨Kf, hf⟩ := exists_lipschitzWith_field (A := (cert.model c K).toSystem.A)
    (B := (cert.model c K).toSystem.B) (C := (cert.model c K).toSystem.C)
    (fun k => (R k).lipschitzWith_current) f e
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

end Cslib.Electrical
