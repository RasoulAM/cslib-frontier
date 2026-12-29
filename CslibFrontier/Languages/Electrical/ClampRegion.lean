/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ClippedFeedbackRegionCertificate
public import CslibFrontier.Languages.Electrical.CircuitState
public import CslibFrontier.Languages.Electrical.DCCertificate
public import CslibFrontier.Languages.Electrical.Rails
public import CslibFrontier.Languages.Electrical.SeveralClamps
public import CslibFrontier.Languages.Electrical.SignalRange
import Mathlib.Data.List.Sections

/-!
# Circuits that recover from a stated set of starts

`CslibFrontier.Languages.Electrical.SeveralClamps` proves recovery from every start, for rails that
are not stated. Many circuits do not have that property: they latch, or run away once they clip.
Here the clamps have stated rails, and the circuit recovers from a **stated set of starts**.

The clamps are `Cslib.Electrical.Rails`: no current between `lo` and `hi`, and beyond them a current
of the sign of the excess, at most `conductance` times the excess. So `conductance` is the
**greatest** conductance, and a law need not be the one of `Rails.current`. The inputs are constant,
and the steady state has every clamp voltage between its rails.

## The starts

A start is given by the capacitor charges and inductor fluxes, and the certificate lists finitely
many corners (potentials and currents, of which only the charges and fluxes matter):

* `ClampRegionCert.recovers_of_check`: from every start in the convex hull of the corners;
* `ClampRegionCert.recovers_of_ranges`: from every start with each charge and flux in a range, if
  all corners of the ranges are listed. **Power-on** is the case of ranges that are zero;
* `ClampRegionCert.recovers_of_rests`: after a **step of the inputs**, from every steady state for
  constant inputs in stated ranges that has every clamp voltage between its rails, or at one.

In each case there is a trajectory from the start, for locally Lipschitz laws, and every trajectory
from it converges to the steady state, a trajectory with every clamp voltage between its rails
(`ClampRegionCert.isClippedTrajectoryOn_rest`). Nothing is said about other starts, nor about how
long recovery takes.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib (IsRailLaw)
open Cslib.ForMathlib.ClippedFeedback (field regionStorage regionBound
  regionStorage_le_one_of_mem_convexHull)

namespace Cslib.Electrical

/-! ### The certificate -/

/-- An untrusted certificate that a circuit with several clamps recovers from a set of starts. -/
structure ClampRegionCert extends ClampLoopCert where
  /-- The certificate of the region, for the linear system seen by the clamps. -/
  region : ClipRegionCert
  /-- The steady state: node potentials, then branch currents, with one zero per clamp. -/
  rest : List ℚ
  /-- The corners of the set of starts, as node potentials, then branch currents. Only their
  charges and fluxes matter. -/
  corners : List (List ℚ)

namespace ClampRegionCert

variable (cert : ClampRegionCert) (c : Netlist) (K : List Clamp) (R : Fin K.length → Rails)

/-- The potentials and currents in a list. -/
@[expose] noncomputable def unknowns (s : List ℚ) :
    (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ) :=
  (fun j => realOfList (c.withClamps K).size s (Fin.castAdd (c.withClamps K).branches.length j),
    fun b => realOfList (c.withClamps K).size s (Fin.natAdd (c.withClamps K).nodes b))

/-- The state of the decoupling, from potentials and currents. -/
@[expose] def state (s : List ℚ) : List ℚ :=
  List.ofFn fun i : Fin cert.dec.k => sparseDotDense (cert.dec.Uᵢ.getD i []) s

/-- The distance of the state at `s` from the steady state. -/
@[expose] def offset (s : List ℚ) : List ℚ :=
  List.zipWith (· - ·) (cert.state s) (cert.state cert.rest)

/-- The distance of the steady voltage of clamp `k` from the nearer rail. -/
@[expose] def distance (k : Fin K.length) : ℚ :=
  let v := c.nodeVoltage cert.rest K[k].pos K[k].neg
  min (v - (R k).lo) ((R k).hi - v)

/-- The voltage of clamp `k` beyond its rails, at the distance `x` from the steady state. -/
@[expose] def excess (x : List ℚ) (k : Fin K.length) : ℚ :=
  let v := c.nodeVoltage cert.rest K[k].pos K[k].neg -
    rowDot (((cert.model c K).C.getD k []).take cert.dec.k) x
  max 0 (max (v - (R k).hi) ((R k).lo - v))

/-- An upper bound for the storage at the distance `x` from the steady state. -/
@[expose] def level (x : List ℚ) : ℚ :=
  quadForm cert.dec.k cert.region.P x +
    ((List.finRange K.length).map fun k : Fin K.length =>
      cert.region.energy.getD k 0 * (R k).conductance * cert.excess c K R x k ^ 2).sum

/-- The inputs `u` of the circuit and no clamp currents. -/
@[expose] def inputs (u : List ℚ) : List ℚ :=
  List.ofFn fun j : Fin (c.inputs + K.length) => if (j : ℕ) < c.inputs then u.getD j 0 else 0

/-- Whether `s` lists a steady state of the circuit for the constant inputs `u` when no clamp
acts. -/
@[expose] def isRest (u s : List ℚ) : Bool :=
  let c' := c.withClamps K
  s.length == c'.size && isEquilibriumRows c'.size c'.fRows (c'.dcForcing (inputs c K u)) s

/-- **The checker**, for the constant inputs `u` and clamps with the rails `R`. -/
@[expose] def check (u : List ℚ) : Bool :=
  cert.toClampLoopCert.check c K && (List.finRange K.length).all (fun k => (R k).check) &&
    isRest c K u cert.rest &&
    cert.region.check (cert.model c K) (List.ofFn fun k => 1 / (R k).conductance)
      (List.ofFn fun k => cert.distance c K R k) &&
    cert.corners.all fun s =>
      s.length == (c.withClamps K).size && decide (cert.level c K R (cert.offset s) ≤ 1)

/-! ### The numbers of the checker as real numbers -/

variable {cert c K R}

private theorem cast_nodeVoltage (s : List ℚ) (k : Fin K.length) :
    ((c.nodeVoltage s K[k].pos K[k].neg : ℚ) : ℝ) = Netlist.clampVoltage (unknowns c K s).1 k :=
  (Netlist.nodeVoltage_cast (c := c.withClamps K) s _ _).symm

private theorem append_unknowns (s : List ℚ) :
    (Fin.append (unknowns c K s).1 (unknowns c K s).2 : Fin (c.withClamps K).size → ℝ) =
      realOfList (c.withClamps K).size s :=
  Fin.append_castAdd_natAdd (f := (realOfList (c.withClamps K).size s :
    Fin ((c.withClamps K).nodes + (c.withClamps K).branches.length) → ℝ))

private theorem realOfList_state {s : List ℚ} (hs : s.length = (c.withClamps K).size) :
    realOfList cert.dec.k (cert.state s) =
      realOfSparse cert.dec.k (c.withClamps K).size cert.dec.Uᵢ *ᵥ
        (Fin.append (unknowns c K s).1 (unknowns c K s).2 : Fin (c.withClamps K).size → ℝ) := by
  rw [append_unknowns]
  funext i
  have : (cert.state s).getD i 0 = sparseDotDense (cert.dec.Uᵢ.getD i []) s := by
    simp [state, List.getD_eq_getElem?_getD]
  rw [realOfList, ofList_apply, this, sparseDotDense_eq hs.le]
  simp [mulVec, dotProduct, realOfSparse, ofSparse_apply, realOfList, ofList_apply]

private theorem realOfList_offset (s : List ℚ) : realOfList cert.dec.k (cert.offset s) =
    realOfList cert.dec.k (cert.state s) - realOfList cert.dec.k (cert.state cert.rest) := by
  funext i
  simp [offset, state, realOfList, ofList_apply, List.getD_eq_getElem?_getD]

private theorem cast_level (x : List ℚ) : ((cert.level c K R x : ℚ) : ℝ) =
    regionBound (cert.model c K).toSystem.C
      ((ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ))
      (fun k => ((cert.region.energy.getD k 0 : ℚ) : ℝ))
      (fun k => ((1 / (R k).conductance : ℚ) : ℝ)) (fun k => (R k).lo) (fun k => (R k).hi)
      (fun k => (c.nodeVoltage cert.rest K[k].pos K[k].neg : ℚ)) (realOfList cert.dec.k x) := by
  have hC (k : Fin K.length) :
      ((rowDot (((cert.model c K).C.getD k []).take cert.dec.k) x : ℚ) : ℝ) =
        ((cert.model c K).toSystem.C *ᵥ realOfList cert.dec.k x) k := by
    rw [cast_rowDot_take]
    simp [mulVec, dotProduct, RatLTI.toSystem, ofLists_apply, ofList_apply, realOfList]
  rw [level, regionBound, Rat.cast_add, cast_quadForm, ← List.ofFn_eq_map, List.sum_ofFn,
    Rat.cast_sum]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => ?_)
  simp only [excess, Rat.cast_mul, Rat.cast_pow, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, hC,
    Rat.cast_div, Rat.cast_one, div_div_eq_mul_div, div_one]

/-! ### Recovery -/

/-- The inputs of the clamped circuit when no clamp acts. -/
private theorem realOfList_inputs (u : List ℚ) :
    realOfList (c.withClamps K).inputs (inputs c K u) =
      Fin.append (realOfList c.inputs u) (0 : Fin K.length → ℝ) := by
  have key (i : Fin (c.inputs + K.length)) : realOfList (c.withClamps K).inputs (inputs c K u) i =
      ((if (i : ℕ) < c.inputs then u.getD i 0 else 0 : ℚ) : ℝ) :=
    congrArg _ ((ofList_apply _ _ _).trans (by simp [inputs, List.getD_eq_getElem?_getD]))
  refine funext (Fin.addCases (m := c.inputs) (fun j => ?_) fun k => ?_)
  · refine (key _).trans (Eq.trans ?_ (Fin.append_left _ _ j).symm)
    simp [realOfList, ofList_apply]
  · refine (key _).trans (Eq.trans ?_ (Fin.append_right _ _ k).symm)
    simp

/-- The equations of a steady state in which no clamp acts, for the inputs `w`. -/
private def IsRestAt (c : Netlist) (K : List Clamp) (w : Fin c.inputs → ℝ)
    (s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)) : Prop :=
  (c.withClamps K).mna.F *ᵥ (Fin.append s.1 s.2 : Fin (c.withClamps K).size → ℝ) +
    (c.withClamps K).mna.G *ᵥ (Fin.append w (0 : Fin K.length → ℝ) :
      Fin (c.withClamps K).inputs → ℝ) + (c.withClamps K).mna.b = 0

private theorem isRestAt_of_isRest {u s : List ℚ} (h : isRest c K u s = true) :
    IsRestAt c K (realOfList c.inputs u) (unknowns c K s) := by
  simp only [isRest, Bool.and_eq_true] at h
  have := isEquilibrium_of_isEquilibriumRows (m := 0) (E := []) (G := []) h.2
  rw [IsRestAt, append_unknowns, ← realOfList_inputs, add_assoc, Netlist.forcing_cast]
  exact this

/-- A steady state between the rails is a constant trajectory. -/
private theorem IsRestAt.isClippedTrajectoryOn (hc : (c.withClamps K).check = true)
    {g : Fin K.length → ℝ → ℝ} {w : Fin c.inputs → ℝ}
    {s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)}
    (h : IsRestAt c K w s) (hg : ∀ k, g k (Netlist.clampVoltage s.1 k) = 0) :
    c.IsClippedTrajectoryOn K g w (fun _ => s.1) (fun _ => s.2) (Ici 0) := by
  have h₀ : (fun k => g k (Netlist.clampVoltage s.1 k)) = 0 := funext hg
  have := Netlist.isTrajectoryOn_const_of_residual_eq_zero hc (uniqueDiffOn_Ici 0) h
  rw [← h₀, show (fun j => (Fin.append s.1 s.2 : Fin (c.withClamps K).size → ℝ) (Fin.castAdd _ j)) =
    s.1 from funext (Fin.append_left _ _), show (fun b => (Fin.append s.1 s.2 :
      Fin (c.withClamps K).size → ℝ) (Fin.natAdd _ b)) = s.2 from funext (Fin.append_right _ _)]
    at this
  exact this

end ClampRegionCert

/-- **The circuit recovers from a start** to the potentials `φ₁` and currents `i₁`, with the clamp
laws `g` and constant inputs `u`. The start is given by the charges and fluxes of `φ₀` and `i₀`. If
the laws are locally Lipschitz, there is a trajectory on `[0, ∞)` from it, and every trajectory from
it converges. -/
@[expose] def Netlist.RecoversFrom (c : Netlist) (K : List Clamp) (g : Fin K.length → ℝ → ℝ)
    (u : Fin c.inputs → ℝ) (φ₁ : Fin c.nodes → ℝ)
    (i₁ : Fin (c.withClamps K).branches.length → ℝ) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamps K).branches.length → ℝ) : Prop :=
  ((∀ k, LocallyLipschitz (g k)) → ∃ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) ∧
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored φ₀ i₀) ∧
    ∀ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) →
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored φ₀ i₀ →
      Tendsto φ atTop (𝓝 φ₁) ∧ Tendsto i atTop (𝓝 i₁)

namespace ClampRegionCert

variable {cert : ClampRegionCert} {c : Netlist} {K : List Clamp} {R : Fin K.length → Rails}
  {u : List ℚ} {g : Fin K.length → ℝ → ℝ}

/-- The parts of the check. -/
private theorem facts (h : cert.check c K R u = true) :
    cert.toClampLoopCert.check c K = true ∧ (∀ k, (R k).check = true) ∧
      isRest c K u cert.rest = true ∧
      cert.region.check (cert.model c K) (List.ofFn fun k => 1 / (R k).conductance)
        (List.ofFn fun k => cert.distance c K R k) = true ∧
      ∀ s ∈ cert.corners, s.length = (c.withClamps K).size ∧
        cert.level c K R (cert.offset s) ≤ 1 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem exists_storage (h : cert.check c K R u = true) :
    ∃ δ, Cslib.ForMathlib.ClippedFeedback.IsRegionStorage (cert.model c K).toSystem.A
      (cert.model c K).toSystem.B (cert.model c K).toSystem.C
      ((ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ))
      ((ofLists K.length cert.dec.k cert.region.H).map ((↑) : ℚ → ℝ))
      (fun k => ((1 / (R k).conductance : ℚ) : ℝ)) (fun k => (cert.distance c K R k : ℝ))
      (fun k => ((cert.region.energy.getD k 0 : ℚ) : ℝ))
      (fun k => ((cert.region.sector.getD k 0 : ℚ) : ℝ)) δ := by
  simpa [List.getD_eq_getElem?_getD] using
    cert.region.exists_isRegionStorage_of_check (facts h).2.2.2.1

/-- The steady voltages keep the stated distance from the rails. -/
private theorem rest_mem (h : cert.check c K R u = true) (k : Fin K.length) :
    ((R k).lo : ℝ) + cert.distance c K R k ≤ c.nodeVoltage cert.rest K[k].pos K[k].neg ∧
      (c.nodeVoltage cert.rest K[k].pos K[k].neg : ℝ) + cert.distance c K R k ≤ (R k).hi ∧
      ((c.nodeVoltage cert.rest K[k].pos K[k].neg : ℚ) : ℝ) ∈ Icc ((R k).lo : ℝ) (R k).hi := by
  obtain ⟨δ, hδ⟩ := exists_storage h
  have h₀ := hδ.d_nonneg k
  have h₁ : cert.distance c K R k ≤ c.nodeVoltage cert.rest K[k].pos K[k].neg - (R k).lo :=
    min_le_left _ _
  have h₂ : cert.distance c K R k ≤ (R k).hi - c.nodeVoltage cert.rest K[k].pos K[k].neg :=
    min_le_right _ _
  have h₁' := (Rat.cast_le (K := ℝ)).2 h₁
  have h₂' := (Rat.cast_le (K := ℝ)).2 h₂
  push_cast at h₁' h₂'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The steady state** of the certificate is a constant trajectory for all laws of the clamps,
with every clamp voltage between its rails. -/
theorem isClippedTrajectoryOn_rest (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k)) :
    c.IsClippedTrajectoryOn K g (realOfList c.inputs u) (fun _ => (unknowns c K cert.rest).1)
        (fun _ => (unknowns c K cert.rest).2) (Ici 0) ∧
      ∀ k, Netlist.clampVoltage (unknowns c K cert.rest).1 k ∈ Icc ((R k).lo : ℝ) (R k).hi := by
  have hv k := (rest_mem h k).2.2
  simp only [cast_nodeVoltage] at hv
  have hc := (facts h).1
  simp only [ClampLoopCert.check, Bool.and_eq_true] at hc
  exact ⟨(isRestAt_of_isRest (facts h).2.2.1).isClippedTrajectoryOn hc.1.1.1.2
    fun k => (hg k).eq_zero _ (hv k), hv⟩

/-- The rows that give the state. -/
private noncomputable abbrev stateMatrix (cert : ClampRegionCert) (c : Netlist) (K : List Clamp) :
    Matrix (Fin cert.dec.k) (Fin (c.withClamps K).size) ℝ :=
  realOfSparse cert.dec.k (c.withClamps K).size cert.dec.Uᵢ

/-- Recovery from a start whose state is that of a point in the convex hull of the corners. -/
private theorem recovers_of_state_eq (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin (c.withClamps K).branches.length → ℝ}
    {s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)}
    (hs : s ∈ convexHull ℝ (unknowns c K '' {s | s ∈ cert.corners}))
    (hφ : stateMatrix cert c K *ᵥ (Fin.append φ₀ i₀ : Fin (c.withClamps K).size → ℝ) =
      stateMatrix cert c K *ᵥ (Fin.append s.1 s.2 : Fin (c.withClamps K).size → ℝ)) :
    c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
      (unknowns c K cert.rest).2 φ₀ i₀ := by
  obtain ⟨hloop, hR, hrest, hreg, hcorner⟩ := facts h
  obtain ⟨S⟩ :=
    ClampLoopCert.nonempty_coordinates hloop (fun k => (hg k).continuous) (realOfList c.inputs u)
  obtain ⟨δ, hst⟩ := exists_storage h
  -- the steady state
  set s₁ := unknowns c K cert.rest with hs₁
  have hrest₁ := (isClippedTrajectoryOn_rest h hg).1
  have hx₁ := S.hasDerivWithinAt_state _ _ hrest₁
  have hφ₁ := S.eq_of_isClippedTrajectoryOn _ _ hrest₁ 0 le_rfl
  set x₁ := S.state (s₁.1, s₁.2) with hx₁'
  have hfield : field (cert.model c K).toSystem.A (cert.model c K).toSystem.B
      (cert.model c K).toSystem.C g S.f S.e x₁ = 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hx₁ 0 le_rfl)
      (hasDerivWithinAt_const _ _ _)
  have he k : S.e k - ((cert.model c K).toSystem.C *ᵥ x₁) k =
      (c.nodeVoltage cert.rest K[k].pos K[k].neg : ℚ) := by
    rw [← S.clampVoltage_potentials, ← hφ₁.1, cast_nodeVoltage]
  have hd k : ((R k).lo : ℝ) + cert.distance c K R k ≤
      S.e k - ((cert.model c K).toSystem.C *ᵥ x₁) k ∧
      S.e k - ((cert.model c K).toSystem.C *ᵥ x₁) k + cert.distance c K R k ≤ (R k).hi := by
    rw [he]
    exact ⟨(rest_mem h k).1, (rest_mem h k).2.1⟩
  -- the start lies in the region
  have hstart : regionStorage (cert.model c K).toSystem.C
      ((ofLists cert.dec.k cert.dec.k cert.region.P).map ((↑) : ℚ → ℝ))
      (fun k : Fin K.length => ((cert.region.energy.getD k 0 : ℚ) : ℝ)) g S.e x₁
        (S.state (φ₀, i₀)) ≤ 1 := by
    refine regionStorage_le_one_of_mem_convexHull hst.posDef.posSemidef (fun k => ?_) hst.q_nonneg
      hg he (fun k => (rest_mem h k).2.2) (S := S.state '' (unknowns c K '' {s | s ∈ cert.corners}))
      ?_ ?_
    · simpa using Rails.conductance_pos (hR k)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨hlen, hle⟩ := hcorner v hv
      have hlen₁ : cert.rest.length = (c.withClamps K).size := by
        simp only [isRest, Bool.and_eq_true, beq_iff_eq] at hrest
        exact hrest.1
      have := (Rat.cast_le (K := ℝ)).2 hle
      rw [cast_level, realOfList_offset, realOfList_state hlen, realOfList_state hlen₁] at this
      rw [hx₁', S.state_eq_mulVec, ← Prod.mk.eta (p := unknowns c K v), S.state_eq_mulVec]
      simpa using this
    · rw [← LinearMap.image_convexHull, S.state_eq_mulVec, hφ, ← S.state_eq_mulVec]
      exact mem_image_of_mem _ hs
  refine ⟨fun hl => ?_, fun φ i hφi h₀ => ?_⟩
  · obtain ⟨x, hx₀, hx⟩ := hst.exists_solution hg hl hd hfield hstart
    exact ⟨_, _, S.isClippedTrajectoryOn x hx, by rw [hx₀, S.stored_state]⟩
  · have hr := S.eq_of_isClippedTrajectoryOn φ i hφi
    have hlim := hst.tendsto hg hd hfield (S.hasDerivWithinAt_state φ i hφi)
      (by rw [S.state_eq_ofStored, h₀, ← S.state_eq_ofStored]; exact hstart)
    rw [hφ₁.1, hφ₁.2]
    exact ⟨((S.continuous_potentials.tendsto x₁).comp hlim).congr'
      ((eventually_ge_atTop 0).mono fun t ht => (hr t ht).1.symm),
      ((S.continuous_currents.tendsto x₁).comp hlim).congr'
        ((eventually_ge_atTop 0).mono fun t ht => (hr t ht).2.symm)⟩

/-- **Recovery from the convex hull of the corners.** Let the certificate be accepted for the
constant inputs `u`. For all clamp laws with the stated rails and at most the stated conductances,
the circuit recovers from every start whose charges and fluxes lie in the convex hull of those of
the corners. -/
theorem recovers_of_check (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin (c.withClamps K).branches.length → ℝ}
    (hs : (c.withClamps K).stored φ₀ i₀ ∈ convexHull ℝ ((fun s => (c.withClamps K).stored
      (unknowns c K s).1 (unknowns c K s).2) '' {s | s ∈ cert.corners})) :
    c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
      (unknowns c K cert.rest).2 φ₀ i₀ := by
  let L := (Netlist.isLinearMap_stored (c.withClamps K)).mk' _
  rw [show (fun s => (c.withClamps K).stored (unknowns c K s).1 (unknowns c K s).2) ''
      {s | s ∈ cert.corners} = L '' (unknowns c K '' {s | s ∈ cert.corners}) from
    (image_image L (unknowns c K) _).symm, ← L.image_convexHull] at hs
  obtain ⟨s, hs, hst⟩ := hs
  obtain ⟨S⟩ := ClampLoopCert.nonempty_coordinates (facts h).1 (fun k => (hg k).continuous)
    (realOfList c.inputs u)
  refine recovers_of_state_eq h hg hs ?_
  exact (S.state_eq_mulVec φ₀ i₀).symm.trans ((S.state_eq_ofStored φ₀ i₀).trans
    ((congrArg S.ofStored hst.symm).trans
      ((S.state_eq_ofStored s.1 s.2).symm.trans (S.state_eq_mulVec s.1 s.2))))

/-! ### Ranges -/

/-- The corners of a list of ranges. A range of one value does not double their number. -/
@[expose] def rangeCorners (U : List SignalRange) : List (List ℚ) :=
  (U.map fun r => if r.lo = r.hi then [r.lo] else [r.lo, r.hi]).sections

/-- A point with each entry in its range lies in the convex hull of the corners. -/
private theorem mem_convexHull_rangeCorners {n : ℕ} {U : List SignalRange} (hU : U.length = n)
    {y : Fin n → ℝ} (hy : ∀ j : Fin n, y j ∈ (U.getD j default).toSet) :
    y ∈ convexHull ℝ (realOfList n '' {v | v ∈ rangeCorners U}) := by
  have h₁ : y ∈ convexHull ℝ (univ.pi fun j : Fin n =>
      ({((U.getD j default).lo : ℝ), ((U.getD j default).hi : ℝ)} : Set ℝ)) := by
    refine mem_convexHull_pi fun j _ => ?_
    have := hy j
    rw [convexHull_pair, segment_eq_Icc (this.1.trans this.2)]
    exact this
  refine convexHull_mono (fun x hx => ?_) h₁
  choose q hq using fun j : Fin n => show ∃ q : ℚ, q ∈ (if (U.getD j default).lo =
      (U.getD j default).hi then [(U.getD j default).lo]
        else [(U.getD j default).lo, (U.getD j default).hi]) ∧ (q : ℝ) = x j by
    rcases hx j (mem_univ j) with h | h
    · exact ⟨_, by split_ifs <;> simp, h.symm⟩
    · refine ⟨(U.getD j default).hi, ?_, h.symm⟩
      split_ifs with h'
      · exact List.mem_singleton.2 h'.symm
      · simp
  refine ⟨List.ofFn q, ?_, funext fun j => ?_⟩
  · subst hU
    refine List.mem_sections.2 (List.forall₂_iff_get.2 ⟨by simp, fun j h₁ h₂ => ?_⟩)
    have := (hq ⟨j, by simpa using h₁⟩).1
    simpa [List.getD_eq_getElem?_getD, show j < U.length by simpa using h₁] using this
  · simpa [realOfList, ofList_apply, List.getD_eq_getElem?_getD] using (hq j).2

/-- Whether the corners have all charges and fluxes that are corners of the ranges `Q`, one for
each branch of the clamped circuit. -/
@[expose] def checkRanges (cert : ClampRegionCert) (c : Netlist) (K : List Clamp)
    (Q : List SignalRange) : Bool :=
  let c' := c.withClamps K
  let stored := cert.corners.map fun s => (List.range c'.branches.length).map (c'.storedAt s)
  Q.length == c'.branches.length && (rangeCorners Q).all fun q => stored.contains q

private theorem realOfList_storedAt (s : List ℚ) : realOfList (c.withClamps K).branches.length
      ((List.range (c.withClamps K).branches.length).map ((c.withClamps K).storedAt s)) =
    (c.withClamps K).stored (unknowns c K s).1 (unknowns c K s).2 := by
  funext b
  refine Eq.trans ?_ (Netlist.stored_realOfList (c := c.withClamps K) s b).symm
  simp [realOfList, ofList_apply, List.getD_eq_getElem?_getD]

/-- **Recovery from ranges.** If the corners are those of the ranges `Q` as well, the circuit
recovers from every start with the charge or flux of each branch in its range. **Power-on** is the
case in which all ranges are zero. -/
theorem recovers_of_ranges (h : cert.check c K R u = true) {Q : List SignalRange}
    (hQ : cert.checkRanges c K Q = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {φ₀ : Fin c.nodes → ℝ} {i₀ : Fin (c.withClamps K).branches.length → ℝ}
    (hs : ∀ b : Fin (c.withClamps K).branches.length,
      (c.withClamps K).stored φ₀ i₀ b ∈ (Q.getD b default).toSet) :
    c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
      (unknowns c K cert.rest).2 φ₀ i₀ := by
  simp only [checkRanges, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
    List.mem_map] at hQ
  refine recovers_of_check h hg (convexHull_mono ?_ (mem_convexHull_rangeCorners hQ.1 hs))
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hQ.2 q hq
  exact ⟨s, hs, (realOfList_storedAt s).symm⟩

/-! ### Steps of the inputs -/

/-- Whether the corners are steady states between the rails for the corners `W` of the input
ranges `U`, in the same order. -/
@[expose] def checkRests (cert : ClampRegionCert) (c : Netlist) (K : List Clamp)
    (R : Fin K.length → Rails) (U : List SignalRange) : Bool :=
  let W := rangeCorners U
  U.length == c.inputs && W.length == cert.corners.length &&
    (W.zip cert.corners).all fun p => isRest c K p.1 p.2 && (List.finRange K.length).all fun k =>
      let v := c.nodeVoltage p.2 K[k].pos K[k].neg
      decide ((R k).lo ≤ v) && decide (v ≤ (R k).hi)

/-- For the state matrix of a region, `A z = 0` only at `z = 0`. -/
private theorem eq_of_mulVec_eq (h : cert.check c K R u = true) {x y : Fin cert.dec.k → ℝ}
    (hxy : (cert.model c K).toSystem.A *ᵥ x = (cert.model c K).toSystem.A *ᵥ y) : x = y := by
  obtain ⟨δ, hδ⟩ := exists_storage h
  have := hδ.rate_le (x - y) 0
  rw [mulVec_sub, hxy] at this
  simp only [sub_self, mulVec_zero, add_zero, dotProduct_zero, mul_zero, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero] at this
  have h₀ : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [hδ.δ_pos]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - y)]))

/-- Two steady states between the rails for the same inputs have the same state. -/
private theorem state_eq_of_rests (h : cert.check c K R u = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {w : Fin c.inputs → ℝ}
    {s t : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)}
    (hs : c.IsClippedTrajectoryOn K g w (fun _ => s.1) (fun _ => s.2) (Ici 0))
    (hs' : ∀ k, Netlist.clampVoltage s.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi)
    (ht : c.IsClippedTrajectoryOn K g w (fun _ => t.1) (fun _ => t.2) (Ici 0))
    (ht' : ∀ k, Netlist.clampVoltage t.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi) :
    stateMatrix cert c K *ᵥ (Fin.append s.1 s.2 : Fin (c.withClamps K).size → ℝ) =
      stateMatrix cert c K *ᵥ (Fin.append t.1 t.2 : Fin (c.withClamps K).size → ℝ) := by
  obtain ⟨S⟩ := ClampLoopCert.nonempty_coordinates (facts h).1 (fun k => (hg k).continuous) w
  have key (s : (Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ))
      (hs : c.IsClippedTrajectoryOn K g w (fun _ => s.1) (fun _ => s.2) (Ici 0))
      (hs' : ∀ k, Netlist.clampVoltage s.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi) :
      (cert.model c K).toSystem.A *ᵥ S.state (s.1, s.2) = -S.f := by
    have h₁ := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
      (S.hasDerivWithinAt_state _ _ hs 0 le_rfl) (hasDerivWithinAt_const _ _ _)
    have h₂ : (fun k => g k (S.e k - ((cert.model c K).toSystem.C *ᵥ S.state (s.1, s.2)) k)) = 0 :=
      funext fun k => by
        rw [← S.clampVoltage_potentials, ← (S.eq_of_isClippedTrajectoryOn _ _ hs 0 le_rfl).1]
        exact (hg k).eq_zero _ (hs' k)
    rw [field, h₂, mulVec_zero, add_zero] at h₁
    exact eq_neg_of_add_eq_zero_left h₁
  exact (S.state_eq_mulVec s.1 s.2).symm.trans ((eq_of_mulVec_eq h ((key s hs hs').trans
    (key t ht ht').symm)).trans (S.state_eq_mulVec t.1 t.2))

/-- Solutions of affine equations combine. -/
private theorem affine_combination {p q r : ℕ} {F : Matrix (Fin p) (Fin q) ℝ}
    {G : Matrix (Fin p) (Fin r) ℝ} {b₀ : Fin p → ℝ} {x x' : Fin q → ℝ} {y y' : Fin r → ℝ}
    (h : F *ᵥ x + G *ᵥ y + b₀ = 0) (h' : F *ᵥ x' + G *ᵥ y' + b₀ = 0) {a b : ℝ} (hab : a + b = 1) :
    F *ᵥ (a • x + b • x') + G *ᵥ (a • y + b • y') + b₀ = 0 := by
  funext j
  have h₁ := congrFun h j
  have h₂ := congrFun h' j
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h₁ h₂ ⊢
  linear_combination a * h₁ + b * h₂ - b₀ j * hab

/-- The steady states between the rails, with their inputs, form a convex set. -/
private theorem convex_rests (R : Fin K.length → Rails) :
    Convex ℝ {p : (Fin c.inputs → ℝ) ×
        ((Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)) |
      IsRestAt c K p.1 p.2 ∧
        ∀ k, Netlist.clampVoltage p.2.1 k ∈ Icc ((R k).lo : ℝ) (R k).hi} := by
  have hpot (φ φ' : Fin c.nodes → ℝ) (a b : ℝ) (p : ℕ) :
      potential (a • φ + b • φ') p = a * potential φ p + b * potential φ' p := by
    simp [potential_eq_sum, Finset.sum_add_distrib, Finset.mul_sum, ite_add_zero]
  rintro ⟨w, s⟩ ⟨hw, hs⟩ ⟨w', s'⟩ ⟨hw', hs'⟩ a b ha hb hab
  refine ⟨?_, fun k => ?_⟩
  · have happ {p q : ℕ} (x x' : Fin p → ℝ) (y y' : Fin q → ℝ) :
        Fin.append (a • x + b • x') (a • y + b • y') =
          a • Fin.append x y + b • Fin.append x' y' :=
      funext (Fin.addCases (fun j => by simp) fun j => by simp)
    have h₁ := happ s.1 s'.1 s.2 s'.2
    have h₂ := happ w w' (0 : Fin K.length → ℝ) 0
    simp only [smul_zero, add_zero] at h₂
    exact (congrArg₂ (fun x y => (c.withClamps K).mna.F *ᵥ x + (c.withClamps K).mna.G *ᵥ y +
      (c.withClamps K).mna.b) h₁ h₂).trans (affine_combination hw hw' hab)
  · have h₁ : Netlist.clampVoltage (a • s.1 + b • s'.1) k =
        a • Netlist.clampVoltage s.1 k + b • Netlist.clampVoltage s'.1 k := by
      simp only [Netlist.clampVoltage, hpot, smul_eq_mul]
      ring
    exact h₁ ▸ convex_Icc _ _ (hs k) (hs' k) ha hb hab

/-- **Recovery after a step of the inputs.** Let the corners be steady states for the corners of
the input ranges `U`. For all inputs `w` in these ranges there is a steady state with every clamp
voltage in the closed interval between its rails; and from every such state the circuit recovers
when the inputs step to `u`. A steady state with a clamp voltage beyond a rail is not covered, even
if the law carries no current there. -/
theorem recovers_of_rests (h : cert.check c K R u = true) {U : List SignalRange}
    (hU : cert.checkRests c K R U = true)
    (hg : ∀ k, IsRailLaw (1 / (R k).conductance : ℚ) (R k).lo (R k).hi (g k))
    {w : Fin c.inputs → ℝ} (hw : c.InputsWithin U w) :
    (∃ φ₀ i₀, c.IsClippedTrajectoryOn K g w (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧
      ∀ k, Netlist.clampVoltage φ₀ k ∈ Icc ((R k).lo : ℝ) (R k).hi) ∧
    ∀ φ₀ i₀, c.IsClippedTrajectoryOn K g w (fun _ => φ₀) (fun _ => i₀) (Ici 0) →
      (∀ k, Netlist.clampVoltage φ₀ k ∈ Icc ((R k).lo : ℝ) (R k).hi) →
      c.RecoversFrom K g (realOfList c.inputs u) (unknowns c K cert.rest).1
        (unknowns c K cert.rest).2 φ₀ i₀ := by
  simp only [checkRests, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq] at hU
  obtain ⟨⟨hlen, hlen'⟩, hrest⟩ := hU
  set T := (fun p : List ℚ × List ℚ => (realOfList c.inputs p.1, unknowns c K p.2)) ''
    {p | p ∈ (rangeCorners U).zip cert.corners}
  -- a steady state for `w` in the convex hull of the corners
  have hmem : w ∈ convexHull ℝ (LinearMap.fst ℝ _ _ '' T) := by
    refine convexHull_mono ?_ (mem_convexHull_rangeCorners hlen hw)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj' : j < ((rangeCorners U).zip cert.corners).length := by simp; omega
    exact ⟨_, ⟨_, List.getElem_mem hj', rfl⟩, by simp⟩
  rw [← LinearMap.image_convexHull] at hmem
  obtain ⟨⟨_, s⟩, hs, rfl⟩ := hmem
  obtain ⟨hs₁, hs₂⟩ := convexHull_min (t := _) (by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨isRestAt_of_isRest (hrest p hp).1, fun k => ?_⟩
    have := (hrest p hp).2 k
    rw [← cast_nodeVoltage]
    exact ⟨Rat.cast_le.2 this.1, Rat.cast_le.2 this.2⟩) (convex_rests (c := c) R) hs
  have hsc : s ∈ convexHull ℝ (unknowns c K '' {s | s ∈ cert.corners}) := by
    have := mem_image_of_mem (LinearMap.snd ℝ _ _) hs
    rw [LinearMap.image_convexHull] at this
    refine convexHull_mono ?_ this
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.2, (List.of_mem_zip hp).2, rfl⟩
  have hc := (facts h).1
  simp only [ClampLoopCert.check, Bool.and_eq_true] at hc
  have hst := hs₁.isClippedTrajectoryOn hc.1.1.1.2 fun k => (hg k).eq_zero _ (hs₂ k)
  exact ⟨⟨s.1, s.2, hst, hs₂⟩, fun φ₀ i₀ h₀ h₀' => recovers_of_state_eq h hg hsc
    (state_eq_of_rests h hg (s := (φ₀, i₀)) h₀ h₀' hst hs₂)⟩

end ClampRegionCert

end Cslib.Electrical
