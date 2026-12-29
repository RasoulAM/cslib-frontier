/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.CircuitState
public import CslibFrontier.Languages.Electrical.ClampedNetlist
import CslibFrontier.Foundations.Analysis.ODE.InvariantEllipsoid
import CslibFrontier.Foundations.Analysis.ODE.UnstableEquilibrium

/-!
# A supply that cannot collapse under a load

A regulated converter draws a nearly constant power, so it draws **more** current as its input
voltage falls. Behind a cable, a filter or a weak source this can make the input voltage oscillate
or collapse. A certificate proves that the voltage at the load stays above a stated floor for
**every** load that draws at most a stated current plus a stated power, however it varies in time.

## The model

* **The circuit** is a linear netlist `c` with constant input values `u`. The load is a current `w`
  from node `p` to node `q`, the last input of `c.withClamp p q`.
* **The load** (`SupplyLoad`) is any function of time with
  `minCurrent ≤ w ≤ maxCurrent + maxPower / v` **while `floor ≤ v`** (`SupplyLoad.Admits`), for the
  voltage `v = φ_p - φ_q`. It may depend on anything, such as the voltage, its own internal state or
  noise. Below the floor nothing is assumed: the proof shows that the circuit does not get there.
  A source that delivers more than its model does is a load that draws less, so `minCurrent` may be
  negative.
* **Steps.** The load may jump at the times `τ 1 < τ 2 < …`. The charges and fluxes of the circuit
  are continuous there, while its other currents may jump. Between them the circuit obeys the
  differential equations. A continuous load needs no such times (`HoldsUp.floor_lt`).
* **The start** is any rest state under a constant load current between `minCurrent` and
  `SupplyLoad.peak`, the largest current admitted at the floor (`Netlist.IsRestStart`). With
  `minCurrent ≤ 0` this covers a load that is switched on after the unloaded supply has settled.
  **Turning the supply on from zero volts is not covered.** It cannot be, since the voltage starts
  below the floor.

## The certificate

While `floor ≤ v` the load current is between `minCurrent` and `peak`, so it is a disturbance
of norm at most `1` about the middle of this range, in units of half its width. An ellipsoid that is
invariant under such disturbances (`Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_one_of_mem_Icc`)
and on which the voltage is above the floor therefore cannot be left. The certificate lists the
ellipsoid and the rest state for the middle load, and the kernel checks both
(`SupplyFloorCert.check`).

The load must be connected across a capacitance: then the voltage does not jump with the load
current, which the checker requires as `ClampCert.resistance = 0`. A series resistance of the only
capacitor at the load is **not** accepted. A rejected certificate says nothing about the circuit.

## Main definitions

* `Cslib.Electrical.SupplyLoad`, `Cslib.Electrical.Netlist.HoldsUp`: the load and the conclusion.
* `Cslib.Electrical.SupplyFloorCert`, `Cslib.Electrical.SupplyFloorCert.check`: the certificate.

## Main results

* `Cslib.Electrical.SupplyFloorCert.holdsUp_of_check`: soundness.
* `Cslib.Electrical.SupplyFloorCert.exists_rest`: there is a rest state for every load current.
* `Cslib.Electrical.SupplyFloorCert.exists_constantPower`: from each of these starts the circuit has
  a trajectory on `[0, ∞)` whose load draws exactly `maxCurrent + maxPower / v`, so the conclusion
  is not vacuous.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open scoped NNReal

namespace Cslib.Electrical

/-- The limits of a load, and the floor of the voltage at which they are claimed. -/
structure SupplyLoad where
  /-- The floor of the voltage, in volts. -/
  floor : ℚ
  /-- The least current of the load, in amperes. It may be negative. -/
  minCurrent : ℚ
  /-- The greatest current that the load draws in addition to its power. -/
  maxCurrent : ℚ
  /-- The greatest power of the load, in watts. -/
  maxPower : ℚ
  deriving DecidableEq, Repr

namespace SupplyLoad

variable (L : SupplyLoad)

/-- **The load `w` respects its limits at the voltage `v`.** Below the floor nothing is required. -/
@[expose] def Admits (v w : ℝ) : Prop :=
  L.floor ≤ v → L.minCurrent ≤ w ∧ w ≤ L.maxCurrent + L.maxPower / v

/-- The greatest current of the load at the floor. -/
@[expose] def peak : ℚ := L.maxCurrent + L.maxPower / L.floor

/-- The limits are in order: a positive floor, and some admitted current at every voltage. -/
@[expose] def check : Bool :=
  0 < L.floor && 0 ≤ L.maxPower && L.minCurrent ≤ L.maxCurrent

end SupplyLoad

namespace Netlist

variable (c : Netlist) (p q : ℕ)

/-- The trajectories of `c` with the constant input values `u` and a load from node `p` to node `q`
that draws the current `w t` at time `t`. -/
@[expose] def IsLoadedTrajectoryOn (u : Fin c.inputs → ℝ) (w : ℝ → ℝ) (φ : ℝ → Fin c.nodes → ℝ)
    (i : ℝ → Fin (c.withClamp p q).branches.length → ℝ) (s : Set ℝ) : Prop :=
  (c.withClamp p q).IsTrajectoryOn (fun t => ClampCert.clampInput c p q u (w t)) φ i s

/-- **A start at rest**: the charges and fluxes of `φ₀` and `i₀` are those of a constant trajectory
with some constant load current between `minCurrent` and `peak`. -/
@[expose] def IsRestStart (L : SupplyLoad) (u : Fin c.inputs → ℝ) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamp p q).branches.length → ℝ) : Prop :=
  ∃ w ∈ Icc (L.minCurrent : ℝ) L.peak, ∃ φ₁ i₁,
    c.IsLoadedTrajectoryOn p q u (fun _ => w) (fun _ => φ₁) (fun _ => i₁) (Ici 0) ∧
      (c.withClamp p q).stored φ₀ i₀ = (c.withClamp p q).stored φ₁ i₁

/-- **The supply holds up under the load**: from a start at rest, the voltage from `p` to `q` stays
above the floor for every load within its limits. The load may jump at the times `τ k`, where the
charges and fluxes are continuous; `w k`, `φ k`, `i k` are the load, potentials and currents on
`[τ k, τ (k + 1)]`. -/
@[expose] def HoldsUp (L : SupplyLoad) (u : Fin c.inputs → ℝ) : Prop :=
  ∀ (τ : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (φ : ℕ → ℝ → Fin c.nodes → ℝ)
    (i : ℕ → ℝ → Fin (c.withClamp p q).branches.length → ℝ), StrictMono τ →
    c.IsRestStart p q L u (φ 0 (τ 0)) (i 0 (τ 0)) →
    (∀ k, c.IsLoadedTrajectoryOn p q u (w k) (φ k) (i k) (Icc (τ k) (τ (k + 1)))) →
    (∀ k, (c.withClamp p q).stored (φ (k + 1) (τ (k + 1))) (i (k + 1) (τ (k + 1))) =
      (c.withClamp p q).stored (φ k (τ (k + 1))) (i k (τ (k + 1)))) →
    (∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      L.Admits (potential (φ k t) p - potential (φ k t) q) (w k t)) →
    ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)), L.floor < potential (φ k t) p - potential (φ k t) q

variable {c p q}

/-- **A supply that holds up, for a load without jumps**: a single trajectory on `[0, ∞)`. -/
theorem HoldsUp.floor_lt {L : SupplyLoad} {u : Fin c.inputs → ℝ} (h : c.HoldsUp p q L u)
    {w : ℝ → ℝ} {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (h₀ : c.IsRestStart p q L u (φ 0) (i 0)) (hφ : c.IsLoadedTrajectoryOn p q u w φ i (Ici 0))
    (hw : ∀ t ≥ 0, L.Admits (potential (φ t) p - potential (φ t) q) (w t)) :
    ∀ t ≥ 0, L.floor < potential (φ t) p - potential (φ t) q := fun t ht => by
  have hsub (k : ℕ) : Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Ici 0 := fun s hs =>
    k.cast_nonneg.trans hs.1
  refine h (fun k => k) (fun _ => w) (fun _ => φ) (fun _ => i) Nat.strictMono_cast
    (by simpa using h₀) (fun k => Netlist.IsTrajectoryOn.mono hφ (hsub k)) (fun _ => rfl)
    (fun k s hs => hw s (hsub k hs)) ⌊t⌋₊ t ⟨Nat.floor_le ht, ?_⟩
  exact_mod_cast (Nat.lt_floor_add_one t).le

end Netlist

/-- An untrusted certificate of `Netlist.HoldsUp`. -/
structure SupplyFloorCert where
  /-- The index-one decoupling of the modified nodal equations with the load. -/
  dec : SparseDecouplingCert
  /-- The input data of its realization. -/
  real : SparseRealizationCert
  /-- The rate `α`. -/
  rate : ℚ
  /-- The potentials and currents at rest with the load current in the middle of its range. -/
  rest : List ℚ
  /-- The matrix `P` of the ellipsoid. -/
  P : List (List ℚ)
  /-- A witness that the voltage is above the floor on the ellipsoid, and that `P ≻ 0`. -/
  margin : LDLCert
  /-- A witness that the ellipsoid is invariant. -/
  lmi : LDLCert

namespace SupplyFloorCert

variable (cert : SupplyFloorCert) (c : Netlist) (p q : ℕ) (L : SupplyLoad)

/-- The state equation of the loaded circuit, shifted by the rate, with the load current about its
middle value in units of half its range. The output is `α d` for the disturbance `d`, so that the
positive-real matrix is that of the invariant ellipsoid. -/
@[expose] def model : RatLTI cert.dec.k 1 1 where
  A := shiftRows cert.dec.k (-cert.rate) cert.dec.A
  B := (ClampCert.clampColumn c cert.real).map fun b => [(L.peak - L.minCurrent) / 2 * b]
  C := []
  D := [[cert.rate]]

/-- The matrix `[[P, l], [lᵀ, s²]]` for the voltage `e - l ⬝ᵥ x` and its distance `s` from the
floor at the centre of the ellipsoid. -/
@[expose] def marginRows : List (List ℚ) :=
  let l := ClampCert.clampRow c p q cert.dec
  List.ofFn fun i : Fin (cert.dec.k + 1) => List.ofFn fun j : Fin (cert.dec.k + 1) =>
    fromBlocks (ofLists cert.dec.k cert.dec.k cert.P) (ofLists cert.dec.k 1 (l.map fun a => [a]))
      (ofLists 1 cert.dec.k [l]) (ofLists 1 1 [[(c.nodeVoltage cert.rest p q - L.floor) ^ 2]])
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- Whether `cert` is accepted for the circuit `c` with constant input values `u` and the load `L`
from node `p` to node `q`. -/
@[expose] def check (u : List ℚ) : Bool :=
  let c' := c.withClamp p q
  c.check && c'.check && L.check && cert.dec.check c'.size c'.eSparse c'.fSparse &&
    cert.real.check cert.dec c'.size c'.eSparse c'.fSparse c'.gSparse &&
    ClampCert.resistance c p q cert.dec cert.real = 0 && 0 < cert.rate &&
    c.isSteadyAt p q u ((L.minCurrent + L.peak) / 2) cert.rest &&
    L.floor < c.nodeVoltage cert.rest p q &&
    cert.margin.checkPosDef (cert.dec.k + 1) (cert.marginRows c p q L) &&
    cert.lmi.checkPosSemidef (cert.dec.k + 1) ((cert.model c L).positiveRealRows cert.P)

variable {cert c p q L} {u : List ℚ}

/-- **The conditions of `check` on the circuit and the rest state**, without those that make the
ellipsoid invariant (`rate`, `lmi`). Other certificates of `Netlist.HoldsUp` share them. -/
structure Supports (cert : SupplyFloorCert) (c : Netlist) (p q : ℕ) (L : SupplyLoad)
    (u : List ℚ) : Prop where
  circuit : (c.withClamp p q).check = true
  load : L.check = true
  dec : cert.dec.check (c.withClamp p q).size (c.withClamp p q).eSparse
    (c.withClamp p q).fSparse = true
  real : cert.real.check cert.dec (c.withClamp p q).size (c.withClamp p q).eSparse
    (c.withClamp p q).fSparse (c.withClamp p q).gSparse = true
  resistance : ClampCert.resistance c p q cert.dec cert.real = 0
  rest : c.isSteadyAt p q u ((L.minCurrent + L.peak) / 2) cert.rest = true
  floor_lt : L.floor < c.nodeVoltage cert.rest p q
  margin : cert.margin.checkPosDef (cert.dec.k + 1) (cert.marginRows c p q L) = true

private theorem supports_of_check (h : cert.check c p q L u = true) : cert.Supports c p q L u := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, -⟩, h₆⟩, h₇⟩, h₈⟩, -⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-! ### The matrix conditions -/

/-- The state matrix of the certificate. -/
noncomputable abbrev A (cert : SupplyFloorCert) :
    Matrix (Fin cert.dec.k) (Fin cert.dec.k) ℝ := realOfRows cert.dec.k cert.dec.k cert.dec.A

/-- The quadratic form of the ellipsoid. -/
noncomputable abbrev form (cert : SupplyFloorCert) :
    Matrix (Fin cert.dec.k) (Fin cert.dec.k) ℝ := (ofLists cert.dec.k cert.dec.k cert.P).map (↑)

theorem Supports.posDef (h : cert.Supports c p q L u) : cert.form.PosDef := by
  have hS := (cert.margin.posDef_of_checkPosDef h.margin).submatrix finSumFinEquiv.injective
  rw [submatrix_map, marginRows, submatrix_ofLists_ofFn, fromBlocks_map] at hS
  exact hS.submatrix Sum.inl_injective

/-- The positive-real matrix of `model` is that of the invariant ellipsoid. -/
private theorem invariant_of_check (h : cert.check c p q L u = true) :
    (-Cslib.ForMathlib.LTISystem.positiveRealMatrix ⟨cert.A + (cert.rate : ℝ) • 1,
      (cert.model c L).toSystem.B, 0, (cert.rate : ℝ) • 1⟩ cert.form).PosSemidef := by
  simp only [check, Bool.and_eq_true] at h
  have hR := (cert.lmi.posSemidef_of_checkPosSemidef h.2).submatrix finSumFinEquiv
  rw [RatLTI.map_ofLists_positiveRealRows] at hR
  convert hR using 3
  simp only [RatLTI.toSystem, model, ofLists_shiftRows]
  congr 1
  · rw [map_ratCast_sub_smul_one, Rat.cast_neg, neg_smul, sub_neg_eq_add]
  · ext i j
    simp [ofLists_apply, ofList_apply]
  · ext i j
    simp [ofLists_apply, ofList_apply, Fin.eq_zero]

/-- The input matrix of `model` is the column of the load current, in units of half its range. -/
theorem model_B_mulVec (d : ℝ) :
    (cert.model c L).toSystem.B *ᵥ (fun _ => d) =
      ((L.peak - L.minCurrent) / 2 * d) •
        realOfList cert.dec.k (ClampCert.clampColumn c cert.real) := by
  ext i
  cases h : (ClampCert.clampColumn c cert.real)[(i : ℕ)]? <;>
    simp [RatLTI.toSystem, model, mulVec, dotProduct, ofLists_apply, ofList_apply, realOfList, h]
  ring

/-- **On the ellipsoid the voltage is above the floor.** -/
theorem Supports.floor_lt_of_form_le (h : cert.Supports c p q L u) {y : Fin cert.dec.k → ℝ}
    (hy : y ⬝ᵥ (cert.form *ᵥ y) ≤ 1) :
    (L.floor : ℝ) < (c.nodeVoltage cert.rest p q : ℚ) -
      realOfList cert.dec.k (ClampCert.clampRow c p q cert.dec) ⬝ᵥ y := by
  have hs : (0 : ℝ) < (c.nodeVoltage cert.rest p q : ℚ) - L.floor :=
    sub_pos.2 (Rat.cast_lt.2 h.floor_lt)
  have hS := (cert.margin.posDef_of_checkPosDef h.margin).submatrix finSumFinEquiv.injective
  rw [submatrix_map, marginRows, submatrix_ofLists_ofFn, fromBlocks_map] at hS
  set s : ℝ := (c.nodeVoltage cert.rest p q : ℚ) - L.floor
  set l := realOfList cert.dec.k (ClampCert.clampRow c p q cert.dec)
  have hq := hS.dotProduct_mulVec_pos (x := Sum.elim y fun _ => -s⁻¹) fun h₀ =>
    (neg_ne_zero.2 (inv_ne_zero hs.ne')) (congrFun h₀ (Sum.inr 0))
  have hcol : (ofLists cert.dec.k 1 ((ClampCert.clampRow c p q cert.dec).map fun a => [a])).map
      ((↑) : ℚ → ℝ) *ᵥ (fun _ => -s⁻¹) = -s⁻¹ • l := by
    ext i
    cases h : (ClampCert.clampRow c p q cert.dec)[(i : ℕ)]? <;>
      simp [mulVec, dotProduct, ofLists_apply, ofList_apply, l, realOfList, h, mul_comm]
  have hrow : (ofLists 1 cert.dec.k [ClampCert.clampRow c p q cert.dec]).map ((↑) : ℚ → ℝ) *ᵥ y =
      fun _ => l ⬝ᵥ y := by
    ext i
    simp [mulVec, dotProduct, ofLists_apply, ofList_apply, l, realOfList]
  rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, hcol, hrow, dotProduct_add, dotProduct_smul, dotProduct_comm y l] at hq
  have hd : ((ofLists 1 1 [[(c.nodeVoltage cert.rest p q - L.floor) ^ 2]]).map ((↑) : ℚ → ℝ) *ᵥ
      fun _ => -s⁻¹) = fun _ => -s := by
    have : ((c.nodeVoltage cert.rest p q - L.floor : ℚ) : ℝ) = s := Rat.cast_sub _ _
    ext i
    rw [mulVec, dotProduct, Fin.sum_univ_one, map_apply, ofLists_apply, Fin.eq_zero i]
    simp only [ofList_apply, Fin.val_zero, List.getD_cons_zero, Rat.cast_pow, this]
    field_simp
  rw [hd] at hq
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.add_apply, smul_eq_mul]
    at hq hy ⊢
  have : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
  have h₂ : s⁻¹ * (∑ i, l i * y i) < 1 := by linarith
  rw [inv_mul_lt_iff₀ hs, mul_one] at h₂
  linarith

/-! ### The loaded circuit about the rest state for the middle load -/

/-- **The loaded circuit in the coordinates of a decoupling** `D`, about the state `x₀` of the rest
state with the middle load current: `x' = A (x - x₀) + (w - w₀) b`, and the voltage of the load is
`v₀ - l ⬝ᵥ (x - x₀)`. -/
@[expose] def IsLoop (cert : SupplyFloorCert) (c : Netlist) (p q : ℕ) (L : SupplyLoad)
    (u : Fin c.inputs → ℝ)
    (D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r))
    (x₀ : Fin cert.dec.k → ℝ) : Prop :=
  ∀ (x : Fin cert.dec.k → ℝ) (w : ℝ),
    D.A *ᵥ x + D.B *ᵥ ClampCert.clampInput c p q u w + D.c =
      cert.A *ᵥ (x - x₀) + (w - (L.minCurrent + L.peak) / 2) •
        realOfList cert.dec.k (ClampCert.clampColumn c cert.real) ∧
    potential (fun j => D.reconstruct x (ClampCert.clampInput c p q u w) (Fin.castAdd _ j)) p -
      potential (fun j => D.reconstruct x (ClampCert.clampInput c p q u w) (Fin.castAdd _ j)) q =
      (c.nodeVoltage cert.rest p q : ℚ) -
        realOfList cert.dec.k (ClampCert.clampRow c p q cert.dec) ⬝ᵥ (x - x₀)

theorem Supports.exists_isLoop (h : cert.Supports c p q L u) :
    ∃ D x₀, x₀ = realOfSparse cert.dec.k (c.withClamp p q).size cert.dec.Uᵢ *ᵥ
        realOfList (c.withClamp p q).size cert.rest ∧
      cert.IsLoop c p q L (fun j => (u.getD j 0 : ℝ)) D x₀ := by
  have hr := h.resistance
  obtain ⟨D, f, e, hQ, hA, hD⟩ := ClampCert.exists_loop_of_decoupling h.dec h.real
  obtain ⟨hrec, hst⟩ := ClampCert.eq_reconstruct_of_const D
    (Netlist.isSolutionOn_of_isSteadyAt h.rest)
  have hv := Netlist.nodeVoltage_cast (c := c.withClamp p q) cert.rest p q
  rw [hQ] at hrec hst
  set x₀ := realOfSparse cert.dec.k (c.withClamp p q).size cert.dec.Uᵢ *ᵥ
    realOfList (c.withClamp p q).size cert.rest
  rw [(hD x₀ _ _).1] at hst
  rw [hrec, (hD x₀ _ _).2, hr, Rat.cast_zero, zero_mul, add_zero] at hv
  refine ⟨D, x₀, rfl, fun x w => ⟨?_, ?_⟩⟩
  · rw [(hD x _ w).1, ← sub_zero (D.A *ᵥ x + _ + _), ← hst, show cert.A = D.A from hA.symm,
      mulVec_sub, sub_smul]
    push_cast
    abel
  · rw [(hD x _ w).2, hr, Rat.cast_zero, zero_mul, add_zero, dotProduct_sub,
      show c.nodeVoltage cert.rest p q = (c.withClamp p q).nodeVoltage cert.rest p q from rfl, ← hv]
    ring

/-- The state is a function of the charges and fluxes. -/
theorem state_congr {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
    {c : Netlist} (D : c.mna.IndexOneDecoupling κ ρ) {φ φ' : Fin c.nodes → ℝ}
    {i i' : Fin c.branches.length → ℝ} (h : c.stored φ i = c.stored φ' i') :
    D.Q₁' *ᵥ (Fin.append φ i : Fin c.size → ℝ) = D.Q₁' *ᵥ (Fin.append φ' i' : Fin c.size → ℝ) := by
  rw [← D.P₁_mul_E, ← mulVec_mulVec, ← mulVec_mulVec, c.mna_E_mulVec_append, c.mna_E_mulVec_append,
    h]

/-- A load current in the range is a disturbance of norm at most `1` about the middle. -/
theorem exists_disturbance {w : ℝ} (hw : w ∈ Icc (L.minCurrent : ℝ) L.peak) :
    ∃ d : Fin 1 → ℝ, d ⬝ᵥ d ≤ 1 ∧ (w - (L.minCurrent + L.peak) / 2) •
      realOfList cert.dec.k (ClampCert.clampColumn c cert.real) =
        (cert.model c L).toSystem.B *ᵥ d := by
  obtain ⟨h₁, h₂⟩ := hw
  set r : ℝ := (L.peak - L.minCurrent) / 2
  set e : ℝ := w - (L.minCurrent + L.peak) / 2
  have he : |e| ≤ r := abs_le.2 ⟨by simp only [e, r]; linarith, by simp only [e, r]; linarith⟩
  refine ⟨fun _ => e / r, ?_, ?_⟩
  · simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, ← sq]
    exact (sq_le_one_iff_abs_le_one _).2 (by
      rw [abs_div, abs_of_nonneg ((abs_nonneg e).trans he)]
      exact div_le_one_of_le₀ he ((abs_nonneg e).trans he))
  · rw [model_B_mulVec, mul_div_cancel_of_imp' fun hr => abs_nonpos_iff.1 (he.trans_eq hr)]

/-- While the voltage is not below the floor, the current of a load within its limits is at most
its peak. -/
theorem mem_Icc_of_admits (hL : L.check = true) {v w : ℝ} (h : L.Admits v w)
    (hv : L.floor ≤ v) : w ∈ Icc (L.minCurrent : ℝ) L.peak := by
  simp only [SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq] at hL
  refine ⟨(h hv).1, (h hv).2.trans ?_⟩
  rw [SupplyLoad.peak, Rat.cast_add, Rat.cast_div]
  gcongr
  · exact_mod_cast hL.1.2
  · exact_mod_cast hL.1.1

section Loop

variable {v : Fin c.inputs → ℝ}
  {D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r)}
  {x₀ : Fin cert.dec.k → ℝ}

/-- The state equation and the voltage of a trajectory. -/
theorem IsLoop.hasDerivWithinAt (hD : cert.IsLoop c p q L v D x₀)
    (hc : (c.withClamp p q).check = true) {w : ℝ → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin (c.withClamp p q).branches.length → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (h : c.IsLoadedTrajectoryOn p q v w φ i s) {t : ℝ} (ht : t ∈ s) :
    let x := fun t => D.Q₁' *ᵥ (Fin.append (φ t) (i t) : Fin (c.withClamp p q).size → ℝ)
    HasDerivWithinAt (fun t => x t - x₀) (cert.A *ᵥ (x t - x₀) +
        (w t - (L.minCurrent + L.peak) / 2) •
          realOfList cert.dec.k (ClampCert.clampColumn c cert.real)) s t ∧
      potential (φ t) p - potential (φ t) q = (c.nodeVoltage cert.rest p q : ℚ) -
        realOfList cert.dec.k (ClampCert.clampRow c p q cert.dec) ⬝ᵥ (x t - x₀) := by
  intro x
  obtain ⟨h₁, h₂⟩ := (D.isSolutionOn_iff hs).1 (Netlist.IsTrajectoryOn.isSolutionOn hc h)
  refine ⟨((h₂ t ht).congr_deriv (hD (x t) (w t)).1).sub_const x₀, ?_⟩
  rw [← (hD (x t) (w t)).2, ← h₁ t ht]
  congr 2 <;> exact funext fun j => (Fin.append_left (φ t) (i t) j).symm

/-- A start at rest is in the ellipsoid. -/
private theorem IsLoop.form_le_one (hD : cert.IsLoop c p q L v D x₀)
    (h : cert.check c p q L u = true) {φ₀ : Fin c.nodes → ℝ}
    {i₀ : Fin (c.withClamp p q).branches.length → ℝ} (h₀ : c.IsRestStart p q L v φ₀ i₀) :
    let y := D.Q₁' *ᵥ (Fin.append φ₀ i₀ : Fin (c.withClamp p q).size → ℝ) - x₀
    y ⬝ᵥ (cert.form *ᵥ y) ≤ 1 := by
  intro y
  obtain ⟨w, hw, φ₁, i₁, h₁, hs⟩ := h₀
  have hM := invariant_of_check h
  have hc := (supports_of_check h).circuit
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, hdb⟩ := exists_disturbance (cert := cert) (c := c) hw
  refine Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_one_of_rest
    (Rat.cast_pos.2 h.1.1.1.1.2) hM hd ?_
  rw [← hdb, ← (hD _ w).1, state_congr (c := c.withClamp p q) D hs]
  exact (ClampCert.eq_reconstruct_of_const D (Netlist.IsTrajectoryOn.isSolutionOn hc h₁)).2

variable (c p q L v D x₀) in
/-- **A set `S` of states** (about `x₀`) **that no load within its limits can leave**, and on
which the voltage is above the floor. -/
@[expose] def Keeps (S : Set (Fin cert.dec.k → ℝ)) : Prop :=
  ∀ ⦃w : ℝ → ℝ⦄ ⦃φ : ℝ → Fin c.nodes → ℝ⦄ ⦃i : ℝ → Fin (c.withClamp p q).branches.length → ℝ⦄
    ⦃a b : ℝ⦄, a < b → c.IsLoadedTrajectoryOn p q v w φ i (Icc a b) →
    (∀ t ∈ Icc a b, L.Admits (potential (φ t) p - potential (φ t) q) (w t)) →
    let y := fun t => D.Q₁' *ᵥ (Fin.append (φ t) (i t) : Fin (c.withClamp p q).size → ℝ) - x₀
    y a ∈ S → ∀ t ∈ Icc a b, y t ∈ S ∧ L.floor < potential (φ t) p - potential (φ t) q

/-- **A chain of intervals**: from a state in such a set, the voltage stays above the floor for a
load that jumps at the times `τ k`. -/
theorem Keeps.floor_lt {S : Set (Fin cert.dec.k → ℝ)} (hS : Keeps c p q L v D x₀ S) {τ : ℕ → ℝ}
    {w : ℕ → ℝ → ℝ} {φ : ℕ → ℝ → Fin c.nodes → ℝ}
    {i : ℕ → ℝ → Fin (c.withClamp p q).branches.length → ℝ} (hτ : StrictMono τ)
    (h₀ : D.Q₁' *ᵥ (Fin.append (φ 0 (τ 0)) (i 0 (τ 0)) : Fin (c.withClamp p q).size → ℝ) - x₀ ∈ S)
    (hφ : ∀ k, c.IsLoadedTrajectoryOn p q v (w k) (φ k) (i k) (Icc (τ k) (τ (k + 1))))
    (hs : ∀ k, (c.withClamp p q).stored (φ (k + 1) (τ (k + 1))) (i (k + 1) (τ (k + 1))) =
      (c.withClamp p q).stored (φ k (τ (k + 1))) (i k (τ (k + 1))))
    (hw : ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      L.Admits (potential (φ k t) p - potential (φ k t) q) (w k t)) :
    ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)), L.floor < potential (φ k t) p - potential (φ k t) q := by
  have hstart (k : ℕ) : D.Q₁' *ᵥ
      (Fin.append (φ k (τ k)) (i k (τ k)) : Fin (c.withClamp p q).size → ℝ) - x₀ ∈ S := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      rw [state_congr (c := c.withClamp p q) D (hs k)]
      exact (hS (hτ k.lt_succ_self) (hφ k) (hw k) ih _ (right_mem_Icc.2 (hτ k.lt_succ_self).le)).1
  exact fun k t ht => (hS (hτ k.lt_succ_self) (hφ k) (hw k) (hstart k) t ht).2

/-- **One interval**: a trajectory that starts in the ellipsoid stays there, above the floor. -/
private theorem IsLoop.keeps (hD : cert.IsLoop c p q L v D x₀) (h : cert.check c p q L u = true) :
    Keeps c p q L v D x₀ {y | y ⬝ᵥ (cert.form *ᵥ y) ≤ 1} := by
  intro w φ i a b hab hφ hw y h₀
  have hM := invariant_of_check h
  have hS := supports_of_check h
  have hfl {y : Fin cert.dec.k → ℝ} := hS.floor_lt_of_form_le (y := y)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hstate {t} (ht : t ∈ Icc a b) :=
    hD.hasDerivWithinAt hS.circuit (uniqueDiffOn_Icc hab) hφ ht
  have hstay {t} (ht : t ∈ Icc a b) : y t ⬝ᵥ (cert.form *ᵥ y t) ≤ 1 := by
    refine Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_one_of_mem_Icc
      (Rat.cast_nonneg.2 h.1.1.1.1.2.le) hM
      (U := {y | (L.floor : ℝ) < (c.nodeVoltage cert.rest p q : ℚ) -
        realOfList cert.dec.k (ClampCert.clampRow c p q cert.dec) ⬝ᵥ y})
      (isOpen_lt continuous_const
        (continuous_const.sub (continuous_const.dotProduct continuous_id)))
      (fun _ => hfl) (fun t ht => (hstate ht).1) (fun t ht hU => ?_) h₀ ht
    obtain ⟨d, hd, hdb⟩ := exists_disturbance (cert := cert) (c := c)
      (mem_Icc_of_admits hS.load (hw t ht) (by rw [(hstate ht).2]; exact hU.le))
    exact ⟨d, hd, by rw [← hdb]⟩
  exact fun t ht => ⟨hstay ht, by rw [(hstate ht).2]; exact hfl (hstay ht)⟩

end Loop

/-- **An accepted certificate proves that the supply holds up** under every load within its limits,
whatever the load depends on and however it varies, from every start at rest. -/
theorem holdsUp_of_check (h : cert.check c p q L u = true) :
    c.HoldsUp p q L fun j => (u.getD j 0 : ℝ) := by
  intro τ w φ i hτ h₀ hφ hs hw
  obtain ⟨D, x₀, -, hD⟩ := (supports_of_check h).exists_isLoop
  exact (hD.keeps h).floor_lt hτ (hD.form_le_one h h₀) hφ hs hw

/-! ### The claim is not vacuous -/

/-- There is a rest state for every constant load current if the state matrix is onto. -/
theorem Supports.exists_rest (h : cert.Supports c p q L u) (hA : ∀ y, ∃ x, cert.A *ᵥ x = y)
    (w : ℝ) :
    ∃ φ₁ i₁, c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) (fun _ => w) (fun _ => φ₁)
      (fun _ => i₁) (Ici 0) := by
  obtain ⟨D, x₀, -, hD⟩ := h.exists_isLoop
  obtain ⟨y, hy⟩ := hA (-((w - (L.minCurrent + L.peak) / 2) •
    realOfList cert.dec.k (ClampCert.clampColumn c cert.real)))
  refine ⟨_, _, ClampCert.isClampedTrajectoryOn_of_isSolutionOn (g := fun _ _ => w)
    (w := fun _ => w) h.circuit (D.isSolutionOn_reconstruct (x := fun _ => y + x₀)
      (u := fun _ => ClampCert.clampInput c p q _ w) fun t _ =>
        (hasDerivWithinAt_const t _ _).congr_deriv ?_) fun _ _ => rfl⟩
  rw [(hD _ w).1, add_sub_cancel_right, hy, neg_add_cancel]

/-- **There is a rest state for every constant load current.** -/
theorem exists_rest (h : cert.check c p q L u = true) (w : ℝ) :
    ∃ φ₁ i₁, c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) (fun _ => w) (fun _ => φ₁)
      (fun _ => i₁) (Ici 0) := by
  refine (supports_of_check h).exists_rest
    (Cslib.ForMathlib.LTISystem.exists_mulVec_eq_of_disturbance (Rat.cast_pos.2 ?_)
      (supports_of_check h).posDef (invariant_of_check h)) w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

/-- The law of a constant power, continued below the floor, is Lipschitz. -/
theorem lipschitzWith_law (hL : L.check = true) :
    ∃ K, LipschitzWith K fun v : ℝ => (L.maxCurrent : ℝ) + L.maxPower / max v L.floor := by
  simp only [SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hF : (0 : ℝ) < L.floor := Rat.cast_pos.2 hL.1.1
  refine ⟨‖(L.maxPower / L.floor ^ 2 : ℝ)‖₊, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  have ha := hF.trans_le (le_max_right a L.floor)
  have hb := hF.trans_le (le_max_right b L.floor)
  rw [dist_add_left, Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs,
    show (L.maxPower : ℝ) / max a L.floor - L.maxPower / max b L.floor =
      L.maxPower / (max a L.floor * max b L.floor) * (max b L.floor - max a L.floor) by field_simp,
    abs_mul, abs_div, abs_div, abs_of_pos (mul_pos ha hb), abs_of_pos (pow_pos hF 2), abs_sub_comm]
  refine mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hF 2) ?_)
    (abs_max_sub_max_le_abs a b _) (abs_nonneg _) (by positivity)
  rw [sq]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hF.le ha.le

/-- **A trajectory from every start** for a load current that is a Lipschitz function `W` of the
voltage. -/
theorem Supports.exists_lipschitzLoad (h : cert.Supports c p q L u) {W : ℝ → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K W) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamp p q).branches.length → ℝ) :
    ∃ w φ i, Continuous w ∧ c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) w φ i (Ici 0) ∧
      (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored φ₀ i₀ ∧
      ∀ t, w t = W (potential (φ t) p - potential (φ t) q) := by
  obtain ⟨D, x₀, -, hD⟩ := h.exists_isLoop
  let l := realOfList cert.dec.k (ClampCert.clampRow c p q cert.dec)
  let b := realOfList cert.dec.k (ClampCert.clampColumn c cert.real)
  let V (x : Fin cert.dec.k → ℝ) : ℝ := (c.nodeVoltage cert.rest p q : ℚ) - l ⬝ᵥ (x - x₀)
  let Ll : (Fin cert.dec.k → ℝ) →L[ℝ] ℝ := ∑ j, l j • ContinuousLinearMap.proj j
  have hV : V = fun x => (c.nodeVoltage cert.rest p q : ℚ) - Ll (x - x₀) :=
    funext fun x => by simp [V, Ll, dotProduct]
  let LA := cert.A.mulVecLin.toContinuousLinearMap
  let Lb : ℝ →L[ℝ] Fin cert.dec.k → ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hsub : LipschitzWith (1 + 0) fun x : Fin cert.dec.k → ℝ => x - x₀ :=
    LipschitzWith.id.sub (LipschitzWith.const x₀)
  have hVK := (LipschitzWith.const ((c.nodeVoltage cert.rest p q : ℚ) : ℝ)).sub
    (Ll.lipschitzWith.comp hsub)
  obtain ⟨x, hx₀, hx⟩ := Cslib.ForMathlib.exists_isIntegralCurve_of_lipschitzWith
    (v := fun x => LA (x - x₀) + Lb (W (V x) - (L.minCurrent + L.peak) / 2))
    ((LA.lipschitzWith.comp hsub).add (Lb.lipschitzWith.comp
      ((hK.comp (hV ▸ hVK)).sub (LipschitzWith.const _))))
    (D.Q₁' *ᵥ (Fin.append φ₀ i₀ : Fin (c.withClamp p q).size → ℝ))
  have hsol := D.isSolutionOn_reconstruct (s := Ici 0) (x := x)
    (u := fun t => ClampCert.clampInput c p q (fun j => (u.getD j 0 : ℝ)) (W (V (x t))))
    fun t _ => (hx t).hasDerivWithinAt.congr_deriv (hD (x t) _).1.symm
  refine ⟨_, _, _, hK.continuous.comp ((hV ▸ hVK).continuous.comp
      (continuous_iff_continuousAt.2 fun t => (hx t).continuousAt)),
    ClampCert.isClampedTrajectoryOn_of_isSolutionOn (g := fun t _ => W (V (x t)))
    (w := fun t => W (V (x t))) (c := c) h.circuit hsol fun _ _ => rfl,
    Netlist.stored_reconstruct D φ₀ i₀ _ (by rw [hx₀]), fun t =>
      congrArg W (hD (x t) _).2.symm⟩

/-- A trajectory from every start for the law of a constant power, continued below the floor. -/
theorem Supports.exists_continued (h : cert.Supports c p q L u) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamp p q).branches.length → ℝ) :
    ∃ w φ i, Continuous w ∧ c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) w φ i (Ici 0) ∧
      (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored φ₀ i₀ ∧
      ∀ t, w t = L.maxCurrent +
        L.maxPower / max (potential (φ t) p - potential (φ t) q) L.floor :=
  let ⟨_, hK⟩ := lipschitzWith_law h.load
  h.exists_lipschitzLoad hK φ₀ i₀

/-- A trajectory with the load at its full current and power, from every start at rest of a supply
that holds up. -/
theorem Supports.exists_constantPower (h : cert.Supports c p q L u)
    (hup : c.HoldsUp p q L fun j => (u.getD j 0 : ℝ)) {φ₀ : Fin c.nodes → ℝ}
    {i₀ : Fin (c.withClamp p q).branches.length → ℝ}
    (h₀ : c.IsRestStart p q L (fun j => (u.getD j 0 : ℝ)) φ₀ i₀) :
    ∃ w φ i, Continuous w ∧ c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) w φ i (Ici 0) ∧
      (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored φ₀ i₀ ∧
      ∀ t ≥ 0, L.floor < potential (φ t) p - potential (φ t) q ∧
        w t = L.maxCurrent + L.maxPower / (potential (φ t) p - potential (φ t) q) := by
  obtain ⟨w, φ, i, hwc, hφ, hs, hw⟩ := h.exists_continued φ₀ i₀
  have hL := h.load
  simp only [SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨w₀, hw₀, φ₁, i₁, h₁, hs₁⟩ := h₀
  have hfl := hup.floor_lt ⟨w₀, hw₀, φ₁, i₁, h₁, hs.trans hs₁⟩ hφ
    fun t _ hv => by
      have hP : (0 : ℝ) ≤ L.maxPower := Rat.cast_nonneg.2 hL.1.2
      have hF : (0 : ℝ) < L.floor := Rat.cast_pos.2 hL.1.1
      rw [hw t, max_eq_left hv]
      exact ⟨(Rat.cast_le.2 hL.2).trans (le_add_of_nonneg_right (div_nonneg hP (hF.le.trans hv))),
        le_rfl⟩
  exact ⟨w, φ, i, hwc, hφ, hs, fun t ht =>
    ⟨hfl t ht, by rw [hw t, max_eq_left (hfl t ht).le]⟩⟩

/-- **A load that draws its full current and power.** From every start at rest there is a trajectory
on `[0, ∞)` whose load current is continuous and `maxCurrent + maxPower / v` at all times, for
the voltage `v` at the load, which stays above the floor. -/
theorem exists_constantPower (h : cert.check c p q L u = true) {φ₀ : Fin c.nodes → ℝ}
    {i₀ : Fin (c.withClamp p q).branches.length → ℝ}
    (h₀ : c.IsRestStart p q L (fun j => (u.getD j 0 : ℝ)) φ₀ i₀) :
    ∃ w φ i, Continuous w ∧ c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) w φ i (Ici 0) ∧
      (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored φ₀ i₀ ∧
      ∀ t ≥ 0, L.floor < potential (φ t) p - potential (φ t) q ∧
        w t = L.maxCurrent + L.maxPower / (potential (φ t) p - potential (φ t) q) :=
  (supports_of_check h).exists_constantPower (holdsUp_of_check h) h₀

end SupplyFloorCert

end Cslib.Electrical
