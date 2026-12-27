/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SupplyRegion
import CslibFrontier.Foundations.Analysis.ODE.CoupledComparison
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A supply that is turned on and then loaded

`Cslib.Electrical.Netlist.HoldsUp` starts at rest, with all capacitors charged. This module covers
the **power-up**: all charges and fluxes are zero, the sources are on from time `0`, and the load
draws a constant standby current `w₀` until the time `T`, whatever the voltage is. From `T` on the
load may be any load within its limits. The conclusion `Cslib.Electrical.Netlist.HoldsUpAfter` is
that the voltage is above the floor at every time from `T` on.

**Not covered**: a load that switches on by itself at a threshold of the voltage, and sources that
rise slowly. Nothing is claimed about the voltage before `T`.

## The certificate

Under the constant standby current the quadratic forms `V i` of a `SupplyRegionCert`, about the rest
state for the middle load, obey `V' ≤ G V + r` with the coupling matrix `G` of the certificate and a
constant `r`. So they stay below `s + ∑ l, exp (-w l t) e l`, if three linear inequalities hold for
the levels `s` and `e l` (`Cslib.ForMathlib.le_settled_add_sum_exp`). The certificate lists `s`, `e
l` and the decays `w l`, and the kernel checks that these levels are above the forms at zero charge,
and at most `1` at the time `T`. The circuit is then in the region that no load can leave.

The exponential is bounded by `exp (-x) ≤ (1 + x / m) ^ (-m)` for a listed number `m`.

## Main definitions

* `Cslib.Electrical.Netlist.HoldsUpAfter`: the conclusion.
* `Cslib.Electrical.SupplyStartCert`, `Cslib.Electrical.SupplyStartCert.check`: the certificate.

## Main results

* `Cslib.Electrical.SupplyStartCert.holdsUpAfter_of_check`: soundness.
* `Cslib.Electrical.SupplyStartCert.exists_start`: there is a trajectory from zero charge whose load
  draws the standby current until `T` and `maxCurrent + maxPower / v` from then on.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace Netlist

variable (c : Netlist) (p q : ℕ)

/-- **The supply holds up after a power-up.** On `[0, T]` the circuit starts with all charges and
fluxes zero and the load draws the constant current `w₀` (`φ₀`, `i₀`). From `T` on the load may be
any load within its limits; it may jump at `T` and at the times `τ k`, where the charges and fluxes
are continuous, and `w k`, `φ k`, `i k` are the load, potentials and currents on `[τ k, τ (k + 1)]`.
Then the voltage from `p` to `q` is above the floor at every time from `T` on. -/
@[expose] def HoldsUpAfter (L : SupplyLoad) (u : Fin c.inputs → ℝ) (w₀ T : ℝ) : Prop :=
  ∀ (φ₀ : ℝ → Fin c.nodes → ℝ) (i₀ : ℝ → Fin (c.withClamp p q).branches.length → ℝ),
    c.IsLoadedTrajectoryOn p q u (fun _ => w₀) φ₀ i₀ (Icc 0 T) →
    (c.withClamp p q).stored (φ₀ 0) (i₀ 0) = 0 →
    ∀ (τ : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (φ : ℕ → ℝ → Fin c.nodes → ℝ)
      (i : ℕ → ℝ → Fin (c.withClamp p q).branches.length → ℝ), StrictMono τ → τ 0 = T →
      (c.withClamp p q).stored (φ 0 T) (i 0 T) = (c.withClamp p q).stored (φ₀ T) (i₀ T) →
      (∀ k, c.IsLoadedTrajectoryOn p q u (w k) (φ k) (i k) (Icc (τ k) (τ (k + 1)))) →
      (∀ k, (c.withClamp p q).stored (φ (k + 1) (τ (k + 1))) (i (k + 1) (τ (k + 1))) =
        (c.withClamp p q).stored (φ k (τ (k + 1))) (i k (τ (k + 1)))) →
      (∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)),
        L.Admits (potential (φ k t) p - potential (φ k t) q) (w k t)) →
      ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)), L.floor < potential (φ k t) p - potential (φ k t) q

variable {c p q}

/-- **A supply that holds up after a power-up, for a load without jumps after `T`.** -/
theorem HoldsUpAfter.floor_lt {L : SupplyLoad} {u : Fin c.inputs → ℝ} {w₀ T : ℝ}
    (h : c.HoldsUpAfter p q L u w₀ T) {φ₀ : ℝ → Fin c.nodes → ℝ}
    {i₀ : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (hφ₀ : c.IsLoadedTrajectoryOn p q u (fun _ => w₀) φ₀ i₀ (Icc 0 T))
    (h₀ : (c.withClamp p q).stored (φ₀ 0) (i₀ 0) = 0) {w : ℝ → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (hs : (c.withClamp p q).stored (φ T) (i T) = (c.withClamp p q).stored (φ₀ T) (i₀ T))
    (hφ : c.IsLoadedTrajectoryOn p q u w φ i (Ici T))
    (hw : ∀ t ≥ T, L.Admits (potential (φ t) p - potential (φ t) q) (w t)) :
    ∀ t ≥ T, L.floor < potential (φ t) p - potential (φ t) q := fun t ht => by
  have hsub (k : ℕ) : Icc (T + k) (T + (k + 1 : ℕ)) ⊆ Ici T := fun s hs =>
    (le_add_of_nonneg_right k.cast_nonneg).trans hs.1
  refine h φ₀ i₀ hφ₀ h₀ (fun k => T + k) (fun _ => w) (fun _ => φ) (fun _ => i)
    (Nat.strictMono_cast.const_add T) (by simp) hs
    (fun k => Netlist.IsTrajectoryOn.mono hφ (hsub k)) (fun _ => rfl)
    (fun k s hs => hw s (hsub k hs)) ⌊t - T⌋₊ t ⟨?_, ?_⟩
  · linarith [Nat.floor_le (sub_nonneg.2 ht)]
  · push_cast
    linarith [(Nat.lt_floor_add_one (t - T)).le]

end Netlist

/-- One exponential of the levels of a `SupplyStartCert`. -/
structure SupplyStartMode where
  /-- The decay `w` of the exponential. -/
  decay : ℚ
  /-- The number `m` in the bound `(1 + w T / m) ^ (-m)` of the exponential. -/
  steps : ℕ
  /-- The part `e` of each level that decays. -/
  excess : List ℚ

/-- `(1 + w T / m) ^ (-m)`, an upper bound of `exp (-w T)`. -/
@[expose] def SupplyStartMode.remaining (m : SupplyStartMode) (T : ℚ) : ℚ :=
  ((1 + m.decay * T / m.steps) ^ m.steps)⁻¹

/-- An untrusted certificate of `Netlist.HoldsUpAfter`. -/
structure SupplyStartCert where
  /-- The certificate that the loaded supply holds up. -/
  region : SupplyRegionCert
  /-- The part `s` of the level of each form that does not decay. -/
  settled : List ℚ
  /-- The exponentials of the levels. -/
  modes : List SupplyStartMode

namespace SupplyStartCert

variable (cert : SupplyStartCert) (c : Netlist) (p q : ℕ) (L : SupplyLoad)

/-- The state at zero charge, about the rest state for the middle load. -/
@[expose] def origin : List ℚ :=
  (cert.region.dec.Uᵢ.take cert.region.dec.k).map fun r => -sparseDotDense r cert.region.rest

/-- The standby current about the middle of the range of the load, in units of half this range. -/
@[expose] def standby (L : SupplyLoad) (w₀ : ℚ) : ℚ :=
  (w₀ - (L.minCurrent + L.peak) / 2) / ((L.peak - L.minCurrent) / 2)

/-- Whether the level of the form number `i` bounds the form `f` from the state `y` on, and is at
most `1` at the time `T`. Here `d` is the standby load. -/
@[expose] def checkLevel (y : List ℚ) (d T : ℚ) (i : ℕ) (f : SupplyForm) : Bool :=
  let s := cert.settled.getD i 0
  quadForm cert.region.dec.k f.P y ≤ s + (cert.modes.map fun m => m.excess.getD i 0).sum &&
    rowDot f.coupling cert.settled + f.gain * d ^ 2 ≤ f.rate * s &&
    cert.modes.all (fun m =>
      2 * (rowDot f.coupling m.excess - f.rate * m.excess.getD i 0) ≤
        -m.decay * m.excess.getD i 0) &&
    s + (cert.modes.map fun m => max (m.excess.getD i 0) 0 * m.remaining T).sum ≤ 1

/-- Whether `cert` is accepted for the circuit `c` with constant input values `u`, the load `L` from
node `p` to node `q`, and the standby current `w₀` until the time `T`. -/
@[expose] def check (u : List ℚ) (w₀ T : ℚ) : Bool :=
  let y := cert.origin
  let d := standby L w₀
  cert.region.check c p q L u && 0 < T && (L.minCurrent < L.peak || w₀ = L.peak) &&
    cert.modes.all (fun m => 0 ≤ m.decay && 0 < m.steps) &&
    (cert.region.forms.zipIdx.all fun f => cert.checkLevel y d T f.2 f.1)

variable {cert c p q L} {u : List ℚ} {w₀ T : ℚ}

/-! ### The levels -/

private theorem exp_le_remaining {m : SupplyStartMode} (hm : 0 ≤ m.decay) (hT : 0 < T) :
    Real.exp (-m.decay * T) ≤ m.remaining T := by
  have hx : (0 : ℝ) ≤ m.decay * T := by exact_mod_cast mul_nonneg hm hT.le
  rw [neg_mul, Real.exp_neg, SupplyStartMode.remaining]
  push_cast
  exact inv_anti₀ (by positivity) (Real.one_add_div_pow_le_exp
    ((neg_nonpos.2 (Nat.cast_nonneg _)).trans hx))

/-- The levels that do not decay. -/
private noncomputable abbrev settledLevel (cert : SupplyStartCert) :
    Fin cert.region.forms.length → ℝ := fun i => (cert.settled.getD i 0 : ℝ)

/-- The part of the levels that decays with the exponential `l`. -/
private noncomputable abbrev excessLevel (cert : SupplyStartCert) (l : Fin cert.modes.length) :
    Fin cert.region.forms.length → ℝ := fun i => (cert.modes[l].excess.getD i 0 : ℝ)

private theorem rates_mulVec (r : SupplyRegionCert) (l : List ℚ) (i : Fin r.forms.length) :
    (r.rates *ᵥ fun j => (l.getD j 0 : ℝ)) i =
      2 * (∑ j, r.coupling i j * (l.getD j 0 : ℝ) - r.forms[i].rate * (l.getD i 0 : ℝ)) := by
  rw [SupplyRegionCert.rates, smul_mulVec, sub_mulVec, Pi.smul_apply, Pi.sub_apply,
    mulVec_diagonal, smul_eq_mul]
  rfl

private theorem coupling_dot (h : cert.region.check c p q L u = true)
    (i : Fin cert.region.forms.length) (l : List ℚ) :
    ∑ j, cert.region.coupling i j * (l.getD j 0 : ℝ) =
      (rowDot cert.region.forms[i].coupling l : ℚ) := by
  rw [rowDot_eq_sum l (SupplyRegionCert.length_coupling h i).le, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => (Rat.cast_mul _ _).symm

private theorem sum_map_cast (f : SupplyStartMode → ℚ) :
    ((cert.modes.map f).sum : ℝ) = ∑ l : Fin cert.modes.length, (f cert.modes[l] : ℝ) := by
  rw [← Rat.cast_sum]
  exact congrArg _ (Fin.sum_univ_fun_getElem cert.modes f).symm

/-- What `checkLevel` gives for the form `i`: the start, the settled level, the exponentials, and
the time `T`. -/
private theorem level_facts (h : cert.check c p q L u w₀ T = true)
    (i : Fin cert.region.forms.length) :
    realOfList cert.region.dec.k cert.origin ⬝ᵥ
        (cert.region.form i *ᵥ realOfList cert.region.dec.k cert.origin) ≤
        cert.settledLevel i + ∑ l, cert.excessLevel l i ∧
      (cert.region.rates *ᵥ cert.settledLevel) i +
        2 * cert.region.forms[i].gain * (standby L w₀ : ℝ) ^ 2 ≤ 0 ∧
      (∀ l, (cert.region.rates *ᵥ cert.excessLevel l) i ≤
        -cert.modes[l].decay * cert.excessLevel l i) ∧
      cert.settledLevel i + ∑ l : Fin cert.modes.length,
        Real.exp (-cert.modes[l].decay * T) * cert.excessLevel l i ≤ 1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hT⟩, -⟩, hm⟩, hl⟩ := h
  have hi := List.all_eq_true.1 hl (cert.region.forms[i], (i : ℕ))
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem i.is_lt))
  simp only [checkLevel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hi hm
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hi
  refine ⟨?_, ?_, fun l => ?_, ?_⟩
  · rw [← cast_quadForm, ← sum_map_cast fun m => m.excess.getD i 0]
    exact_mod_cast h₁
  · rw [rates_mulVec, coupling_dot hr]
    have : ((_ : ℚ) : ℝ) ≤ ((_ : ℚ) : ℝ) := Rat.cast_le.2 h₂
    push_cast at this
    linarith
  · rw [excessLevel, rates_mulVec, coupling_dot hr]
    exact_mod_cast h₃ _ (List.getElem_mem l.is_lt)
  · refine le_trans (add_le_add_right (Finset.sum_le_sum fun l _ => ?_) _)
      (b := cert.settledLevel i + ∑ l : Fin cert.modes.length,
        ((max (cert.modes[l].excess.getD i 0) 0 * cert.modes[l].remaining T : ℚ) : ℝ)) ?_
    · have hl := hm _ (List.getElem_mem l.is_lt)
      rw [mul_comm, Rat.cast_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (exp_le_remaining hl.1 hT)
          (by exact_mod_cast le_max_right _ _))
    · rw [← sum_map_cast fun m => max (m.excess.getD i 0) 0 * m.remaining T]
      exact_mod_cast h₄

/-! ### The power-up -/

/-- `origin` is the state at zero charge, about the rest state. -/
private theorem realOfList_origin (hr : cert.region.rest.length ≤ (c.withClamp p q).size) :
    realOfList cert.region.dec.k cert.origin =
      -(realOfSparse cert.region.dec.k (c.withClamp p q).size cert.region.dec.Uᵢ *ᵥ
        realOfList (c.withClamp p q).size cert.region.rest) := by
  ext i
  have h : cert.origin.getD i 0 =
      -sparseDotDense (cert.region.dec.Uᵢ.getD i []) cert.region.rest := by
    simp only [origin, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
      ite_eq_left i.is_lt]
    cases cert.region.dec.Uᵢ[(i : ℕ)]? <;> simp [sparseDotDense]
  rw [realOfList, ofList_apply, h, sparseDotDense_eq hr]
  simp [mulVec, dotProduct, realOfList, ofSparse_apply, ofList_apply]

/-- The state at zero charge is zero. -/
private theorem state_eq_zero {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ]
    [DecidableEq ρ] {c : Netlist} (D : c.mna.IndexOneDecoupling κ ρ) {φ : Fin c.nodes → ℝ}
    {i : Fin c.branches.length → ℝ} (h : c.stored φ i = 0) :
    D.Q₁' *ᵥ (Fin.append φ i : Fin c.size → ℝ) = 0 := by
  rw [← D.P₁_mul_E, ← mulVec_mulVec, c.mna_E_mulVec_append, h]
  refine (congrArg _ (funext ((Fin.forall_fin_add _).2 ⟨fun j => ?_, fun j => ?_⟩))).trans
    (mulVec_zero D.P₁)
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- **At the time `T` the circuit is in the region** that no load within its limits can leave. -/
private theorem value_le_one (h : cert.check c p q L u w₀ T = true) {v : Fin c.inputs → ℝ}
    {D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.region.dec.k) (Fin cert.region.dec.r)}
    {x₀ : Fin cert.region.dec.k → ℝ} (hD : cert.region.sum.IsLoop c p q L v D x₀)
    (hx₀ : realOfList cert.region.dec.k cert.origin = -x₀)
    {φ₀ : ℝ → Fin c.nodes → ℝ} {i₀ : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (hφ₀ : c.IsLoadedTrajectoryOn p q v (fun _ => w₀) φ₀ i₀ (Icc 0 T))
    (h₀ : (c.withClamp p q).stored (φ₀ 0) (i₀ 0) = 0) :
    cert.region.value (D.Q₁' *ᵥ
      (Fin.append (φ₀ T) (i₀ T) : Fin (c.withClamp p q).size → ℝ) - x₀) ≤ 1 := by
  have hf := level_facts h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hr, hT⟩, hw⟩, -⟩, -⟩ := h
  have hT' : (0 : ℝ) < T := Rat.cast_pos.2 hT
  set y := fun t => D.Q₁' *ᵥ (Fin.append (φ₀ t) (i₀ t) : Fin (c.withClamp p q).size → ℝ) - x₀
  -- the standby current is a constant disturbance
  have hd : ((w₀ : ℝ) - (L.minCurrent + L.peak) / 2) • realOfList cert.region.dec.k
      (ClampCert.clampColumn c cert.region.real) =
        (cert.region.sum.model c L).toSystem.B *ᵥ fun _ => (standby L w₀ : ℝ) := by
    rw [SupplyFloorCert.model_B_mulVec, standby]
    congr 1
    push_cast
    refine (mul_div_cancel_of_imp' fun hz => ?_).symm
    rcases hw with hw | rfl
    · have : (L.minCurrent : ℝ) < L.peak := Rat.cast_lt.2 hw
      linarith
    · linarith
  have hy₀ : y 0 = realOfList cert.region.dec.k cert.origin := by
    rw [hx₀, ← zero_sub]
    exact congrArg (· - x₀) (state_eq_zero (c := c.withClamp p q) D h₀)
  have hle := Cslib.ForMathlib.le_settled_add_sum_exp (SupplyRegionCert.rates_nonneg hr)
    (r := fun i => 2 * cert.region.forms[i].gain * (standby L w₀ : ℝ) ^ 2)
    (s := cert.settledLevel) (w := fun l : Fin cert.modes.length => (cert.modes[l].decay : ℝ))
    (e := cert.excessLevel) (fun i => (hf i).2.1) (fun l i => (hf i).2.2.1 l)
    (V := fun t => cert.region.value (y t)) (b := T)
    (fun t ht => hasDerivWithinAt_pi.2 fun i =>
      Matrix.hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt
        (hD.hasDerivWithinAt (SupplyRegionCert.supports_of_check hr).circuit
          (uniqueDiffOn_Icc hT') hφ₀ ht).1)
    (fun t _ i => ?_) (fun i => ?_) T (right_mem_Icc.2 hT'.le)
  · refine hle.trans fun i => le_trans (le_of_eq ?_) (hf i).2.2.2
    simp [Finset.sum_apply]
  · rw [hd]
    refine (SupplyRegionCert.value_rate_le hr (y t) _ i).trans (le_of_eq ?_)
    simp [dotProduct, sq]
  · simpa [hy₀, Finset.sum_apply] using (hf i).1

/-- **An accepted certificate proves that the supply holds up after a power-up** with the standby
current `w₀` until the time `T`. -/
theorem holdsUpAfter_of_check (h : cert.check c p q L u w₀ T = true) :
    c.HoldsUpAfter p q L (fun j => (u.getD j 0 : ℝ)) w₀ T := by
  intro φ₀ i₀ hφ₀ h₀ τ w φ i hτ hτ₀ hs₀ hφ hs hw
  have hr : cert.region.check c p q L u = true := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1.1.1
  have hS := SupplyRegionCert.supports_of_check hr
  obtain ⟨D, x₀, hx₀, hD⟩ := hS.exists_isLoop
  have hl : cert.region.rest.length ≤ (c.withClamp p q).size := by
    have := hS.rest
    simp only [Netlist.isSteadyAt, isEquilibriumSparse, Bool.and_eq_true, Nat.ble_eq] at this
    exact this.1
  have h₁ := value_le_one h hD (hx₀ ▸ realOfList_origin hl) hφ₀ h₀
  refine (SupplyRegionCert.keeps hr hD).floor_lt hτ ?_ hφ hs hw
  rw [hτ₀, SupplyFloorCert.state_congr (c := c.withClamp p q) D hs₀]
  exact h₁

/-! ### The claim is not vacuous -/

/-- A trajectory with constant inputs may start later. -/
private theorem isLoadedTrajectoryOn_shift {v : Fin c.inputs → ℝ} {w : ℝ → ℝ}
    {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (h : c.IsLoadedTrajectoryOn p q v w φ i (Ici 0)) (a : ℝ) :
    c.IsLoadedTrajectoryOn p q v (fun t => w (t - a)) (fun t => φ (t - a)) (fun t => i (t - a))
      (Ici a) where
  kcl t ht := h.kcl (t - a) (sub_nonneg.2 ht)
  law t ht b := by
    have := h.law (t - a) (sub_nonneg.2 ht) b
    have hd {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' (Ici 0) (t - a)) :
        HasDerivWithinAt (fun t => f (t - a)) f' (Ici a) t :=
      (hf.comp t ((hasDerivWithinAt_id t _).sub_const a) fun s hs => sub_nonneg.2 hs).congr_deriv
        (mul_one f')
    cases hb : ((c.withClamp p q).branches.get b).elem <;> rw [hb] at this <;>
      first | exact this | exact hd this

/-- **A power-up and a load that draws its full current and power.** From zero charge there is a
trajectory with the standby current on `[0, T]`, and one that continues it on `[T, ∞)`, whose load
current is `maxCurrent + maxPower / v` at all times, for the voltage `v` at the load. -/
theorem exists_start (h : cert.check c p q L u w₀ T = true) :
    ∃ φ₀ i₀ w φ i, c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) (fun _ => w₀) φ₀ i₀
        (Icc 0 T) ∧ (c.withClamp p q).stored (φ₀ 0) (i₀ 0) = 0 ∧
      c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) w φ i (Ici T) ∧
      (c.withClamp p q).stored (φ T) (i T) = (c.withClamp p q).stored (φ₀ T) (i₀ T) ∧
      ∀ t ≥ (T : ℝ),
        w t = L.maxCurrent + L.maxPower / (potential (φ t) p - potential (φ t) q) := by
  have hr : cert.region.check c p q L u = true := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1.1.1
  have hS := SupplyRegionCert.supports_of_check hr
  obtain ⟨w₁, φ₀, i₀, -, hφ₀, hs₀, hw₁⟩ :=
    hS.exists_lipschitzLoad (LipschitzWith.const (w₀ : ℝ)) 0 0
  obtain ⟨w, φ, i, -, hφ, hs, hw⟩ := hS.exists_continued (φ₀ T) (i₀ T)
  obtain rfl : w₁ = fun _ => (w₀ : ℝ) := funext hw₁
  have h₀ : (c.withClamp p q).stored (φ₀ 0) (i₀ 0) = 0 := by
    have h₁ (k : ℕ) : potential (0 : Fin c.nodes → ℝ) k = 0 := by
      unfold potential
      split <;> rfl
    rw [hs₀]
    ext b
    simp only [Netlist.stored]
    split
    · exact mul_eq_zero_of_right _ ((congrArg₂ _ (h₁ _) (h₁ _)).trans (sub_self 0))
    · exact mul_zero _
    · rfl
  have hφ₀' : c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) (fun _ => w₀) φ₀ i₀
      (Icc 0 T) := Netlist.IsTrajectoryOn.mono hφ₀ fun _ hs => hs.1
  have hφ' := isLoadedTrajectoryOn_shift hφ T
  have hs' : (c.withClamp p q).stored (φ (T - T)) (i (T - T)) =
      (c.withClamp p q).stored (φ₀ T) (i₀ T) := by rwa [sub_self]
  have hL := hS.load
  simp only [SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hfl := (holdsUpAfter_of_check h).floor_lt hφ₀' h₀ hs' hφ' fun t _ hv => by
    have hP : (0 : ℝ) ≤ L.maxPower := Rat.cast_nonneg.2 hL.1.2
    have hF : (0 : ℝ) < L.floor := Rat.cast_pos.2 hL.1.1
    rw [hw, max_eq_left hv]
    exact ⟨(Rat.cast_le.2 hL.2).trans (le_add_of_nonneg_right (div_nonneg hP (hF.le.trans hv))),
      le_rfl⟩
  exact ⟨φ₀, i₀, _, _, _, hφ₀', h₀, hφ', hs', fun t ht => by rw [hw, max_eq_left (hfl t ht).le]⟩

end SupplyStartCert

end Cslib.Electrical
