/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ClampedNetlist
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.ODE.UnstableEquilibrium
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Circuits with supply rails that need not settle

The refutation counterpart of `CslibFrontier.Languages.Electrical.ClampedNetlist`. A certificate
proves that a circuit with **one stated clamp law and one stated constant input** has two
trajectories that do not approach each other (`Netlist.NeedNotSettle`).

## The two sides are not symmetric

* An accepted `Cslib.Electrical.ClampCert` is about **every** nondecreasing clamp law and every
  input.
* An accepted `Cslib.Electrical.ClampRefutation` is about the law of the `Rails` and the input in
  the statement, and nothing else. With other rails, another conductance or another input the
  circuit may settle from every start. With these it **need not** settle: some trajectories do not
  come together. Whether the physical circuit reaches such a start is not decided.
* If neither is found, nothing is known.

They cannot both be accepted for the same circuit and clamp (`ClampRefutation.check_eq_false`).

## The law

`Rails.current`: no current between the rails `lo < hi`, then a finite conductance. It is
nondecreasing and Lipschitz, so the trajectories of the statement are classical ones, and both
kinds of certificate below give trajectories that exist on `[0, ∞)`.

## The certificates

* **`latch`**: two steady states with the same input, whose capacitor charges or inductor fluxes
  differ. Each is a constant trajectory, so the circuit **can stay stuck** in either. It is not
  claimed that it reaches them from another start, or that either is stable.
* **`unstable`**: one steady state `z₀` with the clamp voltage strictly between the rails, where the
  clamp carries no current, and a certificate that the linear circuit has a growing mode
  (`Cslib.LinearAlgebra.InstabilityCert`, with a positive rate). Then **almost no trajectory
  converges to `z₀`**: for almost every choice of node potentials and branch currents, in the sense
  of Lebesgue measure, the trajectories from their charges and fluxes do not
  (`ClampRefutation.ae_not_tendsto_of_check`). In particular such starts are arbitrarily near every
  start (`ClampRefutation.exists_not_tendsto_of_check`). The certificate does not say what these
  trajectories do instead. In particular it **does not prove a sustained oscillation**: they may
  reach another steady state or, if the clamp does not limit them, grow for ever.

## Main definitions

* `Cslib.Electrical.Rails`, `Cslib.Electrical.Rails.current`.
* `Cslib.Electrical.Netlist.NeedNotSettle`: the conclusion.
* `Cslib.Electrical.ClampRefutation`, `Cslib.Electrical.ClampRefutation.check`.

## Main results

* `Cslib.Electrical.ClampRefutation.needNotSettle_of_check`: soundness.
* `Cslib.Electrical.ClampRefutation.ae_not_tendsto_of_check`: almost no trajectory converges to an
  unstable rest state.
* `Cslib.Electrical.ClampRefutation.exists_not_tendsto_of_check`: the dense set of starts.
* `Cslib.Electrical.ClampRefutation.check_eq_false`: consistency with `ClampCert`.
-/

public section

open MeasureTheory Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open scoped NNReal

namespace Cslib.Electrical

/-! ### Supply rails -/

/-- Supply rails: a clamp that carries no current between the voltages `lo` and `hi` and has the
conductance `conductance` beyond them. -/
structure Rails where
  /-- The lower rail, in volts. -/
  lo : ℚ
  /-- The upper rail, in volts. -/
  hi : ℚ
  /-- The conductance beyond the rails, in siemens. -/
  conductance : ℚ
  deriving DecidableEq, Repr

namespace Rails

variable (R : Rails)

/-- The rails are in order and conduct. -/
@[expose] def check : Bool := R.lo < R.hi && 0 < R.conductance

/-- The current of the clamp at the voltage `v`, over the rationals or the reals. -/
@[expose] def current {K : Type*} [Field K] [LinearOrder K] (v : K) : K :=
  R.conductance * (max (v - R.hi) 0 + min (v - R.lo) 0)

variable {R}

private theorem current_ratCast (v : ℚ) : R.current (v : ℝ) = (R.current v : ℚ) := by
  simp [current]

private theorem conductance_pos (h : R.check = true) : (0 : ℝ) < R.conductance := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.2

/-- The law of the rails is nondecreasing. -/
theorem monotone_current (h : R.check = true) : Monotone (R.current (K := ℝ)) := fun a b hab =>
  mul_le_mul_of_nonneg_left (add_le_add (max_le_max_right _ (by linarith))
    (min_le_min_right _ (by linarith))) (conductance_pos h).le

private theorem current_eq_zero {v : ℝ} (hl : R.lo ≤ v) (hh : v ≤ R.hi) : R.current v = 0 := by
  rw [current, max_eq_right (by linarith), min_eq_right (by linarith), add_zero, mul_zero]

variable (R) in
/-- The law of the rails is Lipschitz. -/
theorem lipschitzWith_current :
    LipschitzWith (‖(R.conductance : ℝ)‖₊ * 2) (R.current (K := ℝ)) := by
  have h (a : ℝ) : LipschitzWith 1 fun v : ℝ => v - a :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  rw [← one_add_one_eq_two]
  exact (lipschitzWith_smul (R.conductance : ℝ)).comp
    (((h _).max_const 0).add ((h _).min_const 0))

end Rails

/-! ### Steady states -/

namespace Netlist

/-- **The clamped circuit need not settle**, with the clamp law `g` and the constant input `u`: some
two trajectories on `[0, ∞)` do not approach each other in the capacitor charges and inductor
fluxes. In particular no state attracts all trajectories (`NeedNotSettle.not_exists_limit`). -/
@[expose] def NeedNotSettle (c : Netlist) (p q : ℕ) (g : ℝ → ℝ) (u : Fin c.inputs → ℝ) : Prop :=
  ∃ φ i φ' i', c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) φ i (Ici 0) ∧
    c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) φ' i' (Ici 0) ∧
    ¬Tendsto (fun t => (c.withClamp p q).stored (φ t) (i t) -
      (c.withClamp p q).stored (φ' t) (i' t)) atTop (𝓝 0)

/-- No state of the charges and fluxes attracts all trajectories of a circuit that need not
settle. -/
theorem NeedNotSettle.not_exists_limit {c : Netlist} {p q : ℕ} {g : ℝ → ℝ} {u : Fin c.inputs → ℝ}
    (h : c.NeedNotSettle p q g u) :
    ¬∃ s, ∀ φ i, c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) φ i (Ici 0) →
      Tendsto (fun t => (c.withClamp p q).stored (φ t) (i t)) atTop (𝓝 s) := fun ⟨s, hs⟩ => by
  obtain ⟨φ, i, φ', i', hφ, hφ', hn⟩ := h
  exact hn (by simpa using (hs φ i hφ).sub (hs φ' i' hφ'))

variable (c : Netlist) (p q : ℕ)

/-- Whether the unknowns `z` are a steady state of the clamped circuit with the rails `R` and the
constant input values `u`. -/
@[expose] def isClampedSteady (R : Rails) (u z : List ℚ) : Bool :=
  c.isSteadyAt p q u (R.current (c.nodeVoltage z p q)) z

/-- The charge or flux of branch `b`, over the rationals. -/
@[expose] def storedAt (z : List ℚ) (b : ℕ) : ℚ :=
  match (c.branch b).elem with
  | .capacitor C => C * c.nodeVoltage z (c.branch b).pos (c.branch b).neg
  | .inductor L => L * z.getD (c.nodes + b) 0
  | _ => 0

variable {c p q}

/-- An accepted steady state solves the modified nodal equations with the current of its clamp. -/
private theorem isSolutionOn_of_isClampedSteady {R : Rails} {u z : List ℚ}
    (h : c.isClampedSteady p q R u z = true) :
    (c.withClamp p q).mna.IsSolutionOn
      (fun _ => ClampCert.clampInput c p q (fun j => (u.getD j 0 : ℝ))
        (R.current ((c.nodeVoltage z p q : ℚ) : ℝ)))
      (fun _ => realOfList (c.withClamp p q).size z) (Ici 0) := by
  rw [Rails.current_ratCast]
  exact isSolutionOn_of_isSteadyAt h

/-- **An accepted steady state is a constant trajectory.** -/
theorem isClampedTrajectoryOn_of_isClampedSteady (hc : (c.withClamp p q).check = true) {R : Rails}
    {u z : List ℚ} (h : c.isClampedSteady p q R u z = true) :
    c.IsClampedTrajectoryOn p q (fun _ => R.current) (fun _ j => (u.getD j 0 : ℝ))
      (fun _ j => realOfList (c.withClamp p q).size z (Fin.castAdd _ j))
      (fun _ b => realOfList (c.withClamp p q).size z (Fin.natAdd _ b)) (Ici 0) :=
  ClampCert.isClampedTrajectoryOn_of_isSolutionOn hc (isSolutionOn_of_isClampedSteady h)
    fun _ _ => congrArg _ (nodeVoltage_cast (c := c.withClamp p q) z p q).symm

private theorem stored_realOfList (z : List ℚ) (b : Fin c.branches.length) :
    c.stored (fun j => realOfList c.size z (Fin.castAdd _ j))
      (fun b => realOfList c.size z (Fin.natAdd _ b)) b = (c.storedAt z b : ℚ) := by
  simp only [stored, storedAt, branch_eq, nodeVoltage_cast]
  split <;> simp_all [realOfList, ofList_apply]

end Netlist

/-! ### The certificates -/

/-- An untrusted certificate of `Netlist.NeedNotSettle` for the law of the rails and a constant
input. A list of unknowns gives the node potentials, then the branch currents, the clamp last. -/
inductive ClampRefutation where
  /-- Two steady states with different charges or fluxes. -/
  | latch (z₁ z₂ : List ℚ)
  /-- A steady state `z₀` between the rails, where the linear circuit has a growing mode: the
  decoupling of the clamped circuit with its input data, and the symmetric matrix `P` with the
  instability certificate of the reduced state matrix. -/
  | unstable (dec : SparseDecouplingCert) (real : SparseRealizationCert) (z₀ : List ℚ)
      (P : List (List ℚ)) (inst : InstabilityCert)

namespace ClampRefutation

/-- Whether the certificate is accepted for the circuit `c` clamped from node `p` to node `q`, with
the rails `R` and the constant input values `u`. -/
@[expose] def check (cert : ClampRefutation) (c : Netlist) (p q : ℕ) (R : Rails) (u : List ℚ) :
    Bool :=
  let c' := c.withClamp p q
  c.check && c'.check && R.check && match cert with
  | latch z₁ z₂ => c.isClampedSteady p q R u z₁ && c.isClampedSteady p q R u z₂ &&
      (List.range c'.branches.length).any fun b => c'.storedAt z₁ b != c'.storedAt z₂ b
  | unstable dec real z₀ P inst => c.isClampedSteady p q R u z₀ &&
      R.lo < c.nodeVoltage z₀ p q && c.nodeVoltage z₀ p q < R.hi &&
      dec.check c'.size c'.eSparse c'.fSparse &&
      real.check dec c'.size c'.eSparse c'.fSparse c'.gSparse &&
      0 ≤ ClampCert.resistance c p q dec real &&
      inst.check dec.k dec.A P && 0 < inst.rate

variable {c : Netlist} {p q : ℕ} {R : Rails} {u : List ℚ}

private theorem latch_sound {z₁ z₂ : List ℚ} (h : (latch z₁ z₂).check c p q R u = true) :
    c.NeedNotSettle p q R.current fun j => (u.getD j 0 : ℝ) := by
  simp only [check, Bool.and_eq_true, List.any_eq_true, List.mem_range, bne_iff_ne] at h
  obtain ⟨⟨⟨-, hc⟩, -⟩, ⟨h₁, h₂⟩, b, hb, hne⟩ := h
  refine ⟨_, _, _, _, Netlist.isClampedTrajectoryOn_of_isClampedSteady hc h₁,
    Netlist.isClampedTrajectoryOn_of_isClampedSteady hc h₂, fun hlim => hne ?_⟩
  have h₀ := sub_eq_zero.1 (congrFun (tendsto_nhds_unique tendsto_const_nhds hlim) ⟨b, hb⟩)
  have h (z : List ℚ) := Netlist.stored_realOfList (c := c.withClamp p q) z ⟨b, hb⟩
  exact_mod_cast (h z₁).symm.trans (h₀.trans (h z₂))

/-- A mode that grows in the Euclidean norm grows in the greatest coordinate. -/
private theorem tendsto_norm_of_toLp {n : ℕ} {f : ℝ → Fin n → ℝ}
    (h : Tendsto (fun t => ‖WithLp.toLp 2 (f t)‖) atTop atTop) :
    Tendsto (fun t => ‖f t‖) atTop atTop := by
  rw [tendsto_norm_atTop_iff_cobounded] at h ⊢
  exact (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin n => ℝ).antilipschitzWith.tendsto_cobounded.comp h

/-- The current of a nondecreasing clamp law behind a resistance is unique. -/
private theorem eq_of_eq_apply_sub_mul {g : ℝ → ℝ} (hg : Monotone g) {r η w w' : ℝ} (hr : 0 ≤ r)
    (hw : w = g (η - r * w)) (hw' : w' = g (η - r * w')) : w = w' := by
  have key {a b : ℝ} (ha : a = g (η - r * a)) (hb : b = g (η - r * b)) (h : a ≤ b) : b ≤ a := by
    rw [ha, hb]
    exact hg (by gcongr)
  rcases le_total w w' with h | h
  · exact h.antisymm (key hw hw' h)
  · exact (key hw' hw h).antisymm h

/-- The state of a trajectory solves the differential equation in which `W`, a function of the
voltage of the circuit without the clamp current, replaces the clamp law and the resistance that the
clamp sees. The hypothesis `hD` is `ClampCert.exists_loop_of_decoupling`. -/
private theorem hasDerivWithinAt_state {c : Netlist} {p q : ℕ} {κ ρ : Type*} [Fintype κ]
    [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
    (D : (c.withClamp p q).mna.IndexOneDecoupling κ ρ) {f : (Fin c.inputs → ℝ) → κ → ℝ}
    {e : (Fin c.inputs → ℝ) → ℝ} {b l : κ → ℝ} {r : ℝ} {g W : ℝ → ℝ}
    (hD : ∀ (x : κ → ℝ) (v : Fin c.inputs → ℝ) (w : ℝ),
      D.A *ᵥ x + D.B *ᵥ ClampCert.clampInput c p q v w + D.c = D.A *ᵥ x + w • b + f v ∧
      potential (fun j => D.reconstruct x (ClampCert.clampInput c p q v w) (Fin.castAdd _ j)) p -
        potential (fun j => D.reconstruct x (ClampCert.clampInput c p q v w) (Fin.castAdd _ j)) q =
        e v - (l ⬝ᵥ x + r * w))
    (hW : ∀ {η} w, w = g (η - r * w) → w = W η) (hc : (c.withClamp p q).check = true)
    {v : Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (hφ : c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => v) φ i (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun t => D.Q₁' *ᵥ (Fin.append (φ t) (i t) : Fin (c.withClamp p q).size → ℝ))
      (D.A *ᵥ (D.Q₁' *ᵥ (Fin.append (φ t) (i t) : Fin (c.withClamp p q).size → ℝ)) +
        W (e v - l ⬝ᵥ (D.Q₁' *ᵥ (Fin.append (φ t) (i t) : Fin (c.withClamp p q).size → ℝ))) • b +
        f v) (Ici 0) t := by
  obtain ⟨hrec, hder⟩ := (D.isSolutionOn_iff (uniqueDiffOn_Ici 0)).1 (hφ.isSolutionOn hc)
  set x := D.Q₁' *ᵥ (Fin.append (φ t) (i t) : Fin (c.withClamp p q).size → ℝ)
  set w := g (potential (φ t) p - potential (φ t) q)
  have hφt : φ t = fun j =>
      D.reconstruct x (ClampCert.clampInput c p q v w) (Fin.castAdd _ j) := funext fun j =>
    (Fin.append_left (φ t) (i t) j).symm.trans (congrFun (hrec t ht) _)
  have hw : w = W (e v - l ⬝ᵥ x) := hW w (by
    rw [sub_sub, ← (hD x v w).2]
    exact congrArg (fun f => g (potential f p - potential f q)) hφt)
  rw [← hw]
  exact (hder t ht).congr_deriv (hD x v w).1

/-- **The clamped circuit as an ordinary differential equation** near a steady state `z₀` between
the rails: with the state `x` of a decoupling, `x' = F x` for a Lipschitz field `F` that is linear
near the state of `z₀`, since the clamp carries no current there. The solutions on `[0, ∞)` are
exactly the states of the trajectories of the circuit. -/
private theorem exists_field {dec : SparseDecouplingCert} {real : SparseRealizationCert}
    {z₀ : List ℚ} {P : List (List ℚ)} {inst : InstabilityCert}
    (h : (unstable dec real z₀ P inst).check c p q R u = true) :
    ∃ (D : (c.withClamp p q).mna.IndexOneDecoupling (Fin dec.k) (Fin dec.r))
      (F : (Fin dec.k → ℝ) → Fin dec.k → ℝ) (K : ℝ≥0) (r : ℝ),
      D.A = realOfRows dec.k dec.k dec.A ∧ LipschitzWith K F ∧ 0 < r ∧
      (∀ x ∈ Metric.closedBall (D.Q₁' *ᵥ realOfList _ z₀) r,
        F x = D.A *ᵥ (x - D.Q₁' *ᵥ realOfList _ z₀)) ∧
      (∀ x : ℝ → Fin dec.k → ℝ, IsIntegralCurveOn x (fun _ => F) (Ici 0) →
        ∃ φ i, c.IsClampedTrajectoryOn p q (fun _ => R.current) (fun _ j => (u.getD j 0 : ℝ)) φ i
          (Ici 0) ∧ ∀ t, D.Q₁' *ᵥ (Fin.append (φ t) (i t) : Fin (c.withClamp p q).size → ℝ) =
            x t) ∧
      ∀ φ i, c.IsClampedTrajectoryOn p q (fun _ => R.current) (fun _ j => (u.getD j 0 : ℝ)) φ i
          (Ici 0) →
        IsIntegralCurveOn (fun t => D.Q₁' *ᵥ (Fin.append (φ t) (i t) :
          Fin (c.withClamp p q).size → ℝ)) (fun _ => F) (Ici 0) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hc⟩, hR⟩, ⟨⟨⟨⟨⟨⟨hz, hlo⟩, hhi⟩, hd⟩, he⟩, hr⟩, -⟩, -⟩ := h
  obtain ⟨D, f, e, -, hA, hD⟩ := ClampCert.exists_loop_of_decoupling hd he
  set b := realOfList dec.k (ClampCert.clampColumn c real)
  set l := realOfList dec.k (ClampCert.clampRow c p q dec)
  obtain ⟨W, hWK, hW, hW₀⟩ := Cslib.ForMathlib.exists_lipschitz_resolvent
    (Rails.monotone_current hR) R.lipschitzWith_current (Rat.cast_nonneg.2 hr : (0 : ℝ) ≤ _)
  set v : Fin c.inputs → ℝ := fun j => (u.getD j 0 : ℝ)
  set z : Fin (c.withClamp p q).size → ℝ := realOfList _ z₀
  have hV := Netlist.nodeVoltage_cast (c := c.withClamp p q) z₀ p q
  have hlo' : (R.lo : ℝ) < (c.nodeVoltage z₀ p q : ℚ) := Rat.cast_lt.2 hlo
  have hhi' : ((c.nodeVoltage z₀ p q : ℚ) : ℝ) < R.hi := Rat.cast_lt.2 hhi
  have hsol : (c.withClamp p q).mna.IsSolutionOn (fun _ => ClampCert.clampInput c p q v 0)
      (fun _ => z) (Ici 0) := by
    have := Netlist.isSolutionOn_of_isClampedSteady hz
    rwa [Rails.current_eq_zero hlo'.le hhi'.le] at this
  obtain ⟨hrec, hst⟩ := ClampCert.eq_reconstruct_of_const D hsol
  set x₀ := D.Q₁' *ᵥ z
  rw [(hD x₀ v 0).1, zero_smul, add_zero] at hst
  have hv₀ := (hD x₀ v 0).2
  rw [← hrec, mul_zero, add_zero] at hv₀
  let Ll : (Fin dec.k → ℝ) →L[ℝ] ℝ := ∑ i, l i • ContinuousLinearMap.proj i
  have hLl (x : Fin dec.k → ℝ) : Ll x = l ⬝ᵥ x := by simp [Ll, dotProduct]
  let LA := D.A.mulVecLin.toContinuousLinearMap
  let Lb : ℝ →L[ℝ] Fin dec.k → ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hcont : Continuous fun x => e v - Ll x := by fun_prop
  have hnear : ∀ᶠ x in 𝓝 x₀, (R.lo : ℝ) < e v - Ll x ∧ e v - Ll x < R.hi := by
    have hx₀ : e v - Ll x₀ = (c.nodeVoltage z₀ p q : ℚ) := by
      rw [hLl, ← hv₀]
      exact hV
    have hlim := hcont.tendsto' x₀ _ hx₀
    exact (hlim.eventually_const_lt hlo').and (hlim.eventually_lt_const hhi')
  obtain ⟨r, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  refine ⟨D, fun x => LA x + Lb (W (e v - Ll x)) + f v, _, r, hA,
    (LA.lipschitzWith.add (Lb.lipschitzWith.comp (hWK.comp
      ((LipschitzWith.const (e v)).sub Ll.lipschitzWith)))).add (LipschitzWith.const (f v)),
    hr₀, fun x hx => ?_, fun x hx => ?_, fun φ i hφ t ht => ?_⟩
  · have hx' := hball hx
    beta_reduce
    rw [hW₀ _ (Rails.current_eq_zero hx'.1.le hx'.2.le), map_zero, add_zero, mulVec_sub,
      sub_eq_add_neg, neg_eq_of_add_eq_zero_right hst]
    rfl
  · refine ⟨_, _, ClampCert.isClampedTrajectoryOn_of_isSolutionOn
      (w := fun t => W (e v - Ll (x t))) hc (D.isSolutionOn_reconstruct
      (u := fun t => ClampCert.clampInput c p q v (W (e v - Ll (x t)))) (x := x)
      fun t ht => (hx t ht).congr_deriv (hD (x t) v _).1.symm) fun t ht => ?_, fun t => ?_⟩
    · rw [(hD (x t) v _).2, hLl, ← sub_sub]
      exact hW _
    · exact (congrArg (D.Q₁' *ᵥ ·) Fin.append_castAdd_natAdd).trans (D.Q₁'_mulVec_reconstruct _ _)
  · exact (hasDerivWithinAt_state D hD (fun w hw => eq_of_eq_apply_sub_mul
      (Rails.monotone_current hR) (Rat.cast_nonneg.2 hr) hw (hW _)) hc hφ ht).congr_deriv
      (by
        rw [← hLl]
        rfl)

/-- The charges and fluxes determine the state of a decoupling, and the state determines them. -/
private theorem state_eq {c : Netlist} {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ]
    [DecidableEq ρ] (D : c.mna.IndexOneDecoupling κ ρ) (φ : Fin c.nodes → ℝ)
    (i : Fin c.branches.length → ℝ) :
    D.Q₁' *ᵥ (Fin.append φ i : Fin c.size → ℝ) = D.P₁ *ᵥ Fin.append 0 (c.stored φ i) := by
  rw [← D.P₁_mul_E, ← mulVec_mulVec]
  exact congrArg _ (c.mna_E_mulVec_append φ i)

/-- Equal states of a decoupling have equal charges and fluxes. -/
private theorem stored_eq_of_state_eq {c : Netlist} {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    [DecidableEq κ] [DecidableEq ρ] (D : c.mna.IndexOneDecoupling κ ρ) {φ φ' : Fin c.nodes → ℝ}
    {i i' : Fin c.branches.length → ℝ}
    (h : D.Q₁' *ᵥ (Fin.append φ i : Fin c.size → ℝ) = D.Q₁' *ᵥ Fin.append φ' i') :
    c.stored φ i = c.stored φ' i' := by
  refine Netlist.stored_eq_iff.2 ?_
  rw [D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec, h, mulVec_mulVec]

/-- The charges and fluxes are continuous in the potentials and currents. -/
private theorem continuous_stored (c : Netlist) :
    Continuous fun s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ) => c.stored s.1 s.2 := by
  have h (s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ)) :
      c.stored s.1 s.2 = fun b => (c.mna.E *ᵥ Fin.append s.1 s.2) (Fin.natAdd _ b) := by
    rw [c.mna_E_mulVec_append]
    exact funext fun b => (Fin.append_right _ _ b).symm
  simp only [h]
  exact continuous_pi fun b => (continuous_apply _).comp
    (continuous_const.matrix_mulVec (by fun_prop))

/-- For almost every choice of potentials and currents, the state of a decoupling is outside a given
null set, since it is a surjective linear function of them. -/
private theorem ae_state_notMem {c : Netlist} {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    [DecidableEq κ] [DecidableEq ρ] (D : c.mna.IndexOneDecoupling κ ρ) {N : Set (κ → ℝ)}
    (hN : volume N = 0) :
    ∀ᵐ s : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ),
      D.Q₁' *ᵥ (Fin.append s.1 s.2 : Fin c.size → ℝ) ∉ N := by
  let L : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ) →ₗ[ℝ] κ → ℝ :=
    D.Q₁'.mulVecLin ∘ₗ
      { toFun := fun s => (Fin.append s.1 s.2 : Fin c.size → ℝ)
        map_add' := fun s s' => funext fun k => by
          refine Fin.addCases (fun j => ?_) (fun b => ?_) k <;> simp
        map_smul' := fun a s => funext fun k => by
          refine Fin.addCases (fun j => ?_) (fun b => ?_) k <;> simp }
  have hL : Function.Surjective L := fun x => by
    refine ⟨(fun j => (D.Q₁ *ᵥ x) (Fin.castAdd _ j), fun b => (D.Q₁ *ᵥ x) (Fin.natAdd _ b)), ?_⟩
    change D.Q₁' *ᵥ (Fin.append _ _ : Fin c.size → ℝ) = x
    rw [Fin.append_castAdd_natAdd, mulVec_mulVec, D.Q₁'_Q₁, one_mulVec]
  have : (volume : Measure ((Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact ((ae_comp_linearMap_mem_iff L volume volume hL (measurableSet_toMeasurable _ N).compl).2
    (measure_eq_zero_iff_ae_notMem.1 ((measure_toMeasurable N).trans hN))).mono
    fun s hs h => hs (subset_toMeasurable _ N h)

/-- **Almost no trajectory comes to an unstable rest state.** Let an `unstable` certificate be
accepted, with the steady state `z₀`. For almost every choice of node potentials `φ₀` and branch
currents `i₀`, no trajectory on `[0, ∞)` that starts with their charges and fluxes converges, in the
charges and fluxes, to `z₀`: the exceptions have Lebesgue measure zero. What the trajectories do
instead is not claimed, and "almost every" does not decide any one start, such as all zeros. -/
theorem ae_not_tendsto_of_check {dec : SparseDecouplingCert} {real : SparseRealizationCert}
    {z₀ : List ℚ} {P : List (List ℚ)} {inst : InstabilityCert}
    (h : (unstable dec real z₀ P inst).check c p q R u = true) :
    ∀ᵐ s : (Fin c.nodes → ℝ) × (Fin (c.withClamp p q).branches.length → ℝ), ∀ φ i,
      c.IsClampedTrajectoryOn p q (fun _ => R.current) (fun _ j => (u.getD j 0 : ℝ)) φ i (Ici 0) →
      (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored s.1 s.2 →
      ¬Tendsto (fun t => (c.withClamp p q).stored (φ t) (i t)) atTop
        (𝓝 ((c.withClamp p q).stored
          (fun j => realOfList (c.withClamp p q).size z₀ (Fin.castAdd _ j))
          fun b => realOfList (c.withClamp p q).size z₀ (Fin.natAdd _ b))) := by
  obtain ⟨D, F, K, r, hA, hF, hr, hlin, -, hstate⟩ := exists_field h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨-, hinst⟩, hrate⟩ := h
  have hgrow := tendsto_norm_of_toLp (InstabilityCert.tendsto_norm_of_check hinst hrate)
  have hnull := Cslib.ForMathlib.volume_setOf_tendsto_eq_zero hF Metric.isOpen_ball
    (f := -(D.A *ᵥ (D.Q₁' *ᵥ realOfList _ z₀)))
    (fun x hx => by rw [hlin x (Metric.ball_subset_closedBall hx), mulVec_sub, sub_eq_add_neg])
    (by
      rw [hA]
      exact fun C => ((eventually_ge_atTop 0).and (hgrow.eventually_gt_atTop C)).exists)
  filter_upwards [ae_state_notMem D hnull] with s hs φ i hφ h₀ hlim
  refine hs ⟨_, ?_, hstate φ i hφ, _, Metric.mem_ball_self hr, ?_⟩
  · exact (state_eq D _ _).trans ((congrArg (fun y => D.P₁ *ᵥ Fin.append 0 y) h₀).trans
      (state_eq D _ _).symm)
  · have hP : Continuous fun y : Fin (c.withClamp p q).branches.length → ℝ =>
        D.P₁ *ᵥ Fin.append 0 y := continuous_const.matrix_mulVec (by fun_prop)
    have hz := (congrArg (D.Q₁' *ᵥ ·) Fin.append_castAdd_natAdd).symm.trans
      (state_eq D (fun j => realOfList (c.withClamp p q).size z₀ (Fin.castAdd _ j))
        fun b => realOfList (c.withClamp p q).size z₀ (Fin.natAdd _ b))
    rw [hz]
    exact ((hP.tendsto _).comp hlim).congr fun t => (state_eq D _ _).symm

/-- **An unstable rest state does not collect the trajectories.** Let an `unstable` certificate be
accepted, with the steady state `z₀`. Arbitrarily near, in the charges and fluxes, to every choice
of node potentials `φ₀` and branch currents `i₀` there starts a trajectory on `[0, ∞)` whose charges
and fluxes do not converge to those of `z₀`. What it does instead is not claimed. -/
theorem exists_not_tendsto_of_check {dec : SparseDecouplingCert} {real : SparseRealizationCert}
    {z₀ : List ℚ} {P : List (List ℚ)} {inst : InstabilityCert}
    (h : (unstable dec real z₀ P inst).check c p q R u = true) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamp p q).branches.length → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ i, c.IsClampedTrajectoryOn p q (fun _ => R.current) (fun _ j => (u.getD j 0 : ℝ)) φ i
        (Ici 0) ∧
      dist ((c.withClamp p q).stored (φ 0) (i 0)) ((c.withClamp p q).stored φ₀ i₀) < ε ∧
      ¬Tendsto (fun t => (c.withClamp p q).stored (φ t) (i t)) atTop
        (𝓝 ((c.withClamp p q).stored
          (fun j => realOfList (c.withClamp p q).size z₀ (Fin.castAdd _ j))
          fun b => realOfList (c.withClamp p q).size z₀ (Fin.natAdd _ b))) := by
  obtain ⟨D, F, K, -, -, hF, -, -, htraj, -⟩ := exists_field h
  obtain ⟨s, hs, hnear⟩ := (Measure.dense_of_ae
    (ae_not_tendsto_of_check h)).inter_nhds_nonempty
    (((continuous_stored (c.withClamp p q)).tendsto (φ₀, i₀)).eventually
      (Metric.ball_mem_nhds _ hε))
  obtain ⟨x, hx₀, hx⟩ := Cslib.ForMathlib.exists_isIntegralCurve_of_lipschitzWith hF
    (D.Q₁' *ᵥ (Fin.append s.1 s.2 : Fin (c.withClamp p q).size → ℝ))
  obtain ⟨φ, i, hφ, hxφ⟩ := htraj x (hx.isIntegralCurveOn _)
  have h₀ := stored_eq_of_state_eq D ((hxφ 0).trans hx₀)
  exact ⟨φ, i, hφ, h₀ ▸ hnear, hs φ i hφ h₀⟩

/-- **An accepted certificate proves that the circuit need not settle**, for the law of the rails
and the constant input in the statement. -/
theorem needNotSettle_of_check {cert : ClampRefutation} (h : cert.check c p q R u = true) :
    c.NeedNotSettle p q R.current fun j => (u.getD j 0 : ℝ) := by
  cases cert with
  | latch z₁ z₂ => exact latch_sound h
  | unstable dec real z₀ P inst =>
    obtain ⟨φ, i, hφ, -, hn⟩ := exists_not_tendsto_of_check h 0 0 one_pos
    simp only [check, Bool.and_eq_true] at h
    refine ⟨φ, i, _, _, hφ,
      Netlist.isClampedTrajectoryOn_of_isClampedSteady h.1.1.2 h.2.1.1.1.1.1.1.1, fun hlim => hn ?_⟩
    exact tendsto_sub_nhds_zero_iff.1 hlim

/-- **Consistency with `ClampCert`.** The two checkers never both accept the same clamped circuit,
whatever the rails and the input of the failure certificate. -/
theorem check_eq_false {settle : ClampCert} {fail : ClampRefutation}
    (h : settle.check c p q = true) : fail.check c p q R u = false := by
  refine Bool.eq_false_iff.2 fun hf => ?_
  have hR : R.check = true := by
    simp only [check, Bool.and_eq_true] at hf
    exact hf.1.2
  obtain ⟨φ₀, i₀, -, hlim⟩ := ClampCert.exists_steady h (Rails.monotone_current hR)
    R.lipschitzWith_current.continuous fun j => (u.getD j 0 : ℝ)
  exact (needNotSettle_of_check hf).not_exists_limit ⟨_, hlim⟩

end ClampRefutation

end Cslib.Electrical
