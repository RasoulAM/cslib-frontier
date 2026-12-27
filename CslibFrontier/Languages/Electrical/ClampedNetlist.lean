/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.PositiveRealCertificate
public import CslibFrontier.Foundations.Analysis.ODE.MonotoneFeedback
public import CslibFrontier.Languages.Electrical.SparseDecoupling
import CslibFrontier.Foundations.Analysis.ODE.PolytopicLyapunov

/-!
# Circuits with one clamp: any two trajectories approach each other exponentially

An amplifier whose output reaches its supply rails, or a node with a limiter, is modelled here as a
linear netlist with one extra branch, the **clamp**, whose current `g t v` is a nondecreasing
function of its voltage `v`. A certificate proves **pairwise exponential convergence**: any two
trajectories with the same law and the same input approach each other exponentially, however far
apart they start and whatever nondecreasing law the clamp follows. Both may keep moving for ever, if
the input or the law varies in time. A linear stability certificate says nothing of this kind, since
it holds only while the clamp carries no current.

## The model

* **The clamped netlist** (`Cslib.Electrical.Netlist.withClamp`) is `c` with a current source from
  node `p` to node `q`, driven by a new input port. `Netlist.IsClampedTrajectoryOn` feeds this port
  the current `g t (φ_p - φ_q)`, so its trajectories obey the Kirchhoff semantics of
  `CslibFrontier.Languages.Electrical.LinearCircuit` with the clamp current in the node equations.
  The augmentation is meant for a **well-formed** `c` (`Netlist.check`): then no source of `c`
  refers to the port `c.inputs`, which is the clamp's. A source of `c` with that dangling reference
  would read the clamp current after the augmentation, so the checker requires `c.check` as well as
  that of `c.withClamp p q`.
* **The law** may be any `g : ℝ → ℝ → ℝ` with `g t` nondecreasing for each `t ≥ 0`: rails at any
  voltages, soft or steep, varying in time, or no clamp at all (`g = 0`). It need not be
  continuous.
* **No wind-up.** The clamp current is a function of the time and of the present voltage of the
  clamp alone: it has no state. It limits that voltage only as far as the law is steep. An amplifier
  whose internal state runs on while its output is stuck (integrator wind-up, delayed overload
  recovery), a slew-rate limit and a second clipping stage are different models, and nothing is
  claimed about them; for some of them the statement is false.
* **The clamped node needs no capacitor.** The voltage of the clamp is then an algebraic function
  of the state and of the clamp's own current, `φ_q - φ_p = C x + D w` with `D ≥ 0` the resistance
  that the clamp sees at once. The certificate covers this feedthrough.

## The certificate

The index-one decoupling of the modified nodal equations of `c.withClamp p q` gives the circuit
seen by the clamp, `x' = A x + B w`, `y = C x + D w`, from the clamp current `w` to
`y = φ_q - φ_p`. The difference of two trajectories solves it with `w` the difference of the clamp
currents, and monotonicity of the law gives `w y ≤ 0`: the clamp never supplies energy to the
difference. A positive-real certificate for the system with `A + α` in place of `A`
(`Cslib.LinearAlgebra.RatLTI.positiveRealRows`) then makes a storage `xᵀ P x` decay at the rate
`2 α` (`Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_exp_of_positiveReal`). Everything in the
certificate is untrusted, and the kernel checks it (`Cslib.Electrical.ClampCert.check`).

A rejected certificate says nothing about the circuit. Some circuits that settle have no such
certificate: it requires the circuit without the clamp to be stable and passive at the clamp.

## Scope of the conclusion

`Netlist.SettlesWithClamp` is about trajectories on `[0, ∞)` that are **given**, with any
nondecreasing law. The distance is measured in the capacitor charges and inductor fluxes
(`Netlist.stored`). It is not vacuous for laws that are regular enough:

* **Existence.** If the law is also Lipschitz in the voltage on bounded intervals and continuous in
  time (`Cslib.ForMathlib.IsRegularLaw`) and the input is continuous, a trajectory on `[0, ∞)`
  starts from every choice of charges and fluxes that the circuit admits
  (`ClampCert.exists_isClampedTrajectoryOn`). An ideal clamp whose current jumps is **not**
  covered: for a discontinuous law there may be no trajectory in this sense.
* **Uniqueness**, for every nondecreasing law, of the trajectory with given charges and fluxes at
  time `0`, in all potentials and currents (`ClampCert.eqOn_of_isClampedTrajectoryOn`).
* **The steady state.** For a constant input and a continuous nondecreasing law that does not vary
  in time, there is a constant trajectory, and the charges and fluxes of every trajectory converge
  to its values (`ClampCert.exists_steady`).

## Main definitions

* `Cslib.Electrical.Netlist.withClamp`, `Cslib.Electrical.Netlist.IsClampedTrajectoryOn`.
* `Cslib.Electrical.Netlist.SettlesWithClamp`: the conclusion.
* `Cslib.Electrical.ClampCert`, `Cslib.Electrical.ClampCert.check`: the certificate.

## Main results

* `Cslib.Electrical.ClampCert.settlesWithClamp_of_check`: an accepted certificate proves pairwise
  exponential convergence at its rate, which is positive.
* `Cslib.Electrical.ClampCert.exists_isClampedTrajectoryOn`,
  `Cslib.Electrical.ClampCert.eqOn_of_isClampedTrajectoryOn`: existence and uniqueness of the
  trajectory from every start.
* `Cslib.Electrical.ClampCert.exists_steady`: the steady state, and convergence to it.
* `Cslib.Electrical.Netlist.isSolutionOn_of_isSteadyAt`: a checked steady state for a constant clamp
  current is a constant solution.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace Netlist

variable (c : Netlist) (p q : ℕ)

/-- The netlist `c` with a clamp branch from node `p` to node `q`: a current source driven by a
new input port, numbered `c.inputs`. For a well-formed `c` (`Netlist.check`) no source of `c` uses
that number, so the branches of `c` keep their meaning. -/
@[expose] def withClamp : Netlist where
  nodes := c.nodes
  inputs := c.inputs + 1
  branches := c.branches ++ [⟨p, q, .currentSource 0 (some c.inputs)⟩]

/-- **Trajectories of a clamped circuit.** The clamp from `p` to `q` carries the current
`g t (φ_p - φ_q)` at time `t`; the input ports of `c` have the signals `u`. The current of the
clamp is the last entry of `i`. This is a clamp model: it has no internal state that winds up. -/
@[expose] def IsClampedTrajectoryOn (g : ℝ → ℝ → ℝ) (u : ℝ → Fin c.inputs → ℝ)
    (φ : ℝ → Fin c.nodes → ℝ) (i : ℝ → Fin (c.withClamp p q).branches.length → ℝ)
    (s : Set ℝ) : Prop :=
  (c.withClamp p q).IsTrajectoryOn
    (fun t => Fin.snoc (u t) (g t (potential (φ t) p - potential (φ t) q))) φ i s

/-- **Pairwise exponential convergence of the clamped circuit, at the rate `α > 0`**: with one
constant `M` for every clamp law `g`, nondecreasing at each time, and every input `u`, any two
trajectories on `[0, ∞)` with the same law and input approach each other, in all capacitor charges
and inductor fluxes, at least as fast as `M exp (-α t)` times their distance at time `0`. The
trajectories are given: for regular laws, `ClampCert.exists_isClampedTrajectoryOn` gives
one from every start. -/
@[expose] def SettlesWithClamp (α : ℝ) : Prop :=
  0 < α ∧ ∃ M : ℝ, ∀ g : ℝ → ℝ → ℝ, (∀ t ≥ 0, Monotone (g t)) → ∀ u φ i φ' i',
    c.IsClampedTrajectoryOn p q g u φ i (Ici 0) → c.IsClampedTrajectoryOn p q g u φ' i' (Ici 0) →
    ∀ t ≥ 0, ‖WithLp.toLp 2 ((c.withClamp p q).stored (φ t) (i t) -
        (c.withClamp p q).stored (φ' t) (i' t))‖ ≤
      M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 ((c.withClamp p q).stored (φ 0) (i 0) -
        (c.withClamp p q).stored (φ' 0) (i' 0))‖

end Netlist

/-- An untrusted certificate of `Netlist.SettlesWithClamp`. -/
structure ClampCert where
  /-- The index-one decoupling of the modified nodal equations of the clamped circuit. -/
  dec : SparseDecouplingCert
  /-- The input data of its realization. -/
  real : SparseRealizationCert
  /-- The rate `α`. -/
  rate : ℚ
  /-- The storage matrix `P`, with witnesses for `P ≻ 0` and for the matrix inequality. -/
  storage : PositiveRealCert

namespace ClampCert

variable (cert : ClampCert) (c : Netlist) (p q : ℕ)

variable (dec : SparseDecouplingCert) (real : SparseRealizationCert) in
/-- The resistance that the clamp sees at once: the change of `φ_q - φ_p` with the clamp current, at
fixed capacitor charges and inductor fluxes. -/
@[expose] def resistance : ℚ :=
  sparseGet ((real.feedthroughRows dec ((c.withClamp p q).probeSparse [.voltage q p])).getD 0 [])
    c.inputs

variable (real : SparseRealizationCert) in
/-- The coefficients of the clamp current in the state equation. -/
@[expose] def clampColumn : List ℚ := real.B.map fun r => sparseGet r c.inputs

variable (dec : SparseDecouplingCert) in
/-- The coefficients of the state in the voltage `φ_q - φ_p`. -/
@[expose] def clampRow : List ℚ :=
  (List.range dec.k).map (sparseGet ((SparseRealizationCert.outputRows dec
    ((c.withClamp p q).probeSparse [.voltage q p])).getD 0 []))

/-- The circuit seen by the clamp, from the clamp current to `φ_q - φ_p`, with the state matrix
shifted by the rate. -/
@[expose] def model : RatLTI cert.dec.k 1 1 :=
  { A := shiftRows cert.dec.k (-cert.rate) cert.dec.A
    B := cert.real.B.map fun r => [sparseGet r c.inputs]
    C := [clampRow c p q cert.dec]
    D := [[resistance c p q cert.dec cert.real]] }

/-- Whether `cert` is accepted for the circuit `c` clamped from node `p` to node `q`. Both `c` and
the clamped netlist must be well formed: the check of the latter alone would let a source of `c`
refer to the new input port. -/
@[expose] def check : Bool :=
  let c' := c.withClamp p q
  c.check && c'.check && cert.dec.check c'.size c'.eSparse c'.fSparse &&
    cert.real.check cert.dec c'.size c'.eSparse c'.fSparse c'.gSparse && 0 < cert.rate &&
    cert.storage.storage.checkPosDef cert.dec.k cert.storage.P &&
    cert.storage.lmi.checkPosSemidef (cert.dec.k + 1)
      ((cert.model c p q).positiveRealRows cert.storage.P)

variable {cert c p q}

private theorem mulVec_single_last {k m : ℕ} (M : List (List (ℕ × ℚ))) (w : ℝ) :
    realOfSparse k (m + 1) M *ᵥ Pi.single (Fin.last m) w =
      realOfRows k 1 (M.map fun r => [sparseGet r m]) *ᵥ fun _ => w := by
  rw [Matrix.mulVec_single]
  ext i
  cases h : M[(i : ℕ)]? <;>
    simp [h, mulVec, dotProduct, ofSparse_apply, realOfRows, ofLists_apply, ofList_apply]

/-- The system of `model`, without the shift. -/
private noncomputable def system (cert : ClampCert) (c : Netlist) (p q : ℕ) :
    LTISystem (Fin cert.dec.k) (Fin 1) (Fin 1) :=
  { (cert.model c p q).toSystem with A := realOfRows cert.dec.k cert.dec.k cert.dec.A }

private theorem toSystem_model :
    (cert.model c p q).toSystem =
      { cert.system c p q with A := (cert.system c p q).A + (cert.rate : ℝ) • 1 } := by
  simp only [system, RatLTI.toSystem, model, ofLists_shiftRows]
  congr 1
  rw [map_ratCast_sub_smul_one, Rat.cast_neg, neg_smul, sub_neg_eq_add]

private theorem norm_append_zero {m k : ℕ} (v : Fin k → ℝ) :
    ‖WithLp.toLp 2 (Fin.append (0 : Fin m → ℝ) v)‖ = ‖WithLp.toLp 2 v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_add]

/-- The norm of half the difference of the charges and fluxes, read from the equations. -/
private theorem norm_E_half_sub (φ φ' : Fin c.nodes → ℝ) (i i' : Fin c.branches.length → ℝ) :
    ‖WithLp.toLp 2 (c.mna.E *ᵥ ((2⁻¹ : ℝ) • (Fin.append φ i - Fin.append φ' i')))‖ =
      2⁻¹ * ‖WithLp.toLp 2 (c.stored φ i - c.stored φ' i')‖ := by
  rw [mulVec_smul, mulVec_sub, Netlist.mna_E_mulVec_append, Netlist.mna_E_mulVec_append,
    WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
    ← norm_append_zero (m := c.nodes) (c.stored φ i - _)]
  refine congrArg (2⁻¹ * ‖WithLp.toLp 2 ·‖)
    (funext ((Fin.forall_fin_add _).2 ⟨fun k => ?_, fun b => ?_⟩)) <;> simp

/-- Half the difference of the output `φ_q - φ_p`. -/
private theorem probe_half_sub (φ φ' : Fin c.nodes → ℝ) (i i' : Fin c.branches.length → ℝ) :
    realOfRows 1 c.size (c.probeRows [.voltage q p]) *ᵥ
        ((2⁻¹ : ℝ) • (Fin.append φ i - Fin.append φ' i')) =
      fun _ => 2⁻¹ * ((potential φ' p - potential φ' q) - (potential φ p - potential φ q)) := by
  have h (φ : Fin c.nodes → ℝ) (i) := c.probeRows_mulVec [.voltage q p] φ i
  simp only [List.length_singleton] at h
  rw [mulVec_smul, mulVec_sub, h, h]
  funext o
  simp [Probe.eval, Fin.eq_zero o]
  ring

private theorem append_inj {m k : ℕ} {a a' : Fin m → ℝ} {b b' : Fin k → ℝ}
    (h : Fin.append a b = Fin.append a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => by simpa using congrFun h (Fin.castAdd k j),
    funext fun j => by simpa using congrFun h (Fin.natAdd m j)⟩

private theorem snoc_sub_snoc {m : ℕ} (v : Fin m → ℝ) (a b : ℝ) :
    (2⁻¹ : ℝ) • ((Fin.snoc v a : Fin (m + 1) → ℝ) - Fin.snoc v b) =
      Pi.single (Fin.last m) (2⁻¹ * (a - b)) := by
  refine funext fun j => Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- **Half the difference `δ` of two clamped trajectories**: it solves the equations without
constant sources, with half the difference of the clamp currents as its only input. -/
private theorem exists_half_sub (hc : (c.withClamp p q).check = true) {g : ℝ → ℝ → ℝ}
    {u : ℝ → Fin c.inputs → ℝ} {φ φ' : ℝ → Fin c.nodes → ℝ}
    {i i' : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (h : c.IsClampedTrajectoryOn p q g u φ i (Ici 0))
    (h' : c.IsClampedTrajectoryOn p q g u φ' i' (Ici 0)) :
    ∃ δ : ℝ → Fin (c.withClamp p q).size → ℝ,
      (c.withClamp p q).mna.deviation.IsSolutionOn (fun t => Pi.single (Fin.last c.inputs)
        (2⁻¹ * (g t (potential (φ t) p - potential (φ t) q) -
          g t (potential (φ' t) p - potential (φ' t) q)))) δ (Ici 0) ∧
      (∀ t, ‖WithLp.toLp 2 ((c.withClamp p q).mna.E *ᵥ δ t)‖ =
        2⁻¹ * ‖WithLp.toLp 2 ((c.withClamp p q).stored (φ t) (i t) -
          (c.withClamp p q).stored (φ' t) (i' t))‖) ∧
      (∀ t, realOfRows 1 (c.withClamp p q).size
          ((c.withClamp p q).probeRows [.voltage q p]) *ᵥ δ t =
        fun _ => 2⁻¹ * ((potential (φ' t) p - potential (φ' t) q) -
          (potential (φ t) p - potential (φ t) q))) ∧
      ∀ t, δ t = 0 → φ t = φ' t ∧ i t = i' t := by
  have H := (h.isSolutionOn hc).half_sub (h'.isSolutionOn hc)
  refine ⟨_, (funext fun t => snoc_sub_snoc (u t) _ _) ▸ H,
    fun t => norm_E_half_sub (c := c.withClamp p q) (φ t) (φ' t) (i t) (i' t),
    fun t => probe_half_sub (c := c.withClamp p q) (φ t) (φ' t) (i t) (i' t), fun t ht => ?_⟩
  have h₂ := sub_eq_zero.1 ((smul_eq_zero.1 ht).resolve_left (by norm_num))
  exact append_inj h₂

/-- The decoupling conditions of an accepted certificate. -/
private theorem decoupling_of_check (h : cert.check c p q = true) :
    cert.dec.check (c.withClamp p q).size (c.withClamp p q).eSparse (c.withClamp p q).fSparse =
        true ∧
      cert.real.check cert.dec (c.withClamp p q).size (c.withClamp p q).eSparse
        (c.withClamp p q).fSparse (c.withClamp p q).gSparse = true := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2⟩

/-- **The decoupling of a certificate**: the realization of the clamped circuit from the clamp
current to `φ_q - φ_p` is `system`. Only the decoupling conditions are used. -/
private theorem exists_decoupling
    (hd : cert.dec.check (c.withClamp p q).size (c.withClamp p q).eSparse
      (c.withClamp p q).fSparse = true)
    (he : cert.real.check cert.dec (c.withClamp p q).size (c.withClamp p q).eSparse
      (c.withClamp p q).fSparse (c.withClamp p q).gSparse = true) :
    ∃ D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r),
      D.Q₁' = realOfSparse cert.dec.k (c.withClamp p q).size cert.dec.Uᵢ ∧
      D.A = (cert.system c p q).A ∧
      (∀ w, D.B *ᵥ Pi.single (Fin.last c.inputs) w = (cert.system c p q).B *ᵥ fun _ => w) ∧
      realOfRows 1 (c.withClamp p q).size ((c.withClamp p q).probeRows [.voltage q p]) * D.Q₁ =
        (cert.system c p q).C ∧
      ∀ w, -(realOfRows 1 (c.withClamp p q).size ((c.withClamp p q).probeRows [.voltage q p]) *
          D.Q₂ * D.P₂ * (c.withClamp p q).mna.G) *ᵥ Pi.single (Fin.last c.inputs) w =
        (cert.system c p q).D *ᵥ fun _ => w := by
  have hS := SparseRealizationCert.realization_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
    Netlist.mna_G_eq hd he 1 ((c.withClamp p q).probeSparse [.voltage q p])
  rw [Netlist.probeSparse, realOfSparse_sparseOfRows] at hS
  have hA := congrArg LTISystem.A hS
  have hB := congrArg LTISystem.B hS
  have hC := congrArg LTISystem.C hS
  have hD := congrArg LTISystem.D hS
  refine ⟨_, SparseDecouplingCert.Q₁'_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq hd, hA,
    fun w => (congrArg (· *ᵥ _) hB).trans (mulVec_single_last _ _), hC.trans ?_,
    fun w => (congrArg (· *ᵥ _) hD).trans (mulVec_single_last _ _)⟩
  ext a b
  simp [system, model, clampRow, resistance, RatLTI.toSystem, ofSparse_apply, ofLists_apply,
    ofList_apply, Netlist.probeSparse, Fin.eq_zero a]

/-- The system seen by the clamp describes every solution without constant sources whose only
input is the clamp current `w`. -/
private theorem isSolutionOn_system (h : cert.check c p q = true) :
    ∃ D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r),
      ∀ {w : ℝ → ℝ} {δ : ℝ → Fin (c.withClamp p q).size → ℝ},
        (c.withClamp p q).mna.deviation.IsSolutionOn
          (fun t => Pi.single (Fin.last c.inputs) (w t)) δ (Ici 0) →
        (cert.system c p q).IsSolutionOn (fun t _ => w t) (fun t => D.Q₁' *ᵥ δ t) (Ici 0) ∧
          ∀ t ≥ 0, realOfRows 1 (c.withClamp p q).size
              ((c.withClamp p q).probeRows [.voltage q p]) *ᵥ δ t =
            (cert.system c p q).C *ᵥ (D.Q₁' *ᵥ δ t) + (cert.system c p q).D *ᵥ fun _ => w t := by
  obtain ⟨hd, he⟩ := decoupling_of_check h
  obtain ⟨D, -, hA, hB, hC, hD⟩ := exists_decoupling hd he
  refine ⟨D, fun {w δ} hδ => ?_⟩
  have h₀ : (c.withClamp p q).mna.deviation.IsEquilibrium 0 := by
    simp [DescriptorSystem.IsEquilibrium, DescriptorSystem.deviation]
  obtain ⟨hr, hx⟩ := (D.deviation.isSolutionOn_iff_realization (realOfRows 1
    (c.withClamp p q).size ((c.withClamp p q).probeRows [.voltage q p])) h₀
    (uniqueDiffOn_Ici 0)).1 hδ
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := hx t ht
    simp only [sub_zero] at this
    exact this.congr_deriv (congrArg₂ (· + ·) (congrArg (· *ᵥ _) hA) (hB _))
  · have := D.deviation.output_eq (realOfRows 1 (c.withClamp p q).size
      ((c.withClamp p q).probeRows [.voltage q p])) (hr t ht)
    simp only [sub_zero, mulVec_zero] at this
    exact this.trans (congrArg₂ (· + ·) (congrArg (· *ᵥ _) hC) (hD _))

/-- Half the clamp current difference times the output `φ_q - φ_p` is never positive. -/
private theorem power_nonpos {g : ℝ → ℝ} (hg : Monotone g) (a b : ℝ) :
    2⁻¹ * (g a - g b) * (2⁻¹ * (b - a)) ≤ 0 := by
  rcases le_total a b with hab | hab
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hg hab]) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hg hab]) (by linarith)

/-- The circuit, rate and matrix conditions of an accepted certificate. -/
private theorem facts_of_check (h : cert.check c p q = true) :
    (c.withClamp p q).check = true ∧ 0 < cert.rate ∧
      ((ofLists cert.dec.k cert.dec.k cert.storage.P).map ((↑) : ℚ → ℝ)).PosDef ∧
      (-Cslib.ForMathlib.LTISystem.positiveRealMatrix { cert.system c p q with
        A := (cert.system c p q).A + (cert.rate : ℝ) • 1 }
        ((ofLists cert.dec.k cert.dec.k cert.storage.P).map (↑))).PosSemidef := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hc⟩, -⟩, -⟩, hα⟩, hP⟩, hM⟩ := h
  have hR := (cert.storage.lmi.posSemidef_of_checkPosSemidef hM).submatrix finSumFinEquiv
  rw [RatLTI.map_ofLists_positiveRealRows, toSystem_model] at hR
  exact ⟨hc, hα, cert.storage.storage.posDef_of_checkPosDef hP, hR⟩

/-- **An accepted certificate proves pairwise exponential convergence** at its rate: any two given
trajectories with the same nondecreasing clamp law and the same input approach each other
exponentially, wherever they start. Clamp model, without wind-up. -/
theorem settlesWithClamp_of_check (h : cert.check c p q = true) :
    c.SettlesWithClamp p q cert.rate := by
  obtain ⟨D, hD⟩ := isSolutionOn_system h
  obtain ⟨hc, hα, hP, hR⟩ := facts_of_check h
  refine ⟨Rat.cast_pos.2 hα, ?_⟩
  obtain ⟨M, hM0, hMP⟩ := Cslib.ForMathlib.Matrix.exists_norm_le_exp_of_dotProduct_mulVec_le hP
  obtain ⟨K₁, hK₁, hE⟩ := exists_pos_forall_div_le_norm ((c.withClamp p q).mna.E * D.Q₁)
  obtain ⟨K₂, hK₂, hX⟩ := exists_pos_forall_div_le_norm D.P₁
  refine ⟨K₁ * M * K₂, fun g hg u φ i φ' i' hφ hφ' t ht => ?_⟩
  obtain ⟨δ, hδ, hN, hv, -⟩ := exists_half_sub hc hφ hφ'
  obtain ⟨hx, hy⟩ := hD hδ
  have hV := Cslib.ForMathlib.LTISystem.dotProduct_mulVec_le_exp_of_positiveReal hR hx
    (fun τ hτ => by
      rw [← hy τ hτ, hv]
      simpa [dotProduct] using power_nonpos (hg τ hτ) _ _) ht
  have h₁ := (div_le_iff₀ hK₁).1 (hE (D.Q₁' *ᵥ δ t) _ (by
    rw [mulVec_mulVec, ← D.E_eq_mul_Q₁_mul_Q₁', hN]))
  have h₂ := (div_le_iff₀ hK₂).1 (hX ((c.withClamp p q).mna.E *ᵥ δ 0) _ (by
    rw [mulVec_mulVec, D.P₁_mul_E]))
  rw [hN] at h₂
  have h₃ := hMP _ _ _ _ hV
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hM0 (Real.exp_pos (-(cert.rate * t))).le)
  linarith [mul_le_mul_of_nonneg_right (h₃.trans h₄) hK₁.le]

/-! ### Existence, uniqueness and the steady state -/

section Existence

variable {g : ℝ → ℝ → ℝ} {u : ℝ → Fin c.inputs → ℝ}

variable (c p q) in
/-- The inputs of the clamped circuit: `v` at the ports of `c` and the clamp current `w`. -/
@[expose] def clampInput (v : Fin c.inputs → ℝ) (w : ℝ) : Fin (c.withClamp p q).inputs → ℝ :=
  (Fin.snoc v w : Fin (c.inputs + 1) → ℝ)

variable (c p q) in
/-- The clamp current `w` with the ports of `c` at zero. -/
private def clampCurrent (w : ℝ) : Fin (c.withClamp p q).inputs → ℝ :=
  (Pi.single (Fin.last c.inputs) w : Fin (c.inputs + 1) → ℝ)

private theorem clampInput_eq_add (v : Fin c.inputs → ℝ) (w : ℝ) :
    clampInput c p q v w = clampInput c p q v 0 + clampCurrent c p q w := by
  change (Fin.snoc v w : Fin (c.inputs + 1) → ℝ) = Fin.snoc v 0 + Pi.single (Fin.last c.inputs) w
  refine funext fun j => Fin.lastCases ?_ (fun j => ?_) j <;> simp

private theorem continuous_clampInput : Continuous fun v => clampInput c p q v 0 :=
  continuous_pi fun j : Fin (c.inputs + 1) => Fin.lastCases
    (by simpa [clampInput] using continuous_const)
    (fun j => by simpa [clampInput] using continuous_apply j) j

/-- The output `φ_q - φ_p`, read from the unknowns. -/
private theorem probe_mulVec {c : Netlist} (z : Fin c.size → ℝ) :
    (realOfRows 1 c.size (c.probeRows [.voltage q p]) *ᵥ z) 0 =
      potential (fun j => z (Fin.castAdd _ j)) q - potential (fun j => z (Fin.castAdd _ j)) p := by
  have h := c.probeRows_mulVec [.voltage q p] (fun j => z (Fin.castAdd _ j))
    (fun b => z (Fin.natAdd _ b))
  rw [Fin.append_castAdd_natAdd] at h
  exact congrFun h 0

/-- An output of the reconstructed unknowns, for an input in two parts. -/
private theorem mulVec_reconstruct {ι m κ ρ o : Type*} [Fintype ι] [Fintype m] [Fintype κ]
    [Fintype ρ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] {S : DescriptorSystem ι m}
    (D : S.IndexOneDecoupling κ ρ) (H : Matrix o ι ℝ) (x : κ → ℝ) (v v' : m → ℝ) :
    H *ᵥ D.reconstruct x (v + v') = (H * D.Q₁) *ᵥ x -
      H *ᵥ (D.Q₂ *ᵥ (D.P₂ *ᵥ (S.G *ᵥ v + S.b))) + -(H * D.Q₂ * D.P₂ * S.G) *ᵥ v' := by
  simp only [DescriptorSystem.IndexOneDecoupling.reconstruct, mulVec_sub, mulVec_add,
    mulVec_mulVec, neg_mulVec, Matrix.mul_assoc]
  abel

/-- **From the loop to the circuit.** The system seen by the clamp, with the forcing `f` and the
offset `e` that the sources and inputs give, describes the clamped circuit: `x` is the state of
the decoupling `D`, and the voltage of the clamp is that of the reconstructed unknowns. -/
private theorem exists_loop
    (hd : cert.dec.check (c.withClamp p q).size (c.withClamp p q).eSparse
      (c.withClamp p q).fSparse = true)
    (he : cert.real.check cert.dec (c.withClamp p q).size (c.withClamp p q).eSparse
      (c.withClamp p q).fSparse (c.withClamp p q).gSparse = true) :
    ∃ (D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r))
      (f : (Fin c.inputs → ℝ) → Fin cert.dec.k → ℝ) (e : (Fin c.inputs → ℝ) → ℝ),
      D.Q₁' = realOfSparse cert.dec.k (c.withClamp p q).size cert.dec.Uᵢ ∧
      D.A = (cert.system c p q).A ∧ Continuous f ∧ Continuous e ∧
      ∀ (x : Fin cert.dec.k → ℝ) (v : Fin c.inputs → ℝ) (w : ℝ),
        D.A *ᵥ x + D.B *ᵥ clampInput c p q v w + D.c =
          (cert.system c p q).A *ᵥ x + (cert.system c p q).B *ᵥ (fun _ => w) + f v ∧
        potential (fun j => D.reconstruct x (clampInput c p q v w) (Fin.castAdd _ j)) p -
          potential (fun j => D.reconstruct x (clampInput c p q v w) (Fin.castAdd _ j)) q =
          e v - ((cert.system c p q).C *ᵥ x + (cert.system c p q).D *ᵥ fun _ => w) 0 := by
  obtain ⟨D, hQ, hA, hB, hC, hD⟩ := exists_decoupling hd he
  set H := realOfRows 1 (c.withClamp p q).size ((c.withClamp p q).probeRows [.voltage q p])
  refine ⟨D, fun v => D.B *ᵥ clampInput c p q v 0 + D.c,
    fun v => (H *ᵥ (D.Q₂ *ᵥ (D.P₂ *ᵥ ((c.withClamp p q).mna.G *ᵥ clampInput c p q v 0 +
      (c.withClamp p q).mna.b)))) 0, hQ, hA,
    (continuous_const.matrix_mulVec continuous_clampInput).add continuous_const, ?_,
    fun x v w => ⟨?_, ?_⟩⟩
  · exact (continuous_apply 0).comp (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec
      (continuous_const.matrix_mulVec ((continuous_const.matrix_mulVec
        continuous_clampInput).add continuous_const))))
  · rw [clampInput_eq_add, mulVec_add, hA, show D.B *ᵥ clampCurrent c p q w = _ from hB w,
      add_comm (D.B *ᵥ _), ← add_assoc, add_assoc]
  · have hy := probe_mulVec (p := p) (q := q) (D.reconstruct x (clampInput c p q v w))
    rw [← neg_sub, ← hy, clampInput_eq_add, mulVec_reconstruct, hC,
      show -(H * D.Q₂ * D.P₂ * (c.withClamp p q).mna.G) *ᵥ clampCurrent c p q w = _ from hD w]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

/-- **The loop of a clamped circuit**, from an accepted decoupling alone: with the state `x` of the
decoupling `D`, inputs `v` and the clamp current `w`, the state equation is `x' = A x + w b + f v`,
and the voltage of the clamp is `e v - (l ⬝ᵥ x + r w)`, with the checked matrix `A`, the lists
`b` and `l` of `clampColumn` and `clampRow`, and the resistance `r` that the clamp sees at once
(`resistance`). The state is the matrix of the first rows of `dec.Uᵢ` times the unknowns. -/
theorem exists_loop_of_decoupling {dec : SparseDecouplingCert} {real : SparseRealizationCert}
    (hd : dec.check (c.withClamp p q).size (c.withClamp p q).eSparse
      (c.withClamp p q).fSparse = true)
    (he : real.check dec (c.withClamp p q).size (c.withClamp p q).eSparse
      (c.withClamp p q).fSparse (c.withClamp p q).gSparse = true) :
    ∃ (D : (c.withClamp p q).mna.IndexOneDecoupling (Fin dec.k) (Fin dec.r))
      (f : (Fin c.inputs → ℝ) → Fin dec.k → ℝ) (e : (Fin c.inputs → ℝ) → ℝ),
      D.Q₁' = realOfSparse dec.k (c.withClamp p q).size dec.Uᵢ ∧
      D.A = realOfRows dec.k dec.k dec.A ∧
      ∀ (x : Fin dec.k → ℝ) (v : Fin c.inputs → ℝ) (w : ℝ),
        D.A *ᵥ x + D.B *ᵥ clampInput c p q v w + D.c =
          D.A *ᵥ x + w • realOfList dec.k (clampColumn c real) + f v ∧
        potential (fun j => D.reconstruct x (clampInput c p q v w) (Fin.castAdd _ j)) p -
          potential (fun j => D.reconstruct x (clampInput c p q v w) (Fin.castAdd _ j)) q =
          e v - (realOfList dec.k (clampRow c p q dec) ⬝ᵥ x + resistance c p q dec real * w) := by
  let cert : ClampCert := ⟨dec, real, 0, ⟨[], ⟨[], []⟩, ⟨[], []⟩⟩⟩
  obtain ⟨D, f, e, hQ, hA, -, -, hD⟩ := exists_loop (cert := cert) hd he
  refine ⟨D, f, e, hQ, hA, fun x v w => ⟨?_, ?_⟩⟩
  · rw [(hD x v w).1, hA]
    congr 2
    ext i
    cases h : real.B[(i : ℕ)]? <;>
      simp [cert, system, model, clampColumn, RatLTI.toSystem, mulVec, dotProduct, realOfList,
        ofLists_apply, ofList_apply, h, mul_comm]
  · rw [(hD x v w).2]
    simp [cert, system, model, RatLTI.toSystem, mulVec, dotProduct, realOfList, ofLists_apply,
      ofList_apply]

/-- The charges and fluxes agree exactly when the terms under the derivative of the nodal equations
do. -/
theorem stored_eq_iff {c : Netlist} {φ φ' : Fin c.nodes → ℝ}
    {i i' : Fin c.branches.length → ℝ} :
    c.stored φ i = c.stored φ' i' ↔
      c.mna.E *ᵥ Fin.append φ i = c.mna.E *ᵥ Fin.append φ' i' := by
  rw [Netlist.mna_E_mulVec_append, Netlist.mna_E_mulVec_append]
  exact ⟨fun h => h ▸ rfl, fun h => funext fun b => by
    simpa using congrFun h (Fin.natAdd c.nodes b)⟩

/-- A solution of the nodal equations is a trajectory. -/
theorem isTrajectoryOn_of_isSolutionOn {c : Netlist} (hc : c.check = true) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) {v : ℝ → Fin c.inputs → ℝ} {z : ℝ → Fin c.size → ℝ}
    (hz : c.mna.IsSolutionOn v z s) :
    c.IsTrajectoryOn v (fun t j => z t (Fin.castAdd _ j)) (fun t b => z t (Fin.natAdd _ b)) s := by
  refine (Netlist.isTrajectoryOn_iff hc hs).2 ?_
  simpa only [Fin.append_castAdd_natAdd] using hz

/-- A solution `z` of the nodal equations whose clamp input `w` obeys the law is a trajectory. -/
theorem isClampedTrajectoryOn_of_isSolutionOn (hc : (c.withClamp p q).check = true)
    {z : ℝ → Fin (c.withClamp p q).size → ℝ} {w : ℝ → ℝ}
    (hz : (c.withClamp p q).mna.IsSolutionOn (fun t => clampInput c p q (u t) (w t)) z (Ici 0))
    (hw : ∀ t ≥ 0, w t = g t (potential (fun j => z t (Fin.castAdd _ j)) p -
      potential (fun j => z t (Fin.castAdd _ j)) q)) :
    c.IsClampedTrajectoryOn p q g u (fun t j => z t (Fin.castAdd _ j))
      (fun t b => z t (Fin.natAdd _ b)) (Ici 0) :=
  isTrajectoryOn_of_isSolutionOn (c := c.withClamp p q) (z := z) hc (uniqueDiffOn_Ici 0) fun t ht =>
    (hz t ht).congr_deriv (congrArg (fun a => (c.withClamp p q).mna.F *ᵥ z t +
      (c.withClamp p q).mna.G *ᵥ clampInput c p q (u t) a + (c.withClamp p q).mna.b) (hw t ht))

/-- The charges and fluxes of the reconstructed unknowns are those of the state. -/
theorem stored_reconstruct {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
    (D : (c.withClamp p q).mna.IndexOneDecoupling κ ρ)
    (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin (c.withClamp p q).branches.length → ℝ)
    (v : Fin (c.withClamp p q).inputs → ℝ) {z : Fin (c.withClamp p q).size → ℝ}
    (hz : z = D.reconstruct
      (D.Q₁' *ᵥ (Fin.append φ₀ i₀ : Fin (c.withClamp p q).size → ℝ)) v) :
    (c.withClamp p q).stored (fun j => z (Fin.castAdd _ j)) (fun b => z (Fin.natAdd _ b)) =
      (c.withClamp p q).stored φ₀ i₀ := by
  refine (stored_eq_iff (c := c.withClamp p q)).2 ?_
  rw [Fin.append_castAdd_natAdd, hz]
  conv_lhs => rw [D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec, D.Q₁'_mulVec_reconstruct]
  conv_rhs => rw [D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec]

/-- **A trajectory from every start.** Let the certificate be accepted. For a regular clamp law
(nondecreasing, locally Lipschitz in the voltage and continuous in time,
`Cslib.ForMathlib.IsRegularLaw`) and inputs continuous on `[0, ∞)`, the clamped circuit has a
trajectory on `[0, ∞)` from the capacitor charges and inductor fluxes of any choice of node
potentials `φ₀` and branch currents `i₀`. -/
theorem exists_isClampedTrajectoryOn (h : cert.check c p q = true)
    (hg : Cslib.ForMathlib.IsRegularLaw g) (hu : ContinuousOn u (Ici 0)) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamp p q).branches.length → ℝ) :
    ∃ φ i, c.IsClampedTrajectoryOn p q g u φ i (Ici 0) ∧
      (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored φ₀ i₀ := by
  obtain ⟨hc, hα, hP, hM⟩ := facts_of_check h
  obtain ⟨D, f, e, -, -, hf, he, hD⟩ :=
    exists_loop (decoupling_of_check h).1 (decoupling_of_check h).2
  obtain ⟨x, w, hx₀, -, hx⟩ := Cslib.ForMathlib.LTISystem.exists_isSolution_monotoneFeedback
    hg hP (Cslib.ForMathlib.LTISystem.posSemidef_neg_positiveRealMatrix_of_add_smul_one
      (Rat.cast_nonneg.2 hα.le) hP.posSemidef hM)
    (hf.comp_continuousOn hu) (he.comp_continuousOn hu)
    (D.Q₁' *ᵥ (Fin.append φ₀ i₀ : Fin (c.withClamp p q).size → ℝ))
  refine ⟨_, _, isClampedTrajectoryOn_of_isSolutionOn hc (D.isSolutionOn_reconstruct
    (u := fun t => clampInput c p q (u t) (w t)) (x := x)
    fun t ht => (hx t ht).1.congr_deriv (hD (x t) (u t) (w t)).1.symm) fun t ht => ?_,
    stored_reconstruct D φ₀ i₀ _ (by rw [hx₀])⟩
  rw [(hD (x t) (u t) (w t)).2]
  exact (hx t ht).2

/-- **The trajectory is unique.** Under an accepted certificate, two trajectories with the same
nondecreasing clamp law, the same input and the same charges and fluxes at time `0` agree on
`[0, ∞)`, in all node potentials and branch currents. -/
theorem eqOn_of_isClampedTrajectoryOn (h : cert.check c p q = true)
    (hg : ∀ t ≥ 0, Monotone (g t)) {φ φ' : ℝ → Fin c.nodes → ℝ}
    {i i' : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (hφ : c.IsClampedTrajectoryOn p q g u φ i (Ici 0))
    (hφ' : c.IsClampedTrajectoryOn p q g u φ' i' (Ici 0))
    (h₀ : (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored (φ' 0) (i' 0)) :
    EqOn φ φ' (Ici 0) ∧ EqOn i i' (Ici 0) := by
  obtain ⟨hc, -, -, hM⟩ := facts_of_check h
  obtain ⟨-, M, hset⟩ := settlesWithClamp_of_check h
  obtain ⟨D, hD⟩ := isSolutionOn_system h
  obtain ⟨δ, hδ, hN, hv, hzero⟩ := exists_half_sub hc hφ hφ'
  suffices H : ∀ t ≥ 0, δ t = 0 from
    ⟨fun t ht => (hzero t (H t ht)).1, fun t ht => (hzero t (H t ht)).2⟩
  intro t ht
  -- the charges and fluxes agree, so the state of the difference vanishes
  have hE : (c.withClamp p q).mna.E *ᵥ δ t = 0 := by
    have h₁ := hset g hg u φ i φ' i' hφ hφ' t ht
    rw [h₀, sub_self, WithLp.toLp_zero, norm_zero, mul_zero] at h₁
    have h₂ : ‖WithLp.toLp 2 ((c.withClamp p q).mna.E *ᵥ δ t)‖ = 0 := by
      rw [hN, le_antisymm h₁ (norm_nonneg _), mul_zero]
    simpa using h₂
  have hx : D.Q₁' *ᵥ δ t = 0 := by rw [← D.P₁_mul_E, ← mulVec_mulVec, hE, mulVec_zero]
  -- the clamp currents agree, since the clamp sees a resistance that is not negative
  have hr := Cslib.ForMathlib.LTISystem.feedthrough_nonneg_of_positiveReal hM
  dsimp only at hr
  have hy := congrFun ((hv t).symm.trans ((hD hδ).2 t ht)) 0
  have hw := power_nonpos (hg t ht) (potential (φ t) p - potential (φ t) q)
    (potential (φ' t) p - potential (φ' t) q)
  rw [hx, mulVec_zero, zero_add] at hy
  simp only [mulVec, dotProduct, Fin.sum_univ_one] at hy
  have hw₀ : 2⁻¹ * (g t (potential (φ t) p - potential (φ t) q) -
      g t (potential (φ' t) p - potential (φ' t) q)) = 0 := by
    rcases hr.eq_or_lt with hr | hr
    · simp only [← hr, zero_mul] at hy
      rw [show potential (φ' t) p - potential (φ' t) q = potential (φ t) p - potential (φ t) q by
        linarith, sub_self, mul_zero]
    · rw [hy] at hw
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith) hr) (sq_nonneg _))
  have hrec : δ t = D.Q₁ *ᵥ (D.Q₁' *ᵥ δ t) - D.Q₂ *ᵥ (D.P₂ *ᵥ ((c.withClamp p q).mna.G *ᵥ
      clampCurrent c p q (2⁻¹ * (g t (potential (φ t) p - potential (φ t) q) -
        g t (potential (φ' t) p - potential (φ' t) q))) + 0)) :=
    ((D.deviation.isSolutionOn_iff (uniqueDiffOn_Ici 0)).1 hδ).1 t ht
  rw [hrec, hw₀, hx, show clampCurrent c p q 0 = 0 from Pi.single_zero _]
  simp

/-- **The steady state.** Under an accepted certificate, for a time-invariant, continuous and
nondecreasing clamp law and a constant input, the clamped circuit has a constant trajectory, and
the charges and fluxes of every trajectory on `[0, ∞)` converge to its values. -/
theorem exists_steady (h : cert.check c p q = true) {g : ℝ → ℝ} (hg : Monotone g)
    (hgc : Continuous g) (u : Fin c.inputs → ℝ) :
    ∃ (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin (c.withClamp p q).branches.length → ℝ),
      c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧
      ∀ φ i, c.IsClampedTrajectoryOn p q (fun _ => g) (fun _ => u) φ i (Ici 0) →
        Tendsto (fun t => (c.withClamp p q).stored (φ t) (i t)) atTop
          (𝓝 ((c.withClamp p q).stored φ₀ i₀)) := by
  obtain ⟨hc, hα, hP, hM⟩ := facts_of_check h
  obtain ⟨-, M, hset⟩ := settlesWithClamp_of_check h
  obtain ⟨D, f, e, -, -, -, -, hD⟩ :=
    exists_loop (decoupling_of_check h).1 (decoupling_of_check h).2
  obtain ⟨x, w, hx, hw⟩ := Cslib.ForMathlib.LTISystem.exists_steady_monotoneFeedback
    hg hgc hP (Rat.cast_pos.2 hα) hM (f u) (e u)
  have H := isClampedTrajectoryOn_of_isSolutionOn (g := fun _ => g) (u := fun _ => u)
    (w := fun _ => w) hc (D.isSolutionOn_reconstruct (u := fun _ => clampInput c p q u w)
      (x := fun _ => x) fun t _ => (hasDerivWithinAt_const t _ x).congr_deriv
        ((hD x u w).1.trans hx).symm) fun t _ => by rw [(hD x u w).2]; exact hw
  refine ⟨_, _, H, fun φ i hφ => ?_⟩
  have hα' : (0 : ℝ) < cert.rate := Rat.cast_pos.2 hα
  have hlim := squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 0).mono
    (hset _ (fun _ _ => hg) _ _ _ _ _ hφ H)) (by
      simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hα')).const_mul M).mul_const _))
  simp only [WithLp.toLp_sub] at hlim
  simpa [Function.comp_def] using ((PiLp.continuous_ofLp 2 _).tendsto _).comp
    (tendsto_iff_norm_sub_tendsto_zero.2 hlim)

end Existence

end ClampCert

/-! ### Constant trajectories -/

namespace Netlist

variable (c : Netlist) (p q : ℕ)

/-- The voltage `φ_p - φ_q` for the unknowns `z`, which lists the node potentials, then the branch
currents. -/
@[expose] def nodeVoltage (z : List ℚ) (p q : ℕ) : ℚ :=
  potential (fun j : Fin c.nodes => z.getD j 0) p - potential (fun j : Fin c.nodes => z.getD j 0) q

/-- The source terms `G u + b` of the modified nodal equations, for the input values `w`. -/
@[expose] def sourceList (w : ℕ → ℚ) : List ℚ :=
  (List.range c.size).map fun r =>
    c.bEntry r + ((List.range c.inputs).map fun j => c.gEntry r j * w j).sum

/-- Whether the unknowns `z` are a steady state of `c.withClamp p q` for the constant input values
`u` and the constant clamp current `w`. -/
@[expose] def isSteadyAt (u : List ℚ) (w : ℚ) (z : List ℚ) : Bool :=
  isEquilibriumSparse (c.withClamp p q).size (c.withClamp p q).fSparse
    ((c.withClamp p q).sourceList fun j => if j < c.inputs then u.getD j 0 else w) z

variable {c p q}

private theorem potential_ratCast {n : ℕ} (φ : Fin n → ℚ) (k : ℕ) :
    potential (fun j => (φ j : ℝ)) k = (potential φ k : ℚ) := by
  unfold potential
  split_ifs <;> simp

/-- A voltage read from the list `z` is that of its real unknowns. -/
theorem nodeVoltage_cast (z : List ℚ) (a b : ℕ) :
    potential (fun j => realOfList c.size z (Fin.castAdd _ j)) a -
      potential (fun j => realOfList c.size z (Fin.castAdd _ j)) b =
        (c.nodeVoltage z a b : ℚ) := by
  rw [nodeVoltage, Rat.cast_sub, ← potential_ratCast, ← potential_ratCast]
  simp [realOfList, ofList_apply]

/-- The list of the source terms is `G w + b`. -/
theorem realOfList_sourceList (w : ℕ → ℚ) :
    realOfList c.size (c.sourceList w) = c.mna.G *ᵥ (fun j => (w j : ℝ)) + c.mna.b := by
  funext r
  simp only [realOfList, ofList_apply, sourceList, Pi.add_apply, b_apply, mulVec, dotProduct,
    G_apply]
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, List.getElem?_range r.is_lt, Option.map_some, Option.getD_some]
  rw [add_comm, ← Finset.sum_range (f := fun j => (c.gEntry r j : ℝ) * w j), Rat.cast_add]
  congr 1
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  push_cast
  rfl

/-- An accepted steady state solves the modified nodal equations with its clamp current. -/
theorem isSolutionOn_of_isSteadyAt {u z : List ℚ} {w : ℚ} (h : c.isSteadyAt p q u w z = true) :
    (c.withClamp p q).mna.IsSolutionOn
      (fun _ => ClampCert.clampInput c p q (fun j => (u.getD j 0 : ℝ)) w)
      (fun _ => realOfList (c.withClamp p q).size z) (Ici 0) := fun t _ => by
  have hz : (c.withClamp p q).mna.F *ᵥ realOfList _ z +
      realOfList _ ((c.withClamp p q).sourceList _) = 0 := isEquilibrium_of_isEquilibriumSparse
    (S := { (c.withClamp p q).mna with b := realOfList _ ((c.withClamp p q).sourceList _) })
    mna_F_eq rfl h
  refine (hasDerivWithinAt_const t _ _).congr_deriv ?_
  rw [realOfList_sourceList, ← add_assoc] at hz
  rw [← hz]
  congr 3
  refine funext fun j : Fin (c.inputs + 1) => Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [ClampCert.clampInput]

end Netlist

/-- **A constant solution** is given by its state in the coordinates of the decoupling, and that
state is a zero of the state equation. -/
theorem ClampCert.eq_reconstruct_of_const {c : Netlist} {p q : ℕ} {κ ρ : Type*} [Fintype κ]
    [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
    (D : (c.withClamp p q).mna.IndexOneDecoupling κ ρ) {v : Fin c.inputs → ℝ} {w : ℝ}
    {z : Fin (c.withClamp p q).size → ℝ}
    (hz : (c.withClamp p q).mna.IsSolutionOn (fun _ => ClampCert.clampInput c p q v w)
      (fun _ => z) (Ici 0)) :
    z = D.reconstruct (D.Q₁' *ᵥ z) (ClampCert.clampInput c p q v w) ∧
      D.A *ᵥ (D.Q₁' *ᵥ z) + D.B *ᵥ ClampCert.clampInput c p q v w + D.c = 0 := by
  obtain ⟨h₁, h₂⟩ := (D.isSolutionOn_iff (uniqueDiffOn_Ici 0)).1 hz
  exact ⟨h₁ 0 self_mem_Ici, (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
    (h₂ 0 self_mem_Ici) (hasDerivWithinAt_const _ _ _)⟩

end Cslib.Electrical
