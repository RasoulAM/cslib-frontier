/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ClippedFeedbackCertificate
public import CslibFrontier.Languages.Electrical.SparseDecoupling
import CslibFrontier.Languages.Electrical.CircuitState

/-!
# Circuits with several clamps recover from every start

Several nodes of a linear circuit can clip: an error amplifier at its supply rails, a limiter
behind it, a power stage. Each is modelled as a **clamp**, a branch from node `p` to node `q` whose
current is a continuous nondecreasing function of its voltage and draws, beyond some range, at least
a given conductance times the excess (`Cslib.ForMathlib.IsClippingLaw`). The range is not given: the
results hold for supply rails at any voltages. All clamps may act at the same time.

`CslibFrontier.Languages.Electrical.ClampedNetlist` treats one clamp. It needs no least conductance
and gives a rate, but two statements about one clamp each say nothing about both acting together.

For an accepted certificate, constant inputs, and all such laws:

* every trajectory on `[0, ∞)` is **bounded**, in all potentials and currents
  (`SeveralClampsCert.exists_norm_le_of_check`);
* there is a **steady state**, and all potentials and currents of **every trajectory converge** to
  it (`SeveralClampsCert.exists_steady_of_check`);
* if the laws are locally Lipschitz, a **trajectory exists** from the capacitor charges and
  inductor fluxes of every start (`SeveralClampsCert.exists_trajectory_of_check`).

No rate is given. The clamps have no internal state: integrators that wind up inside an amplifier,
delayed recovery from overload and slew-rate limits are other models, and nothing is claimed about
them.

The certificate requires that the voltage of each clamp depends on the capacitor charges and
inductor fluxes alone, not at once on the clamp currents. A capacitor from the clamped node to
ground is enough.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib (IsClippingLaw)
open Cslib.ForMathlib.ClippedFeedback (field)

namespace Cslib.Electrical

/-- A place where a circuit is clamped. -/
structure Clamp where
  /-- The clamped node. -/
  pos : ℕ
  /-- The node to which the clamp current flows. -/
  neg : ℕ
  /-- The least conductance of the clamp beyond some range. -/
  conductance : ℚ
  deriving DecidableEq, Repr

namespace Netlist

variable (c : Netlist) (K : List Clamp)

/-- The netlist `c` with a branch for each clamp of `K`: a current source driven by a new input
port, number `c.inputs + k` for clamp `k`. For a well-formed `c` (`Netlist.check`) no source of `c`
uses these numbers, so the branches of `c` keep their meaning. -/
@[expose] def withClamps : Netlist where
  nodes := c.nodes
  inputs := c.inputs + K.length
  branches := c.branches ++ List.ofFn fun k : Fin K.length =>
    ⟨K[k].pos, K[k].neg, .currentSource 0 (some (c.inputs + k))⟩

variable {c K} in
/-- The voltage of clamp `k`. -/
@[expose] def clampVoltage (φ : Fin c.nodes → ℝ) (k : Fin K.length) : ℝ :=
  potential φ K[k].pos - potential φ K[k].neg

/-- **Trajectories of a circuit with several clamps.** Clamp `k` carries the current `g k v` at the
voltage `v`; the input ports of `c` have the constant values `u`. The currents of the clamps are the
last entries of `i`. -/
@[expose] def IsClippedTrajectoryOn (g : Fin K.length → ℝ → ℝ) (u : Fin c.inputs → ℝ)
    (φ : ℝ → Fin c.nodes → ℝ) (i : ℝ → Fin (c.withClamps K).branches.length → ℝ) (s : Set ℝ) :
    Prop :=
  (c.withClamps K).IsTrajectoryOn (fun t => Fin.append u fun k => g k (clampVoltage (φ t) k)) φ i s

end Netlist

/-- Untrusted data for the linear system that the clamps of a circuit see. -/
structure ClampLoopCert where
  /-- The index-one decoupling of the modified nodal equations of the clamped circuit. -/
  dec : SparseDecouplingCert
  /-- The input data of its realization. -/
  real : SparseRealizationCert

namespace ClampLoopCert

variable (cert : ClampLoopCert) (c : Netlist) (K : List Clamp)

/-- The sparse rows of the clamp voltages, with the opposite sign. -/
@[expose] def clampRows : List (List (ℕ × ℚ)) :=
  (c.withClamps K).probeSparse (K.map fun a => .voltage a.neg a.pos)

/-- The system seen by the clamps, from their currents to the negatives of their voltages. -/
@[expose] def model : RatLTI cert.dec.k K.length K.length where
  A := cert.dec.A
  B := cert.real.B.map fun r => List.ofFn fun k : Fin K.length => sparseGet r (c.inputs + k)
  C := (SparseRealizationCert.outputRows cert.dec (clampRows c K)).map fun r =>
    List.ofFn fun j : Fin cert.dec.k => sparseGet r j
  D := (cert.real.feedthroughRows cert.dec (clampRows c K)).map fun r =>
    List.ofFn fun k : Fin K.length => sparseGet r (c.inputs + k)

/-- Whether `cert` is accepted for the circuit `c` with the clamps `K`, and the clamp voltages do
not depend at once on the clamp currents. Both `c` and the clamped netlist must be well formed: the
check of the latter alone would let a source of `c` refer to a new input port. -/
@[expose] def check : Bool :=
  let c' := c.withClamps K
  c.check && c'.check && cert.dec.check c'.size c'.eSparse c'.fSparse &&
    cert.real.check cert.dec c'.size c'.eSparse c'.fSparse c'.gSparse && (cert.model c K).check

variable {cert c K}

/-- A matrix from sparse rows, applied to a vector that is supported on the ports of the clamps. -/
private theorem realOfSparse_mulVec_append {k p q : ℕ} (M : List (List (ℕ × ℚ))) (w : Fin q → ℝ) :
    realOfSparse k (p + q) M *ᵥ Fin.append 0 w =
      ((ofLists k q (M.map fun r => List.ofFn fun j : Fin q => sparseGet r (p + j))).map
        ((↑) : ℚ → ℝ)) *ᵥ w := by
  ext i
  cases h : M[(i : ℕ)]? <;>
    simp [h, mulVec, dotProduct, Fin.sum_univ_add, realOfSparse, ofSparse_apply, ofLists_apply,
      ofList_apply, List.getD_eq_getElem?_getD]

/-- The input with the values `u` at the ports of `c` and the clamp currents `w`. -/
private def ports (u : Fin c.inputs → ℝ) (w : Fin K.length → ℝ) :
    Fin (c.withClamps K).inputs → ℝ :=
  Fin.append u w

private theorem ports_eq_add (u : Fin c.inputs → ℝ) (w : Fin K.length → ℝ) :
    ports u w = ports u 0 + ports 0 w := by
  refine funext (Fin.addCases (m := c.inputs) (fun j => ?_) fun k => ?_)
  · change Fin.append u w _ = Fin.append u 0 _ + Fin.append 0 w _
    simp
  · change Fin.append u w _ = Fin.append u 0 _ + Fin.append 0 w _
    simp

private theorem probeSparse_mulVec {c : Netlist} {n : ℕ} (ps : List Probe) (hn : ps.length = n)
    (z : Fin c.size → ℝ) (k : Fin n) : (realOfSparse n c.size (c.probeSparse ps) *ᵥ z) k =
      (ps.get (k.cast hn.symm)).eval (fun j => z (Fin.castAdd _ j))
        fun b => z (Fin.natAdd _ b) := by
  subst hn
  have h := c.probeRows_mulVec ps (fun j => z (Fin.castAdd _ j)) (fun b => z (Fin.natAdd _ b))
  rw [Fin.append_castAdd_natAdd] at h
  rw [Netlist.probeSparse, realOfSparse_sparseOfRows, h]
  rfl

/-- The voltage of a clamp, read from the unknowns. -/
private theorem clampRows_mulVec (z : Fin (c.withClamps K).size → ℝ) (k : Fin K.length) :
    (realOfSparse K.length (c.withClamps K).size (clampRows c K) *ᵥ z) k =
      -Netlist.clampVoltage (c := c) (fun j => z (Fin.castAdd _ j)) k := by
  rw [clampRows, probeSparse_mulVec _ (by simp)]
  simp only [Probe.eval, Netlist.clampVoltage, List.get_eq_getElem, List.getElem_map, neg_sub]
  rfl

/-- **The system seen by the clamps describes the circuit.** With the state `x` of the decoupling
`D` and the clamp currents `w`, the state equation is `x' = A x + B w + f`, and the voltage of clamp
`k` is `e k - (C x) k`, for the matrices of `model` and constants `f` and `e` that the inputs
give. -/
private theorem exists_loop (h : cert.check c K = true) (u : Fin c.inputs → ℝ) :
    ∃ (D : (c.withClamps K).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r))
      (f : Fin cert.dec.k → ℝ) (e : Fin K.length → ℝ),
      D.Q₁' = realOfSparse cert.dec.k (c.withClamps K).size cert.dec.Uᵢ ∧
      ∀ (x : Fin cert.dec.k → ℝ) (w : Fin K.length → ℝ),
        D.A *ᵥ x + D.B *ᵥ ports u w + D.c =
          (cert.model c K).toSystem.A *ᵥ x + (cert.model c K).toSystem.B *ᵥ w + f ∧
        ∀ k, Netlist.clampVoltage (c := c) (fun j => D.reconstruct x (ports u w) (Fin.castAdd _ j))
          k = e k - ((cert.model c K).toSystem.C *ᵥ x) k := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hd⟩, he⟩, hf⟩ := h
  have hD₀ : (cert.model c K).toSystem.D = 0 := RatLTI.toSystem_D _ hf
  set H := realOfSparse K.length (c.withClamps K).size (clampRows c K) with hH
  have hS := SparseRealizationCert.realization_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq
    Netlist.mna_G_eq hd he K.length (clampRows c K)
  set D := SparseDecouplingCert.toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq hd
  have hA : D.A = (cert.model c K).toSystem.A := congrArg LTISystem.A hS
  have hB (w : Fin K.length → ℝ) : D.B *ᵥ ports 0 w = (cert.model c K).toSystem.B *ᵥ w :=
    (congrArg (· *ᵥ _) (congrArg LTISystem.B hS)).trans (realOfSparse_mulVec_append _ _)
  have hC : H * D.Q₁ = (cert.model c K).toSystem.C := (congrArg LTISystem.C hS).trans <| by
    ext i j
    cases h : (SparseRealizationCert.outputRows cert.dec (clampRows c K))[(i : ℕ)]? <;>
      simp [h, model, RatLTI.toSystem, realOfSparse, ofSparse_apply, ofLists_apply, ofList_apply,
        List.getD_eq_getElem?_getD]
  have hD (w : Fin K.length → ℝ) :
      -(H * D.Q₂ * D.P₂ * (c.withClamps K).mna.G) *ᵥ ports 0 w = 0 :=
    ((congrArg (· *ᵥ _) (congrArg LTISystem.D hS)).trans (realOfSparse_mulVec_append _ _)).trans
      ((congrArg (· *ᵥ w) hD₀).trans (zero_mulVec w))
  refine ⟨D, D.B *ᵥ ports u 0 + D.c, H *ᵥ (D.Q₂ *ᵥ (D.P₂ *ᵥ ((c.withClamps K).mna.G *ᵥ
    ports u 0 + (c.withClamps K).mna.b))),
    SparseDecouplingCert.Q₁'_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq hd,
    fun x w => ⟨?_, fun k => ?_⟩⟩
  · rw [ports_eq_add, mulVec_add, hA, hB]
    abel
  · rw [← neg_neg (Netlist.clampVoltage _ k), ← clampRows_mulVec (c := c) (D.reconstruct x _),
      ports_eq_add, Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.mulVec_reconstruct, hC,
      hD, add_zero, Pi.sub_apply, neg_sub]

section

variable {g : Fin K.length → ℝ → ℝ} {u : Fin c.inputs → ℝ}

/-- **State coordinates of a circuit with several clamps**, for the laws `g` and the constant inputs
`u`: the state solves `x' = A x + B w + f` for the matrices of `model`, where clamp `k` has the
voltage `e k - (C x) k` and the current `w k = g k` of it. -/
structure Coordinates (cert : ClampLoopCert) (c : Netlist) (K : List Clamp)
    (g : Fin K.length → ℝ → ℝ) (u : Fin c.inputs → ℝ) where
  /-- The constant term of the state equation. -/
  f : Fin cert.dec.k → ℝ
  /-- The clamp voltages at the state zero. -/
  e : Fin K.length → ℝ
  /-- The state for given node potentials and branch currents. -/
  state : ((Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)) →ₗ[ℝ]
    Fin cert.dec.k → ℝ
  /-- The state for given charges and fluxes. -/
  ofStored : (Fin (c.withClamps K).branches.length → ℝ) → Fin cert.dec.k → ℝ
  /-- The node potentials of a state. -/
  potentials : (Fin cert.dec.k → ℝ) → Fin c.nodes → ℝ
  /-- The branch currents of a state. -/
  currents : (Fin cert.dec.k → ℝ) → Fin (c.withClamps K).branches.length → ℝ
  /-- Every state occurs. -/
  surjective_state : Function.Surjective state
  /-- The potentials are continuous in the state. -/
  continuous_potentials : Continuous potentials
  /-- The currents are continuous in the state. -/
  continuous_currents : Continuous currents
  /-- The state is given by rows of the certificate. -/
  state_eq_mulVec : ∀ φ i, state (φ, i) =
    realOfSparse cert.dec.k (c.withClamps K).size cert.dec.Uᵢ *ᵥ
      (Fin.append φ i : Fin (c.withClamps K).size → ℝ)
  /-- The state is continuous in the charges and fluxes. -/
  continuous_ofStored : Continuous ofStored
  /-- The charges and fluxes determine the state. -/
  state_eq_ofStored : ∀ φ i, state (φ, i) = ofStored ((c.withClamps K).stored φ i)
  /-- The potentials and currents of a state have its charges and fluxes. -/
  stored_state : ∀ φ i, (c.withClamps K).stored (potentials (state (φ, i)))
    (currents (state (φ, i))) = (c.withClamps K).stored φ i
  /-- The clamp voltages of a state. -/
  clampVoltage_potentials : ∀ x k,
    Netlist.clampVoltage (potentials x) k = e k - ((cert.model c K).toSystem.C *ᵥ x) k
  /-- Constant unknowns `z` that solve the equations with constant clamp currents `w` give a state
  at which the state equation holds with these currents. -/
  exists_state_eq : ∀ (w : Fin K.length → ℝ) (z : Fin (c.withClamps K).size → ℝ),
    (c.withClamps K).mna.F *ᵥ z + (c.withClamps K).mna.G *ᵥ
        (Fin.append u w : Fin (c.inputs + K.length) → ℝ) + (c.withClamps K).mna.b = 0 →
    ∃ x, (cert.model c K).toSystem.A *ᵥ x + (cert.model c K).toSystem.B *ᵥ w + f = 0 ∧
      ∀ k, Netlist.clampVoltage (c := c) (fun j => z (Fin.castAdd _ j)) k =
        e k - ((cert.model c K).toSystem.C *ᵥ x) k
  /-- Every solution of the state equation gives a trajectory. -/
  isClippedTrajectoryOn : ∀ x : ℝ → Fin cert.dec.k → ℝ,
    (∀ t ≥ 0, HasDerivWithinAt x (field (cert.model c K).toSystem.A (cert.model c K).toSystem.B
      (cert.model c K).toSystem.C g f e (x t)) (Ici 0) t) →
    c.IsClippedTrajectoryOn K g u (fun t => potentials (x t)) (fun t => currents (x t)) (Ici 0)
  /-- The state of every trajectory solves the state equation. -/
  hasDerivWithinAt_state : ∀ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) → ∀ t ≥ 0,
    HasDerivWithinAt (fun t => state (φ t, i t)) (field (cert.model c K).toSystem.A
      (cert.model c K).toSystem.B (cert.model c K).toSystem.C g f e (state (φ t, i t))) (Ici 0) t
  /-- The potentials and currents of a trajectory are those of its state. -/
  eq_of_isClippedTrajectoryOn : ∀ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) → ∀ t ≥ 0,
    φ t = potentials (state (φ t, i t)) ∧ i t = currents (state (φ t, i t))

/-- A constant solution of the circuit equations in the coordinates of `exists_loop`. -/
private theorem exists_constant_state {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ]
    [DecidableEq ρ] {D : (c.withClamps K).mna.IndexOneDecoupling κ ρ} {A : Matrix κ κ ℝ}
    {B : Matrix κ (Fin K.length) ℝ} {C : Matrix (Fin K.length) κ ℝ} {f : κ → ℝ}
    {e : Fin K.length → ℝ}
    (hD : ∀ (x : κ → ℝ) (w : Fin K.length → ℝ),
      D.A *ᵥ x + D.B *ᵥ ports u w + D.c = A *ᵥ x + B *ᵥ w + f ∧
      ∀ k, Netlist.clampVoltage (c := c) (fun j => D.reconstruct x (ports u w) (Fin.castAdd _ j))
        k = e k - (C *ᵥ x) k)
    {w : Fin K.length → ℝ} {z : Fin (c.withClamps K).size → ℝ}
    (hz : (c.withClamps K).mna.F *ᵥ z + (c.withClamps K).mna.G *ᵥ ports u w +
      (c.withClamps K).mna.b = 0) :
    ∃ x, A *ᵥ x + B *ᵥ w + f = 0 ∧
      ∀ k, Netlist.clampVoltage (c := c) (fun j => z (Fin.castAdd _ j)) k = e k - (C *ᵥ x) k := by
  have hsol : (c.withClamps K).mna.IsSolutionOn (fun _ => ports u w) (fun _ => z) (Ici 0) :=
    fun t _ => (hasDerivWithinAt_const t _ _).congr_deriv hz.symm
  obtain ⟨hr, hx⟩ := (D.isSolutionOn_iff (uniqueDiffOn_Ici 0)).1 hsol
  have hzero := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hx 0 self_mem_Ici)
    (hasDerivWithinAt_const _ _ _)
  refine ⟨D.Q₁' *ᵥ z, (hD _ w).1.symm.trans hzero, fun k => ?_⟩
  rw [← (hD _ w).2 k, ← hr 0 self_mem_Ici]

private theorem continuous_ports {κ : Type*} {W : (κ → ℝ) → Fin K.length → ℝ}
    (hW : Continuous W) : Continuous fun x => ports u (W x) := by
  refine continuous_pi (Fin.addCases (m := c.inputs) (fun j => ?_) fun k => ?_)
  · simpa [ports] using continuous_const
  · simpa [ports, Function.comp_def] using (continuous_apply k).comp hW

/-- `Netlist.exists_stateMap` for a circuit with clamps, which has the nodes of `c`. -/
private theorem exists_stateMap {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ]
    [DecidableEq ρ] (D : (c.withClamps K).mna.IndexOneDecoupling κ ρ) :
    ∃ X : ((Fin c.nodes → ℝ) × (Fin (c.withClamps K).branches.length → ℝ)) →ₗ[ℝ] κ → ℝ,
      Function.Surjective X ∧ ∀ φ i, X (φ, i) =
        D.Q₁' *ᵥ (Fin.append φ i : Fin (c.withClamps K).size → ℝ) :=
  let ⟨X, hX, hXs⟩ := Netlist.exists_stateMap D
  ⟨X, hX, fun φ i => hXs (φ, i)⟩

/-- **The circuit and the system seen by the clamps have the same solutions**: an accepted
certificate gives state coordinates. -/
theorem nonempty_coordinates (h : cert.check c K = true) (hg : ∀ k, Continuous (g k))
    (u : Fin c.inputs → ℝ) : Nonempty (cert.Coordinates c K g u) := by
  obtain ⟨D, f, e, hQ, hD⟩ := exists_loop h u
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, hc⟩, -⟩, -⟩, -⟩ := h
  let W (x : Fin cert.dec.k → ℝ) (k : Fin K.length) : ℝ :=
    g k (e k - ((cert.model c K).toSystem.C *ᵥ x) k)
  let Z x := D.reconstruct x (ports u (W x))
  have hW : Continuous W := continuous_pi fun k => (hg k).comp (by fun_prop)
  have hZ : Continuous Z := by
    have := continuous_ports (u := u) hW
    unfold Z DescriptorSystem.IndexOneDecoupling.reconstruct
    fun_prop
  have hgW x : (fun k => g k (Netlist.clampVoltage (c := c) (fun j => Z x (Fin.castAdd _ j)) k)) =
      W x := funext fun k => congrArg (g k) ((hD x (W x)).2 k)
  obtain ⟨X, hX, hXs⟩ := exists_stateMap D
  have key φ i (hφ : c.IsClippedTrajectoryOn K g u φ i (Ici 0)) :
      (∀ t ≥ 0, HasDerivWithinAt (fun t => X (φ t, i t)) (field (cert.model c K).toSystem.A
        (cert.model c K).toSystem.B (cert.model c K).toSystem.C g f e (X (φ t, i t))) (Ici 0) t) ∧
      ∀ t ≥ 0, (φ t = fun j => Z (X (φ t, i t)) (Fin.castAdd _ j)) ∧
        i t = fun b => Z (X (φ t, i t)) (Fin.natAdd _ b) := by
    simp only [hXs]
    obtain ⟨hr, hx⟩ := (D.isSolutionOn_iff (uniqueDiffOn_Ici 0)).1 (hφ.isSolutionOn hc)
    have hr' t (ht : t ∈ Ici (0 : ℝ)) : Fin.append (φ t) (i t) =
        Z (D.Q₁' *ᵥ Fin.append (φ t) (i t)) ∧
          (fun k => g k (Netlist.clampVoltage (φ t) k)) = W (D.Q₁' *ᵥ Fin.append (φ t) (i t)) := by
      have h₁ := hr t ht
      have h₂ : (fun k => g k (Netlist.clampVoltage (φ t) k)) =
          W (D.Q₁' *ᵥ Fin.append (φ t) (i t)) := by
        refine funext fun k => congrArg (g k) (Eq.trans ?_ ((hD _ fun k =>
          g k (Netlist.clampVoltage (φ t) k)).2 k))
        refine congrArg (Netlist.clampVoltage · k) (funext fun j => ?_)
        rw [← Fin.append_left (φ t) (i t) j]
        exact congrFun h₁ _
      exact ⟨h₁.trans (congrArg (fun w => D.reconstruct _ (ports u w)) h₂), h₂⟩
    refine ⟨fun t ht => (hx t ht).congr_deriv ?_, fun t ht => ⟨funext fun j => ?_,
      funext fun b => ?_⟩⟩
    · exact (congrArg (fun w => D.A *ᵥ _ + D.B *ᵥ ports u w + D.c) (hr' t ht).2).trans
        (hD _ _).1
    · exact (Fin.append_left (φ t) (i t) j).symm.trans (congrFun (hr' t ht).1 _)
    · exact (Fin.append_right (φ t) (i t) b).symm.trans (congrFun (hr' t ht).1 _)
  exact ⟨{
    f, e
    state := X
    ofStored := fun y => D.P₁ *ᵥ (Fin.append 0 y : Fin (c.withClamps K).size → ℝ)
    potentials := fun x j => Z x (Fin.castAdd _ j)
    currents := fun x b => Z x (Fin.natAdd _ b)
    surjective_state := hX
    continuous_potentials := by fun_prop
    continuous_currents := by fun_prop
    state_eq_mulVec := fun φ i => hQ ▸ hXs φ i
    continuous_ofStored := continuous_const.matrix_mulVec (by fun_prop)
    state_eq_ofStored := fun φ i => (hXs φ i).trans (Netlist.state_eq_mulVec_stored D _ _)
    stored_state := fun φ i => (hXs φ i).symm ▸ Netlist.stored_reconstruct D φ i _ rfl
    clampVoltage_potentials := fun x => (hD x (W x)).2
    exists_state_eq := fun _ _ => exists_constant_state hD
    isClippedTrajectoryOn := fun x hx => by
      have := Netlist.isTrajectoryOn_of_isSolutionOn hc (uniqueDiffOn_Ici 0)
        (D.isSolutionOn_reconstruct (u := fun t => ports u (W (x t)))
          fun t ht => (hx t ht).congr_deriv (hD (x t) _).1.symm)
      exact (congrArg (fun v => (c.withClamps K).IsTrajectoryOn v _ _ _)
        (funext fun t => congrArg (ports u) (hgW (x t)))).mpr this
    hasDerivWithinAt_state := fun φ i hφ => (key φ i hφ).1
    eq_of_isClippedTrajectoryOn := fun φ i hφ => (key φ i hφ).2 }⟩

end

end ClampLoopCert

/-- An untrusted certificate that a circuit with several clamps recovers. -/
structure SeveralClampsCert extends ClampLoopCert where
  /-- The certificate for the linear system seen by the clamps. -/
  feedback : ClippedFeedbackCert

namespace SeveralClampsCert

/-- Whether `cert` is accepted for the circuit `c` with the clamps `K`. -/
@[expose] def check (cert : SeveralClampsCert) (c : Netlist) (K : List Clamp) : Bool :=
  cert.toClampLoopCert.check c K &&
    cert.feedback.check (cert.model c K) (K.map (·.conductance))

variable {cert : SeveralClampsCert} {c : Netlist} {K : List Clamp} {g : Fin K.length → ℝ → ℝ}
  {u : Fin c.inputs → ℝ}

private theorem loop_check (h : cert.check c K = true) :
    cert.toClampLoopCert.check c K = true := by
  simp only [check, Bool.and_eq_true] at h
  exact h.1

private theorem isStorage (h : cert.check c K = true) :
    Cslib.ForMathlib.ClippedFeedback.IsStorage (cert.model c K).toSystem.A
      (cert.model c K).toSystem.B (cert.model c K).toSystem.C
      (fun k : Fin K.length => (K[k].conductance : ℝ))
      ((ofLists cert.dec.k cert.dec.k cert.feedback.P).map (↑))
      (fun k => ((cert.feedback.mu.getD k 0 : ℚ) : ℝ))
      fun k => ((cert.feedback.gamma.getD k 0 : ℚ) : ℝ) := by
  simp only [check, Bool.and_eq_true] at h
  simpa using cert.feedback.isStorage_of_check h.2

/-- **Every trajectory is bounded**, in all node potentials and branch currents. -/
theorem exists_norm_le_of_check (h : cert.check c K = true)
    (hg : ∀ k, IsClippingLaw (K[k].conductance : ℝ) (g k)) {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin (c.withClamps K).branches.length → ℝ}
    (hφ : c.IsClippedTrajectoryOn K g u φ i (Ici 0)) :
    ∃ M, ∀ t ≥ 0, ‖φ t‖ ≤ M ∧ ‖i t‖ ≤ M := by
  obtain ⟨S⟩ := ClampLoopCert.nonempty_coordinates (loop_check h) (fun k => (hg k).continuous) u
  have hx := S.hasDerivWithinAt_state φ i hφ
  have hr := S.eq_of_isClippedTrajectoryOn φ i hφ
  obtain ⟨M, hM⟩ := (isStorage h).exists_norm_le hg S.f S.e (S.state (φ 0, i 0))
  obtain ⟨M₁, h₁⟩ := (isCompact_closedBall (0 : Fin cert.dec.k → ℝ) M).exists_bound_of_continuousOn
    S.continuous_potentials.continuousOn
  obtain ⟨M₂, h₂⟩ := (isCompact_closedBall (0 : Fin cert.dec.k → ℝ) M).exists_bound_of_continuousOn
    S.continuous_currents.continuousOn
  refine ⟨max M₁ M₂, fun t ht => ?_⟩
  have hm := mem_closedBall_zero_iff.2 (hM t ht _ rfl fun s hs =>
    (hx s hs.1).mono Icc_subset_Ici_self)
  exact ⟨by rw [(hr t ht).1]; exact (h₁ _ hm).trans (le_max_left _ _),
    by rw [(hr t ht).2]; exact (h₂ _ hm).trans (le_max_right _ _)⟩

/-- **Recovery.** There is a steady state, a constant trajectory, and all node potentials and branch
currents of every trajectory converge to it. -/
theorem exists_steady_of_check (h : cert.check c K = true)
    (hg : ∀ k, IsClippingLaw (K[k].conductance : ℝ) (g k)) (u : Fin c.inputs → ℝ) :
    ∃ (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin (c.withClamps K).branches.length → ℝ),
      c.IsClippedTrajectoryOn K g u (fun _ => φ₀) (fun _ => i₀) (Ici 0) ∧
      ∀ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) →
        Tendsto φ atTop (𝓝 φ₀) ∧ Tendsto i atTop (𝓝 i₀) := by
  obtain ⟨S⟩ := ClampLoopCert.nonempty_coordinates (loop_check h) (fun k => (hg k).continuous) u
  have hS := isStorage h
  obtain ⟨x₀, hx₀⟩ := hS.exists_rest hg S.f S.e
  refine ⟨S.potentials x₀, S.currents x₀,
    S.isClippedTrajectoryOn (fun _ => x₀) fun t _ => hx₀ ▸ hasDerivWithinAt_const t _ x₀,
    fun φ i hφ => ?_⟩
  have hx := S.hasDerivWithinAt_state φ i hφ
  have hr := S.eq_of_isClippedTrajectoryOn φ i hφ
  obtain ⟨M, hM⟩ := hS.exists_norm_le hg S.f S.e (S.state (φ 0, i 0))
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨Q, ε, σ, l, q, η, δ, hQ⟩ := cert.feedback.exists_isMultiplier_of_check h.2
  have hlim := hQ.tendsto (fun k => (hg k).monotone) (fun k => (hg k).continuous) hx₀ hx
    fun t ht => hM t ht _ rfl fun s hs => (hx s hs.1).mono Icc_subset_Ici_self
  exact ⟨((S.continuous_potentials.tendsto x₀).comp hlim).congr'
      ((eventually_ge_atTop 0).mono fun t ht => (hr t ht).1.symm),
    ((S.continuous_currents.tendsto x₀).comp hlim).congr'
      ((eventually_ge_atTop 0).mono fun t ht => (hr t ht).2.symm)⟩

/-- **A trajectory from every start**, that is, from the capacitor charges and inductor fluxes of
any node potentials `φ₀` and branch currents `i₀`, for locally Lipschitz laws. -/
theorem exists_trajectory_of_check (h : cert.check c K = true)
    (hg : ∀ k, IsClippingLaw (K[k].conductance : ℝ) (g k)) (hl : ∀ k, LocallyLipschitz (g k))
    (u : Fin c.inputs → ℝ) (φ₀ : Fin c.nodes → ℝ)
    (i₀ : Fin (c.withClamps K).branches.length → ℝ) :
    ∃ φ i, c.IsClippedTrajectoryOn K g u φ i (Ici 0) ∧
      (c.withClamps K).stored (φ 0) (i 0) = (c.withClamps K).stored φ₀ i₀ := by
  obtain ⟨S⟩ := ClampLoopCert.nonempty_coordinates (loop_check h) (fun k => (hg k).continuous) u
  obtain ⟨x, hx₀, hx⟩ := (isStorage h).exists_solution hg hl S.f S.e (S.state (φ₀, i₀))
  exact ⟨_, _, S.isClippedTrajectoryOn x hx, by rw [hx₀, S.stored_state]⟩

end SeveralClampsCert

end Cslib.Electrical
