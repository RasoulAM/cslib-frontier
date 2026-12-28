/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.DeferredMeasurement
public import CslibFrontier.Computability.Complexity.Classes.BQP
import CslibFrontier.Computability.Complexity.Classes.BQP.PhaseGates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time deferred measurement and uniform channel circuit families

This module proves that the exact deferred-measurement compiler
`Cslib.Quantum.DeferredMeasurement.deferOps` and its ancilla counter
`Cslib.Quantum.DeferredMeasurement.deferAncillas`
(`CslibFrontier/Computability/Circuit/Quantum/DeferredMeasurement.lean`) are computable in
polynomial time under the canonical tagged encoding `Cslib.Quantum.encChannelOpCode`
(`CslibFrontier/Computability/Circuit/Quantum/ChannelCode.lean`), and packages the result as a
polynomial-time uniform compilation of general mid-circuit-measurement quantum circuit families into
`Cslib.Quantum.UniformPhaseCircuitFamily` and `Cslib.Quantum.UniformCircuitFamily`
([Nielsen and Chuang][NielsenChuang2010], Section 4.4).

## Main definitions

* `Cslib.Quantum.ChannelOpCode.elim`: constructor case elimination matching
  `Cslib.Quantum.encChannelOpCode`.
* `Cslib.Quantum.UniformChannelCircuitFamily`: polynomial-time uniform families of general quantum
  circuits with mid-circuit measurements, qubit resets to `|0⟩`, and classically controlled unitary
  gates over `PhaseGateCode`, with multi-bit marginal measurement probabilities
  `Cslib.Quantum.UniformChannelCircuitFamily.measureProb`.
* `Cslib.Quantum.UniformChannelCircuitFamily.toPhaseFamily`,
  `Cslib.Quantum.UniformChannelCircuitFamily.toCircuitFamily`: polynomial-time uniform compilation
  via `DeferredMeasurement.deferOps` and `UniformPhaseCircuitFamily.realify`.
* `Cslib.Quantum.UniformPhaseCircuitFamily.toChannelFamily`: embedding measurement-free phase
  circuit families into `UniformChannelCircuitFamily`.

## Main results

* `Cslib.Quantum.ChannelOpCode.computableInPolyTime_unitary`, `.computableInPolyTime_measure`,
  `.computableInPolyTime_reset`, `.computableInPolyTime_condGate`, `.computableInPolyTime_elimSnd`,
  `.computableInPolyTime_elim`: polynomial-time constructors and case elimination for
  `encChannelOpCode`.
* `Cslib.Quantum.DeferredMeasurement.computableInPolyTime_deferAncillas`,
  `Cslib.Quantum.DeferredMeasurement.computableInPolyTime_deferOps`: polynomial-time computability
  of ancilla allocation and deferred-measurement compilation.
* `Cslib.Quantum.UniformChannelCircuitFamily.measureProb_toPhaseFamily`,
  `Cslib.Quantum.UniformChannelCircuitFamily.measureProb_toCircuitFamily`,
  `Cslib.Quantum.UniformChannelCircuitFamily.onesProb_toPhaseFamily`,
  `Cslib.Quantum.UniformChannelCircuitFamily.acceptProb_toPhaseFamily`,
  `Cslib.Quantum.UniformChannelCircuitFamily.onesProb_toCircuitFamily`,
  `Cslib.Quantum.UniformChannelCircuitFamily.acceptProb_toCircuitFamily`: exact preservation of
  multi-bit marginal measurement and acceptance probabilities under deferred measurement and
  real-encoding lowering.
* `Cslib.Complexity.mem_BQP_iff_channel`: `BQP` is unchanged by mid-circuit measurements, resets,
  and classically controlled gates.

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010],
  Section 4.4 (Principle of deferred measurement)
* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003]
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time constructors and elimination for `encChannelOpCode` -/

/-- Payload sum encoding matching `Cslib.Quantum.encChannelOpCode`. -/
private abbrev encChannelOpCodePayload :
    ((PhaseGateCode ⊕ ℕ) ⊕ (ℕ ⊕ (ℕ × PhaseGateCode))) ↪ List Bool :=
  encSum (encSum encPhaseGateCode encUnary)
    (encSum encUnary (encProd encUnary encPhaseGateCode))

namespace ChannelOpCode

/-- Unpacking `ChannelOpCode` into its tagged sum representation is polynomial-time. -/
private theorem computableInPolyTime_toSumEquiv :
    ComputableInPolyTime ChannelOpCode.toSumEquiv encChannelOpCode encChannelOpCodePayload :=
  ComputableInPolyTime.of_eq fun op => by
    cases op <;> simp [ChannelOpCode.toSumEquiv, encSum_inl, encSum_inr]

attribute [local fun_prop] computableInPolyTime_toSumEquiv

/-- Packing the tagged sum representation back into `ChannelOpCode` is polynomial-time. -/
private theorem computableInPolyTime_ofSumEquiv :
    ComputableInPolyTime ChannelOpCode.toSumEquiv.symm encChannelOpCodePayload encChannelOpCode :=
  ComputableInPolyTime.of_eq fun s => by
    rcases s with (g | t) | (t | ⟨c, g⟩) <;>
      simp [ChannelOpCode.toSumEquiv, encSum_inl, encSum_inr]

/-- Constructing `ChannelOpCode.unitary` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_unitary :
    ComputableInPolyTime ChannelOpCode.unitary encPhaseGateCode encChannelOpCode :=
  (computableInPolyTime_ofSumEquiv.comp
    ((sumInl _ _).comp (sumInl encPhaseGateCode encUnary))).of_enc_eq fun _ => rfl

/-- Constructing `ChannelOpCode.measure` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_measure :
    ComputableInPolyTime ChannelOpCode.measure encUnary encChannelOpCode :=
  (computableInPolyTime_ofSumEquiv.comp
    ((sumInl _ _).comp (sumInr encPhaseGateCode encUnary))).of_enc_eq fun _ => rfl

/-- Constructing `ChannelOpCode.reset` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reset :
    ComputableInPolyTime ChannelOpCode.reset encUnary encChannelOpCode :=
  (computableInPolyTime_ofSumEquiv.comp
    ((sumInr _ _).comp (sumInl encUnary (encProd encUnary encPhaseGateCode)))).of_enc_eq
    fun _ => rfl

/-- Constructing `ChannelOpCode.condGate` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_condGate :
    ComputableInPolyTime (fun p : ℕ × PhaseGateCode => ChannelOpCode.condGate p.1 p.2)
      (encProd encUnary encPhaseGateCode) encChannelOpCode :=
  (computableInPolyTime_ofSumEquiv.comp
    ((sumInr _ _).comp (sumInr encUnary (encProd encUnary encPhaseGateCode)))).of_enc_eq
    fun _ => rfl

/-- Compositional polynomial-time rule for `ChannelOpCode.unitary`. -/
@[fun_prop]
theorem computableInPolyTime_unitary' {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → PhaseGateCode} (hg : ComputableInPolyTime g encIn encPhaseGateCode) :
    ComputableInPolyTime (fun x => ChannelOpCode.unitary (g x)) encIn encChannelOpCode :=
  computableInPolyTime_unitary.comp hg

/-- Compositional polynomial-time rule for `ChannelOpCode.measure`. -/
@[fun_prop]
theorem computableInPolyTime_measure' {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ℕ} (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => ChannelOpCode.measure (t x)) encIn encChannelOpCode :=
  computableInPolyTime_measure.comp ht

/-- Compositional polynomial-time rule for `ChannelOpCode.reset`. -/
@[fun_prop]
theorem computableInPolyTime_reset' {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ℕ} (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => ChannelOpCode.reset (t x)) encIn encChannelOpCode :=
  computableInPolyTime_reset.comp ht

/-- Compositional polynomial-time rule for `ChannelOpCode.condGate`. -/
@[fun_prop]
theorem computableInPolyTime_condGate' {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → ℕ} {g : γ → PhaseGateCode}
    (hc : ComputableInPolyTime c encIn encUnary)
    (hg : ComputableInPolyTime g encIn encPhaseGateCode) :
    ComputableInPolyTime (fun x => ChannelOpCode.condGate (c x) (g x)) encIn encChannelOpCode :=
  computableInPolyTime_condGate.comp (hc.prod hg)

/-- Case analysis by constructor on `ChannelOpCode`. -/
@[expose] def elim {ε : Sort _} (op : ChannelOpCode)
    (fU : PhaseGateCode → ε) (fM : ℕ → ε) (fR : ℕ → ε)
    (fC : ℕ → PhaseGateCode → ε) : ε :=
  match op with
  | .unitary g => fU g
  | .measure t => fM t
  | .reset t => fR t
  | .condGate c g => fC c g

/-- Polynomial-time case elimination on the second component of a pair `γ × ChannelOpCode`. -/
theorem computableInPolyTime_elimSnd {γ ε : Type} {encIn : γ ↪ List Bool} {encOut : ε ↪ List Bool}
    {fU : γ → PhaseGateCode → ε} {fM : γ → ℕ → ε} {fR : γ → ℕ → ε}
    {fC : γ → ℕ → PhaseGateCode → ε}
    (hU : ComputableInPolyTime (fun p : γ × PhaseGateCode => fU p.1 p.2)
      (encProd encIn encPhaseGateCode) encOut)
    (hM : ComputableInPolyTime (fun p : γ × ℕ => fM p.1 p.2)
      (encProd encIn encUnary) encOut)
    (hR : ComputableInPolyTime (fun p : γ × ℕ => fR p.1 p.2)
      (encProd encIn encUnary) encOut)
    (hC : ComputableInPolyTime (fun p : γ × (ℕ × PhaseGateCode) => fC p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary encPhaseGateCode)) encOut) :
    ComputableInPolyTime
      (fun p : γ × ChannelOpCode => p.2.elim (fU p.1) (fM p.1) (fR p.1) (fC p.1))
      (encProd encIn encChannelOpCode) encOut := by
  have hL := sumElimSnd hU hM
  have hR' := sumElimSnd hR (right := fun x (cg : ℕ × PhaseGateCode) => fC x cg.1 cg.2) hC
  have hSum := sumElimSnd
    (left := fun x (s : PhaseGateCode ⊕ ℕ) => s.elim (fU x) (fM x))
    (right := fun x (s : ℕ ⊕ (ℕ × PhaseGateCode)) => s.elim (fR x) fun cg => fC x cg.1 cg.2)
    hL hR'
  have hMap : ComputableInPolyTime (fun p : γ × ChannelOpCode => (p.1, p.2.toSumEquiv))
      (encProd encIn encChannelOpCode) (encProd encIn encChannelOpCodePayload) := by
    polytime
  refine (hSum.comp hMap).of_enc_eq fun p => ?_
  rcases p with ⟨x, op⟩
  cases op <;> rfl

/-- Polynomial-time case elimination on a `ChannelOpCode`. -/
theorem computableInPolyTime_elim {ε : Type} {encOut : ε ↪ List Bool}
    {fU : PhaseGateCode → ε} {fM : ℕ → ε} {fR : ℕ → ε}
    {fC : ℕ → PhaseGateCode → ε}
    (hU : ComputableInPolyTime fU encPhaseGateCode encOut)
    (hM : ComputableInPolyTime fM encUnary encOut)
    (hR : ComputableInPolyTime fR encUnary encOut)
    (hC : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => fC p.1 p.2)
      (encProd encUnary encPhaseGateCode) encOut) :
    ComputableInPolyTime (fun op : ChannelOpCode => op.elim fU fM fR fC)
      encChannelOpCode encOut := by
  have h := computableInPolyTime_elimSnd (encIn := encBool) (encOut := encOut)
    (fU := fun _ g => fU g) (fM := fun _ t => fM t) (fR := fun _ t => fR t)
    (fC := fun _ c g => fC c g)
    (by polytime) (by polytime) (by polytime) (by polytime)
  have hPair : ComputableInPolyTime (fun op : ChannelOpCode => (false, op))
      encChannelOpCode (encProd encBool encChannelOpCode) := by
    polytime
  exact (h.comp hPair).of_enc_eq fun _ => rfl

end ChannelOpCode

/-! ### Polynomial-time computability of `DeferredMeasurement.deferAncillas` and `deferOps` -/

namespace DeferredMeasurement

/-- Computing the ancilla count consumed by a single `ChannelOpCode` is polynomial-time. -/
private theorem computableInPolyTime_deferOpAncillas :
    ComputableInPolyTime deferOpAncillas encChannelOpCode encUnary := by
  refine (ChannelOpCode.computableInPolyTime_elim (encOut := encUnary)
    (fU := fun g => deferOpAncillas (.unitary g))
    (fM := fun t => deferOpAncillas (.measure t))
    (fR := fun t => deferOpAncillas (.reset t))
    (fC := fun c g => deferOpAncillas (.condGate c g))
    (by dsimp only [deferOpAncillas]; polytime)
    (by dsimp only [deferOpAncillas]; polytime)
    (by dsimp only [deferOpAncillas]; polytime)
    (by dsimp only [deferOpAncillas]; polytime)).of_enc_eq fun op => ?_
  cases op <;> rfl

attribute [local fun_prop] computableInPolyTime_deferOpAncillas

private theorem deferAncillas_eq_foldl_aux (acc : ℕ) (ops : List ChannelOpCode) :
    ops.foldl (fun n op => n + deferOpAncillas op) acc = acc + deferAncillas ops := by
  induction ops generalizing acc with
  | nil => simp [deferAncillas_nil]
  | cons op ops ih =>
    simp only [List.foldl_cons, deferAncillas_cons, ih, Nat.add_assoc]

private theorem deferAncillas_eq_foldl (ops : List ChannelOpCode) :
    deferAncillas ops = ops.foldl (fun n op => n + deferOpAncillas op) 0 := by
  rw [deferAncillas_eq_foldl_aux, Nat.zero_add]

/-- Computing `DeferredMeasurement.deferAncillas` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_deferAncillas :
    ComputableInPolyTime deferAncillas (encList encChannelOpCode) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ChannelOpCode => p.1 + deferOpAncillas p.2)
      (encProd encUnary encChannelOpCode) encUnary := by
    polytime
  have hfold := foldl_of_bounded_growth (encA := encChannelOpCode)
    (encL := encList encChannelOpCode) (encB := encUnary) (list := id) (init := fun _ => 0)
    (step := fun n op => n + deferOpAncillas op) id' (const 0) hstep (growth := 4)
    (fun state op => by
      simp only [encUnary_apply, List.length_replicate]
      have hle := deferOpAncillas_le op
      omega)
  exact hfold.of_enc_eq fun ops => by
    simp only [id_eq, deferAncillas_eq_foldl]

/-- Compositional polynomial-time rule for `DeferredMeasurement.deferAncillas`. -/
@[fun_prop]
theorem computableInPolyTime_deferAncillas_comp {γ : Type} {encIn : γ ↪ List Bool}
    {ops : γ → List ChannelOpCode}
    (hops : ComputableInPolyTime ops encIn (encList encChannelOpCode)) :
    ComputableInPolyTime (fun x => deferAncillas (ops x)) encIn encUnary :=
  computableInPolyTime_deferAncillas.comp hops

private theorem computableInPolyTime_map_fredkinCodes {γ : Type} {encIn : γ ↪ List Bool}
    {c a b : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime
      (fun x => (GateCode.fredkinCodes (c x) (a x) (b x)).map (⟨false, ·⟩))
      encIn (encList encPhaseGateCode) := by
  polytime [GateCode.fredkinCodes]

attribute [local fun_prop] computableInPolyTime_map_fredkinCodes

/-- Compiling a single `ChannelOpCode` into its deferred `PhaseGateCode` list is polynomial-time. -/
private theorem computableInPolyTime_deferOpGates :
    ComputableInPolyTime (fun p : ℕ × ChannelOpCode => deferOpGates p.1 p.2)
      (encProd encUnary encChannelOpCode) (encList encPhaseGateCode) := by
  refine (ChannelOpCode.computableInPolyTime_elimSnd
    (fU := fun a g => deferOpGates a (.unitary g))
    (fM := fun a t => deferOpGates a (.measure t))
    (fR := fun a t => deferOpGates a (.reset t))
    (fC := fun a c g => deferOpGates a (.condGate c g))
    (by polytime [deferOpGates])
    (by polytime [deferOpGates])
    (by polytime [deferOpGates, GateCode.swapWireCodes])
    (by polytime [deferOpGates])).of_enc_eq fun p => ?_
  cases p.2 <;> rfl

attribute [local fun_prop] computableInPolyTime_deferOpGates

/-- Indexed `flatMap` characterization of `DeferredMeasurement.deferOps`: operation `i` receives
ancilla base `w + deferAncillas (ops.take i)`. -/
private theorem deferOps_eq_flatMap_range (w : ℕ) (ops : List ChannelOpCode) :
    deferOps w ops =
      (List.range ops.length).flatMap fun i =>
        deferOpGates (w + deferAncillas (ops.take i)) (ops.getD i (.measure 0)) := by
  induction ops generalizing w with
  | nil => simp [deferOps_nil]
  | cons op ops ih =>
    rw [deferOps_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [List.take_zero, deferAncillas_nil, Nat.add_zero, List.getD_cons_zero]
    refine congrArg (deferOpGates w op ++ ·) ?_
    rw [ih (w + deferOpAncillas op)]
    refine List.flatMap_congr fun i _ => ?_
    simp only [List.take_succ_cons, deferAncillas_cons, List.getD_cons_succ, Nat.add_assoc]

/-- **`DeferredMeasurement.deferOps` is computable in polynomial time** from the initial register
width `w` (in unary) and the list of `ChannelOpCode` operations (in `encList encChannelOpCode`). -/
@[fun_prop]
theorem computableInPolyTime_deferOps :
    ComputableInPolyTime
      (fun p : ℕ × List ChannelOpCode => deferOps p.1 p.2)
      (encProd encUnary (encList encChannelOpCode)) (encList encPhaseGateCode) := by
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List ChannelOpCode) × ℕ =>
        deferOpGates (q.1.1 + deferAncillas (q.1.2.take q.2)) (q.1.2.getD q.2 (.measure 0)))
      (encProd (encProd encUnary (encList encChannelOpCode)) encUnary)
      (encList encPhaseGateCode) := by
    polytime
  have hrange : ComputableInPolyTime (fun p : ℕ × List ChannelOpCode => List.range p.2.length)
      (encProd encUnary (encList encChannelOpCode)) (encList encUnary) := by
    polytime
  exact (flatMapWithInput hrange hbody).of_enc_eq fun p => by
    rw [deferOps_eq_flatMap_range]

/-- Compositional polynomial-time rule for `DeferredMeasurement.deferOps`. -/
@[fun_prop]
theorem computableInPolyTime_deferOps_comp {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {ops : γ → List ChannelOpCode}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hops : ComputableInPolyTime ops encIn (encList encChannelOpCode)) :
    ComputableInPolyTime (fun x => deferOps (w x) (ops x)) encIn (encList encPhaseGateCode) :=
  computableInPolyTime_deferOps.comp (hw.prod hops)

end DeferredMeasurement

/-! ### Uniform families of general channel circuits -/

/-- A **polynomial-time uniform family of general quantum circuits** over `ChannelOpCode`
(unitaries from `PhaseGateCode`, mid-circuit computational-basis measurements, mid-circuit resets
to `|0⟩`, and classically controlled unitary gates). On inputs of length `n` it uses a register of
`width n` qubits, at least `n` and at least one, and the well-formed operations `ops n`; both are
computed from `n` in unary in polynomial time. -/
structure UniformChannelCircuitFamily where
  /-- The number of qubits used on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- The channel operations of the circuit used on inputs of length `n`, applied first to last. -/
  ops : ℕ → List ChannelOpCode
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  computableInPolyTime_ops : ComputableInPolyTime ops encUnary (encList encChannelOpCode)
  le_width : ∀ n, n ≤ width n
  width_pos : ∀ n, 0 < width n
  wellFormed : ∀ n, ∀ op ∈ ops n, op.WellFormed (width n)

namespace UniformChannelCircuitFamily

/-- The probability that measuring the final density matrix of `F` on the input word `x`, started
in `|x 0^{m - |x|}⟩`, yields an outcome in `S` on the original `F.width x.length` qubits. -/
@[expose] noncomputable def measureProb (F : UniformChannelCircuitFamily) (x : List Bool)
    (S : Finset (Fin (F.width x.length) → Bool)) : ℝ :=
  (∑ y ∈ S, ChannelOpCode.evalDMOn (F.width x.length) (F.ops x.length) x y y).re

/-- The probability that the final measurement of the family's circuit on the input word `x`,
started in `|x 0^{m - |x|}⟩`, finds every qubit of `S` in state `1`. -/
@[expose] noncomputable def onesProb (F : UniformChannelCircuitFamily) (S : List ℕ)
    (x : List Bool) : ℝ :=
  ChannelOpCode.onesProbOn (F.width x.length) (F.ops x.length) S x

/-- The **acceptance probability** of the family on the input word `x`: its circuit for inputs of
length `|x|`, started in `|x 0^{m - |x|}⟩`, ends with qubit `0` measured in state `1`. -/
@[expose] noncomputable def acceptProb (F : UniformChannelCircuitFamily) (x : List Bool) : ℝ :=
  F.onesProb [0] x

@[simp] theorem onesProb_nil_input (F : UniformChannelCircuitFamily) (S : List ℕ) :
    F.onesProb S [] = ChannelOpCode.onesProb (F.width 0) (F.ops 0) S := rfl

@[simp] theorem acceptProb_nil_input (F : UniformChannelCircuitFamily) :
    F.acceptProb [] = ChannelOpCode.acceptProb (F.width 0) (F.ops 0) := rfl

theorem onesProb_nonneg (F : UniformChannelCircuitFamily) (S : List ℕ) (x : List Bool) :
    0 ≤ F.onesProb S x :=
  ChannelOpCode.onesProbOn_nonneg (F.width x.length) (F.ops x.length) S x

theorem onesProb_le_one (F : UniformChannelCircuitFamily) (S : List ℕ) (x : List Bool) :
    F.onesProb S x ≤ 1 :=
  ChannelOpCode.onesProbOn_le_one (F.wellFormed x.length) S x

theorem acceptProb_nonneg (F : UniformChannelCircuitFamily) (x : List Bool) :
    0 ≤ F.acceptProb x :=
  F.onesProb_nonneg [0] x

theorem acceptProb_le_one (F : UniformChannelCircuitFamily) (x : List Bool) :
    F.acceptProb x ≤ 1 :=
  F.onesProb_le_one [0] x

/-- **Deferred-measurement compilation to a uniform phase-gate circuit family**: replaces all
mid-circuit measurements, resets, and classically controlled gates with unitary `PhaseGateCode`
gates using `DeferredMeasurement.deferOps` and `DeferredMeasurement.deferAncillas`. -/
@[expose] def toPhaseFamily (F : UniformChannelCircuitFamily) : UniformPhaseCircuitFamily where
  width n := F.width n + DeferredMeasurement.deferAncillas (F.ops n)
  gates n := DeferredMeasurement.deferOps (F.width n) (F.ops n)
  computableInPolyTime_width := by
    have hw := F.computableInPolyTime_width
    have hops := F.computableInPolyTime_ops
    polytime
  computableInPolyTime_gates :=
    DeferredMeasurement.computableInPolyTime_deferOps_comp
      F.computableInPolyTime_width F.computableInPolyTime_ops
  le_width n := (F.le_width n).trans (Nat.le_add_right _ _)
  width_pos n := lt_of_lt_of_le (F.width_pos n) (Nat.le_add_right _ _)
  wellFormed n := DeferredMeasurement.wellFormed_deferOps (F.wellFormed n)

/-- **Full polynomial-time compilation to a real uniform circuit family** over
`{H, NOT, CNOT, Toffoli}` by composing deferred measurement (`toPhaseFamily`) with Aharonov's
real-encoding simulation (`UniformPhaseCircuitFamily.realify`). -/
@[expose] def toCircuitFamily (F : UniformChannelCircuitFamily) : UniformCircuitFamily :=
  F.toPhaseFamily.realify

/-- The original register width is bounded by the deferred phase-family width. -/
theorem width_le_toPhaseFamily (F : UniformChannelCircuitFamily) (n : ℕ) :
    F.width n ≤ F.toPhaseFamily.width n :=
  Nat.le_add_right _ _

/-- The original register width is bounded by the compiled real-circuit width. -/
theorem width_le_toCircuitFamily (F : UniformChannelCircuitFamily) (n : ℕ) :
    F.width n ≤ F.toCircuitFamily.width n :=
  (F.width_le_toPhaseFamily n).trans (Nat.le_succ _)

/-- **Exact multi-bit marginal measurement preservation under deferred measurement**: on every
input `x` and every outcome event `S` on the original `F.width x.length` qubits, `F.toPhaseFamily`
produces outcomes whose prefix on the original qubits lies in `S` with probability
`F.measureProb x S`. -/
theorem measureProb_toPhaseFamily (F : UniformChannelCircuitFamily) (x : List Bool)
    (S : Finset (Fin (F.width x.length) → Bool)) :
    Quantum.measureProb
        (Circuit.run (Circuit.ofPhaseCodes (F.toPhaseFamily.width x.length)
          (F.toPhaseFamily.gates x.length))
          (inputState (F.toPhaseFamily.width x.length) x))
        (Finset.univ.filter fun z =>
          z ∘ Fin.castLE (F.width_le_toPhaseFamily x.length) ∈ S) =
      F.measureProb x S :=
  DeferredMeasurement.measureProb_deferOps_input (F.wellFormed x.length) (F.le_width x.length) S

/-- **Exact multi-bit marginal measurement preservation under full compilation to
`UniformCircuitFamily`**: on every input `x` and every outcome event `S` on the original
`F.width x.length` qubits, `F.toCircuitFamily` produces outcomes whose prefix on the original
qubits lies in `S` with the exact density-matrix probability `F.measureProb x S`. -/
theorem measureProb_toCircuitFamily (F : UniformChannelCircuitFamily) (x : List Bool)
    (S : Finset (Fin (F.width x.length) → Bool)) :
    Quantum.measureProb
        (Circuit.run (Circuit.ofCodes (F.toCircuitFamily.width x.length)
          (F.toCircuitFamily.gates x.length))
          (inputState (F.toCircuitFamily.width x.length) x))
        (Finset.univ.filter fun z =>
          z ∘ Fin.castLE (F.width_le_toCircuitFamily x.length) ∈ S) =
      F.measureProb x S := by
  let S_phase : Finset (Fin (F.toPhaseFamily.width x.length) → Bool) :=
    Finset.univ.filter fun u => u ∘ Fin.castLE (F.width_le_toPhaseFamily x.length) ∈ S
  have hset :
      (Finset.univ.filter fun z : Fin (F.toPhaseFamily.width x.length + 1) → Bool =>
        z ∘ Fin.castLE (F.width_le_toCircuitFamily x.length) ∈ S) =
      Finset.univ.filter fun z : Fin (F.toPhaseFamily.width x.length + 1) → Bool =>
        Fin.init z ∈ S_phase := by
    ext z
    simp only [S_phase, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  change Quantum.measureProb
      (Circuit.run (Circuit.ofCodes (F.toPhaseFamily.width x.length + 1)
        (PhaseGateCode.toRealCodes (F.toPhaseFamily.width x.length)
          (F.toPhaseFamily.gates x.length)))
        (inputState (F.toPhaseFamily.width x.length + 1) x))
      (Finset.univ.filter fun z : Fin (F.toPhaseFamily.width x.length + 1) → Bool =>
        z ∘ Fin.castLE (F.width_le_toCircuitFamily x.length) ∈ S) = _
  rw [hset]
  exact (PhaseGateCode.measureProb_run_toRealCodes (F.toPhaseFamily.wellFormed x.length)
    (F.toPhaseFamily.le_width x.length) S_phase).trans (F.measureProb_toPhaseFamily x S)

/-- **Exact measurement-probability preservation under deferred measurement**: on every input `x`
and every set `S` of original register wires, `F.toPhaseFamily` measures all qubits of `S` in state
`1` with the exact same probability as the mid-circuit-measurement density-matrix semantics of
`F`. -/
theorem onesProb_toPhaseFamily (F : UniformChannelCircuitFamily) {S : List ℕ} {x : List Bool}
    (hS : ∀ j ∈ S, j < F.width x.length) :
    PhaseGateCode.onesProb (F.toPhaseFamily.width x.length) (F.toPhaseFamily.gates x.length) S x =
      F.onesProb S x :=
  DeferredMeasurement.onesProb_deferOps_input (F.wellFormed x.length) hS (F.le_width x.length)

/-- Characterization of `UniformPhaseCircuitFamily.acceptProb` via `PhaseGateCode.onesProb`. -/
private theorem acceptProb_phaseFamily_eq_onesProb (G : UniformPhaseCircuitFamily)
    (x : List Bool) :
    G.acceptProb x = PhaseGateCode.onesProb (G.width x.length) (G.gates x.length) [0] x := by
  rw [← G.acceptProb_realify x]
  change Quantum.acceptProb (G.width x.length + 1)
    (PhaseGateCode.toRealCodes (G.width x.length) (G.gates x.length)) x = _
  rw [PhaseGateCode.acceptProb_toRealCodes (G.wellFormed x.length) (G.width_pos x.length)
    (G.le_width x.length), PhaseGateCode.acceptProb_eq_onesProb]

/-- **Exact acceptance-probability preservation under deferred measurement.** -/
@[simp] theorem acceptProb_toPhaseFamily (F : UniformChannelCircuitFamily) (x : List Bool) :
    F.toPhaseFamily.acceptProb x = F.acceptProb x := by
  rw [acceptProb_phaseFamily_eq_onesProb]
  exact F.onesProb_toPhaseFamily (by simpa using F.width_pos x.length)

/-- **Exact measurement-probability preservation under deferred measurement plus real-encoding
lowering.** -/
theorem onesProb_toCircuitFamily (F : UniformChannelCircuitFamily) {S : List ℕ} {x : List Bool}
    (hS : ∀ j ∈ S, j < F.width x.length) :
    F.toCircuitFamily.onesProb S x = F.onesProb S x := by
  have hS' : ∀ j ∈ S, j < F.toPhaseFamily.width x.length := fun j hj =>
    lt_of_lt_of_le (hS j hj) (Nat.le_add_right _ _)
  calc
    F.toCircuitFamily.onesProb S x
      = PhaseGateCode.onesProb (F.toPhaseFamily.width x.length)
          (F.toPhaseFamily.gates x.length) S x :=
        PhaseGateCode.onesProb_toRealCodes (F.toPhaseFamily.wellFormed x.length) hS'
          (F.toPhaseFamily.le_width x.length)
    _ = F.onesProb S x := F.onesProb_toPhaseFamily hS

/-- **Exact acceptance-probability preservation under full compilation to
`UniformCircuitFamily`.** -/
@[simp] theorem acceptProb_toCircuitFamily (F : UniformChannelCircuitFamily) (x : List Bool) :
    F.toCircuitFamily.acceptProb x = F.acceptProb x := by
  rw [toCircuitFamily, UniformPhaseCircuitFamily.acceptProb_realify, acceptProb_toPhaseFamily]

/-- Width overhead of deferred measurement: at most `4` ancillas per channel operation. -/
theorem width_toPhaseFamily_le (F : UniformChannelCircuitFamily) (n : ℕ) :
    F.toPhaseFamily.width n ≤ F.width n + 4 * (F.ops n).length :=
  Nat.add_le_add_left (DeferredMeasurement.deferAncillas_le (F.ops n)) _

/-- Gate-count overhead of deferred measurement: at most `20` phase-gate codes per operation. -/
theorem length_toPhaseFamily_gates_le (F : UniformChannelCircuitFamily) (n : ℕ) :
    (F.toPhaseFamily.gates n).length ≤ 20 * (F.ops n).length :=
  DeferredMeasurement.length_deferOps_le (F.width n) (F.ops n)

/-- Width overhead of full compilation to `{H, NOT, CNOT, Toffoli}`: at most `4 T + 1` ancillas. -/
theorem width_toCircuitFamily_le (F : UniformChannelCircuitFamily) (n : ℕ) :
    F.toCircuitFamily.width n ≤ F.width n + 4 * (F.ops n).length + 1 :=
  Nat.add_le_add_right (F.width_toPhaseFamily_le n) 1

/-- Gate-count overhead of full compilation to `{H, NOT, CNOT, Toffoli}`: at most `80` gates per
channel operation. -/
theorem length_toCircuitFamily_gates_le (F : UniformChannelCircuitFamily) (n : ℕ) :
    (F.toCircuitFamily.gates n).length ≤ 80 * (F.ops n).length := by
  dsimp only [toCircuitFamily]
  have h1 := F.toPhaseFamily.length_realify_gates_le n
  have h2 := F.length_toPhaseFamily_gates_le n
  omega

end UniformChannelCircuitFamily

namespace UniformPhaseCircuitFamily

/-- View a measurement-free `UniformPhaseCircuitFamily` as a `UniformChannelCircuitFamily` with
purely unitary operations. -/
@[expose] def toChannelFamily (F : UniformPhaseCircuitFamily) : UniformChannelCircuitFamily where
  width := F.width
  ops n := (F.gates n).map ChannelOpCode.unitary
  computableInPolyTime_width := F.computableInPolyTime_width
  computableInPolyTime_ops := by
    have hg := F.computableInPolyTime_gates
    polytime
  le_width := F.le_width
  width_pos := F.width_pos
  wellFormed n op hop := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hop
    exact F.wellFormed n g hg

/-- Purely unitary embedding into `UniformChannelCircuitFamily` preserves acceptance probabilities
identically. -/
@[simp] theorem acceptProb_toChannelFamily (F : UniformPhaseCircuitFamily) (x : List Bool) :
    F.toChannelFamily.acceptProb x = F.acceptProb x := by
  rw [UniformChannelCircuitFamily.acceptProb_phaseFamily_eq_onesProb]
  exact ChannelOpCode.onesProbOn_map_unitary (F.width x.length) (F.gates x.length) [0] x

end UniformPhaseCircuitFamily

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- **`BQP` is unchanged by mid-circuit measurements, qubit resets, and classically controlled
unitary gates**: polynomial-time deferred measurement ([Nielsen and Chuang][NielsenChuang2010],
Section 4.4) lowers any `UniformChannelCircuitFamily` to a `UniformPhaseCircuitFamily`, and
real-encoding lowering (`Cslib.Complexity.mem_BQP_iff_phase`, [Aharonov][Aharonov2003], Theorem 2)
lowers that family into `BQP` over `{H, NOT, CNOT, Toffoli}`. -/
theorem mem_BQP_iff_channel : A ∈ BQP enc ↔ ∃ F : UniformChannelCircuitFamily, ∀ a,
    (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧ (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3) := by
  constructor
  · intro hA
    obtain ⟨F, hF⟩ := mem_BQP_iff_phase.mp hA
    exact ⟨F.toChannelFamily, fun a => by
      simpa only [UniformPhaseCircuitFamily.acceptProb_toChannelFamily] using hF a⟩
  · rintro ⟨F, hF⟩
    refine ⟨F.toCircuitFamily, fun a => ?_⟩
    simpa only [UniformChannelCircuitFamily.acceptProb_toCircuitFamily] using hF a

end Cslib.Complexity

/-! ### Checked compilation example -/

namespace Cslib.Quantum.DeferredMeasurementPolyTimeExample

open Cslib.Quantum Matrix Finset Turing.MultiTapeTM ComputableInPolyTime

/-- A uniform channel circuit family on `n + 2` qubits exercising all four `ChannelOpCode`
constructors: a phase gate `S` on qubit `0`, a mid-circuit measurement of qubit `0`, a classically
controlled NOT from qubit `0` to qubit `1`, a mid-circuit reset of qubit `0` to `|0⟩`, and a
classically controlled NOT restoring qubit `0` from qubit `1`. -/
private def exampleChannelFamily : UniformChannelCircuitFamily where
  width n := n + 2
  ops _ :=
    [ .unitary ⟨true, ⟨false, 0, []⟩⟩
    , .measure 0
    , .condGate 0 ⟨false, ⟨false, 1, []⟩⟩
    , .reset 0
    , .condGate 1 ⟨false, ⟨false, 0, []⟩⟩
    ]
  computableInPolyTime_width := by polytime
  computableInPolyTime_ops := const _
  le_width n := by omega
  width_pos n := by omega
  wellFormed n op hop := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl <;>
      simp [ChannelOpCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed,
        PhaseGateCode.qubits, GateCode.qubits]

private theorem conj_pureState_ket {w : ℕ} (K : Matrix (Fin w → Bool) (Fin w → Bool) ℂ)
    (u v : Fin w → Bool) (c : ℂ) (hK : ∀ y, K y u = if y = v then c else 0) :
    K * pureState (ket u) * Kᴴ = (c * star c) • pureState (ket v) := by
  ext y z; simp [Matrix.mul_apply, pureState_apply, ket_apply, hK]
  split_ifs <;> simp

private theorem twoKraus_proj_ket {w c : ℕ} (hc : c < w)
    (K : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) (u v : Fin w → Bool)
    (hK : ∀ y, K y u = if y = v then (if u ⟨c, hc⟩ then 1 else 0) else 0) :
    projBitMat w c false * pureState (ket u) * (projBitMat w c false)ᴴ +
        K * pureState (ket u) * Kᴴ =
      pureState (ket (if u ⟨c, hc⟩ then v else u)) := by
  rw [conj_pureState_ket _ u u (if u ⟨c, hc⟩ = false then 1 else 0) fun y => by
    by_cases hy : y = u <;> simp [projBitMat, hc, hy], conj_pureState_ket _ u v _ hK]
  cases u ⟨c, hc⟩ <;> simp

private theorem applyDM_condNot_ket {w c t : ℕ} (hc : c < w) (ht : t < w) (hct : c ≠ t)
    (u : Fin w → Bool) :
    (ChannelOpCode.condGate c ⟨false, ⟨false, t, []⟩⟩).applyDM w (pureState (ket u)) =
      pureState (ket (if u ⟨c, hc⟩ then Function.update u ⟨t, ht⟩ (!(u ⟨t, ht⟩)) else u)) := by
  set v := Function.update u ⟨t, ht⟩ (!(u ⟨t, ht⟩))
  have hU (y : Fin w → Bool) :
      (Circuit.matrix (Circuit.ofPhaseCodes w [⟨false, ⟨false, t, []⟩⟩]) : Matrix _ _ ℂ) y u =
        if y = v then 1 else 0 := by
    rw [show Circuit.ofPhaseCodes w [⟨false, ⟨false, t, []⟩⟩] = Circuit.ofCodes w [⟨false, t, []⟩]
        from rfl, ← Circuit.eval_ket_apply, Circuit.eval_ofCodes_ket (fun g hg =>
          List.mem_singleton.mp hg ▸ ⟨rfl, by simpa [GateCode.WellFormed] using ht⟩), ket_apply]
    simp [v, GateCode.classicalStep, ht]
  have hne : (⟨c, hc⟩ : Fin w) ≠ ⟨t, ht⟩ := Fin.ne_of_val_ne hct
  refine twoKraus_proj_ket hc _ u v fun y => ?_
  simp only [projBitMat, Matrix.diagonal_mul, hc, ↓reduceDIte, hU]
  by_cases hy : y = v
  · subst hy; simp [v, Function.update_of_ne hne]
  · simp [hy]

private theorem exampleChannelFamily_acceptProb (b : Bool) :
    exampleChannelFamily.acceptProb [b] = if b then 1 else 0 := by
  set v : Fin 3 → Bool := fun i => if i = 0 ∨ i = 1 then b else false
  have hS (u : Fin 3 → Bool) : (ChannelOpCode.unitary ⟨true, ⟨false, 0, []⟩⟩).applyDM 3
      (pureState (ket u)) = pureState (ket u) := by
    dsimp only [ChannelOpCode.applyDM]
    rw [conj_pureState_ket _ u u (if u 0 then Complex.I else 1) fun _ => by
      simp [Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, PlacedGate.ctrlPhase_matrix_apply]]
    split_ifs <;> simp
  have hM (u : Fin 3 → Bool) :
      (ChannelOpCode.measure 0).applyDM 3 (pureState (ket u)) = pureState (ket u) := by
    simpa only [ChannelOpCode.applyDM, ite_self] using twoKraus_proj_ket (by omega : 0 < 3)
      (projBitMat 3 0 true) u u fun y => by by_cases hy : y = u <;> simp [projBitMat, hy]
  have hR (u : Fin 3 → Bool) : (ChannelOpCode.reset 0).applyDM 3 (pureState (ket u)) =
      pureState (ket (Function.update u 0 false)) := by
    refine (twoKraus_proj_ket (by omega : 0 < 3) _ u (Function.update u 0 false) fun _ => by
      simp only [flipBitMat, projBitMat, Matrix.mul_diagonal, Nat.zero_lt_succ, ↓reduceDIte,
        Matrix.of_apply]
      cases hu : u 0 <;> simp [hu]).trans ?_
    cases hu : u 0 <;> simp [← hu]
  have heval : ChannelOpCode.evalDMOn 3 (exampleChannelFamily.ops 1) [b] = pureState (ket v) := by
    simp only [ChannelOpCode.evalDMOn, exampleChannelFamily, ChannelOpCode.runDM_cons,
      ChannelOpCode.runDM_nil]
    rw [hS, hM, applyDM_condNot_ket (by omega) (by omega) (by omega), hR,
      applyDM_condNot_ket (by omega) (by omega) (by omega)]
    congr 2; funext i; cases b <;> fin_cases i <;> simp [v, inputState]
  change (∑ y ∈ onesAt 3 [0], ChannelOpCode.evalDMOn 3 (exampleChannelFamily.ops 1) [b] y y).re = _
  rw [heval]; cases b <;> simp [pureState_apply, ket_apply, onesAt, v]

/-- Compiling `exampleChannelFamily` via `toCircuitFamily` yields a well-formed real circuit family
over `{H, NOT, CNOT, Toffoli}` on `n + 9` qubits that accepts `[true]` with probability `1`,
rejects `[false]` with probability `0`, and preserves multi-bit marginal measurement probabilities
on all original qubits. -/
private example (n : ℕ) (b : Bool) :
    exampleChannelFamily.toCircuitFamily.width n = n + 9 ∧
    exampleChannelFamily.toCircuitFamily.acceptProb [true] = 1 ∧
    exampleChannelFamily.toCircuitFamily.acceptProb [false] = 0 ∧
    let S : Finset (Fin (exampleChannelFamily.width 1) → Bool) :=
      {fun i => if i.val = 0 ∨ i.val = 1 then b else false}
    Quantum.measureProb
        (Circuit.run (Circuit.ofCodes (exampleChannelFamily.toCircuitFamily.width 1)
          (exampleChannelFamily.toCircuitFamily.gates 1))
          (inputState (exampleChannelFamily.toCircuitFamily.width 1) [b]))
        (Finset.univ.filter fun z =>
          z ∘ Fin.castLE (exampleChannelFamily.width_le_toCircuitFamily 1) ∈ S) =
      exampleChannelFamily.measureProb [b] S :=
  ⟨by simp [UniformChannelCircuitFamily.toCircuitFamily, UniformPhaseCircuitFamily.realify,
      UniformChannelCircuitFamily.toPhaseFamily, exampleChannelFamily,
      DeferredMeasurement.deferAncillas_cons, DeferredMeasurement.deferAncillas_nil,
      DeferredMeasurement.deferOpAncillas],
   by simp [exampleChannelFamily_acceptProb],
   by simp [exampleChannelFamily_acceptProb],
   exampleChannelFamily.measureProb_toCircuitFamily [b] _⟩

end Cslib.Quantum.DeferredMeasurementPolyTimeExample
