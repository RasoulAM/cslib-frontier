/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.CoherentUncompute
public import CslibFrontier.Computability.Circuit.Quantum.MultiBitFromPPT
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleLift
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleStep
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleDGS
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleSweep
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleReduction

import CslibFrontier.Computability.Circuit.Quantum.ProductGaussianStatePrep
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Concrete Witnesses for Quantum-Oracle Regev Wire, Lift, Step, DGS, Sweep, and Reduction

External `module` client verifying concrete boundary behavior, nontrivial mid-circuit channel
preservation at probability `1 / 2`, classical multi-bit `IsPPTOn` recovery, parameterized
input-reading `QuantumLWESolverCircuit` witnesses, positive `quantumDualBDDFromPool` evaluation,
stateless `q`-adic lifting / grid-target witnesses, coherent uncomputation failure mass,
dimension-zero and `n = 1` iterative quantum `DGS` behavior, unknown-width sweeping, and
asymptotic reductions:

* `QuantumOracleWire`: `n = 0`/`m = 0` boundary lengths, `n = 2, q = 5, g = 2` sample packing
  round-trip, signed secret decoding modulo `q`, nontrivial mid-circuit channel event preservation
  at exact probability `1 / 2`, exact classical `IsPPTOn` recovery inside `UniformCircuitFamily`,
  and a parameterized input-reading `QuantumLWESolverCircuit` family across `κ : ℕ`.
* `MultiBitFromPPT`: Hadamard coin-layer measurement uniformity and `ProbComp` semantic bridge.
* `RegevQuantumOracleLift`: concrete `qftGridTargetOfBits` encoding round-trip witness and a
  positive-probability (`≥ 2 / 5`) evaluation witness of
  `quantumDualBDDFromPool_succProb_ge_of_closeTo`.
* `RegevQuantumOracleStep`: nontrivial `uncomputeFailProb = 1 / 2` on the 1-qubit Hadamard circuit,
  exact `bddBallQuantumFailMass = 1 / 2` witness on the singleton zero-dimensional ball, an exact
  `n = 1` non-constant `bddBallQuantumFailMass` witness in `(0, 1)`, and a closed `n = 1`
  `CloseTo ≤ 3 / 10 < 1` witness for `exists_regevQuantumOracleStepCompiledPrimal_of_prep`.
* `RegevQuantumOracleDGS`: concrete `QuantumLWESolverCircuit` + dimension-zero `PMF.pure []`
  boundary contract for `quantumDGSCoordsFromQuantumLWE` and `quantumDGSFromQuantumLWE`, plus a
  closed `n = 1` (`B = !![-2], q = 65537, g = 0, m = 2`) non-vacuity witness with a concrete
  input-reading `QuantumLWESolverCircuit` instantiating both
  `closeTo_quantumDGSCoordsFromQuantumLWE` and `closeTo_quantumDGSFromQuantumLWE` at
  `CloseTo ≤ 9 / 10 < 1`.
* `RegevQuantumOracleSweep` / `RegevQuantumOracleReduction`: `padDim` on-dimension (`n = 0` and
  `n ≥ 1`) and off-dimension fallback witnesses, channel average-probability equivalence, and
  simultaneous non-vacuous instantiation of the asymptotic unitary, channel, and classical-recovery
  `DGS`, `SIVP`, and `GapSVP` reductions.
-/

public section

namespace CslibFrontierTests.Crypto.RegevQuantumOracle

open Cslib Cslib.Crypto Cslib.Crypto.LWE.TorusGrid Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra
open Cslib.Probability Cslib.ProbComp Cslib.Quantum Cslib.Quantum.GateCode Filter
open Cslib.ForMathlib.ZLattice (smoothingParameter_halfPow_le_of_gramSchmidt)
open InnerProductSpace Matrix ProbabilityTheory Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Real _root_.Matrix

/-! ### 1. Fixed-Width Wire Format Boundaries and Round-Trip -/

/-- Boundary lengths at `n = 0, m = 0` and exact fixed-width sample/secret round-trips at
`n = 2, q = 5, g = 2, m = 2` with negative secret coordinates. -/
theorem witness_wire_boundaries_and_roundtrip :
    lweSecretBitLen 0 2 = 0 ∧
    torusLWEInputLen 3 0 2 0 0 = 7 ∧
    decodeSecretFixed 0 2 [] = [] ∧
    lweSecretBitLen 3 5 ≤ torusLWEInputLen 1 3 5 2 0 ∧
    unpackTorusSamplesFixed 2 5 2 2
        (packTorusSamplesFixed 2 5 2 2 [([1, 4], 13), ([3, 0], 19)]) =
      [([1, 4], 13), ([3, 0], 19)] ∧
    ∀ j : Fin 2,
      ((decodeSecretFixed 2 5 (packSecretFixed 2 5 [-3, 7])).getD j.val 0 : ZMod 5) =
        ((([-3, 7] : List ℤ)).getD j.val 0 : ZMod 5) := by
  refine ⟨by decide, by decide, by decide, lweSecretBitLen_le_torusLWEInputLen 1 3 5 2 0,
    unpackTorusSamplesFixed_packTorusSamplesFixed rfl ?_,
    fun j => decodeSecretFixed_packSecretFixed_zmod (by decide : 0 < 5) [-3, 7] j⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

/-! ### 2. Mid-Circuit Channel Family and Nontrivial `1 / 2` Exact Unitary Preservation -/

/-- Concrete 2-qubit+ `UniformChannelCircuitFamily` executing a Hadamard gate, a mid-circuit
projective `.measure`, a classically conditioned `.condGate`, and a `.reset`. -/
def testChannelOracle : UniformChannelCircuitFamily where
  width w := max w 2
  ops _ :=
    [ .unitary ⟨false, ⟨true, 0, []⟩⟩,
      .measure 0,
      .condGate 0 ⟨false, ⟨false, 1, []⟩⟩,
      .reset 0 ]
  computableInPolyTime_width := unary_max' id' (const 2)
  computableInPolyTime_ops := const _
  le_width w := le_max_left w 2
  width_pos w := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right w 2)
  wellFormed w op hop := by
    have hw : 2 ≤ max w 2 := le_max_right w 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · simp only [ChannelOpCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed]
      exact ⟨by omega, trivial⟩
    · simp only [ChannelOpCode.WellFormed]; omega
    · simp only [ChannelOpCode.WellFormed, PhaseGateCode.WellFormed, GateCode.WellFormed,
        PhaseGateCode.qubits, GateCode.qubits]
      exact ⟨by omega, ⟨by decide, by decide, fun i hi => by simp at hi; omega⟩, by decide⟩
    · simp only [ChannelOpCode.WellFormed]; omega

private theorem applyDM_linear {w : ℕ} (op : ChannelOpCode) (a b : ℂ)
    (ρ σ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
    op.applyDM w (a • ρ + b • σ) = a • op.applyDM w ρ + b • op.applyDM w σ := by
  cases op <;>
    simp only [ChannelOpCode.applyDM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_add] <;>
    abel

private theorem conj_pureState_ket {w : ℕ} (K : Matrix (Fin w → Bool) (Fin w → Bool) ℂ)
    (u v : Fin w → Bool) (c : ℂ) (hK : ∀ y, K y u = if y = v then c else 0) :
    K * pureState (ket u) * Kᴴ = (c * star c) • pureState (ket v) := by
  ext y z
  simp [Matrix.mul_apply, pureState_apply, ket_apply, hK]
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

private theorem applyDM_hadamard_measure_zero {w : ℕ} (h0 : 0 < w) (u : Fin w → Bool) :
    (ChannelOpCode.measure 0).applyDM w
        ((ChannelOpCode.unitary ⟨false, ⟨true, 0, []⟩⟩).applyDM w (pureState (ket u))) =
      (1 / 2 : ℂ) • pureState (ket (Function.update u ⟨0, h0⟩ false)) +
      (1 / 2 : ℂ) • pureState (ket (Function.update u ⟨0, h0⟩ true)) := by
  let uF := Function.update u ⟨0, h0⟩ false
  let uT := Function.update u ⟨0, h0⟩ true
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp
    (GateCode.isSome_toPlacedGate?_iff.mpr
      (show (⟨true, 0, []⟩ : GateCode).WellFormed w from ⟨h0, rfl⟩))
  have hU (y : Fin w → Bool) :
      (Circuit.matrix (Circuit.ofPhaseCodes w [⟨false, ⟨true, 0, []⟩⟩]) : Matrix _ _ ℂ) y u =
        if y = uF then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else if y = uT then (if u ⟨0, h0⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    rw [show Circuit.ofPhaseCodes w [⟨false, ⟨true, 0, []⟩⟩] = Circuit.ofCodes w [⟨true, 0, []⟩]
        from rfl, ← Circuit.eval_ket_apply, Circuit.ofCodes, List.filterMap_cons,
      List.filterMap_nil, hpg, Circuit.eval_cons, Circuit.eval_nil,
      GateCode.eval_toPlacedGate_hadamard_ket hpg h0 u]
    have hFT : uF ≠ uT := fun h => by simpa [uF, uT] using congrFun h ⟨0, h0⟩
    simp only [Fintype.sum_bool]
    cases hu0 : u ⟨0, h0⟩
    · by_cases hyF : y = uF
      · subst hyF; simp [uF, uT, hFT]
      · by_cases hyT : y = uT
        · subst hyT; simp [uF, uT, hFT.symm]
        · simp [uF, uT, hyF, hyT]
    · by_cases hyF : y = uF
      · subst hyF; simp [uF, uT, hFT]
      · by_cases hyT : y = uT
        · subst hyT; simp [uF, uT, hFT.symm]
        · simp [uF, uT, hyF, hyT]
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hFT : uF ≠ uT := fun h => by simpa [uF, uT] using congrFun h ⟨0, h0⟩
  have hassoc (P U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
      P * (U * pureState (ket u) * Uᴴ) * Pᴴ = (P * U) * pureState (ket u) * (P * U)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp only [ChannelOpCode.applyDM]
  rw [hassoc, hassoc, conj_pureState_ket _ u uF (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) fun y => by
      simp only [projBitMat, Matrix.diagonal_mul, h0, ↓reduceDIte, hU]
      by_cases hyF : y = uF
      · subst hyF; simp [uF]
      · by_cases hyT : y = uT
        · subst hyT; simp [uT, hyF]
        · simp [hyF, hyT],
    conj_pureState_ket _ u uT ((if u ⟨0, h0⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      fun y => by
        simp only [projBitMat, Matrix.diagonal_mul, h0, ↓reduceDIte, hU]
        by_cases hyT : y = uT
        · subst hyT; simp [uT, hFT.symm]
        · by_cases hyF : y = uF
          · subst hyF; simp [uF, hyT]
          · simp [hyF, hyT]]
  cases u ⟨0, h0⟩ <;> simp [hinv2, uF, uT]

private theorem applyDM_condGate_not_one {w : ℕ} (h0 : 0 < w) (h1 : 1 < w) (x₀ : Fin w → Bool) :
    (ChannelOpCode.condGate 0 ⟨false, ⟨false, 1, []⟩⟩).applyDM w (pureState (ket x₀)) =
      pureState (ket (if x₀ ⟨0, h0⟩ then Function.update x₀ ⟨1, h1⟩ (!(x₀ ⟨1, h1⟩)) else x₀)) := by
  set x₁ := Function.update x₀ ⟨1, h1⟩ (!(x₀ ⟨1, h1⟩))
  have hU (y : Fin w → Bool) :
      (Circuit.matrix (Circuit.ofPhaseCodes w [⟨false, ⟨false, 1, []⟩⟩]) : Matrix _ _ ℂ) y x₀ =
        if y = x₁ then 1 else 0 := by
    rw [show Circuit.ofPhaseCodes w [⟨false, ⟨false, 1, []⟩⟩] = Circuit.ofCodes w [⟨false, 1, []⟩]
        from rfl, ← Circuit.eval_ket_apply, Circuit.eval_ofCodes_ket (fun g hg =>
          List.mem_singleton.mp hg ▸ ⟨rfl, by simpa [GateCode.WellFormed] using h1⟩), ket_apply]
    simp [x₁, GateCode.classicalStep, h1]
  refine twoKraus_proj_ket h0 _ x₀ x₁ fun y => ?_
  simp only [projBitMat, Matrix.diagonal_mul, h0, ↓reduceDIte, hU]
  by_cases hy : y = x₁
  · subst hy; simp [x₁]
  · simp [hy]

private theorem applyDM_reset_zero {w : ℕ} (h0 : 0 < w) (x₀ : Fin w → Bool) :
    (ChannelOpCode.reset 0).applyDM w (pureState (ket x₀)) =
      pureState (ket (Function.update x₀ ⟨0, h0⟩ false)) := by
  refine (twoKraus_proj_ket h0 _ x₀ (Function.update x₀ ⟨0, h0⟩ false) fun _ => by
    simp only [flipBitMat, projBitMat, Matrix.mul_diagonal, h0, ↓reduceDIte, Matrix.of_apply]
    cases hx : x₀ ⟨0, h0⟩ <;> simp).trans ?_
  cases hx : x₀ ⟨0, h0⟩ <;> simp [← hx]

private theorem evalDMOn_testChannelOracle {w : ℕ} (hw : 2 ≤ w) (x : List Bool) :
    let u := inputState w x
    let uF := Function.update u ⟨0, by omega⟩ false
    let vF := Function.update uF ⟨1, by omega⟩ (!(uF ⟨1, by omega⟩))
    ChannelOpCode.evalDMOn w (testChannelOracle.ops x.length) x =
      (1 / 2 : ℂ) • pureState (ket uF) + (1 / 2 : ℂ) • pureState (ket vF) := by
  intro u uF vF
  have h0 : 0 < w := by omega
  have h1 : 1 < w := by omega
  let uT := Function.update u ⟨0, h0⟩ true
  let vT := Function.update uT ⟨1, h1⟩ (!(uT ⟨1, h1⟩))
  have hne01 : (⟨0, h0⟩ : Fin w) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
  have hvT_reset : Function.update vT ⟨0, h0⟩ false = vF := by
    funext i
    by_cases hi0 : i = ⟨0, h0⟩
    · subst hi0; simp [vF, uF, hne01]
    · by_cases hi1 : i = ⟨1, h1⟩
      · subst hi1; simp [vT, vF, uT, uF, hne01.symm]
      · simp [vT, vF, uT, uF, hi0, hi1]
  simp only [ChannelOpCode.evalDMOn, testChannelOracle, ChannelOpCode.runDM_cons,
    ChannelOpCode.runDM_nil]
  rw [applyDM_hadamard_measure_zero h0 u, applyDM_linear, applyDM_condGate_not_one h0 h1 uF,
    applyDM_condGate_not_one h0 h1 uT, applyDM_linear, applyDM_reset_zero h0, applyDM_reset_zero h0]
  simp only [uF, uT, Function.update_self, Bool.false_eq_true, ↓reduceIte, Function.update_idem,
    show Function.update (Function.update u ⟨0, h0⟩ true) ⟨1, h1⟩
        (!(Function.update u ⟨0, h0⟩ true ⟨1, h1⟩)) = vT from rfl, hvT_reset]

/-- Exact nontrivial `1 / 2` agreement between `channelTorusLWESolverProb` and
`testChannelOracle.toCircuitFamily` on qubit `1` (which carries the `.condGate` outcome after
qubit `0` is reset): `n = 2, q = 2`, event `fun raw => raw.getD 1 0 = 1`. -/
theorem witness_channel_exact_unitary_eq :
    channelTorusLWESolverProb testChannelOracle 1 2 2 0 1 [([0, 0], 0)]
        (fun raw => raw.getD 1 0 = 1) = 1 / 2 ∧
    ((quantumTorusLWESolverPMF testChannelOracle.toCircuitFamily 1 2 2 0 1
      [([0, 0], 0)]).toOuterMeasure {raw | raw.getD 1 0 = 1}).toReal = 1 / 2 := by
  have hchan :
      channelTorusLWESolverProb testChannelOracle 1 2 2 0 1 [([0, 0], 0)]
        (fun raw => raw.getD 1 0 = 1) = 1 / 2 := by
    set word := torusLWEInputWord 1 2 2 0 1 [([0, 0], 0)]
    set w := testChannelOracle.width word.length
    have hw : 2 ≤ w := le_max_right _ _
    have h0 : 0 < w := by omega
    have h1 : 1 < w := by omega
    let u := inputState w word
    let uF := Function.update u ⟨0, h0⟩ false
    let vF := Function.update uF ⟨1, h1⟩ (!(uF ⟨1, h1⟩))
    let S : Finset (Fin w → Bool) :=
      Finset.univ.filter fun y => (decodeSecretFixed 2 2 (List.ofFn y)).getD 1 0 = 1
    have hmem (y : Fin w → Bool) : y ∈ S ↔ y ⟨1, h1⟩ = true := by
      have hlen : (List.ofFn y).length = w := List.length_ofFn
      have hget : (decodeSecretFixed 2 2 (List.ofFn y)).getD 1 0 =
          if y ⟨1, h1⟩ then 1 else 0 := by
        simp only [decodeSecretFixed, BitString.unpackFixedWidth, BitString.listRows,
          BitString.listRow, lweModBits, show Nat.clog 2 2 = 1 by decide]
        have hdrop : ((List.ofFn y).drop 1 ++ List.replicate 1 false).take 1 = [y ⟨1, h1⟩] :=
          List.ext_getElem (by simp [hlen]) fun i hi _ => by
            have hi0 : i = 0 := by simp [hlen] at hi; omega
            subst hi0
            simp [List.getElem_append_left, hlen, h1]
        simp only [List.range_succ, List.range_zero, List.nil_append,
          List.map_cons, List.map_nil, List.singleton_append, Nat.zero_mul, Nat.one_mul,
          List.getD_cons_succ, List.getD_cons_zero, hdrop]
        cases y ⟨1, h1⟩ <;> decide
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hget]
      cases y ⟨1, h1⟩ <;> decide
    have hsum : (∑ y ∈ S, ((1 / 2 : ℂ) • pureState (ket uF) +
        (1 / 2 : ℂ) • pureState (ket vF)) y y).re = 1 / 2 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply, ket_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_re, Complex.mul_re]
      have hcase : uF ∈ S ↔ vF ∉ S := by
        rw [hmem, hmem]
        simp [vF]
      by_cases huF : uF ∈ S
      · have hvF : vF ∉ S := hcase.mp huF
        simp [huF, hvF]
      · have hvF : vF ∈ S := not_not.mp (mt hcase.mpr huF)
        simp [huF, hvF]
    change (∑ y ∈ S, ChannelOpCode.evalDMOn w (testChannelOracle.ops word.length) word y y).re = _
    rw [evalDMOn_testChannelOracle hw word]
    exact hsum
  exact ⟨hchan,
    (quantumTorusLWESolverPMF_toCircuitFamily_eq testChannelOracle 1 2 2 0 1 [([0, 0], 0)]
      (fun raw => raw.getD 1 0 = 1)).trans hchan⟩

/-! ### 3. Classical Multi-Bit `IsPPTOn` Recovery and Parameterized Input-Reading Oracle -/

/-- Simple randomized classical LWE solver returning `[1]` or `[0]` with probability `1 / 2`. -/
@[expose] noncomputable def coinFlipLWESolver (_ : ℕ) (_ : List (List ℕ × ℕ)) : ProbComp (List ℤ) :=
  (fun b => [if b then (1 : ℤ) else 0]) <$> ProbComp.uniform Bool

private theorem isPPTOn_coinFlipLWESolver :
    IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun x => coinFlipLWESolver x.1 x.2) :=
  (isPPTOn_uniform_bool (encProd encUnary encLWESamples)).map
    (ComputableInPolyTime.of_finite (fun b : Bool => [if b then (1 : ℤ) else 0]))

/-- Exact multi-bit classical `IsPPTOn` recovery witness inside `UniformCircuitFamily`. -/
theorem witness_classical_isPPTOn_recovery :
    ∃ F : UniformCircuitFamily, ∀ s : Fin 1 → ZMod 2,
      (quantumTorusLWESolverPMF F 1 1 2 0 1 [([1], 0)]).map
          (fun raw => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j)) =
        (ProbComp.eval (coinFlipLWESolver 1 [([1], 0)])).map
          (fun raw => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j)) := by
  obtain ⟨F, hF⟩ := exists_quantumTorusLWESolver_of_isPPTOn (const 1) (const 2) (const 0)
    (const 1) isPPTOn_coinFlipLWESolver
  refine ⟨F, fun s => hF 1 [([1], 0)] (by decide) rfl ?_ s⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  decide

/-- Concrete parameterized `QuantumLWESolverCircuit` witness (`n κ = κ + 1`, `q κ = 2 * κ + 3`,
`g κ = 1`, `m κ = 1`) constructed via `exists_quantumLWESolverCircuit_of_uniformCircuitFamily` that
is certified in `IsHybridQPTOn` and genuinely reads its sample input across every parameter `κ`,
distinguishing all-zero and all-one sample inputs at every `κ`. -/
theorem witness_quantumLWESolverCircuit_reads_input :
    ∃ O : QuantumLWESolverCircuit encUnary (fun κ => κ + 1) (fun κ => 2 * κ + 3)
      (fun _ => 1) (fun _ => 1),
      IsHybridQPTOn (encProd encUnary encLWESamples) (encList encIntBin)
        (fun p => O.evalPMF p.1 p.2) ∧
      (∀ (κ : ℕ) (s : Fin (κ + 1) → ZMod (2 * κ + 3)),
        (O.evalPMF κ [(List.ofFn fun j => (s j).val, 0)]).map
            (fun raw => decide (∀ j : Fin (κ + 1),
              (raw.getD j.val 0 : ZMod (2 * κ + 3)) = s j)) =
          PMF.pure true) ∧
      ∀ κ : ℕ,
        O.evalPMF κ [(List.replicate (κ + 1) 0, 0)] ≠
          O.evalPMF κ [(List.replicate (κ + 1) 1, 0)] := by
  let W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ samples =>
    pure ((samples.getD 0 ([], 0)).1.map Nat.cast)
  have hW_pt : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × ℕ) => (p.2.getD 0 ([], 0)).1.map (Nat.cast : ℕ → ℤ))
      (encProd encUnary encLWESamples) (encList encIntBin) := by
    have _ := intBin_natCast
    realize_ppt [encLWESamples, encLWESample]
  have hn : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  have hq : ComputableInPolyTime (fun κ : ℕ => 2 * κ + 3) encUnary encNat :=
    unary_to_binary.comp (by realize_ppt)
  obtain ⟨F, hF⟩ := exists_quantumTorusLWESolver_of_isPPTOn (W := W) hn hq (const 1) (const 1)
    (show IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2) from
      hW_pt.isPPTOn)
  obtain ⟨O, -, hO⟩ := exists_quantumLWESolverCircuit_of_uniformCircuitFamily
    (κ := fun κ => κ) (n := fun κ => κ + 1) (q := fun κ => 2 * κ + 3) (g := fun _ => 1)
    (gOut := fun _ => 1) (m := fun _ => 1) (sampleMap := fun _ xs => xs)
    id' hn hq (const 1) (const 1) (const 1) (snd encUnary encLWESamples) F
  have hrec : ∀ (κ : ℕ) (s : Fin (κ + 1) → ZMod (2 * κ + 3)),
      (O.evalPMF κ [(List.ofFn fun j => (s j).val, 0)]).map
          (fun raw => decide (∀ j : Fin (κ + 1),
            (raw.getD j.val 0 : ZMod (2 * κ + 3)) = s j)) =
        PMF.pure true := fun κ s => by
    have hb : ∀ p ∈ [(List.ofFn fun j : Fin (κ + 1) => (s j).val, 0)],
        p.1.length = κ + 1 ∧ (∀ x ∈ p.1, x < 2 * κ + 3) ∧ p.2 < (2 * κ + 3) * 2 ^ 1 := by
      intro p hp
      rw [List.mem_singleton.mp hp]
      refine ⟨List.length_ofFn, fun x hx => ?_, by omega⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ZMod.val_lt _
    rw [hO κ _ rfl hb, hF κ _ (by omega) rfl hb s]
    simp only [W, ProbComp.eval_pure, PMF.pure_map, List.getD_cons_zero]
    congr 1
    refine decide_eq_true fun j => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_map, List.getElem_ofFn]
    simp
  refine ⟨O, O.isHybridQPTOn_evalPMF hn hq (const 1) (const 1), hrec, fun κ heq => ?_⟩
  have : Fact (1 < 2 * κ + 3) := ⟨by omega⟩
  have hrep0 : (List.ofFn fun _ : Fin (κ + 1) => ((0 : ZMod (2 * κ + 3))).val) =
      List.replicate (κ + 1) 0 := by
    simp [ZMod.val_zero, List.replicate_succ]
  have hrep1 : (List.ofFn fun _ : Fin (κ + 1) => ((1 : ZMod (2 * κ + 3))).val) =
      List.replicate (κ + 1) 1 := by
    simp [ZMod.val_one, List.replicate_succ]
  have h0 := hrec κ (fun _ => (0 : ZMod (2 * κ + 3)))
  have h1 := hrec κ (fun _ => (1 : ZMod (2 * κ + 3)))
  rw [hrep0, heq] at h0
  rw [hrep1] at h1
  let P0 (raw : List ℤ) : Bool :=
    decide (∀ j : Fin (κ + 1), (raw.getD j.val 0 : ZMod (2 * κ + 3)) = 0)
  let P1 (raw : List ℤ) : Bool :=
    decide (∀ j : Fin (κ + 1), (raw.getD j.val 0 : ZMod (2 * κ + 3)) = 1)
  have hmem0 : true ∈ ((O.evalPMF κ [(List.replicate (κ + 1) 1, 0)]).map P0).support := by
    rw [h0]; simp
  obtain ⟨raw, hraw, hraw0⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem0
  have hraw1 : P1 raw = true := by
    have : P1 raw ∈ ((O.evalPMF κ [(List.replicate (κ + 1) 1, 0)]).map P1).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨raw, hraw, rfl⟩
    rw [h1] at this
    exact (PMF.mem_support_pure_iff _ _).mp this
  have h01 : (0 : ZMod (2 * κ + 3)) = 1 :=
    ((of_decide_eq_true hraw0) ⟨0, Nat.succ_pos κ⟩).symm.trans
      ((of_decide_eq_true hraw1) ⟨0, Nat.succ_pos κ⟩)
  have hval := congrArg ZMod.val h01
  rw [ZMod.val_zero, ZMod.val_one] at hval
  exact Nat.zero_ne_one hval

/-! ### 4. Positive Evaluation Witness of `quantumDualBDDFromPool_succProb_ge_of_closeTo` -/

private theorem witness_coinFlip_oracle :
    ∃ O : QuantumLWESolverCircuit encUnary (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1),
      ∀ (s : Fin 1 → ZMod 2) (β : ℝ),
        β ∈ Set.Icc (√((1 / 256 : ℚ) : ℝ) / √2) √((1 / 256 : ℚ) : ℝ) →
        1 - (1 / 2 : ℝ) ≤ (((PMF.pi fun _ : Fin 1 =>
          torusGridLWESample 2 0 s (torusGridGaussian 2 0 β)).bind fun X =>
          O.evalPMF 0 (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
          {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j}).toReal := by
  obtain ⟨F, hF⟩ := exists_quantumTorusLWESolver_of_isPPTOn (const 1) (const 2) (const 0)
    (const 1) isPPTOn_coinFlipLWESolver
  obtain ⟨O, -, hO_eq⟩ := exists_quantumLWESolverCircuit_of_uniformCircuitFamily
    (κ := fun κ => κ) (n := fun _ => 1) (q := fun _ => 2) (g := fun _ => 0) (gOut := fun _ => 0)
    (m := fun _ => 1) (sampleMap := fun _ xs => xs)
    id' (const 1) (const 2) (const 0) (const 0) (const 1) (snd encUnary encLWESamples) F
  refine ⟨O, fun s β _ => ?_⟩
  have hpt (X : Fin 1 → (Fin 1 → ZMod 2) × ZMod (2 * 2 ^ 0)) :
      ((O.evalPMF 0 (List.ofFn fun i => torusGridSampleToList (X i))).map
        fun raw => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j)) =
        PMF.uniformOfFintype Bool := by
    have hb : ∀ p ∈ List.ofFn fun i => torusGridSampleToList (X i),
        p.1.length = 1 ∧ (∀ x ∈ p.1, x < 2) ∧ p.2 < 2 * 2 ^ 0 := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      refine ⟨by simp [torusGridSampleToList], fun x hx => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact ZMod.val_lt _
      · simp only [torusGridSampleToList]
        exact ZMod.val_lt _
    rw [hO_eq 0 _ List.length_ofFn hb, hF 0 _ (by decide) List.length_ofFn hb s]
    simp only [coinFlipLWESolver, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have h2 : s 0 = 0 ∨ s 0 = 1 := by
      generalize s 0 = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h2 with h2 | h2 <;> cases b <;>
      simp [h2, PMF.uniformOfFintype_apply, Fintype.card_bool]
  have hmap :
      ((PMF.pi fun _ : Fin 1 => torusGridLWESample 2 0 s (torusGridGaussian 2 0 β)).bind fun X =>
        O.evalPMF 0 (List.ofFn fun i => torusGridSampleToList (X i))).map
        (fun raw => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j)) =
      PMF.uniformOfFintype Bool := by
    rw [PMF.map_bind]
    exact (congrArg _ (funext hpt)).trans (PMF.bind_const _ _)
  have hset : ((fun raw : List ℤ => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j)) ⁻¹'
      {true}) = {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j} := by
    ext raw; simp
  have hprob :
      (((PMF.pi fun _ : Fin 1 => torusGridLWESample 2 0 s (torusGridGaussian 2 0 β)).bind fun X =>
        O.evalPMF 0 (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
        {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s j}).toReal = 1 / 2 := by
    rw [← hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  linarith

/-- Concrete positive (`≥ 2 / 5`) evaluation witness of
`quantumDualBDDFromPool_succProb_ge_of_closeTo` on `B = !![-2]` (`det = -2`), `q = 2, g = 0,
m = 1, alphaSq = 1 / 256, noiseBits = 10, r = 24`, backed by a compiled `QuantumLWESolverCircuit`
(built from `coinFlipLWESolver`), together with Hadamard coin-layer uniformity and
`qftGridTargetOfBits` encoding agreement. -/
theorem witness_quantumDualBDDFromPool_positive :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    have hB : B.det ≠ 0 := by decide
    let dgsDist : PMF (List ℤ) := (discreteGaussian (intLattice B) 24 (by norm_num) 0).map
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
    (∃ O : QuantumLWESolverCircuit encUnary (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1),
      (2 / 5 : ℝ) ≤
        ((((PMF.iid dgsDist 1).map List.ofFn).bind fun pool =>
          quantumDualBDDFromPool O 0 (1 / 256) 10 pool
            ⟨0, RowTable.ofMatrix B, [-(599 / 400)], 1 / 160000⟩).toOuterMeasure
          {[3]}).toReal) ∧
    Circuit.measure (Circuit.ofCodes 1 (hadamardCodes 0 1 ++ [])) (fun _ => false) =
      (PMF.uniformOfFintype (Fin 1 → Bool)).map
        (fun r => classicalRun [] (glue (blockEmb 0 (le_refl (0 + 1))) r (fun _ => false))) ∧
    qftGridTargetOfBits 2 3 (4 : ℤ) (encodeVecModPow2 (![(1 : ZMod (2 ^ 3)), 6])) =
      qftGridTargetList 4 (2 ^ 3) (![(1 : ZMod (2 ^ 3)), 6]) := by
  intro B hB dgsDist
  refine ⟨?_,
    measure_run_hadamard_append_classical (le_refl (0 + 1)) (fun _ h => (List.not_mem_nil h).elim)
      (fun _ => false) (fun _ => rfl),
    qftGridTargetOfBits_encodeVec _⟩
  obtain ⟨O, hO_succ⟩ := witness_coinFlip_oracle
  have hsq2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h256 : √((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
    rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : √2 * ((2 : ℕ) : ℝ) * smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 12) ≤ 24 := by
    have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    have hfac : (0 : ℝ) < √2 * 2 := by positivity
    have hsm := smoothingParameter_halfPow_le_of_gramSchmidt
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB) (L := intLattice B) rfl 12
      (s := 24 / (√2 * 2)) (div_nonneg (by norm_num) hfac.le) fun j => by
        rw [le_div_iff₀ hfac]
        have hgs : ‖gramSchmidt ℝ (intCol B) j‖ ≤ 2 :=
          (norm_gramSchmidt_le ℝ (intCol B) j).trans (by
            rw [Fin.eq_zero j, EuclideanSpace.norm_eq]; simp [B, intCol])
        have h16 : √((12 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ) ≤ 4 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [show Nat.clog 2 2 = 1 by decide]⟩
        have hprod : √((12 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ) *
            ‖gramSchmidt ℝ (intCol B) j‖ ≤ 8 := by
          nlinarith [Real.sqrt_nonneg ((12 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ),
            norm_nonneg (gramSchmidt ℝ (intCol B) j)]
        nlinarith [Real.sqrt_nonneg 2, hsq2, hprod]
    have h := (le_div_iff₀ hfac).mp hsm
    cast_linarith
  have hK : dualLiftRounds (RowTable.ofMatrix B) (1 / 160000) = 1 := by
    rw [dualLiftRounds, show intTableFrobSq (RowTable.ofMatrix B) = 4 by decide]
    norm_num
  have hnorm : ‖WithLp.toLp 2 (fun i : Fin 1 => ((![-(599 / 400)] : Fin 1 → ℚ) i : ℝ)) -
      dualLatticeVec B ![3]‖ ≤ 1 / 400 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_one, PiLp.sub_apply, dualLatticeVec, B, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, matR, Matrix.map_apply, Matrix.inv_def,
      Matrix.adjugate_fin_one, Matrix.det_fin_one]
    norm_num
  have hdist : ‖WithLp.toLp 2 (fun i : Fin 1 => ((![-(599 / 400)] : Fin 1 → ℚ) i : ℝ)) -
      dualLatticeVec B ![3]‖ ≤ √((1 / 256 : ℚ) : ℝ) * ((2 : ℕ) : ℝ) / (√2 * 24) :=
    hnorm.trans (by rw [h256, le_div_iff₀ (by positivity)]; cast_linarith)
  refine ⟨O, ?_⟩
  have hpool : CloseTo ((PMF.iid dgsDist 1).map List.ofFn)
      ((PMF.iid dgsDist (bddPoolSize 1 (RowTable.ofMatrix B) (1 / 160000))).map List.ofFn)
      (ENNReal.ofReal 0) := by
    rw [bddPoolSize, hK, mul_one, ENNReal.ofReal_zero]
    exact CloseTo.refl _
  have hbdd := quantumDualBDDFromPool_succProb_ge_of_closeTo (noiseBits := 10) (secParam := 0)
    O 0 le_rfl B hB ![-(599 / 400)] ![3] (1 / 160000) (1 / 256) (by norm_num) (by norm_num)
    (by positivity) le_rfl hη hdist
    ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by norm_num)) _ hpool hO_succ
  dsimp only at hbdd
  rw [hK] at hbdd
  exact le_trans (by norm_num) hbdd

/-! ### 5. Coherent Uncomputation Failure Mass and Iterative Quantum `DGS` Witnesses -/

/-- Exact nontrivial `uncomputeFailProb = 1 / 2` on the 1-qubit Hadamard circuit and matching
`bddBallQuantumFailMass = 1 / 2` on the singleton zero-dimensional truncation ball. -/
theorem witness_step_failProb_and_mass :
    let fp : ℝ := uncomputeFailProb 1 1 0 le_rfl [⟨true, 0, []⟩] [] (fun _ => false)
    fp = 1 / 2 ∧ bddBallQuantumFailMass (n := 0) 1 1 1 0 0 (fun _ _ => fp) = 1 / 2 := by
  have hfp : uncomputeFailProb 1 1 0 le_rfl [⟨true, 0, []⟩] [] (fun _ => false) = 1 / 2 := by
    unfold uncomputeFailProb measureProb
    let g : PlacedGate 1 := ⟨1, Gate.hadamard, ⟨![0], fun _ _ _ => Subsingleton.elim _ _⟩⟩
    have hg : GateCode.toPlacedGate? 1 ⟨true, 0, []⟩ = some g := by simp [GateCode.toPlacedGate?, g]
    have hrun : (Circuit.ofCodes 1 [⟨true, 0, []⟩]).run (inputState 1 []) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ : Fin 1 => false) +
          ket (fun _ : Fin 1 => true))) := by
      rw [Circuit.run, Circuit.ofCodes, List.filterMap_cons, hg, List.filterMap_nil,
        Circuit.eval_cons, Circuit.eval_nil,
        GateCode.eval_toPlacedGate_hadamard_ket hg Nat.zero_lt_one, Fintype.sum_bool]
      have h0 : inputState 1 [] = fun _ : Fin 1 => false := by funext i; simp [inputState]
      have hf0 : Function.update (fun _ : Fin 1 => false) ⟨0, Nat.zero_lt_one⟩ false =
          fun _ : Fin 1 => false := by funext i; fin_cases i; simp
      have hf1 : Function.update (fun _ : Fin 1 => false) ⟨0, Nat.zero_lt_one⟩ true =
          fun _ : Fin 1 => true := by funext i; fin_cases i; simp
      rw [h0, hf0, hf1]
      simp [smul_add, add_comm]
    rw [hrun]
    have hfilt : (Finset.univ.filter fun z : Fin 1 → Bool =>
        z ∘ blockEmb 0 (le_refl (0 + 1)) ≠ fun _ => false) = {fun _ : Fin 1 => true} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ne_eq]
      constructor
      · intro hne
        funext i; fin_cases i
        by_contra h
        apply hne
        funext j; fin_cases j
        simpa [blockEmb] using Bool.eq_false_iff.mpr h
      · rintro rfl h
        have := congrFun h ⟨0, Nat.zero_lt_one⟩
        simp [blockEmb] at this
    rw [hfilt, Finset.sum_singleton]
    have hket : (ket (fun _ : Fin 1 => false)).ofLp (fun _ : Fin 1 => true) = 0 := by
      simp [ket_apply, show (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) by
        intro h; exact Bool.noConfusion (congrFun h ⟨0, Nat.zero_lt_one⟩)]
    have hket1 : (ket (fun _ : Fin 1 => true)).ofLp (fun _ : Fin 1 => true) = 1 := by
      simp [ket_apply]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, hket, hket1,
      zero_add, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two, one_div]
  refine ⟨hfp, ?_⟩
  rw [hfp]
  dsimp only [bddBallQuantumFailMass]
  rw [tsum_eq_single (0, 0) fun _ h => (h (Subsingleton.elim _ _)).elim,
    tsum_eq_single (0, 0) fun _ h => (h (Subsingleton.elim _ _)).elim]
  have h0 : SIS.MR07.toVecℤ (0 : Fin 0 → ℤ) = 0 := PiLp.ext fun i => Fin.elim0 i
  dsimp only
  rw [h0]
  simp [ProbabilityTheory.gaussianWeight]

/-- Concrete zero-dimensional `QuantumDGSInput` and trivial `QuantumLWESolverCircuit` witnessing
the dimension-zero `PMF.pure []` boundary contract of `RegevQuantumOracleDGS`. -/
@[expose] def testDimZeroDGSInput : QuantumDGSInput :=
  ⟨1, ⟨0, 0, []⟩, 1, 2, 1, 1 / 4, 4, 4, 4⟩

/-- Trivial 1-qubit `QuantumLWESolverCircuit` for the zero-dimensional witness input. -/
def testDimZeroOracle :
    QuantumLWESolverCircuit encUnary (fun _ => testDimZeroDGSInput.basisB.numRows)
      (fun _ => testDimZeroDGSInput.modulus) (fun _ => 0)
      (fun _ => testDimZeroDGSInput.sampleCount) where
  coinLen _ := 0
  width _ := 1
  outOff _ := 0
  gates _ := []
  hcoinLen := const 0
  hwidth := const 1
  houtOff := const 0
  hgates := const []
  hin_le _ _ := by decide
  hout_le _ _ := by decide
  hwellFormed _ _ h := (List.not_mem_nil h).elim

/-- Dimension-zero boundary witness exercising `quantumDGSFromQuantumLWE_of_numRows_eq_zero` and
`isHybridQPTOn_quantumDGSFromQuantumLWE`. -/
theorem witness_dgs_dim_zero :
    quantumDGSCoordsFromQuantumLWE (const testDimZeroDGSInput) (const 0) testDimZeroOracle 0 =
        PMF.pure [] ∧
      quantumDGSFromQuantumLWE (const testDimZeroDGSInput) (const 0) testDimZeroOracle 0 =
        PMF.pure [] ∧
      IsHybridQPTOn encUnary (encList encIntBin)
        (quantumDGSFromQuantumLWE (const testDimZeroDGSInput) (const 0) testDimZeroOracle) :=
  let h := quantumDGSFromQuantumLWE_of_numRows_eq_zero (const testDimZeroDGSInput) (const 0)
    testDimZeroOracle (a := 0) rfl
  ⟨h.1, h.2, isHybridQPTOn_quantumDGSFromQuantumLWE (const testDimZeroDGSInput) (const 0)
    testDimZeroOracle⟩

/-! ### 6. Positive-Dimension (`n = 1`) Non-Vacuity Witnesses (`CloseTo < 1`) -/

private theorem norm_toVecZ_fin1 (v : Fin 1 → ℤ) : ‖SIS.MR07.toVecℤ v‖ = |(v 0 : ℝ)| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private theorem mem_unitBall_fin1_iff (v : Fin 1 → ℤ) :
    ‖SIS.MR07.toVecℤ v‖ ≤ (1 : ℝ) ↔ v ∈ ({![(-1 : ℤ)], ![0], ![1]} : Finset (Fin 1 → ℤ)) := by
  rw [norm_toVecZ_fin1]
  constructor
  · intro h
    have hle : -(1 : ℤ) ≤ v 0 ∧ v 0 ≤ 1 := by
      have ⟨h1, h2⟩ := abs_le.mp h
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hv : v = ![v 0] := funext fun i => by
      rw [Fin.eq_zero i]
      rfl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [hv]
    rcases (by omega : v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1) with h0 | h0 | h0 <;> simp [h0]
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> norm_num

private theorem sq_gaussianWeight_fin1 (x : ℤ) :
    (gaussianWeight 1 (SIS.MR07.toVecℤ ![x])) ^ 2 = Real.exp (-2 * π * (x : ℝ) ^ 2) := by
  simp only [gaussianWeight, norm_toVecZ_fin1, Matrix.cons_val_zero, sq_abs, one_pow, div_one,
    ← Real.exp_natCast_mul]
  congr 1
  norm_num
  ring

private theorem tsum_unitBall_fin1 (g : (Fin 1 → ℤ) × (Fin 1 → ℤ) → ℝ) :
    let U : Finset (Fin 1 → ℤ) := {![(-1 : ℤ)], ![0], ![1]}
    (∑' p : (Fin 1 → ℤ) × (Fin 1 → ℤ),
      (if ‖SIS.MR07.toVecℤ p.1‖ ≤ 1 ∧ ‖SIS.MR07.toVecℤ p.2‖ ≤ ((1 : ℕ) : ℝ) * 1 then
        (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
          gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2
      else 0) * g p) =
      ∑ p ∈ U ×ˢ U, (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
        gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2 * g p := by
  intro U
  rw [tsum_eq_sum (s := U ×ˢ U) fun p hp => by
    have hnot : ¬ (‖SIS.MR07.toVecℤ p.1‖ ≤ 1 ∧ ‖SIS.MR07.toVecℤ p.2‖ ≤ ((1 : ℕ) : ℝ) * 1) := by
      simpa only [U, Nat.cast_one, mul_one, mem_unitBall_fin1_iff, Finset.mem_product] using hp
    rw [ite_eq_right hnot, zero_mul]]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem : ‖SIS.MR07.toVecℤ p.1‖ ≤ 1 ∧ ‖SIS.MR07.toVecℤ p.2‖ ≤ ((1 : ℕ) : ℝ) * 1 := by
    simpa only [U, Nat.cast_one, mul_one, mem_unitBall_fin1_iff, Finset.mem_product] using hp
  rw [ite_eq_left hmem]

/-- Non-constant `n = 1` (`M = 1, Ru = 1, d = 1`) exact evaluation of `bddBallQuantumFailMass`
where `failProb u z` depends genuinely on both `u` and `z`, yielding an exact closed form strictly
inside `(0, 1)`. -/
private theorem witness_bddBallQuantumFailMass_dim_one_nonconst :
    let fp : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ := fun u z => if u 0 = 0 ∧ z 0 = 0 then 0 else 1
    fp ![0] ![0] = 0 ∧ fp ![1] ![0] = 1 ∧ fp ![0] ![1] = 1 ∧
    bddBallQuantumFailMass (n := 1) 1 1 1 1 1 fp =
      ((1 + 2 * Real.exp (-2 * π)) ^ 2 - 1) / (1 + 2 * Real.exp (-2 * π)) ^ 2 ∧
    0 < bddBallQuantumFailMass (n := 1) 1 1 1 1 1 fp ∧
    bddBallQuantumFailMass (n := 1) 1 1 1 1 1 fp < 1 := by
  intro fp
  let U : Finset (Fin 1 → ℤ) := {![(-1 : ℤ)], ![0], ![1]}
  have hsumU : ∑ u ∈ U, (gaussianWeight 1 (SIS.MR07.toVecℤ u)) ^ 2 =
      1 + 2 * Real.exp (-2 * π) := by
    have hne1 : (![(-1 : ℤ)] : Fin 1 → ℤ) ∉ ({![0], ![1]} : Finset (Fin 1 → ℤ)) := by
      simp [funext_iff]
    have hne2 : (![(0 : ℤ)] : Fin 1 → ℤ) ∉ ({![1]} : Finset (Fin 1 → ℤ)) := by
      simp [funext_iff]
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
      sq_gaussianWeight_fin1 (-1), sq_gaussianWeight_fin1 0, sq_gaussianWeight_fin1 1]
    norm_num
    ring
  have hden : (∑ p ∈ U ×ˢ U, (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
      gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2) =
      (1 + 2 * Real.exp (-2 * π)) ^ 2 := by
    simp only [Nat.cast_one, mul_one, mul_pow, Finset.sum_product, ← Finset.mul_sum,
      ← Finset.sum_mul, hsumU]
    ring
  have hnum : (∑ p ∈ U ×ˢ U, (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
      gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2 * fp p.1 p.2) =
      (1 + 2 * Real.exp (-2 * π)) ^ 2 - 1 := by
    have h0mem : ((![(0 : ℤ)], ![0]) : (Fin 1 → ℤ) × (Fin 1 → ℤ)) ∈ U ×ˢ U := by simp [U]
    have hsplit := Finset.add_sum_erase (s := U ×ˢ U)
      (f := fun p => (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
        gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2) h0mem
    have h0val : (gaussianWeight 1 (SIS.MR07.toVecℤ ![0]) *
        gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ ![0])) ^ 2 = 1 := by
      simp [Nat.cast_one, mul_pow, sq_gaussianWeight_fin1 0]
    have herase : (∑ p ∈ U ×ˢ U, (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
        gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2 * fp p.1 p.2) =
        ∑ p ∈ (U ×ˢ U).erase (![0], ![0]), (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
          gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ h0mem, show fp ![0] ![0] = 0 by simp [fp], mul_zero, zero_add]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : ¬ (p.1 0 = 0 ∧ p.2 0 = 0) := fun ⟨h1, h2⟩ =>
        (Finset.mem_erase.mp hp).1 (Prod.ext
          (funext fun i => by
            rw [Fin.eq_zero i]
            exact h1)
          (funext fun i => by
            rw [Fin.eq_zero i]
            exact h2))
      simp [fp, hne]
    linarith [hden, hsplit, h0val, herase]
  have heval : bddBallQuantumFailMass (n := 1) 1 1 1 1 1 fp =
      ((1 + 2 * Real.exp (-2 * π)) ^ 2 - 1) / (1 + 2 * Real.exp (-2 * π)) ^ 2 := by
    unfold bddBallQuantumFailMass
    dsimp only
    rw [tsum_unitBall_fin1 (fun p => fp p.1 p.2),
      show (∑' p : (Fin 1 → ℤ) × (Fin 1 → ℤ),
          if ‖SIS.MR07.toVecℤ p.1‖ ≤ 1 ∧ ‖SIS.MR07.toVecℤ p.2‖ ≤ ((1 : ℕ) : ℝ) * 1 then
            (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
              gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2
          else 0) =
        ∑ p ∈ U ×ˢ U, (gaussianWeight 1 (SIS.MR07.toVecℤ p.1) *
          gaussianWeight (((1 : ℕ) : ℝ) * 1) (SIS.MR07.toVecℤ p.2)) ^ 2 by
        simpa only [mul_one] using tsum_unitBall_fin1 (fun _ => 1),
      hnum, hden]
  have hepos : 0 < Real.exp (-2 * π) := Real.exp_pos _
  refine ⟨by simp [fp], by simp [fp], by simp [fp], heval, ?_, ?_⟩
  · rw [heval]
    exact div_pos (by nlinarith) (by positivity)
  · rw [heval, div_lt_one (by positivity)]
    linarith

private theorem minimum_scaledDual_negTwo :
    (1 : ℝ) ≤
      ZLattice.minimum (intLattice (scaledDualBasis (!![-2] : Matrix (Fin 1) (Fin 1) ℤ))) := by
  let B₀ : Matrix (Fin 1) (Fin 1) ℤ := scaledDualBasis !![(-2 : ℤ)]
  have hB₀ : B₀ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B₀, scaledDualBasis]
  have hne : intLattice B₀ ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨SIS.MR07.toVecℤ ![1],
      (mem_intLattice_iff B₀ _).mpr ⟨![1], by simp [hB₀]⟩, fun h => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
        simp at this⟩
  refine (ZLattice.le_minimum_iff hne).mpr fun v hv hv0 => ?_
  obtain ⟨c, rfl⟩ := (mem_intLattice_iff B₀ v).mp hv
  rw [hB₀, Matrix.one_mulVec] at hv0 ⊢
  rw [norm_toVecZ_fin1]
  have hc0 : c 0 ≠ 0 := fun hc => hv0 (PiLp.ext fun i => by
    rw [Fin.eq_zero i]
    simp [hc])
  exact_mod_cast Int.one_le_abs hc0

private theorem uncomputeFailProb_reversibleXor_zero {m ℓ wU : ℕ} (hout : m + ℓ ≤ wU)
    {gs : List GateCode} {F : List Bool → List Bool}
    (hsem : ∀ (x : BitString m) (y : BitString ℓ),
      (Circuit.ofCodes wU gs).eval (ket (inputState wU (List.ofFn x ++ List.ofFn y))) =
        ket (inputState wU (List.ofFn x ++ List.ofFn (y + BitString.ofList ℓ (F (List.ofFn x))))))
    {y : List Bool} (hy : y.length = m) :
    uncomputeFailProb wU ℓ m hout gs y (BitString.ofList ℓ (F y)) = 0 := by
  let x : BitString m := BitString.ofList m y
  have hx : List.ofFn x = y := BitString.ofFn_ofList hy
  have hin : inputState wU y = inputState wU (List.ofFn x ++ List.ofFn (0 : BitString ℓ)) := by
    rw [hx, show List.ofFn (0 : BitString ℓ) = List.replicate ℓ false from List.ofFn_const _ false,
      inputState_append_replicate_false]
  let z₀ : BitString wU :=
    inputState wU (List.ofFn x ++ List.ofFn (BitString.ofList ℓ (F y)))
  have hrun : (Circuit.ofCodes wU gs).run (inputState wU y) = ket z₀ := by
    rw [Circuit.run, hin, hsem x 0]
    simp [z₀, hx]
  have hz₀ : z₀ ∘ blockEmb m hout = BitString.ofList ℓ (F y) := by
    funext j
    change inputState wU (List.ofFn x ++ List.ofFn (BitString.ofList ℓ (F y)))
      ⟨j.val + m, by omega⟩ = BitString.ofList ℓ (F y) j
    simp only [inputState, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp : (List.ofFn x).length ≤ j.val + m),
      List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some]
  unfold uncomputeFailProb measureProb
  rw [hrun]
  refine Finset.sum_eq_zero fun z hz => ?_
  have hne : z ≠ z₀ := fun heq => (Finset.mem_filter.mp hz).2 (heq ▸ hz₀)
  simp [ket_apply, hne]

private theorem exp_neg_four_le : Real.exp (-4 : ℝ) ≤ 1 / 53 := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by norm_num) ?_
  have h4 := pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by
    linarith [Real.exp_one_gt_d9]) 4
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h4
  linarith

private theorem witness_step_failProb_zero_on_ball {wU : ℕ} {gU : List GateCode}
    (sInp : RegevStepInput)
    (hbasis : sInp.basisB = RowTable.ofMatrix (!![-2] : Matrix (Fin 1) (Fin 1) ℤ))
    (hd_le : (2 / 5 : ℝ) ≤
      |((!![-2] : Matrix (Fin 1) (Fin 1) ℤ).det : ℝ)| * √(sInp.dualDistSq : ℝ))
    (hout : 1 * (regevStepParams sInp).bitWidth + (1 + 1) * (regevStepParams sInp).bitWidth ≤ wU)
    (hUket : ∀ (x : BitString (1 * (regevStepParams sInp).bitWidth))
        (y : BitString ((1 + 1) * (regevStepParams sInp).bitWidth)),
      (Circuit.ofCodes wU gU).eval (ket (inputState wU (List.ofFn x ++ List.ofFn y))) =
        ket (inputState wU (List.ofFn x ++ List.ofFn (y +
          BitString.ofList ((1 + 1) * (regevStepParams sInp).bitWidth)
            (bddUncomputeBits
              ⟨(regevStepParams sInp).bitWidth, ((regevStepParams sInp).gridScale : ℤ),
                scaledDualIntTable (RowTable.ofMatrix (!![-2] : Matrix (Fin 1) (Fin 1) ℤ))⟩
              (fun t => [round (t.getD 0 0)]) (List.ofFn x))))))
    (u z : Fin 1 → ℤ) (hu : ‖SIS.MR07.toVecℤ u‖ ≤ ((regevStepParams sInp).uRadius : ℝ))
    (hz : ‖SIS.MR07.toVecℤ z‖ ≤ ((regevStepParams sInp).gridScale : ℝ) * (2 / 5)) :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    let p := regevStepParams sInp
    let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ p.bitWidth))) ++
      encodeVecModPow2 (fun i => (z i : ZMod (2 ^ p.bitWidth)))
    uncomputeFailProb wU ((1 + 1) * p.bitWidth) (1 * p.bitWidth) hout gU
      (affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩
        encPair)
      (BitString.ofList ((1 + 1) * p.bitWidth) encPair) = 0 := by
  intro B p encPair
  have hB : B.det ≠ 0 := by decide
  have hB₀_eq : scaledDualBasis B = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B, scaledDualBasis]
  have hmin : 2 * (2 / 5 : ℝ) < ZLattice.minimum (intLattice (scaledDualBasis B)) :=
    lt_of_lt_of_le (by norm_num) minimum_scaledDual_negTwo
  have hnw : 2 * (p.gridScale : ℝ) * (‖matR (scaledDualBasis B)‖ * (p.uRadius : ℝ) + 2 / 5) <
      ((2 ^ p.bitWidth : ℕ) : ℝ) := regevStepParams_noWrap (inp := sInp) hbasis hd_le
  have hMpos : 0 < p.gridScale := (regevStepParams_gridScale_spec (inp := sInp) hbasis hB).1
  have hsol0 := (bdd_isSolution_affineLatticeShift (scaledDualBasis B) hMpos hnw hu hz).2
  set y := affineLatticeShift (scaledDualBasis B) p.gridScale (2 ^ p.bitWidth) u z
  have hr : round ((qftGridTargetList p.gridScale (2 ^ p.bitWidth) y).getD 0 0) = u 0 := by
    have hdist : |(((qftGridTargetList p.gridScale (2 ^ p.bitWidth) y).getD 0 0 : ℚ) : ℝ) -
        (u 0 : ℝ)| ≤ 2 / 5 := by
      have hd := hsol0.dist_le
      rw [EuclideanSpace.norm_eq] at hd
      simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
        qftGridTarget, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, abs_abs,
        hB₀_eq, Matrix.one_mulVec, SIS.MR07.toVecℤ] at hd
      simpa only [qftGridTargetList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, Rat.cast_div, Rat.cast_intCast,
        Rat.cast_natCast, Fin.mk_zero] using hd
    have h1 : (u 0 : ℚ) ≤ (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y).getD 0 0 + 1 / 2 := by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      linarith [(abs_le.mp hdist).1]
    have h2 : (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y).getD 0 0 + 1 / 2 <
        (u 0 : ℚ) + 1 := by
      rw [← Rat.cast_lt (K := ℝ)]
      push_cast
      linarith [(abs_le.mp hdist).2]
    rw [round_eq]
    exact Int.floor_eq_iff.mpr ⟨h1, h2⟩
  have hinv := bddUncomputeBits_affineShiftModPow2Bits (det_scaledDualBasis_ne_zero hB) hMpos
    hmin hnw hu hz (solve := fun t => [round (t.getD 0 0)]) (by
      have hvec : (fun i : Fin 1 =>
          (([round ((qftGridTargetList p.gridScale (2 ^ p.bitWidth) y).getD 0 0)] : List ℤ).getD
            i.val 0)) = scaledDualBasis B *ᵥ u := funext fun i => by
        rw [Fin.eq_zero i, hB₀_eq, Matrix.one_mulVec]
        simpa using hr
      simpa only [y, hvec] using hsol0)
  have htarget : BitString.ofList ((1 + 1) * p.bitWidth) encPair =
      BitString.ofList ((1 + 1) * p.bitWidth)
        (bddUncomputeBits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩
          (fun t => [round (t.getD 0 0)])
          (affineShiftModPow2Bits
            ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩ encPair)) :=
    congrArg _ hinv.symm
  rw [htarget]
  simpa only [scaledDualIntTable_ofMatrix] using
    uncomputeFailProb_reversibleXor_zero hout hUket (by simp [p])

/-- Closed `n = 1` witness instantiating `exists_regevQuantumOracleStepCompiledPrimal_of_prep` on
`B = !![-2]` (`sInp = ⟨B, 1 / 25, 100, 10⟩`) with a reversible 1-D nearest-integer BDD uncomputer,
achieving `CloseTo ≤ 3 / 10 < 1`. -/
private theorem witness_regevQuantumOracleStepCompiledPrimal_dim_one :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    have hB : B.det ≠ 0 := by decide
    let sInp : RegevStepInput := ⟨RowTable.ofMatrix B, 1 / 25, 100, 10⟩
    let p := regevStepParams sInp
    let decodeInst : AffineShiftInstance :=
      ⟨p.bitWidth, (p.gridScale : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩
    ∃ (w : ℕ → ℕ) (G : ℕ → List GateCode),
      ComputableInPolyTime w encUnary encUnary ∧
      ComputableInPolyTime G encUnary (encList encGateCode) ∧
      (∀ a, ∀ g ∈ G a, g.WellFormed (w a)) ∧
      CloseTo
        (measureOut ((Circuit.ofCodes (w 0) (G 0)).run (inputState (w 0) []))
          (Circuit.norm_run _ _) (fun y => qftDualDecodeCoordsBits decodeInst (List.ofFn y)))
        ((discreteGaussian (intLattice B) √(100 : ℝ) (by norm_num) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (ENNReal.ofReal (3 / 10)) := by
  intro B hB sInp p decodeInst
  let round1D : List ℚ → List ℤ := fun t => [round (t.getD 0 0)]
  have hround_pt : ComputableInPolyTime (fun q : ℕ × List ℚ => round1D q.2)
      (encBDDTargetQuery encUnary) (encList encIntBin) :=
    (cons encIntBin).comp
      ((rat_round.comp (listGetDWithInput (snd encUnary (encList encRat)) (const 0) 0)).prod
        (const []))
  have hbdd_pt := computableInPolyTime_bddUncomputeBits (enc := encUnary)
    (inst := fun _ => decodeInst) (const decodeInst) hround_pt
  obtain ⟨wU, gU, -, hwU, hgU, hleU, -, hclsU, hUket⟩ := exists_reversibleXorFamily_param
    (enc := encUnary) (n := fun _ => 1 * p.bitWidth) (m := fun _ => (1 + 1) * p.bitWidth)
    (const _) (const _) hbdd_pt
  obtain ⟨wP, gP, _, _, hwP, hgP, hwP_le, _, _, hgP_wf, hgP_acc⟩ := exists_productGaussianPrepFamily
  let primalInst : AffineShiftInstance := ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix B⟩
  obtain ⟨w, G, hw, hG, -, hG_wf, hsem⟩ := exists_regevQuantumOracleStepCompiledPrimal_of_prep
    (enc := encUnary) (inst := fun _ => primalInst) (const primalInst) hwU (const (1 * p.bitWidth))
    hgU (fun a => (Nat.le_add_right _ _).trans (hleU a)) (fun a => hleU a)
    (fun a g hg => (hclsU a g hg).2) (hwP.comp (const (regevStepPrepInst sInp)))
    (hgP.comp (const (regevStepPrepInst sInp))) (fun _ => hgP_wf _) (const p.invEps)
  refine ⟨w, G, hw, hG, hG_wf, ?_⟩
  have hdetB : |(B.det : ℝ)| = 2 := by
    rw [show B.det = -2 by decide]
    norm_num
  have hd_le : (2 / 5 : ℝ) ≤ |(B.det : ℝ)| * √(sInp.dualDistSq : ℝ) := by
    rw [hdetB, show sInp.dualDistSq = 1 / 25 from rfl,
      show ((1 / 25 : ℚ) : ℝ) = (1 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hmin : 2 * (2 / 5 : ℝ) < ZLattice.minimum (intLattice (scaledDualBasis B)) :=
    lt_of_lt_of_le (by norm_num) minimum_scaledDual_negTwo
  have hds : √2 * √((1 : ℕ) : ℝ) ≤
      (2 / 5 : ℝ) / (|(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))) := by
    rw [hdetB, show sInp.nextWidthSq = 100 from rfl,
      show ((100 : ℚ) : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
    rw [Nat.cast_one, Real.sqrt_one, mul_one, le_div_iff₀ (by positivity)]
    have heq : √2 * (2 / (√2 * 10)) = 1 / 5 := by
      field_simp [h2.ne']
      norm_num
    linarith
  have hcl := regevStep_closeTo_of_primal_spec (sInp := sInp) (B := B) (d₀ := 2 / 5)
    hwP_le hgP_acc rfl hB (by norm_num [sInp]) hd_le hmin hds
    fun hnt hT hRu hd0' hmin' hnw hR hδ0 hδ1 hM hεp hεc =>
      hsem 0 rfl hB hnt hT (by norm_num [sInp]) hRu hd0' hmin' hnw hR hδ0 hδ1 hM hεp hεc
        (w 0) le_rfl
  have hmass : bddBallQuantumFailMass (n := 1) p.gridScale (p.windowWidth : ℝ)
      (|(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))) (p.uRadius : ℝ) (2 / 5)
      (fun u z =>
        let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ p.bitWidth))) ++
          encodeVecModPow2 (fun i => (z i : ZMod (2 ^ p.bitWidth)))
        uncomputeFailProb (wU 0) ((1 + 1) * p.bitWidth) (1 * p.bitWidth) (hleU 0) (gU 0)
          (affineShiftModPow2Bits
            ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩ encPair)
          (BitString.ofList ((1 + 1) * p.bitWidth) encPair)) = 0 := by
    unfold bddBallQuantumFailMass
    dsimp only
    rw [show (fun q : (Fin 1 → ℤ) × (Fin 1 → ℤ) =>
        (if ‖SIS.MR07.toVecℤ q.1‖ ≤ (p.uRadius : ℝ) ∧
            ‖SIS.MR07.toVecℤ q.2‖ ≤ (p.gridScale : ℝ) * (2 / 5) then
          (gaussianWeight (p.windowWidth : ℝ) (SIS.MR07.toVecℤ q.1) *
            gaussianWeight ((p.gridScale : ℝ) * (|(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))))
              (SIS.MR07.toVecℤ q.2)) ^ 2
        else 0) *
          uncomputeFailProb (wU 0) ((1 + 1) * p.bitWidth) (1 * p.bitWidth) (hleU 0) (gU 0)
            (affineShiftModPow2Bits
              ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩
              (encodeVecModPow2 (fun i => (q.1 i : ZMod (2 ^ p.bitWidth))) ++
                encodeVecModPow2 (fun i => (q.2 i : ZMod (2 ^ p.bitWidth)))))
            (BitString.ofList ((1 + 1) * p.bitWidth)
              (encodeVecModPow2 (fun i => (q.1 i : ZMod (2 ^ p.bitWidth))) ++
                encodeVecModPow2 (fun i => (q.2 i : ZMod (2 ^ p.bitWidth)))))) =
        fun _ => 0 from funext fun q => by
          split_ifs with h
          · rw [witness_step_failProb_zero_on_ball sInp rfl hd_le (hleU 0)
              (hUket 0 (wU 0) le_rfl) q.1 q.2 h.1 h.2, mul_zero]
          · simp, tsum_zero, zero_div]
  rw [hmass] at hcl
  have herr : 1 / ((max 1 sInp.invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * ((1 : ℕ) : ℝ)) +
      √2 * √0 ≤ 3 / 10 := by
    simp only [sInp, show max 1 10 = 10 from rfl, Nat.cast_one, Nat.cast_ofNat, mul_one,
      Real.sqrt_zero, mul_zero, add_zero]
    linarith [exp_neg_four_le]
  simpa only [sInp, Rat.cast_ofNat] using hcl.mono (ENNReal.ofReal_le_ofReal herr)

private def lwe1DMatchesTest (q rad : ℕ) (samples : List (List ℕ × ℕ)) (s : ℕ) : Bool :=
  samples.all fun p => decide ((p.2 + rad + q - (p.1.getD 0 0 * s) % q) % q ≤ 2 * rad)

private def bruteForceLWE1DTest (q rad : ℕ) (samples : List (List ℕ × ℕ)) : List ℤ :=
  [(((List.range q).filter (lwe1DMatchesTest q rad samples)).getD 0 0 : ℤ)]

private theorem isPPTOn_bruteForceLWE1DTest (q rad : ℕ) :
    IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun p => pure (bruteForceLWE1DTest q rad p.2)) := by
  let eSamp := encProd (encList encNat) encNat
  have ha0 := listGetDWithInput ((fst (encList encNat) encNat).comp (snd encNat eSamp))
    (const 0) 0
  have hb := (snd (encList encNat) encNat).comp (snd encNat eSamp)
  have htest : ComputableInPolyTime
      (fun x : ℕ × (List ℕ × ℕ) =>
        decide ((x.2.2 + rad + q - (x.2.1.getD 0 0 * x.1) % q) % q ≤ 2 * rad))
      (encProd encNat eSamp) encBool :=
    binary_le'
      (binary_mod'
        (binary_sub'
          (binary_add' (binary_add' hb (const rad)) (const q))
          (binary_mod' (binary_mul.comp (ha0.prod (fst encNat eSamp))) (const q)))
        (const q))
      (const (2 * rad))
  have hmatch : ComputableInPolyTime
      (fun p : List (List ℕ × ℕ) × ℕ => lwe1DMatchesTest q rad p.1 p.2)
      (encProd encLWESamples encNat) encBool :=
    allWith htest (snd encLWESamples encNat) (fst encLWESamples encNat)
  have hfilt := filterWithInput (const (List.range q)) hmatch
  have hint := intBin_natCast.comp (listGetDWithInput hfilt (const 0) 0)
  exact (((cons encIntBin).comp (hint.prod (const []))).comp (snd encUnary encLWESamples)).isPPTOn

private theorem torusGridLWESample_65537_zero (s : Fin 1 → ZMod 65537)
    (χ : PMF (ZMod 65537)) :
    torusGridLWESample 65537 0 s χ = discreteLWESample 65537 s χ := by
  simp only [torusGridLWESample, discreteLWESample]
  refine congrArg _ (funext fun a => congrArg _ (funext fun e => ?_))
  simp [liftToGrid]

private theorem bruteForceLWE1DTest_eq_of_good {m : ℕ}
    (s : ZMod 65537) (X : Fin m → (Fin 1 → ZMod 65537) × ZMod (65537 * 2 ^ 0))
    (he : ∀ i, ((X i).2 - (X i).1 0 * s + (5 : ZMod 65537)).val ≤ 10)
    (hsep : ∀ s' : ZMod 65537, s' ≠ s →
      ¬ ∀ i, ((X i).1 0 * (s' - s) + ((10 : ℕ) : ZMod 65537)).val ≤ 20) :
    ((bruteForceLWE1DTest 65537 5 (List.ofFn fun i => torusGridSampleToList (X i))).getD 0 0 :
      ZMod 65537) = s := by
  let samps := List.ofFn fun i => torusGridSampleToList (X i)
  have hres (a b : ZMod 65537) (t : ℕ) :
      (b.val + 5 + 65537 - (a.val * t) % 65537) % 65537 =
        (b - a * (t : ZMod 65537) + (5 : ZMod 65537)).val := by
    have hmod : (a.val * t) % 65537 < 65537 := Nat.mod_lt _ (by decide)
    rw [← ZMod.val_natCast]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have hmatch_iff (t : ℕ) : lwe1DMatchesTest 65537 5 samps t = true ↔
      ∀ i, ((X i).2 - (X i).1 0 * (t : ZMod 65537) + (5 : ZMod 65537)).val ≤ 10 := by
    simp [lwe1DMatchesTest, samps, torusGridSampleToList, hres]
  set L := (List.range 65537).filter (lwe1DMatchesTest 65537 5 samps)
  have hmem : s.val ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),
    (hmatch_iff _).mpr fun i => by simpa only [ZMod.natCast_zmod_val] using he i⟩
  have hhd : L.getD 0 0 ∈ L := by
    cases hL : L with
    | nil => exact (List.ne_nil_of_mem hmem hL).elim
    | cons _ _ => simp
  have hhd_m := (hmatch_iff (L.getD 0 0)).mp (List.mem_filter.mp hhd).2
  have heq : (L.getD 0 0 : ZMod 65537) = s := by
    by_contra hne
    refine hsep (L.getD 0 0 : ZMod 65537) hne fun i => ?_
    set u := ((X i).2 - (X i).1 0 * s + (5 : ZMod 65537)).val
    set v := ((X i).2 - (X i).1 0 * (L.getD 0 0 : ZMod 65537) + (5 : ZMod 65537)).val
    have hu := he i
    have hv := hhd_m i
    have hc : (X i).1 0 * ((L.getD 0 0 : ZMod 65537) - s) + ((10 : ℕ) : ZMod 65537) =
        ((u + 10 - v : ℕ) : ZMod 65537) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [hc, ZMod.val_natCast_of_lt (by omega)]
    omega
  simpa only [bruteForceLWE1DTest, samps, List.getD_cons_zero, Int.cast_natCast] using heq

private theorem bruteForceLWE1DTest_two_succProb_ge
    (s : Fin 1 → ZMod 65537) {β : ℝ} (hβ0 : 0 < β) (hvar : (β * (65537 : ℝ)) ^ 2 / (2 * π) ≤ 1) :
    1 - (4 * Real.exp (-((5 : ℝ) ^ 2) / 2) + ((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / (65537 : ℝ)) ≤
      ((PMF.pi fun _ : Fin 2 =>
          torusGridLWESample 65537 0 s (torusGridGaussian 65537 0 β)).toOuterMeasure
        {X | ∀ j : Fin 1, ((bruteForceLWE1DTest 65537 5
          (List.ofFn fun i => torusGridSampleToList (X i))).getD j.val 0 : ZMod 65537) =
            s j}).toReal := by
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let μ := PMF.pi fun _ : Fin 2 => discreteLWESample 65537 s (roundedGaussian 65537 β)
  have hμ : (PMF.pi fun _ : Fin 2 =>
      torusGridLWESample 65537 0 s (torusGridGaussian 65537 0 β)) = μ :=
    congrArg PMF.pi (funext fun _ => torusGridLWESample_65537_zero s _)
  rw [hμ]
  let BadE (i : Fin 2) : Set (Fin 2 → (Fin 1 → ZMod 65537) × ZMod 65537) :=
    {X | 10 < ((X i).2 - (X i).1 0 * s 0 + (5 : ZMod 65537)).val}
  let BadS (s' : ZMod 65537) : Set (Fin 2 → (Fin 1 → ZMod 65537) × ZMod 65537) :=
    {X | ∀ i : Fin 2, ((X i).1 0 * (s' - s 0) + ((10 : ℕ) : ZMod 65537)).val ≤ 20}
  let Good : Set (Fin 2 → (Fin 1 → ZMod 65537) × ZMod 65537) :=
    {X | ∀ j : Fin 1, ((bruteForceLWE1DTest 65537 5
      (List.ofFn fun i => torusGridSampleToList (g := 0) (X i))).getD j.val 0 : ZMod 65537) = s j}
  have hsub : Goodᶜ ⊆ (BadE 0 ∪ BadE 1) ∪ ⋃ s' ∈ Finset.univ.erase (s 0), BadS s' := by
    intro X hX
    by_contra hnot
    obtain ⟨⟨he0, he1⟩, hs'⟩ := by
      simpa only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] using hnot
    refine hX fun j => (Fin.eq_zero j).symm ▸ bruteForceLWE1DTest_eq_of_good (s 0) X
      (fun i => by fin_cases i <;> exact not_lt.mp (by assumption))
      (fun s' hne => hs' s' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
  have hE (i : Fin 2) : μ.toOuterMeasure (BadE i) ≤
      ENNReal.ofReal (2 * Real.exp (-((5 : ℝ) ^ 2) / 2)) := by
    let res (X : Fin 2 → (Fin 1 → ZMod 65537) × ZMod 65537) := (X i).2 - (X i).1 0 * s 0
    have hmarg : μ.map res = roundedGaussian 65537 β := by
      change μ.map ((fun p : (Fin 1 → ZMod 65537) × ZMod 65537 => p.2 - p.1 0 * s 0) ∘ (· i)) = _
      rw [← PMF.map_comp, PMF.pi_map_eval]
      simp only [discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def,
        Fin.sum_univ_one, add_sub_cancel_left, PMF.bind_const]
      exact PMF.map_id _
    change μ.toOuterMeasure (res ⁻¹' {e | 2 * 5 < (e + (5 : ZMod 65537)).val}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply, hmarg,
      ← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal
      ((Cslib.ForMathlib.ProbabilityTheory.roundedGaussian_tail_le 65537 5 β).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((div_le_div_iff₀ (pow_pos (mul_pos hβ0 (by norm_num)) 2) two_pos).mpr (by
            push_cast
            nlinarith [sq_nonneg (5 : ℝ),
              (div_le_one (by positivity : (0 : ℝ) < 2 * π)).mp hvar]))) zero_le_two))
  have hS_sum : μ.toOuterMeasure (⋃ s' ∈ Finset.univ.erase (s 0), BadS s') ≤
      ENNReal.ofReal (((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / (65537 : ℝ)) := by
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s' hs' =>
      Cslib.ForMathlib.ProbabilityTheory.discreteLWESample_wrongSecret_prob_le s
        (roundedGaussian 65537 β) (Finset.ne_of_mem_erase hs')
        ((10 : ℕ) : ZMod 65537) 20).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (show ((Finset.univ.erase (s 0)).card : ℝ) ≤ (65537 : ℝ) by
        exact_mod_cast Finset.card_erase_le.trans_eq (by simp)) (sq_nonneg _)).trans_eq
      (by norm_num))
  have hbad : (μ.toOuterMeasure Goodᶜ).toReal ≤
      4 * Real.exp (-((5 : ℝ) ^ 2) / 2) + ((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / (65537 : ℝ) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (((MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
        (add_le_add ((MeasureTheory.measure_union_le _ _).trans (add_le_add (hE 0) (hE 1)))
          hS_sum))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  change _ ≤ (μ.toOuterMeasure Good).toReal
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good]

private theorem bruteForceLWE1DTest_distinguishes_inputs :
    bruteForceLWE1DTest 65537 5 [([1], 0), ([1], 0)] = [0] ∧
      ((bruteForceLWE1DTest 65537 5 [([1], 20), ([1], 20)]).getD 0 0 : ZMod 65537) ≠ 0 := by
  have h0m : lwe1DMatchesTest 65537 5 [([1], 0), ([1], 0)] 0 = true := by decide
  have h0eq : bruteForceLWE1DTest 65537 5 [([1], 0), ([1], 0)] = [0] := by
    rw [bruteForceLWE1DTest, show List.range 65537 = 0 :: (List.range 65536).map Nat.succ from by
      rw [← List.range_succ_eq_map]]
    simp [h0m]
  refine ⟨h0eq, fun hzero => ?_⟩
  set L := (List.range 65537).filter (lwe1DMatchesTest 65537 5 [([1], 20), ([1], 20)])
  have h15 : 15 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by decide⟩
  have hhd : L.getD 0 0 ∈ L := by
    cases hL : L with
    | nil => exact (List.ne_nil_of_mem h15 hL).elim
    | cons _ _ => simp
  have hlt : L.getD 0 0 < 65537 := List.mem_range.mp (List.mem_filter.mp hhd).1
  have hval : L.getD 0 0 = 0 := by
    have hv : ((L.getD 0 0 : ℕ) : ZMod 65537).val = 0 := by
      simpa only [bruteForceLWE1DTest, List.getD_cons_zero, Int.cast_natCast, ZMod.val_zero] using
        congrArg ZMod.val hzero
    rwa [ZMod.val_natCast_of_lt hlt] at hv
  have hm := (List.mem_filter.mp hhd).2
  rw [hval] at hm
  exact Bool.noConfusion (hm.symm.trans
    (by decide : lwe1DMatchesTest 65537 5 [([1], 20), ([1], 20)] 0 = false))

private theorem witness_quantumLWE1D_oracle :
    ∃ O : QuantumLWESolverCircuit encUnary (fun _ => 1) (fun _ => 65537) (fun _ => 0) (fun _ => 2),
      O.evalPMF 0 [([1], 0), ([1], 0)] ≠ O.evalPMF 0 [([1], 20), ([1], 20)] ∧
      ∀ (s : Fin 1 → ZMod 65537) (β : ℝ),
        β ∈ Set.Icc (√(((1 / 32768 ^ 2 : ℚ) : ℝ)) / √2) √(((1 / 32768 ^ 2 : ℚ) : ℝ)) →
        1 - (4 * Real.exp (-((5 : ℝ) ^ 2) / 2) + ((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / (65537 : ℝ)) ≤
          (((PMF.pi fun _ : Fin 2 =>
            torusGridLWESample 65537 0 s (torusGridGaussian 65537 0 β)).bind fun X =>
            O.evalPMF 0 (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
            {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 65537) = s j}).toReal := by
  let W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) :=
    fun _ xs => pure (bruteForceLWE1DTest 65537 5 xs)
  obtain ⟨F, hF⟩ := exists_quantumTorusLWESolver_of_isPPTOn (W := W) (const 1) (const 65537)
    (const 0) (const 2) (isPPTOn_bruteForceLWE1DTest 65537 5)
  obtain ⟨O, -, hO_eq⟩ := exists_quantumLWESolverCircuit_of_uniformCircuitFamily
    (κ := fun κ => κ) (n := fun _ => 1) (q := fun _ => 65537) (g := fun _ => 0) (gOut := fun _ => 0)
    (m := fun _ => 2) (sampleMap := fun _ xs => xs)
    id' (const 1) (const 65537) (const 0) (const 0) (const 2) (snd encUnary encLWESamples) F
  have hrec (samples : List (List ℕ × ℕ)) (hlen : samples.length = 2)
      (hb : ∀ p ∈ samples, p.1.length = 1 ∧ (∀ x ∈ p.1, x < 65537) ∧ p.2 < 65537 * 2 ^ 0)
      (s : Fin 1 → ZMod 65537) :
      (O.evalPMF 0 samples).map
          (fun raw => decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 65537) = s j)) =
        PMF.pure (decide (∀ j : Fin 1,
          ((bruteForceLWE1DTest 65537 5 samples).getD j.val 0 : ZMod 65537) = s j)) := by
    rw [hO_eq 0 samples hlen hb, hF 0 samples (by decide) hlen hb s]
    simp only [W, ProbComp.eval_pure, PMF.pure_map]
  refine ⟨O, fun heq => ?_, fun s β hβ => ?_⟩
  · have h0 := hrec [([1], 0), ([1], 0)] rfl (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide) (fun _ => 0)
    have h20 := hrec [([1], 20), ([1], 20)] rfl (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide) (fun _ => 0)
    rw [heq] at h0
    obtain ⟨h0eq, h20ne⟩ := bruteForceLWE1DTest_distinguishes_inputs
    have ht : decide (∀ j : Fin 1,
        ((bruteForceLWE1DTest 65537 5 [([1], 0), ([1], 0)]).getD j.val 0 : ZMod 65537) = 0) =
        true := by
      rw [h0eq]
      exact decide_eq_true fun j => by
        rw [Fin.eq_zero j]
        simp
    have hf : decide (∀ j : Fin 1,
        ((bruteForceLWE1DTest 65537 5 [([1], 20), ([1], 20)]).getD j.val 0 : ZMod 65537) = 0) =
        false := decide_eq_false fun h => h20ne (h 0)
    rw [ht] at h0
    rw [hf] at h20
    have htf := congrFun (congrArg DFunLike.coe (h0.symm.trans h20)) true
    simp [PMF.pure_apply] at htf
  · let P (raw : List ℤ) : Bool :=
      decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 65537) = s j)
    let μ := PMF.pi fun _ : Fin 2 => torusGridLWESample 65537 0 s (torusGridGaussian 65537 0 β)
    have hmap : (μ.bind fun X =>
          O.evalPMF 0 (List.ofFn fun i => torusGridSampleToList (X i))).map P =
        μ.map fun X => P (bruteForceLWE1DTest 65537 5
          (List.ofFn fun i => torusGridSampleToList (X i))) := by
      rw [PMF.map_bind, PMF.map]
      refine congrArg _ (funext fun X => hrec _ List.length_ofFn (fun p hp => ?_) s)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      refine ⟨by simp [torusGridSampleToList], fun x hx => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact ZMod.val_lt _
      · simp only [torusGridSampleToList]
        exact ZMod.val_lt _
    have hset : P ⁻¹' {true} = {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 65537) = s j} := by
      ext raw
      simp [P]
    have hprob : ((μ.bind fun X =>
        O.evalPMF 0 (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
        {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod 65537) = s j}).toReal =
        (μ.toOuterMeasure {X | ∀ j : Fin 1, ((bruteForceLWE1DTest 65537 5
          (List.ofFn fun i => torusGridSampleToList (X i))).getD j.val 0 : ZMod 65537) =
            s j}).toReal := by
      rw [← hset, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_map_apply]
      congr 2
      ext X
      simp [P]
    rw [hprob]
    have hα_sqrt : √(((1 / 32768 ^ 2 : ℚ) : ℝ)) = 1 / 32768 := by
      rw [show (((1 / 32768 ^ 2 : ℚ) : ℝ)) = (1 / 32768 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact bruteForceLWE1DTest_two_succProb_ge s
      (lt_of_lt_of_le (hα_sqrt.symm ▸ by positivity) hβ.1) (by
        rw [hα_sqrt] at hβ
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_gt_three, hβ.1, hβ.2, show (0 : ℝ) < 1 / 32768 / √2 by positivity])

private theorem witness_dgs1D_params :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    let inp : QuantumDGSInput :=
      ⟨1, RowTable.ofMatrix B, 400 * 32768 ^ 2, 65537, 2, 1 / 32768 ^ 2, 20, 20, 200⟩
    let δ : ℝ := 4 * Real.exp (-((5 : ℝ) ^ 2) / 2) + ((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / (65537 : ℝ)
    2 * √((1 : ℕ) : ℝ) / √((inp.alphaSq : ℚ) : ℝ) *
        smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 20) ≤ √(inp.targetWidthSq : ℝ) ∧
      inp.poolSize = 2 ∧ inp.schedule.stepCount = 1 ∧
      (inp.poolSize : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((inp.schedule.stepCount * inp.poolSize + 1 : ℕ) : ℝ) *
          inp.stepError ((1 / 2 : ℝ) ^ 20) δ ≤ 9 / 10 := by
  intro B inp δ
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hα_sqrt : √(((1 / 32768 ^ 2 : ℚ) : ℝ)) = 1 / 32768 := by
    rw [show (((1 / 32768 ^ 2 : ℚ) : ℝ)) = (1 / 32768 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hη : smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 20) ≤ 10 := by
    refine smoothingParameter_halfPow_le_of_gramSchmidt
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB) (L := intLattice B) rfl 20
      (by norm_num) fun j => ?_
    have hgs : ‖gramSchmidt ℝ (intCol B) j‖ ≤ 2 :=
      (norm_gramSchmidt_le ℝ (intCol B) j).trans (by
        rw [Fin.eq_zero j, EuclideanSpace.norm_eq]
        simp [B, intCol])
    have hsq : √((20 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ) ≤ 5 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [show Nat.clog 2 2 = 1 by decide]⟩
    nlinarith [Real.sqrt_nonneg ((20 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ)]
  have ht : 2 * √((1 : ℕ) : ℝ) / √((inp.alphaSq : ℚ) : ℝ) *
      smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 20) ≤ √(inp.targetWidthSq : ℝ) := by
    rw [show inp.alphaSq = 1 / 32768 ^ 2 from rfl, hα_sqrt,
      show √(inp.targetWidthSq : ℝ) = 20 * 32768 by
        rw [show (inp.targetWidthSq : ℝ) = (20 * 32768 : ℝ) ^ 2 by norm_num [inp],
          Real.sqrt_sq (by norm_num)]]
    norm_num
    linarith
  have hmax : intTableMaxColSqNorm (RowTable.ofMatrix B) = 4 := by
    have hc0 : intTableColSqNorm (RowTable.ofMatrix B) 0 = 4 := by
      rw [intTableColSqNorm_eq_sum_sq]
      decide
    exact le_antisymm (intTableMaxColSqNorm_le _ fun j hj => by
        rw [Nat.lt_one_iff.mp hj, hc0]) (hc0 ▸ intTableColSqNorm_le_max _ Nat.zero_lt_one)
  have hK : dualLiftRounds inp.basisB inp.maxDualDistSq = 1 := by
    have hle := (QuantumDGSInput.dualLiftRounds_maxDualDistSq_le_of_smoothing (inp := inp)
      (B := B) rfl hB (by norm_num [inp]) (by positivity) (by norm_num) ht).2
    have hcap : dualLiftRounds inp.basisB inp.alphaSq = 1 := by
      have hfrob : intTableFrobSq (RowTable.ofMatrix B) = 4 := by decide
      simp only [dualLiftRounds, inp, hfrob]
      norm_num
    exact le_antisymm (hle.trans_eq hcap) (Nat.succ_le_succ (Nat.zero_le _))
  have hS : inp.schedule.stepCount = 1 := by
    have hsc : inp.schedule.stepCount = Nat.clog 2 ⌈(416 : ℚ) / 400⌉₊ := by
      simp only [QuantumDGSInput.schedule, RegevScheduleInput.stepCount,
        RegevScheduleInput.initWidthSq, RegevScheduleInput.preFinalWidthSq, inp,
        RowTable.numRows_ofMatrix, hmax, show Nat.clog 2 (1 + 1) = 1 by decide]
      congr 2
      norm_num
    rw [hsc, (Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr (by norm_num)]
    decide
  have hN : inp.poolSize = 2 := by rw [QuantumDGSInput.poolSize, bddPoolSize, hK, one_mul]
  have he25 : Real.exp (-((5 : ℝ) ^ 2) / 2) ≤ (1 / 2 : ℝ) ^ 12 :=
    Real.exp_le_half_pow 12 (by norm_num)
  have hbdd : √2 * √((1 : ℝ) * (δ + 2 * (3 * (1 / 2 : ℝ) ^ 20 + (1 / 2 : ℝ) ^ 20))) ≤ 13 / 100 := by
    rw [← Real.sqrt_mul zero_le_two, Real.sqrt_le_left (by norm_num)]
    norm_num [δ] at he25 ⊢
    linarith
  have hstep : inp.stepError ((1 / 2 : ℝ) ^ 20) δ ≤ 29 / 100 := by
    simp only [QuantumDGSInput.stepError, hK, show inp.basisB.numRows = 1 from rfl,
      show inp.sampleCount = 2 from rfl, show inp.noiseBits = 20 from rfl,
      show inp.invStepEps = 200 from rfl, show max 1 200 = 200 from rfl,
      Nat.cast_one, Nat.cast_ofNat, mul_one]
    linarith [exp_neg_four_le]
  refine ⟨ht, hN, hS, ?_⟩
  rw [hN, hS, show inp.precBits = 20 from rfl]
  norm_num at hstep ⊢
  linarith

/-- Closed `n = 1` non-vacuity witness (`B = !![-2]`, `q = 65537`, `g = 0`, `m = 2`,
`targetWidthSq = 400 * 32768 ^ 2`, `stepCount = 1`) backed by a concrete input-reading
`QuantumLWESolverCircuit`, jointly verifying `hO`, `hαq`, `hα_lt`, `htarget` and instantiating both
`closeTo_quantumDGSCoordsFromQuantumLWE` and `closeTo_quantumDGSFromQuantumLWE` at
`CloseTo ≤ 9 / 10 < 1`. -/
private theorem witness_regevQuantumOracleDGS_dim_one :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    have hB : B.det ≠ 0 := by decide
    let inp : QuantumDGSInput :=
      ⟨1, RowTable.ofMatrix B, 400 * 32768 ^ 2, 65537, 2, 1 / 32768 ^ 2, 20, 20, 200⟩
    ∃ O : QuantumLWESolverCircuit encUnary (fun _ => inp.basisB.numRows)
      (fun _ => inp.modulus) (fun _ => 0) (fun _ => inp.sampleCount),
      O.evalPMF 0 [([1], 0), ([1], 0)] ≠ O.evalPMF 0 [([1], 20), ([1], 20)] ∧
      inp.schedule.stepCount = 1 ∧
      IsHybridQPTOn encUnary (encList encIntBin)
        (quantumDGSCoordsFromQuantumLWE (const inp) (const 0) O) ∧
      IsHybridQPTOn encUnary (encList encIntBin)
        (quantumDGSFromQuantumLWE (const inp) (const 0) O) ∧
      CloseTo (quantumDGSCoordsFromQuantumLWE (const inp) (const 0) O 0)
        ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ) (by norm_num) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (ENNReal.ofReal (9 / 10)) ∧
      CloseTo (quantumDGSFromQuantumLWE (const inp) (const 0) O 0)
        ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ) (by norm_num) 0).map
          intLatticeCoords)
        (ENNReal.ofReal (9 / 10)) := by
  intro B hB inp
  obtain ⟨O, hO_ne, hO_succ⟩ := witness_quantumLWE1D_oracle
  obtain ⟨ht, -, hS, hbd⟩ := witness_dgs1D_params
  have hα_sqrt : √((inp.alphaSq : ℚ) : ℝ) = 1 / 32768 := by
    rw [show ((inp.alphaSq : ℚ) : ℝ) = (1 / 32768 : ℝ) ^ 2 by norm_num [inp],
      Real.sqrt_sq (by norm_num)]
  have hαq : 2 * √((1 : ℕ) : ℝ) ≤ √((inp.alphaSq : ℚ) : ℝ) * (inp.modulus : ℝ) := by
    rw [hα_sqrt]
    norm_num [inp]
  have hα_lt : ((inp.alphaSq : ℚ) : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ 20) / π := by
    have hlog : (1 : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ 20) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
    refine (lt_div_iff₀ Real.pi_pos).mpr ?_
    norm_num [inp]
    nlinarith [Real.pi_lt_four]
  refine ⟨O, hO_ne, hS,
    isHybridQPTOn_quantumDGSCoordsFromQuantumLWE (const inp) (const 0) O,
    isHybridQPTOn_quantumDGSFromQuantumLWE (const inp) (const 0) O,
    (closeTo_quantumDGSCoordsFromQuantumLWE (const inp) (const 0) O 0 rfl hB (by norm_num [inp])
      (by norm_num [inp]) hαq (by positivity) hα_lt ht hO_succ).mono
      (ENNReal.ofReal_le_ofReal hbd),
    (closeTo_quantumDGSFromQuantumLWE (const inp) (const 0) O 0 rfl hB (by norm_num [inp])
      (by norm_num [inp]) hαq (by positivity) hα_lt ht hO_succ).mono
      (ENNReal.ofReal_le_ofReal hbd)⟩

/-! ### 7. Unknown-Width Sweep and Asymptotic Reduction Non-Vacuity Witnesses -/

/-- `padDim` witness exercising on-dimension `evalPMF` agreement at `n = 0` and `n = 1` (preserving
input-reading separation) as well as the off-dimension empty-circuit fallback branch (`n' ≠ n`). -/
theorem witness_padDim_evalPMF :
    (testDimZeroOracle.padDim (const 0) (const 2) (const 0) (const 1)
      (id' (encIn := encUnary)) (const 0)).evalPMF 0 [] =
      testDimZeroOracle.evalPMF 0 [] ∧
    (testDimZeroOracle.padDim (const 0) (const 2) (const 0) (const 1)
      (id' (encIn := encUnary)) (const 1)).evalPMF 0 [([0], 0)] =
      PMF.pure [0] ∧
    ∃ O : QuantumLWESolverCircuit encUnary (fun κ => κ + 1) (fun κ => 2 * κ + 3)
      (fun _ => 1) (fun _ => 1),
      let hn : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary :=
        unary_add' (id' (encIn := encUnary)) (const 1)
      let hq : ComputableInPolyTime (fun κ => 2 * κ + 3) encUnary encNat :=
        binary_add' (binary_mul.comp ((const 2).prod (unary_to_binary.comp id'))) (const 3)
      let O_on := O.padDim hn hq (const 1) (const 1) (id' (encIn := encUnary)) hn
      let O_off := O.padDim hn hq (const 1) (const 1) (id' (encIn := encUnary))
        (unary_add' (id' (encIn := encUnary)) (const 2))
      O_on.evalPMF 0 [([1], 0)] = O.evalPMF 0 [([1], 0)] ∧
      O_on.evalPMF 0 [([0], 0)] ≠ O_on.evalPMF 0 [([1], 0)] ∧
      O_off.evalPMF 0 [([0, 0], 0)] = PMF.pure [0, 0] := by
  refine ⟨testDimZeroOracle.evalPMF_padDim (const 0) (const 2) (const 0) (const 1)
      (id' (encIn := encUnary)) (const 0) rfl [], ?_, ?_⟩
  · simp only [QuantumLWESolverCircuit.evalPMF, QuantumLWESolverCircuit.padDim,
      testDimZeroDGSInput, Function.comp_apply]
    have hneq : ((1 : ℕ) == 0) = false := by decide
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, Circuit.ofCodes_nil, Circuit.run,
      Circuit.eval_nil, measureOut_ket, inputState, Fin.val_cast, List.drop_zero]
    rw [PMF.bind_const]
    exact congrArg PMF.pure (by decide)
  · obtain ⟨O, -, -, hsep⟩ := witness_quantumLWESolverCircuit_reads_input
    let hn : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary :=
      unary_add' (id' (encIn := encUnary)) (const 1)
    let hq : ComputableInPolyTime (fun κ => 2 * κ + 3) encUnary encNat :=
      binary_add' (binary_mul.comp ((const 2).prod (unary_to_binary.comp id'))) (const 3)
    refine ⟨O,
      O.evalPMF_padDim hn hq (const 1) (const 1) (id' (encIn := encUnary)) hn rfl [([1], 0)],
      ?_, ?_⟩
    · rw [O.evalPMF_padDim hn hq (const 1) (const 1) (id' (encIn := encUnary)) hn rfl [([0], 0)],
        O.evalPMF_padDim hn hq (const 1) (const 1) (id' (encIn := encUnary)) hn rfl [([1], 0)]]
      simpa using hsep 0
    · simp only [QuantumLWESolverCircuit.evalPMF, QuantumLWESolverCircuit.padDim,
        Function.comp_apply]
      have hneq : ((0 + 2 : ℕ) == 0 + 1) = false := by decide
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, Circuit.ofCodes_nil, Circuit.run,
        Circuit.eval_nil, measureOut_ket, inputState, Fin.val_cast, List.drop_zero]
      rw [PMF.bind_const]
      exact congrArg PMF.pure (by decide)

/-- Concrete channel average-case success probability agreement with `toCircuitFamily`. -/
theorem witness_channelTorusLWEAvgProb_eq :
    channelTorusLWEAvgProb testChannelOracle 1 1 2 0 1 (1 / 4) =
      (((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
        (PMF.pi fun _ : Fin 1 =>
            torusGridLWESample 2 0 s' (torusGridGaussian 2 0 √((1 / 4 : ℚ) : ℝ))).bind fun X =>
          (quantumTorusLWESolverPMF testChannelOracle.toCircuitFamily 1 1 2 0 1
            (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
            decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true).toReal :=
  channelTorusLWEAvgProb_eq_toCircuitFamily testChannelOracle 1 1 2 0 1 (1 / 4)

private theorem polySchedule_bounds (κ : ℕ) :
    let n : ℕ := κ + 1
    let q : ℕ := 4 * (κ + 1) ^ 2
    let alphaSq : ℚ := 1 / ((κ + 1 : ℕ) : ℚ)
    let γ : ℝ :=
      16 * ((κ + 1 : ℕ) : ℝ) ^ 2 *
        √(Real.log (((κ + 1) * (κ + 2) * (κ + 2) + 2 : ℕ) : ℝ) + 1)
    2 * √(n : ℝ) ≤ √(alphaSq : ℝ) * (q : ℝ) ∧
    16 * (n : ℝ) * √(Real.log ((n * (n + 1) * (n + 1) + 2 : ℕ) : ℝ)) ≤ √(alphaSq : ℝ) * γ ∧
    16 * (n : ℝ) ≤ √(alphaSq : ℝ) * γ := by
  intro n q alphaSq γ
  have hk : (1 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos κ
  have hpos : (0 : ℝ) < √((κ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(alphaSq : ℝ) = 1 / √((κ + 1 : ℕ) : ℝ) := by simp [alphaSq]
  have hsqrt_le : √((κ + 1 : ℕ) : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hlog_nn : 0 ≤ Real.log (((κ + 1) * (κ + 2) * (κ + 2) + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ (κ + 1) * (κ + 2) * (κ + 2) + 2 by omega))
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq, one_div_mul_eq_div, le_div_iff₀ hpos, mul_assoc, Real.mul_self_sqrt (by positivity)]
    have hqR : (q : ℝ) = 4 * ((κ + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast [q]
      ring
    rw [hqR]
    nlinarith
  · rw [hsq, one_div_mul_eq_div, le_div_iff₀ hpos]
    have hlog_le : √(Real.log (((κ + 1) * (κ + 2) * (κ + 2) + 2 : ℕ) : ℝ)) ≤
        √(Real.log (((κ + 1) * (κ + 2) * (κ + 2) + 2 : ℕ) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le
      (by positivity : (0 : ℝ) ≤ 16 * ((κ + 1 : ℕ) : ℝ))) hlog_le (Real.sqrt_nonneg _)
      (by positivity)
    have hcomm : 16 * (n : ℝ) * √(Real.log ((n * (n + 1) * (n + 1) + 2 : ℕ) : ℝ)) *
        √((κ + 1 : ℕ) : ℝ) =
        16 * ((κ + 1 : ℕ) : ℝ) * √((κ + 1 : ℕ) : ℝ) *
          √(Real.log (((κ + 1) * (κ + 2) * (κ + 2) + 2 : ℕ) : ℝ)) := by
      dsimp only [n]
      ring
    rw [hcomm]
    simpa only [γ, sq, mul_assoc] using hmul
  · have h1 : (1 : ℝ) ≤ √(Real.log (((κ + 1) * (κ + 2) * (κ + 2) + 2 : ℕ) : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith)
    rw [hsq, one_div_mul_eq_div, le_div_iff₀ hpos]
    dsimp only [n, γ]
    nlinarith

/-- Concrete polynomial-modulus parameter schedule (`n κ = κ + 1`, `q κ = 4 * (κ + 1)^2`,
`m κ = p κ = invErr κ = κ + 1`, `alphaSq κ = 1 / (κ + 1)`, `g κ = sweepGridDepth m p alphaSq`)
simultaneously instantiating the unitary (`UniformCircuitFamily`), channel
(`UniformChannelCircuitFamily`), and exact classical `IsPPTOn` recovery reductions for `DGS`,
`SIVP`, and `GapSVP`. -/
theorem witness_asymptotic_quantum_reductions_nonvacuous :
    (∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S) ∧
    (∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A) ∧
    (∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A) := by
  let n (κ : ℕ) : ℕ := κ + 1
  let q (κ : ℕ) : ℕ := 4 * (κ + 1) ^ 2
  let m (κ : ℕ) : ℕ := κ + 1
  let p (κ : ℕ) : ℕ := κ + 1
  let alphaSq (κ : ℕ) : ℚ := 1 / ((κ + 1 : ℕ) : ℚ)
  let g (κ : ℕ) : ℕ := sweepGridDepth (m κ) (p κ) (alphaSq κ)
  let γ (κ : ℕ) : ℝ :=
    16 * ((κ + 1 : ℕ) : ℝ) ^ 2 *
      √(Real.log (((κ + 1) * (κ + 2) * (κ + 2) + 2 : ℕ) : ℝ) + 1)
  have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
  have hn_pt : ComputableInPolyTime n encUnary encUnary := unary_add' id' (const 1)
  have hq_pt : ComputableInPolyTime q encUnary encNat := by
    have _ := unary_to_binary.comp hn_pt
    realize_ppt [q]
  have hα_pt : ComputableInPolyTime alphaSq encUnary encRat := by
    have _ := rat_natCast.comp (unary_to_binary.comp hn_pt)
    realize_ppt [alphaSq]
  have hg_pt : ComputableInPolyTime g encUnary encUnary :=
    computableInPolyTime_sweepGridDepth hn_pt hn_pt hα_pt
  have hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ := fun c =>
    (Nat.eventually_add_mul_log_add_le 0 c 1 Nat.one_lt_two).mono fun κ hκ => by
      dsimp only [n]
      omega
  have hp_pos : ∀ᶠ κ in atTop, 0 < p κ := Eventually.of_forall fun _ => Nat.succ_pos _
  have hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1 := Eventually.of_forall fun κ =>
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos κ) (by positivity)
  have hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ) :=
    Eventually.of_forall fun κ => (polySchedule_bounds κ).1
  have hγ_sivp : ∀ᶠ κ in atTop,
      16 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) * (p κ + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ κ :=
    Eventually.of_forall fun κ => (polySchedule_bounds κ).2.1
  have hγ_gap : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ :=
    Eventually.of_forall fun κ => (polySchedule_bounds κ).2.2
  obtain ⟨F_cl, -⟩ := exists_quantumTorusLWESolver_of_isPPTOn hn_pt hq_pt (const 0) hn_pt
    isPPTOn_coinFlipLWESolver
  obtain ⟨S, hS, -⟩ := exists_hybridQPT_dgs_of_singleWidth_quantumTorusLWE hn_pt hq_pt hn_pt hn_pt
    hα_pt hn_grow hp_pos hα hαq hg_pt hn_pt
    (Eventually.of_forall fun _ => le_rfl) testChannelOracle.toCircuitFamily
  obtain ⟨A_sivp, hSivp, -⟩ := exists_hybridQPT_sivp_of_singleWidth_channelAvgSearchLWE hn_pt hq_pt
    hn_pt hn_pt hα_pt hn_grow hp_pos hα hαq hγ_sivp testChannelOracle
  obtain ⟨A_gap, hGap, -⟩ := exists_hybridQPT_gapSVP_of_singleWidth_quantumAvgSearchLWE hn_pt hq_pt
    hn_pt hn_pt hα_pt hn_grow hp_pos hα hαq hγ_gap F_cl
  exact ⟨⟨S, hS⟩, ⟨A_sivp, hSivp⟩, ⟨A_gap, hGap⟩⟩

end CslibFrontierTests.Crypto.RegevQuantumOracle

end
