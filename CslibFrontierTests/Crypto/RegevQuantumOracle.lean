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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Boundary and Non-Vacuity Witnesses for Quantum-Oracle Regev Wire and Lift Layers

External `module` client verifying concrete boundary behavior, nontrivial mid-circuit channel
preservation at probability `1 / 2`, classical multi-bit `IsPPTOn` recovery, parameterized
input-reading `QuantumLWESolverCircuit` witnesses, positive `quantumDualBDDFromPool` evaluation,
and stateless `q`-adic lifting / grid-target witnesses:

* `QuantumOracleWire`: `n = 0`/`m = 0` boundary lengths, `n = 2, q = 5, g = 2` sample packing
  round-trip, signed secret decoding modulo `q`, nontrivial mid-circuit channel event preservation
  at exact probability `1 / 2`, exact classical `IsPPTOn` recovery inside `UniformCircuitFamily`,
  and a parameterized input-reading `QuantumLWESolverCircuit` family across `κ : ℕ`.
* `MultiBitFromPPT`: Hadamard coin-layer measurement uniformity and `ProbComp` semantic bridge.
* `RegevQuantumOracleLift`: concrete `qftGridTargetOfBits` encoding round-trip witness and a
  positive-probability (`≥ 2 / 5`) evaluation witness of
  `quantumDualBDDFromPool_succProb_ge_of_closeTo`.
-/

public section

namespace CslibFrontierTests.Crypto.RegevQuantumOracle

open Cslib Cslib.Crypto Cslib.Crypto.LWE.TorusGrid Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra
open Cslib.Probability Cslib.ProbComp Cslib.Quantum Cslib.Quantum.GateCode
open Cslib.ForMathlib.ZLattice (smoothingParameter_halfPow_le_of_gramSchmidt)
open InnerProductSpace Matrix ProbabilityTheory Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal Real _root_.Matrix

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

end CslibFrontierTests.Crypto.RegevQuantumOracle

end
