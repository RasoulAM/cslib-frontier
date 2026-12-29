/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.DeferredRounds
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
public import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSPool
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleLift

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Probability.PMF.BlockFold
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Coherent Quantum-Oracle Regev Step and Deferred-Measurement `U_bdd` Compiler

This module is an unregistered intermediate step toward `#23186` and the `ROADMAP.md` worst-case to
average-case LWE landmark (`#1213`, after [Regev2009]); it is not registered in
`CslibFrontierResults/` and claims no exact theorem-level correspondence with [Regev2009].

It lifts Regev's BDD-to-DGS quantum step from classical strict-PPT search-LWE solvers
(`bennettXorCodesSwapped`) to fixed-width unitary quantum circuit oracles
(`Cslib.Crypto.QuantumLWESolverCircuit`) via `Cslib.Quantum.coherentUncomputeCodes` and builds the
deferred-measurement `K`-round `q`-adic lifting `U_bdd` circuit compiler components.

## Scope and model boundaries

* **Circuit and oracle model:** Operates over native `{H, NOT, CNOT, Toffoli}` `GateCode` circuits
  compiled from `DyadicGateCode` via `compileDyadicCodesInvEps`, with quantum LWE oracles given as
  fixed-width `QuantumLWESolverCircuit` families.
* **Noncomputable `PMF` semantics:** `bddBallQuantumFailMass` and the `CloseTo` / `PMF` statements
  describe distributions of circuit measurements rather than executable Lean programs;
  polynomial-time circuit synthesis is certified separately by `ComputableInPolyTime`.

## Main definitions

* `Cslib.Crypto.bddBallQuantumFailMass`: normalized squared-amplitude Gaussian failure mass on the
  truncation ball weighted by per-point quantum uncomputation failure probabilities.
* `Cslib.Crypto.encQRoundCoins`, `Cslib.Crypto.encQRoundCoinIdx`: named product encodings for
  round-tuple/coin-tape/round-index triples used by the deferred lifting compiler.
* `Cslib.Crypto.quantumLiftCoinLWE`, `Cslib.Crypto.quantumLiftRoundWidth`,
  `Cslib.Crypto.quantumLiftResps`, `Cslib.Crypto.quantumLiftPrepBits`,
  `Cslib.Crypto.quantumLiftPostBits`: classical pre- and post-processing bit transformers for
  deferred-measurement `q`-adic lifting.

## Main results

* `Cslib.Crypto.closeTo_bind_regevDGSNextPool_of_quantum_failProb`: pool-reuse `CloseTo` bound for
  quantum uncomputation failure probabilities via `closeTo_bind_regevDGSNextPool_of_sqrt_mass`.
* `Cslib.Crypto.exists_regevQuantumOracleStepCompiledPrimal_of_prep`: uniform compiled native
  `GateCode` primal step over `coherentUncomputeCodes` using truncation-ball `L²` uncomputation
  error bounds.
* `Cslib.Crypto.uncomputeFailProb_quantumLiftBDD_le`,
  `Cslib.Crypto.bind_uniformList_quantumLiftStepPMF_eq`: per-coin uncomputation failure bound and
  coin-averaging identity for the deferred-measurement `K`-round `U_bdd` circuit.

## References

Cited as general background (internal section, theorem, lemma, and page locators are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra
open Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp Cslib.Quantum Cslib.Quantum.GateCode
open LinearMap.BilinForm (dualSubmodule)
open NormedSpace (normalize)
open Module ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped Matrix.Norms.L2Operator BDDInput IntTable QAdicLiftInput QuantumDGSInput
open scoped QuantumDGSRound RatTable RegevScheduleInput RegevStepInput RegevStepParams
  RegevTorusInput

/-! ### 1. Quantum Truncation-Ball Failure Mass and Coherent Regev Step -/

section CoherentQuantumStep

open Classical in
/-- Normalized squared-amplitude Gaussian probability mass of truncation-ball points `(u, z)`
weighted by a per-point quantum uncomputation failure probability `failProb u z`. Equals `0` when
the truncation ball is empty. -/
@[expose] noncomputable def bddBallQuantumFailMass {n : ℕ} (M : ℕ) (T s Ru d : ℝ)
    (failProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) : ℝ :=
  let wt (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
    if ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d then
      (gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)) ^ 2
    else 0
  (∑' p, wt p * failProb p.1 p.2) / ∑' p, wt p

private noncomputable def qBallAmp {n : ℕ} (M : ℕ) (T s : ℝ)
    (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
  gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)

private theorem bddBallQuantumFailMass_eq_finset_div {n : ℕ} (M : ℕ) (T s Ru d : ℝ)
    (failProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ) :
    let S := (finite_truncatedGaussianBall (n := n) M Ru d).toFinset
    bddBallQuantumFailMass M T s Ru d failProb =
      (∑ p ∈ S, qBallAmp M T s p ^ 2 * failProb p.1 p.2) / ∑ p ∈ S, qBallAmp M T s p ^ 2 := by
  classical
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  set S := hfin.toFinset
  have hsum (f : (Fin n → ℤ) × (Fin n → ℤ) → ℝ) :
      (∑' p, (if ‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d then
        (gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)) ^ 2
        else 0) * f p) = ∑ p ∈ S, qBallAmp M T s p ^ 2 * f p := by
    rw [tsum_eq_sum (s := S) fun p hp => by
      have hnot : ¬ (‖toVecℤ p.1‖ ≤ Ru ∧ ‖toVecℤ p.2‖ ≤ (M : ℝ) * d) := fun h =>
        hp (hfin.mem_toFinset.mpr h)
      simp [hnot]]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem := hfin.mem_toFinset.mp hp
    simp [qBallAmp, hmem.1, hmem.2]
  unfold bddBallQuantumFailMass
  dsimp only
  simpa only [mul_one] using congrArg₂ (· / ·) (hsum fun p => failProb p.1 p.2) (hsum fun _ => 1)

/-- `bddBallQuantumFailMass` is nonnegative whenever `failProb` is nonnegative on the ball. -/
theorem bddBallQuantumFailMass_nonneg {n : ℕ} (M : ℕ) (T s Ru d : ℝ)
    {failProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    (h0 : ∀ u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d → 0 ≤ failProb u z) :
    0 ≤ bddBallQuantumFailMass M T s Ru d failProb := by
  rw [bddBallQuantumFailMass_eq_finset_div]
  exact div_nonneg
    (Finset.sum_nonneg fun p hp =>
      mul_nonneg (sq_nonneg _)
        (let ⟨hu, hz⟩ := (finite_truncatedGaussianBall (n := n) M Ru d).mem_toFinset.mp hp
         h0 p.1 p.2 hu hz))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `bddBallQuantumFailMass` is at most `1` whenever `failProb ≤ 1` on the ball. -/
theorem bddBallQuantumFailMass_le_one {n : ℕ} (M : ℕ) (T s Ru d : ℝ)
    {failProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    (h1 : ∀ u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d → failProb u z ≤ 1) :
    bddBallQuantumFailMass M T s Ru d failProb ≤ 1 := by
  rw [bddBallQuantumFailMass_eq_finset_div]
  exact div_le_one_of_le₀
    (Finset.sum_le_sum fun p hp => by
      obtain ⟨hu, hz⟩ := (finite_truncatedGaussianBall (n := n) M Ru d).mem_toFinset.mp hp
      exact mul_le_of_le_one_right (sq_nonneg _) (h1 p.1 p.2 hu hz))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem tsum_toReal_mul_bddBallQuantumFailMass_le {α : Type*} {n : ℕ}
    (μ : PMF α) (M : ℕ) (T s Ru d : ℝ)
    (failProb : α → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) {δ_bdd : ℝ} (hδ : 0 ≤ δ_bdd)
    (h0 : ∀ a u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d → 0 ≤ failProb a u z)
    (h1 : ∀ a u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d → failProb a u z ≤ 1)
    (hfail : ∀ u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      (∑' a, (μ a).toReal * failProb a u z) ≤ δ_bdd) :
    (∑' a, (μ a).toReal * bddBallQuantumFailMass M T s Ru d (failProb a)) ≤ δ_bdd := by
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  set S := hfin.toFinset
  let w (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ := qBallAmp M T s p ^ 2
  set Z : ℝ := ∑ p ∈ S, w p
  rcases S.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · have hzero (a : α) : bddBallQuantumFailMass M T s Ru d (failProb a) = 0 := by
      rw [bddBallQuantumFailMass_eq_finset_div]; simp [show hfin.toFinset = ∅ from hE]
    simpa [hzero] using hδ
  · have hZ : 0 < Z := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨p₀, hp₀, sq_pos_of_pos (mul_pos (gaussianWeight_pos _ _) (gaussianWeight_pos _ _))⟩
    have hsum_p (p : (Fin n → ℤ) × (Fin n → ℤ)) (hp : p ∈ S) :
        Summable fun a => (μ a).toReal * (w p * failProb a p.1 p.2) := by
      obtain ⟨hu, hz⟩ := hfin.mem_toFinset.mp hp
      exact PMF.summable_toReal_mul_of_abs_le μ _ (C := w p) fun a _ =>
        (abs_of_nonneg (mul_nonneg (sq_nonneg _) (h0 a p.1 p.2 hu hz))).trans_le
          (mul_le_of_le_one_right (sq_nonneg _) (h1 a p.1 p.2 hu hz))
    have hrew (a : α) :
        (μ a).toReal * bddBallQuantumFailMass M T s Ru d (failProb a) =
          (∑ p ∈ S, (μ a).toReal * (w p * failProb a p.1 p.2)) / Z := by
      rw [bddBallQuantumFailMass_eq_finset_div, ← mul_div_assoc, Finset.mul_sum]
    simp_rw [hrew]
    rw [tsum_div_const, Summable.tsum_finsetSum hsum_p, div_le_iff₀ hZ]
    calc ∑ p ∈ S, ∑' a, (μ a).toReal * (w p * failProb a p.1 p.2)
        = ∑ p ∈ S, w p * ∑' a, (μ a).toReal * failProb a p.1 p.2 :=
          Finset.sum_congr rfl fun p _ => by
            simp_rw [mul_left_comm ((μ _).toReal) (w p)]
            exact tsum_mul_left
      _ ≤ ∑ p ∈ S, w p * δ_bdd := Finset.sum_le_sum fun p hp => by
            obtain ⟨hu, hz⟩ := hfin.mem_toFinset.mp hp
            exact mul_le_mul_of_nonneg_left (hfail p.1 p.2 hu hz) (sq_nonneg _)
      _ = δ_bdd * Z := by rw [← Finset.sum_mul, mul_comm]

private theorem tsum_toReal_mul_sqrt_bddBallQuantumFailMass_le {α : Type*} {n : ℕ}
    (μ : PMF α) (M : ℕ) (T s Ru d : ℝ)
    (failProb : α → (Fin n → ℤ) → (Fin n → ℤ) → ℝ) {δ_bdd : ℝ}
    (h0 : ∀ a u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d → 0 ≤ failProb a u z)
    (h1 : ∀ a u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d → failProb a u z ≤ 1)
    (hfail : ∀ u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      (∑' a, (μ a).toReal * failProb a u z) ≤ δ_bdd) :
    (∑' a, (μ a).toReal * √(bddBallQuantumFailMass M T s Ru d (failProb a))) ≤ √δ_bdd := by
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  rcases hfin.toFinset.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · have hzero (a : α) : bddBallQuantumFailMass M T s Ru d (failProb a) = 0 := by
      rw [bddBallQuantumFailMass_eq_finset_div]; simp [show hfin.toFinset = ∅ from hE]
    simp [hzero, Real.sqrt_nonneg]
  · obtain ⟨hu₀, hz₀⟩ := hfin.mem_toFinset.mp hp₀
    have hδ : 0 ≤ δ_bdd :=
      (tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (h0 a p₀.1 p₀.2 hu₀ hz₀)).trans
        (hfail p₀.1 p₀.2 hu₀ hz₀)
    exact (PMF.tsum_mul_sqrt_le_sqrt_tsum μ 1
      (fun a => bddBallQuantumFailMass_nonneg M T s Ru d (h0 a))
      (fun a => bddBallQuantumFailMass_le_one M T s Ru d (h1 a))).trans
      (Real.sqrt_le_sqrt
        (tsum_toReal_mul_bddBallQuantumFailMass_le μ M T s Ru d failProb hδ h0 h1 hfail))

/-- **Pool-reuse `CloseTo` averaging bound for quantum-oracle `regevDGSNextPool`**: if each
`(pool, coins)` compiled quantum step has error `ε_base + √2 * √(bddBallQuantumFailMass ...)` and
the expected quantum failure probability over `(pool, coins)` is at most `δ_bdd` at every ball
point, then `poolSize`-fold pool reuse achieves `CloseTo` error `poolSize * (ε_base + √2 * √δ_bdd)`.
-/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches QuantumDGSPool)
theorem closeTo_bind_regevDGSNextPool_of_quantum_failProb {n : ℕ}
    (μ_pool : PMF (List (List ℤ))) (ν_ideal : PMF (List ℤ)) (poolSize : ℕ)
    (coinLen : List (List ℤ) → ℕ)
    (width : List (List ℤ) → List Bool → ℕ)
    (gates : List (List ℤ) → List Bool → List GateCode)
    (decodeInst : AffineShiftInstance)
    {M : ℕ} {T s Ru d ε_base δ_bdd : ℝ}
    {failProb : List (List ℤ) → List Bool → (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    (hε : 0 ≤ ε_base)
    (h0 : ∀ pool coins u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      0 ≤ failProb pool coins u z)
    (h1 : ∀ pool coins u z, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      failProb pool coins u z ≤ 1)
    (hrun : ∀ pool ∈ μ_pool.support, ∀ coins ∈ (BitString.uniformList (coinLen pool)).support,
      CloseTo
        (measureOut
          ((Circuit.ofCodes (width pool coins) (gates pool coins)).run
            (inputState (width pool coins) []))
          (Circuit.norm_run _ _)
          (fun y => qftDualDecodeCoordsBits decodeInst (List.ofFn y)))
        ν_ideal
        (ENNReal.ofReal
          (ε_base + √2 * √(bddBallQuantumFailMass M T s Ru d (failProb pool coins)))))
    (hfail : ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      (∑' p : List (List ℤ) × List Bool,
        ((μ_pool.bind fun pool => (BitString.uniformList (coinLen pool)).map (pool, ·)) p).toReal *
          failProb p.1 p.2 u z) ≤ δ_bdd) :
    CloseTo (μ_pool.bind (regevDGSNextPool poolSize coinLen width gates decodeInst))
      ((PMF.iid ν_ideal poolSize).map List.ofFn)
      (ENNReal.ofReal ((poolSize : ℝ) * (ε_base + √2 * √δ_bdd))) :=
  closeTo_bind_regevDGSNextPool_of_sqrt_mass μ_pool ν_ideal poolSize coinLen width gates decodeInst
    hε (fun pool coins => bddBallQuantumFailMass M T s Ru d (failProb pool coins))
    (fun pool coins => bddBallQuantumFailMass_le_one M T s Ru d (h1 pool coins)) hrun
    (tsum_toReal_mul_sqrt_bddBallQuantumFailMass_le
      (μ_pool.bind fun pool => (BitString.uniformList (coinLen pool)).map (pool, ·))
      M T s Ru d (fun p => failProb p.1 p.2) (fun p => h0 p.1 p.2) (fun p => h1 p.1 p.2) hfail)

private theorem ofFn_affineShiftModPow2Bits_encBallPair {n M t : ℕ}
    (B₀ : Matrix (Fin n) (Fin n) ℤ) (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    List.ofFn (BitString.ofList (n * t)
      (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
        (List.ofFn (encBallPair n t p)))) =
      encodeVecModPow2 (affineLatticeShift B₀ M (2 ^ t) p.1 p.2) := by
  rw [BitString.ofFn_ofList (by simp), ofFn_encBallPair, ← encodeVecModPow2_affineShiftVec,
    affineShiftVec_ofMatrix_intCast]
  rfl

private theorem embedState_truncatedLatticeGaussianVec_eq {n M t W : ℕ}
    (B₀ : Matrix (Fin n) (Fin n) ℤ) (T s Ru d : ℝ) (hW : (n + n) * t + n * t ≤ W) :
    let hf := finite_truncatedGaussianBall (n := n) M Ru d
    let inst : AffineShiftInstance := ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
    embedState (blockEmb 0 (by omega : 0 + n * t ≤ W)) (inputState W [])
        (truncatedLatticeGaussianVec B₀ M t T s Ru d) =
      (Circuit.ofCodes W (relocateRevCodes t n ((n + n) * t))).eval
        (∑ p ∈ hf.toFinset,
          ((gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) : ℝ) : ℂ) •
            ket (inputState W (List.ofFn (0 : BitString ((n + n) * t)) ++
              List.ofFn (BitString.ofList (n * t)
                (affineShiftModPow2Bits inst (List.ofFn (encBallPair n t p))))))) := by
  intro hf inst
  have hnt : 0 + n * t ≤ W := by omega
  rw [truncatedLatticeGaussianVec_eq_sum_ket B₀ M t T s Ru d hf.toFinset fun _ => hf.mem_toFinset,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul, Circuit.eval_ofCodes_ket
      (isClassical_relocateRevCodes (Nat.mul_le_mul_right t (Nat.le_add_left n n)) (by omega)),
    ofFn_affineShiftModPow2Bits_encBallPair,
    show List.ofFn (0 : BitString ((n + n) * t)) = List.replicate ((n + n) * t) false from
      List.ofFn_const _ false,
    classicalRun_relocateRevCodes (Nat.mul_le_mul_right t (Nat.le_add_left n n)) (by omega)
      (by simp), ofFn_getD_blockRevIdx_encodeVecModPow2, embedState_ket,
    glue_blockEmb_inputState hnt [] rfl, List.nil_append]

private theorem injOn_affineShiftModPow2Bits_ball {n M t : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hB₀ : B₀.det ≠ 0) (hM : 0 < M) {Ru d : ℝ} (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    let inst : AffineShiftInstance := ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
    Set.InjOn
      (fun p : (Fin n → ℤ) × (Fin n → ℤ) => BitString.ofList (n * t)
        (affineShiftModPow2Bits inst (List.ofFn (encBallPair n t p))))
      (finite_truncatedGaussianBall (n := n) M Ru d).toFinset := by
  intro inst p₁ h₁ p₂ h₂ heq
  have hsh := (finite_truncatedGaussianBall (n := n) M Ru d).coe_toFinset ▸
    injOn_affineLatticeShift hB₀ hM hd hnoWrap
  dsimp only at heq
  have hbits : encodeVecModPow2 (affineLatticeShift B₀ M (2 ^ t) p₁.1 p₁.2) =
      encodeVecModPow2 (affineLatticeShift B₀ M (2 ^ t) p₂.1 p₂.2) := by
    rw [← ofFn_affineShiftModPow2Bits_encBallPair B₀ p₁,
      ← ofFn_affineShiftModPow2Bits_encBallPair B₀ p₂, heq]
  exact hsh h₁ h₂ <| funext fun i => by
    simpa only [encodeVecModPow2, Cslib.Matrix.ofBinary_toBinary, Matrix.of_apply] using
      congrArg (fun w => Cslib.Matrix.ofBinary n 1 t w i 0) hbits

private theorem norm_eval_coherentAffineQFTCodes_quantum_ball_sub_le {n M t uOff outOff wU W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M)
    (hu : (n + n) * t + n * t ≤ uOff) (hm : n * t ≤ wU)
    (hout : outOff + (n + n) * t ≤ wU) (hW : uOff + wU ≤ W)
    {F gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed wU)
    (hF : ∀ (x : BitString ((n + n) * t)) (y : BitString (n * t)),
      (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList (n * t)
            (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))))))
    {T s Ru d : ℝ} (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    let inst : AffineShiftInstance := ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
    let G := coherentUncomputeCodes ((n + n) * t) (n * t) uOff outOff gs
    let C := coherentAffineQFTCodes t n ((n + n) * t) F G
    ‖(Circuit.ofDyadicCodes W C).eval
        (normalize (∑ p ∈ (finite_truncatedGaussianBall (n := n) M Ru d).toFinset,
          ((gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) : ℝ) : ℂ) •
            ket (inputState W (encodeVecModPow2 (fun i => (p.1 i : ZMod (2 ^ t))) ++
              encodeVecModPow2 (fun i => (p.2 i : ZMod (2 ^ t))))))) -
      (Circuit.ofDyadicCodes W (qftNDCodes t n)).eval
        (embedState (blockEmb 0 (by omega : 0 + n * t ≤ W)) (inputState W [])
          (normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d)))‖ ≤
      √2 * √(bddBallQuantumFailMass M T s Ru d fun (u z : Fin n → ℤ) =>
        let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
          encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t)))
        uncomputeFailProb wU ((n + n) * t) outOff hout gs
          (affineShiftModPow2Bits inst encPair) (BitString.ofList ((n + n) * t) encPair)) := by
  intro inst G C
  set Ball := (finite_truncatedGaussianBall (n := n) M Ru d).toFinset
  let f (p : (Fin n → ℤ) × (Fin n → ℤ)) : BitString (n * t) :=
    BitString.ofList (n * t) (affineShiftModPow2Bits inst (List.ofFn (encBallPair n t p)))
  rw [bddBallQuantumFailMass_eq_finset_div]
  simp_rw [← ofFn_encBallPair, BitString.ofList_ofFn]
  refine norm_eval_normalize_ball_sub_le hB₀ hM (by omega) (by omega) C hd hnoWrap
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (uncomputeFailProb_nonneg ..))
    (le_of_eq ?_)
  rw [embedState_truncatedLatticeGaussianVec_eq B₀ T s Ru d (by omega),
    show C = coherentAffineQFTCodes t n ((n + n) * t) F G from rfl,
    ofDyadicCodes_coherentAffineQFTCodes, ← Circuit.ofCodes_append, Circuit.eval_append,
    ← map_sub, Circuit.norm_eval, Circuit.eval_append, ← map_sub, Circuit.norm_eval]
  simp_rw [show ∀ p, inputState W (List.ofFn (encBallPair n t p)) =
    inputState W (List.ofFn (encBallPair n t p) ++ List.ofFn (0 : BitString (n * t))) from
    fun p => by
      rw [show List.ofFn (0 : BitString (n * t)) = List.replicate (n * t) false from
        List.ofFn_const _ false, inputState_append_replicate_false]]
  refine (norm_eval_forward_coherentUncomputeCodes_sub_eq hu hm hout hW hgs Ball
    (encBallPair n t) f (injOn_affineShiftModPow2Bits_ball hB₀ hM hd hnoWrap)
    (fun p _ => by simpa [f] using hF (encBallPair n t p) 0)
    (fun p => (qBallAmp M T s p : ℂ))).trans (congrArg (√2 * √·)
    (Finset.sum_congr rfl fun p _ => ?_))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, f, qBallAmp]
  rw [BitString.ofFn_ofList (by
    simp only [length_affineShiftModPow2Bits, inst, RowTable.numRows_ofMatrix])]

private theorem exists_regevQuantumOracleCoreCodes {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {wU outOffU : α → ℕ} {gU : α → List GateCode}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hwU : ComputableInPolyTime wU enc encUnary)
    (houtOffU : ComputableInPolyTime outOffU enc encUnary)
    (hgU : ComputableInPolyTime gU enc (encList encGateCode))
    (hmU : ∀ a, (inst a).basis.numRows * (inst a).bitWidth ≤ wU a)
    (houtU : ∀ a, outOffU a +
      ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth ≤ wU a)
    (hgUWF : ∀ a, ∀ g ∈ gU a, g.WellFormed (wU a)) :
    ∃ (w : α → ℕ) (C : α → List DyadicGateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encDyadicGateCode) ∧
      (∀ a, ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth +
        (inst a).basis.numRows * (inst a).bitWidth ≤ w a) ∧
      (∀ a, ∀ g ∈ C a, g.WellFormed (w a)) ∧
      ∀ (a : α) {n t M : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ}
        (hinst_eq : inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩)
        (hB₀ : B₀.det ≠ 0) {T s Ru d R δ : ℝ},
        0 < T → ∀ (hs : 0 < s), 0 ≤ Ru → 0 ≤ d →
        2 * d < minimum (intLattice B₀) →
        2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
        0 ≤ R → 0 ≤ δ → δ < 1 / 2 → R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
        ∀ W, w a ≤ W → ∀ {ψ : Qubits W} (hψ : ‖ψ‖ = 1),
          letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
          letI : DiscreteTopology
              (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
            discreteTopology_dualSubmodule (intLattice B₀)
          have hout' : outOffU a + (n + n) * t ≤ wU a := by
            simpa only [hinst_eq, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] using
              houtU a
          CloseTo
            (measureOut ((Circuit.ofDyadicCodes W (C a)).eval ψ)
              (by rw [Circuit.norm_eval, hψ])
              (fun y => qftDualDecode B₀ hB₀ M (2 ^ t)
                (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
            (discreteGaussian
              (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
              (1 / (√2 * s)) (by positivity) 0)
            (ENNReal.ofReal (‖ψ - productGaussianInputState n t W T ((M : ℝ) * s)‖ +
              2 * qftTruncationExpBound B₀ M (2 ^ t) T s Ru d +
              qftDualSamplingExpBound B₀ M (2 ^ t) T s R δ +
              √2 * √(bddBallQuantumFailMass M T s Ru d fun (u z : Fin n → ℤ) =>
                let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
                  encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t)))
                uncomputeFailProb (wU a) ((n + n) * t) (outOffU a) hout' (gU a)
                  (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ encPair)
                  (BitString.ofList ((n + n) * t) encPair)))) := by
  obtain ⟨wF, F, -, hwF, hF, hleF, -, hclsF, hFket⟩ := exists_reversibleXorFamily_param
    (n := fun a => ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth)
    (m := fun a => (inst a).basis.numRows * (inst a).bitWidth) (by polytime) (by polytime)
    (F := fun p => affineShiftModPow2Bits (inst p.1) p.2)
    (computableInPolyTime_affineShiftModPow2Bits.comp (ComputableInPolyTime.prod
      (hinst.comp (ComputableInPolyTime.fst enc encBits)) (ComputableInPolyTime.snd enc encBits)))
  let G (a : α) : List GateCode := coherentUncomputeCodes
    (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth)
    ((inst a).basis.numRows * (inst a).bitWidth) (wF a) (outOffU a) (gU a)
  have hG : ComputableInPolyTime G enc (encList encGateCode) :=
    computableInPolyTime_coherentUncomputeCodes (by polytime) (by polytime) hwF houtOffU hgU
  refine ⟨fun a => wF a + wU a,
    fun a => coherentAffineQFTCodes (inst a).bitWidth (inst a).basis.numRows
      (((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth) (F a) (G a),
    by polytime,
    computableInPolyTime_coherentAffineQFTCodes (by polytime) (by polytime) (by polytime) hF hG,
    fun a => (hleF a).trans (Nat.le_add_right _ _),
    fun a => wellFormed_coherentAffineQFTCodes_of_wellFormed
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      ((hleF a).trans (Nat.le_add_right _ _))
      (fun g hg => ((hclsF a).mono (Nat.le_add_right _ _) g hg).2)
      (wellFormed_coherentUncomputeCodes (hleF a) (hmU a) (houtU a) le_rfl (hgUWF a)), ?_⟩
  intro a n t M B₀ hinst_eq hB₀ T s Ru d R₀ δ hT hs hRu hd0 hd hnoWrap hR hδ0 hδ1 hM W hW ψ hψ hout'
  have hMpos : 0 < M :=
    (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B₀)⁻¹) hδ0])
  have hu : (n + n) * t + n * t ≤ wF a := by
    simpa only [hinst_eq, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] using hleF a
  have hF' : ∀ (x : BitString ((n + n) * t)) (y : BitString (n * t)),
      (Circuit.ofCodes W (F a)).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++ List.ofFn (y + BitString.ofList (n * t)
          (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))))) := by
    have hFa := hFket a W ((Nat.le_add_right _ _).trans hW)
    dsimp only at hFa
    clear hout'
    generalize inst a = I at hFa hinst_eq
    subst hinst_eq
    exact hFa
  simpa only [G, hinst_eq, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] using
    closeTo_measureOut_qftDualDecode_of_ball_sub_le hB₀ (by dsimp only at hW; omega)
      hT hs hRu hd0 hd hnoWrap hR hδ0 hδ1 hM
      (norm_eval_coherentAffineQFTCodes_quantum_ball_sub_le hB₀ hMpos hu
        (by simpa only [hinst_eq, RowTable.numRows_ofMatrix] using hmU a) hout' hW (hgUWF a)
        hF' hd hnoWrap) hψ

/-- **Uniform polynomial-time compiled native `GateCode` primal quantum BDD-to-DGS step with
coherent quantum uncomputation**: replaces classical `bennettXorCodesSwapped` in
`exists_regevQuantumStepCompiledPrimal_of_prep` with `Cslib.Quantum.coherentUncomputeCodes`
around an arbitrary well-formed unitary `GateCode` BDD circuit family `(wU, outOffU, gU)`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevQuantumStepCompiled)
theorem exists_regevQuantumOracleStepCompiledPrimal_of_prep {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance}
    {wU outOffU : α → ℕ} {gU : α → List GateCode}
    {wPrep : α → ℕ} {prep : α → List DyadicGateCode} {invEps : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hwU : ComputableInPolyTime wU enc encUnary)
    (houtOffU : ComputableInPolyTime outOffU enc encUnary)
    (hgU : ComputableInPolyTime gU enc (encList encGateCode))
    (hmU : ∀ a, (inst a).basis.numRows * (inst a).bitWidth ≤ wU a)
    (houtU : ∀ a, outOffU a +
      ((inst a).basis.numRows + (inst a).basis.numRows) * (inst a).bitWidth ≤ wU a)
    (hgUWF : ∀ a, ∀ g ∈ gU a, g.WellFormed (wU a))
    (hwPrep : ComputableInPolyTime wPrep enc encUnary)
    (hprep : ComputableInPolyTime prep enc (encList encDyadicGateCode))
    (hprepWF : ∀ a, ∀ g ∈ prep a, g.WellFormed (wPrep a))
    (hinvEps : ComputableInPolyTime invEps enc encUnary) :
    ∃ (w : α → ℕ) (G : α → List GateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime G enc (encList encGateCode) ∧
      (∀ a, wPrep a + 1 ≤ w a ∧
        ((inst a).basis.numRows + (inst a).basis.numRows) * (inst a).bitWidth +
          (inst a).basis.numRows * (inst a).bitWidth + 1 ≤ w a) ∧
      (∀ a, ∀ g ∈ G a, g.WellFormed (w a)) ∧
      ∀ (a : α) {n t M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
        (hinst_eq : inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B⟩)
        (hB : B.det ≠ 0),
        (n + n) * t ≤ wPrep a →
        ∀ {T s' Ru d R δ ε_prep ε_comp : ℝ},
          0 < T → ∀ (hs' : 0 < s'), 0 ≤ Ru → 0 ≤ d →
          let B₀ := scaledDualBasis B
          let s₀ := |(B.det : ℝ)| / (√2 * s')
          2 * d < minimum (intLattice B₀) →
          2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
          0 ≤ R → 0 ≤ δ → δ < 1 / 2 →
          R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
          ‖(Circuit.ofDyadicCodes (wPrep a) (prep a)).run (inputState (wPrep a) []) -
            productGaussianInputState n t (wPrep a) T ((M : ℝ) * s₀)‖ ≤ ε_prep →
          1 ≤ (invEps a : ℝ) * ε_comp →
          ∀ W, w a ≤ W →
            have hout' : outOffU a + (n + n) * t ≤ wU a := by
              simpa only [hinst_eq, RowTable.numRows_ofMatrix] using houtU a
            CloseTo
              (measureOut ((Circuit.ofCodes W (G a)).run (inputState W []))
                (Circuit.norm_run _ _)
                (fun y => qftDualDecodeCoordsBits
                  ⟨t, (M : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩ (List.ofFn y)))
              ((discreteGaussian (intLattice B) s' hs' 0).map
                fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
              (ENNReal.ofReal (ε_comp + ε_prep +
                2 * qftTruncationExpBound B₀ M (2 ^ t) T s₀ Ru d +
                qftDualSamplingExpBound B₀ M (2 ^ t) T s₀ R δ +
                √2 * √(bddBallQuantumFailMass M T s₀ Ru d fun (u z : Fin n → ℤ) =>
                  let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
                    encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t)))
                  uncomputeFailProb (wU a) ((n + n) * t) (outOffU a) hout' (gU a)
                    (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ encPair)
                    (BitString.ofList ((n + n) * t) encPair)))) := by
  let dualInst (a : α) : AffineShiftInstance :=
    ⟨(inst a).bitWidth, (inst a).scale, scaledDualIntTable (inst a).basis⟩
  have htab (a : α) : scaledDualIntTable (inst a).basis =
      RowTable.ofMatrix (scaledDualBasis (Matrix.of fun i j => (inst a).basis.entry i.val j.val)) :=
    scaledDualIntTable_of_entry (T := (inst a).basis) rfl
      (B := Matrix.of fun i j => (inst a).basis.entry i.val j.val) fun _ _ => rfl
  obtain ⟨wCore, core, hwCore, hcore, hleCore, hWFCore, hsemCore⟩ :=
    exists_regevQuantumOracleCoreCodes (inst := dualInst) (by polytime [dualInst]) hwU houtOffU hgU
      (fun a => by simpa only [dualInst, htab a, RowTable.numRows_ofMatrix] using hmU a)
      (fun a => by simpa only [dualInst, htab a, RowTable.numRows_ofMatrix,
        RowTable.numCols_ofMatrix] using houtU a) hgUWF
  obtain ⟨w, G, hw, hG, hle, hWF, hsem⟩ := exists_regevStepCompiledPrimal_of_core (inst := inst)
    hwCore hcore (fun a => by
      simpa only [dualInst, htab a, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] using
        hleCore a) hWFCore hwPrep hprep hprepWF hinvEps
  refine ⟨w, G, hw, hG, hle, hWF, fun a _ _ _ B hinst_eq hB hntP _ _ _ _ _ _ _ _ hT hs' hRu hd0
      hd hnoWrap hR hδ0 hδ1 hM hεp hεc W hW =>
    hsem a hB hntP hs' hR hδ0 (by positivity) hεp hεc
      (hsemCore a (by simp only [dualInst, hinst_eq, scaledDualIntTable_ofMatrix])
        (det_scaledDualBasis_ne_zero hB) hT
        (div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) (by positivity))
        hRu hd0 hd hnoWrap hR hδ0 hδ1 hM _ (le_max_right _ _) (Circuit.norm_run _ _)) W hW⟩

end CoherentQuantumStep

/-! ### 2. Deferred-Measurement `K`-Round `U_bdd` Circuit Compiler -/

section DeferredLiftCompiler

/-- Product encoding of a `QuantumDGSRound` paired with its classical coin tape. -/
abbrev encQRoundCoins {α : Type} (encCtx : α ↪ List Bool) :
    (QuantumDGSRound α × List Bool) ↪ List Bool :=
  encProd (QuantumDGSRound.enc α encCtx) encBits

/-- Product encoding of a `(QuantumDGSRound, coin tape, round index)` triple used by the deferred
`q`-adic lifting circuit compiler. -/
abbrev encQRoundCoinIdx {α : Type} (encCtx : α ↪ List Bool) :
    ((QuantumDGSRound α × List Bool) × ℕ) ↪ List Bool :=
  encProd (encQRoundCoins encCtx) encUnary

/-- Round-`i` LWE solver coin slice extracted from the concatenated per-round coin tape `coins`. -/
@[expose] def quantumLiftCoinLWE {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (bSamp : QuantumDGSRound α → ℕ) (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    (i : ℕ) : List Bool :=
  (BitString.listBlock (bSamp ⟨a, k, pool⟩ + O.coinLen a) coins i).drop (bSamp ⟨a, k, pool⟩)

/-- Round-`i` quantum-oracle register width in the deferred-measurement `q`-adic lifting circuit. -/
@[expose] def quantumLiftRoundWidth {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (bSamp : QuantumDGSRound α → ℕ) (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    (i : ℕ) : ℕ :=
  O.width (a, quantumLiftCoinLWE O bSamp a k pool coins i)

/-- Decoded responses from rounds `0, ..., idx - 1` extracted from the deferred-measurement wire
prefix `bits`. -/
@[expose] def quantumLiftResps {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (bSamp : QuantumDGSRound α → ℕ) (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    (idx : ℕ) (bits : List Bool) : List (List ℤ) :=
  let inp := cfg a
  let nt := inp.basisB.numRows * (regevStepParams (roundStepInput inp k)).bitWidth
  (List.range idx).map fun j =>
    decodeSecretFixed inp.basisB.numRows inp.modulus
      (bits.drop (deferredRoundOffset nt (quantumLiftRoundWidth O bSamp a k pool coins) j +
        O.outOff (a, quantumLiftCoinLWE O bSamp a k pool coins j)))

/-- Classical query-preparation bit function for round `i` of deferred-measurement `q`-adic
lifting. -/
@[expose] def quantumLiftPrepBits {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (evalSamp : (List (List ℤ) × RegevTorusInput) → List Bool → List (List ℕ × ℕ))
    (bSamp : QuantumDGSRound α → ℕ) (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    (i : ℕ) (bits : List Bool) : List Bool :=
  let inp := cfg a
  let p := regevStepParams (roundStepInput inp k)
  let nt := inp.basisB.numRows * p.bitWidth
  let cSamp :=
    (BitString.listBlock (bSamp ⟨a, k, pool⟩ + O.coinLen a) coins i).take (bSamp ⟨a, k, pool⟩)
  let t₀ := unscaleTargetVec inp.basisB
    (qftGridTargetOfBits inp.basisB.numRows p.bitWidth (p.gridScale : ℤ) (bits.take nt))
  let ti := qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀
    (quantumLiftResps O bSamp a k pool coins i bits)
  let samps := evalSamp (BitString.listBlock inp.sampleCount pool i,
    RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
      (inp.alphaSq / 2) inp.noiseBits ti) cSamp
  packTorusSamplesFixed inp.basisB.numRows inp.modulus (gridDepth a) inp.sampleCount samps

/-- Classical post-processing bit function after `K` deferred rounds: reconstructs the dual
coordinate vector via `qAdicFinish`, scales to `scaledDualIntTable inp.basisB`, and runs
`bddUncomputeBits` to produce the `((n + n) * t)`-bit uncomputation word. -/
@[expose] def quantumLiftPostBits {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (bSamp : QuantumDGSRound α → ℕ) (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    (bits : List Bool) : List Bool :=
  let inp := cfg a
  let p := regevStepParams (roundStepInput inp k)
  let nt := inp.basisB.numRows * p.bitWidth
  let K := dualLiftRounds inp.basisB inp.maxDualDistSq
  let t₀ := unscaleTargetVec inp.basisB
    (qftGridTargetOfBits inp.basisB.numRows p.bitWidth (p.gridScale : ℤ) (bits.take nt))
  let dualC := qAdicFinish inp.modulus (intTableDualBasis inp.basisB) t₀
    (quantumLiftResps O bSamp a k pool coins K bits)
  let v := if detIntTable inp.basisB = 0 then List.replicate inp.basisB.numRows 0
    else intTableMulVec (scaledDualIntTable inp.basisB) dualC
  bddUncomputeBits (roundDecodeInst inp k) (fun _ => v) (bits.take nt)

section LiftCompilerPolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary
  IntTable.enc RatTable.enc BDDInput.enc RegevTorusInput.enc QuantumDGSInput.enc
  RegevStepInput.enc RegevStepParams.enc encAffineShiftInstance encGateCode encDeferredRound

/-- Polynomial-time certificate for extracting the round-`i` LWE coin slice `quantumLiftCoinLWE`. -/
theorem computableInPolyTime_quantumLiftCoinLWE {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    {bSamp : QuantumDGSRound α → ℕ}
    (hbSamp : ComputableInPolyTime bSamp (QuantumDGSRound.enc α encCtx) encUnary) :
    ComputableInPolyTime
      (fun p : (QuantumDGSRound α × List Bool) × ℕ =>
        quantumLiftCoinLWE O bSamp p.1.1.ctx p.1.1.round p.1.1.pool p.1.2 p.2)
      (encQRoundCoinIdx encCtx) encBits := by
  let eR := QuantumDGSRound.enc α encCtx
  let eS := encQRoundCoins encCtx
  have hrc : ComputableInPolyTime (fun r : QuantumDGSRound α => bSamp r + O.coinLen r.ctx)
      eR encUnary :=
    unary_add' hbSamp
      (O.hcoinLen.comp (QuantumDGSRound.enc_ctx_polyTime α encCtx (id' (encIn := eR))))
  have _ := hrc.comp ((fst eR encBits).comp (fst eS encUnary))
  have _ := hbSamp.comp ((fst eR encBits).comp (fst eS encUnary))
  realize_ppt [quantumLiftCoinLWE, BitString.listBlock, encQRoundCoinIdx, encQRoundCoins]

/-- Shared polynomial-time certificates for `quantumLiftRoundWidth` and `deferredRoundOffset` in
the `q`-adic lifting deferred-measurement layout. -/
theorem computableInPolyTime_quantumLiftRoundOffset {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    {bSamp : QuantumDGSRound α → ℕ}
    (hbSamp : ComputableInPolyTime bSamp (QuantumDGSRound.enc α encCtx) encUnary) :
    ComputableInPolyTime
      (fun p : (QuantumDGSRound α × List Bool) × ℕ =>
        quantumLiftRoundWidth O bSamp p.1.1.ctx p.1.1.round p.1.1.pool p.1.2 p.2)
      (encQRoundCoinIdx encCtx) encUnary ∧
    ComputableInPolyTime
      (fun p : (QuantumDGSRound α × List Bool) × ℕ =>
        deferredRoundOffset ((cfg p.1.1.ctx).basisB.numRows *
          (regevStepParams (roundStepInput (cfg p.1.1.ctx) p.1.1.round)).bitWidth)
          (quantumLiftRoundWidth O bSamp p.1.1.ctx p.1.1.round p.1.1.pool p.1.2) p.2)
      (encQRoundCoinIdx encCtx) encUnary := by
  let eR := QuantumDGSRound.enc α encCtx
  let eS := encQRoundCoins encCtx
  let eSI := encQRoundCoinIdx encCtx
  have haSI := QuantumDGSRound.enc_ctx_polyTime α encCtx ((fst eR encBits).comp (fst eS encUnary))
  have hrW : ComputableInPolyTime
      (fun p : (QuantumDGSRound α × List Bool) × ℕ =>
        quantumLiftRoundWidth O bSamp p.1.1.ctx p.1.1.round p.1.1.pool p.1.2 p.2)
      eSI encUnary := O.hwidth.comp (haSI.prod (computableInPolyTime_quantumLiftCoinLWE O hbSamp))
  have hinpR := hcfg.comp (QuantumDGSRound.enc_ctx_polyTime α encCtx (id' (encIn := eR)))
  have hnt : ComputableInPolyTime (fun r : QuantumDGSRound α =>
      (cfg r.ctx).basisB.numRows * (regevStepParams (roundStepInput (cfg r.ctx) r.round)).bitWidth)
      eR encUnary :=
    unary_mul' (IntTable.enc_numRows_polyTime (QuantumDGSInput.enc_basisB_polyTime hinpR))
      (RegevStepParams.enc_bitWidth_polyTime (computableInPolyTime_regevStepParams.comp
        (computableInPolyTime_roundStepInput.comp
          (hinpR.prod (QuantumDGSRound.enc_round_polyTime α encCtx (id' (encIn := eR)))))))
  exact ⟨hrW, computableInPolyTime_deferredRoundOffset
    (hnt.comp ((fst eR encBits).comp (fst eS encUnary)))
    (hrW.comp (((fst eS encUnary).comp (fst (encProd eS encUnary) encUnary)).prod
      (snd (encProd eS encUnary) encUnary)))
    (snd eS encUnary)⟩

private theorem computableInPolyTime_quantumLiftResps {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    {bSamp : QuantumDGSRound α → ℕ}
    (hbSamp : ComputableInPolyTime bSamp (QuantumDGSRound.enc α encCtx) encUnary) :
    ComputableInPolyTime
      (fun q : ((QuantumDGSRound α × List Bool) × ℕ) × List Bool =>
        quantumLiftResps O bSamp q.1.1.1.ctx q.1.1.1.round q.1.1.1.pool q.1.1.2 q.1.2 q.2)
      (encProd (encQRoundCoinIdx encCtx) encBits) encDGSPool := by
  let eR := QuantumDGSRound.enc α encCtx
  let eS := encQRoundCoins encCtx
  let eSI := encQRoundCoinIdx encCtx
  let eQ := encProd eSI encBits
  have hrQ : ComputableInPolyTime
      (fun p : (((QuantumDGSRound α × List Bool) × ℕ) × List Bool) × ℕ => p.1.1.1.1)
      (encProd eQ encUnary) eR :=
    (fst eR encBits).comp ((fst eS encUnary).comp ((fst eSI encBits).comp (fst eQ encUnary)))
  have hctxQ := QuantumDGSRound.enc_ctx_polyTime α encCtx hrQ
  have hinpQ := hcfg.comp hctxQ
  have hsj : ComputableInPolyTime
      (fun p : (((QuantumDGSRound α × List Bool) × ℕ) × List Bool) × ℕ => (p.1.1.1, p.2))
      (encProd eQ encUnary) eSI :=
    ((fst eS encUnary).comp ((fst eSI encBits).comp (fst eQ encUnary))).prod (snd eQ encUnary)
  have hoffQ := unary_add'
    ((computableInPolyTime_quantumLiftRoundOffset hcfg O hbSamp).2.comp hsj)
    (O.houtOff.comp (hctxQ.prod ((computableInPolyTime_quantumLiftCoinLWE O hbSamp).comp hsj)))
  exact mapWithInput (unary_range' ((snd eS encUnary).comp (fst eSI encBits)))
    (computableInPolyTime_decodeSecretFixed
      (IntTable.enc_numRows_polyTime (QuantumDGSInput.enc_basisB_polyTime hinpQ))
      (QuantumDGSInput.enc_modulus_polyTime hinpQ)
      (bitsDropWithInput ((snd eSI encBits).comp (fst eQ encUnary)) hoffQ))

private theorem computableInPolyTime_t0OfBits {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc) :
    ComputableInPolyTime
      (fun p : QuantumDGSRound α × List Bool =>
        let inp := cfg p.1.ctx
        let pS := regevStepParams (roundStepInput inp p.1.round)
        unscaleTargetVec inp.basisB
          (qftGridTargetOfBits inp.basisB.numRows pS.bitWidth (pS.gridScale : ℤ)
            (p.2.take (inp.basisB.numRows * pS.bitWidth))))
      (encProd (QuantumDGSRound.enc α encCtx) encBits) (encList encRat) := by
  let eR := QuantumDGSRound.enc α encCtx
  have hinp := hcfg.comp (QuantumDGSRound.enc_ctx_polyTime α encCtx (fst eR encBits))
  have hpS : ComputableInPolyTime
      (fun p : QuantumDGSRound α × List Bool =>
        regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round))
      (encProd eR encBits) RegevStepParams.enc :=
    computableInPolyTime_regevStepParams.comp
      (computableInPolyTime_roundStepInput.comp
        (hinp.prod (QuantumDGSRound.enc_round_polyTime α encCtx (fst eR encBits))))
  have hbits : ComputableInPolyTime (fun p : QuantumDGSRound α × List Bool =>
      p.2.take ((cfg p.1.ctx).basisB.numRows *
        (regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round)).bitWidth))
      (encProd eR encBits) encBits :=
    bitsTakeWithInput (snd eR encBits)
      (unary_mul' (IntTable.enc_numRows_polyTime (QuantumDGSInput.enc_basisB_polyTime hinp))
        (RegevStepParams.enc_bitWidth_polyTime hpS))
  have hyInt : ComputableInPolyTime
      (fun p : QuantumDGSRound α × List Bool =>
        (List.range (cfg p.1.ctx).basisB.numRows).map fun i =>
          valMinAbsResidue (2 ^ (regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round)).bitWidth)
            (Cslib.Matrix.binaryEntry 1
              (regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round)).bitWidth
              (p.2.take ((cfg p.1.ctx).basisB.numRows *
                (regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round)).bitWidth)) i 0))
      (encProd eR encBits) (encList encIntBin) := by
    have _ := QuantumDGSInput.enc_basisB_polyTime hinp
    have _ := RegevStepParams.enc_bitWidth_polyTime hpS
    polytime
  have _ := rat_intCast
  have _ := rat_natCast
  have _ := computableInPolyTime_detIntTable
  have _ := QuantumDGSInput.enc_basisB_polyTime hinp
  have _ := RegevStepParams.enc_gridScale_polyTime hpS
  have hgrid : ComputableInPolyTime
      (fun p : QuantumDGSRound α × List Bool =>
        qftGridTargetOfBits (cfg p.1.ctx).basisB.numRows
          (regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round)).bitWidth
          ((regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round)).gridScale : ℤ)
          (p.2.take ((cfg p.1.ctx).basisB.numRows *
            (regevStepParams (roundStepInput (cfg p.1.ctx) p.1.round)).bitWidth)))
      (encProd eR encBits) (encList encRat) := by
    unfold qftGridTargetOfBits
    exact mapWithInput hyInt (by polytime)
  unfold unscaleTargetVec
  exact mapWithInput (unary_range' (IntTable.enc_numRows_polyTime
    (QuantumDGSInput.enc_basisB_polyTime hinp))) (by polytime)

/-- Polynomial-time certificate for `quantumLiftPrepBits`. -/
theorem computableInPolyTime_quantumLiftPrepBits {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    {evalSamp : (List (List ℤ) × RegevTorusInput) → List Bool → List (List ℕ × ℕ)}
    {bSamp : QuantumDGSRound α → ℕ}
    (hevalSamp : ComputableInPolyTime (fun p => evalSamp p.1 p.2)
      (encProd (encProd encDGSPool RegevTorusInput.enc) encBits) encLWESamples)
    (hbSamp : ComputableInPolyTime bSamp (QuantumDGSRound.enc α encCtx) encUnary) :
    ComputableInPolyTime
      (fun q : ((QuantumDGSRound α × List Bool) × ℕ) × List Bool =>
        quantumLiftPrepBits O evalSamp bSamp q.1.1.1.ctx q.1.1.1.round q.1.1.1.pool q.1.1.2 q.1.2
          q.2)
      (encProd (encQRoundCoinIdx encCtx) encBits) encBits := by
  let eR := QuantumDGSRound.enc α encCtx
  let eS := encQRoundCoins encCtx
  let eSI := encQRoundCoinIdx encCtx
  let eQ := encProd eSI encBits
  have hr : ComputableInPolyTime
      (fun q : ((QuantumDGSRound α × List Bool) × ℕ) × List Bool => q.1.1.1)
      eQ eR := (fst eR encBits).comp ((fst eS encUnary).comp (fst eSI encBits))
  have hctx := QuantumDGSRound.enc_ctx_polyTime α encCtx hr
  have hinp := hcfg.comp hctx
  have hcs : ComputableInPolyTime (fun p : (QuantumDGSRound α × List Bool) × ℕ =>
      (BitString.listBlock (bSamp p.1.1 + O.coinLen p.1.1.ctx) p.1.2 p.2).take (bSamp p.1.1))
      eSI encBits := by
    have _ := (unary_add' hbSamp
      (O.hcoinLen.comp (QuantumDGSRound.enc_ctx_polyTime α encCtx (id' (encIn := eR))))).comp
      ((fst eR encBits).comp (fst eS encUnary))
    have _ := hbSamp.comp ((fst eR encBits).comp (fst eS encUnary))
    dsimp only [eSI, eS, eR]
    realize_ppt [BitString.listBlock, encQRoundCoinIdx, encQRoundCoins]
  have ht0 := (computableInPolyTime_t0OfBits hcfg).comp (hr.prod (snd eSI encBits))
  have hti := computableInPolyTime_qAdicTargetAt (QuantumDGSInput.enc_modulus_polyTime hinp)
    (computableInPolyTime_intTableDualBasis.comp (QuantumDGSInput.enc_basisB_polyTime hinp))
    ht0 (computableInPolyTime_quantumLiftResps hcfg O hbSamp)
  have hhalf : ComputableInPolyTime
      (fun q : ((QuantumDGSRound α × List Bool) × ℕ) × List Bool => (cfg q.1.1.1.ctx).alphaSq / 2)
      eQ encRat := by
    have _ := QuantumDGSInput.enc_alphaSq_polyTime hinp
    polytime
  have hsi := computableInPolyTime_regevTorusInput_ofPrecision
    (QuantumDGSInput.enc_basisB_polyTime hinp) (QuantumDGSInput.enc_modulus_polyTime hinp)
    (hgd.comp hctx) hhalf (QuantumDGSInput.enc_noiseBits_polyTime hinp) hti
  have hbat : ComputableInPolyTime
      (fun q : ((QuantumDGSRound α × List Bool) × ℕ) × List Bool =>
        BitString.listBlock (cfg q.1.1.1.ctx).sampleCount q.1.1.1.pool q.1.2) eQ encDGSPool := by
    have _ := QuantumDGSInput.enc_sampleCount_polyTime hinp
    have _ := QuantumDGSRound.enc_pool_polyTime α encCtx hr
    dsimp only [eQ, eSI, eS, eR]
    realize_ppt [BitString.listBlock, encQRoundCoinIdx, encQRoundCoins]
  exact computableInPolyTime_packTorusSamplesFixed
    (IntTable.enc_numRows_polyTime (QuantumDGSInput.enc_basisB_polyTime hinp))
    (QuantumDGSInput.enc_modulus_polyTime hinp) (hgd.comp hctx)
    (QuantumDGSInput.enc_sampleCount_polyTime hinp)
    (hevalSamp.comp ((hbat.prod hsi).prod (hcs.comp (fst eSI encBits))))

/-- Polynomial-time certificate for `quantumLiftPostBits`. -/
theorem computableInPolyTime_quantumLiftPostBits {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    {bSamp : QuantumDGSRound α → ℕ}
    (hbSamp : ComputableInPolyTime bSamp (QuantumDGSRound.enc α encCtx) encUnary) :
    ComputableInPolyTime
      (fun q : (QuantumDGSRound α × List Bool) × List Bool =>
        quantumLiftPostBits O bSamp q.1.1.ctx q.1.1.round q.1.1.pool q.1.2 q.2)
      (encProd (encQRoundCoins encCtx) encBits) encBits := by
  let eR := QuantumDGSRound.enc α encCtx
  let eS := encQRoundCoins encCtx
  let eQ := encProd eS encBits
  have hr : ComputableInPolyTime (fun q : (QuantumDGSRound α × List Bool) × List Bool => q.1.1)
      eQ eR := (fst eR encBits).comp (fst eS encBits)
  have hinp := hcfg.comp (QuantumDGSRound.enc_ctx_polyTime α encCtx hr)
  have hround := QuantumDGSRound.enc_round_polyTime α encCtx hr
  have hK := computableInPolyTime_dualLiftRounds.comp
    ((QuantumDGSInput.enc_basisB_polyTime hinp).prod
      (QuantumDGSInput.computableInPolyTime_maxDualDistSq.comp hinp))
  have hpS : ComputableInPolyTime
      (fun q : (QuantumDGSRound α × List Bool) × List Bool =>
        regevStepParams (roundStepInput (cfg q.1.1.ctx) q.1.1.round)) eQ RegevStepParams.enc :=
    computableInPolyTime_regevStepParams.comp
      (computableInPolyTime_roundStepInput.comp (hinp.prod hround))
  have hnt := unary_mul' (IntTable.enc_numRows_polyTime (QuantumDGSInput.enc_basisB_polyTime hinp))
    (RegevStepParams.enc_bitWidth_polyTime hpS)
  have hextr := (computableInPolyTime_quantumLiftResps hcfg O hbSamp).comp
    (((fst eS encBits).prod hK).prod (snd eS encBits))
  have ht0 := (computableInPolyTime_t0OfBits hcfg).comp (hr.prod (snd eS encBits))
  have hdualC := computableInPolyTime_qAdicFinish (QuantumDGSInput.enc_modulus_polyTime hinp)
    (computableInPolyTime_intTableDualBasis.comp (QuantumDGSInput.enc_basisB_polyTime hinp))
    ht0 hextr
  have hv : ComputableInPolyTime
      (fun q : (QuantumDGSRound α × List Bool) × List Bool =>
        if detIntTable (cfg q.1.1.ctx).basisB = 0 then
          List.replicate (cfg q.1.1.ctx).basisB.numRows 0
        else intTableMulVec (scaledDualIntTable (cfg q.1.1.ctx).basisB)
          (qAdicFinish (cfg q.1.1.ctx).modulus (intTableDualBasis (cfg q.1.1.ctx).basisB)
            (unscaleTargetVec (cfg q.1.1.ctx).basisB
              (qftGridTargetOfBits (cfg q.1.1.ctx).basisB.numRows
              (regevStepParams (roundStepInput (cfg q.1.1.ctx) q.1.1.round)).bitWidth
              ((regevStepParams (roundStepInput (cfg q.1.1.ctx) q.1.1.round)).gridScale : ℤ)
              (q.2.take ((cfg q.1.1.ctx).basisB.numRows *
                (regevStepParams (roundStepInput (cfg q.1.1.ctx) q.1.1.round)).bitWidth))))
            (quantumLiftResps O bSamp q.1.1.ctx q.1.1.round q.1.1.pool q.1.2
              (dualLiftRounds (cfg q.1.1.ctx).basisB (cfg q.1.1.ctx).maxDualDistSq) q.2)))
      eQ (encList encIntBin) := by
    have _ := computableInPolyTime_detIntTable
    have _ := computableInPolyTime_intTableMulVec
    have _ := computableInPolyTime_scaledDualIntTable
    realize_ppt
  have hinstD : ComputableInPolyTime
      (fun q : (QuantumDGSRound α × List Bool) × List Bool =>
        roundDecodeInst (cfg q.1.1.ctx) q.1.1.round)
      eQ encAffineShiftInstance :=
    computableInPolyTime_roundDecodeInst.comp (hinp.prod hround)
  exact (computableInPolyTime_bddUncomputeBits hinstD (hv.comp (fst _ _))).comp
    (id'.prod (bitsTakeWithInput (snd eS encBits) hnt))

private theorem evalDeferredRoundsPMF_quantumLift_eq_foldlM {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (evalSamp : (List (List ℤ) × RegevTorusInput) → List Bool → List (List ℕ × ℕ))
    (bSamp : QuantumDGSRound α → ℕ)
    (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    {W : ℕ} {prepCodes : ℕ → List GateCode} (y : Fin n → ZMod (2 ^
      (regevStepParams (roundStepInput (cfg a) k)).bitWidth))
    (hW_le : deferredRoundOffset
        ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
        (quantumLiftRoundWidth O bSamp a k pool coins)
        (dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq) ≤ W)
    (hv : DeferredRoundsValid W
      ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
      (deferredRoundsRange (dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq)
        (quantumLiftRoundWidth O bSamp a k pool coins) prepCodes
        (fun i => O.gates (a, quantumLiftCoinLWE O bSamp a k pool coins i)))
      fun i X => BitString.ofList (quantumLiftRoundWidth O bSamp a k pool coins i.val)
        (quantumLiftPrepBits O evalSamp bSamp a k pool coins i.val
          (List.ofFn fun j : Fin (deferredRoundOffset
            ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
            (quantumLiftRoundWidth O bSamp a k pool coins) i.val) => readBit X j)) ∘
        Fin.cast (deferredRoundsRange_width_eq _ _ _ _ i)) :
    let inp := cfg a
    let p := regevStepParams (roundStepInput inp k)
    let K := dualLiftRounds inp.basisB inp.maxDualDistSq
    let rW := quantumLiftRoundWidth O bSamp a k pool coins
    let t₀ := unscaleTargetVec inp.basisB (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y)
    let rounds := deferredRoundsRange K rW prepCodes
      (fun i => O.gates (a, quantumLiftCoinLWE O bSamp a k pool coins i))
    (evalDeferredRoundsPMF W (inp.basisB.numRows * p.bitWidth) rounds _ hv
        (PMF.pure (inputState W (encodeVecModPow2 y)))).map
        (fun Y => quantumLiftResps O bSamp a k pool coins K (List.ofFn Y)) =
      Fin.foldlM K (fun resps i =>
        let ti := qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps
        let sampInp := RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
          (inp.alphaSq / 2) inp.noiseBits ti
        let samps := evalSamp (BitString.listBlock inp.sampleCount pool i.val, sampInp)
          ((BitString.listBlock (bSamp ⟨a, k, pool⟩ + O.coinLen a) coins i.val).take
            (bSamp ⟨a, k, pool⟩))
        let inW := packTorusSamplesFixed n inp.modulus (gridDepth a) inp.sampleCount samps
        (Circuit.measure (Circuit.ofCodes (rW i.val)
            (O.gates (a, quantumLiftCoinLWE O bSamp a k pool coins i.val)))
          (inputState (rW i.val) inW)).map
          fun bits => resps ++ [decodeSecretFixed n inp.modulus
            ((List.ofFn bits).drop (O.outOff (a,
              quantumLiftCoinLWE O bSamp a k pool coins i.val)))]) [] := by
  intro inp p K rW t₀ rounds
  have hnr : (cfg a).basisB.numRows = n := by simp [hbasis]
  have hproj := evalDeferredRoundsPMF_map_extractResps_eq_foldlM
    (rW := rW) (rOut := fun i => O.outOff (a, quantumLiftCoinLWE O bSamp a k pool coins i))
    (decode := decodeSecretFixed n inp.modulus) (secLen := lweSecretBitLen n inp.modulus)
    (decodeSecretFixed_take n inp.modulus)
    (fun i _ => by
      simpa only [rW, quantumLiftRoundWidth, hnr] using
        O.hout_le a (quantumLiftCoinLWE O bSamp a k pool coins i))
    (encodeVecModPow2 y) (by simp [hnr])
    (fun i resps =>
      packTorusSamplesFixed n inp.modulus (gridDepth a) inp.sampleCount
        (evalSamp (BitString.listBlock inp.sampleCount pool i,
          RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
            (inp.alphaSq / 2) inp.noiseBits
            (qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps))
          ((BitString.listBlock (bSamp ⟨a, k, pool⟩ + O.coinLen a) coins i).take
            (bSamp ⟨a, k, pool⟩))))
    _ hv fun i X hX => by
      have hiK : i.val < K := by simpa [deferredRoundsRange] using i.isLt
      have htake : (List.ofFn fun j : Fin (deferredRoundOffset ((cfg a).basisB.numRows * p.bitWidth)
          rW i.val) => readBit X j).take ((cfg a).basisB.numRows * p.bitWidth) =
          encodeVecModPow2 y := by
        rw [← hX]
        exact List.ext_getElem (by simp [deferredRoundOffset, p, inp]) fun _ _ _ => by
          simp only [List.getElem_take, List.getElem_ofFn]
      have hexEq := extractResps_prefix_eq (rW := rW)
        (decodeSecretFixed inp.basisB.numRows inp.modulus)
        (decodeSecretFixed_take inp.basisB.numRows inp.modulus)
        (fun j _ => O.hout_le a (quantumLiftCoinLWE O bSamp a k pool coins j))
        ((deferredRoundOffset_mono _ rW hiK.le).trans hW_le) X
      funext j
      simp only [Function.comp_apply, quantumLiftPrepBits, quantumLiftResps, inp]
      rw [htake, hexEq]
      simp only [inp, p, rW, hnr, qftGridTargetOfBits_encodeVec, BitString.ofList, inputState, t₀,
        Fin.val_cast]
  simpa only [quantumLiftResps, hnr, inp, p, K, rW] using hproj

private theorem quantumLiftPostBits_eq_of_bdd_isSolution {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (bSamp : QuantumDGSRound α → ℕ) (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    {Ru d₀ : ℝ} (hd : 2 * d₀ < minimum (intLattice (scaledDualBasis B)))
    (hnoWrap : 2 * ((regevStepParams (roundStepInput (cfg a) k)).gridScale : ℝ) *
      (‖matR (scaledDualBasis B)‖ * Ru + d₀) <
      ((2 ^ (regevStepParams (roundStepInput (cfg a) k)).bitWidth : ℕ) : ℝ))
    {u z : Fin n → ℤ} (hu : ‖toVecℤ u‖ ≤ Ru)
    (hz : ‖toVecℤ z‖ ≤ ((regevStepParams (roundStepInput (cfg a) k)).gridScale : ℝ) * d₀)
    {bits : List Bool} {resps : List (List ℤ)}
    (hpref : bits.take
        ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth) =
      encodeVecModPow2 (affineLatticeShift (scaledDualBasis B)
        (regevStepParams (roundStepInput (cfg a) k)).gridScale
        (2 ^ (regevStepParams (roundStepInput (cfg a) k)).bitWidth) u z))
    (hresps : quantumLiftResps O bSamp a k pool coins
      (dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq) bits = resps)
    (hsol : let inp := cfg a
      let p := regevStepParams (roundStepInput inp k)
      let B₀ := scaledDualBasis B
      let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
      let t₀ := unscaleTargetVec inp.basisB (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y)
      BDD.IsSolution (intLattice B₀) d₀ (qftGridTarget p.gridScale (2 ^ p.bitWidth) y)
        (toVecℤ fun i : Fin n =>
          (intTableMulVec (scaledDualIntTable inp.basisB)
            (qAdicFinish inp.modulus (intTableDualBasis inp.basisB) t₀ resps)).getD i.val 0)) :
    let t := (regevStepParams (roundStepInput (cfg a) k)).bitWidth
    quantumLiftPostBits O bSamp a k pool coins bits =
      encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
        encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t))) := by
  let inp := cfg a
  let p := regevStepParams (roundStepInput inp k)
  let B₀ := scaledDualBasis B
  let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
  have hdet_ne : detIntTable inp.basisB ≠ 0 := by
    rw [show inp.basisB = RowTable.ofMatrix B from hbasis, detIntTable_ofMatrix]; exact hB
  have hyWord_eq : affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix B₀⟩
      (List.ofFn (encBallPair n p.bitWidth (u, z))) = encodeVecModPow2 y := by
    rw [← encodeVecModPow2_affineShiftVec, ofFn_encBallPair, affineShiftVec_ofMatrix_intCast]; rfl
  have hnr : inp.basisB.numRows = n := by simp [inp, hbasis]
  dsimp only [quantumLiftPostBits, roundDecodeInst]
  rw [hpref, hresps, ite_eq_right hdet_ne, hnr, qftGridTargetOfBits_encodeVec, ← hyWord_eq]
  simpa only [inp, hbasis, scaledDualIntTable_ofMatrix, B₀, ofFn_encBallPair] using
    bddUncomputeBits_affineShiftModPow2Bits (det_scaledDualBasis_ne_zero hB)
      (regevStepParams_gridScale_spec hbasis hB).1 hd hnoWrap
      (solve := fun _ => intTableMulVec (RowTable.ofMatrix B₀) (qAdicFinish inp.modulus
        (intTableDualBasis (RowTable.ofMatrix B))
        (unscaleTargetVec (RowTable.ofMatrix B) (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y))
        resps)) hu hz (by simpa only [inp, hbasis, scaledDualIntTable_ofMatrix, B₀] using hsol)

/-- Per-coin uncomputation failure bound for the deferred-measurement `K`-round `U_bdd` circuit. -/
theorem uncomputeFailProb_quantumLiftBDD_le {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (evalSamp : (List (List ℤ) × RegevTorusInput) → List Bool → List (List ℕ × ℕ))
    (bSamp : QuantumDGSRound α → ℕ)
    (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    {wPrep : ℕ → ℕ} {prepCodes : ℕ → List GateCode} {wPost W : ℕ} {postCodes : List GateCode}
    (hwPrep_le : ∀ i < dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq, wPrep i ≤ W)
    (hlePrep : ∀ i < dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq,
      deferredRoundOffset
          ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
          (quantumLiftRoundWidth O bSamp a k pool coins) i +
        quantumLiftRoundWidth O bSamp a k pool coins i ≤ wPrep i)
    (hclsPrep : ∀ i < dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq,
      IsClassical (wPrep i) (prepCodes i))
    (hPrepKet : ∀ i < dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq,
      ∀ (x : BitString (deferredRoundOffset
          ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
          (quantumLiftRoundWidth O bSamp a k pool coins) i))
        (y : BitString (quantumLiftRoundWidth O bSamp a k pool coins i)),
      (Circuit.ofCodes W (prepCodes i)).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++ List.ofFn
          (y + BitString.ofList (quantumLiftRoundWidth O bSamp a k pool coins i)
            (quantumLiftPrepBits O evalSamp bSamp a k pool coins i (List.ofFn x))))))
    (hout_s : deferredRoundOffset
        ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
        (quantumLiftRoundWidth O bSamp a k pool coins)
        (dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq) +
      (n + n) * (regevStepParams (roundStepInput (cfg a) k)).bitWidth ≤ W)
    (hwPost_le : wPost ≤ W) (hclsPost : IsClassical wPost postCodes)
    (hPostKet : ∀ (x : BitString (deferredRoundOffset
        ((cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
        (quantumLiftRoundWidth O bSamp a k pool coins)
        (dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq)))
      (y : BitString (((cfg a).basisB.numRows + (cfg a).basisB.numRows) *
        (regevStepParams (roundStepInput (cfg a) k)).bitWidth)),
      (Circuit.ofCodes W postCodes).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++ List.ofFn (y + BitString.ofList
          (((cfg a).basisB.numRows + (cfg a).basisB.numRows) *
            (regevStepParams (roundStepInput (cfg a) k)).bitWidth)
          (quantumLiftPostBits O bSamp a k pool coins (List.ofFn x))))))
    {Ru d₀ : ℝ} (hd : 2 * d₀ < minimum (intLattice (scaledDualBasis B)))
    (hnoWrap : 2 * ((regevStepParams (roundStepInput (cfg a) k)).gridScale : ℝ) *
      (‖matR (scaledDualBasis B)‖ * Ru + d₀) <
      ((2 ^ (regevStepParams (roundStepInput (cfg a) k)).bitWidth : ℕ) : ℝ))
    (u z : Fin n → ℤ) (hu : ‖toVecℤ u‖ ≤ Ru)
    (hz : ‖toVecℤ z‖ ≤ ((regevStepParams (roundStepInput (cfg a) k)).gridScale : ℝ) * d₀) :
    let inp := cfg a
    let p := regevStepParams (roundStepInput inp k)
    let K := dualLiftRounds inp.basisB inp.maxDualDistSq
    let rW := quantumLiftRoundWidth O bSamp a k pool coins
    let outOff := deferredRoundOffset (inp.basisB.numRows * p.bitWidth) rW K
    let B₀ := scaledDualBasis B
    let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
    let t₀ := unscaleTargetVec inp.basisB (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y)
    let rounds := deferredRoundsRange K rW prepCodes
      (fun i => O.gates (a, quantumLiftCoinLWE O bSamp a k pool coins i))
    let gU := deferredRoundsCodes (inp.basisB.numRows * p.bitWidth) rounds ++ postCodes
    let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ p.bitWidth))) ++
      encodeVecModPow2 (fun i => (z i : ZMod (2 ^ p.bitWidth)))
    uncomputeFailProb W ((n + n) * p.bitWidth) outOff hout_s gU
        (affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix B₀⟩ encPair)
        (BitString.ofList ((n + n) * p.bitWidth) encPair) ≤
      ((Fin.foldlM K (fun resps i =>
        let ti := qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps
        let sampInp := RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
          (inp.alphaSq / 2) inp.noiseBits ti
        let samps := evalSamp (BitString.listBlock inp.sampleCount pool i.val, sampInp)
          ((BitString.listBlock (bSamp ⟨a, k, pool⟩ + O.coinLen a) coins i.val).take
            (bSamp ⟨a, k, pool⟩))
        let inW := packTorusSamplesFixed n inp.modulus (gridDepth a) inp.sampleCount samps
        (Circuit.measure (Circuit.ofCodes (rW i.val)
            (O.gates (a, quantumLiftCoinLWE O bSamp a k pool coins i.val)))
          (inputState (rW i.val) inW)).map
          fun bits => resps ++ [decodeSecretFixed n inp.modulus
            ((List.ofFn bits).drop (O.outOff (a,
              quantumLiftCoinLWE O bSamp a k pool coins i.val)))]) []).toOuterMeasure
        {resps | ¬ BDD.IsSolution (intLattice B₀) d₀
          (qftGridTarget p.gridScale (2 ^ p.bitWidth) y)
          (toVecℤ fun i : Fin n =>
            (intTableMulVec (scaledDualIntTable inp.basisB)
              (qAdicFinish inp.modulus (intTableDualBasis inp.basisB) t₀ resps)).getD i.val 0)}
        ).toReal := by
  intro inp p K rW outOff B₀ y t₀ rounds gU encPair
  have hnr : inp.basisB.numRows = n := by simp [inp, hbasis]
  have hyWord_eq : affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix B₀⟩
      encPair = encodeVecModPow2 y := by
    rw [← encodeVecModPow2_affineShiftVec, affineShiftVec_ofMatrix_intCast]
    rfl
  have houtW : outOff ≤ W := le_trans (Nat.le_add_right _ _) hout_s
  have hv := deferredRoundsValid_of_range houtW hwPrep_le hlePrep hclsPrep
    hPrepKet (fun i _ => O.hwellFormed _)
  have hdwK : deferredRoundsWidth (inp.basisB.numRows * p.bitWidth) rounds = outOff :=
    deferredRoundsWidth_range (inp.basisB.numRows * p.bitWidth) K rW prepCodes
      (fun i => O.gates (a, quantumLiftCoinLWE O bSamp a k pool coins i))
  have hPostKet' : ∀ (x : BitString outOff) (y : BitString ((n + n) * p.bitWidth)),
      (Circuit.ofCodes W postCodes).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++ List.ofFn (y + BitString.ofList ((n + n) * p.bitWidth)
          (quantumLiftPostBits O bSamp a k pool coins (List.ofFn x))))) :=
    (show (inp.basisB.numRows + inp.basisB.numRows) * p.bitWidth = (n + n) * p.bitWidth by
      rw [hnr]) ▸ hPostKet
  rw [uncomputeFailProb_deferredRounds_eq hout_s hv (hclsPost.mono hwPost_le)
      (fun Y => BitString.ofList ((n + n) * p.bitWidth)
        (quantumLiftPostBits O bSamp a k pool coins (List.ofFn fun j : Fin outOff => readBit Y j)))
      (fun Y hYz => funext fun j => by
        have hYz' : ZeroFrom outOff Y := hdwK ▸ hYz
        rw [Function.comp_apply, congrFun (classicalRun_eq_glue_of_xor
          (f := quantumLiftPostBits O bSamp a k pool coins) hout_s (hclsPost.mono hwPost_le)
          hPostKet' Y hYz') (blockEmb outOff hout_s j)]
        exact glue_apply_emb (blockEmb outOff hout_s) _ Y j)
      (by rw [hyWord_eq]; simp [hnr]), hyWord_eq,
    ← evalDeferredRoundsPMF_quantumLift_eq_foldlM O evalSamp bSamp a k pool coins hbasis y houtW hv,
    PMF.toOuterMeasure_map_apply]
  refine toOuterMeasure_toReal_mono_on_support _ fun Y hY hbad hsol => hbad ?_
  have hpref := evalDeferredRoundsPMF_preserves_inputState_prefix rounds _ hv le_rfl
    (by simp [hnr]) Y hY
  have hResps :
      quantumLiftResps O bSamp a k pool coins K (List.ofFn fun j : Fin outOff => readBit Y j) =
      quantumLiftResps O bSamp a k pool coins K (List.ofFn Y) :=
    extractResps_prefix_eq (decodeSecretFixed inp.basisB.numRows inp.modulus)
      (decodeSecretFixed_take inp.basisB.numRows inp.modulus)
      (fun j _ => O.hout_le a (quantumLiftCoinLWE O bSamp a k pool coins j)) houtW Y
  rw [quantumLiftPostBits_eq_of_bdd_isSolution O bSamp a k pool coins hbasis hB hd hnoWrap hu
    hz (by rw [← hpref]
           exact List.ext_getElem (by simp [outOff, deferredRoundOffset, inp, p]) fun _ _ _ => by
             simp only [List.getElem_take, List.getElem_ofFn]) hResps hsol]

/-- Averaging the per-coin deferred-measurement `K`-round `Fin.foldlM` loop over fresh uniform
coins equals the `K`-round `quantumTorusModQFromBatch` loop. -/
theorem bind_uniformList_quantumLiftStepPMF_eq {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))
    (evalSamp : (List (List ℤ) × RegevTorusInput) → List Bool → List (List ℕ × ℕ))
    (bSamp : QuantumDGSRound α → ℕ)
    (hlawSamp : ∀ (a : α) (k : ℕ) (pool : List (List ℤ)) (yWord : List Bool)
      (resps : List (List ℤ)) (i : ℕ),
      resps.length ≤ dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq →
      let inp := cfg a
      let p := regevStepParams (roundStepInput inp k)
      let t₀ := unscaleTargetVec inp.basisB
        (qftGridTargetOfBits inp.basisB.numRows p.bitWidth (p.gridScale : ℤ) yWord)
      let ti := qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps
      let sampInp := RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
        (inp.alphaSq / 2) inp.noiseBits ti
      let batch := BitString.listBlock inp.sampleCount pool i
      ProbComp.eval (batch.mapM fun z => sampleRegevTorus (pure z) sampInp) =
        (BitString.uniformList (bSamp ⟨a, k, pool⟩)).map (evalSamp (batch, sampInp)))
    (a : α) (k : ℕ) (pool : List (List ℤ)) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (y : Fin n → ZMod (2 ^ (regevStepParams (roundStepInput (cfg a) k)).bitWidth)) :
    let inp := cfg a
    let p := regevStepParams (roundStepInput inp k)
    let K := dualLiftRounds inp.basisB inp.maxDualDistSq
    let rc := bSamp ⟨a, k, pool⟩ + O.coinLen a
    let t₀ := unscaleTargetVec inp.basisB (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y)
    (BitString.uniformList (K * rc)).bind (fun coins =>
      Fin.foldlM K (fun resps i =>
        let ti := qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps
        let sampInp := RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
          (inp.alphaSq / 2) inp.noiseBits ti
        let samps := evalSamp (BitString.listBlock inp.sampleCount pool i.val, sampInp)
          ((BitString.listBlock rc coins i.val).take (bSamp ⟨a, k, pool⟩))
        let inW := packTorusSamplesFixed n inp.modulus (gridDepth a) inp.sampleCount samps
        (Circuit.measure (Circuit.ofCodes (quantumLiftRoundWidth O bSamp a k pool coins i.val)
            (O.gates (a, quantumLiftCoinLWE O bSamp a k pool coins i.val)))
          (inputState (quantumLiftRoundWidth O bSamp a k pool coins i.val) inW)).map
          fun bits => resps ++ [decodeSecretFixed n inp.modulus
            ((List.ofFn bits).drop (O.outOff (a,
              quantumLiftCoinLWE O bSamp a k pool coins i.val)))]) []) =
      Fin.foldlM K (fun resps i =>
        (quantumTorusModQFromBatch O a inp.basisB inp.alphaSq inp.noiseBits
          (BitString.listBlock inp.sampleCount pool i.val)
          (qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps)).map
          fun raw => resps ++ [raw]) [] := by
  intro inp p K rc t₀
  simp only [quantumLiftRoundWidth, quantumLiftCoinLWE]
  let step (i : ℕ) (resps : List (List ℤ)) (rcb : List Bool) : PMF (List (List ℤ)) :=
    let ti := qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps
    let sampInp := RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a)
      (inp.alphaSq / 2) inp.noiseBits ti
    let samps := evalSamp (BitString.listBlock inp.sampleCount pool i, sampInp)
      (rcb.take (bSamp ⟨a, k, pool⟩))
    let inW := packTorusSamplesFixed n inp.modulus (gridDepth a) inp.sampleCount samps
    (Circuit.measure (Circuit.ofCodes (O.width (a, rcb.drop (bSamp ⟨a, k, pool⟩)))
        (O.gates (a, rcb.drop (bSamp ⟨a, k, pool⟩))))
      (inputState (O.width (a, rcb.drop (bSamp ⟨a, k, pool⟩))) inW)).map
      fun bits => resps ++ [decodeSecretFixed n inp.modulus
        ((List.ofFn bits).drop (O.outOff (a, rcb.drop (bSamp ⟨a, k, pool⟩))))]
  let stepMarg (i : ℕ) (resps : List (List ℤ)) : PMF (List (List ℤ)) :=
    (quantumTorusModQFromBatch O a inp.basisB inp.alphaSq inp.noiseBits
      (BitString.listBlock inp.sampleCount pool i)
      (qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps)).map
      fun raw => resps ++ [raw]
  refine bind_uniformList_mul_foldlM K rc []
    (Inv := fun j resps => resps.length = j) rfl step stepMarg
    (fun _ _ _ hk _ _ next hnext => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
      simp [hk])
    fun i hi resps hlen_i => ?_
  have hlaw := hlawSamp a k pool (encodeVecModPow2 y) resps i (by dsimp only [K, inp] at hi; omega)
  simp only [hbasis, RowTable.numRows_ofMatrix, qftGridTargetOfBits_encodeVec] at hlaw
  refine (BitString.uniformList_bind_split (bSamp ⟨a, k, pool⟩) (O.coinLen a) fun cS cL =>
    let samps := evalSamp (BitString.listBlock inp.sampleCount pool i,
      RegevTorusInput.ofPrecision inp.basisB inp.modulus (gridDepth a) (inp.alphaSq / 2)
        inp.noiseBits (qAdicTargetAt inp.modulus (intTableDualBasis inp.basisB) t₀ resps)) cS
    (Circuit.measure (Circuit.ofCodes (O.width (a, cL)) (O.gates (a, cL)))
      (inputState (O.width (a, cL))
        (packTorusSamplesFixed n inp.modulus (gridDepth a) inp.sampleCount samps))).map
      fun bits => resps ++ [decodeSecretFixed n inp.modulus
        ((List.ofFn bits).drop (O.outOff (a, cL)))]).trans ?_
  dsimp only [stepMarg, quantumTorusModQFromBatch, t₀, p, inp]
  rw [hbasis, hlaw, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun cS => ?_)
  simp only [Function.comp_def, QuantumLWESolverCircuit.evalPMF, hbasis, RowTable.numRows_ofMatrix,
    PMF.map_bind, measureOut, Circuit.measure, PMF.map_comp]

end LiftCompilerPolyTime

end DeferredLiftCompiler

end Cslib.Crypto

end
