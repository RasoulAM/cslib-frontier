/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSPool
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS

import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleStep
import CslibFrontier.Probability.PMF.BlockFold
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-Parameter Iterative Quantum `DGS` from a Quantum LWE Oracle

This module is an unregistered intermediate step toward `#23186` and the `ROADMAP.md` worst-case to
average-case LWE landmark (`#1213`, after [Regev2009], using the Klein-GPV initial sampler of
[GentryPeikertVaikuntanathan2008]); it is not registered in `CslibFrontierResults/` and claims no
exact theorem-level correspondence with [Regev2009].

It assembles the coherent quantum-oracle BDD-to-DGS step and deferred-measurement `U_bdd` compiler
components from `RegevQuantumOracleStep` into Regev's finite-parameter iterative quantum discrete
Gaussian sampler backed by an arbitrary fixed-width unitary `Cslib.Crypto.QuantumLWESolverCircuit`
inside `Cslib.Quantum.IsHybridQPTOn`.

## Scope and model boundaries

* **Hybrid quantum-classical model (`IsHybridQPTOn`):** The samplers are `noncomputable` `PMF` laws
  certified inside `IsHybridQPTOn` (classical polynomial-time machines querying fresh-register
  unitary `{H, NOT, CNOT, Toffoli}` `GateCode` circuits), not single-circuit `BQP` or executable
  Lean programs.
* **Discrete fine-grid torus oracle interface:** Correctness assumes an all-secret fine-grid torus
  LWE solver (`torusGridGaussian`) on the interval `[√alphaSq / √2, √alphaSq]` with width
  threshold `2 * √n / √alphaSq * smoothingParameter (intLattice B) ε ≤ √targetWidthSq`.

## Main definitions

* `Cslib.Crypto.quantumDGSCoordsFromQuantumLWE`: finite-parameter iterative quantum `DGS`
  basis-coordinate sampler backed by a `QuantumLWESolverCircuit`.
* `Cslib.Crypto.quantumDGSFromQuantumLWE`: ambient-coordinate (`intLatticeCoords`) pushforward
  sampler (with unfolding lemma `Cslib.Crypto.quantumDGSFromQuantumLWE_eq_map`).

## Main results

* `Cslib.Crypto.isHybridQPTOn_quantumDGSCoordsFromQuantumLWE`,
  `Cslib.Crypto.isHybridQPTOn_quantumDGSFromQuantumLWE`: unconditional `IsHybridQPTOn`
  certificates.
* `Cslib.Crypto.quantumDGSFromQuantumLWE_of_numRows_eq_zero`: dimension-zero `PMF.pure []`
  boundary contract.
* `Cslib.Crypto.closeTo_quantumDGSCoordsFromQuantumLWE`,
  `Cslib.Crypto.closeTo_quantumDGSFromQuantumLWE`: finite-parameter `CloseTo` bounds matching
  `QuantumDGSFromLWE` and `TorusQuantumDGS`.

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
open Module ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped Matrix.Norms.L2Operator BDDInput IntTable QAdicLiftInput QuantumDGSInput
open scoped QuantumDGSRound RatTable RegevScheduleInput RegevStepInput RegevStepParams
  RegevTorusInput

/-! ### 1. Deferred-Measurement `U_bdd` Assembly and Target Proximity -/

section DeferredLiftAssemble

attribute [local irreducible] encRat encIntBin encNat encUnary
  IntTable.enc RatTable.enc BDDInput.enc RegevTorusInput.enc QuantumDGSInput.enc
  QuantumDGSRound.enc RegevStepInput.enc RegevStepParams.enc encAffineShiftInstance
  encGateCode encDeferredRound

private theorem exists_quantumLiftBDD_circuit {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount)) :
    ∃ (coinLen : QuantumDGSRound α → ℕ)
      (wU outOffU : QuantumDGSRound α × List Bool → ℕ)
      (gU : QuantumDGSRound α × List Bool → List GateCode),
      ComputableInPolyTime coinLen (QuantumDGSRound.enc α encCtx) encUnary ∧
      ComputableInPolyTime wU (encQRoundCoins encCtx) encUnary ∧
      ComputableInPolyTime outOffU (encQRoundCoins encCtx) encUnary ∧
      ComputableInPolyTime gU (encQRoundCoins encCtx) (encList encGateCode) ∧
      (∀ (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool),
        (cfg a).basisB.numRows * (regevStepParams (roundStepInput (cfg a) k)).bitWidth ≤
          wU (⟨a, k, pool⟩, coins)) ∧
      (∀ (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool),
        outOffU (⟨a, k, pool⟩, coins) +
          ((cfg a).basisB.numRows + (cfg a).basisB.numRows) *
            (regevStepParams (roundStepInput (cfg a) k)).bitWidth ≤ wU (⟨a, k, pool⟩, coins)) ∧
      (∀ s, ∀ g ∈ gU s, g.WellFormed (wU s)) ∧
      ∀ (a : α) (k : ℕ) (pool : List (List ℤ)) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ},
        (cfg a).basisB = RowTable.ofMatrix B → B.det ≠ 0 →
        let inp := cfg a
        let p := regevStepParams (roundStepInput inp k)
        let B₀ := scaledDualBasis B
        ∀ {Ru d₀ : ℝ},
          2 * d₀ < minimum (intLattice B₀) →
          2 * (p.gridScale : ℝ) * (‖matR B₀‖ * Ru + d₀) < ((2 ^ p.bitWidth : ℕ) : ℝ) →
          ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (p.gridScale : ℝ) * d₀ →
            ∀ (hout : ∀ coins, outOffU (⟨a, k, pool⟩, coins) + (n + n) * p.bitWidth ≤
                wU (⟨a, k, pool⟩, coins)),
            let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
            let dualInp : BDDInput :=
              ⟨inp.secParam, inp.basisB,
                unscaleTargetVec inp.basisB (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y),
                inp.maxDualDistSq⟩
            let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ p.bitWidth))) ++
              encodeVecModPow2 (fun i => (z i : ZMod (2 ^ p.bitWidth)))
            (∑' coins : List Bool, (BitString.uniformList (coinLen ⟨a, k, pool⟩) coins).toReal *
              uncomputeFailProb (wU (⟨a, k, pool⟩, coins)) ((n + n) * p.bitWidth)
                (outOffU (⟨a, k, pool⟩, coins)) (hout coins) (gU (⟨a, k, pool⟩, coins))
                (affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix B₀⟩
                  encPair)
                (BitString.ofList ((n + n) * p.bitWidth) encPair)) ≤
              ((quantumDualBDDFromPool O a inp.alphaSq inp.noiseBits pool dualInp).toOuterMeasure
                {c | ¬ BDD.IsSolution (intLattice B₀) d₀
                  (qftGridTarget p.gridScale (2 ^ p.bitWidth) y)
                  (toVecℤ fun i : Fin n =>
                    (intTableMulVec (scaledDualIntTable inp.basisB) c).getD i.val 0)}).toReal := by
  let eR := QuantumDGSRound.enc α encCtx
  obtain ⟨evalSamp, bSamp, hevalSamp, hbSamp, hlawSamp⟩ :=
    exists_batchRegevTorus_seeded_budget hcfg hgd
  let Kfn (r : QuantumDGSRound α) := dualLiftRounds (cfg r.ctx).basisB (cfg r.ctx).maxDualDistSq
  let ntOf (r : QuantumDGSRound α) :=
    (cfg r.ctx).basisB.numRows * (regevStepParams (roundStepInput (cfg r.ctx) r.round)).bitWidth
  let rW (s : QuantumDGSRound α × List Bool) :=
    quantumLiftRoundWidth O bSamp s.1.ctx s.1.round s.1.pool s.2
  let cL (s : QuantumDGSRound α × List Bool) :=
    quantumLiftCoinLWE O bSamp s.1.ctx s.1.round s.1.pool s.2
  obtain ⟨hrW, -⟩ := computableInPolyTime_quantumLiftRoundOffset hcfg O hbSamp
  have hctxR := QuantumDGSRound.enc_ctx_polyTime α encCtx (id' (encIn := eR))
  have hinpR := hcfg.comp hctxR
  have hKfn : ComputableInPolyTime Kfn eR encUnary := computableInPolyTime_dualLiftRounds.comp
    ((QuantumDGSInput.enc_basisB_polyTime hinpR).prod
      (QuantumDGSInput.computableInPolyTime_maxDualDistSq.comp hinpR))
  have hrowsR := IntTable.enc_numRows_polyTime (QuantumDGSInput.enc_basisB_polyTime hinpR)
  have hbitW := RegevStepParams.enc_bitWidth_polyTime (computableInPolyTime_regevStepParams.comp
    (computableInPolyTime_roundStepInput.comp
      (hinpR.prod (QuantumDGSRound.enc_round_polyTime α encCtx (id' (encIn := eR))))))
  have hnt : ComputableInPolyTime ntOf eR encUnary := unary_mul' hrowsR hbitW
  obtain ⟨wU, wPrep, prepCodes, wPost, postCodes, hwU, houtOffU, hgU, hinit_le, hout_le, hwPost_le,
      hwP_le, hlePrep, hclsPrep, hPrepKet, hclsPost, hPostKet, hgUWF⟩ :=
    exists_deferredRoundsPostCircuit (enc := encQRoundCoins encCtx)
      (initLen := fun s => ntOf s.1) (K := fun s => Kfn s.1)
      (postLen := fun s => ((cfg s.1.ctx).basisB.numRows + (cfg s.1.ctx).basisB.numRows) *
        (regevStepParams (roundStepInput (cfg s.1.ctx) s.1.round)).bitWidth)
      (rW := rW) (rOrc := fun s i => O.gates (s.1.ctx, cL s i))
      (prepFn := fun s i bs =>
        quantumLiftPrepBits O evalSamp bSamp s.1.ctx s.1.round s.1.pool s.2 i bs)
      (postFn := fun s bs => quantumLiftPostBits O bSamp s.1.ctx s.1.round s.1.pool s.2 bs)
      (hnt.comp (fst eR encBits)) (hKfn.comp (fst eR encBits)) hrW
      (O.hgates.comp ((hctxR.comp ((fst eR encBits).comp
        (fst (encQRoundCoins encCtx) encUnary))).prod
          (computableInPolyTime_quantumLiftCoinLWE O hbSamp)))
      ((unary_mul' (unary_add' hrowsR hrowsR) hbitW).comp (fst eR encBits))
      (computableInPolyTime_quantumLiftPrepBits hcfg hgd O hevalSamp hbSamp)
      (computableInPolyTime_quantumLiftPostBits hcfg O hbSamp) (fun _ _ _ => O.hwellFormed _)
  let outOffU (s : QuantumDGSRound α × List Bool) := deferredRoundOffset (ntOf s.1) (rW s) (Kfn s.1)
  let gU (s : QuantumDGSRound α × List Bool) : List GateCode :=
    deferredRoundsCodes (ntOf s.1) (deferredRoundsRange (Kfn s.1) (rW s)
      (fun i => prepCodes (s, i)) (fun i => O.gates (s.1.ctx, cL s i))) ++ postCodes s
  refine ⟨fun r => Kfn r * (bSamp r + O.coinLen r.ctx), wU, outOffU, gU,
    unary_mul' hKfn (unary_add' hbSamp (O.hcoinLen.comp hctxR)),
    hwU, houtOffU, hgU, fun a k pool c => hinit_le (⟨a, k, pool⟩, c),
    fun a k pool c => hout_le (⟨a, k, pool⟩, c), hgUWF, ?_⟩
  intro a k pool n B hbasis hB _ _ _ Ru d₀ hd hnoWrap u z hu hz hout
  have hbd (c : List Bool) :=
    let sc := (⟨a, k, pool⟩, c)
    uncomputeFailProb_quantumLiftBDD_le O evalSamp bSamp a k pool c hbasis hB
      (fun _ hi => hwP_le sc _ hi) (fun i _ => hlePrep sc i) (fun i _ => hclsPrep sc i)
      (fun i hi => hPrepKet sc i hi) (hout c) (hwPost_le sc)
      (hclsPost sc) (hPostKet sc) hd hnoWrap u z hu hz
  refine (tsum_toReal_mul_le_bind_toOuterMeasure (BitString.uniformList _) _ _ _
    (fun _ => uncomputeFailProb_nonneg ..) hbd).trans (le_of_eq ?_)
  rw [bind_uniformList_quantumLiftStepPMF_eq O evalSamp bSamp hlawSamp a k pool hbasis,
    quantumDualBDDFromPool, quantumLiftLoopPMF, PMF.toOuterMeasure_map_apply]
  rfl

end DeferredLiftAssemble

private theorem unscaledAffineShiftTarget_dist_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (inp : QuantumDGSInput) (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hα : 0 < inp.alphaSq) (hpre : 0 < inp.schedule.preFinalWidthSq)
    {k : ℕ} (hk : k ≤ inp.schedule.stepCount) (hwk : 0 < inp.schedule.widthSq k)
    {d₀ : ℝ}
    (hd₀_eq : d₀ = |(B.det : ℝ)| * √(inp.alphaSq : ℝ) * (inp.modulus : ℝ) /
      (√2 * √(inp.schedule.widthSq k : ℝ)))
    (hnoWrap : let p := regevStepParams (roundStepInput inp k)
      2 * (p.gridScale : ℝ) * (‖matR (scaledDualBasis B)‖ * (p.uRadius : ℝ) + d₀) <
        ((2 ^ p.bitWidth : ℕ) : ℝ))
    (u z : Fin n → ℤ)
    (hu : ‖toVecℤ u‖ ≤ ((regevStepParams (roundStepInput inp k)).uRadius : ℝ))
    (hz : ‖toVecℤ z‖ ≤ ((regevStepParams (roundStepInput inp k)).gridScale : ℝ) * d₀) :
    let p := regevStepParams (roundStepInput inp k)
    let B₀ := scaledDualBasis B
    let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
    let t₀ : Fin n → ℚ := fun i => ((y i).valMinAbs : ℚ) / (p.gridScale : ℚ) / (B.det : ℚ)
    unscaleTargetVec inp.basisB (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y) = List.ofFn t₀ ∧
      BDD.IsSolution (intLattice B₀) d₀ (qftGridTarget p.gridScale (2 ^ p.bitWidth) y)
        (toVecℤ (B₀ *ᵥ u)) ∧
      ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B u‖ ≤
        √(inp.alphaSq : ℝ) * (inp.modulus : ℝ) / (√2 * √(inp.schedule.widthSq k : ℝ)) ∧
      ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B u‖ ^ 2 ≤ (inp.maxDualDistSq : ℝ) := by
  intro p B₀ y t₀
  have hsol := (bdd_isSolution_affineLatticeShift B₀
    (regevStepParams_gridScale_spec hbasis hB).1 hnoWrap hu hz).2
  have hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B u‖ ≤
      √(inp.alphaSq : ℝ) * (inp.modulus : ℝ) / (√2 * √(inp.schedule.widthSq k : ℝ)) := by
    have hdiff : WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B u =
        ((B.det : ℝ)⁻¹) • (qftGridTarget p.gridScale (2 ^ p.bitWidth) y - toVecℤ (B₀ *ᵥ u)) :=
      PiLp.ext fun i => by
        have hmv := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i)
          (toVecℤ_scaledDualBasis_mulVec hB u)
        simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          qftGridTarget, t₀, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, B₀, dualLatticeVec]
          at hmv ⊢
        rw [hmv]
        field_simp [Int.cast_ne_zero.mpr hB]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
    refine (mul_le_mul_of_nonneg_left hsol.dist_le (by positivity)).trans_eq ?_
    rw [hd₀_eq]
    field_simp [(abs_pos.mpr (Int.cast_ne_zero.mpr hB)).ne']
  refine ⟨List.ext_getElem (by simp [unscaleTargetVec, hbasis]) fun i hi _ => by
      have hin : i < n := by simpa [unscaleTargetVec, hbasis] using hi
      simp [unscaleTargetVec, qftGridTargetList, hbasis, detIntTable_ofMatrix, t₀,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hin],
    hsol, hdist, (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans ?_⟩
  simp only [div_pow, mul_pow, Real.sq_sqrt (Rat.cast_nonneg.mpr hα.le), Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (Rat.cast_nonneg.mpr hwk.le), QuantumDGSInput.maxDualDistSq, Rat.cast_div,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
    linarith [(Rat.cast_le (K := ℝ)).mpr (inp.schedule.preFinalWidthSq_le_widthSq hpre.le hk)])

/-! ### 2. Compiled Quantum-Oracle Step Bundle and Iterative Quantum `DGS` -/

section IterativeQuantumDGS

private def qRoundPrimalInst (inp : QuantumDGSInput) (k : ℕ) : AffineShiftInstance :=
  let p := regevStepParams (roundStepInput inp k)
  ⟨p.bitWidth, (p.gridScale : ℤ), inp.basisB⟩

private structure CompiledQuantumOracleStep {α : Type} (encCtx : α ↪ List Bool)
    (cfg : α → QuantumDGSInput) (gridDepth : α → ℕ)
    (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
      (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount)) where
  coinLen : QuantumDGSRound α → ℕ
  width : QuantumDGSRound α × List Bool → ℕ
  gates : QuantumDGSRound α × List Bool → List GateCode
  wU : QuantumDGSRound α × List Bool → ℕ
  outOffU : QuantumDGSRound α × List Bool → ℕ
  gU : QuantumDGSRound α × List Bool → List GateCode
  hcoinLen : ComputableInPolyTime coinLen (QuantumDGSRound.enc α encCtx) encUnary
  hwidth : ComputableInPolyTime width (encProd (QuantumDGSRound.enc α encCtx) encBits) encUnary
  hgates : ComputableInPolyTime gates (encProd (QuantumDGSRound.enc α encCtx) encBits)
    (encList encGateCode)
  hwellFormed : ∀ s, ∀ g ∈ gates s, g.WellFormed (width s)
  houtU : ∀ s, outOffU s + ((cfg s.1.ctx).basisB.numRows + (cfg s.1.ctx).basisB.numRows) *
    (regevStepParams (roundStepInput (cfg s.1.ctx) s.1.round)).bitWidth ≤ wU s
  hclose : ∀ (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0),
    let sInp := roundStepInput (cfg a) k
    let p := regevStepParams sInp
    let B₀ := scaledDualBasis B
    ∀ (hnext : 0 < sInp.nextWidthSq) {d₀ : ℝ},
      d₀ ≤ |(B.det : ℝ)| * √(sInp.dualDistSq : ℝ) →
      2 * d₀ < minimum (intLattice B₀) →
      √2 * √(n : ℝ) ≤ d₀ / (|(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))) →
      have hout' : outOffU (⟨a, k, pool⟩, coins) + (n + n) * p.bitWidth ≤
          wU (⟨a, k, pool⟩, coins) :=
        by simpa only [hbasis, RowTable.numRows_ofMatrix] using houtU (⟨a, k, pool⟩, coins)
      CloseTo
        (measureOut
          ((Circuit.ofCodes (width (⟨a, k, pool⟩, coins)) (gates (⟨a, k, pool⟩, coins))).run
            (inputState (width (⟨a, k, pool⟩, coins)) []))
          (Circuit.norm_run _ _)
          (fun y => qftDualDecodeCoordsBits (roundDecodeInst (cfg a) k) (List.ofFn y)))
        ((discreteGaussian (intLattice B) √(sInp.nextWidthSq : ℝ)
            (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hnext)) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (ENNReal.ofReal (1 / ((max 1 (cfg a).invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) +
          √2 * √(bddBallQuantumFailMass p.gridScale (p.windowWidth : ℝ)
            (|(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))) (p.uRadius : ℝ) d₀
            fun (u z : Fin n → ℤ) =>
              let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ p.bitWidth))) ++
                encodeVecModPow2 (fun i => (z i : ZMod (2 ^ p.bitWidth)))
              uncomputeFailProb (wU (⟨a, k, pool⟩, coins)) ((n + n) * p.bitWidth)
                (outOffU (⟨a, k, pool⟩, coins)) hout' (gU (⟨a, k, pool⟩, coins))
                (affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix B₀⟩
                  encPair)
                (BitString.ofList ((n + n) * p.bitWidth) encPair))))
  hfail : ∀ (a : α) (k : ℕ) (pool : List (List ℤ)) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (_hB : B.det ≠ 0),
    let inp := cfg a
    let p := regevStepParams (roundStepInput inp k)
    let B₀ := scaledDualBasis B
    ∀ {Ru d₀ : ℝ}, 2 * d₀ < minimum (intLattice B₀) →
      2 * (p.gridScale : ℝ) * (‖matR B₀‖ * Ru + d₀) < ((2 ^ p.bitWidth : ℕ) : ℝ) →
      ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (p.gridScale : ℝ) * d₀ →
        let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
        let dualInp : BDDInput := ⟨inp.secParam, inp.basisB,
          unscaleTargetVec inp.basisB (qftGridTargetList p.gridScale (2 ^ p.bitWidth) y),
          inp.maxDualDistSq⟩
        let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ p.bitWidth))) ++
          encodeVecModPow2 (fun i => (z i : ZMod (2 ^ p.bitWidth)))
        (∑' coins : List Bool, (BitString.uniformList (coinLen ⟨a, k, pool⟩) coins).toReal *
          uncomputeFailProb (wU (⟨a, k, pool⟩, coins)) ((n + n) * p.bitWidth)
            (outOffU (⟨a, k, pool⟩, coins))
            (by simpa only [hbasis, RowTable.numRows_ofMatrix] using houtU (⟨a, k, pool⟩, coins))
            (gU (⟨a, k, pool⟩, coins))
            (affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix B₀⟩ encPair)
            (BitString.ofList ((n + n) * p.bitWidth) encPair)) ≤
          ((quantumDualBDDFromPool O a inp.alphaSq inp.noiseBits pool dualInp).toOuterMeasure
            {c | ¬ BDD.IsSolution (intLattice B₀) d₀
              (qftGridTarget p.gridScale (2 ^ p.bitWidth) y)
              (toVecℤ fun i : Fin n =>
                (intTableMulVec (scaledDualIntTable inp.basisB) c).getD i.val 0)}).toReal

section CompiledQuantumStep

variable {α : Type} {encCtx : α ↪ List Bool}
  {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
  {O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
    (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount)}

private theorem nonempty_compiledQuantumOracleStep
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary) :
    Nonempty (CompiledQuantumOracleStep encCtx cfg gridDepth O) := by
  let eR := QuantumDGSRound.enc α encCtx
  obtain ⟨coinLen, wU, outOffU, gU, hcoinLen, hwU, houtOffU, hgU, hmU, houtU, hgUWF, hfail⟩ :=
    exists_quantumLiftBDD_circuit hcfg hgd O
  have hinpS := hcfg.comp (QuantumDGSRound.enc_ctx_polyTime α encCtx (fst eR encBits))
  have hroundS := QuantumDGSRound.enc_round_polyTime α encCtx (fst eR encBits)
  have hsInpS : ComputableInPolyTime (fun s : QuantumDGSRound α × List Bool =>
      roundStepInput (cfg s.1.ctx) s.1.round) (encQRoundCoins encCtx) RegevStepInput.enc :=
    computableInPolyTime_roundStepInput.comp (hinpS.prod hroundS)
  have hpS := computableInPolyTime_regevStepParams.comp hsInpS
  have hpInstS := computableInPolyTime_regevStepPrepInst.comp hsInpS
  have hprimalS : ComputableInPolyTime (fun s : QuantumDGSRound α × List Bool =>
      qRoundPrimalInst (cfg s.1.ctx) s.1.round) (encQRoundCoins encCtx) encAffineShiftInstance :=
    encAffineShiftInstance_mk_polyTime (RegevStepParams.enc_bitWidth_polyTime hpS)
      (intBin_natCast.comp (RegevStepParams.enc_gridScale_polyTime hpS))
      (QuantumDGSInput.enc_basisB_polyTime hinpS)
  obtain ⟨wP, gP, _, _, hwP, hgP, hwP_le, _, _, hgP_wf, hgP_acc⟩ := exists_productGaussianPrepFamily
  obtain ⟨w, G, hw, hG, -, hG_wf, hsem⟩ := exists_regevQuantumOracleStepCompiledPrimal_of_prep
    (enc := encQRoundCoins encCtx)
    (inst := fun s : QuantumDGSRound α × List Bool => qRoundPrimalInst (cfg s.1.ctx) s.1.round)
    hprimalS hwU houtOffU hgU (fun s => hmU s.1.ctx s.1.round s.1.pool s.2)
    (fun s => houtU s.1.ctx s.1.round s.1.pool s.2) hgUWF (hwP.comp hpInstS) (hgP.comp hpInstS)
    (fun _ => hgP_wf _) (RegevStepParams.enc_invEps_polyTime hpS)
  refine ⟨⟨coinLen, w, G, wU, outOffU, gU, hcoinLen, hw, hG, hG_wf,
    fun s => houtU s.1.ctx s.1.round s.1.pool s.2, ?_,
    fun a k pool _ _ hbasis hB _ _ hd hnoWrap u z hu hz =>
      hfail a k pool hbasis hB hd hnoWrap u z hu hz fun c => by
        simpa only [hbasis, RowTable.numRows_ofMatrix] using houtU a k pool c⟩⟩
  intro a k pool coins n B hbasis hB sInp p B₀ hnext d₀ hd_le hmin hds hout'
  rw [show roundDecodeInst (cfg a) k = ⟨p.bitWidth, (p.gridScale : ℤ),
    scaledDualIntTable (RowTable.ofMatrix B)⟩ by simp [roundDecodeInst, sInp, p, hbasis]]
  exact regevStep_closeTo_of_primal_spec hwP_le hgP_acc hbasis hB hnext hd_le hmin hds
    fun hnt hT hRu hd0' hmin' hnw hR hδ0 hδ1 hM hεp hεc =>
      hsem (⟨a, k, pool⟩, coins) (by simp [qRoundPrimalInst, sInp, hbasis]) hB hnt hT
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hnext)) hRu hd0' hmin' hnw hR hδ0 hδ1 hM hεp hεc
        (w (⟨a, k, pool⟩, coins)) le_rfl

private noncomputable def chooseQuantumStep
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary) :
    CompiledQuantumOracleStep encCtx cfg gridDepth O :=
  Classical.choice (nonempty_compiledQuantumOracleStep hcfg hgd)

private noncomputable def CompiledQuantumOracleStep.sample
    (cs : CompiledQuantumOracleStep encCtx cfg gridDepth O) (a : α) (k : ℕ)
    (pool : List (List ℤ)) : PMF (List ℤ) :=
  regevDGSStepSample (cs.coinLen ⟨a, k, pool⟩)
    (fun coins => cs.width (⟨a, k, pool⟩, coins))
    (fun coins => cs.gates (⟨a, k, pool⟩, coins)) (roundDecodeInst (cfg a) k)

private noncomputable def CompiledQuantumOracleStep.nextPool
    (cs : CompiledQuantumOracleStep encCtx cfg gridDepth O) (a : α) (k : ℕ)
    (pool : List (List ℤ)) : PMF (List (List ℤ)) :=
  regevDGSNextPool (cfg a).poolSize
    (fun p => cs.coinLen ⟨a, k, p⟩)
    (fun p coins => cs.width (⟨a, k, p⟩, coins))
    (fun p coins => cs.gates (⟨a, k, p⟩, coins)) (roundDecodeInst (cfg a) k) pool

private noncomputable def CompiledQuantumOracleStep.poolLoop
    (cs : CompiledQuantumOracleStep encCtx cfg gridDepth O) (rounds : ℕ) (a : α) :
    PMF (List (List ℤ)) :=
  (regevDGSInitPool (cfg a)).bind fun p₀ =>
    Fin.foldlM rounds (fun p i => cs.nextPool a i.val p) p₀

private noncomputable def CompiledQuantumOracleStep.bddFailProb
    (cs : CompiledQuantumOracleStep encCtx cfg gridDepth O) (a : α) (k : ℕ) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (pool : List (List ℤ)) (coins : List Bool) (u z : Fin n → ℤ) : ℝ :=
  let p := regevStepParams (roundStepInput (cfg a) k)
  let encPair := encodeVecModPow2 (fun i => (u i : ZMod (2 ^ p.bitWidth))) ++
    encodeVecModPow2 (fun i => (z i : ZMod (2 ^ p.bitWidth)))
  uncomputeFailProb (cs.wU (⟨a, k, pool⟩, coins)) ((n + n) * p.bitWidth)
    (cs.outOffU (⟨a, k, pool⟩, coins))
    (by simpa only [hbasis, RowTable.numRows_ofMatrix] using cs.houtU (⟨a, k, pool⟩, coins))
    (cs.gU (⟨a, k, pool⟩, coins))
    (affineShiftModPow2Bits ⟨p.bitWidth, (p.gridScale : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩
      encPair)
    (BitString.ofList ((n + n) * p.bitWidth) encPair)

private theorem CompiledQuantumOracleStep.bdd_failProb_le
    (cs : CompiledQuantumOracleStep encCtx cfg gridDepth O) (a : α) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hq : 2 ≤ (cfg a).modulus) (hα : 0 < (cfg a).alphaSq)
    (hpre : 0 < (cfg a).schedule.preFinalWidthSq)
    {k : ℕ} (hk : k ≤ (cfg a).schedule.stepCount) (hwk : 0 < (cfg a).schedule.widthSq k)
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hη : √2 * ((cfg a).modulus : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).schedule.widthSq k : ℝ))
    (hO : letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          torusGridLWESample (cfg a).modulus (gridDepth a) s
            (torusGridGaussian (cfg a).modulus (gridDepth a) β)).bind fun X =>
          O.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal)
    {d₀ : ℝ}
    (hd₀_eq : d₀ = |(B.det : ℝ)| * √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ) /
      (√2 * √((cfg a).schedule.widthSq k : ℝ)))
    (hmin : 2 * d₀ < minimum (intLattice (scaledDualBasis B)))
    (hnoWrap : let p := regevStepParams (roundStepInput (cfg a) k)
      2 * (p.gridScale : ℝ) * (‖matR (scaledDualBasis B)‖ * (p.uRadius : ℝ) + d₀) <
        ((2 ^ p.bitWidth : ℕ) : ℝ))
    (u z : Fin n → ℤ)
    (hu : ‖toVecℤ u‖ ≤ ((regevStepParams (roundStepInput (cfg a) k)).uRadius : ℝ))
    (hz : ‖toVecℤ z‖ ≤ ((regevStepParams (roundStepInput (cfg a) k)).gridScale : ℝ) * d₀) :
    let μ_pool := (PMF.iid ((discreteGaussian (intLattice B) √((cfg a).schedule.widthSq k : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk)) 0).map
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) (cfg a).poolSize).map List.ofFn
    (∑' q : List (List ℤ) × List Bool,
      ((μ_pool.bind fun pool => (BitString.uniformList (cs.coinLen ⟨a, k, pool⟩)).map (pool, ·))
        q).toReal * cs.bddFailProb a k hbasis q.1 q.2 u z) ≤
      (dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq : ℝ) *
        (δ_lwe + ((cfg a).sampleCount : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ (cfg a).noiseBits)) := by
  intro μ_pool
  let p := regevStepParams (roundStepInput (cfg a) k)
  let B₀ := scaledDualBasis B
  have : NeZero (cfg a).modulus := ⟨by omega⟩
  let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
  let t₀ : Fin n → ℚ := fun i => ((y i).valMinAbs : ℚ) / (p.gridScale : ℚ) / (B.det : ℚ)
  obtain ⟨ht₀_eq, hsol, hdist, hsq⟩ :=
    unscaledAffineShiftTarget_dist_le (cfg a) hbasis hB hα hpre hk hwk hd₀_eq hnoWrap u z hu hz
  let dualInp : BDDInput := ⟨(cfg a).secParam, RowTable.ofMatrix B, List.ofFn t₀,
    (cfg a).maxDualDistSq⟩
  let μ_bdd := μ_pool.bind fun pool =>
    quantumDualBDDFromPool O a (cfg a).alphaSq (cfg a).noiseBits pool dualInp
  refine (tsum_bind_uniform_unit_eq μ_pool (fun pool => cs.coinLen ⟨a, k, pool⟩)
    (fun pool coins => cs.bddFailProb a k hbasis pool coins u z)
    (fun _ _ => uncomputeFailProb_nonneg ..) (fun _ _ => uncomputeFailProb_le_one ..)).trans_le ?_
  refine (tsum_toReal_mul_le_bind_toOuterMeasure μ_pool
    (fun pool => quantumDualBDDFromPool O a (cfg a).alphaSq (cfg a).noiseBits pool dualInp) _ _
    (fun _ => tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (uncomputeFailProb_nonneg ..))
    (fun pool => by
      simpa only [dualInp, ← hbasis, ht₀_eq] using cs.hfail a k pool hbasis hB
        hmin hnoWrap u z hu hz)).trans ?_
  refine (toOuterMeasure_toReal_mono μ_bdd (t := ({List.ofFn u}ᶜ : Set (List ℤ))) ?_).trans ?_
  · intro c hc heq
    apply hc
    rw [Set.mem_singleton_iff.mp heq, hbasis, scaledDualIntTable_ofMatrix]
    simpa only [B₀, intTableMulVec_getD (RowTable.ofMatrix (scaledDualBasis B))
      (scaledDualBasis B) rfl rfl (fun r c => RowTable.entry_ofMatrix_of_lt _ r.isLt c.isLt),
      show (fun j : Fin n => (List.ofFn u).getD j.val 0) = u from funext fun _ => by simp]
      using hsol
  · have hsucc := quantumDualBDDFromPool_succProb_ge_of_closeTo (noiseBits := (cfg a).noiseBits)
      (secParam := (cfg a).secParam) O a hq B hB t₀ u (cfg a).maxDualDistSq (cfg a).alphaSq hα
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk)) hε le_rfl hη hdist hsq μ_pool
      (by
        rw [ENNReal.ofReal_zero, ← hbasis]
        exact CloseTo.refl _) hO
    rw [hbasis]
    linarith [toOuterMeasure_toReal_add_compl μ_bdd {List.ofFn u}, hsucc]

private theorem CompiledQuantumOracleStep.closeTo_round_nextPool
    (cs : CompiledQuantumOracleStep encCtx cfg gridDepth O) (a : α) (outSize : ℕ) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hn : 0 < n) (hq : 2 ≤ (cfg a).modulus)
    (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε) (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hO : letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          torusGridLWESample (cfg a).modulus (gridDepth a) s
            (torusGridGaussian (cfg a).modulus (gridDepth a) β)).bind fun X =>
          O.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal)
    {k : ℕ} (hk : k ≤ (cfg a).schedule.stepCount)
    (hwk : 0 < (cfg a).schedule.widthSq k) (hwk1 : 0 < (cfg a).schedule.widthSq (k + 1)) :
    let toCoords : intLattice B → List ℤ :=
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
    let μk := (PMF.iid ((discreteGaussian (intLattice B) √((cfg a).schedule.widthSq k : ℝ)
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk)) 0).map toCoords) (cfg a).poolSize).map List.ofFn
    let νk1 := (discreteGaussian (intLattice B) √((cfg a).schedule.widthSq (k + 1) : ℝ)
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk1)) 0).map toCoords
    CloseTo
      (μk.bind (regevDGSNextPool outSize (fun p => cs.coinLen ⟨a, k, p⟩)
        (fun p coins => cs.width (⟨a, k, p⟩, coins))
        (fun p coins => cs.gates (⟨a, k, p⟩, coins)) (roundDecodeInst (cfg a) k)))
      ((PMF.iid νk1 outSize).map List.ofFn)
      (ENNReal.ofReal ((outSize : ℝ) * (cfg a).stepError ε δ_lwe)) := by
  intro toCoords μk νk1
  have hα := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have hη := (cfg a).schedule.smoothing_le_sqrt_widthSq B
    (by simp [QuantumDGSInput.schedule, hbasis]) hn hα ε htarget hk
  obtain ⟨hd_eq, hds, -⟩ :=
    (cfg a).schedule.step_radius_div_width_ge hbasis hB hn htarget_pos hαq k (cfg a).invStepEps
  have hmin := two_mul_scaledDualRadius_lt_minimum hn hB (cfg a).modulus hε
    (Real.sqrt_lt_sqrt (Rat.cast_nonneg.mpr hα.le) hα_lt) hη
  let p := regevStepParams (roundStepInput (cfg a) k)
  simpa only [QuantumDGSInput.stepError, hbasis, RowTable.numRows_ofMatrix] using
    closeTo_bind_regevDGSNextPool_of_quantum_failProb μk νk1 outSize _ _ _
      (roundDecodeInst (cfg a) k) (M := p.gridScale) (T := (p.windowWidth : ℝ))
      (Ru := (p.uRadius : ℝ)) (s := |(B.det : ℝ)| / (√2 * √((cfg a).schedule.widthSq (k + 1) : ℝ)))
      (d := |(B.det : ℝ)| * √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ) /
        (√2 * √((cfg a).schedule.widthSq k : ℝ)))
      (ε_base := 1 / ((max 1 (cfg a).invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)))
      (failProb := cs.bddFailProb a k hbasis) (by positivity)
      (fun _ _ _ _ _ _ => uncomputeFailProb_nonneg ..)
      (fun _ _ _ _ _ _ => uncomputeFailProb_le_one ..)
      (fun pool _ coins _ =>
        cs.hclose a k pool coins hbasis hB hwk1 hd_eq.le hmin hds)
      (cs.bdd_failProb_le a hbasis hB hq hα ((cfg a).schedule.preFinalWidthSq_pos
        (by simp [QuantumDGSInput.schedule, hbasis, hn])
        (by simp [QuantumDGSInput.schedule]; omega) hα htarget_pos)
        hk hwk hε hη hO rfl hmin (regevStepParams_noWrap hbasis hd_eq.le))

end CompiledQuantumStep

section MainQuantumSamplers

variable {α : Type} {encCtx : α ↪ List Bool}
  {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
  (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
  (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
  (O : QuantumLWESolverCircuit encCtx (fun a => (cfg a).basisB.numRows)
    (fun a => (cfg a).modulus) gridDepth (fun a => (cfg a).sampleCount))

/-- Finite-parameter iterative quantum `DGS` basis-coordinate sampler backed by a
`QuantumLWESolverCircuit` `O`. -/
noncomputable def quantumDGSCoordsFromQuantumLWE (a : α) : PMF (List ℤ) :=
  let cs := chooseQuantumStep (O := O) hcfg hgd
  let S := (cfg a).schedule.stepCount
  (cs.poolLoop S a).bind (cs.sample a S)

/-- Finite-parameter iterative quantum `DGS` ambient-coordinate (`intLatticeCoords`) sampler backed
by a `QuantumLWESolverCircuit` `O`. -/
noncomputable def quantumDGSFromQuantumLWE (a : α) : PMF (List ℤ) :=
  (quantumDGSCoordsFromQuantumLWE hcfg hgd O a).map (intTableMulVec (cfg a).basisB)

/-- `quantumDGSFromQuantumLWE` is the `intTableMulVec` pushforward of
`quantumDGSCoordsFromQuantumLWE`. -/
theorem quantumDGSFromQuantumLWE_eq_map (a : α) :
    quantumDGSFromQuantumLWE hcfg hgd O a =
      (quantumDGSCoordsFromQuantumLWE hcfg hgd O a).map (intTableMulVec (cfg a).basisB) := by rfl

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDGSCoordsFromQuantumLWE`. -/
theorem isHybridQPTOn_quantumDGSCoordsFromQuantumLWE :
    IsHybridQPTOn encCtx (encList encIntBin) (quantumDGSCoordsFromQuantumLWE hcfg hgd O) := by
  let cs := chooseQuantumStep (O := O) hcfg hgd
  have hS : ComputableInPolyTime (fun a => (cfg a).schedule.stepCount) encCtx encUnary :=
    RegevScheduleInput.computableInPolyTime_stepCount.comp
      (QuantumDGSInput.computableInPolyTime_schedule.comp hcfg)
  exact (isHybridQPTOn_regevDGSPoolLoop hcfg cs.hcoinLen cs.hwidth cs.hgates cs.hwellFormed hS
    ).bind_with ((isHybridQPTOn_regevDGSStepSample hcfg cs.hcoinLen cs.hwidth cs.hgates
      cs.hwellFormed).preprocess (QuantumDGSRound.enc_mk_polyTime α encCtx (fst encCtx encDGSPool)
        (hS.comp (fst encCtx encDGSPool)) (snd encCtx encDGSPool)))

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDGSFromQuantumLWE`. -/
theorem isHybridQPTOn_quantumDGSFromQuantumLWE :
    IsHybridQPTOn encCtx (encList encIntBin) (quantumDGSFromQuantumLWE hcfg hgd O) :=
  (isHybridQPTOn_quantumDGSCoordsFromQuantumLWE hcfg hgd O).map_with <| by
    have _ := computableInPolyTime_intTableMulVec
    polytime

/-- Dimension-zero boundary contract: whenever `(cfg a).basisB.numRows = 0`, both
`quantumDGSCoordsFromQuantumLWE` and `quantumDGSFromQuantumLWE` return `PMF.pure []`. -/
theorem quantumDGSFromQuantumLWE_of_numRows_eq_zero {a : α} (h0 : (cfg a).basisB.numRows = 0) :
    quantumDGSCoordsFromQuantumLWE hcfg hgd O a = PMF.pure [] ∧
      quantumDGSFromQuantumLWE hcfg hgd O a = PMF.pure [] := by
  have hc : quantumDGSCoordsFromQuantumLWE hcfg hgd O a = PMF.pure [] := by
    unfold quantumDGSCoordsFromQuantumLWE
    dsimp only
    exact (congrArg _ (funext fun p => regevDGSStepSample_of_numRows_zero _ _ _ h0 _ _)).trans
      (PMF.bind_const _ _)
  exact ⟨hc, by simp [quantumDGSFromQuantumLWE, hc,
    List.eq_nil_of_length_eq_zero ((length_intTableMulVec _ _).trans h0)]⟩

/-- **Finite-parameter basis-coordinate `CloseTo` bound for `quantumDGSCoordsFromQuantumLWE`**:
matches `QuantumDGSFromLWE` and `TorusQuantumDGS` with an arbitrary fixed-width unitary
`QuantumLWESolverCircuit` `O`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches QuantumDGSFromLWE)
theorem closeTo_quantumDGSCoordsFromQuantumLWE (a : α) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hq : 2 ≤ (cfg a).modulus) (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε) (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hO : letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          torusGridLWESample (cfg a).modulus (gridDepth a) s
            (torusGridGaussian (cfg a).modulus (gridDepth a) β)).bind fun X =>
          O.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal) :
    let inp := cfg a
    let S := inp.schedule.stepCount
    let N := inp.poolSize
    CloseTo (quantumDGSCoordsFromQuantumLWE hcfg hgd O a)
      ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal ((N : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((S * N + 1 : ℕ) : ℝ) * inp.stepError ε δ_lwe)) := by
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(quantumDGSFromQuantumLWE_of_numRows_eq_zero hcfg hgd O (by simp [hbasis])).1,
      show ((discreteGaussian (intLattice B) √((cfg a).targetWidthSq : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) = PMF.pure [] from by
        simp only [List.ofFn_zero]; exact PMF.map_const _ []]
    exact (CloseTo.refl _).mono bot_le
  · let cs := chooseQuantumStep (O := O) hcfg hgd
    have hw (k : ℕ) : 0 < (cfg a).schedule.widthSq k :=
      (cfg a).schedule.widthSq_pos (by simp [QuantumDGSInput.schedule, hbasis, hn])
        (by simp [QuantumDGSInput.schedule]; omega) (alphaSq_pos_of_alpha_mul_q_ge hn hαq)
        htarget_pos k
    have herr0 : 0 ≤ (cfg a).stepError ε δ_lwe := by unfold QuantumDGSInput.stepError; positivity
    set S := (cfg a).schedule.stepCount
    let ideal (k : ℕ) : PMF (List ℤ) :=
      (discreteGaussian (intLattice B) √((cfg a).schedule.widthSq k : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr (hw k))) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
    have hloop := closeTo_iterativeQuantumDGS_pool (regevDGSInitPool (cfg a)) ideal (cfg a).poolSize
      S (fun k p => cs.coinLen ⟨a, k, p⟩) (fun k p coins => cs.width (⟨a, k, p⟩, coins))
      (fun k p coins => cs.gates (⟨a, k, p⟩, coins)) (fun k => roundDecodeInst (cfg a) k)
      (by positivity) herr0
      (closeTo_regevDGSInitPool hbasis hB hn (by omega)
        (alphaSq_pos_of_alpha_mul_q_ge hn hαq) htarget_pos)
      (fun k hk => cs.closeTo_round_nextPool a (cfg a).poolSize hbasis hB hn hq htarget_pos hαq hε
        hα_lt htarget hO (by omega) (hw k) (hw (k + 1)))
    have hwS1 : 0 < (cfg a).schedule.widthSq (S + 1) := by
      simpa only [S, RegevScheduleInput.widthSq_stepCount_succ, QuantumDGSInput.schedule] using
        htarget_pos
    have hlast1 := (cs.closeTo_round_nextPool a 1 hbasis hB hn hq htarget_pos hαq hε hα_lt htarget
      hO le_rfl (hw S) hwS1).map (fun xs : List (List ℤ) => xs.headD [])
    have hiid1 (μ : PMF (List ℤ)) : ((PMF.iid μ 1).map List.ofFn).map (fun xs => xs.headD []) = μ :=
      by simp [PMF.iid, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.pure_map]
    rw [PMF.map_bind, hiid1, Nat.cast_one, one_mul] at hlast1
    simp only [regevDGSNextPool, hiid1, RegevScheduleInput.widthSq_stepCount_succ] at hlast1
    refine ((hloop.bind_left (cs.sample a S)).trans hlast1).mono ?_
    rw [← ENNReal.ofReal_add (by positivity) herr0]
    exact ENNReal.ofReal_le_ofReal (by cast_linarith)

/-- **Finite-parameter ambient-coordinate `CloseTo` bound for `quantumDGSFromQuantumLWE`**. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches QuantumDGSFromLWE)
theorem closeTo_quantumDGSFromQuantumLWE (a : α) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hq : 2 ≤ (cfg a).modulus) (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε) (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hO : letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          torusGridLWESample (cfg a).modulus (gridDepth a) s
            (torusGridGaussian (cfg a).modulus (gridDepth a) β)).bind fun X =>
          O.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal) :
    let inp := cfg a
    let S := inp.schedule.stepCount
    let N := inp.poolSize
    CloseTo (quantumDGSFromQuantumLWE hcfg hgd O a)
      ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map intLatticeCoords)
      (ENNReal.ofReal ((N : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((S * N + 1 : ℕ) : ℝ) * inp.stepError ε δ_lwe)) := by
  have h := (closeTo_quantumDGSCoordsFromQuantumLWE hcfg hgd O a hbasis hB hq htarget_pos hαq hε
    hα_lt htarget hO).map (intTableMulVec (cfg a).basisB)
  rw [PMF.map_comp] at h
  have hcomp : intTableMulVec (cfg a).basisB ∘
      (fun v : intLattice B => List.ofFn fun j => (intLatticeBasis B hB).repr v j) =
      intLatticeCoords := funext fun v => by
    simp only [Function.comp_apply, hbasis, intTableMulVec_repr_eq_intLatticeCoords hB v]
  rwa [hcomp] at h

end MainQuantumSamplers

end IterativeQuantumDGS

end Cslib.Crypto

end
