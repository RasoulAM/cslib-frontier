/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.LWE.WidthSweep

import CslibFrontier.Computability.Circuit.Quantum.DeferredRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.BlockFold
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Deferred-Measurement Unknown-Width Sweep and Discretization for Quantum LWE Oracles

Independent, unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]), providing
fixed-width quantum-oracle wrappers for the unknown-width search-LWE sweep (`WidthSweep`) and
rounded-Gaussian discretization (`RegevTorusSampler`), together with dimension-padding context
re-indexing (`QuantumLWESolverCircuit.padDim`). This module is **not** registered in
`CslibFrontierResults/` and claims no exact theorem-level correspondence with [Regev2009].

## Scope and model boundaries

* **Fixed-width quantum LWE oracles (`QuantumLWESolverCircuit`):** Wraps a single-width
  `QuantumLWESolverCircuit` into a deferred-measurement multi-round `QuantumLWESolverCircuit`
  implementing the unknown-width sweep over discrete fine-grid torus samples
  `(Fin n → ZMod q) × ZMod (q * 2 ^ g)` (and wraps a rounded-Gaussian `UniformCircuitFamily` at
  depth `g = 0` into a fine-grid torus `QuantumLWESolverCircuit`).
* **Semantic delegation to `WidthSweep`:** Uses `exists_probComp_eval_eq_quantumLWESolver` (from
  `QuantumOracleWire`) to equate `quantumSweepPMF` pointwise with
  `ProbComp.eval (sweepWidthTorusLWESolver ...)`, delegating the amplification and width-sweep
  analysis directly to `succProb_sweepWidthTorusLWESolver_of_seven_eighths`.

## Main definitions

* `Cslib.Crypto.QuantumLWESolverCircuit.padDim`: dimension-padding context re-indexer for
  `QuantumLWESolverCircuit`.
* `Cslib.Crypto.quantumSweepPMF`: full-grid fine-grid torus unknown-width sweep `PMF` semantics
  over a `QuantumLWESolverCircuit`.

## Main results

* `Cslib.Crypto.QuantumLWESolverCircuit.evalPMF_padDim`: exact `evalPMF` agreement on on-dimension
  inputs.
* `Cslib.Crypto.exists_sweptQuantumLWESolverCircuit`,
  `Cslib.Crypto.succProb_sweptQuantumLWESolver_of_seven_eighths`: deferred-measurement unknown-width
  sweep wrapping any `QuantumLWESolverCircuit` with exponential error `1 - (1 / 2) ^ t`.
* `Cslib.Crypto.exists_discretizedQuantumLWESolverCircuit`: fine-grid discretization wrapper for
  rounded-Gaussian (`g = 0`) `UniformCircuitFamily` solvers.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDF and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Probability Cslib.Probability.PMF
open Cslib.ProbComp Cslib.Quantum Cslib.Quantum.GateCode ProbabilityTheory
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real Cslib.Crypto.LWE.TorusGrid RoundedGaussianInput

/-! ### 1. Dimension-Padding Context Re-Indexer (`padDim`) -/

section PadDim

attribute [local irreducible] encNat encUnary

/-- Re-indexes a `QuantumLWESolverCircuit` along a polynomial-time context projection `f : β → α`
and target dimension `n' : β → ℕ`, falling back to a trivial empty circuit whenever `n' b ≠ n (f b)`
and acting identically to `O` whenever `n' b = n (f b)`. -/
@[expose] def QuantumLWESolverCircuit.padDim {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {n q g m : α → ℕ}
    (O : QuantumLWESolverCircuit encA n q g m)
    (hn : ComputableInPolyTime n encA encUnary) (hq : ComputableInPolyTime q encA encNat)
    (hg : ComputableInPolyTime g encA encUnary) (hm : ComputableInPolyTime m encA encUnary)
    {f : β → α} {n' : β → ℕ} (hf : ComputableInPolyTime f encB encA)
    (hn' : ComputableInPolyTime n' encB encUnary) :
    QuantumLWESolverCircuit encB n' (q ∘ f) (g ∘ f) (m ∘ f) where
  coinLen b := O.coinLen (f b)
  width p :=
    if n' p.1 == n (f p.1) then O.width (f p.1, p.2)
    else torusSamplesBitLen (n' p.1) (q (f p.1)) (g (f p.1)) (m (f p.1)) +
      lweSecretBitLen (n' p.1) (q (f p.1))
  outOff p := if n' p.1 == n (f p.1) then O.outOff (f p.1, p.2) else 0
  gates p := if n' p.1 == n (f p.1) then O.gates (f p.1, p.2) else []
  hcoinLen := O.hcoinLen.comp hf
  hwidth := by
    have hb := fst encB encBits
    have hcond := unary_beq (hn'.comp hb) ((hn.comp hf).comp hb)
    have htrue := O.hwidth.comp ((hf.comp hb).prod (snd encB encBits))
    have hfalse := unary_add'
      (computableInPolyTime_torusSamplesBitLen (hn'.comp hb) ((hq.comp hf).comp hb)
        ((hg.comp hf).comp hb) ((hm.comp hf).comp hb))
      (computableInPolyTime_lweSecretBitLen (hn'.comp hb) ((hq.comp hf).comp hb))
    exact ite' hcond htrue hfalse
  houtOff := by
    have hb := fst encB encBits
    have hcond := unary_beq (hn'.comp hb) ((hn.comp hf).comp hb)
    exact ite' hcond (O.houtOff.comp ((hf.comp hb).prod (snd encB encBits))) (const 0)
  hgates := by
    have hb := fst encB encBits
    have hcond := unary_beq (hn'.comp hb) ((hn.comp hf).comp hb)
    exact ite' hcond (O.hgates.comp ((hf.comp hb).prod (snd encB encBits))) (const [])
  hin_le b c := by
    by_cases h : n' b = n (f b)
    · simp only [beq_iff_eq, h, ↓reduceIte, Function.comp_apply]
      exact O.hin_le (f b) c
    · simp only [beq_iff_eq, h, ↓reduceIte, Function.comp_apply]
      exact Nat.le_add_right _ _
  hout_le b c := by
    by_cases h : n' b = n (f b)
    · simp only [beq_iff_eq, h, ↓reduceIte, Function.comp_apply]
      exact O.hout_le (f b) c
    · simp only [beq_iff_eq, h, ↓reduceIte, Function.comp_apply, Nat.zero_add]
      exact Nat.le_add_left _ _
  hwellFormed p g' hg' := by
    by_cases h : n' p.1 = n (f p.1)
    · simp only [beq_iff_eq, h, ↓reduceIte] at hg' ⊢
      exact O.hwellFormed (f p.1, p.2) g' hg'
    · simp [beq_iff_eq, h] at hg'

/-- On every on-dimension input (`n' b = n (f b)`), `O.padDim` has the exact same `evalPMF`
distribution as `O`. -/
theorem QuantumLWESolverCircuit.evalPMF_padDim {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {n q g m : α → ℕ}
    (O : QuantumLWESolverCircuit encA n q g m)
    (hn : ComputableInPolyTime n encA encUnary) (hq : ComputableInPolyTime q encA encNat)
    (hg : ComputableInPolyTime g encA encUnary) (hm : ComputableInPolyTime m encA encUnary)
    {f : β → α} {n' : β → ℕ} (hf : ComputableInPolyTime f encB encA)
    (hn' : ComputableInPolyTime n' encB encUnary) {b : β} (heq : n' b = n (f b))
    (samples : List (List ℕ × ℕ)) :
    (O.padDim hn hq hg hm hf hn').evalPMF b samples = O.evalPMF (f b) samples := by
  have hcond : (n' b == n (f b)) = true := beq_iff_eq.mpr heq
  have hcong : ∀ {w₁ w₂ n₁ n₂ o₁ o₂ : ℕ} {g₁ g₂ : List GateCode} {x₁ x₂ : List Bool},
      w₁ = w₂ → n₁ = n₂ → o₁ = o₂ → g₁ = g₂ → x₁ = x₂ →
      (Circuit.measure (Circuit.ofCodes w₁ g₁) (inputState w₁ x₁)).map
          (fun bits => decodeSecretFixed n₁ (q (f b)) ((List.ofFn bits).drop o₁)) =
        (Circuit.measure (Circuit.ofCodes w₂ g₂) (inputState w₂ x₂)).map
          (fun bits => decodeSecretFixed n₂ (q (f b)) ((List.ofFn bits).drop o₂)) :=
    fun h1 h2 h3 h4 h5 => by
      cases h1; cases h2; cases h3; cases h4; cases h5
      rfl
  simp only [QuantumLWESolverCircuit.evalPMF]
  refine congrArg _ (funext fun c => ?_)
  dsimp only [QuantumLWESolverCircuit.padDim, Function.comp_apply]
  exact hcong (by simp [hcond]) heq (by simp [hcond]) (by simp [hcond]) (by rw [heq])

end PadDim

/-! ### 2. Deferred-Measurement Unknown-Width Sweep Compilation -/

section SweepCircuitCompile

attribute [local irreducible] encRat encIntBin encNat encUnary RoundedGaussianInput.enc
  encGateCode encDeferredRound

private noncomputable def quantumSweepTrialPMF {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α)
    (width noisePrec : ℕ) (gammaSq : ℚ) (block : List (List ℕ × ℕ)) : PMF (List ℤ) :=
  let inp := RoundedGaussianInput.ofPrecision noisePrec (q a * 2 ^ g a) gammaSq 0
  (ProbComp.eval (addTorusGridNoiseSamples (q a) (g a) gammaSq inp.gridBits inp.tail inp.prec
    inp.maxTrials block)).bind fun noisy =>
  (ProbComp.eval (OracleComp.replicate (n a) (ProbComp.sampleModNat width (q a)))).bind fun u =>
  (O.evalPMF a (shiftTorusGridSamples (q a) (g a) u noisy)).map fun guess =>
    (List.range (n a)).map fun k => guess.getD k 0 - (u.getD k 0 : ℤ)

/-- Full `(gridSteps + 1) * trials` unknown-width sweep `PMF` over a `QuantumLWESolverCircuit` `O`,
followed by `verifyTorusLWECheck` selection on the verification tail `samples.drop (trials * m a)`.
-/
noncomputable def quantumSweepPMF {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α)
    (width prec trials gridSteps noisePrec : ℕ) (alphaSq : ℚ)
    (samples : List (List ℕ × ℕ)) : PMF (List ℤ) :=
  let R := (gridSteps + 1) * trials
  (Fin.foldlM R (fun cands i =>
    (quantumSweepTrialPMF O a width noisePrec
      (sweepAddedNoiseSq alphaSq gridSteps (i.val / trials))
      ((samples.drop ((i.val % trials) * m a)).take (m a))).map fun c => cands ++ [c])
    []).map fun cands =>
      (cands.find? fun cand => verifyTorusLWECheck (q a) (g a) prec cand
        (samples.drop (trials * m a))).getD (List.replicate (n a) 0)

private theorem decodeSecretFixed_ofList_bitString (n q : ℕ) (bs : List Bool) :
    decodeSecretFixed n q (List.ofFn (BitString.ofList (lweSecretBitLen n q) bs)) =
      decodeSecretFixed n q bs := by
  unfold decodeSecretFixed BitString.unpackFixedWidth BitString.listRows
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hin : i < n := List.mem_range.mp hi
  have hiw : i * lweModBits q + lweModBits q ≤ lweSecretBitLen n q :=
    (Nat.succ_mul i (lweModBits q)).symm ▸ Nat.mul_le_mul_right _ hin
  refine List.ext_getElem (by simp) fun b hb _ => ?_
  have hbw : b < lweModBits q := by simpa using hb
  rw [BitString.getElem_listRow hbw, BitString.getElem_listRow hbw,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  rfl

private abbrev encSweepPre {α : Type} (encCtx : α ↪ List Bool) :
    (α × (ℕ × List Bool)) ↪ List Bool :=
  encProd encCtx (encProd encUnary encBits)

private abbrev encSweepCoins {α : Type} (encCtx : α ↪ List Bool) : (α × List Bool) ↪ List Bool :=
  encProd encCtx encBits

private abbrev encSweepCoinIdx {α : Type} (encCtx : α ↪ List Bool) :
    ((α × List Bool) × ℕ) ↪ List Bool :=
  encProd (encSweepCoins encCtx) encUnary

private abbrev encSweepPreOut : (List ℕ × List (List ℕ × ℕ)) ↪ List Bool :=
  encProd (encList encNat) encLWESamples

private noncomputable def sweepRoundPre (n q g m width trials gridSteps noisePrec : ℕ)
    (alphaSq : ℚ) (idx : ℕ) (allSamples : List (List ℕ × ℕ)) :
    ProbComp (List ℕ × List (List ℕ × ℕ)) := do
  let inp := RoundedGaussianInput.ofPrecision noisePrec (q * 2 ^ g)
    (sweepAddedNoiseSq alphaSq gridSteps (idx / trials)) 0
  let noisy ← addTorusGridNoiseSamples q g (sweepAddedNoiseSq alphaSq gridSteps (idx / trials))
    inp.gridBits inp.tail inp.prec inp.maxTrials ((allSamples.drop ((idx % trials) * m)).take m)
  let u ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  pure (u, shiftTorusGridSamples q g u noisy)

private theorem quantumSweepTrialPMF_eq_bind_sweepRoundPre {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α)
    (width trials gridSteps noisePrec : ℕ) (alphaSq : ℚ) (idx : ℕ)
    (allSamples : List (List ℕ × ℕ)) :
    quantumSweepTrialPMF O a width noisePrec
        (sweepAddedNoiseSq alphaSq gridSteps (idx / trials))
        ((allSamples.drop ((idx % trials) * m a)).take (m a)) =
      (ProbComp.eval (sweepRoundPre (n a) (q a) (g a) (m a) width trials gridSteps noisePrec
        alphaSq idx allSamples)).bind fun p =>
          (O.evalPMF a p.2).map fun guess =>
            (List.range (n a)).map fun k => guess.getD k 0 - (p.1.getD k 0 : ℤ) := by
  simp only [quantumSweepTrialPMF, sweepRoundPre, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

private theorem isPPTOn_sweepRoundPre {α : Type} {encCtx : α ↪ List Bool}
    {n q g m width trials gridSteps noisePrec mVer : α → ℕ} {alphaSq : α → ℚ}
    (hn : ComputableInPolyTime n encCtx encUnary) (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary) (hm : ComputableInPolyTime m encCtx encUnary)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (htrials : ComputableInPolyTime trials encCtx encUnary)
    (hgridSteps : ComputableInPolyTime gridSteps encCtx encUnary)
    (hnoisePrec : ComputableInPolyTime noisePrec encCtx encUnary)
    (hmVer : ComputableInPolyTime mVer encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat) :
    IsPPTOn (encSweepPre encCtx) encSweepPreOut
      (fun x => sweepRoundPre (n x.1) (q x.1) (g x.1) (m x.1) (width x.1) (trials x.1)
        (gridSteps x.1) (noisePrec x.1) (alphaSq x.1) x.2.1
        (unpackTorusSamplesFixed (n x.1) (q x.1) (g x.1)
          (trials x.1 * m x.1 + mVer x.1) x.2.2)) := by
  let ePre := encSweepPre encCtx
  have hctx := fst encCtx (encProd encUnary encBits)
  have hidx := (fst encUnary encBits).comp (snd encCtx (encProd encUnary encBits))
  have hmTot : ComputableInPolyTime (fun a => trials a * m a + mVer a) encCtx encUnary := by
    realize_ppt
  have _ := rat_natCast.comp (unary_to_binary.comp (unary_div' hidx (htrials.comp hctx)))
  have _ := rat_natCast.comp (unary_to_binary.comp (hgridSteps.comp hctx))
  have hgam : ComputableInPolyTime (fun x : α × (ℕ × List Bool) =>
      sweepAddedNoiseSq (alphaSq x.1) (gridSteps x.1) (x.2.1 / trials x.1)) ePre encRat := by
    realize_ppt [sweepAddedNoiseSq]
  have hinp := computableInPolyTime_roundedGaussianInput_ofPrecision (hnoisePrec.comp hctx)
    (show ComputableInPolyTime (fun x : α × (ℕ × List Bool) => q x.1 * 2 ^ g x.1) ePre encNat by
      realize_ppt) hgam (const 0)
  have hadd := isPPTOn_addTorusGridNoiseSamples (hq.comp hctx) (hg.comp hctx) hgam
    (RoundedGaussianInput.enc_gridBits_polyTime hinp) (RoundedGaussianInput.enc_tail_polyTime hinp)
    (RoundedGaussianInput.enc_prec_polyTime hinp) (RoundedGaussianInput.enc_maxTrials_polyTime hinp)
  have hblk : ComputableInPolyTime (fun x : α × (ℕ × List Bool) =>
      (x, ((unpackTorusSamplesFixed (n x.1) (q x.1) (g x.1) (trials x.1 * m x.1 + mVer x.1)
        x.2.2).drop ((x.2.1 % trials x.1) * m x.1)).take (m x.1)))
      ePre (encProd ePre encLWESamples) := by
    have _ := computableInPolyTime_unpackTorusSamplesFixed (hn.comp hctx) (hq.comp hctx)
      (hg.comp hctx) (hmTot.comp hctx) ((snd encUnary encBits).comp (snd encCtx _))
    have _ := unary_mod' hidx (htrials.comp hctx)
    have _ := hm.comp hctx
    realize_ppt
  have hrep : IsPPTOn (encProd ePre encLWESamples) (encList encNat)
      (fun p => OracleComp.replicate (n p.1.1) (ProbComp.sampleModNat (width p.1.1) (q p.1.1))) :=
    (isPPTOn_sampleModNat ((hwidth.comp hctx).comp (fst _ _))
      ((hq.comp hctx).comp (fst _ _))).replicate ((hn.comp hctx).comp (fst _ _))
  exact (hadd.preprocess hblk).bind_with (hrep.bind_with
    ((snd _ _).prod (computableInPolyTime_shiftTorusGridSamples
      ((hq.comp hctx).comp ((fst _ _).comp (fst _ _)))
      ((hg.comp hctx).comp ((fst _ _).comp (fst _ _))) (snd _ _)
      ((snd _ _).comp (fst _ _)))).isPPTOn)

private theorem exists_sweepRoundPre_seeded {α : Type} {encCtx : α ↪ List Bool}
    {n q g m width trials gridSteps noisePrec mVer : α → ℕ} {alphaSq : α → ℚ}
    (hn : ComputableInPolyTime n encCtx encUnary) (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary) (hm : ComputableInPolyTime m encCtx encUnary)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (htrials : ComputableInPolyTime trials encCtx encUnary)
    (hgridSteps : ComputableInPolyTime gridSteps encCtx encUnary)
    (hnoisePrec : ComputableInPolyTime noisePrec encCtx encUnary)
    (hmVer : ComputableInPolyTime mVer encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat) :
    let mTot (a : α) : ℕ := trials a * m a + mVer a
    let R (a : α) : ℕ := (gridSteps a + 1) * trials a
    ∃ (evalPre : (α × (ℕ × List Bool)) → List Bool → List ℕ × List (List ℕ × ℕ))
      (bPre : α → ℕ),
      ComputableInPolyTime (fun p => evalPre p.1 p.2)
        (encProd (encSweepPre encCtx) encBits) encSweepPreOut ∧
      ComputableInPolyTime bPre encCtx encUnary ∧
      ∀ (a : α) (idx : ℕ) (rawWord : List Bool),
        idx ≤ R a → rawWord.length ≤ torusSamplesBitLen (n a) (q a) (g a) (mTot a) →
        ProbComp.eval (sweepRoundPre (n a) (q a) (g a) (m a) (width a) (trials a) (gridSteps a)
          (noisePrec a) (alphaSq a) idx
          (unpackTorusSamplesFixed (n a) (q a) (g a) (mTot a) rawWord)) =
        (BitString.uniformList (bPre a)).map (evalPre (a, (idx, rawWord))) := by
  intro mTot R
  obtain ⟨cP, dP, evalPre, hevalPre, -, hlawPre⟩ :=
    (isPPTOn_sweepRoundPre hn hq hg hm hwidth htrials hgridSteps hnoisePrec hmVer
      halphaSq).exists_total_seeded_evaluator
  have _ := computableInPolyTime_torusSamplesBitLen hn hq hg
    (show ComputableInPolyTime mTot encCtx encUnary by realize_ppt [mTot])
  have _ := (show ComputableInPolyTime List.length encBits encUnary by polytime).comp
    (id' (encIn := encCtx)).encoding_comp
  refine ⟨evalPre, fun a => cP * (2 * (encCtx a).length + 1 + (2 * R a + 1 +
      torusSamplesBitLen (n a) (q a) (g a) (mTot a)) + 1) ^ dP,
    hevalPre, by realize_ppt [R], fun a idx rawWord hidxLe hrawLe =>
    hlawPre (a, (idx, rawWord)) _ (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by
      simp only [encSweepPre, length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
      omega) dP))⟩

private def sweepQCoinLWE {α : Type} {encCtx : α ↪ List Bool} {n q g m : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx n q g m) (bPre : α → ℕ) (s : α × List Bool) (i : ℕ) :
    List Bool :=
  (BitString.listBlock (bPre s.1 + O.coinLen s.1) s.2 i).drop (bPre s.1)

private def sweepQRoundWidth {α : Type} {encCtx : α ↪ List Bool} {n q g m : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx n q g m) (bPre : α → ℕ) (s : α × List Bool) (i : ℕ) : ℕ :=
  O.width (s.1, sweepQCoinLWE O bPre s i)

private def sweepQPrepBits {α : Type} {encCtx : α ↪ List Bool} {n q g m : α → ℕ}
    (trials mVer : α → ℕ) (O : QuantumLWESolverCircuit encCtx n q g m)
    (evalPre : (α × (ℕ × List Bool)) → List Bool → List ℕ × List (List ℕ × ℕ))
    (bPre : α → ℕ) (s : α × List Bool) (i : ℕ) (bits : List Bool) : List Bool :=
  let initLen := torusSamplesBitLen (n s.1) (q s.1) (g s.1) (trials s.1 * m s.1 + mVer s.1)
  let cPre := (BitString.listBlock (bPre s.1 + O.coinLen s.1) s.2 i).take (bPre s.1)
  packTorusSamplesFixed (n s.1) (q s.1) (g s.1) (m s.1)
    (evalPre (s.1, (i, bits.take initLen)) cPre).2

private def sweepQCands {α : Type} {encCtx : α ↪ List Bool} {n q g m : α → ℕ}
    (trials gridSteps mVer : α → ℕ) (O : QuantumLWESolverCircuit encCtx n q g m)
    (evalPre : (α × (ℕ × List Bool)) → List Bool → List ℕ × List (List ℕ × ℕ))
    (bPre : α → ℕ) (s : α × List Bool) (bits : List Bool) : List (List ℤ) :=
  let initLen := torusSamplesBitLen (n s.1) (q s.1) (g s.1) (trials s.1 * m s.1 + mVer s.1)
  let rawWord := bits.take initLen
  (List.range ((gridSteps s.1 + 1) * trials s.1)).map fun i =>
    let cPre := (BitString.listBlock (bPre s.1 + O.coinLen s.1) s.2 i).take (bPre s.1)
    let u := (evalPre (s.1, (i, rawWord)) cPre).1
    let off := deferredRoundOffset initLen (sweepQRoundWidth O bPre s) i +
      O.outOff (s.1, sweepQCoinLWE O bPre s i)
    let guess := decodeSecretFixed (n s.1) (q s.1) (bits.drop off)
    (List.range (n s.1)).map fun k => guess.getD k 0 - (u.getD k 0 : ℤ)

private def sweepSelectSecret (n q g prec : ℕ) (verSamples : List (List ℕ × ℕ))
    (cands : List (List ℤ)) : List ℤ :=
  (cands.find? fun cand => verifyTorusLWECheck q g prec cand verSamples).getD (List.replicate n 0)

private def sweepQPostBits {α : Type} {encCtx : α ↪ List Bool} {n q g m : α → ℕ}
    (prec trials gridSteps mVer : α → ℕ) (O : QuantumLWESolverCircuit encCtx n q g m)
    (evalPre : (α × (ℕ × List Bool)) → List Bool → List ℕ × List (List ℕ × ℕ))
    (bPre : α → ℕ) (s : α × List Bool) (bits : List Bool) : List Bool :=
  let mTot := trials s.1 * m s.1 + mVer s.1
  let initLen := torusSamplesBitLen (n s.1) (q s.1) (g s.1) mTot
  let verSamples :=
    (unpackTorusSamplesFixed (n s.1) (q s.1) (g s.1) mTot (bits.take initLen)).drop
      (trials s.1 * m s.1)
  packSecretFixed (n s.1) (q s.1)
    (sweepSelectSecret (n s.1) (q s.1) (g s.1) (prec s.1) verSamples
      (sweepQCands trials gridSteps mVer O evalPre bPre s bits))

private theorem computableInPolyTime_sweepQPrepBits {α : Type} {encCtx : α ↪ List Bool}
    {n q g m trials mVer : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m)
    (hn : ComputableInPolyTime n encCtx encUnary) (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary) (hm : ComputableInPolyTime m encCtx encUnary)
    {evalPre : (α × (ℕ × List Bool)) → List Bool → List ℕ × List (List ℕ × ℕ)} {bPre : α → ℕ}
    (hevalPre : ComputableInPolyTime (fun p => evalPre p.1 p.2)
      (encProd (encSweepPre encCtx) encBits) encSweepPreOut)
    (hinitLen : ComputableInPolyTime (fun s : α × List Bool =>
      torusSamplesBitLen (n s.1) (q s.1) (g s.1) (trials s.1 * m s.1 + mVer s.1))
      (encSweepCoins encCtx) encUnary)
    (hcPre : ComputableInPolyTime (fun p : (α × List Bool) × ℕ =>
      (BitString.listBlock (bPre p.1.1 + O.coinLen p.1.1) p.1.2 p.2).take (bPre p.1.1))
      (encSweepCoinIdx encCtx) encBits) :
    ComputableInPolyTime
      (fun q : ((α × List Bool) × ℕ) × List Bool =>
        sweepQPrepBits trials mVer O evalPre bPre q.1.1 q.1.2 q.2)
      (encProd (encSweepCoinIdx encCtx) encBits) encBits := by
  have hSI := fst (encSweepCoinIdx encCtx) encBits
  have hS := (fst (encSweepCoins encCtx) encUnary).comp hSI
  have ha := (fst encCtx encBits).comp hS
  have hraw := bitsTakeWithInput (snd (encSweepCoinIdx encCtx) encBits) (hinitLen.comp hS)
  have hsh := (snd (encList encNat) encLWESamples).comp (hevalPre.comp
    ((ha.prod (((snd (encSweepCoins encCtx) encUnary).comp hSI).prod hraw)).prod (hcPre.comp hSI)))
  exact computableInPolyTime_packTorusSamplesFixed (hn.comp ha) (hq.comp ha) (hg.comp ha)
    (hm.comp ha) hsh

private theorem computableInPolyTime_unshiftVec :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℤ =>
        (List.range p.1.1).map fun k => p.2.getD k 0 - (p.1.2.getD k 0 : ℤ))
      (encProd (encProd encUnary (encList encNat)) (encList encIntBin)) (encList encIntBin) := by
  realize_ppt

private theorem computableInPolyTime_selectVerifiedCand :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List ℤ) × List (List ℕ × ℕ)) =>
        (p.2.1.find? fun cand =>
          verifyTorusLWECheck p.1.1.2 p.1.2.1 p.1.2.2 cand p.2.2).getD
          (List.replicate p.1.1.1 0))
      (encProd (encProd (encProd encUnary encNat) (encProd encUnary encUnary))
        (encProd (encList (encList encIntBin)) encLWESamples))
      (encList encIntBin) := by
  realize_ppt

private theorem computableInPolyTime_sweepQPostBits {α : Type} {encCtx : α ↪ List Bool}
    {n q g m prec trials gridSteps mVer : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m)
    (hn : ComputableInPolyTime n encCtx encUnary) (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary) (hm : ComputableInPolyTime m encCtx encUnary)
    (hprec : ComputableInPolyTime prec encCtx encUnary)
    (htrials : ComputableInPolyTime trials encCtx encUnary)
    (hmTot : ComputableInPolyTime (fun a => trials a * m a + mVer a) encCtx encUnary)
    (hinitLen : ComputableInPolyTime (fun s : α × List Bool =>
      torusSamplesBitLen (n s.1) (q s.1) (g s.1) (trials s.1 * m s.1 + mVer s.1))
      (encSweepCoins encCtx) encUnary)
    (hR : ComputableInPolyTime (fun s : α × List Bool => (gridSteps s.1 + 1) * trials s.1)
      (encSweepCoins encCtx) encUnary)
    {evalPre : (α × (ℕ × List Bool)) → List Bool → List ℕ × List (List ℕ × ℕ)} {bPre : α → ℕ}
    (hevalPre : ComputableInPolyTime (fun p => evalPre p.1 p.2)
      (encProd (encSweepPre encCtx) encBits) encSweepPreOut)
    (hcl : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => sweepQCoinLWE O bPre p.1 p.2)
      (encSweepCoinIdx encCtx) encBits)
    (hcPre : ComputableInPolyTime (fun p : (α × List Bool) × ℕ =>
      (BitString.listBlock (bPre p.1.1 + O.coinLen p.1.1) p.1.2 p.2).take (bPre p.1.1))
      (encSweepCoinIdx encCtx) encBits)
    (hrW : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => sweepQRoundWidth O bPre p.1 p.2)
      (encSweepCoinIdx encCtx) encUnary) :
    ComputableInPolyTime
      (fun p : (α × List Bool) × List Bool =>
        sweepQPostBits prec trials gridSteps mVer O evalPre bPre p.1 p.2)
      (encProd (encSweepCoins encCtx) encBits) encBits := by
  have hS := fst (encSweepCoins encCtx) encBits
  have haSB := (fst encCtx encBits).comp hS
  have hSI := (hS.comp (fst (encProd (encSweepCoins encCtx) encBits) encUnary)).prod (snd _ _)
  have haSBI := haSB.comp (fst (encProd (encSweepCoins encCtx) encBits) encUnary)
  have hoff := computableInPolyTime_deferredRoundOffset
    (rW := fun (p : ((α × List Bool) × List Bool) × ℕ) j => sweepQRoundWidth O bPre p.1.1 j)
    (hinitLen.comp (hS.comp (fst _ _))) (hrW.comp (((hS.comp (fst _ _)).comp (fst _ _)).prod
      (snd _ _))) (snd (encProd (encSweepCoins encCtx) encBits) encUnary)
  have hraw := bitsTakeWithInput (snd (encSweepCoins encCtx) encBits) (hinitLen.comp hS)
  have hu := (fst (encList encNat) encLWESamples).comp (hevalPre.comp
    ((haSBI.prod ((snd _ _).prod (hraw.comp (fst _ _)))).prod (hcPre.comp hSI)))
  have hguess := computableInPolyTime_decodeSecretFixed (hn.comp haSBI) (hq.comp haSBI)
    (bitsDropWithInput ((snd (encSweepCoins encCtx) encBits).comp (fst _ _))
      (unary_add' hoff (O.houtOff.comp (haSBI.prod (hcl.comp hSI)))))
  have hcands : ComputableInPolyTime (fun p : (α × List Bool) × List Bool =>
      sweepQCands trials gridSteps mVer O evalPre bPre p.1 p.2)
      (encProd (encSweepCoins encCtx) encBits) (encList (encList encIntBin)) :=
    mapWithInput (unary_range' (hR.comp hS))
      (computableInPolyTime_unshiftVec.comp (((hn.comp haSBI).prod hu).prod hguess))
  have hver := listDropWithInput (computableInPolyTime_unpackTorusSamplesFixed (hn.comp haSB)
    (hq.comp haSB) (hg.comp haSB) (hmTot.comp haSB) hraw)
    (unary_mul' (htrials.comp haSB) (hm.comp haSB))
  exact computableInPolyTime_packSecretFixed (hn.comp haSB) (hq.comp haSB)
    (computableInPolyTime_selectVerifiedCand.comp ((((hn.comp haSB).prod (hq.comp haSB)).prod
      ((hg.comp haSB).prod (hprec.comp haSB))).prod (hcands.prod hver)))

private noncomputable def sweepRoundStep {α : Type} {encCtx : α ↪ List Bool} {n q g m : α → ℕ}
    (O : QuantumLWESolverCircuit encCtx n q g m) (a : α) (cands : List (List ℤ))
    (p : List ℕ × List (List ℕ × ℕ)) (cLWE : List Bool) : PMF (List (List ℤ)) :=
  (Circuit.measure (Circuit.ofCodes (O.width (a, cLWE)) (O.gates (a, cLWE)))
    (inputState (O.width (a, cLWE)) (packTorusSamplesFixed (n a) (q a) (g a) (m a) p.2))).map
    fun bits => cands ++ [(List.range (n a)).map fun k =>
      (decodeSecretFixed (n a) (q a) ((List.ofFn bits).drop (O.outOff (a, cLWE)))).getD k 0 -
        (p.1.getD k 0 : ℤ)]

private theorem bind_uniformList_sweptFoldlM_eq {α : Type} {encCtx : α ↪ List Bool}
    {n q g m width trials gridSteps noisePrec mVer : α → ℕ} {alphaSq : α → ℚ}
    (O : QuantumLWESolverCircuit encCtx n q g m)
    (evalPre : (α × (ℕ × List Bool)) → List Bool → List ℕ × List (List ℕ × ℕ)) (bPre : α → ℕ)
    (a : α) (samples : List (List ℕ × ℕ))
    (hlawPre : ∀ idx ≤ (gridSteps a + 1) * trials a,
      ProbComp.eval (sweepRoundPre (n a) (q a) (g a) (m a) (width a) (trials a) (gridSteps a)
        (noisePrec a) (alphaSq a) idx samples) =
      (BitString.uniformList (bPre a)).map
        (evalPre (a, (idx, packTorusSamplesFixed (n a) (q a) (g a) (trials a * m a + mVer a)
          samples)))) :
    let R := (gridSteps a + 1) * trials a
    let rawWord := packTorusSamplesFixed (n a) (q a) (g a) (trials a * m a + mVer a) samples
    (BitString.uniformList (R * (bPre a + O.coinLen a))).bind (fun coins =>
      Fin.foldlM R (fun cands i =>
        sweepRoundStep O a cands
          (evalPre (a, (i.val, rawWord))
            ((BitString.listBlock (bPre a + O.coinLen a) coins i.val).take (bPre a)))
          (sweepQCoinLWE O bPre (a, coins) i.val)) []) =
      Fin.foldlM R (fun cands i =>
        (quantumSweepTrialPMF O a (width a) (noisePrec a)
          (sweepAddedNoiseSq (alphaSq a) (gridSteps a) (i.val / trials a))
          ((samples.drop ((i.val % trials a) * m a)).take (m a))).map
            fun cand => cands ++ [cand]) [] := by
  intro R rawWord
  refine bind_uniformList_mul_foldlM R (bPre a + O.coinLen a) ([] : List (List ℤ))
    (fun _ _ => True) trivial (fun idx cands blk => sweepRoundStep O a cands
      (evalPre (a, (idx, rawWord)) (blk.take (bPre a))) (blk.drop (bPre a)))
    (fun idx cands => (quantumSweepTrialPMF O a (width a) (noisePrec a) (sweepAddedNoiseSq
      (alphaSq a) (gridSteps a) (idx / trials a)) ((samples.drop ((idx % trials a) * m a)).take
      (m a))).map (cands ++ [·])) (fun _ _ _ _ _ _ _ _ => trivial) fun idx hidx cands _ => ?_
  refine (BitString.uniformList_bind_split (bPre a) (O.coinLen a) fun cPre cLWE =>
    sweepRoundStep O a cands (evalPre (a, (idx, rawWord)) cPre) cLWE).trans ?_
  rw [quantumSweepTrialPMF_eq_bind_sweepRoundPre, hlawPre idx hidx.le, PMF.map_bind, PMF.bind_map]
  exact congrArg _ (funext fun cPre => by
    simp only [QuantumLWESolverCircuit.evalPMF, measureOut, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    rfl)

/-- **Deferred-measurement unknown-width sweep for `QuantumLWESolverCircuit`**: wraps any
fixed-width quantum LWE solver `O` in a multi-round `QuantumLWESolverCircuit` executing all
`(gridSteps + 1) * trials` noise-addition, secret-rerandomization, and candidate-verification rounds
inside `DeferredRound`, matching `quantumSweepPMF` (modulo canonical secret packing and unpacking)
on every well-bounded input sample list. -/
theorem exists_sweptQuantumLWESolverCircuit {α : Type} {encCtx : α ↪ List Bool}
    {n q g m width prec trials gridSteps noisePrec mVer : α → ℕ} {alphaSq : α → ℚ}
    (O : QuantumLWESolverCircuit encCtx n q g m)
    (hn : ComputableInPolyTime n encCtx encUnary) (hq : ComputableInPolyTime q encCtx encNat)
    (hg : ComputableInPolyTime g encCtx encUnary) (hm : ComputableInPolyTime m encCtx encUnary)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (hprec : ComputableInPolyTime prec encCtx encUnary)
    (htrials : ComputableInPolyTime trials encCtx encUnary)
    (hgridSteps : ComputableInPolyTime gridSteps encCtx encUnary)
    (hnoisePrec : ComputableInPolyTime noisePrec encCtx encUnary)
    (hmVer : ComputableInPolyTime mVer encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat) :
    ∃ O_sw : QuantumLWESolverCircuit encCtx n q g (fun a => trials a * m a + mVer a),
      ∀ (a : α) (samples : List (List ℕ × ℕ)),
        samples.length = trials a * m a + mVer a →
        (∀ p ∈ samples, p.1.length = n a ∧ (∀ x ∈ p.1, x < q a) ∧ p.2 < q a * 2 ^ g a) →
        O_sw.evalPMF a samples =
          (quantumSweepPMF O a (width a) (prec a) (trials a) (gridSteps a) (noisePrec a)
            (alphaSq a) samples).map
              fun raw => decodeSecretFixed (n a) (q a) (packSecretFixed (n a) (q a) raw) := by
  obtain ⟨evalPre, bPre, hevalPre, hbPre, hlawPre⟩ :=
    exists_sweepRoundPre_seeded hn hq hg hm hwidth htrials hgridSteps hnoisePrec hmVer halphaSq
  have haS := fst encCtx encBits
  have haSI := haS.comp (fst (encSweepCoins encCtx) encUnary)
  have hlenBlk := (unary_add' hbPre O.hcoinLen).comp haSI
  have hblk := bitsTakeWithInput (bitsDropWithInput ((snd encCtx encBits).comp (fst _ _))
    (unary_mul' (snd (encSweepCoins encCtx) encUnary) hlenBlk)) hlenBlk
  have hcl := bitsDropWithInput hblk (hbPre.comp haSI)
  have hcPre := bitsTakeWithInput hblk (hbPre.comp haSI)
  have hmTot := unary_add' (unary_mul' htrials hm) hmVer
  have hR1 := unary_mul' (unary_add' hgridSteps (const 1)) htrials
  have hinitLen : ComputableInPolyTime (fun s : α × List Bool =>
      torusSamplesBitLen (n s.1) (q s.1) (g s.1) (trials s.1 * m s.1 + mVer s.1)) _ _ :=
    (computableInPolyTime_torusSamplesBitLen hn hq hg hmTot).comp haS
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hinit_le, hout_le, hwf, heval⟩ :=
    exists_deferredRoundsPostCircuit_eval (K := fun s : α × _ => (gridSteps s.1 + 1) * trials s.1)
      (rW := sweepQRoundWidth O bPre) (rOrc := fun s i => O.gates (s.1, sweepQCoinLWE O bPre s i))
      hinitLen (hR1.comp haS) (O.hwidth.comp (haSI.prod hcl)) (O.hgates.comp (haSI.prod hcl))
      (computableInPolyTime_lweSecretBitLen (hn.comp haS) (hq.comp haS))
      (computableInPolyTime_sweepQPrepBits O hn hq hg hm hevalPre hinitLen hcPre)
      (computableInPolyTime_sweepQPostBits O hn hq hg hm hprec htrials hmTot hinitLen (hR1.comp haS)
        hevalPre hcl hcPre (O.hwidth.comp (haSI.prod hcl))) (fun _ _ _ => O.hwellFormed _)
  refine ⟨⟨fun a => (gridSteps a + 1) * trials a * (bPre a + O.coinLen a), wU, outOff, gU,
      unary_mul' hR1 (unary_add' hbPre O.hcoinLen), hwU, houtOff, hgU, fun a c => hinit_le (a, c),
      fun a c => hout_le (a, c), hwf⟩, fun a samples hlen hbounds => ?_⟩
  let rawWord := packTorusSamplesFixed (n a) (q a) (g a) (trials a * m a + mVer a) samples
  let dec := decodeSecretFixed (n a) (q a)
  let sel (cands : List (List ℤ)) := dec (packSecretFixed (n a) (q a)
    (sweepSelectSecret (n a) (q a) (g a) (prec a) (samples.drop (trials a * m a)) cands))
  have hdt := decodeSecretFixed_take (n a) (q a)
  have hcoins (coins : List Bool) :=
    let cL (i : ℕ) := sweepQCoinLWE O bPre (a, coins) i
    let pre (i : ℕ) := evalPre (a, (i, rawWord))
      ((BitString.listBlock (bPre a + O.coinLen a) coins i).take (bPre a))
    let f (i : ℕ) (g : List ℤ) :=
      (List.range (n a)).map fun k => g.getD k 0 - ((pre i).1.getD k 0 : ℤ)
    ((heval (a, coins) (lweSecretBitLen (n a) (q a)) (fun j => O.outOff (a, cL j)) dec dec hdt
      (decodeSecretFixed_ofList_bitString (n a) (q a)) (fun _ _ => O.hout_le a _) rawWord
      (length_packTorusSamplesFixed ..)
      (fun i => packTorusSamplesFixed (n a) (q a) (g a) (m a) (pre i).2)
      (fun _ _ _ htake => congrArg (inputState _) (by simp only [sweepQPrepBits, pre, htake]))
      (sel ∘ fun resps => (List.range ((gridSteps a + 1) * trials a)).map fun i =>
        f i (resps.getD i []))
      (fun bs htake => by
        simp only [Function.comp_apply, sweepQPostBits, sweepQCands, dec, sel, pre, f, cL, htake,
          rawWord, unpackTorusSamplesFixed_packTorusSamplesFixed hlen hbounds]
        congr 3
        exact List.map_congr_left fun i hi => by simp [List.mem_range.mp hi])).trans
      (PMF.map_comp ..).symm).trans
    (congrArg (PMF.map sel) (foldlM_append_map_indexed ((gridSteps a + 1) * trials a)
      (fun i => (Circuit.measure (Circuit.ofCodes (O.width (a, cL i)) (O.gates (a, cL i)))
        (inputState _ (packTorusSamplesFixed (n a) (q a) (g a) (m a) (pre i).2))).map fun b =>
          dec ((List.ofFn b).drop (O.outOff (a, cL i)))) f []))
  refine (congrArg (PMF.bind _) (funext hcoins)).trans ((PMF.map_bind ..).symm.trans ?_)
  simp only [PMF.map_comp, Function.comp_def]
  refine (congrArg (PMF.map sel) (bind_uniformList_sweptFoldlM_eq O evalPre bPre a samples fun idx
    hidx => by simpa only [rawWord, unpackTorusSamplesFixed_packTorusSamplesFixed hlen hbounds]
      using hlawPre a idx rawWord hidx (length_packTorusSamplesFixed ..).le)).trans ?_
  simp only [quantumSweepPMF, PMF.map_comp, Function.comp_def, sel, dec, sweepSelectSecret]

end SweepCircuitCompile

/-! ### 3. Amplified Unknown-Width Recovery and Discretization -/

section SweepAnalysis

private theorem quantumSweepPMF_eq_eval_sweepWidth {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m) (a : α)
    (width prec trials gridSteps noisePrec : ℕ) (alphaSq : ℚ)
    {W : List (List ℕ × ℕ) → ProbComp (List ℤ)} (hW : ∀ xs, ProbComp.eval (W xs) = O.evalPMF a xs)
    (samples : List (List ℕ × ℕ)) :
    quantumSweepPMF O a width prec trials gridSteps noisePrec alphaSq samples =
      ProbComp.eval (sweepWidthTorusLWESolver (n a) (q a) (g a) (m a) width prec trials gridSteps
        noisePrec alphaSq W samples) := by
  rw [quantumSweepPMF, eval_sweepWidthTorusLWESolver]
  dsimp only
  rw [foldlM_append_eq_map_piFin]
  let F (j : Fin (gridSteps + 1)) (r : Fin trials) : PMF (List ℤ) :=
    let gammaSq := sweepAddedNoiseSq alphaSq gridSteps j.val
    let inp := RoundedGaussianInput.ofPrecision noisePrec (q a * 2 ^ g a) gammaSq 0
    ProbComp.eval (addTorusGridNoiseSamples (q a) (g a) gammaSq inp.gridBits inp.tail inp.prec
        inp.maxTrials ((samples.drop (r.val * m a)).take (m a)) >>=
      rerandomizeTorusLWESolver (n a) (q a) (g a) width W)
  have hcongr :
      (PMF.piFin fun idx : Fin ((gridSteps + 1) * trials) =>
        quantumSweepTrialPMF O a width noisePrec
          (sweepAddedNoiseSq alphaSq gridSteps (idx.val / trials))
          ((samples.drop ((idx.val % trials) * m a)).take (m a))) =
      PMF.piFin fun idx : Fin ((gridSteps + 1) * trials) =>
        F (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
    congr 1
    funext idx
    have h1 : (finProdFinEquiv.symm idx).1.val = idx.val / trials := by simp [finProdFinEquiv]
    have h2 : (finProdFinEquiv.symm idx).2.val = idx.val % trials := by simp [finProdFinEquiv]
    simp only [F, h1, h2, quantumSweepTrialPMF, ProbComp.eval_bind,
      eval_rerandomizeTorusLWESolver, hW]
  rw [hcongr, piFin_prod_map_flatten (f := F), PMF.map_comp]
  rfl

/-- Amplified unknown-width recovery for a `QuantumLWESolverCircuit` whose `evalPMF` matches
`quantumSweepPMF` modulo `decodeSecretFixed ∘ packSecretFixed`: recovers every fixed secret `s`
with probability at least `1 - (1 / 2) ^ t` for every unknown width `0 ≤ β ≤ √alphaSq`. -/
theorem succProb_sweptQuantumLWESolver_of_seven_eighths {α : Type} {encCtx : α ↪ List Bool}
    {n q g m : α → ℕ} (O : QuantumLWESolverCircuit encCtx n q g m)
    {p t : α → ℕ} {prec : ℕ} {alphaSq : ℚ}
    (O_sw : QuantumLWESolverCircuit encCtx n q g (fun a => sweepTotalSamples (m a) (p a) (t a)))
    (a : α) [NeZero (q a)]
    (hsw : ∀ (samples : List (List ℕ × ℕ)),
      samples.length = sweepTotalSamples (m a) (p a) (t a) →
      (∀ x ∈ samples, x.1.length = n a ∧ (∀ v ∈ x.1, v < q a) ∧ x.2 < q a * 2 ^ g a) →
      O_sw.evalPMF a samples =
        (quantumSweepPMF O a (sweepRerandWidth (n a) (q a) (p a)) prec (ampTrials (p a) (t a))
          (sweepGridSteps (m a) (p a)) (sweepNoisePrec (m a) (p a)) alphaSq samples).map
          fun raw => decodeSecretFixed (n a) (q a) (packSecretFixed (n a) (q a) raw))
    (hp : 0 < p a) (s : Fin (n a) → ZMod (q a))
    (halphaSq : 0 < alphaSq) (halphaSq1 : alphaSq ≤ 1)
    (hg : sweepGridDepth (m a) (p a) alphaSq ≤ g a) (hprec : 10 ≤ prec)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ √(alphaSq : ℝ))
    (hO : (7 / 8 : ℝ) * (p a : ℝ)⁻¹ ≤
      (((PMF.uniformOfFintype (Fin (n a) → ZMod (q a))).bind fun s' =>
        (PMF.pi fun _ : Fin (m a) =>
            torusGridLWESample (q a) (g a) s'
              (torusGridGaussian (q a) (g a) √(alphaSq : ℝ))).bind fun X =>
          (O.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
            decide (∀ j : Fin (n a), (raw.getD j.val 0 : ZMod (q a)) = s' j)) true).toReal) :
    1 - (1 / 2 : ℝ) ^ t a ≤
      (((PMF.pi fun _ : Fin (sweepTotalSamples (m a) (p a) (t a)) =>
          torusGridLWESample (q a) (g a) s (torusGridGaussian (q a) (g a) β)).bind fun X =>
        O_sw.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i))).toOuterMeasure
        {raw | ∀ j : Fin (n a), (raw.getD j.val 0 : ZMod (q a)) = s j}).toReal := by
  obtain ⟨W, hW⟩ := exists_probComp_eval_eq_quantumLWESolver O a
  let ev : Set (List ℤ) := {raw | ∀ j : Fin (n a), (raw.getD j.val 0 : ZMod (q a)) = s j}
  have hsw' (X : Fin (sweepTotalSamples (m a) (p a) (t a)) →
      (Fin (n a) → ZMod (q a)) × ZMod (q a * 2 ^ g a)) :
      O_sw.evalPMF a (List.ofFn fun i => torusGridSampleToList (X i)) =
        (ProbComp.eval (sweepWidthTorusLWESolver (n a) (q a) (g a) (m a)
          (sweepRerandWidth (n a) (q a) (p a)) prec (ampTrials (p a) (t a))
          (sweepGridSteps (m a) (p a)) (sweepNoisePrec (m a) (p a)) alphaSq W
          (List.ofFn fun i => torusGridSampleToList (X i)))).map
            fun raw => decodeSecretFixed (n a) (q a) (packSecretFixed (n a) (q a) raw) := by
    rw [hsw _ (List.length_ofFn ..) fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨by simp [torusGridSampleToList], fun v hv => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact ZMod.val_lt _, ZMod.val_lt _⟩,
      quantumSweepPMF_eq_eval_sweepWidth O a _ _ _ _ _ _ hW]
  rw [(congrArg (PMF.bind _) (funext hsw')).trans (PMF.map_bind ..).symm,
    PMF.toOuterMeasure_map_apply, show (fun raw => decodeSecretFixed (n a) (q a)
        (packSecretFixed (n a) (q a) raw)) ⁻¹' ev = ev from Set.ext fun raw => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ev,
        decodeSecretFixed_packSecretFixed_zmod (NeZero.pos (q a)) raw]]
  exact succProb_sweepWidthTorusLWESolver_of_seven_eighths hp s halphaSq halphaSq1 hg hprec hβ0 hβ
    W (by simpa only [hW] using hO)

/-- **Discretization wrapper for rounded-Gaussian `UniformCircuitFamily` solvers**: wraps a
rounded-Gaussian (`g = 0`) `UniformCircuitFamily` `F` into a fine-grid torus
`QuantumLWESolverCircuit` at depth `sweepGridDepth m p alphaSq`, preserving at least
`(7 / 8) * p⁻¹` uniform-secret success from any `p⁻¹`-success rounded-Gaussian solver. -/
theorem exists_discretizedQuantumLWESolverCircuit {n q m p : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (hp : ComputableInPolyTime p encUnary encUnary)
    (hα : ComputableInPolyTime alphaSq encUnary encRat) (F : UniformCircuitFamily) :
    let g (κ : ℕ) : ℕ := sweepGridDepth (m κ) (p κ) (alphaSq κ)
    ∃ O : QuantumLWESolverCircuit encUnary n q g m,
      ∀ (κ : ℕ) [NeZero (q κ)], 0 < p κ → 0 < alphaSq κ →
        ((p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) √(alphaSq κ : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (m κ)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        (7 / 8 : ℝ) * (p κ : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
                torusGridLWESample (q κ) (g κ) s'
                  (torusGridGaussian (q κ) (g κ) √(alphaSq κ : ℝ))).bind fun X =>
              (O.evalPMF κ (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin (n κ),
                  (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal := by
  intro g
  have hg_pt := computableInPolyTime_sweepGridDepth hm hp hα
  have hdisc : ComputableInPolyTime
      (fun x : ℕ × List (List ℕ × ℕ) => discretizeTorusSamples (q x.1) (g x.1) x.2)
      (encProd encUnary encLWESamples) encLWESamples :=
    computableInPolyTime_discretizeTorusSamples (hq.comp (fst _ _)) (hg_pt.comp (fst _ _)) (snd _ _)
  obtain ⟨O, -, hO_eval⟩ := exists_quantumLWESolverCircuit_of_uniformCircuitFamily
    (κ := id) (gOut := fun _ => 0) (sampleMap := fun κ => discretizeTorusSamples (q κ) (g κ))
    id' hn hq hg_pt (const 0) hm hdisc F
  refine ⟨O, fun κ _ hpκ hακ hF => ?_⟩
  obtain ⟨W, hW⟩ := exists_probComp_eval_eq_quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (m κ)
  have hW_disc := succProb_discretizeTorusSolver_sweepGridDepth_ge hpκ hακ (g := g κ) le_rfl W
    (by simpa only [hW] using hF)
  have heq : ∀ (X : Fin (m κ) → (Fin (n κ) → ZMod (q κ)) × ZMod (q κ * 2 ^ g κ)),
      O.evalPMF κ (List.ofFn fun i => torusGridSampleToList (X i)) =
        ProbComp.eval (discretizeTorusSolver (q κ) (g κ) W
          (List.ofFn fun i => torusGridSampleToList (X i))) := fun X => by
    rw [hO_eval κ _ (List.length_ofFn ..) fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨by simp [torusGridSampleToList], fun v hv => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact ZMod.val_lt _, ZMod.val_lt _⟩,
      discretizeTorusSolver, hW]
    rfl
  simpa only [heq] using hW_disc

end SweepAnalysis

end Cslib.Crypto

end
