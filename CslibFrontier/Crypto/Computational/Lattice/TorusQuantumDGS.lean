/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Rerandomize
public import CslibFrontier.Crypto.Computational.Lattice.RegevParams
public import CslibFrontier.Crypto.Computational.Lattice.RegevTorusSampler

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.IIDApprox
import CslibFrontier.Probability.IID.Block
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Fine-Grid Torus Pool-Fed `BDD` and Iterative Quantum `DGS`

Independent, unregistered rule-2 intermediate step toward `#23186` (after [Regev2009]), building
the fine-grid torus (`ZMod (q * 2 ^ g)`) counterpart of `PoolBDDFromLWE` and `QuantumDGSFromLWE`
so that iterative quantum `DGS` sampling feeds fine-grid torus samples (`sampleRegevTorus`)
directly into a search-LWE solver rather than post-rounding `ZMod q` samples. This module is
**not** registered in `CslibFrontierResults/` and claims no exact theorem-level correspondence with
[Regev2009].

Reuses the generic scaled-dual adapter (`PoolBDDFromLWE`), compiled quantum-step machinery
(`QuantumDGSFromLWE`), and shared parameter/LLL/`SIVP`/primal-`BDD` wrappers (`RegevParams`).

## Scope and model boundaries

* **Classical strict-PPT solver `W`:** The assumed fine-grid torus search-LWE solver `W` is a
  classical uniform strict-PPT algorithm (`IsPPTOn`), not a quantum oracle, because
  `QuantumDGSFromLWE` compiles a saved-coin classical `BDD` evaluator reversibly into `GateCode`.
* **Hybrid quantum-classical model (`IsHybridQPTOn`):** The resulting `DGS`, `SIVP`, and primal-
  `BDD` samplers are `noncomputable` `PMF` laws certified by `IsHybridQPTOn` (uniform strict
  oracle-PPT multi-tape Turing machines querying the stateless fresh-register `GateCode`
  measurement oracle), rather than single-circuit `BQP`.
* **Discrete fine-grid torus noise:** LWE inputs live on the discrete fine grid
  `ZMod (q * 2 ^ g)` with `torusGridGaussian q g β` rather than the continuous torus Gaussian
  `Ψ_α`.
* **Width threshold:** The `DGS` target threshold carries `2 * √n` rather than `√(2 * n)`.

## Main definitions

* `Cslib.Crypto.bddFromPoolAndTorusLWE`: pool-fed fine-grid torus dual-lattice `BDD` reduction.
* `Cslib.Crypto.torusDGSCoords`, `Cslib.Crypto.torusDGS`: `RegevDGSParams`-indexed fine-grid torus
  iterative quantum `DGS` samplers in basis and ambient (`intLatticeCoords`) coordinates.
* `Cslib.Crypto.torusSIVPFromLWE`, `Cslib.Crypto.torusPrimalBDDFromLWE`: `RegevDGSParams`-indexed
  fine-grid torus hybrid-QPT `SIVP` and primal `BDD` reductions.

## Main results

* `Cslib.Crypto.eval_bddFromPoolAndTorusLWE_eq_foldlM`,
  `Cslib.Crypto.bddFromPoolAndTorusLWE_succProb_ge_of_closeTo`: stateless `Fin.foldlM` evaluation
  law and `PMF`-general dual-lattice `BDD` recovery bound on fine-grid torus samples.
* `Cslib.Crypto.isHybridQPTOn_torusDGS`, `Cslib.Crypto.closeTo_torusDGSCoords_lll`,
  `Cslib.Crypto.isHybridQPTOn_torusSIVPFromLWE`, `Cslib.Crypto.isHybridQPTOn_torusPrimalBDDFromLWE`,
  `Cslib.Crypto.torusPrimalBDDFromLWE_isSolution_prob_ge`: `RegevDGSParams`-indexed LLL `DGS`,
  `SIVP`, and primal-`BDD` certificates and finite-parameter recovery bounds.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], via `QuantumDGSPool`.
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LLL Cslib.Crypto.LWE.TorusGrid
open Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Probability.PMF
open Cslib.ProbComp Cslib.Quantum Filter Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped BDDInput DGSInput GIVPInput IntTable QAdicLiftInput QuantumDGSInput RegevTorusInput

/-! ### 1. Fine-Grid Torus Pool-Fed Dual and Scaled-Dual `BDD` -/

section TorusPoolBDD

private noncomputable def regevTorusModQFromBatch (q g : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (basisB : IntTable) (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (batch : List (List ℤ)) (t : List ℚ) : ProbComp (List ℤ) := do
  let sampInp := RegevTorusInput.ofPrecision basisB q g (alphaSq / 2) noiseBits t
  let samples ← batch.mapM fun z => sampleRegevTorus (pure z) sampInp
  W samples

/-- Fine-grid torus pool-fed dual-lattice `BDD` reduction consuming pre-sampled coordinate vectors
from `pool` via `BitString.listBlock` and generating fine-grid torus LWE samples on
`ZMod (q * 2 ^ g)` via `sampleRegevTorus`. -/
noncomputable def bddFromPoolAndTorusLWE (q g m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (pool : List (List ℤ))
    (inp : BDDInput) : ProbComp (List ℤ) :=
  qAdicLiftProbIndexed
    (fun i t => regevTorusModQFromBatch q g alphaSq noiseBits inp.basisB W
      (BitString.listBlock m pool i) t)
    ⟨q, dualLiftRounds inp.basisB inp.distSq, intTableDualBasis inp.basisB, inp.target⟩

/-- Exact stateless `Fin.foldlM` evaluation law of `bddFromPoolAndTorusLWE` for `0 < q`. -/
theorem eval_bddFromPoolAndTorusLWE_eq_foldlM {q g m noiseBits : ℕ} (hq : 0 < q) (alphaSq : ℚ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (pool : List (List ℤ)) (inp : BDDInput) :
    ProbComp.eval (bddFromPoolAndTorusLWE q g m alphaSq noiseBits W pool inp) =
      (Fin.foldlM (dualLiftRounds inp.basisB inp.distSq) (fun resps i =>
        (((ProbComp.eval ((BitString.listBlock m pool i.val).mapM fun z =>
            sampleRegevTorus (pure z)
              (RegevTorusInput.ofPrecision inp.basisB q g (alphaSq / 2) noiseBits
                (qAdicTargetAt q (intTableDualBasis inp.basisB) inp.target resps)))).bind
          fun xs => ProbComp.eval (W xs))).map fun raw => resps ++ [raw]) []).map
        (qAdicFinish q (intTableDualBasis inp.basisB) inp.target) := by
  rw [bddFromPoolAndTorusLWE, eval_qAdicLiftProbIndexed_eq_foldlM hq]
  simp only [regevTorusModQFromBatch, ProbComp.eval_bind]

/-- Fine-grid torus primal `BDD` adapter on `intLattice (scaledDualBasis B)` backed by
`bddFromPoolAndTorusLWE` (guarded at `detIntTable inp.basisB = 0`). -/
private noncomputable def scaledDualBDDFromPoolTorus (q g m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (pool : List (List ℤ))
    (inp : BDDInput) : ProbComp (List ℤ) :=
  scaledDualBDDOfDual (bddFromPoolAndTorusLWE q g m alphaSq noiseBits W pool) inp

section TorusBDDPPT

attribute [local irreducible] encRat encIntBin encNat encUnary
  IntTable.enc BDDInput.enc QAdicLiftInput.enc RegevTorusInput.enc

variable {α : Type} {encCtx : α ↪ List Bool} {q g m noiseBits : α → ℕ} {alphaSq : α → ℚ}
  {pool : α → List (List ℤ)} {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}

/-- Unconditional strict-PPT certificate for `bddFromPoolAndTorusLWE`. -/
private theorem isPPTOn_bddFromPoolAndTorusLWE {inp : α → BDDInput}
    (hq : ComputableInPolyTime q encCtx encNat) (hg : ComputableInPolyTime g encCtx encUnary)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hpool : ComputableInPolyTime pool encCtx encDGSPool)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => bddFromPoolAndTorusLWE (q a) (g a) (m a) (alphaSq a) (noiseBits a) (W a)
        (pool a) (inp a)) := by
  let encR := encProd (encProd encCtx encUnary) (encList encRat)
  let mkInp (p : (α × ℕ) × List ℚ) : RegevTorusInput :=
    RegevTorusInput.ofPrecision (inp p.1.1).basisB (q p.1.1) (g p.1.1) (alphaSq p.1.1 / 2)
      (noiseBits p.1.1) p.2
  have hmk : ComputableInPolyTime mkInp encR RegevTorusInput.enc :=
    computableInPolyTime_regevTorusInput_ofPrecision (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hbatch : ComputableInPolyTime
      (fun p : (α × ℕ) × List ℚ => BitString.listBlock (m p.1.1) (pool p.1.1) p.1.2)
      encR encDGSPool := by
    realize_ppt [BitString.listBlock, encDGSPool]
  have hprep1 : ComputableInPolyTime (fun p : ((α × ℕ) × List ℚ) × List ℤ => (p.2, mkInp p.1))
      (encProd encR (encList encIntBin)) (encProd (encList encIntBin) RegevTorusInput.enc) := by
    realize_ppt
  have hsingle :=
    (isPPTOn_sampleRegevTorus_input (id' (encIn := encList encIntBin)).isPPTOn).preprocess hprep1
  have hprepW : ComputableInPolyTime
      (fun p : ((α × ℕ) × List ℚ) × List (List ℕ × ℕ) => (p.1.1.1, p.2))
      (encProd encR encLWESamples) (encProd encCtx encLWESamples) := by
    realize_ppt
  have hO : IsPPTOn encR (encList encIntBin)
      (fun p => regevTorusModQFromBatch (q p.1.1) (g p.1.1) (alphaSq p.1.1) (noiseBits p.1.1)
        (inp p.1.1).basisB (W p.1.1) (BitString.listBlock (m p.1.1) (pool p.1.1) p.1.2) p.2) :=
    (IsPPTOn.mapMWith hsingle hbatch).bind_with (hW.preprocess hprepW)
  have hlift : ComputableInPolyTime
      (fun a : α => (a, (⟨q a, dualLiftRounds (inp a).basisB (inp a).distSq,
        intTableDualBasis (inp a).basisB, (inp a).target⟩ : QAdicLiftInput)))
      encCtx (encProd encCtx QAdicLiftInput.enc) := by
    realize_ppt
  exact (isPPTOn_qAdicLiftProbIndexed (O := fun a i t =>
    regevTorusModQFromBatch (q a) (g a) (alphaSq a) (noiseBits a) (inp a).basisB (W a)
      (BitString.listBlock (m a) (pool a) i) t) hO).preprocess hlift

/-- Unconditional strict-PPT certificate for `scaledDualBDDFromPoolTorus`. -/
private theorem isPPTOn_scaledDualBDDFromPoolTorus {inp : α → BDDInput}
    (hq : ComputableInPolyTime q encCtx encNat) (hg : ComputableInPolyTime g encCtx encUnary)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hpool : ComputableInPolyTime pool encCtx encDGSPool)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => scaledDualBDDFromPoolTorus (q a) (g a) (m a) (alphaSq a) (noiseBits a) (W a)
        (pool a) (inp a)) :=
  isPPTOn_scaledDualBDDOfDual hinp <|
    isPPTOn_bddFromPoolAndTorusLWE (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (hW.preprocess (prepare := fun p : (α × BDDInput) × List (List ℕ × ℕ) => (p.1.1, p.2))
        (by realize_ppt))

end TorusBDDPPT

section TorusBDDSemantics

private theorem listBlock_ofFn_eq_getD {K m : ℕ} (v : Fin (K * m) → List ℤ) (i : ℕ) :
    BitString.listBlock m (List.ofFn v) i =
      (List.ofFn fun r : Fin K => List.ofFn (BitString.block v r)).getD i [] := by
  by_cases hi : i < K
  · rw [show i = (⟨i, hi⟩ : Fin K).val from rfl, BitString.listBlock_ofFn,
      List.getD_ofFn_eq_dite, dite_eq_left hi]
  · have hge : K ≤ i := Nat.le_of_not_lt hi
    rw [BitString.listBlock, List.drop_eq_nil_of_le (by simp [Nat.mul_le_mul_right m hge]),
      List.take_nil, List.getD_eq_default _ _ (by simp [hge])]

private theorem bind_iid_eval_bddFromPoolAndTorusLWE {q g m noiseBits : ℕ} (alphaSq : ℚ)
    (dgs : ProbComp (List ℤ)) (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (inp : BDDInput) :
    let K := dualLiftRounds inp.basisB inp.distSq
    let samp : List ℚ → ProbComp (List ℕ × ℕ) := fun t =>
      sampleRegevTorus dgs (RegevTorusInput.ofPrecision inp.basisB q g (alphaSq / 2) noiseBits t)
    ((PMF.iid (ProbComp.eval dgs) (bddPoolSize m inp.basisB inp.distSq)).map List.ofFn).bind
        (fun pool => ProbComp.eval (bddFromPoolAndTorusLWE q g m alphaSq noiseBits W pool inp)) =
      ProbComp.eval (qAdicLiftProb (regevModQOracle m samp W)
        ⟨q, K, intTableDualBasis inp.basisB, inp.target⟩) := by
  intro K samp
  let liftInp : QAdicLiftInput := ⟨q, K, intTableDualBasis inp.basisB, inp.target⟩
  have hblk : ((PMF.iid (ProbComp.eval dgs) (K * m)).map List.ofFn).bind
      (fun pool => ProbComp.eval (bddFromPoolAndTorusLWE q g m alphaSq noiseBits W pool inp)) =
      ((PMF.iid ((PMF.iid (ProbComp.eval dgs) m).map List.ofFn) K).map List.ofFn).bind fun bs =>
        ProbComp.eval (qAdicLiftProbIndexed
          (fun i t => regevTorusModQFromBatch q g alphaSq noiseBits inp.basisB W (bs.getD i []) t)
          liftInp) := by
    have hm2 : (PMF.iid ((PMF.iid (ProbComp.eval dgs) m).map List.ofFn) K).map List.ofFn =
        (PMF.iid (PMF.iid (ProbComp.eval dgs) m) K).map
          (fun B => List.ofFn fun i => List.ofFn (B i)) := by
      rw [PMF.iid_map, PMF.map_comp]
      rfl
    rw [hm2, ← PMF.iid_map_block (ProbComp.eval dgs) K m, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    exact congrArg _ (funext fun v => by
      simp only [Function.comp_def, bddFromPoolAndTorusLWE, liftInp, K, ← listBlock_ofFn_eq_getD v])
  rw [bddPoolSize, hblk]
  refine bind_iid_eval_qAdicLiftProbIndexed _ [] _ (regevModQOracle m samp W) (fun t => ?_) liftInp
  simp only [regevTorusModQFromBatch, regevModQOracle, ProbComp.eval_bind, ← PMF.bind_bind]
  rw [bind_iid_eval_mapM, ← sampleRegevTorus_eq_bind]

private theorem torusModQ_singleRound_succProb_ge {n q g m noiseBits : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε η δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη0 : 0 ≤ η)
    (hη : √2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (dgs : ProbComp (List ℤ))
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) (ENNReal.ofReal η))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal)
    (t' : Fin n → ℚ) (c' : Fin n → ℤ)
    (ht' : ‖WithLp.toLp 2 (fun i => (t' i : ℝ)) - dualLatticeVec B c'‖ ≤
      √(alphaSq : ℝ) * (q : ℝ) / (√2 * r)) :
    1 - (δ_lwe + (m : ℝ) * (η + (1 / 2 : ℝ) ^ noiseBits + 3 * ε)) ≤
      ((ProbComp.eval (regevModQOracle m (fun t =>
          sampleRegevTorus dgs (RegevTorusInput.ofPrecision (RowTable.ofMatrix B) q g (alphaSq / 2)
            noiseBits t)) W (List.ofFn t'))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let tVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (t' i : ℝ)
  let e' : EuclideanSpace ℝ (Fin n) := tVec - dualLatticeVec B c'
  have hαpos : 0 < √(alphaSq : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)
  have hre : r * ‖e'‖ ≤ (q : ℝ) * √(((alphaSq / 2 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Real.sqrt_div (Rat.cast_nonneg.mpr halphaSq.le),
      mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < √2 * r)).mp ht']
  have h1 := closeTo_eval_sampleRegevTorus_torusGridLWESample_of_mul_norm_le (intLattice B)
    (intLatticeBasis B hB) B (fun j => coe_intLatticeBasis_apply B hB j) dgs
    (RowTable.ofMatrix B) q g (alphaSq / 2) noiseBits (List.ofFn t') rfl rfl
    (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) r hr η hη0 hdgs
    (half_pos halphaSq) ⟨dualLatticeVec B c', dualLatticeVec_mem_dual hB c'⟩ e'
    (by ext i; simp [tVec, e']) ε hε hη hre
  rw [dualSecret_intLatticeBasis] at h1
  have hrep := ((h1.iid m).map List.ofFn).bind_left fun batch => ProbComp.eval (W batch)
  have hpi_eq : ((PMF.iid ((torusGridLWESample q g (fun j => (c' j : ZMod q))
        (torusGridGaussian q g √((r * ‖e'‖ / (q : ℝ)) ^ 2 + ((alphaSq / 2 : ℚ) : ℝ)))).map
        torusGridSampleToList) m).map List.ofFn) =
      (PMF.pi fun _ : Fin m => torusGridLWESample q g (fun j => (c' j : ZMod q))
        (torusGridGaussian q g √((r * ‖e'‖ / (q : ℝ)) ^ 2 + ((alphaSq / 2 : ℚ) : ℝ)))).map
        (fun X => List.ofFn fun i => torusGridSampleToList (X i)) := by
    rw [← PMF.iid_eq_pi, PMF.iid_map, PMF.map_comp]; rfl
  rw [← ProbComp.eval_replicate_iid, hpi_eq, PMF.bind_map, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] at hrep
  have hd := hrep.abs_toReal_sub_le (by positivity)
    {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}
  have hβmem := regevNoiseWidth_mem_Icc (NeZero.pos q) hr hαpos (norm_nonneg e') ht'
  have hβeq : √((r * ‖e'‖ / (q : ℝ)) ^ 2 + ((alphaSq / 2 : ℚ) : ℝ)) =
      √((r * ‖e'‖ / (q : ℝ)) ^ 2 + (√(alphaSq : ℝ) / √2) ^ 2) := by
    congr 2
    rw [div_pow, Real.sq_sqrt (Rat.cast_nonneg.mpr halphaSq.le), Real.sq_sqrt zero_le_two,
      Rat.cast_div, Rat.cast_ofNat]
  rw [hβeq] at hd
  simp only [regevModQOracle, ProbComp.eval_bind, Function.comp_def] at hd ⊢
  linarith [(abs_le.mp hd).1, hW (fun j => (c' j : ZMod q)) _ hβmem]

/-- **`PMF`-general dual-lattice `BDD` recovery bound on fine-grid torus samples.** -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches PoolBDDFromLWE)
theorem bddFromPoolAndTorusLWE_succProb_ge_of_closeTo {n q g m noiseBits secParam : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε δ_pool δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_pool : 0 ≤ δ_pool)
    (hη : √2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      √(alphaSq : ℝ) * (q : ℝ) / (√2 * r))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (μ_pool : PMF (List (List ℤ)))
    (hpool : CloseTo μ_pool
      ((PMF.iid ((discreteGaussian (intLattice B) r hr 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (bddPoolSize m (RowTable.ofMatrix B) dSq)).map List.ofFn)
      (ENNReal.ofReal δ_pool))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)) - δ_pool ≤
      ((μ_pool.bind fun pool =>
        ProbComp.eval (bddFromPoolAndTorusLWE q g m alphaSq noiseBits W pool
          ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  intro K
  let inp : BDDInput := ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩
  let dgsAlg (dgs : ProbComp (List ℤ)) : ProbComp (List ℤ) :=
    qAdicLiftProb (regevModQOracle m (fun t =>
      sampleRegevTorus dgs
        (RegevTorusInput.ofPrecision inp.basisB q g (alphaSq / 2) noiseBits t)) W)
      ⟨q, K, intTableDualBasis inp.basisB, inp.target⟩
  refine bind_pool_prob_ge_of_closeTo_iid _ _ μ_pool hδ_pool hpool
    (fun pool => bddFromPoolAndTorusLWE q g m alphaSq noiseBits W pool inp) dgsAlg {List.ofFn c₀}
    (fun dgs => bind_iid_eval_bddFromPoolAndTorusLWE alphaSq dgs W inp) fun dgs η hη0 hdgs => ?_
  let e₀ : Fin n → ℝ := fun i => (t₀ i : ℝ) - dualLatticeVec B c₀ i
  have he₀_eq : WithLp.toLp 2 e₀ = (WithLp.toLp 2 fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀ :=
    PiLp.ext fun _ => rfl
  have hlift := qAdicLiftProb_succProb_ge_dual (q := q) (K := K) (by omega) B hB t₀ c₀ e₀
    (d := √(alphaSq : ℝ) * (q : ℝ) / (√2 * r))
    (δ := δ_lwe + (m : ℝ) * (η + (1 / 2 : ℝ) ^ noiseBits + 3 * ε))
    (he₀_eq.symm ▸ hdist) (fun r => by simp [e₀, dualLatticeVec])
    (fun j => dualLiftRounds_lt_half hq B e₀ (he₀_eq.symm ▸ hsq) j)
    (regevModQOracle m (fun t => sampleRegevTorus dgs
      (RegevTorusInput.ofPrecision inp.basisB q g (alphaSq / 2) noiseBits t)) W)
    (fun t' c' ht' => torusModQ_singleRound_succProb_ge B hB alphaSq halphaSq hr hε hη0.le hη
      dgs hdgs W hW t' c' ht')
  rw [← intTableDualBasis_ofMatrix hB] at hlift
  have hN : (bddPoolSize m (RowTable.ofMatrix B) dSq : ℝ) = (K : ℝ) * (m : ℝ) := by
    simp [K, bddPoolSize]
  linarith [hlift, show (K : ℝ) * ((m : ℝ) * η) = (bddPoolSize m (RowTable.ofMatrix B) dSq : ℝ) * η
    by rw [hN, mul_assoc]]

/-- **`PMF`-general primal `BDD.IsSolution` bound on `intLattice (scaledDualBasis B)`** for
`scaledDualBDDFromPoolTorus`. -/
private theorem scaledDualBDDFromPoolTorus_isSolution_prob_ge {n q g m noiseBits secParam : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (tScaled : List ℚ) (d₀Sq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {d₀ r ε δ_pool δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_pool : 0 ≤ δ_pool)
    (hη : √2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hvalid : BDD.IsValidInstance (intLattice (scaledDualBasis B)) d₀
      (WithLp.toLp 2 fun i : Fin n => (tScaled.getD i.val 0 : ℝ)))
    (hd₀ : d₀ ≤ |(B.det : ℝ)| * √(alphaSq : ℝ) * (q : ℝ) / (√2 * r))
    (hd₀Sq : d₀ ^ 2 ≤ (d₀Sq : ℝ))
    (μ_pool : PMF (List (List ℤ)))
    (hpool : CloseTo μ_pool
      ((PMF.iid ((discreteGaussian (intLattice B) r hr 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (bddPoolSize m (RowTable.ofMatrix B) (d₀Sq / (B.det : ℚ) ^ 2))).map List.ofFn)
      (ENNReal.ofReal δ_pool))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        torusGridLWESample q g s (torusGridGaussian q g β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) (d₀Sq / (B.det : ℚ) ^ 2)
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)) - δ_pool ≤
      ((μ_pool.bind fun pool =>
        ProbComp.eval (scaledDualBDDFromPoolTorus q g m alphaSq noiseBits W pool
          ⟨secParam, RowTable.ofMatrix B, tScaled, d₀Sq⟩)).toOuterMeasure
        {v | BDD.IsSolution (intLattice (scaledDualBasis B)) d₀
          (WithLp.toLp 2 fun i : Fin n => (tScaled.getD i.val 0 : ℝ))
          (toVecℤ fun i : Fin n => v.getD i.val 0)}).toReal :=
  scaledDualBDDOfDual_isSolution_prob_ge B hB tScaled d₀Sq hvalid hd₀Sq μ_pool
    (bddFromPoolAndTorusLWE q g m alphaSq noiseBits W) fun t₀ c₀ hdist hsq =>
      bddFromPoolAndTorusLWE_succProb_ge_of_closeTo (noiseBits := noiseBits) (secParam := secParam)
        hq B hB t₀ c₀ (d₀Sq / (B.det : ℚ) ^ 2) alphaSq halphaSq hr hε hδ_pool hη
        (hdist.trans ((div_le_iff₀' (abs_pos.mpr (Int.cast_ne_zero.mpr hB))).mpr
          (by rwa [← mul_div_assoc, ← mul_assoc])))
        hsq μ_pool hpool W hW

end TorusBDDSemantics

end TorusPoolBDD

/-! ### 2. Fine-Grid Torus Iterative Quantum `DGS` Samplers -/

section TorusMainSamplers

variable {α : Type} {encCtx : α ↪ List Bool}
  {cfg : α → QuantumDGSInput} {gridDepth : α → ℕ}
  {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}

private noncomputable def torusScaledDualBDD (cfg : α → QuantumDGSInput) (gridDepth : α → ℕ)
    (W : α → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (a : α) (pool : List (List ℤ)) (inp : BDDInput) : ProbComp (List ℤ) :=
  scaledDualBDDFromPoolTorus (cfg a).modulus (gridDepth a) (cfg a).sampleCount (cfg a).alphaSq
    (cfg a).noiseBits (W a) pool inp

private theorem isPPTOn_torusScaledDualBDD
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encPoolBDDQuery encCtx) (encList encIntBin)
      (fun p => torusScaledDualBDD cfg gridDepth W p.1.1 p.1.2 p.2) :=
  isPPTOn_scaledDualBDDFromPoolTorus (by realize_ppt [encPoolBDDQuery])
    (by realize_ppt [encPoolBDDQuery]) (by realize_ppt [encPoolBDDQuery])
    (by realize_ppt [encPoolBDDQuery]) (by realize_ppt [encPoolBDDQuery])
    (by realize_ppt [encPoolBDDQuery]) (by realize_ppt [encPoolBDDQuery])
    (hW.preprocess (prepare := fun p : ((α × List (List ℤ)) × BDDInput) × List (List ℕ × ℕ) =>
      (p.1.1.1, p.2)) (by realize_ppt [encPoolBDDQuery]))

/-- Fine-grid torus iterative quantum `DGS` basis-coordinate sampler from a strict-PPT fine-grid
torus search-LWE solver `W`. -/
private noncomputable def quantumDGSCoordsFromTorusLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) : PMF (List ℤ) :=
  quantumDGSCoordsFromScaledDualBDD hcfg (isPPTOn_torusScaledDualBDD hcfg hgd hW) a

/-- Fine-grid torus iterative quantum `DGS` ambient-coordinate (`intLatticeCoords`) sampler from a
strict-PPT fine-grid torus search-LWE solver `W`. -/
private noncomputable def quantumDGSFromTorusLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) : PMF (List ℤ) :=
  (quantumDGSCoordsFromTorusLWE hcfg hgd hW a).map (intTableMulVec (cfg a).basisB)

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDGSCoordsFromTorusLWE`. -/
private theorem isHybridQPTOn_quantumDGSCoordsFromTorusLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn encCtx (encList encIntBin) (quantumDGSCoordsFromTorusLWE hcfg hgd hW) :=
  isHybridQPTOn_quantumDGSCoordsFromScaledDualBDD hcfg (isPPTOn_torusScaledDualBDD hcfg hgd hW)

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDGSFromTorusLWE`. -/
private theorem isHybridQPTOn_quantumDGSFromTorusLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn encCtx (encList encIntBin) (quantumDGSFromTorusLWE hcfg hgd hW) :=
  (isHybridQPTOn_quantumDGSCoordsFromTorusLWE hcfg hgd hW).map_with <| by
    have _ := computableInPolyTime_intTableMulVec
    realize_ppt

/-- Finite-parameter basis-coordinate `CloseTo` bound for `quantumDGSCoordsFromTorusLWE`. -/
private theorem closeTo_quantumDGSCoordsFromTorusLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hgd : ComputableInPolyTime gridDepth encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hq : 2 ≤ (cfg a).modulus) (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε) (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hW_succ : letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          torusGridLWESample (cfg a).modulus (gridDepth a) s
            (torusGridGaussian (cfg a).modulus (gridDepth a) β)).bind fun X =>
          ProbComp.eval (W a (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal) :
    let inp := cfg a
    let S := inp.schedule.stepCount
    let N := inp.poolSize
    CloseTo (quantumDGSCoordsFromTorusLWE hcfg hgd hW a)
      ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal ((N : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((S * N + 1 : ℕ) : ℝ) * inp.stepError ε δ_lwe)) :=
  closeTo_quantumDGSCoordsFromScaledDualBDD hcfg (isPPTOn_torusScaledDualBDD hcfg hgd hW) a hbasis
    hB htarget_pos hαq hε hα_lt htarget fun hn hr tScaled hη hvalid hd₀ hd₀Sq => by
      have : NeZero (cfg a).modulus := ⟨by omega⟩
      have hdiv : ((B.det : ℚ) ^ 2 * (cfg a).maxDualDistSq) / (B.det : ℚ) ^ 2 =
          (cfg a).maxDualDistSq :=
        mul_div_cancel_left₀ _ (pow_ne_zero 2 (Int.cast_ne_zero.mpr hB))
      have hres := scaledDualBDDFromPoolTorus_isSolution_prob_ge (noiseBits := (cfg a).noiseBits)
        (secParam := (cfg a).secParam) hq B hB tScaled ((B.det : ℚ) ^ 2 * (cfg a).maxDualDistSq)
        (cfg a).alphaSq (alphaSq_pos_of_alpha_mul_q_ge hn hαq) hr hε le_rfl hη hvalid hd₀ hd₀Sq _
        (by rw [hdiv, ENNReal.ofReal_zero]; exact CloseTo.refl _) (W a) hW_succ
      dsimp only at hres
      rwa [hdiv, sub_zero] at hres

end TorusMainSamplers

/-! ### 3. `RegevDGSParams`-Indexed Fine-Grid Torus Adapters -/

section TorusRegevAdapters

/-- `RegevDGSParams`-indexed fine-grid torus basis-coordinate `DGS` sampler. -/
noncomputable def torusDGSCoords (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    DGSInput → PMF (List ℤ) :=
  quantumDGSCoordsFromTorusLWE (computableInPolyTime_regevDGSCfg hP)
    (hg.comp (DGSInput.enc_secParam_polyTime id')) (isPPTOn_regevDGSSolver hW)

/-- `RegevDGSParams`-indexed fine-grid torus ambient-coordinate `DGS` sampler. -/
noncomputable def torusDGS (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    DGSInput → PMF (List ℤ) :=
  quantumDGSFromTorusLWE (computableInPolyTime_regevDGSCfg hP)
    (hg.comp (DGSInput.enc_secParam_polyTime id')) (isPPTOn_regevDGSSolver hW)

private theorem isHybridQPTOn_torusDGSCoords (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn DGSInput.enc (encList encIntBin) (torusDGSCoords P hP hg hW) :=
  isHybridQPTOn_quantumDGSCoordsFromTorusLWE _ _ _

/-- Unconditional `IsHybridQPTOn` certificate for `torusDGS`. -/
theorem isHybridQPTOn_torusDGS (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn DGSInput.enc (encList encIntBin) (torusDGS P hP hg hW) :=
  isHybridQPTOn_quantumDGSFromTorusLWE _ _ _

/-- `torusDGS` is the `intTableMulVec` pushforward of `torusDGSCoords`. -/
theorem torusDGS_eq_map (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (d : DGSInput) :
    torusDGS P hP hg hW d = (torusDGSCoords P hP hg hW d).map (intTableMulVec d.basisB) := by rfl

/-- LLL-preprocessed `regevLLLDGSError` `CloseTo` bound for `torusDGSCoords` (unregistered rule-2
intermediate step toward `#23186`, after [Regev2009], with a classical strict-PPT fine-grid torus
solver `W`, `IsHybridQPTOn` output law, discrete fine-grid noise, and `2 * √n` threshold). -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem closeTo_torusDGSCoords_lll (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {κ n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (hq : 2 ≤ P.q κ) {w : ℚ} (hw : 0 < w)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    {ε δ_lwe : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) *
        smoothingParameter (intLattice (lllColsMatrix B)) ε ≤ √(w : ℝ))
    (hW_succ : letI : NeZero (P.q κ) := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
        β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
          torusGridLWESample (P.q κ) (g κ) s
            (torusGridGaussian (P.q κ) (g κ) β)).bind fun X =>
          ProbComp.eval (W κ (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let B' := lllColsMatrix B
    have hB' : B'.det ≠ 0 := abs_ne_zero.mp ((lllColsMatrix_spec hB).2.1 ▸ abs_ne_zero.mpr hB)
    CloseTo (torusDGSCoords P hP hg hW ⟨κ, RowTable.ofMatrix B', w⟩)
      ((discreteGaussian (intLattice B') √(w : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j)
      (ENNReal.ofReal (regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ)
        (P.invStepEps κ) ε δ_lwe)) := by
  intro B' hB'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlhs : torusDGSCoords P hP hg hW ⟨κ, RowTable.ofMatrix B', w⟩ = PMF.pure [] :=
      quantumDGSCoordsFromScaledDualBDD_of_numRows_eq_zero _ _ (RowTable.numRows_ofMatrix B')
    have hrhs : (discreteGaussian (intLattice B') √(w : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map
        (fun v => List.ofFn fun j => (intLatticeBasis B' hB').repr v j) = PMF.pure [] := by
      simp only [List.ofFn_zero]
      exact PMF.map_const _ []
    rw [hlhs, hrhs]
    exact (CloseTo.refl _).mono bot_le
  have : NeZero (P.q κ) := ⟨by omega⟩
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have hcl := closeTo_quantumDGSCoordsFromTorusLWE (computableInPolyTime_regevDGSCfg hP)
    (hg.comp (DGSInput.enc_secParam_polyTime id')) (isPPTOn_regevDGSSolver hW)
    ⟨κ, RowTable.ofMatrix B', w⟩ rfl hB' hq hw hαq hε0 hα_lt htarget hW_succ
  exact hcl.mono (ENNReal.ofReal_le_ofReal (dgsError_lll_le
    (inp := regevDGSCfg P ⟨κ, RowTable.ofMatrix B', w⟩) hB hn rfl hα0 hε0 hε hα_lt htarget))

/-- Fine-grid torus hybrid-QPT `SIVP` reduction indexed by `RegevDGSParams`. -/
noncomputable def torusSIVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount : ℕ) (inp : GIVPInput) : PMF IntTable :=
  regevSIVPFromDGS P.alphaSq (torusDGS P hP hg hW) invEps blockCount inp

/-- Unfolding equation for `torusSIVPFromLWE`. -/
theorem torusSIVPFromLWE_eq (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount : ℕ) (inp : GIVPInput) :
    let basisRed := lllIntTableCols inp.basisB
    let scaleSq := ⌈4 * (basisRed.numRows : ℚ) / P.alphaSq inp.secParam⌉₊
    torusSIVPFromLWE P hP hg hW invEps blockCount inp =
      sivpGridPMFOfDGS (torusDGS P hP hg hW) 1 (sivpGridLen scaleSq invEps basisRed) blockCount
        ⟨inp.secParam, basisRed⟩ :=
  regevSIVPFromDGS_eq P.alphaSq (torusDGS P hP hg hW) invEps blockCount inp

/-- Unconditional `IsHybridQPTOn` certificate for `torusSIVPFromLWE`. -/
theorem isHybridQPTOn_torusSIVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {invEps blockCount : ℕ → ℕ}
    (hinvEps : ComputableInPolyTime invEps encUnary encNat)
    (hblockCount : ComputableInPolyTime blockCount encUnary encUnary) :
    IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp => torusSIVPFromLWE P hP hg hW (invEps inp.secParam)
        (blockCount inp.secParam) inp) :=
  isHybridQPTOn_regevSIVPFromDGS hP.alphaSq (isHybridQPTOn_torusDGS P hP hg hW) hinvEps hblockCount

/-- Fine-grid torus hybrid-QPT primal `BDD` reduction indexed by `RegevDGSParams`. -/
noncomputable def torusPrimalBDDFromLWE (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (inp : BDDInput) : PMF (List ℤ) :=
  regevPrimalBDDFromPool P (torusDGSCoords P hP hg hW)
    (fun κ pool dualInp => bddFromPoolAndTorusLWE (P.q κ) (g κ) (P.m κ) (P.alphaSq κ)
      (P.noiseBits κ) (W κ) pool dualInp) inp

/-- Unconditional `IsHybridQPTOn` certificate for `torusPrimalBDDFromLWE`. -/
theorem isHybridQPTOn_torusPrimalBDDFromLWE (P : RegevDGSParams) (hP : P.PolyTime) {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn BDDInput.enc (encList encIntBin) (torusPrimalBDDFromLWE P hP hg hW) := by
  have _ := hP.q; have _ := hP.m; have _ := hP.alphaSq; have _ := hP.noiseBits
  refine isHybridQPTOn_regevPrimalBDDFromPool P hP (isHybridQPTOn_torusDGSCoords P hP hg hW) ?_
  exact isPPTOn_bddFromPoolAndTorusLWE (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (hW.preprocess (prepare := fun p : ((ℕ × List (List ℤ)) × BDDInput) × List (List ℕ × ℕ) =>
      (p.1.1.1, p.2)) (by realize_ppt))

/-- Finite-parameter primal-lattice `BDD.IsSolution` recovery bound for `torusPrimalBDDFromLWE` on
`intLattice B` (unregistered rule-2 intermediate step toward `#23186`, after [Regev2009], with a
classical strict-PPT fine-grid torus solver `W` and `IsHybridQPTOn` output law), mirroring
`regevPrimalBDDFromLWE_isSolution_prob_ge` for fine-grid torus solvers. -/
theorem torusPrimalBDDFromLWE_isSolution_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {g : ℕ → ℕ} (hg : ComputableInPolyTime g encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {n smoothBits κ : ℕ} (hsm : n ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (target : List ℚ) (hlen : target.length = n) (distSq : ℚ) (hdistSq : 0 < distSq)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    (hsmooth : 2 * √(distSq : ℝ) * √(smoothBits : ℝ) ≤
      √(P.alphaSq κ : ℝ) * minimum (intLattice B))
    (hval : BDD.IsValidInstance (intLattice B) √(distSq : ℝ)
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)))
    {δ_lwe : ℝ}
    (hW_succ : letI : NeZero (P.q κ) := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
        β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
          torusGridLWESample (P.q κ) (g κ) s
            (torusGridGaussian (P.q κ) (g κ) β)).bind fun X =>
          ProbComp.eval (W κ (List.ofFn fun i => torusGridSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_dgs : ℝ :=
      regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - ((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
      ((torusPrimalBDDFromLWE P hP hg hW ⟨κ, RowTable.ofMatrix B, target, distSq⟩).toOuterMeasure
        {x : List ℤ | BDD.IsSolution (intLattice B) √(distSq : ℝ)
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal := by
  have : NeZero (P.q κ) := ⟨by omega⟩
  refine regevPrimalBDDFromPool_isSolution_prob_ge P (torusDGSCoords P hP hg hW)
    (fun κ pool dualInp => bddFromPoolAndTorusLWE (P.q κ) (g κ) (P.m κ) (P.alphaSq κ)
      (P.noiseBits κ) (W κ) pool dualInp) hsm B hB target hlen distSq hdistSq hαq hα_lt
    hsmooth hval (fun hn hrSq htarget => ?_)
    (fun hn hrSq hη_ok t₀ c₀ hdist_ok hsq_ok hcl => ?_)
  · have hε12 : (1 / 2 : ℝ) ^ smoothBits ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega : smoothBits ≠ 0)
    exact closeTo_torusDGSCoords_lll P hP hg hW (det_scaledDualBasis_ne_zero hB) hq hrSq hαq
      (by positivity) hε12 hα_lt htarget hW_succ
  · have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
    have hD' : (lllColsMatrix (scaledDualBasis B)).det ≠ 0 :=
      abs_ne_zero.mp ((lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).2.1 ▸
        abs_ne_zero.mpr (det_scaledDualBasis_ne_zero hB))
    have hpool := (hcl.iid (bddPoolSize (P.m κ) (RowTable.ofMatrix
      (lllColsMatrix (scaledDualBasis B))) (distSq / (B.det : ℚ) ^ 2))).map List.ofFn
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hpool
    have hb := bddFromPoolAndTorusLWE_succProb_ge_of_closeTo (noiseBits := P.noiseBits κ)
      (secParam := κ) hq (lllColsMatrix (scaledDualBasis B)) hD' t₀ c₀ (distSq / (B.det : ℚ) ^ 2)
      (P.alphaSq κ) hα0 (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (regevLLLDGSError_nonneg ..))
      hη_ok hdist_ok hsq_ok _ hpool (W κ) hW_succ
    simpa only [bddPoolSize, Nat.cast_mul, show ∀ a b c d e f : ℝ,
      1 - a * (b + c * (d + e)) - a * c * f = 1 - a * (b + c * (d + (f + e))) by intros; ring]
      using hb

end TorusRegevAdapters

end Cslib.Crypto

end
