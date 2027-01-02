/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.MP12
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Perturbation.GadgetMod
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Perturbation.SampleDCore
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefMetric

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Bitwise

/-!
# Certified Strict-PPT Gadget Coset and Perturbation Samplers for MP12 Trapdoors

This module assembles the two certified uniform strict-PPT sampling engines behind
[MicciancioPeikert2012] (numbering below follows the customary IACR ePrint 2011/501 Sections 4 and
5.4, whose full text was not inspected locally per `manual/sources.md`) for arbitrary moduli
`1 <= q <= 2 ^ w` (covering both prime moduli `q = p` and power-of-two moduli `q = 2 ^ w`), on top
of `Perturbation.GadgetMod`, `Perturbation.SampleDCore`, and `Matrix.PosDefMetric`:

1. **Certified strict-PPT gadget coset sampler (`pptSampleGadgetCoset`):**
   Independently samples each of the `n` length-`w` blocks on `Λ_q^{u_i}(gᵀ)` via
   `gramSchmidtCoeffsViaSolve` + `pptSampleDCoords` and concatenates them. Proves unconditional
   `@[program_certificate] IsPPTOn`, exact syndrome equation `G * z = u` mod `q`, unconditional
   Euclidean norm bound `‖z_i‖ <= √w * (tail * s + 3 * √5)`, and explicit `CloseTo` bound against
   the exact spherical coset discrete Gaussian `gadgetCosetGaussian`.
2. **Certified strict-PPT MP12 perturbation sampler (`pptSamplePerturbation`):**
   Uses `Cslib.ForMathlib.Matrix.MetricVec` on `Fin m → ℝ` induced by any positive-definite real
   matrix `M` (`⟪x, y⟫ = x ⬝ᵥ (M *ᵥ y)`), forms the MP12 perturbation covariance
   `Σ_p = sSq * I - sGSq * [R; I] [R; I]ᵀ`, inverts it rationally via
   `Cslib.LinearAlgebra.ratMatrixInvViaSolve`, and runs `gramSchmidtCoeffsViaSolve` +
   `pptSampleDCoords` at width `1`. Proves unconditional `@[program_certificate] IsPPTOn`,
   unconditional Euclidean norm bound `‖p‖_2 <= s * √(mbar + k) * (tail + 3 / r_p)`, and explicit
   `CloseTo` bound against the exact ellipsoidal discrete Gaussian `idealPerturbationLaw`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.GadgetCosetInput`, `Cslib.Crypto.LWE.Trapdoor.pptSampleScalarCoset`,
  `Cslib.Crypto.LWE.Trapdoor.pptSampleGadgetCoset`,
  `Cslib.Crypto.LWE.Trapdoor.scalarCosetGaussian`, `Cslib.Crypto.LWE.Trapdoor.gadgetCosetGaussian`:
  strict-PPT gadget coset sampler and exact spherical coset Gaussian law.
* `Cslib.Crypto.LWE.Trapdoor.perturbationLiftMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.perturbationCov`, `Cslib.Crypto.LWE.Trapdoor.PerturbationInput`,
  `Cslib.Crypto.LWE.Trapdoor.pptSamplePerturbation`,
  `Cslib.Crypto.LWE.Trapdoor.idealPerturbationLaw`: MP12 perturbation covariance, strict-PPT
  perturbation sampler, and exact ellipsoidal discrete Gaussian.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.isPPTOn_pptSampleGadgetCoset`,
  `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSampleGadgetCoset_syndrome`,
  `Cslib.Crypto.LWE.Trapdoor.closeTo_pptSampleGadgetCoset`,
  `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSampleScalarCoset_norm_le`,
  `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSampleGadgetCoset_norm_le`: strict-PPT, syndrome,
  `CloseTo`, and norm guarantees for `pptSampleGadgetCoset`.
* `Cslib.Crypto.LWE.Trapdoor.posDef_perturbationCov`,
  `Cslib.Crypto.LWE.Trapdoor.isPPTOn_pptSamplePerturbation`,
  `Cslib.Crypto.LWE.Trapdoor.closeTo_pptSamplePerturbation`,
  `Cslib.Crypto.LWE.Trapdoor.mem_support_pptSamplePerturbation_norm_le`: positive-definiteness,
  strict-PPT, `CloseTo`, and norm guarantees for `pptSamplePerturbation`.

## Scope

* Concrete finite-parameter bounds, uniform strict-PPT certificates over `ProbComp`, and inline
  quantitative `< 1` non-vacuity witnesses for both `closeTo_pptSampleGadgetCoset` and
  `closeTo_pptSamplePerturbation`; the MP12 convolution theorem, trapdoor generator, preimage
  sampler, and `DualRegev.GPVTrapdoor` adapter build on this module in downstream files.
* Builds natively on in-repo `Trapdoor/{Gadget,Basic,SamplePre,MP12}` (Karn Seth, Abdulrahman
  Diaa, Samuel Schlesinger), `Algorithms/LatticeReduction/SampleD` (Abdulrahman Diaa),
  `Crypto/Computational/Lattice/SampleDPolyTime` (Samuel Schlesinger, Phillipp Schoppmann),
  `Computability/Probabilistic/DiscreteGaussian1D` (Mayank Rathee), and
  `Algorithms/LinearAlgebra/BareissElimination` (Samuel Schlesinger).

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customarily Sections 4 and 5.4, EUROCRYPT 2012 / IACR ePrint
  2011/501).
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008] (customarily Section 4.1).
* [P. N. Klein, *Finding the closest lattice vector when it's unusually close*][Klein2000].
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.LinearAlgebra Cslib.Probability Cslib.Crypto Cslib.Algorithms.LatticeReduction
open Cslib.ForMathlib.Matrix
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable Cslib.LinearAlgebra.RatTable
open scoped GramSchmidtData SampleDCoordsInput

/-! ### 1. Certified strict-PPT gadget coset sampler (`pptSampleGadgetCoset`) -/

section GadgetCosetSampler

/-- Input specification for the certified strict-PPT gadget discrete Gaussian coset sampler
`pptSampleGadgetCoset` over `ZMod q` (`1 <= q <= 2 ^ w`). -/
@[ext]
structure GadgetCosetInput where
  /-- Binary modulus `q` (`1 <= q <= 2 ^ width`). -/
  modulus : ℕ
  /-- Unary gadget bit width `w`. -/
  width : ℕ
  /-- Target syndrome residues `u_0, ..., u_{n - 1}` represented as naturals in `[0, q)`. -/
  syndrome : List ℕ
  /-- Rational squared Gaussian width `s_G² > 0`. -/
  sSq : ℚ
  /-- Unary tail-cutoff multiplier for `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic precision for `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap for `sampleZ`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace GadgetCosetInput

/-- Framing encoding of `GadgetCosetInput`. -/
enc_structure enc : GadgetCosetInput where
  modulus : encNat, width : encUnary, syndrome : encNatList,
  sSq : encRat, tail : encUnary, prec : encUnary, maxTrials : encUnary

end GadgetCosetInput

open scoped GadgetCosetInput

/-- Integer entry `(i, j)` of `scalarBasisMod q w` at runtime indices. -/
@[expose] def scalarBasisModEntry (q w i j : ℕ) : ℤ :=
  if j + 1 < w then
    if i = j then 2 else if i = j + 1 then -1 else 0
  else if q = 2 ^ w then
    if i = j then 2 else 0
  else
    ((q.testBit i).toNat : ℤ)

/-- Gram matrix `S_{q, w}ᵀ * S_{q, w}` as a `w × w` `RatTable`. -/
@[expose] def scalarBasisGramTable (q w : ℕ) : RatTable :=
  RowTable.tabulate w w fun i j =>
    (((List.range w).map fun r =>
      scalarBasisModEntry q w r i * scalarBasisModEntry q w r j).sum : ℚ)

/-- Binary `{0, 1}` decomposition of `u % q` as a length-`w` integer list. -/
@[expose] def scalarDecompList (q w u : ℕ) : List ℤ :=
  (List.range w).map fun i => (((u % q).testBit i).toNat : ℤ)

/-- Inner products `⟨col_i(S_{q, w}), -t⟩` as a length-`w` rational list. -/
@[expose] def scalarCosetCenterRHS (q w u : ℕ) : List ℚ :=
  let t := scalarDecompList q w u
  (List.range w).map fun i =>
    -(((List.range w).map fun r => scalarBasisModEntry q w r i * t.getD r 0).sum : ℚ)

/-- Combine a sampled coordinate vector `a` with the binary decomposition of `u % q` via
`scalarBasisMod q w`. -/
@[expose] def scalarCosetCombine (q w u : ℕ) (a : List ℤ) : List ℤ :=
  let t := scalarDecompList q w u
  (List.range w).map fun i =>
    t.getD i 0 + ((List.range w).map fun j => scalarBasisModEntry q w i j * a.getD j 0).sum

/-- Single-block certified strict-PPT sampler on `Λ_q^u(gᵀ)` returning a length-`w` integer list. -/
@[expose] noncomputable def pptSampleScalarCoset (q w u : ℕ) (sSq : ℚ)
    (tail prec maxTrials : ℕ) : ProbComp (List ℤ) := do
  let gs := gramSchmidtCoeffsViaSolve (scalarBasisGramTable q w) (scalarCosetCenterRHS q w u)
  let a ← pptSampleDCoords ⟨gs, sSq, tail, prec, maxTrials⟩
  return scalarCosetCombine q w u a

/-- Certified strict-PPT gadget discrete Gaussian coset sampler over `ZMod q`: independently
samples each of the `n = inp.syndrome.length` blocks of size `w` via `pptSampleScalarCoset` and
concatenates them into a length-`n * w` integer vector `z`. -/
@[expose] noncomputable def pptSampleGadgetCoset (inp : GadgetCosetInput) : ProbComp (List ℤ) := do
  let blocks ← inp.syndrome.mapM fun u =>
    pptSampleScalarCoset inp.modulus inp.width u inp.sSq inp.tail inp.prec inp.maxTrials
  return blocks.flatten

section GadgetCosetPPT
attribute [local irreducible] encRat encIntBin encNat encUnary RatTable.enc
  GramSchmidtData.enc SampleDCoordsInput.enc GadgetCosetInput.enc

private theorem computableInPolyTime_testBit_int {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => (((n a).testBit (k a)).toNat : ℤ)) encIn encIntBin := by
  simp_rw [Nat.toNat_testBit]
  have hpow : ComputableInPolyTime (fun a => 2 ^ k a) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hk
  polytime

@[local fun_prop]
private theorem computableInPolyTime_scalarBasisModEntry {α : Type} {encIn : α ↪ List Bool}
    {q w i j : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat) (hw : ComputableInPolyTime w encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime
      (fun a => scalarBasisModEntry (q a) (w a) (i a) (j a)) encIn encIntBin := by
  unfold scalarBasisModEntry
  have hbit := computableInPolyTime_testBit_int hq hi
  have h2w : ComputableInPolyTime (fun a => 2 ^ w a) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hw
  have hqeq : ComputableInPolyTime (fun a => decide (q a = 2 ^ w a)) encIn encBool := by
    polytime
  exact ComputableInPolyTime.ite_decide (by polytime)
    (ComputableInPolyTime.ite_decide (by polytime) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.ite_decide (by polytime) (ComputableInPolyTime.const (-1))
        (ComputableInPolyTime.const 0)))
    (ComputableInPolyTime.ite_decide hqeq
      (ComputableInPolyTime.ite_decide (by polytime) (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.const 0))
      hbit)

@[local fun_prop]
private theorem computableInPolyTime_scalarDecompList {α : Type} {encIn : α ↪ List Bool}
    {q w u : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat) (hw : ComputableInPolyTime w encIn encUnary)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun a => scalarDecompList (q a) (w a) (u a)) encIn encIntList := by
  unfold scalarDecompList
  have hmod : ComputableInPolyTime (fun p : α × ℕ => u p.1 % q p.1)
      (encProd encIn encUnary) encNat :=
    ComputableInPolyTime.binary_mod' (hu.comp (ComputableInPolyTime.fst encIn encUnary))
      (hq.comp (ComputableInPolyTime.fst encIn encUnary))
  have hbit := computableInPolyTime_testBit_int hmod (ComputableInPolyTime.snd encIn encUnary)
  exact ComputableInPolyTime.mapWithInput (by polytime) hbit

private structure ScalarCosetRowCtx where
  modulus : ℕ
  width : ℕ
  u : ℕ
  a : List ℤ
  row : ℕ

private enc_structure scalarCosetRowCtxEnc : ScalarCosetRowCtx where
  modulus : encNat, width : encUnary, u : encNat, a : encIntList, row : encUnary

section ScalarCosetCombinePPT
attribute [local irreducible] scalarCosetRowCtxEnc scalarBasisModEntry scalarDecompList

private theorem computableInPolyTime_scalarCosetRow :
    ComputableInPolyTime
      (fun ctx : ScalarCosetRowCtx =>
        (scalarDecompList ctx.modulus ctx.width ctx.u).getD ctx.row 0 +
          ((List.range ctx.width).map fun j =>
            scalarBasisModEntry ctx.modulus ctx.width ctx.row j * ctx.a.getD j 0).sum)
      scalarCosetRowCtxEnc encIntBin := by
  have hterm : ComputableInPolyTime
      (fun s : ScalarCosetRowCtx × ℕ =>
        scalarBasisModEntry s.1.modulus s.1.width s.1.row s.2 * s.1.a.getD s.2 0)
      (encProd scalarCosetRowCtxEnc encUnary) encIntBin := by polytime
  have hlist : ComputableInPolyTime
      (fun ctx : ScalarCosetRowCtx =>
        (List.range ctx.width).map fun j =>
          scalarBasisModEntry ctx.modulus ctx.width ctx.row j * ctx.a.getD j 0)
      scalarCosetRowCtxEnc encIntList :=
    ComputableInPolyTime.mapWithInput (by polytime) hterm
  polytime

private theorem computableInPolyTime_scalarCosetCombine :
    ComputableInPolyTime
      (fun q : (GadgetCosetInput × ℕ) × List ℤ =>
        scalarCosetCombine q.1.1.modulus q.1.1.width q.1.2 q.2)
      (encProd (encProd GadgetCosetInput.enc encNat) encIntList) encIntList := by
  unfold scalarCosetCombine
  dsimp only
  have hpack : ComputableInPolyTime
      (fun r : ((GadgetCosetInput × ℕ) × List ℤ) × ℕ =>
        ScalarCosetRowCtx.mk r.1.1.1.modulus r.1.1.1.width r.1.1.2 r.1.2 r.2)
      (encProd (encProd (encProd GadgetCosetInput.enc encNat) encIntList) encUnary)
      scalarCosetRowCtxEnc :=
    scalarCosetRowCtxEnc_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime)
  have hrow := computableInPolyTime_scalarCosetRow.comp hpack
  dsimp only [Function.comp_def] at hrow
  have hrange : ComputableInPolyTime
      (fun q : (GadgetCosetInput × ℕ) × List ℤ => List.range q.1.1.width)
      (encProd (encProd GadgetCosetInput.enc encNat) encIntList) (encList encUnary) := by polytime
  exact ComputableInPolyTime.mapWithInput
    (f := fun q i =>
      (scalarDecompList q.1.1.modulus q.1.1.width q.1.2).getD i 0 +
        ((List.range q.1.1.width).map fun j =>
          scalarBasisModEntry q.1.1.modulus q.1.1.width i j * q.2.getD j 0).sum)
    hrange hrow

end ScalarCosetCombinePPT

private theorem computableInPolyTime_scalarCoset_gs :
    ComputableInPolyTime
      (fun p : GadgetCosetInput × ℕ => gramSchmidtCoeffsViaSolve
        (scalarBasisGramTable p.1.modulus p.1.width)
        (scalarCosetCenterRHS p.1.modulus p.1.width p.2))
      (encProd GadgetCosetInput.enc encNat) GramSchmidtData.enc := by
  have hG : ComputableInPolyTime
      (fun p : GadgetCosetInput × ℕ => scalarBasisGramTable p.1.modulus p.1.width)
      (encProd GadgetCosetInput.enc encNat) RatTable.enc := by
    polytime [scalarBasisGramTable, RowTable.tabulate]
  have hH : ComputableInPolyTime
      (fun p : GadgetCosetInput × ℕ => scalarCosetCenterRHS p.1.modulus p.1.width p.2)
      (encProd GadgetCosetInput.enc encNat) encRatList := by
    polytime [scalarCosetCenterRHS]
  exact computableInPolyTime_gramSchmidtCoeffsViaSolve.comp (hG.prod hH)

section GadgetCosetPPTAssemble
attribute [local irreducible] encProd encList scalarCosetCombine gramSchmidtCoeffsViaSolve
  scalarBasisGramTable scalarCosetCenterRHS

private theorem isPPTOn_pptSampleScalarCoset_aux :
    IsPPTOn (encProd GadgetCosetInput.enc encNat) encIntList
      (fun p => pptSampleScalarCoset p.1.modulus p.1.width p.2 p.1.sSq
        p.1.tail p.1.prec p.1.maxTrials) := by
  have hfst := ComputableInPolyTime.fst GadgetCosetInput.enc encNat
  have hinp : ComputableInPolyTime
      (fun p : GadgetCosetInput × ℕ => SampleDCoordsInput.mk
        (gramSchmidtCoeffsViaSolve (scalarBasisGramTable p.1.modulus p.1.width)
          (scalarCosetCenterRHS p.1.modulus p.1.width p.2))
        p.1.sSq p.1.tail p.1.prec p.1.maxTrials)
      (encProd GadgetCosetInput.enc encNat) SampleDCoordsInput.enc :=
    SampleDCoordsInput.enc_mk_polyTime computableInPolyTime_scalarCoset_gs
      (GadgetCosetInput.enc_sSq_polyTime hfst)
      (GadgetCosetInput.enc_tail_polyTime hfst)
      (GadgetCosetInput.enc_prec_polyTime hfst)
      (GadgetCosetInput.enc_maxTrials_polyTime hfst)
  have hs := isPPTOn_pptSampleDCoords.preprocess hinp
  exact (hs.map_with (f := fun p a => scalarCosetCombine p.1.modulus p.1.width p.2 a)
    computableInPolyTime_scalarCosetCombine).congr fun p => by
    simp only [pptSampleScalarCoset, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, Function.comp_def]

/-- Unconditional uniform strict-PPT certificate for `pptSampleGadgetCoset`. -/
@[program_certificate]
theorem isPPTOn_pptSampleGadgetCoset :
    IsPPTOn GadgetCosetInput.enc encIntList pptSampleGadgetCoset := by
  have hall := IsPPTOn.mapMWith (list := fun inp : GadgetCosetInput => inp.syndrome)
    (program := fun inp u => pptSampleScalarCoset inp.modulus inp.width u inp.sSq
      inp.tail inp.prec inp.maxTrials)
    isPPTOn_pptSampleScalarCoset_aux
    (GadgetCosetInput.enc_syndrome_polyTime ComputableInPolyTime.id')
  exact (hall.map (f := List.flatten) (ComputableInPolyTime.flatten encIntBin)).congr fun inp => by
    simp only [pptSampleGadgetCoset, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, Function.comp_def]

end GadgetCosetPPTAssemble

end GadgetCosetPPT

noncomputable instance instDiscreteTopologyScalarBasisModSpan (q w : ℕ) :
    DiscreteTopology (Submodule.span ℤ (Set.range (scalarBasisModCols q w))) := by
  let b := (EuclideanSpace.basisFun (Fin w) ℝ).toBasis
  refine DiscreteTopology.of_subset (ZLattice.discreteTopology_span_int b.linearIndependent)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  have h : scalarBasisModCols q w j = ∑ i : Fin w, scalarBasisMod q w i j • b i := by
    ext i
    simp [scalarBasisModCols, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Exact spherical discrete Gaussian on the scalar gadget coset `Λ_q^u(gᵀ)`. -/
noncomputable def scalarCosetGaussian (q w : ℕ) (s : ℝ) (hs : 0 < s) (u : ZMod q) :
    PMF (Fin w → ℤ) :=
  let t := scalarDecompMod q w u
  (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range (scalarBasisModCols q w)))
      s hs (-gpvIntToEuclid t)).map fun v => fun i => t i + ⌊v.val i⌋

/-- Exact spherical discrete Gaussian on the block-diagonal gadget coset `Λ_q^u(G)`. -/
noncomputable def gadgetCosetGaussian {n : ℕ} (q w : ℕ) (s : ℝ) (hs : 0 < s)
    (u : Fin n → ZMod q) : PMF (Fin n × Fin w → ℤ) :=
  (PMF.piFin fun i : Fin n => scalarCosetGaussian q w s hs (u i)).map fun f p => f p.1 p.2

/-- Pointwise probability mass of `scalarCosetGaussian`: on the coset `gadgetVectorMod q w ⬝ᵥ z = u`
it equals `ρ_s(z) / ρ_s(Λ_q^⊥(gᵀ) - t)`, and `0` off the coset. -/
theorem scalarCosetGaussian_apply {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (s : ℝ) (hs : 0 < s) (u : ZMod q) (z : Fin w → ℤ) :
    scalarCosetGaussian q w s hs u z =
      if gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ z) = u then
        (Real.toNNReal (gaussianWeight s (gpvIntToEuclid z) /
          ZLattice.gaussianMass (Submodule.span ℤ (Set.range (scalarBasisModCols q w))) s
            (-gpvIntToEuclid (scalarDecompMod q w u))) : ℝ≥0)
      else 0 := by
  classical
  let L := Submodule.span ℤ (Set.range (scalarBasisModCols q w))
  let t := scalarDecompMod q w u
  have hmul_eq (c : Fin w → ℤ) :
      gpvIntToEuclid (scalarBasisMod q w *ᵥ c) = ∑ j : Fin w, c j • scalarBasisModCols q w j := by
    ext i
    simp only [gpvIntToEuclid, _root_.Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, zsmul_eq_mul, scalarBasisModCols, Int.cast_sum,
      Int.cast_mul, mul_comm]
  have hmem_iff (v : L) : ∃ c : Fin w → ℤ, v.val = gpvIntToEuclid (scalarBasisMod q w *ᵥ c) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp v.property
    exact ⟨c, hc.symm.trans (hmul_eq c).symm⟩
  split_ifs with hcos
  · have hdiff : gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ (z - t)) = 0 := by
      rw [show (Int.cast ∘ (z - t) : Fin w → ZMod q) = (Int.cast ∘ z) - (Int.cast ∘ t) from
        funext fun _ => by simp, dotProduct_sub, hcos,
        gadgetVectorMod_dotProduct_scalarDecompMod hq hqw u, sub_self]
    obtain ⟨c, hc⟩ := scalarBasisMod_generates hqw hdiff
    have hv0_mem : gpvIntToEuclid (z - t) ∈ L := by
      rw [← hc, hmul_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    let v₀ : L := ⟨gpvIntToEuclid (z - t), hv0_mem⟩
    rw [scalarCosetGaussian, PMF.map_apply, tsum_eq_single v₀]
    · have hfn : (fun i : Fin w => t i + ⌊v₀.val i⌋) = z := funext fun i => by
        simp [v₀, gpvIntToEuclid, Int.floor_intCast]
      rw [ite_eq_left hfn.symm, ZLattice.discreteGaussian_apply,
        show v₀.val - (-gpvIntToEuclid t) = gpvIntToEuclid z by ext i; simp [v₀, gpvIntToEuclid],
        ← ENNReal.ofReal_div_of_pos (ZLattice.gaussianMass_pos L s hs _)]
      rfl
    · intro v hv
      refine ite_eq_right fun hEq => hv (Subtype.ext ?_)
      obtain ⟨c', hc'⟩ := hmem_iff v
      ext i
      have hcoord := congrFun hEq i
      simp only [hc', gpvIntToEuclid, Int.floor_intCast] at hcoord
      simp only [hc', v₀, gpvIntToEuclid, Pi.sub_apply, Int.cast_sub]
      cast_linarith
  · rw [scalarCosetGaussian, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun v => ite_eq_right fun hEq => hcos ?_
    obtain ⟨c, hc⟩ := hmem_iff v
    have hz_eq : z = t + scalarBasisMod q w *ᵥ c := funext fun i => by
      simpa [hc, gpvIntToEuclid, Int.floor_intCast] using congrFun hEq i
    have hcast : (Int.cast ∘ (t + scalarBasisMod q w *ᵥ c) : Fin w → ZMod q) =
        (Int.cast ∘ t) + (scalarBasisMod q w).map Int.cast *ᵥ (Int.cast ∘ c) := funext fun i => by
      simp only [Function.comp_apply, Pi.add_apply, Int.cast_add]
      exact congrArg (fun y => (t i : ZMod q) + y)
        (RingHom.map_mulVec (Int.castRingHom (ZMod q)) (scalarBasisMod q w) c i)
    rw [hz_eq, hcast, dotProduct_add, gadgetVectorMod_dotProduct_scalarDecompMod hq hqw u,
      _root_.Matrix.dotProduct_mulVec,
      show gadgetVectorMod q w ᵥ* (scalarBasisMod q w).map (Int.cast : ℤ → ZMod q) = 0 from
        funext (scalarBasisMod_col_inKernel hqw), zero_dotProduct, add_zero]

/-- Pointwise probability mass of `gadgetCosetGaussian`: product of the `n` scalar block masses. -/
theorem gadgetCosetGaussian_apply {n : ℕ} (q w : ℕ) (s : ℝ) (hs : 0 < s)
    (u : Fin n → ZMod q) (z : Fin n × Fin w → ℤ) :
    gadgetCosetGaussian q w s hs u z =
      ∏ i : Fin n, scalarCosetGaussian q w s hs (u i) (fun j => z (i, j)) := by
  classical
  rw [gadgetCosetGaussian, PMF.map_apply, tsum_eq_single (fun i j => z (i, j))]
  · simp [PMF.piFin_apply]
  · intro f hf
    refine ite_eq_right fun hEq => hf (funext fun i => funext fun j => ?_)
    exact (congrFun hEq (i, j)).symm

/-- Exact scalar coset syndrome correctness: every output `z` in the support of
`pptSampleScalarCoset q w u.val sSq tail prec maxTrials` satisfies `gᵀ · z = u` modulo `q`. -/
theorem mem_support_pptSampleScalarCoset_syndrome {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (u : ZMod q) (sSq : ℚ) (tail prec maxTrials : ℕ) {z : List ℤ}
    (hz : z ∈ (ProbComp.eval (pptSampleScalarCoset q w u.val sSq tail prec maxTrials)).support) :
    z.length = w ∧
      gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ fun i : Fin w => z.getD i.val 0) = u := by
  have : NeZero q := ⟨by omega⟩
  supp_cases hz [pptSampleScalarCoset] with ⟨a, _, rfl⟩
  refine ⟨by simp [scalarCosetCombine], ?_⟩
  have hmod : u.val % q = u.val := Nat.mod_eq_of_lt u.val_lt
  have hvec : (fun i : Fin w => (scalarCosetCombine q w u.val a).getD i.val 0) =
      scalarDecompMod q w u + scalarBasisMod q w *ᵥ (fun j : Fin w => a.getD j.val 0) := by
    funext i
    simp only [scalarCosetCombine, scalarDecompList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, List.sum_map_range,
      Pi.add_apply, _root_.Matrix.mulVec, dotProduct, hmod, scalarDecompMod]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    simp [scalarBasisModEntry, scalarBasisMod]
  rw [hvec]
  have hcast : (Int.cast ∘ (scalarDecompMod q w u +
      scalarBasisMod q w *ᵥ (fun j : Fin w => a.getD j.val 0)) : Fin w → ZMod q) =
      (Int.cast ∘ scalarDecompMod q w u) +
        (scalarBasisMod q w).map Int.cast *ᵥ (Int.cast ∘ fun j : Fin w => a.getD j.val 0) := by
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Int.cast_add]
    exact congrArg (fun y => (scalarDecompMod q w u i : ZMod q) + y)
      (RingHom.map_mulVec (Int.castRingHom (ZMod q)) (scalarBasisMod q w)
        (fun j => a.getD j.val 0) i)
  rw [hcast, dotProduct_add, gadgetVectorMod_dotProduct_scalarDecompMod hq hqw u,
    _root_.Matrix.dotProduct_mulVec]
  have hker : gadgetVectorMod q w ᵥ* (scalarBasisMod q w).map (Int.cast : ℤ → ZMod q) = 0 :=
    funext (scalarBasisMod_col_inKernel hqw)
  rw [hker, zero_dotProduct, add_zero]

/-- Block-level support decomposition of `pptSampleGadgetCoset`: every supported output `z` is the
flattening of `n` length-`w` blocks drawn from `pptSampleScalarCoset`. -/
theorem mem_support_pptSampleGadgetCoset_blocks {n q w : ℕ}
    (u : Fin n → ZMod q) (sSq : ℚ) (tail prec maxTrials : ℕ) {z : List ℤ}
    (hz : z ∈ (ProbComp.eval (pptSampleGadgetCoset
      ⟨q, w, List.ofFn fun i => (u i).val, sSq, tail, prec, maxTrials⟩)).support) :
    ∃ blocks : List (List ℤ), z = blocks.flatten ∧ blocks.length = n ∧
      (∀ i : Fin n, blocks.getD i.val [] ∈
        (ProbComp.eval (pptSampleScalarCoset q w (u i).val sSq tail prec maxTrials)).support) ∧
      (∀ b ∈ blocks, b.length = w) := by
  supp_cases hz [pptSampleGadgetCoset] with ⟨blocks, hblocks, rfl⟩
  have hfor := (ProbComp.mem_support_mapM_iff _ _ _).mp hblocks
  have hblen : blocks.length = n := by simpa using hfor.length_eq.symm
  have hall (i : Fin n) : blocks.getD i.val [] ∈
      (ProbComp.eval (pptSampleScalarCoset q w (u i).val sSq tail prec maxTrials)).support := by
    have hi : i.val < blocks.length := hblen.symm ▸ i.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hget := (List.forall₂_iff_get.mp hfor).2 i.val (by simp) hi
    simpa [List.get_eq_getElem] using hget
  have hlens : ∀ b ∈ blocks, b.length = w := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hsup := hall ⟨i, hblen ▸ hi⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hsup
    supp_cases hsup [pptSampleScalarCoset] with ⟨_, _, hEq⟩
    simp [hEq, scalarCosetCombine]
  exact ⟨blocks, rfl, hblen, hall, hlens⟩

/-- Exact gadget coset syndrome correctness for `pptSampleGadgetCoset`: every supported output `z`
has length `n * w` and satisfies `gadgetMatrixMod q w *ᵥ z = u` modulo `q`. -/
theorem mem_support_pptSampleGadgetCoset_syndrome {n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (u : Fin n → ZMod q) (sSq : ℚ) (tail prec maxTrials : ℕ) {z : List ℤ}
    (hz : z ∈ (ProbComp.eval (pptSampleGadgetCoset
      ⟨q, w, List.ofFn fun i => (u i).val, sSq, tail, prec, maxTrials⟩)).support) :
    z.length = n * w ∧
      gadgetMatrixMod q w *ᵥ (Int.cast ∘ fun p : Fin n × Fin w =>
        z.getD (p.1.val * w + p.2.val) 0) = u := by
  obtain ⟨blocks, rfl, hblen, hall, hlens⟩ :=
    mem_support_pptSampleGadgetCoset_blocks u sSq tail prec maxTrials hz
  have hflat_len : blocks.flatten.length = n * w := by
    rw [List.length_flatten, List.map_eq_replicate_iff.mpr fun x hx => hlens x hx]
    simp [hblen]
  refine ⟨hflat_len, funext fun i => ?_⟩
  have hi_syn := (mem_support_pptSampleScalarCoset_syndrome hq hqw (u i) sSq tail prec maxTrials
    (hall i)).2
  simp only [_root_.Matrix.mulVec, dotProduct, gadgetMatrixMod_apply, Function.comp_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun r _ hri => Finset.sum_eq_zero fun _ _ => by simp [hri.symm])
    (fun hm => (hm (Finset.mem_univ i)).elim)]
  simp only [↓reduceIte]
  have hget (j : Fin w) : blocks.flatten.getD (i.val * w + j.val) 0 =
      (blocks.getD i.val []).getD j.val 0 :=
    Cslib.ForMathlib.List.flatten_getD_of_length_eq blocks w hlens i.val j.val j.isLt 0
  simp_rw [hget]
  simpa only [dotProduct, gadgetVectorMod_apply, Function.comp_apply] using hi_syn

private theorem scalarCoset_gs_spec {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w) (u : ZMod q) :
    let B := scalarBasisModCols q w
    let t := scalarDecompMod q w u
    let gs := gramSchmidtCoeffsViaSolve (scalarBasisGramTable q w) (scalarCosetCenterRHS q w u.val)
    gs.dim = w ∧
    (∀ k : Fin w, (gs.sqNorms.getD k.val 0 : ℝ) = ‖gramSchmidt ℝ B k‖ ^ 2) ∧
    (∀ k j : Fin w, (gs.mu.entry k.val j.val : ℝ) =
      ⟪gramSchmidt ℝ B k, B j⟫ / ‖gramSchmidt ℝ B k‖ ^ 2) ∧
    (∀ k : Fin w, (gs.initCenter.getD k.val 0 : ℝ) =
      ⟪gramSchmidt ℝ B k, -gpvIntToEuclid t⟫ / ‖gramSchmidt ℝ B k‖ ^ 2) := by
  have : NeZero q := ⟨by omega⟩
  have hmod : u.val % q = u.val := Nat.mod_eq_of_lt u.val_lt
  refine gramSchmidtCoeffsViaSolve_spec (scalarBasisModCols q w)
    (linearIndependent_scalarBasisModCols hq hqw) (-gpvIntToEuclid (scalarDecompMod q w u))
    (scalarBasisGramTable q w) rfl (scalarCosetCenterRHS q w u.val) (fun i j => ?_) (fun i => ?_)
  · simp only [scalarBasisGramTable, RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
      List.sum_map_range]
    push_cast
    simp only [PiLp.inner_apply, scalarBasisModCols, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [scalarBasisModEntry, scalarBasisMod, mul_comm]
  · simp only [scalarCosetCenterRHS, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, List.sum_map_range]
    push_cast
    simp only [inner_neg_right, PiLp.inner_apply, scalarBasisModCols, gpvIntToEuclid,
      RCLike.inner_apply, conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [scalarDecompList, List.getElem?_map, List.getElem?_range r.isLt, Option.map_some,
      Option.getD_some, hmod, scalarDecompMod, scalarBasisModEntry, scalarBasisMod, mul_comm]

/-- Statistical closeness (`CloseTo`) of single-block `pptSampleScalarCoset` to
`scalarCosetGaussian q w s hs u`. -/
theorem closeTo_pptSampleScalarCoset {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (u : ZMod q) (sSq : ℚ) (s : ℝ) (hs : 0 < s) (hs_eq : (sSq : ℝ) = s ^ 2)
    (tail prec maxTrials : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hs1 : Real.sqrt 5 ≤ s)
    (hη : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) :
    CloseTo
      ((ProbComp.eval (pptSampleScalarCoset q w u.val sSq tail prec maxTrials)).map
        fun l i => l.getD i.val 0)
      (scalarCosetGaussian q w s hs u)
      (Real.toNNReal ((w : ℝ) * sampleDOneDimErr tail prec maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ w))) := by
  have : NeZero q := ⟨by omega⟩
  let B := scalarBasisModCols q w
  have hB := linearIndependent_scalarBasisModCols hq hqw
  let t := scalarDecompMod q w u
  have hmod : u.val % q = u.val := Nat.mod_eq_of_lt u.val_lt
  have hgs := scalarCoset_gs_spec hq hqw u
  have hgs_le (k : Fin w) : ‖gramSchmidt ℝ B k‖ ≤ Real.sqrt 5 :=
    norm_gramSchmidt_scalarBasisMod_le q w k
  have hgs_pos (k : Fin w) : 0 < ‖gramSchmidt ℝ B k‖ :=
    norm_pos_iff.mpr (gramSchmidt_ne_zero k hB)
  have hs1' (k : Fin w) : 1 ≤ s / ‖gramSchmidt ℝ B k‖ :=
    (one_le_div (hgs_pos k)).mpr ((hgs_le k).trans hs1)
  have hη' (k : Fin w) : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ B k‖ := by
    rw [le_div_iff₀ (hgs_pos k)]
    have hη0 := ZLattice.smoothingParameter_nonneg ZLattice.intLatticeReal ε
    calc _ ≤ ZLattice.smoothingParameter ZLattice.intLatticeReal ε * Real.sqrt 5 :=
          mul_le_mul_of_nonneg_left (hgs_le k) hη0
      _ = Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε := mul_comm _ _
      _ ≤ s := hη
  have hcore := closeTo_pptSampleDCoords_discreteGaussian B hB s hs (-gpvIntToEuclid t)
    ⟨gramSchmidtCoeffsViaSolve (scalarBasisGramTable q w) (scalarCosetCenterRHS q w u.val),
      sSq, tail, prec, maxTrials⟩
    hgs.1 hs_eq hgs.2.1 hgs.2.2.1 hgs.2.2.2 hε0 hε_half hs1' hη' hprec
  have hpost :
      ((ProbComp.eval (pptSampleScalarCoset q w u.val sSq tail prec maxTrials)).map
        fun l i => l.getD i.val 0) =
      ((ProbComp.eval (pptSampleDCoords
        ⟨gramSchmidtCoeffsViaSolve (scalarBasisGramTable q w) (scalarCosetCenterRHS q w u.val),
          sSq, tail, prec, maxTrials⟩)).map fun l =>
        (⟨∑ j : Fin w, l.getD j.val 0 • B j,
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :
          Submodule.span ℤ (Set.range B))).map (fun v i => t i + ⌊v.val i⌋) := by
    simp only [pptSampleScalarCoset, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, PMF.map_comp]
    rw [PMF.map]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    simp only [Function.comp_apply]
    refine congrArg PMF.pure (funext fun i => ?_)
    simp only [scalarCosetCombine, scalarDecompList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, List.sum_map_range, hmod, t,
      scalarDecompMod, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, zsmul_eq_mul, B,
      scalarBasisModCols]
    congr 1
    have hint : (∑ j : Fin w, ((a[j.val]?.getD 0 : ℤ) : ℝ) * (scalarBasisMod q w i j : ℝ)) =
        (((∑ j : Fin w, scalarBasisModEntry q w i.val j.val * a[j.val]?.getD 0 : ℤ) : ℝ)) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [scalarBasisModEntry, scalarBasisMod, mul_comm]
    rw [hint, Int.floor_intCast]
  rw [hpost]
  exact hcore.map _

private theorem closeTo_mapM_scalarCoset_piFin {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (sSq : ℚ) (s : ℝ) (hs : 0 < s) (hs_eq : (sSq : ℝ) = s ^ 2)
    (tail prec maxTrials : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hs1 : Real.sqrt 5 ≤ s)
    (hη : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) :
    ∀ (k : ℕ) (v : Fin k → ZMod q),
      CloseTo
        ((ProbComp.eval ((List.ofFn fun i => (v i).val).mapM fun ui =>
            pptSampleScalarCoset q w ui sSq tail prec maxTrials)).map
          fun bs i j => (bs.getD i.val []).getD j.val 0)
        (PMF.piFin fun i : Fin k => scalarCosetGaussian q w s hs (v i))
        (ENNReal.ofReal ((k : ℝ) * ((w : ℝ) * sampleDOneDimErr tail prec maxTrials ε +
          (1 - ((1 - ε) / (1 + ε)) ^ w)))) := by
  set errB := (w : ℝ) * sampleDOneDimErr tail prec maxTrials ε + (1 - ((1 - ε) / (1 + ε)) ^ w)
  have herrB_nn : 0 ≤ errB := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _)
      (sampleDOneDimErr_nonneg tail prec maxTrials hε0.le (by linarith)))
    (sub_nonneg.mpr (pow_le_one₀ (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))))
  intro k
  induction k with
  | zero =>
    intro v
    simp only [List.ofFn_zero, List.mapM_nil, ProbComp.eval_pure, PMF.pure_map, Nat.cast_zero,
      zero_mul, ENNReal.ofReal_zero, PMF.piFin]
    rw [show (fun (i : Fin 0) (j : Fin w) => (([] : List (List ℤ)).getD i.val []).getD j.val 0) =
        (fun i => i.elim0) from funext fun i => i.elim0]
    exact CloseTo.refl _
  | succ k ih =>
    intro v
    have hhead := closeTo_pptSampleScalarCoset hq hqw (v 0) sSq s hs hs_eq tail prec
      maxTrials hε0 hε_half hs1 hη hprec
    have hbind := CloseTo.bind hhead
      (fun x _ => (ih fun i => v i.succ).map (Fin.cons (α := fun _ => Fin w → ℤ) x))
    have hLHS :
        ((ProbComp.eval ((List.ofFn fun i : Fin (k + 1) => (v i).val).mapM fun ui =>
            pptSampleScalarCoset q w ui sSq tail prec maxTrials)).map
          fun bs (i : Fin (k + 1)) (j : Fin w) => (bs.getD i.val []).getD j.val 0) =
        ((ProbComp.eval (pptSampleScalarCoset q w (v 0).val sSq tail prec maxTrials)).map
            fun l j => l.getD j.val 0).bind fun x =>
          (((ProbComp.eval ((List.ofFn fun i : Fin k => (v i.succ).val).mapM fun ui =>
              pptSampleScalarCoset q w ui sSq tail prec maxTrials)).map
            fun bs (i : Fin k) (j : Fin w) => (bs.getD i.val []).getD j.val 0)).map
            (Fin.cons x) := by
      simp only [List.ofFn_succ, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp]
      refine congrArg (PMF.bind _) (funext fun b0 => ?_)
      dsimp only [Function.comp_apply]
      rw [PMF.map]
      refine congrArg (PMF.bind _) (funext fun bs => ?_)
      simp only [Function.comp_apply]
      exact congrArg PMF.pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [hLHS, PMF.piFin]
    refine hbind.mono ?_
    change ENNReal.ofReal errB + ENNReal.ofReal ((k : ℝ) * errB) ≤ _
    rw [← ENNReal.ofReal_add herrB_nn (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by cast_linarith)

/-- Statistical closeness (`CloseTo`) of full-vector `pptSampleGadgetCoset` to
`gadgetCosetGaussian q w s hs u`. -/
theorem closeTo_pptSampleGadgetCoset {n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (u : Fin n → ZMod q) (sSq : ℚ) (s : ℝ) (hs : 0 < s) (hs_eq : (sSq : ℝ) = s ^ 2)
    (tail prec maxTrials : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hs1 : Real.sqrt 5 ≤ s)
    (hη : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) :
    CloseTo
      ((ProbComp.eval (pptSampleGadgetCoset
        ⟨q, w, List.ofFn fun i => (u i).val, sSq, tail, prec, maxTrials⟩)).map
        fun l (p : Fin n × Fin w) => l.getD (p.1.val * w + p.2.val) 0)
      (gadgetCosetGaussian q w s hs u)
      (Real.toNNReal ((n : ℝ) * ((w : ℝ) * sampleDOneDimErr tail prec maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ w)))) := by
  have hcomp :
      ((ProbComp.eval (pptSampleGadgetCoset
        ⟨q, w, List.ofFn fun i => (u i).val, sSq, tail, prec, maxTrials⟩)).map
        fun l (p : Fin n × Fin w) => l.getD (p.1.val * w + p.2.val) 0) =
      (((ProbComp.eval ((List.ofFn fun i => (u i).val).mapM fun ui =>
          pptSampleScalarCoset q w ui sSq tail prec maxTrials)).map
        fun bs (i : Fin n) (j : Fin w) => (bs.getD i.val []).getD j.val 0)).map
          fun f p => f p.1 p.2 := by
    simp only [pptSampleGadgetCoset, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, PMF.map_comp]
    rw [PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun blocks hblocks => ?_
    simp only [Function.comp_apply]
    congr 1
    have hfor := (ProbComp.mem_support_mapM_iff _ _ _).mp hblocks
    have hblen : blocks.length = n := by simpa using hfor.length_eq.symm
    have hlens : ∀ b ∈ blocks, b.length = w := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have hi' : i < n := hblen ▸ hi
      have hget := (List.forall₂_iff_get.mp hfor).2 i (by simp [hi']) hi
      have hsup : blocks[i] ∈ (ProbComp.eval
          (pptSampleScalarCoset q w (u ⟨i, hi'⟩).val sSq tail prec maxTrials)).support := by
        simpa [List.get_eq_getElem] using hget
      supp_cases hsup [pptSampleScalarCoset] with ⟨_, _, hEq⟩
      simp [hEq, scalarCosetCombine]
    funext ⟨i, j⟩
    exact Cslib.ForMathlib.List.flatten_getD_of_length_eq blocks w hlens i.val j.val j.isLt 0
  rw [hcomp]
  exact (closeTo_mapM_scalarCoset_piFin hq hqw sSq s hs hs_eq tail prec maxTrials hε0
    hε_half hs1 hη hprec n u).map _

/-- Unconditional Euclidean norm bound on every supported output of `pptSampleScalarCoset`:
`‖z‖ <= √w * (tail * s + 3 * √5)`. -/
theorem mem_support_pptSampleScalarCoset_norm_le {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (u : ZMod q) (sSq : ℚ) (s : ℝ) (hs : 0 < s) (hs_eq : (sSq : ℝ) = s ^ 2)
    (tail prec maxTrials : ℕ) {z : List ℤ}
    (hz : z ∈ (ProbComp.eval (pptSampleScalarCoset q w u.val sSq tail prec maxTrials)).support) :
    ‖gpvIntToEuclid fun i : Fin w => z.getD i.val 0‖ ≤
      Real.sqrt w * ((tail : ℝ) * s + 3 * Real.sqrt 5) := by
  have : NeZero q := ⟨by omega⟩
  supp_cases hz [pptSampleScalarCoset] with ⟨a, ha, rfl⟩
  let B := scalarBasisModCols q w
  have hB := linearIndependent_scalarBasisModCols hq hqw
  let t := scalarDecompMod q w u
  have hmod : u.val % q = u.val := Nat.mod_eq_of_lt u.val_lt
  have hgs := scalarCoset_gs_spec hq hqw u
  have hspan_top : Submodule.span ℝ (Set.range B) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hB).trans (by simp))
  have hsq := mem_support_pptSampleDCoords_norm_sq_le B hB s hs (-gpvIntToEuclid t)
    (hspan_top.symm ▸ Submodule.mem_top) _ hgs.1 hs_eq hgs.2.1 hgs.2.2.1 hgs.2.2.2 ha
  have hvec : gpvIntToEuclid (fun i : Fin w => (scalarCosetCombine q w u.val a).getD i.val 0) =
      (∑ j : Fin w, a.getD j.val 0 • B j) - (-gpvIntToEuclid t) := by
    ext i
    simp only [gpvIntToEuclid, sub_neg_eq_add, PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, zsmul_eq_mul, B, scalarBasisModCols, scalarCosetCombine, scalarDecompList,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
      Option.getD_some, List.sum_map_range, hmod, t, scalarDecompMod]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [scalarBasisModEntry, scalarBasisMod, mul_comm]
  rw [hvec]
  have hle : ‖(∑ j : Fin w, a.getD j.val 0 • B j) - -gpvIntToEuclid t‖ ^ 2 ≤
      (Real.sqrt w * ((tail : ℝ) * s + 3 * Real.sqrt 5)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg w)]
    refine hsq.trans ?_
    calc ∑ k : Fin w, ((tail : ℝ) * s + 3 * ‖gramSchmidt ℝ B k‖) ^ 2
        ≤ ∑ _k : Fin w, ((tail : ℝ) * s + 3 * Real.sqrt 5) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity)
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (norm_gramSchmidt_scalarBasisMod_le q w k) (by norm_num))) 2
      _ = (w : ℝ) * ((tail : ℝ) * s + 3 * Real.sqrt 5) ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

/-- Unconditional Euclidean norm bound on 100% of `pptSampleGadgetCoset` support. -/
theorem mem_support_pptSampleGadgetCoset_norm_le {n q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (u : Fin n → ZMod q) (sGSq : ℚ) (sG : ℝ) (hsG : 0 < sG)
    (hsG_eq : (sGSq : ℝ) = sG ^ 2) (tail prec maxTrials : ℕ) {z : List ℤ}
    (hz : z ∈ (ProbComp.eval (pptSampleGadgetCoset
      ⟨q, w, List.ofFn fun i => (u i).val, sGSq, tail, prec, maxTrials⟩)).support) :
    ‖gpvIntToEuclid fun k : Fin (n * w) => z.getD k.val 0‖ ≤
      Real.sqrt (n * w : ℕ) * ((tail : ℝ) * sG + 3 * Real.sqrt 5) := by
  obtain ⟨blocks, rfl, _, hall, hlens⟩ :=
    mem_support_pptSampleGadgetCoset_blocks u sGSq tail prec maxTrials hz
  have hsq : ‖gpvIntToEuclid fun k : Fin (n * w) => blocks.flatten.getD k.val 0‖ ^ 2 ≤
      (Real.sqrt (n * w : ℕ) * ((tail : ℝ) * sG + 3 * Real.sqrt 5)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hblock_sq (i : Fin n) :
        (∑ j : Fin w, ‖gpvIntToEuclid (fun k : Fin (n * w) => blocks.flatten.getD k.val 0)
            (finProdFinEquiv (i, j))‖ ^ 2) ≤
          (w : ℝ) * ((tail : ℝ) * sG + 3 * Real.sqrt 5) ^ 2 := by
      have hnorm := mem_support_pptSampleScalarCoset_norm_le hq hqw (u i) sGSq sG hsG hsG_eq
        tail prec maxTrials (hall i)
      have hsq' := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq] at hsq'
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hsq'
      have hflat := Cslib.ForMathlib.List.flatten_getD_of_length_eq blocks w hlens i.val j.val
        j.isLt 0
      simp only [gpvIntToEuclid, finProdFinEquiv, Equiv.coe_fn_mk]
      rw [add_comm, mul_comm, hflat]
    calc ∑ i : Fin n, ∑ j : Fin w,
            ‖gpvIntToEuclid (fun k : Fin (n * w) => blocks.flatten.getD k.val 0)
              (finProdFinEquiv (i, j))‖ ^ 2
        ≤ ∑ _i : Fin n, (w : ℝ) * ((tail : ℝ) * sG + 3 * Real.sqrt 5) ^ 2 :=
          Finset.sum_le_sum fun i _ => hblock_sq i
      _ = ((n * w : ℕ) : ℝ) * ((tail : ℝ) * sG + 3 * Real.sqrt 5) ^ 2 := by
          simp [Nat.cast_mul, mul_assoc]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end GadgetCosetSampler

/-! ### 2. MP12 perturbation covariance and `pptSamplePerturbation` -/

section PerturbationSampler

/-- Lift matrix `T_R = [R; I]` of size `(mbar + k) × k` over a commutative ring `K`. -/
@[expose] def perturbationLiftMatrix {mbar k : ℕ} {K : Type*} [CommRing K]
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ) : _root_.Matrix (Fin (mbar + k)) (Fin k) K :=
  fun i c =>
    match finSumFinEquiv.symm i with
    | Sum.inl r => (R r c : K)
    | Sum.inr c' => if c' = c then 1 else 0

/-- The MP12 perturbation covariance matrix `Σ_p = sSq * I_m - sGSq * T_R * T_Rᵀ`
([MicciancioPeikert2012], customarily Section 5.4) over a commutative ring `K`. -/
@[expose] def perturbationCov {mbar k : ℕ} {K : Type*} [CommRing K]
    (sSq sGSq : K) (R : _root_.Matrix (Fin mbar) (Fin k) ℤ) :
    _root_.Matrix (Fin (mbar + k)) (Fin (mbar + k)) K :=
  sSq • (1 : _root_.Matrix (Fin (mbar + k)) (Fin (mbar + k)) K) -
    sGSq • (perturbationLiftMatrix R * (perturbationLiftMatrix R)ᵀ)

private theorem norm_sq_transpose_lift_le {mbar k : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ) (x : Fin (mbar + k) → ℝ) :
    ((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ x) ⬝ᵥ
        ((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ x) ≤
      (1 + trapdoorSpectralNorm R ^ 2) * (x ⬝ᵥ x) := by
  let x₁ : EuclideanSpace ℝ (Fin mbar) := WithLp.toLp 2 fun r => x (finSumFinEquiv (Sum.inl r))
  let x₂ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun c => x (finSumFinEquiv (Sum.inr c))
  have hx_sum : x ⬝ᵥ x = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, dotProduct,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
      simp [x₁, x₂, Real.norm_eq_abs, sq]
  let y : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 ((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ x)
  have hy_norm : ((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ x) ⬝ᵥ
      ((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ x) = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [y, Real.norm_eq_abs, sq]
  have hinner : ⟪y, y⟫ = ⟪x₁, intMatrixCLM R y⟫ + ⟪x₂, y⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    have hTy (c : Fin k) : y c = (∑ r : Fin mbar, (R r c : ℝ) * x₁ r) + x₂ c := by
      change (∑ i : Fin (mbar + k), perturbationLiftMatrix (K := ℝ) R i c * x i) = _
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp [perturbationLiftMatrix, x₁]
      · rw [Finset.sum_eq_single c (fun c' _ hne => by simp [perturbationLiftMatrix, hne])
          (fun hm => (hm (Finset.mem_univ c)).elim)]
        simp [perturbationLiftMatrix, x₂]
    simp only [RCLike.inner_apply, conj_trivial, intMatrixCLM_apply, _root_.Matrix.mulVec,
      dotProduct, _root_.Matrix.map_apply]
    calc ∑ c : Fin k, y c * y c
        = ∑ c : Fin k, ((∑ r : Fin mbar, (R r c : ℝ) * x₁ r) * y c + x₂ c * y c) :=
          Finset.sum_congr rfl fun c _ => by rw [hTy c, add_mul]
      _ = (∑ c : Fin k, ∑ r : Fin mbar, (R r c : ℝ) * x₁ r * y c) + ∑ c : Fin k, x₂ c * y c := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
      _ = (∑ r : Fin mbar, (∑ c : Fin k, (R r c : ℝ) * y c) * x₁ r) +
            ∑ c : Fin k, y c * x₂ c := by
          rw [Finset.sum_comm]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => by ring
          · exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hcs1 : ⟪x₁, intMatrixCLM R y⟫ ≤ ‖x₁‖ * (trapdoorSpectralNorm R * ‖y‖) :=
    (real_inner_le_norm x₁ _).trans
      (mul_le_mul_of_nonneg_left (norm_intMatrixCLM_le R y) (norm_nonneg _))
  have hcs2 : ⟪x₂, y⟫ ≤ ‖x₂‖ * ‖y‖ := real_inner_le_norm x₂ y
  have hy_le : ‖y‖ ^ 2 ≤ (‖x₁‖ * trapdoorSpectralNorm R + ‖x₂‖) * ‖y‖ := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    linarith
  have hy_lin : ‖y‖ ≤ ‖x₁‖ * trapdoorSpectralNorm R + ‖x₂‖ := by
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]
      exact add_nonneg (mul_nonneg (norm_nonneg _) (trapdoorSpectralNorm_nonneg R)) (norm_nonneg _)
    · exact le_of_mul_le_mul_right (by simpa [sq] using hy_le)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0))
  rw [hy_norm, hx_sum]
  calc ‖y‖ ^ 2 ≤ (‖x₁‖ * trapdoorSpectralNorm R + ‖x₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_lin 2
    _ ≤ (1 + trapdoorSpectralNorm R ^ 2) * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x₁‖ - ‖x₂‖ * trapdoorSpectralNorm R)]

private theorem dotProduct_perturbationCov_eq {mbar k : ℕ} (sSq sGSq : ℝ)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ) (x : Fin (mbar + k) → ℝ) :
    x ⬝ᵥ (perturbationCov sSq sGSq R *ᵥ x) =
      sSq * (x ⬝ᵥ x) -
        sGSq * (((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ x) ⬝ᵥ
          ((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ x)) := by
  simp only [perturbationCov, _root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec,
    _root_.Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    ← _root_.Matrix.mulVec_mulVec]
  rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose]

private theorem dotProduct_perturbationCov_ge {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 ≤ sGSq)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ) (x : Fin (mbar + k) → ℝ) :
    (sSq - sGSq * (1 + trapdoorSpectralNorm R ^ 2)) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (perturbationCov sSq sGSq R *ᵥ x) := by
  rw [dotProduct_perturbationCov_eq]
  have hT := norm_sq_transpose_lift_le R x
  nlinarith

/-- `perturbationCov sSq sGSq R` is symmetric positive definite over `ℝ` whenever
`0 <= sGSq` and `sGSq * (1 + s₁(R)²) < sSq`. -/
theorem posDef_perturbationCov {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 ≤ sGSq)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sGSq * (1 + trapdoorSpectralNorm R ^ 2) < sSq) :
    (perturbationCov sSq sGSq R).PosDef := by
  rw [_root_.Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · unfold perturbationCov _root_.Matrix.IsHermitian
    simp [_root_.Matrix.conjTranspose_eq_transpose_of_trivial]
  · have hpos : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hle := dotProduct_perturbationCov_ge (sSq := sSq) hsGSq R x
    rw [star_trivial]
    nlinarith

/-- Build `perturbationCov sSq sGSq R` as an `(mbar + k) × (mbar + k)` `RatTable`. -/
@[expose] def perturbationCovTable (sSq sGSq : ℚ) (R : IntTable) : RatTable :=
  let mbar := R.numRows
  let k := R.numCols
  let m := mbar + k
  RowTable.tabulate m m fun i j =>
    let diag : ℚ := if i = j then sSq else 0
    let gram : ℚ :=
      if i < mbar then
        if j < mbar then
          (((List.range k).map fun c => R.entry i c * R.entry j c).sum : ℚ)
        else (R.entry i (j - mbar) : ℚ)
      else if j < mbar then (R.entry j (i - mbar) : ℚ)
      else if i = j then 1 else 0
    diag - sGSq * gram

/-- Input specification for the certified strict-PPT MP12 perturbation sampler
`pptSamplePerturbation`. -/
@[ext]
structure PerturbationInput where
  /-- Short trapdoor matrix `R : IntTable` (`mbar × (n * w)`). -/
  trapdoor : IntTable
  /-- Rational squared target width `s² > 0`. -/
  sSq : ℚ
  /-- Rational squared gadget width `s_G² > 0`. -/
  sGSq : ℚ
  /-- Unary tail-cutoff multiplier for `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic precision for `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap for `sampleZ`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace PerturbationInput

/-- Framing encoding of `PerturbationInput`. -/
enc_structure enc : PerturbationInput where
  trapdoor : IntTable.enc, sSq : encRat, sGSq : encRat,
  tail : encUnary, prec : encUnary, maxTrials : encUnary

end PerturbationInput

open scoped PerturbationInput

/-- Certified strict-PPT MP12 perturbation sampler: computes `M = Σ_p⁻¹` via
`ratMatrixInvViaSolve`, extracts exact rational Gram-Schmidt parameters via
`gramSchmidtCoeffsViaSolve M []`, and runs `pptSampleDCoords` at width `1`. -/
@[expose] noncomputable def pptSamplePerturbation (inp : PerturbationInput) : ProbComp (List ℤ) :=
  let cov := perturbationCovTable inp.sSq inp.sGSq inp.trapdoor
  let invCov := ratMatrixInvViaSolve cov
  let gs := gramSchmidtCoeffsViaSolve invCov []
  pptSampleDCoords ⟨gs, 1, inp.tail, inp.prec, inp.maxTrials⟩

section PerturbationPPT
attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc RatTable.enc
  GramSchmidtData.enc SampleDCoordsInput.enc PerturbationInput.enc LinearSystemInput.enc
  LinearSolveResult.enc

@[local fun_prop]
private theorem computableInPolyTime_perturbationCovTable :
    ComputableInPolyTime
      (fun inp : PerturbationInput => perturbationCovTable inp.sSq inp.sGSq inp.trapdoor)
      PerturbationInput.enc RatTable.enc := by
  unfold perturbationCovTable
  polytime [RowTable.tabulate]

/-- Unconditional uniform strict-PPT certificate for `pptSamplePerturbation`. -/
@[program_certificate]
theorem isPPTOn_pptSamplePerturbation :
    IsPPTOn PerturbationInput.enc encIntList pptSamplePerturbation := by
  have hinv : ComputableInPolyTime
      (fun inp : PerturbationInput =>
        ratMatrixInvViaSolve (perturbationCovTable inp.sSq inp.sGSq inp.trapdoor))
      PerturbationInput.enc RatTable.enc :=
    ratMatrixInvViaSolve_computableInPolyTime.comp computableInPolyTime_perturbationCovTable
  have hgs : ComputableInPolyTime
      (fun inp : PerturbationInput =>
        gramSchmidtCoeffsViaSolve
          (ratMatrixInvViaSolve (perturbationCovTable inp.sSq inp.sGSq inp.trapdoor)) [])
      PerturbationInput.enc GramSchmidtData.enc :=
    computableInPolyTime_gramSchmidtCoeffsViaSolve.comp (hinv.prod (ComputableInPolyTime.const []))
  have hinp : ComputableInPolyTime
      (fun inp : PerturbationInput => SampleDCoordsInput.mk
        (gramSchmidtCoeffsViaSolve
          (ratMatrixInvViaSolve (perturbationCovTable inp.sSq inp.sGSq inp.trapdoor)) [])
        1 inp.tail inp.prec inp.maxTrials)
      PerturbationInput.enc SampleDCoordsInput.enc :=
    SampleDCoordsInput.enc_mk_polyTime hgs (ComputableInPolyTime.const 1)
      (by polytime) (by polytime) (by polytime)
  exact (isPPTOn_pptSampleDCoords.preprocess hinp).congr fun _ => rfl

end PerturbationPPT

/-- Exact ellipsoidal discrete Gaussian `D_{ℤ^m, √Σ_p}` on `Fin (mbar + k) → ℤ`, defined as the
integer-coordinate pushforward of `ZLattice.discreteGaussian (MetricVec.intLattice hM) 1 _ 0`. -/
noncomputable def idealPerturbationLaw {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 ≤ sGSq)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sGSq * (1 + trapdoorSpectralNorm R ^ 2) < sSq) : PMF (Fin (mbar + k) → ℤ) :=
  let hM : ((perturbationCov sSq sGSq R)⁻¹).PosDef :=
    (posDef_perturbationCov hsGSq R hgap).inv
  (ZLattice.discreteGaussian (MetricVec.intLattice hM) 1 zero_lt_one 0).map
    fun v i => Int.floor (v.val.val i)

/-- Pointwise probability mass of `idealPerturbationLaw` at any integer vector `p`. -/
theorem idealPerturbationLaw_apply {mbar k : ℕ} {sSq sGSq : ℝ} (hsGSq : 0 ≤ sGSq)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sGSq * (1 + trapdoorSpectralNorm R ^ 2) < sSq) (p : Fin (mbar + k) → ℤ) :
    let hM := (posDef_perturbationCov hsGSq R hgap).inv
    let pv : Fin (mbar + k) → ℝ := fun i => (p i : ℝ)
    idealPerturbationLaw hsGSq R hgap p =
      (Real.toNNReal (Real.exp (-Real.pi * (pv ⬝ᵥ ((perturbationCov sSq sGSq R)⁻¹ *ᵥ pv))) /
        ZLattice.gaussianMass (MetricVec.intLattice hM) 1 0) : ℝ≥0) := by
  classical
  intro hM pv
  let v₀ : MetricVec.intLattice hM := ⟨⟨pv⟩, (MetricVec.mem_intLattice_iff hM _).mpr ⟨p, rfl⟩⟩
  rw [idealPerturbationLaw, PMF.map_apply, tsum_eq_single v₀]
  · have hfn : (fun i => Int.floor (v₀.val.val i)) = p := funext fun i => Int.floor_intCast (p i)
    rw [ite_eq_left hfn.symm, ZLattice.discreteGaussian_apply,
      ← ENNReal.ofReal_div_of_pos (ZLattice.gaussianMass_pos _ 1 zero_lt_one 0)]
    simp [v₀, gaussianWeight, MetricVec.norm_sq_eq, ENNReal.ofReal]
  · intro v hv
    refine ite_eq_right fun hEq => hv (Subtype.ext (MetricVec.ext (funext fun i => ?_)))
    obtain ⟨q, hq⟩ := (MetricVec.mem_intLattice_iff hM v.val).mp v.property
    have hcoord := congrFun hEq i
    have hvi : v.val.val i = (q i : ℝ) := by rw [← hq]
    rw [hvi, Int.floor_intCast] at hcoord
    rw [hvi, ← hcoord]

private theorem perturbationCovTable_entry {mbar k : ℕ} (sSq sGSq : ℚ)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ) (i j : Fin (mbar + k)) :
    (perturbationCovTable sSq sGSq (RowTable.ofMatrix R)).entry i.val j.val =
      perturbationCov sSq sGSq R i j := by
  simp only [perturbationCovTable, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix,
    RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, perturbationCov, _root_.Matrix.sub_apply,
    _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul, _root_.Matrix.mul_apply,
    _root_.Matrix.transpose_apply, perturbationLiftMatrix]
  have hdiag : (if i.val = j.val then sSq else 0) = sSq * (if i = j then 1 else 0) := by
    simp only [← Fin.ext_iff]
    split_ifs <;> ring
  rw [hdiag]
  congr 2
  rcases hi : finSumFinEquiv.symm i with r₁ | c₁ <;>
    rcases hj : finSumFinEquiv.symm j with r₂ | c₂ <;>
    obtain rfl := (Equiv.symm_apply_eq _).mp hi <;>
    obtain rfl := (Equiv.symm_apply_eq _).mp hj
  · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, r₁.isLt, r₂.isLt, ↓reduceIte,
      List.sum_map_range]
    push_cast
    exact Finset.sum_congr rfl fun c _ => by
      rw [RowTable.entry_ofMatrix_of_lt R r₁.isLt c.isLt,
        RowTable.entry_ofMatrix_of_lt R r₂.isLt c.isLt]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd, r₁.isLt, show ¬ mbar + c₂.val < mbar by omega, Nat.add_sub_cancel_left,
      ↓reduceIte, RowTable.entry_ofMatrix_of_lt R r₁.isLt c₂.isLt]
    rw [Finset.sum_eq_single c₂ (fun _ _ h => by simp [h.symm]) (by simp)]
    simp
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd, r₂.isLt, show ¬ mbar + c₁.val < mbar by omega, Nat.add_sub_cancel_left,
      ↓reduceIte, RowTable.entry_ofMatrix_of_lt R r₂.isLt c₁.isLt]
    rw [Finset.sum_eq_single c₁ (fun _ _ h => by simp [h.symm]) (by simp)]
    simp
  · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, show ¬ mbar + c₁.val < mbar by omega,
      show ¬ mbar + c₂.val < mbar by omega, ↓reduceIte]
    rw [Finset.sum_eq_single c₁ (fun _ _ h => by simp [h.symm]) (by simp)]
    simp only [Nat.add_left_cancel_iff, ← Fin.ext_iff, ↓reduceIte, one_mul]
    by_cases hcc : c₁ = c₂
    · subst hcc; simp
    · simp [hcc, Ne.symm hcc]

private theorem perturbationCov_inv_gs_spec {mbar k : ℕ} {sSq sGSq : ℚ} (hsGSq : 0 ≤ sGSq)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ)) :
    let hM : ((perturbationCov (sSq : ℝ) (sGSq : ℝ) R)⁻¹).PosDef :=
      (posDef_perturbationCov (by exact_mod_cast hsGSq) R hgap).inv
    let invTab := ratMatrixInvViaSolve (perturbationCovTable sSq sGSq (RowTable.ofMatrix R))
    let gs := gramSchmidtCoeffsViaSolve invTab []
    let rp := Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))
    gs.dim = mbar + k ∧
    (∀ j : Fin (mbar + k), (gs.sqNorms.getD j.val 0 : ℝ) =
      ‖gramSchmidt ℝ (MetricVec.stdBasis hM) j‖ ^ 2) ∧
    (∀ i j : Fin (mbar + k), (gs.mu.entry i.val j.val : ℝ) =
      ⟪gramSchmidt ℝ (MetricVec.stdBasis hM) i, MetricVec.stdBasis hM j⟫ /
        ‖gramSchmidt ℝ (MetricVec.stdBasis hM) i‖ ^ 2) ∧
    (∀ j : Fin (mbar + k), (gs.initCenter.getD j.val 0 : ℝ) =
      ⟪gramSchmidt ℝ (MetricVec.stdBasis hM) j, (0 : MetricVec hM)⟫ /
        ‖gramSchmidt ℝ (MetricVec.stdBasis hM) j‖ ^ 2) ∧
    (∀ j : Fin (mbar + k), ‖gramSchmidt ℝ (MetricVec.stdBasis hM) j‖ ≤ rp⁻¹) := by
  intro hM invTab gs rp
  let Pq := perturbationCov sSq sGSq R
  let Pr := perturbationCov (sSq : ℝ) (sGSq : ℝ) R
  have hPr : Pr.PosDef := posDef_perturbationCov (by exact_mod_cast hsGSq) R hgap
  have hPmap : Pq.map (Rat.cast : ℚ → ℝ) = Pr := by
    ext i j
    simp only [Pq, Pr, perturbationCov, _root_.Matrix.map_apply, _root_.Matrix.sub_apply,
      _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul, _root_.Matrix.mul_apply,
      _root_.Matrix.transpose_apply, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum,
      apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, perturbationLiftMatrix]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp [apply_ite (Rat.cast (K := ℝ))]
  have hPq_det : Pq.det ≠ 0 := fun h0 => hPr.det_pos.ne' (by
    rw [← hPmap, show Pq.map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix Pq from rfl,
      ← RingHom.map_det, h0, map_zero])
  have hMinv_map : Pq⁻¹.map (Rat.cast : ℚ → ℝ) = Pr⁻¹ := by
    have hmul : Pq⁻¹.map (Rat.cast : ℚ → ℝ) * Pr = 1 := by
      rw [← hPmap]
      change (Rat.castHom ℝ).mapMatrix Pq⁻¹ * (Rat.castHom ℝ).mapMatrix Pq = 1
      rw [← map_mul, _root_.Matrix.nonsing_inv_mul Pq (isUnit_iff_ne_zero.mpr hPq_det), map_one]
    rw [← _root_.Matrix.mul_one (Pq⁻¹.map (Rat.cast : ℚ → ℝ)),
      ← _root_.Matrix.mul_nonsing_inv Pr (isUnit_iff_ne_zero.mpr hPr.det_pos.ne'),
      ← _root_.Matrix.mul_assoc, hmul, _root_.Matrix.one_mul]
  have hinv_entry (i j : Fin (mbar + k)) :
      (invTab.entry i.val j.val : ℝ) = ⟪MetricVec.stdBasis hM i, MetricVec.stdBasis hM j⟫ := by
    have hwf : (perturbationCovTable sSq sGSq (RowTable.ofMatrix R)).WellFormed :=
      RowTable.wellFormed_tabulate _ _ _
    dsimp only [invTab]
    rw [MetricVec.inner_stdBasis hM i j,
      ratMatrixInvViaSolve_entry Pq hPq_det (perturbationCovTable sSq sGSq (RowTable.ofMatrix R))
        rfl rfl hwf (perturbationCovTable_entry sSq sGSq R) i j]
    exact congrFun (congrFun hMinv_map i) j
  have hgs := gramSchmidtCoeffsViaSolve_spec (MetricVec.stdBasis hM)
    (MetricVec.linearIndependent_stdBasis hM) (0 : MetricVec hM) invTab rfl [] hinv_entry
    (fun i => by simp)
  refine ⟨hgs.1, hgs.2.1, hgs.2.2.1, hgs.2.2.2, fun j => ?_⟩
  refine (norm_gramSchmidt_le ℝ (MetricVec.stdBasis hM) j).trans
    ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_)
  rw [← real_inner_self_eq_norm_sq, MetricVec.inner_stdBasis hM j j, inv_pow,
    Real.sq_sqrt (sub_pos.mpr hgap).le]
  exact inv_diag_le_of_dotProduct_ge (sub_pos.mpr hgap)
    (dotProduct_perturbationCov_ge (sSq := (sSq : ℝ)) (by exact_mod_cast hsGSq) R) j

/-- Statistical closeness (`CloseTo`) of `pptSamplePerturbation` to the exact ellipsoidal discrete
Gaussian `idealPerturbationLaw` (`D_{ℤ^m, √Σ_p}`), whenever `r_p = √(s² - s_G² (1 + s₁(R)²))`
satisfies `1 <= r_p` and `η_ε(ℤ) <= r_p`. -/
theorem closeTo_pptSamplePerturbation {mbar k : ℕ} {sSq sGSq : ℚ} (hsGSq : 0 ≤ sGSq)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ))
    (tail prec maxTrials : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hr1 : 1 ≤ Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)))
    (hη : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2)))
    (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) :
    CloseTo
      ((ProbComp.eval (pptSamplePerturbation
        ⟨RowTable.ofMatrix R, sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0)
      (idealPerturbationLaw (by exact_mod_cast hsGSq) R hgap)
      (Real.toNNReal (((mbar + k : ℕ) : ℝ) * sampleDOneDimErr tail prec maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ (mbar + k)))) := by
  let hM : ((perturbationCov (sSq : ℝ) (sGSq : ℝ) R)⁻¹).PosDef :=
    (posDef_perturbationCov (by exact_mod_cast hsGSq) R hgap).inv
  have hspec := perturbationCov_inv_gs_spec hsGSq R hgap
  set rp := Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))
  have hrp_pos : 0 < rp := Real.sqrt_pos.mpr (sub_pos.mpr hgap)
  have hrp_le (j : Fin (mbar + k)) : rp ≤ 1 / ‖gramSchmidt ℝ (MetricVec.stdBasis hM) j‖ := by
    have hpos : 0 < ‖gramSchmidt ℝ (MetricVec.stdBasis hM) j‖ :=
      norm_pos_iff.mpr (gramSchmidt_ne_zero j (MetricVec.linearIndependent_stdBasis hM))
    rw [le_div_iff₀ hpos]
    calc rp * ‖gramSchmidt ℝ (MetricVec.stdBasis hM) j‖ ≤ rp * rp⁻¹ :=
          mul_le_mul_of_nonneg_left (hspec.2.2.2.2 j) hrp_pos.le
      _ = 1 := mul_inv_cancel₀ hrp_pos.ne'
  let invTab := ratMatrixInvViaSolve (perturbationCovTable sSq sGSq (RowTable.ofMatrix R))
  have hcore := closeTo_pptSampleDCoords_discreteGaussian (MetricVec.stdBasis hM)
    (MetricVec.linearIndependent_stdBasis hM) 1 zero_lt_one 0
    ⟨gramSchmidtCoeffsViaSolve invTab [], 1, tail, prec, maxTrials⟩
    hspec.1 (by norm_num) hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hε0 hε_half
    (fun j => hr1.trans (hrp_le j)) (fun j => hη.trans (hrp_le j)) hprec
  have hmap := hcore.map
    (fun (v : Submodule.span ℤ (Set.range (MetricVec.stdBasis hM))) (i : Fin (mbar + k)) =>
      Int.floor (v.val.val i))
  have hLHS :
      ((ProbComp.eval (pptSamplePerturbation
        ⟨RowTable.ofMatrix R, sSq, sGSq, tail, prec, maxTrials⟩)).map fun l i => l.getD i.val 0) =
      ((ProbComp.eval (pptSampleDCoords
        ⟨gramSchmidtCoeffsViaSolve invTab [], 1, tail, prec, maxTrials⟩)).map fun l =>
        (⟨∑ i : Fin (mbar + k), l.getD i.val 0 • MetricVec.stdBasis hM i,
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
          Submodule.span ℤ (Set.range (MetricVec.stdBasis hM)))).map
        (fun v i => Int.floor (v.val.val i)) := by
    rw [PMF.map_comp]
    congr 1
    funext l i
    simp only [Function.comp_apply, MetricVec.sum_val, MetricVec.zsmul_val, MetricVec.stdBasis]
    have hsum : (∑ j : Fin (mbar + k), l.getD j.val 0 • Pi.single j (1 : ℝ)) i =
        (l.getD i.val 0 : ℝ) := by
      rw [Finset.sum_apply, Finset.sum_eq_single i
        (fun j _ hne => by simp [hne.symm])
        (fun hm => (hm (Finset.mem_univ i)).elim)]
      simp
    rw [hsum, Int.floor_intCast]
  rw [hLHS]
  simpa only [idealPerturbationLaw, MetricVec.intLattice] using hmap

private theorem dotProduct_le_mul_inv_perturbationCov {mbar k : ℕ} {sSq sGSq : ℝ}
    (hsGSq : 0 ≤ sGSq) (R : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : sGSq * (1 + trapdoorSpectralNorm R ^ 2) < sSq) (pv : Fin (mbar + k) → ℝ) :
    pv ⬝ᵥ pv ≤ sSq * (pv ⬝ᵥ ((perturbationCov sSq sGSq R)⁻¹ *ᵥ pv)) := by
  set Pr := perturbationCov sSq sGSq R
  have hPr : Pr.PosDef := posDef_perturbationCov hsGSq R hgap
  have hsSq_pos : 0 < sSq := by
    have : 0 ≤ sGSq * (1 + trapdoorSpectralNorm R ^ 2) := by positivity
    linarith
  have hM_nn : 0 ≤ pv ⬝ᵥ (Pr⁻¹ *ᵥ pv) := by
    simpa using hPr.inv.posSemidef.dotProduct_mulVec_nonneg pv
  by_cases hpv0 : pv ⬝ᵥ pv = 0
  · rw [hpv0]
    positivity
  have hPr_le_sSq : pv ⬝ᵥ (Pr *ᵥ pv) ≤ sSq * (pv ⬝ᵥ pv) := by
    rw [dotProduct_perturbationCov_eq]
    have hnn : 0 ≤ sGSq * (((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ pv) ⬝ᵥ
        ((perturbationLiftMatrix (K := ℝ) R)ᵀ *ᵥ pv)) :=
      mul_nonneg hsGSq (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    linarith
  let w := Pr⁻¹ *ᵥ pv
  have hPw : Pr *ᵥ w = pv := by
    rw [_root_.Matrix.mulVec_mulVec,
      _root_.Matrix.mul_nonsing_inv Pr (isUnit_iff_ne_zero.mpr hPr.det_pos.ne'),
      _root_.Matrix.one_mulVec]
  have hcsPr : (⟪(⟨pv⟩ : MetricVec hPr), (⟨w⟩ : MetricVec hPr)⟫) ^ 2 ≤
      ‖(⟨pv⟩ : MetricVec hPr)‖ ^ 2 * ‖(⟨w⟩ : MetricVec hPr)‖ ^ 2 := by
    simpa [sq] using
      real_inner_mul_inner_self_le (⟨pv⟩ : MetricVec hPr) (⟨w⟩ : MetricVec hPr)
  have h1 : ⟪(⟨pv⟩ : MetricVec hPr), (⟨w⟩ : MetricVec hPr)⟫ = pv ⬝ᵥ pv := by
    rw [MetricVec.inner_eq, hPw]
  have h2 : ‖(⟨pv⟩ : MetricVec hPr)‖ ^ 2 = pv ⬝ᵥ (Pr *ᵥ pv) := MetricVec.norm_sq_eq _
  have h3 : ‖(⟨w⟩ : MetricVec hPr)‖ ^ 2 = pv ⬝ᵥ (Pr⁻¹ *ᵥ pv) := by
    rw [MetricVec.norm_sq_eq, hPw, dotProduct_comm]
  rw [h1, h2, h3] at hcsPr
  have hpv_pos : 0 < pv ⬝ᵥ pv :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hpv0)
  have h4 : (pv ⬝ᵥ pv) ^ 2 ≤ sSq * (pv ⬝ᵥ pv) * (pv ⬝ᵥ (Pr⁻¹ *ᵥ pv)) :=
    hcsPr.trans (mul_le_mul_of_nonneg_right hPr_le_sSq hM_nn)
  nlinarith

/-- Unconditional Euclidean norm bound on every supported perturbation `p` output by
`pptSamplePerturbation`: `‖p‖_2 <= s * √(mbar + k) * (tail + 3 / r_p)`. -/
theorem mem_support_pptSamplePerturbation_norm_le {mbar k : ℕ} {sSq sGSq : ℚ} (hsGSq : 0 ≤ sGSq)
    (R : _root_.Matrix (Fin mbar) (Fin k) ℤ)
    (hgap : (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) < (sSq : ℝ))
    (tail prec maxTrials : ℕ) {p : List ℤ}
    (hp : p ∈ (ProbComp.eval (pptSamplePerturbation
      ⟨RowTable.ofMatrix R, sSq, sGSq, tail, prec, maxTrials⟩)).support) :
    let rp := Real.sqrt ((sSq : ℝ) - (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2))
    ‖gpvIntToEuclid fun i : Fin (mbar + k) => p.getD i.val 0‖ ≤
      Real.sqrt (sSq : ℝ) * Real.sqrt (mbar + k : ℕ) * ((tail : ℝ) + 3 / rp) := by
  intro rp
  let hM : ((perturbationCov (sSq : ℝ) (sGSq : ℝ) R)⁻¹).PosDef :=
    (posDef_perturbationCov (by exact_mod_cast hsGSq) R hgap).inv
  have hspec := perturbationCov_inv_gs_spec hsGSq R hgap
  have hsq := mem_support_pptSampleDCoords_norm_sq_le (MetricVec.stdBasis hM)
    (MetricVec.linearIndependent_stdBasis hM) 1 zero_lt_one (0 : MetricVec hM)
    (Submodule.zero_mem _) _ hspec.1 (by norm_num) hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
    hp
  let pv : Fin (mbar + k) → ℝ := fun i => (p.getD i.val 0 : ℝ)
  have hnormM_le : pv ⬝ᵥ ((perturbationCov (sSq : ℝ) (sGSq : ℝ) R)⁻¹ *ᵥ pv) ≤
      ((mbar + k : ℕ) : ℝ) * ((tail : ℝ) + 3 / rp) ^ 2 := by
    have hv_eq : (∑ i : Fin (mbar + k), p.getD i.val 0 • MetricVec.stdBasis hM i) - 0 =
        (⟨pv⟩ : MetricVec hM) := by
      rw [sub_zero]
      apply MetricVec.ext
      funext i
      simp only [MetricVec.sum_val, MetricVec.zsmul_val, MetricVec.stdBasis, Finset.sum_apply,
        zsmul_eq_mul, pv]
      rw [Finset.sum_eq_single i (fun j _ hne => by simp [hne.symm])
        (fun hm => (hm (Finset.mem_univ i)).elim)]
      simp
    rw [hv_eq, MetricVec.norm_sq_eq] at hsq
    refine hsq.trans ?_
    calc ∑ j : Fin (mbar + k), ((tail : ℝ) * 1 + 3 * ‖gramSchmidt ℝ (MetricVec.stdBasis hM) j‖) ^ 2
        ≤ ∑ _j : Fin (mbar + k), ((tail : ℝ) + 3 / rp) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity)
            (by rw [mul_one, div_eq_mul_inv]; gcongr; exact hspec.2.2.2.2 j) 2
      _ = ((mbar + k : ℕ) : ℝ) * ((tail : ℝ) + 3 / rp) ^ 2 := by simp
  have hsSq_pos : (0 : ℝ) < (sSq : ℝ) := by
    have h0 : 0 ≤ (sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) :=
      mul_nonneg (Rat.cast_nonneg.mpr hsGSq) (by positivity)
    linarith
  have heucl_le := dotProduct_le_mul_inv_perturbationCov (by exact_mod_cast hsGSq) R hgap pv
  have hnorm_sq : ‖gpvIntToEuclid fun i : Fin (mbar + k) => p.getD i.val 0‖ ^ 2 = pv ⬝ᵥ pv := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [gpvIntToEuclid, pv, Real.norm_eq_abs, sq]
  have hfinal_sq : ‖gpvIntToEuclid fun i : Fin (mbar + k) => p.getD i.val 0‖ ^ 2 ≤
      (Real.sqrt (sSq : ℝ) * Real.sqrt (mbar + k : ℕ) * ((tail : ℝ) + 3 / rp)) ^ 2 := by
    rw [hnorm_sq, mul_pow, mul_pow, Real.sq_sqrt hsSq_pos.le, Real.sq_sqrt (Nat.cast_nonneg _),
      mul_assoc]
    exact heucl_le.trans (mul_le_mul_of_nonneg_left hnormM_le hsSq_pos.le)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hfinal_sq

end PerturbationSampler

/-! ### 3. Checked concrete quantitative `< 1` non-vacuity witnesses -/

private theorem sampleDOneDimErr_concrete_lt :
    sampleDOneDimErr 2 10 1600 (1 / 100 : ℝ) < 1 / 5 := by
  have h1 : (1 - 1 / (16 * (2 * (2 : ℝ) + 6))) ^ 1600 ≤ 1 / 11 := by
    have hstep : 1 - 1 / (16 * (2 * (2 : ℝ) + 6)) ≤ Real.exp (-(1 / 160 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(1 / 160 : ℝ))]
    have hpow : (1 - 1 / (16 * (2 * (2 : ℝ) + 6))) ^ 1600 ≤ Real.exp (-10 : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) hstep 1600).trans_eq (by
        rw [← Real.exp_natCast_mul]; norm_num)
    have hexp : Real.exp (-10 : ℝ) ≤ 1 / 11 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (10 : ℝ)])
    exact hpow.trans hexp
  have h3 : Real.exp (-Real.pi * (2 : ℝ) ^ 2) ≤ 1 / 256 := by
    have hpi : (-Real.pi * (2 : ℝ) ^ 2) ≤ -12 := by linarith only [Real.pi_gt_three]
    have hexp12 : (256 : ℝ) ≤ Real.exp 12 := by
      have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp (3 : ℝ)]
      have hpow := pow_le_pow_left₀ (by norm_num) h4 4
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      exact hpow
    refine (Real.exp_le_exp.mpr hpi).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp12
  have h2 : (8 * (2 : ℝ) + 24) / (2 : ℝ) ^ 10 ≤ 1 / 25 := by norm_num
  have h3' : (1 + (1 / 100 : ℝ)) / (1 - (1 / 100 : ℝ)) *
      (2 * Real.exp (-Real.pi * (2 : ℝ) ^ 2)) ≤ (101 / 99 : ℝ) * (2 / 256) := by
    have hfrac : (1 + (1 / 100 : ℝ)) / (1 - (1 / 100 : ℝ)) = 101 / 99 := by norm_num
    rw [hfrac]
    linarith only [h3]
  calc sampleDOneDimErr 2 10 1600 (1 / 100 : ℝ)
      ≤ 1 / 11 + 1 / 25 + (101 / 99 : ℝ) * (2 / 256) := by
        unfold sampleDOneDimErr
        simp only [Nat.cast_ofNat]
        exact add_le_add (add_le_add h1 h2) h3'
    _ < 1 / 5 := by norm_num

/-- Concrete quantitative `< 1` non-vacuity witness for `closeTo_pptSampleGadgetCoset` at prime
modulus `q = 5`, width `w = 3`, block count `n = 1`, nonzero syndrome `u = 3`, and
`(tail, prec, maxTrials, ε) = (2, 10, 1600, 1 / 100)`. -/
private example :
    ∃ (sSq : ℚ) (s : ℝ) (hs : 0 < s) (err : ℝ≥0),
      CloseTo
        ((ProbComp.eval (pptSampleGadgetCoset
          ⟨5, 3, List.ofFn fun (_ : Fin 1) => ((3 : ZMod 5).val), sSq, 2, 10, 1600⟩)).map
          fun l (p : Fin 1 × Fin 3) => l.getD (p.1.val * 3 + p.2.val) 0)
        (gadgetCosetGaussian 5 3 s hs (fun _ => (3 : ZMod 5)))
        err ∧ err < 1 := by
  let η := ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 100 : ℝ)
  have hη0 : 0 ≤ η := ZLattice.smoothingParameter_nonneg _ _
  let N : ℕ := ⌈Real.sqrt 5 * (1 + η)⌉₊
  have hN_ge : Real.sqrt 5 * (1 + η) ≤ (N : ℝ) := Nat.le_ceil _
  have hs_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hs1 : Real.sqrt 5 ≤ (N : ℝ) := by nlinarith [Real.sqrt_nonneg 5]
  have hη_le : Real.sqrt 5 * η ≤ (N : ℝ) := by nlinarith [Real.sqrt_nonneg 5]
  have hclose := closeTo_pptSampleGadgetCoset (n := 1) (q := 5) (w := 3) (by decide) (by decide)
    (fun _ => (3 : ZMod 5)) ((N : ℚ) ^ 2) (N : ℝ) hs_pos (by push_cast; rfl) 2 10 1600
    (ε := 1 / 100) (by norm_num) (by norm_num) hs1 hη_le (by decide)
  refine ⟨(N : ℚ) ^ 2, (N : ℝ), hs_pos, _, hclose, ?_⟩
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
  simp only [NNReal.coe_one, max_lt_iff]
  refine ⟨?_, by norm_num⟩
  have h1d := sampleDOneDimErr_concrete_lt
  have htail : (1 - ((1 - (1 / 100 : ℝ)) / (1 + (1 / 100 : ℝ))) ^ (1 * 3)) < 1 / 10 := by
    norm_num
  have hcard : (((1 * 3 : ℕ) : ℝ)) = 3 := by norm_num
  rw [hcard]
  linarith only [h1d, htail]

/-- Concrete quantitative `< 1` non-vacuity witness for `closeTo_pptSamplePerturbation` at
`(mbar = 1, k = 1, R = 0, sGSq = 1)` and `(tail, prec, maxTrials, ε) = (2, 10, 1600, 1 / 100)`. -/
private example :
    ∃ (sSq : ℚ)
      (hgap : ((1 : ℚ) : ℝ) *
        (1 + trapdoorSpectralNorm (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ) ^ 2) < (sSq : ℝ))
      (err : ℝ≥0),
      CloseTo
        ((ProbComp.eval (pptSamplePerturbation
          ⟨RowTable.ofMatrix (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ), sSq, 1, 2, 10, 1600⟩)).map
          fun l i => l.getD i.val 0)
        (idealPerturbationLaw (by norm_num) (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ) hgap)
        err ∧ err < 1 := by
  let η := ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 100 : ℝ)
  have hη0 : 0 ≤ η := ZLattice.smoothingParameter_nonneg _ _
  let N : ℕ := ⌈1 + η⌉₊
  have hN_ge : 1 + η ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hη0, hN_ge]
  let sSq : ℚ := (N : ℚ) ^ 2 + 1
  have hdiff : (sSq : ℝ) - ((1 : ℚ) : ℝ) *
      (1 + trapdoorSpectralNorm (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ) ^ 2) = (N : ℝ) ^ 2 := by
    simp only [sSq, trapdoorSpectralNorm_zero]
    push_cast
    ring
  have hgap : ((1 : ℚ) : ℝ) *
      (1 + trapdoorSpectralNorm (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ) ^ 2) < (sSq : ℝ) := by
    nlinarith
  have hrp : Real.sqrt ((sSq : ℝ) - ((1 : ℚ) : ℝ) *
      (1 + trapdoorSpectralNorm (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ) ^ 2)) = (N : ℝ) := by
    rw [hdiff, Real.sqrt_sq hN_pos.le]
  have hclose := closeTo_pptSamplePerturbation (mbar := 1) (k := 1) (sSq := sSq) (sGSq := 1)
    (by norm_num) (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ) hgap 2 10 1600
    (ε := 1 / 100) (by norm_num) (by norm_num)
    (by rw [hrp]; linarith only [hη0, hN_ge])
    (by rw [hrp]; linarith only [hN_ge]) (by decide)
  refine ⟨sSq, hgap, _, hclose, ?_⟩
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
  simp only [NNReal.coe_one, max_lt_iff]
  refine ⟨?_, by norm_num⟩
  have h1d := sampleDOneDimErr_concrete_lt
  have htail : (1 - ((1 - (1 / 100 : ℝ)) / (1 + (1 / 100 : ℝ))) ^ (1 + 1)) < 1 / 10 := by
    norm_num
  have hcard : (((1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
  rw [hcard]
  linarith only [h1d, htail]

end Cslib.Crypto.LWE.Trapdoor
