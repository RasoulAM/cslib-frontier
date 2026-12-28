/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Perturbation.GadgetMod
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Languages.Probabilistic.UniformNat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Certified Uniform Strict-PPT Micciancio-Peikert Trapdoor Generation (`pptTrapGen`)

This module implements the certified uniform strict-PPT Micciancio-Peikert trapdoor generator
`pptTrapGen` over general moduli `1 <= q <= 2 ^ w` ([MicciancioPeikert2012]; numbering below
follows the customary IACR ePrint 2011/501 Section 5.2, whose full text was not inspected locally
per `manual/sources.md`), depending only on the lightweight algebraic definitions in
`Perturbation.GadgetMod` and `Trapdoor.Regularity` (with zero dependency on `Perturbation`,
`SampleDCore`, or `Convolution`):

* Samples `Abar` via `n * mbar` independent draws of `ProbComp.sampleModNat (w + uniformPrec) q`.
* Samples the short trapdoor `R` via `mbar * (n * w)` draws of
  `ProbComp.sampleCenteredBinomial trapdoorBound`.
* Deterministically assembles `A = [Abar | (H G - Abar R) mod q]` into an `IntTable`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.MPTrapGenInput`, `Cslib.Crypto.LWE.Trapdoor.MPTrapGenOutput`:
  input/output bundles with `enc_structure` polytime framing encodings.
* `Cslib.Crypto.LWE.Trapdoor.assembleTrapGenOutput`, `Cslib.Crypto.LWE.Trapdoor.pptTrapGen`:
  deterministic assembly and certified strict-PPT MP12 trapdoor generator.
* `Cslib.Crypto.LWE.Trapdoor.encodeModMatrix`, `Cslib.Crypto.LWE.Trapdoor.decodeModMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.decodeTrapdoorMatrix`: conversion between `IntTable` and `ZMod q` /
  integer matrices.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.isPPTOn_pptTrapGen`: unconditional `@[program_certificate]` uniform
  strict-PPT certificate.
* `Cslib.Crypto.LWE.Trapdoor.mem_support_pptTrapGen`: unconditional trapdoor relation
  `IsHTagTrapdoorMod` and entrywise shortness `|R j p| <= trapdoorBound` on 100% of support.
* `Cslib.Crypto.LWE.Trapdoor.closeTo_pptTrapGen_baseMatrix_uniform`: general-modulus `CloseTo`
  regularity of `Abar` against uniform on `ZMod q`.
* `Cslib.Crypto.LWE.Trapdoor.eval_pptTrapGen_two_pow_eq_genTrap`: exact distribution equality
  with `Basic.genTrap` at `q = 2 ^ w` (zero modular-reduction bias for any `uniformPrec`).
* `Cslib.Crypto.LWE.Trapdoor.closeTo_pptTrapGen_two_pow_publicMatrix_uniform`: `lhlBound n mbar w`
  public-matrix regularity at `q = 2 ^ w` in transposed (`DualRegev`) orientation.

## Scope

* Full statistical public-matrix regularity `[Abar | H G - Abar R] ≈ U`
  (`closeTo_pptTrapGen_two_pow_publicMatrix_uniform`) is proved at `q = 2 ^ w` via
  `Regularity.closeTo_genTrap_fst_uniform`. Over general/prime moduli `1 <= q <= 2 ^ w` (`q = p`),
  this module proves base-matrix regularity `Abar ≈ U` (`closeTo_pptTrapGen_baseMatrix_uniform`);
  downstream prime-modulus consumers (such as `BGG+14` KP-ABE in `#23325`) can either add a
  prime-modulus leftover hash lemma for `[Abar | -Abar R]` or obtain computational regularity from
  prime-modulus decision LWE.

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customarily Section 5.2, EUROCRYPT 2012 / IACR ePrint 2011/501).
* Builds natively on the repo's `Trapdoor/{Basic,Gadget,Regularity}` modules (Abdulrahman Diaa,
  Karn Seth, Samuel Schlesinger) and `Perturbation.GadgetMod`.
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.LinearAlgebra Cslib.Probability Cslib.Crypto
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable

section PPTTrapGen

/-- Runtime input bundle for `pptTrapGen`: dimensions `(n, mbar, width)` in unary, modulus `q`
(`1 <= q <= 2 ^ width`) in binary, extra fair-bit precision `uniformPrec` and centered-binomial
trapdoor bound `trapdoorBound` in unary, and `n × n` tag matrix `H` as an `IntTable`. -/
structure MPTrapGenInput where
  /-- Lattice dimension `n` (unary). -/
  n : ℕ
  /-- Base column count `mbar` (unary). -/
  mbar : ℕ
  /-- Gadget bit width `w` (unary). -/
  width : ℕ
  /-- Modulus `q` (`1 <= q <= 2 ^ width`, binary). -/
  modulus : ℕ
  /-- Extra fair-bit precision for `sampleModNat (width + uniformPrec) modulus` (unary). -/
  uniformPrec : ℕ
  /-- Centered-binomial trapdoor entry parameter `η_R` (unary). -/
  trapdoorBound : ℕ
  /-- Tag matrix `H : n × n` represented as an `IntTable`. -/
  tag : IntTable
  deriving DecidableEq, Repr

namespace MPTrapGenInput

/-- Framing encoding of `MPTrapGenInput`. -/
enc_structure enc : MPTrapGenInput where
  n : encUnary, mbar : encUnary, width : encUnary, modulus : encNat,
  uniformPrec : encUnary, trapdoorBound : encUnary, tag : IntTable.enc

end MPTrapGenInput

open scoped MPTrapGenInput

/-- Runtime output bundle of `pptTrapGen`: public matrix `A = [Abar | H G - Abar R] mod q`,
base matrix `Abar`, and short trapdoor `R`, all represented as `IntTable`s. -/
structure MPTrapGenOutput where
  /-- Public matrix `A` of size `n × (mbar + n * width)` reduced modulo `q`. -/
  publicMatrix : IntTable
  /-- Base matrix `Abar` of size `n × mbar` reduced modulo `q`. -/
  baseMatrix : IntTable
  /-- Flattened short trapdoor matrix `R` of size `mbar × (n * width)`. -/
  trapdoor : IntTable
  deriving DecidableEq, Repr

namespace MPTrapGenOutput

/-- Framing encoding of `MPTrapGenOutput`. -/
enc_structure enc : MPTrapGenOutput where
  publicMatrix : IntTable.enc, baseMatrix : IntTable.enc, trapdoor : IntTable.enc

end MPTrapGenOutput

open scoped MPTrapGenOutput

/-- Single entry `(i, col)` of the assembled MP12 public matrix `[Abar | (H G - Abar R) mod q]`. -/
@[expose] def trapGenPublicEntry (inp : MPTrapGenInput) (Abar R : IntTable)
    (i col : ℕ) : ℤ :=
  if col < inp.mbar then Abar.entry i col
  else
    let c := col - inp.mbar
    let qIdx := if inp.width = 0 then 0 else c / inp.width
    let bIdx := if inp.width = 0 then 0 else c % inp.width
    let hg : ℤ := inp.tag.entry i qIdx * ((2 ^ bIdx : ℕ) : ℤ)
    let ar : ℤ := ((List.range inp.mbar).map fun j => Abar.entry i j * R.entry j c).sum
    (((hg - ar) % (inp.modulus : ℤ)).toNat : ℤ)

/-- Deterministically assemble `MPTrapGenOutput` from sampled flat lists `abarList` (length
`n * mbar`) and `rList` (length `mbar * (n * width)`). -/
@[expose] def assembleTrapGenOutput (inp : MPTrapGenInput)
    (abarList : List ℕ) (rList : List ℤ) : MPTrapGenOutput :=
  let k := inp.n * inp.width
  let Abar : IntTable := RowTable.tabulate inp.n inp.mbar fun i j =>
    (abarList.getD (i * inp.mbar + j) 0 : ℤ)
  let R : IntTable := RowTable.tabulate inp.mbar k fun j c =>
    rList.getD (j * k + c) 0
  let A : IntTable := RowTable.tabulate inp.n (inp.mbar + k) fun i col =>
    trapGenPublicEntry inp Abar R i col
  ⟨A, Abar, R⟩

/-- Certified uniform strict-PPT Micciancio-Peikert trapdoor generator over modulus `q`. -/
@[expose] noncomputable def pptTrapGen (inp : MPTrapGenInput) : ProbComp MPTrapGenOutput := do
  let abarList ← OracleComp.replicate (inp.n * inp.mbar)
    (ProbComp.sampleModNat (inp.width + inp.uniformPrec) inp.modulus)
  let rList ← OracleComp.replicate (inp.mbar * (inp.n * inp.width))
    (ProbComp.sampleCenteredBinomial inp.trapdoorBound)
  return assembleTrapGenOutput inp abarList rList

section TrapGenPPT

private structure TrapGenEntryCtx where
  inp : MPTrapGenInput
  abar : IntTable
  trap : IntTable
  row : ℕ
  col : ℕ

private enc_structure trapGenEntryCtxEnc : TrapGenEntryCtx where
  inp : MPTrapGenInput.enc, abar : IntTable.enc, trap : IntTable.enc,
  row : encUnary, col : encUnary

private abbrev tgNatList : List ℕ ↪ List Bool := encList encNat
private abbrev tgIntList : List ℤ ↪ List Bool := encList encIntBin

private structure TrapGenRowCtx where
  inp : MPTrapGenInput
  abarList : List ℕ
  rList : List ℤ
  row : ℕ

private enc_structure trapGenRowCtxEnc : TrapGenRowCtx where
  inp : MPTrapGenInput.enc, abarList : tgNatList, rList : tgIntList, row : encUnary

attribute [local irreducible] encIntBin encNat encUnary IntTable.enc
  MPTrapGenInput.enc MPTrapGenOutput.enc trapGenEntryCtxEnc trapGenRowCtxEnc

private theorem computableInPolyTime_trapGenPublicEntry :
    ComputableInPolyTime
      (fun ctx : TrapGenEntryCtx =>
        trapGenPublicEntry ctx.inp ctx.abar ctx.trap ctx.row ctx.col)
      trapGenEntryCtxEnc encIntBin := by
  unfold trapGenPublicEntry
  have hpow : ComputableInPolyTime
      (fun ctx : TrapGenEntryCtx =>
        ((2 ^ (if ctx.inp.width = 0 then 0 else (ctx.col - ctx.inp.mbar) % ctx.inp.width) : ℕ) : ℤ))
      trapGenEntryCtxEnc encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_two_pow.comp (by polytime))
  have htag : ComputableInPolyTime
      (fun ctx : TrapGenEntryCtx =>
        ctx.inp.tag.entry ctx.row
          (if ctx.inp.width = 0 then 0 else (ctx.col - ctx.inp.mbar) / ctx.inp.width))
      trapGenEntryCtxEnc encIntBin := by polytime
  have hhg := ComputableInPolyTime.intBin_mul' htag hpow
  have hterm : ComputableInPolyTime
      (fun s : TrapGenEntryCtx × ℕ =>
        s.1.abar.entry s.1.row s.2 * s.1.trap.entry s.2 (s.1.col - s.1.inp.mbar))
      (encProd trapGenEntryCtxEnc encUnary) encIntBin := by polytime
  have har := ComputableInPolyTime.intBin_sum.comp
    (ComputableInPolyTime.mapWithInput
      (f := fun ctx j => ctx.abar.entry ctx.row j * ctx.trap.entry j (ctx.col - ctx.inp.mbar))
      (ComputableInPolyTime.unary_range'
        (by polytime : ComputableInPolyTime (fun ctx : TrapGenEntryCtx => ctx.inp.mbar)
          trapGenEntryCtxEnc encUnary)) hterm)
  have hq_pt : ComputableInPolyTime (fun ctx : TrapGenEntryCtx => ctx.inp.modulus)
      trapGenEntryCtxEnc encNat := by polytime
  have hmod := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.intBin_sub' hhg har) hq_pt)
  exact ComputableInPolyTime.ite_decide (by polytime) (by polytime) hmod

private theorem computableInPolyTime_trapGenAbar :
    ComputableInPolyTime
      (fun p : (MPTrapGenInput × List ℕ) × List ℤ =>
        RowTable.tabulate p.1.1.n p.1.1.mbar fun i j =>
          (p.1.2.getD (i * p.1.1.mbar + j) 0 : ℤ))
      (encProd (encProd MPTrapGenInput.enc (encList encNat)) (encList encIntBin)) IntTable.enc := by
  polytime [RowTable.tabulate]

private theorem computableInPolyTime_trapGenR :
    ComputableInPolyTime
      (fun p : (MPTrapGenInput × List ℕ) × List ℤ =>
        RowTable.tabulate p.1.1.mbar (p.1.1.n * p.1.1.width) fun j c =>
          p.2.getD (j * (p.1.1.n * p.1.1.width) + c) 0)
      (encProd (encProd MPTrapGenInput.enc (encList encNat)) (encList encIntBin)) IntTable.enc := by
  polytime [RowTable.tabulate]

private theorem computableInPolyTime_trapGenPublicRow :
    ComputableInPolyTime
      (fun ctx : TrapGenRowCtx =>
        let Abar := RowTable.tabulate ctx.inp.n ctx.inp.mbar fun i j =>
          (ctx.abarList.getD (i * ctx.inp.mbar + j) 0 : ℤ)
        let R := RowTable.tabulate ctx.inp.mbar (ctx.inp.n * ctx.inp.width) fun j c =>
          ctx.rList.getD (j * (ctx.inp.n * ctx.inp.width) + c) 0
        (List.range (ctx.inp.mbar + ctx.inp.n * ctx.inp.width)).map fun col =>
          trapGenPublicEntry ctx.inp Abar R ctx.row col)
      trapGenRowCtxEnc (encList encIntBin) := by
  have hAbar : ComputableInPolyTime
      (fun r : TrapGenRowCtx × ℕ =>
        RowTable.tabulate r.1.inp.n r.1.inp.mbar fun i j =>
          (r.1.abarList.getD (i * r.1.inp.mbar + j) 0 : ℤ))
      (encProd trapGenRowCtxEnc encUnary) IntTable.enc := by polytime [RowTable.tabulate]
  have hR : ComputableInPolyTime
      (fun r : TrapGenRowCtx × ℕ =>
        RowTable.tabulate r.1.inp.mbar (r.1.inp.n * r.1.inp.width) fun j c =>
          r.1.rList.getD (j * (r.1.inp.n * r.1.inp.width) + c) 0)
      (encProd trapGenRowCtxEnc encUnary) IntTable.enc := by polytime [RowTable.tabulate]
  have hpack : ComputableInPolyTime
      (fun r : TrapGenRowCtx × ℕ =>
        TrapGenEntryCtx.mk r.1.inp
          (RowTable.tabulate r.1.inp.n r.1.inp.mbar fun i j =>
            (r.1.abarList.getD (i * r.1.inp.mbar + j) 0 : ℤ))
          (RowTable.tabulate r.1.inp.mbar (r.1.inp.n * r.1.inp.width) fun j c =>
            r.1.rList.getD (j * (r.1.inp.n * r.1.inp.width) + c) 0)
          r.1.row r.2)
      (encProd trapGenRowCtxEnc encUnary) trapGenEntryCtxEnc :=
    trapGenEntryCtxEnc_mk_polyTime (by polytime) hAbar hR (by polytime) (by polytime)
  have hAentry := computableInPolyTime_trapGenPublicEntry.comp hpack
  dsimp only [Function.comp_def] at hAentry
  exact ComputableInPolyTime.mapWithInput (by polytime) hAentry

private theorem computableInPolyTime_assembleTrapGenOutput :
    ComputableInPolyTime
      (fun p : (MPTrapGenInput × List ℕ) × List ℤ =>
        assembleTrapGenOutput p.1.1 p.1.2 p.2)
      (encProd (encProd MPTrapGenInput.enc (encList encNat)) (encList encIntBin))
      MPTrapGenOutput.enc := by
  have hrow := computableInPolyTime_trapGenPublicRow.comp
    (trapGenRowCtxEnc_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime) :
      ComputableInPolyTime
        (fun q : ((MPTrapGenInput × List ℕ) × List ℤ) × ℕ =>
          TrapGenRowCtx.mk q.1.1.1 q.1.1.2 q.1.2 q.2)
        (encProd (encProd (encProd MPTrapGenInput.enc (encList encNat)) (encList encIntBin))
          encUnary)
        trapGenRowCtxEnc)
  dsimp only [Function.comp_def] at hrow
  have hrowRange : ComputableInPolyTime
      (fun p : (MPTrapGenInput × List ℕ) × List ℤ => List.range p.1.1.n)
      (encProd (encProd MPTrapGenInput.enc (encList encNat)) (encList encIntBin))
      (encList encUnary) := by polytime
  have hrows := ComputableInPolyTime.mapWithInput
    (f := fun (p : (MPTrapGenInput × List ℕ) × List ℤ) i =>
      let Abar := RowTable.tabulate p.1.1.n p.1.1.mbar fun r j =>
        (p.1.2.getD (r * p.1.1.mbar + j) 0 : ℤ)
      let R := RowTable.tabulate p.1.1.mbar (p.1.1.n * p.1.1.width) fun j c =>
        p.2.getD (j * (p.1.1.n * p.1.1.width) + c) 0
      (List.range (p.1.1.mbar + p.1.1.n * p.1.1.width)).map fun col =>
        trapGenPublicEntry p.1.1 Abar R i col)
    hrowRange hrow
  exact MPTrapGenOutput.enc_mk_polyTime
    (IntTable.enc_mk_polyTime (by polytime) (by polytime) hrows)
    computableInPolyTime_trapGenAbar computableInPolyTime_trapGenR

/-- Unconditional uniform strict-PPT certificate for `pptTrapGen`. -/
@[program_certificate]
theorem isPPTOn_pptTrapGen :
    IsPPTOn MPTrapGenInput.enc MPTrapGenOutput.enc pptTrapGen := by
  have habar : IsPPTOn MPTrapGenInput.enc (encList encNat)
      (fun inp => OracleComp.replicate (inp.n * inp.mbar)
        (ProbComp.sampleModNat (inp.width + inp.uniformPrec) inp.modulus)) :=
    (isPPTOn_sampleModNat (by polytime) (by polytime)).replicate (by polytime)
  have hR : IsPPTOn (encProd MPTrapGenInput.enc (encList encNat)) (encList encIntBin)
      (fun p => OracleComp.replicate (p.1.mbar * (p.1.n * p.1.width))
        (ProbComp.sampleCenteredBinomial p.1.trapdoorBound)) :=
    (ComputableInPolyTime.sampleCenteredBinomial (by polytime)).replicate (by polytime)
  have hstep1 := habar.bind_with
    (right := encProd (encProd MPTrapGenInput.enc (encList encNat)) (encList encIntBin))
    (second := fun inp abar => (fun r => ((inp, abar), r)) <$>
      OracleComp.replicate (inp.mbar * (inp.n * inp.width))
        (ProbComp.sampleCenteredBinomial inp.trapdoorBound))
    (hR.map_with (f := fun p r => (p, r)) ComputableInPolyTime.id')
  exact (hstep1.map computableInPolyTime_assembleTrapGenOutput).congr fun inp => by
    simp only [pptTrapGen, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

end TrapGenPPT

/-- Decode an `IntTable` into a `ZMod q`-valued matrix. -/
@[expose] def decodeModMatrix {r c : ℕ} (q : ℕ) (T : IntTable) :
    _root_.Matrix (Fin r) (Fin c) (ZMod q) :=
  fun i j => (T.entry i.val j.val : ZMod q)

/-- Decode an `IntTable` into a `ℤ`-valued trapdoor matrix `Matrix (Fin mbar) (Fin n × Fin w) ℤ`. -/
@[expose] def decodeTrapdoorMatrix {mbar n w : ℕ} (T : IntTable) :
    _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ :=
  fun j p => T.entry j.val (finProdFinEquiv p).val

/-- Encode a `ZMod q`-valued matrix into an `IntTable` via canonical nonnegative representatives
`ZMod.val`. -/
@[expose] def encodeModMatrix {r c q : ℕ}
    (M : _root_.Matrix (Fin r) (Fin c) (ZMod q)) : IntTable :=
  RowTable.tabulate r c fun i j =>
    if hi : i < r then if hj : j < c then ((M ⟨i, hi⟩ ⟨j, hj⟩).val : ℤ) else 0 else 0

/-- Deterministic structural and algebraic specification of `assembleTrapGenOutput`. -/
theorem assembleTrapGenOutput_spec {n q : ℕ} (mbar w : ℕ) (hq : 1 ≤ q)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod q)) (uniformPrec trapdoorBound : ℕ)
    (abarList : List ℕ) (rList : List ℤ) :
    let out := assembleTrapGenOutput
      ⟨n, mbar, w, q, uniformPrec, trapdoorBound, encodeModMatrix H⟩ abarList rList
    let Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q) := decodeModMatrix q out.baseMatrix
    let R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ := decodeTrapdoorMatrix out.trapdoor
    out.publicMatrix.numRows = n ∧ out.publicMatrix.numCols = mbar + n * w ∧
      out.trapdoor.numRows = mbar ∧ out.trapdoor.numCols = n * w ∧
      out.trapdoor = RowTable.ofMatrix (flattenTrapdoor R) ∧
      decodeModMatrix q out.publicMatrix = mpToModMatrix (taggedMatrixMod q w Abar R H) := by
  have : NeZero q := ⟨by omega⟩
  intro out Abar R
  have hR_of : out.trapdoor = RowTable.ofMatrix (flattenTrapdoor R) := by
    refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
      (RowTable.wellFormed_ofMatrix _) (by simp [out, assembleTrapGenOutput])
      (by simp [out, assembleTrapGenOutput]) fun r hr c hc => ?_
    have hr' : r < mbar := by simpa [out, assembleTrapGenOutput] using hr
    have hc' : c < n * w := by simpa [out, assembleTrapGenOutput] using hc
    rw [RowTable.entry_ofMatrix_of_lt _ hr' hc']
    simp only [R, decodeTrapdoorMatrix, flattenTrapdoor]
    rw [Equiv.apply_symm_apply]
  refine ⟨by simp [out, assembleTrapGenOutput], by simp [out, assembleTrapGenOutput],
    by simp [out, assembleTrapGenOutput], by simp [out, assembleTrapGenOutput], hR_of, ?_⟩
  ext i col
  simp only [decodeModMatrix, out, assembleTrapGenOutput, trapGenPublicEntry,
    RowTable.entry_tabulate_of_lt _ i.isLt col.isLt, mpToModMatrix, taggedMatrixMod]
  rcases hcol : finSumFinEquiv.symm col with j | k
  · have hcol' : col = finSumFinEquiv (Sum.inl j) := (Equiv.symm_apply_eq finSumFinEquiv).mp hcol
    subst hcol'
    simp [Abar, decodeModMatrix, out, assembleTrapGenOutput]
  · have hcol' : col = finSumFinEquiv (Sum.inr k) := (Equiv.symm_apply_eq finSumFinEquiv).mp hcol
    have hge : ¬ col.val < mbar := by subst hcol'; simp
    have hk : col.val - mbar = k.val := by subst hcol'; simp
    have hw : w ≠ 0 := by intro hw0; subst hw0; exact Fin.elim0 (finProdFinEquiv.symm k).2
    have hdiv : k.val / w = (finProdFinEquiv.symm k).1.val := rfl
    have hmod : k.val % w = (finProdFinEquiv.symm k).2.val := rfl
    simp only [hge, ↓reduceIte, hk, hw, hdiv, hmod, hcol, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, _root_.Matrix.fromCols_apply_inr, taggedRightBlockMod, _root_.Matrix.sub_apply,
      _root_.Matrix.mul_apply, _root_.Matrix.map_apply]
    rw [Int.cast_natCast, ← Int.cast_natCast (R := ZMod q),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ZMod.intCast_mod, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast]
    congr 1
    · rw [Finset.sum_eq_single (finProdFinEquiv.symm k).1
        (fun r _ hne => by simp only [gadgetMatrixMod_apply, hne, ↓reduceIte, mul_zero])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      simp only [gadgetMatrixMod_apply, ↓reduceIte, encodeModMatrix,
        RowTable.entry_tabulate_of_lt _ i.isLt (finProdFinEquiv.symm k).1.isLt, i.isLt,
        (finProdFinEquiv.symm k).1.isLt, ↓reduceDIte, Int.cast_natCast, ZMod.natCast_zmod_val,
        Nat.cast_pow, Nat.cast_ofNat]
    · rw [List.sum_map_range, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Abar, R, decodeModMatrix, decodeTrapdoorMatrix, out, assembleTrapGenOutput,
        RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, Equiv.apply_symm_apply,
        RowTable.entry_tabulate_of_lt _ j.isLt k.isLt, Int.cast_mul]

/-- Unconditional trapdoor relation and entrywise shortness on 100% of `pptTrapGen` support. -/
theorem mem_support_pptTrapGen {n mbar w q : ℕ} (hq : 1 ≤ q)
    {H : _root_.Matrix (Fin n) (Fin n) (ZMod q)} (hH : IsUnit H)
    (uniformPrec trapdoorBound : ℕ) {out : MPTrapGenOutput}
    (hout : out ∈ (ProbComp.eval (pptTrapGen
      ⟨n, mbar, w, q, uniformPrec, trapdoorBound, encodeModMatrix H⟩)).support) :
    let Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q) := decodeModMatrix q out.baseMatrix
    let R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ := decodeTrapdoorMatrix out.trapdoor
    (∀ j p, (R j p).natAbs ≤ trapdoorBound) ∧
      decodeModMatrix q out.publicMatrix = mpToModMatrix (taggedMatrixMod q w Abar R H) ∧
      IsHTagTrapdoorMod q w (taggedMatrixMod q w Abar R H) R H := by
  supp_cases hout [pptTrapGen] with ⟨abarList, _, rList, hrList, rfl⟩
  have hspec := assembleTrapGenOutput_spec mbar w hq H uniformPrec trapdoorBound abarList rList
  refine ⟨fun j p => ?_, hspec.2.2.2.2.2, isHTagTrapdoorMod_taggedMatrixMod q w _ _ hH⟩
  have hmem_all := (ProbComp.mem_support_replicate_iff _ _ _).mp hrList
  have hidx : j.val * (n * w) + (finProdFinEquiv p).val < rList.length := by
    rw [hmem_all.1]
    calc j.val * (n * w) + (finProdFinEquiv p).val
        < j.val * (n * w) + (n * w) := Nat.add_lt_add_left (finProdFinEquiv p).isLt _
      _ = (j.val + 1) * (n * w) := by ring
      _ ≤ mbar * (n * w) := Nat.mul_le_mul_right _ j.isLt
  simp only [decodeTrapdoorMatrix, assembleTrapGenOutput,
    RowTable.entry_tabulate_of_lt _ j.isLt (finProdFinEquiv p).isLt,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  exact (ProbComp.mem_support_sampleCenteredBinomial_iff trapdoorBound _).mp
    (hmem_all.2 _ (List.getElem_mem hidx))

private theorem eval_replicate_map_getD {α β : Type} (k : ℕ) (prog : ProbComp α)
    (f : α → β) (d : α) :
    (ProbComp.eval (OracleComp.replicate k prog)).map (fun l (i : Fin k) => f (l.getD i.val d)) =
      PMF.piFin fun _ : Fin k => (ProbComp.eval prog).map f := by
  rw [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, PMF.map_comp,
    OracleComp.replicateFin_eq_pi]
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt,
    ↓reduceDIte, Option.getD_some]
  rw [← ProbComp.eval_pi_map (fun _ => prog) (fun _ => f), ProbComp.eval_pi_eq_piFin]
  simp only [ProbComp.eval_map]

private theorem piFin_uniform_map_matrix {n mbar q : ℕ} [NeZero q] :
    (PMF.piFin fun _ : Fin (n * mbar) => PMF.uniformOfFintype (ZMod q)).map
      (fun (v : Fin (n * mbar) → ZMod q) (i : Fin n) (j : Fin mbar) =>
        v (finProdFinEquiv (i, j))) =
      PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod q)) := by
  let eMat : (Fin (n * mbar) → ZMod q) ≃ _root_.Matrix (Fin n) (Fin mbar) (ZMod q) :=
    { toFun := fun v i j => v (finProdFinEquiv (i, j))
      invFun := fun M k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun v => funext fun k => congrArg v (finProdFinEquiv.apply_symm_apply k)
      right_inv := fun M => by
        ext i j
        change M (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = M i j
        rw [finProdFinEquiv.symm_apply_apply] }
  have hpi : (PMF.piFin fun _ : Fin (n * mbar) => PMF.uniformOfFintype (ZMod q)) =
      PMF.uniformOfFintype (Fin (n * mbar) → ZMod q) := by
    ext v
    simp [PMF.piFin_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]
  rw [hpi]
  exact PMF.uniformOfFintype_map_equiv eMat

/-- General-modulus regularity of the base matrix `Abar` sampled by `pptTrapGen`: within
`(n * mbar) * (q / 2 ^ (w + uniformPrec))` TV distance of exact uniform on `ZMod q`. -/
theorem closeTo_pptTrapGen_baseMatrix_uniform {n mbar w q : ℕ} [NeZero q]
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod q)) (uniformPrec trapdoorBound : ℕ) :
    CloseTo
      ((ProbComp.eval (pptTrapGen
        ⟨n, mbar, w, q, uniformPrec, trapdoorBound, encodeModMatrix H⟩)).map
        fun out => decodeModMatrix (r := n) (c := mbar) q out.baseMatrix)
      (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin mbar) (ZMod q)))
      ((((n * mbar : ℕ) : ℝ≥0) * ((q : ℝ≥0) / (2 : ℝ≥0) ^ (w + uniformPrec)) : ℝ≥0)) := by
  let decMat : (Fin (n * mbar) → ZMod q) → _root_.Matrix (Fin n) (Fin mbar) (ZMod q) :=
    fun v i j => v (finProdFinEquiv (i, j))
  have hLHS :
      ((ProbComp.eval (pptTrapGen
        ⟨n, mbar, w, q, uniformPrec, trapdoorBound, encodeModMatrix H⟩)).map
        fun out => decodeModMatrix (r := n) (c := mbar) q out.baseMatrix) =
      (PMF.piFin fun _ : Fin (n * mbar) =>
        (ProbComp.eval (ProbComp.sampleModNat (w + uniformPrec) q)).map (Nat.cast : ℕ → ZMod q)).map
          decMat := by
    rw [← eval_replicate_map_getD (n * mbar) _ (Nat.cast : ℕ → ZMod q) 0, PMF.map_comp]
    simp only [pptTrapGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rw [PMF.map]
    refine congrArg (PMF.bind _) (funext fun abarList => ?_)
    dsimp only [Function.comp_apply]
    have hconst : ((ProbComp.eval (OracleComp.replicate (mbar * (n * w))
        (ProbComp.sampleCenteredBinomial trapdoorBound))).bind fun _ =>
          PMF.pure (decMat fun k => (abarList.getD k.val 0 : ZMod q))) =
        PMF.pure (decMat fun k => (abarList.getD k.val 0 : ZMod q)) := PMF.bind_const _ _
    rw [← hconst]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure ?_)
    ext i j
    simp only [decMat, decodeModMatrix, assembleTrapGenOutput,
      RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, finProdFinEquiv, Equiv.coe_fn_mk]
    rw [add_comm, mul_comm, Int.cast_natCast]
  rw [hLHS, ← piFin_uniform_map_matrix]
  refine ((CloseTo.piFin fun _ : Fin (n * mbar) =>
      (closeTo_uniform_sampleModNat (w + uniformPrec) q).symm).map decMat).mono ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ (w + uniformPrec) ≠ 0),
    ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat]
  exact le_rfl

private theorem eval_sampleModNat_two_pow (w p : ℕ) :
    (ProbComp.eval (ProbComp.sampleModNat (w + p) (2 ^ w))).map (Nat.cast : ℕ → ZMod (2 ^ w)) =
      PMF.uniformOfFintype (ZMod (2 ^ w)) := by
  classical
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  refine (PMF.eq_of_le fun y => ?_).symm
  have hle := mul_le_mul_left (Cslib.ProbComp.one_le_mul_eval_sampleModNat_of_dvd (w := w + p)
    y.val_lt ⟨2 ^ p, pow_add 2 w p⟩) ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹
  rw [one_mul, mul_right_comm, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul] at hle
  rw [PMF.uniformOfFintype_apply, ZMod.card, PMF.map_apply]
  have htsum := le_tsum (f := fun a : ℕ => if y = (a : ZMod (2 ^ w)) then
    ProbComp.eval (ProbComp.sampleModNat (w + p) (2 ^ w)) a else 0) y.val
  simp only [ZMod.natCast_zmod_val, ↓reduceIte] at htsum
  exact hle.trans (htsum.trans_eq (tsum_congr fun a => by
    by_cases h : y = (a : ZMod (2 ^ w)) <;> simp [h]))

private theorem eval_sampleTrapdoorMatrix_apply (mbar n w η : ℕ)
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    (ProbComp.eval (sampleTrapdoorMatrix mbar n w η)) R =
      ∏ j : Fin mbar, ∏ p : Fin n × Fin w,
        (ProbComp.eval (ProbComp.sampleCenteredBinomial η)) (R j p) := by
  classical
  change (ProbComp.eval (OracleComp.pi fun _ : Fin mbar => sampleTrapdoorRow n w η))
    (fun j => R j) = _
  rw [ProbComp.eval_pi_eq_piFin, PMF.piFin_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [sampleTrapdoorRow, ProbComp.eval_map, PMF.map_apply, tsum_eq_single (fun i b => R j (i, b))]
  · rw [ite_eq_left rfl]
    change (ProbComp.eval (OracleComp.pi fun _ : Fin n =>
      OracleComp.pi fun _ : Fin w => ProbComp.sampleCenteredBinomial η)) (fun i b => R j (i, b)) = _
    rw [ProbComp.eval_pi_eq_piFin, PMF.piFin_apply, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [ProbComp.eval_pi_eq_piFin, PMF.piFin_apply]
  · exact fun f hf => ite_eq_right fun hEq =>
      (hf (funext fun i => funext fun b => (congrFun hEq (i, b)).symm)).elim

private theorem eval_replicate_trapdoor_eq (mbar n w η : ℕ) :
    (ProbComp.eval (OracleComp.replicate (mbar * (n * w))
        (ProbComp.sampleCenteredBinomial η))).map
      (fun rList => _root_.Matrix.of fun (j : Fin mbar) (p : Fin n × Fin w) =>
        rList.getD (j.val * (n * w) + (finProdFinEquiv p).val) 0) =
      ProbComp.eval (sampleTrapdoorMatrix mbar n w η) := by
  let eR : (Fin (mbar * (n * w)) → ℤ) ≃ _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ :=
    ⟨fun v j p => v (finProdFinEquiv (j, finProdFinEquiv p)),
      fun M k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2),
      fun v => funext fun k => by
        dsimp only
        rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply],
      fun M => by
        ext j p
        simp [finProdFinEquiv.symm_apply_apply]⟩
  have h1 := congrArg (PMF.map eR)
    (eval_replicate_map_getD (mbar * (n * w)) (ProbComp.sampleCenteredBinomial η) id 0)
  rw [PMF.map_comp, PMF.map_id] at h1
  dsimp only [id] at h1
  rw [show (eR ∘ fun (l : List ℤ) (i : Fin (mbar * (n * w))) => l.getD i.val 0) =
      fun rList => _root_.Matrix.of fun (j : Fin mbar) (p : Fin n × Fin w) =>
        rList.getD (j.val * (n * w) + (finProdFinEquiv p).val) 0 from funext fun l => by
    ext j p
    change l.getD (finProdFinEquiv (j, finProdFinEquiv p)).val 0 = _
    simp [finProdFinEquiv, add_comm, mul_comm]] at h1
  rw [h1]
  ext R
  rw [PMF.map_apply, tsum_eq_single (eR.symm R)]
  · rw [ite_eq_left (eR.apply_symm_apply R).symm, PMF.piFin_apply, eval_sampleTrapdoorMatrix_apply,
      ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← finProdFinEquiv.prod_comp]
    exact Finset.prod_congr rfl fun p _ =>
      congrArg (ProbComp.eval (ProbComp.sampleCenteredBinomial η))
        (congrFun (congrFun (eR.apply_symm_apply R) j) p)
  · exact fun v hv => ite_eq_right fun hEq =>
      (hv (eR.injective (hEq.symm.trans (eR.apply_symm_apply R).symm))).elim

/-- At `q = 2 ^ w`, the decoded `(A, R)` distribution of `pptTrapGen` is identical to
`Basic.genTrap n mbar w η H` (zero modular-reduction bias for any `uniformPrec`). -/
theorem eval_pptTrapGen_two_pow_eq_genTrap (n mbar w uniformPrec trapdoorBound : ℕ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (ProbComp.eval (pptTrapGen
        ⟨n, mbar, w, 2 ^ w, uniformPrec, trapdoorBound, encodeModMatrix H⟩)).map
      (fun out =>
        (taggedMatrix w (decodeModMatrix (2 ^ w) out.baseMatrix)
            (decodeTrapdoorMatrix out.trapdoor) H,
          decodeTrapdoorMatrix out.trapdoor)) =
      ProbComp.eval (genTrap n mbar w trapdoorBound H) := by
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  have hAbar_unif :
      (ProbComp.eval (OracleComp.replicate (n * mbar)
          (ProbComp.sampleModNat (w + uniformPrec) (2 ^ w)))).map
        (fun abarList => _root_.Matrix.of fun (i : Fin n) (j : Fin mbar) =>
          (abarList.getD (i.val * mbar + j.val) 0 : ZMod (2 ^ w))) =
        ProbComp.eval (LWE.sampleMatrix n mbar w) := by
    rw [LWE.eval_sampleMatrix, ← piFin_uniform_map_matrix]
    simp_rw [← eval_sampleModNat_two_pow w uniformPrec]
    rw [← eval_replicate_map_getD (n * mbar) _ (Nat.cast : ℕ → ZMod (2 ^ w)) 0, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun l => ?_)
    ext i j
    dsimp only [Function.comp_apply, _root_.Matrix.of_apply]
    simp [finProdFinEquiv, add_comm, mul_comm]
  simp only [pptTrapGen, genTrap, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  rw [← hAbar_unif, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun abarList => ?_)
  dsimp only [Function.comp_apply]
  rw [← eval_replicate_trapdoor_eq mbar n w trapdoorBound, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun rList => ?_)
  dsimp only [Function.comp_apply]
  let out := assembleTrapGenOutput
    ⟨n, mbar, w, 2 ^ w, uniformPrec, trapdoorBound, encodeModMatrix H⟩ abarList rList
  have hAbar_eq : decodeModMatrix (2 ^ w) out.baseMatrix =
      _root_.Matrix.of fun (i : Fin n) (j : Fin mbar) =>
        (abarList.getD (i.val * mbar + j.val) 0 : ZMod (2 ^ w)) := by
    ext i j
    simp [decodeModMatrix, out, assembleTrapGenOutput,
      RowTable.entry_tabulate_of_lt _ i.isLt j.isLt]
  have hR_eq : decodeTrapdoorMatrix out.trapdoor =
      _root_.Matrix.of fun (j : Fin mbar) (p : Fin n × Fin w) =>
        rList.getD (j.val * (n * w) + (finProdFinEquiv p).val) 0 := by
    ext j p
    simp only [decodeTrapdoorMatrix, out, assembleTrapGenOutput, _root_.Matrix.of_apply]
    rw [RowTable.entry_tabulate_of_lt _ j.isLt (finProdFinEquiv p).isLt]
  change PMF.pure (taggedMatrix w (decodeModMatrix (2 ^ w) out.baseMatrix)
      (decodeTrapdoorMatrix out.trapdoor) H, decodeTrapdoorMatrix out.trapdoor) = _
  rw [hAbar_eq, hR_eq]

/-- Public-matrix regularity of `pptTrapGen` at `q = 2 ^ w`: within `lhlBound n mbar w` of exact
uniform on `Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))` (transposed `DualRegev`
orientation) for every `1 <= trapdoorBound`. -/
theorem closeTo_pptTrapGen_two_pow_publicMatrix_uniform {n mbar w uniformPrec trapdoorBound : ℕ}
    (hη : 1 ≤ trapdoorBound) (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    CloseTo
      ((ProbComp.eval (pptTrapGen
        ⟨n, mbar, w, 2 ^ w, uniformPrec, trapdoorBound, encodeModMatrix H⟩)).map
        fun out => (decodeModMatrix (r := n) (c := mbar + n * w) (2 ^ w) out.publicMatrix)ᵀ)
      (PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))))
      (lhlBound n mbar w) := by
  let eDual : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ≃
      _root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)) :=
    { toFun := fun A => (mpToModMatrix A)ᵀ
      invFun := fun M j c => M ((finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)).symm c) j
      left_inv := fun A => by ext j c; simp [mpToModMatrix]
      right_inv := fun M => by ext i j; simp [mpToModMatrix] }
  have hreg := (closeTo_genTrap_fst_uniform n mbar w hη H).map eDual
  rw [PMF.uniformOfFintype_map_equiv eDual] at hreg
  have hEq :
      ((ProbComp.eval (pptTrapGen
        ⟨n, mbar, w, 2 ^ w, uniformPrec, trapdoorBound, encodeModMatrix H⟩)).map
        fun out => (decodeModMatrix (r := n) (c := mbar + n * w) (2 ^ w) out.publicMatrix)ᵀ) =
      ((ProbComp.eval (genTrap n mbar w trapdoorBound H)).map Prod.fst).map eDual := by
    rw [← eval_pptTrapGen_two_pow_eq_genTrap n mbar w uniformPrec trapdoorBound H,
      PMF.map_comp, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun out hout => ?_
    supp_cases hout [pptTrapGen] with ⟨abarList, _, rList, _, rfl⟩
    have hmem := (assembleTrapGenOutput_spec mbar w Nat.one_le_two_pow H uniformPrec trapdoorBound
      abarList rList).2.2.2.2.2
    simp only [Function.comp_apply, eDual, hmem, taggedMatrixMod_two_pow]
    rfl
  rwa [hEq]

end PPTTrapGen

/-! ### Checked concrete quantitative `< 1` non-vacuity witnesses -/

/-- Concrete quantitative `< 1` non-vacuity witness for `mem_support_pptTrapGen` and
`closeTo_pptTrapGen_baseMatrix_uniform` at prime modulus `q = 5`, `n = 1`, `mbar = 2`, `w = 3`,
`uniformPrec = 3`, `trapdoorBound = 1`, and non-identity invertible tag `H = 2`: exhibits an
explicit nonzero supported output, instantiates `mem_support_pptTrapGen` on all supported outputs,
and proves the base-matrix `CloseTo` error `2 * (5 / 2 ^ 6) < 1`. -/
private example :
    let H : _root_.Matrix (Fin 1) (Fin 1) (ZMod 5) := fun _ _ => 2
    let inp : MPTrapGenInput := ⟨1, 2, 3, 5, 3, 1, encodeModMatrix H⟩
    ∃ out : MPTrapGenOutput,
      out ∈ (ProbComp.eval (pptTrapGen inp)).support ∧
      (∀ out' ∈ (ProbComp.eval (pptTrapGen inp)).support,
        let Abar : _root_.Matrix (Fin 1) (Fin 2) (ZMod 5) := decodeModMatrix 5 out'.baseMatrix
        let R : _root_.Matrix (Fin 2) (Fin 1 × Fin 3) ℤ := decodeTrapdoorMatrix out'.trapdoor
        (∀ j p, (R j p).natAbs ≤ 1) ∧
          decodeModMatrix 5 out'.publicMatrix = mpToModMatrix (taggedMatrixMod 5 3 Abar R H) ∧
          IsHTagTrapdoorMod 5 3 (taggedMatrixMod 5 3 Abar R H) R H) ∧
      CloseTo
        ((ProbComp.eval (pptTrapGen inp)).map
          fun o => decodeModMatrix (r := 1) (c := 2) 5 o.baseMatrix)
        (PMF.uniformOfFintype (_root_.Matrix (Fin 1) (Fin 2) (ZMod 5)))
        ((((1 * 2 : ℕ) : ℝ≥0) * ((5 : ℝ≥0) / (2 : ℝ≥0) ^ (3 + 3)) : ℝ≥0)) ∧
      (((1 * 2 : ℕ) : ℝ≥0) * ((5 : ℝ≥0) / (2 : ℝ≥0) ^ (3 + 3)) : ℝ≥0) < 1 := by
  intro H inp
  have hH : IsUnit H := ⟨⟨H, fun _ _ => 3, by decide, by decide⟩, rfl⟩
  let abarList : List ℕ := List.replicate (1 * 2) 2
  let rList : List ℤ := List.replicate (2 * (1 * 3)) 1
  have habar : abarList ∈ (ProbComp.eval (OracleComp.replicate (1 * 2)
      (ProbComp.sampleModNat (3 + 3) 5))).support :=
    (ProbComp.mem_support_replicate_iff _ _ _).mpr ⟨by simp [abarList], fun x hx => by
      rw [List.eq_of_mem_replicate hx, ProbComp.eval_sampleModNat, PMF.mem_support_map_iff]
      exact ⟨⟨2, by decide⟩, by simp, rfl⟩⟩
  have hr : rList ∈ (ProbComp.eval (OracleComp.replicate (2 * (1 * 3))
      (ProbComp.sampleCenteredBinomial 1))).support :=
    (ProbComp.mem_support_replicate_iff _ _ _).mpr ⟨by simp [rList], fun x hx =>
      (ProbComp.mem_support_sampleCenteredBinomial_iff 1 _).mpr (by
        rw [List.eq_of_mem_replicate hx]
        decide)⟩
  have hout :
      assembleTrapGenOutput inp abarList rList ∈ (ProbComp.eval (pptTrapGen inp)).support := by
    simp only [pptTrapGen, inp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨abarList, habar, rList, hr, rfl⟩
  refine ⟨assembleTrapGenOutput inp abarList rList, hout,
    fun _ hout' => mem_support_pptTrapGen (by decide) hH 3 1 hout',
    closeTo_pptTrapGen_baseMatrix_uniform H 3 1, ?_⟩
  rw [← NNReal.coe_lt_coe]
  norm_num

/-- Concrete quantitative `< 1` non-vacuity witness for
`closeTo_pptTrapGen_two_pow_publicMatrix_uniform` at `q = 2 ^ 2 = 4`, `n = 1`, `mbar = 8`, `w = 2`,
`uniformPrec = 0`, `trapdoorBound = 1`, and non-identity invertible tag `H = 3`: proves
public-matrix regularity in transposed (`DualRegev`) orientation with
`lhlBound 1 8 2 = 1 / 8 < 1`. -/
private example :
    let H : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) := fun _ _ => 3
    let inp : MPTrapGenInput := ⟨1, 8, 2, 2 ^ 2, 0, 1, encodeModMatrix H⟩
    CloseTo
      ((ProbComp.eval (pptTrapGen inp)).map
        fun out => (decodeModMatrix (r := 1) (c := 8 + 1 * 2) (2 ^ 2) out.publicMatrix)ᵀ)
      (PMF.uniformOfFintype (_root_.Matrix (Fin (8 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2))))
      (lhlBound 1 8 2) ∧
      lhlBound 1 8 2 < 1 := by
  intro H inp
  refine ⟨closeTo_pptTrapGen_two_pow_publicMatrix_uniform (by decide) H, ?_⟩
  rw [← NNReal.coe_lt_coe]
  simp only [lhlBound, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
    NNReal.coe_one, Real.coe_sqrt, NNReal.coe_pow]
  rw [show (2 : ℝ) ^ (2 * 1) / (2 : ℝ) ^ 8 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Cslib.Crypto.LWE.Trapdoor
