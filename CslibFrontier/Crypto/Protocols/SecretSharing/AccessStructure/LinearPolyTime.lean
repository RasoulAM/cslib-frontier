/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.EliminationPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import Batteries.Data.List.Scan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearEquivalence
import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Uniform Polynomial-Time LSSS and Threshold Formula Compilation

This module supplies uniform multi-tape Turing-machine bit-operation complexity certificates and
word-level implementations over prime fields `ZMod q` (and general `FieldOps.IsPolyTime` carriers)
as intermediate steps toward [BonehShoup2023], Section 22.5, Definition 22.20 (p. 976), and
Section 22.5.2 (pp. 977-984; Construction 22.2 on pp. 979-980, Theorem 22.13 on p. 980, and
Section 22.5.2.4, pp. 982-984, Theorem 22.16, statement p. 983, sketch/worked MSP pp. 983-984;
tracked in #5293 and #5684), not those theorems themselves:

* **Word-level prime-field LSSS (intermediate step toward [BonehShoup2023], Section 22.5,
  Definition 22.20 (p. 976), and Section 22.5.2 (pp. 977-984; Construction 22.2 on pp. 979-980
  and Theorem 22.13 on p. 980); #5293):** `linearShareWord` (`IsPPTOn` via
  `ProbComp.sampleModNat`, within total-variation distance `2⁻ⁿ` of `linearUniformAccessScheme`)
  and deterministic `Option`-returning `linearCombineWord` (`ComputableInPolyTime` via validated
  `WordMSP.recombinationWord?`, eliminating `Classical.choose` and returning `none` on empty,
  out-of-range, unauthorized, or shape-mismatched inputs), achieving exact modulo-`q`
  reconstruction on supported share profiles and `2 * 2⁻ⁿ` statistical privacy against
  unauthorized coalitions rather than Definition 22.20 / Theorem 22.13's exact equality of
  unauthorized-view distributions.
* **Deterministic uniform threshold formula compiler (intermediate step toward [BonehShoup2023],
  Section 22.5.2.4 (pp. 982-984), Theorem 22.16 (statement p. 983, sketch/worked MSP
  pp. 983-984); #5684):** `compileThresholdWord` deterministically validates gate bounds
  (`ThresholdFormula.IsValid`), leaf party bounds (`< numParties`), nontrivial field normalization
  (`ops.norm ops.one ≠ ops.norm ops.zero`), and distinct nonzero normalized Vandermonde nodes
  (equivalent to `2 ≤ q ∧ φ.maxFanin < q` over `FieldOps.zmodBinOps q`) before compiling monotone
  `ThresholdFormula ℕ` formulas (with unary leaf parties, thresholds, and arities via
  `encThresholdFormula`) in uniform `ComputableInPolyTime` over arbitrary `FieldOps.IsPolyTime`
  into `Option (WordMSP α)`. Whenever `compileThresholdWord` succeeds with `some w`, `w`
  represents `ThresholdFormula.toMonotoneSpanProgram` over any `FieldOps.RingLawful` commutative
  ring, with exact per-party row counts `φ.leafCountOf p`, total row count `φ.leafCount`, and
  total column bound `w.tailDim + 1 ≤ φ.leafCount`.
* **Derived threshold LSSS endpoints (`thresholdShareWord`, `thresholdCombineWord`):** compose
  `compileThresholdWord` with `linearShareWord` and `linearCombineWord` (also validating
  `secret < q` in `thresholdShareWord`), yielding uniform strict-PPT `Option`-valued sharing
  (`isPPTOn_thresholdShareWord`) and uniform polynomial-time `Option`-valued combining
  (`computableInPolyTime_thresholdCombineWord`,
  `computableInPolyTime_thresholdCombineWord_zmodBin`).
  Over any prime `q` (`[Fact q.Prime]`), `thresholdShareWord` is within total-variation distance
  `2⁻ⁿ` of `some ∘ encodeShares` applied to `linearUniformAccessScheme` on the compiled monotone
  span program whenever `φ.IsValid`, `φ.maxFanin < q`, and `secret < q`
  (`closeTo_thresholdShareWord_linearUniformAccessScheme`), returns `pure none` outside that
  domain (`thresholdShareWord_eq_pure_none_iff`, `none_notMem_support_thresholdShareWord_iff`),
  satisfies unconditional `2 * 2⁻ⁿ` statistical privacy for unauthorized coalitions
  (`φ.eval s ≠ true`) across all formulas `φ` and in-range secrets `m₀, m₁ < q`
  (`closeTo_view_thresholdShareWord_of_not_authorized`), recovers `some secret` on every supported
  `some sh` for authorized in-range coalitions (`thresholdCombineWord_thresholdShareWord_eq_some`),
  and returns `none` on unauthorized coalitions (`thresholdCombineWord_eq_none_of_not_authorized`).

## Scope

* Deterministic combining (`linearCombineWord`, `thresholdCombineWord`) and formula compilation
  (`compileThresholdWord`) hold uniformly over any `FieldOps.IsPolyTime` carrier with
  `[DecidableEq α]` (and specialize to binary `encNat` representations of prime fields `ZMod q`).
  Whenever `compileThresholdWord ops N φ.toNat = some w`, per-party and total row counts
  (`rowDim_compileThresholdWord`, `sum_rowDim_compileThresholdWord`) and the column bound
  (`tailDim_compileThresholdWord_add_one_le`) hold without extra formula-validity premises, and
  `representsMSP_compileThresholdWord` assumes `ops.RingLawful toRing`.
* Probabilistic sharing (`linearShareWord`, `thresholdShareWord`) uses `ProbComp.sampleModNat` over
  `ZMod q` (`[Fact q.Prime]`) with binary `encNat q`, giving `2⁻ⁿ` total-variation closeness to
  `linearUniformAccessScheme` and `2 * 2⁻ⁿ` statistical privacy (`CloseTo`) against unauthorized
  coalitions rather than Definition 22.20 / Theorem 22.13's exact equality of unauthorized views;
  infinite fields and non-monotone Boolean formulas with negation are outside scope.
* Formula validation (`ThresholdFormula.IsValid`, leaf bounds `< numParties`, `2 ≤ q`,
  `φ.maxFanin < q`) and canonical secret range (`secret < q`) are enforced dynamically by
  `compileThresholdWord` and `thresholdShareWord`, preventing Vandermonde evaluation-point
  wraparound (`node = 0` or colliding nodes) across every threshold gate (weakening Boneh-Shoup
  Theorem 22.16's `q > φ.leafCount` to `φ.maxFanin < q`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.linearShareWithKey`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.linearCombineWord`: deterministic and strict-PPT
  word-level LSSS sharing and validated `Option`-returning combining endpoints.
* `Cslib.Crypto.Protocols.SecretSharing.maskShares`,
  `Cslib.Crypto.Protocols.SecretSharing.encodeShares`: coalition share-masking and canonical word
  encoding of `LinearShare`.
* `Cslib.Crypto.Protocols.SecretSharing.FormulaToken`,
  `Cslib.Crypto.Protocols.SecretSharing.encFormulaToken`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toPostorder`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toPostorderList`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toNat`,
  `Cslib.Crypto.Protocols.SecretSharing.encThresholdFormula`: postorder threshold-formula
  serialization, finite-party embedding, and binary/unary encoding.
* `Cslib.Crypto.Protocols.SecretSharing.compileThresholdWord`: validated deterministic uniform
  postorder threshold-formula MSP compiler returning `Option (WordMSP α)`.
* `Cslib.Crypto.Protocols.SecretSharing.thresholdShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.thresholdCombineWord`: derived `Option`-returning
  threshold-formula word-level sharing and combining algorithms.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.closeTo_linearShareWord_linearUniformAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.closeTo_view_linearShareWord_of_not_accepts`: `2⁻ⁿ`
  closeness to `linearUniformAccessScheme` and `2 * 2⁻ⁿ` unauthorized-view statistical privacy for
  `linearShareWord`.
* `Cslib.Crypto.Protocols.SecretSharing.linearCombineWord_eq_none_of_nil`,
  `Cslib.Crypto.Protocols.SecretSharing.linearCombineWord_eq_none_of_mem_ge`,
  `Cslib.Crypto.Protocols.SecretSharing.linearCombineWord_eq_none_of_not_accepts`,
  `Cslib.Crypto.Protocols.SecretSharing.toField_linearCombineWord_linearShareWithKey`,
  `Cslib.Crypto.Protocols.SecretSharing.linearCombineWord_linearShareWord_eq_mod`: rejection
  soundness and algebraic / modulo-`q` reconstruction correctness of `linearCombineWord`.
* `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_linearShareWithKey`,
  `Cslib.Crypto.Protocols.SecretSharing.isPPTOn_linearShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_linearCombineWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_linearCombineWord_zmodBin`: uniform
  complexity certificates for word-level LSSS sharing and combining.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toPostorder_injective`: injectivity of
  postorder formula serialization.
* `Cslib.Crypto.Protocols.SecretSharing.compileThresholdWord_zmodBin_eq_none_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.compileThresholdWord_isSome_of_lawful`,
  `Cslib.Crypto.Protocols.SecretSharing.representsMSP_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.rowDim_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.sum_rowDim_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.tailDim_compileThresholdWord_add_one_le`,
  `Cslib.Crypto.Protocols.SecretSharing.allLt_compileThresholdWord`: validation domain, MSP
  representation, row/column dimensions, and modulo-`q` entry bound for `compileThresholdWord`.
* `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_toPostorder`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_maxFanin`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_compileThresholdWord_zmodBin`: uniform
  polynomial-time certificates for postorder serialization, fan-in, and `compileThresholdWord`.
* `Cslib.Crypto.Protocols.SecretSharing.isPPTOn_thresholdShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_thresholdCombineWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_thresholdCombineWord_zmodBin`: uniform
  strict-PPT and polynomial-time certificates for `thresholdShareWord` and `thresholdCombineWord`.
* `Cslib.Crypto.Protocols.SecretSharing.thresholdShareWord_eq_pure_none_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.none_notMem_support_thresholdShareWord_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.closeTo_thresholdShareWord_linearUniformAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.closeTo_view_thresholdShareWord_of_not_authorized`,
  `Cslib.Crypto.Protocols.SecretSharing.thresholdCombineWord_thresholdShareWord_eq_some`,
  `Cslib.Crypto.Protocols.SecretSharing.thresholdCombineWord_eq_none_of_not_authorized`: domain
  characterization, `2⁻ⁿ` closeness to `linearUniformAccessScheme`, unconditional `2 * 2⁻ⁿ`
  statistical privacy, exact authorized reconstruction, and unauthorized rejection for the
  compiled threshold LSSS.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5, Definition 22.20 (p. 976), and Section 22.5.2 (pp. 977-984;
  Construction 22.2 on pp. 979-980, Theorem 22.13 on p. 980, and Section 22.5.2.4, pp. 982-984,
  Theorem 22.16, statement p. 983, sketch/worked MSP pp. 983-984).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Circuits Cslib.Circuits.WordMSP
open Cslib.Probability Cslib.Probability.PMF Finset Turing.MultiTapeTM
open scoped Matrix ENNReal

/-! ### Word-level LSSS over prime fields `ZMod q` (step toward Theorem 22.13) -/

section WordLSSS

/-- Deterministic word-level LSSS sharing map for `w` over `ops`, given randomness list `k` and
secret `secret`. Computes party `i`'s row dot products against `secret :: k`. -/
@[expose] def linearShareWithKey {α : Type} (ops : FieldOps α) (w : WordMSP α)
    (k : List α) (secret : α) : List (List α) :=
  let key := secret :: (List.range w.tailDim).map fun j => k.getD j ops.zero
  w.partyRows.map fun mat => mat.map fun row => ops.dot row key

/-- Uniform strict-PPT word-level LSSS sharing over prime field `ZMod q` (step toward
[BonehShoup2023], Theorem 22.13): samples `w.tailDim` residues using `n + w.tailDim + q.size` fair
bits each via `ProbComp.sampleModNat` (yielding `2 * 2⁻ⁿ` statistical privacy) and evaluates
`linearShareWithKey (FieldOps.zmodBinOps q)`. -/
noncomputable def linearShareWord (n q : ℕ) (w : WordMSP ℕ) (secret : ℕ) :
    ProbComp (List (List ℕ)) :=
  (fun k => linearShareWithKey (FieldOps.zmodBinOps q) w k secret) <$>
    OracleComp.replicate w.tailDim (ProbComp.sampleModNat (n + w.tailDim + q.size) q)

/-- Deterministic validated word-level LSSS combiner (step toward `C` in [BonehShoup2023],
Theorems 22.13 and 22.14(a), pp. 980-981): verifies that `shares` has one entry per party of `w`
with matching coalition-member share dimensions and that `w.recombinationWord? ops coal` returns
`some recomb` (nontrivial `ops`, in-range party indices, and valid recombination weights summing
member rows to `e₁`), returning `some` of the normalized weighted share sum and `none` otherwise. -/
@[expose] def linearCombineWord {α : Type} [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) (shares : List (List α)) : Option α :=
  let idxs := (List.range w.partyRows.length).filter fun i => decide (i ∈ coal)
  if decide (shares.length = w.partyRows.length) &&
      idxs.all (fun i => decide ((shares.getD i []).length = (w.partyRows.getD i []).length)) then
    (w.recombinationWord? ops coal).map fun recomb =>
      ops.norm (idxs.foldl
        (fun acc i => ops.add acc (ops.dot (recomb.getD i []) (shares.getD i []))) ops.zero)
  else
    none

/-- Mask a word share vector to the coalition `coal` (replacing non-members' shares by `[]`). -/
@[expose] def maskShares (coal : List ℕ) (shares : List (List ℕ)) : List (List ℕ) :=
  shares.zipIdx.map fun p => if decide (p.2 ∈ coal) then p.1 else []

/-- Canonical encoding of typed `LinearShare P` vectors into word lists via `toNat`. -/
@[expose] def encodeShares {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (sh : (i : Fin N) → LinearShare P i) : List (List ℕ) :=
  List.ofFn fun i : Fin N => List.ofFn fun r : Fin (P.rowDim i) => toNat (sh i r)

private def encodeView {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (s : Finset (Fin N)) (v : (i : s) → LinearShare P i.val) :
    List (List ℕ) :=
  List.ofFn fun i : Fin N =>
    if h : i ∈ s then List.ofFn fun r : Fin (P.rowDim i) => toNat (v ⟨i, h⟩ r) else []

private theorem toField_getD_linearShareWithKey {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toRing : α → F} {N : ℕ} (h : ops.RingLawful toRing)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)}
    (hw : RepresentsMSP ops toRing w P) (k : List α) (secret : α) (p : Fin N) :
    ((linearShareWithKey ops w k secret).getD p.val []).length = P.rowDim p ∧
      ∀ r : Fin (P.rowDim p),
        toRing (((linearShareWithKey ops w k secret).getD p.val []).getD r.val ops.zero) =
          linearShare P (fun j => toRing (k.getD j.val ops.zero)) (toRing secret) p r := by
  let key := secret :: (List.range w.tailDim).map fun j => k.getD j ops.zero
  have hkey_len : key.length = P.tailDim + 1 := by simp [key, hw.tailDim_eq]
  have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
  have hrow_p := hw.rowDim_eq p
  rw [List.getD_eq_getElem _ _ hp] at hrow_p
  have hget_p : (linearShareWithKey ops w k secret).getD p.val [] =
      w.partyRows[p.val].map fun row => ops.dot row key := by
    dsimp only [linearShareWithKey]
    rw [List.getD_eq_getElem _ [] (by simpa using hp), List.getElem_map]
  refine ⟨by rw [hget_p, List.length_map, hrow_p], fun r => ?_⟩
  have hrw : r.val < w.partyRows[p.val].length := hrow_p.symm ▸ r.isLt
  rw [hget_p, List.getD_eq_getElem _ ops.zero (by simp [hrw]), List.getElem_map,
    h.toRing_dot _ _ ((Nat.min_le_right _ _).trans hkey_len.le), linearShare, Matrix.mulVec]
  refine congrArg₂ dotProduct (funext fun c => ?_) (funext fun c => Fin.cases (by simp [key])
    (fun j => by simp [key, hw.tailDim_eq]) c)
  have hent := hw.entry_eq p r c
  rwa [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hrw] at hent

private theorem linearShareWithKey_zmodBin_eq_encodeShares {q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (k : LinearKey P) (secret : ℕ) :
    linearShareWithKey (FieldOps.zmodBinOps q) w (List.ofFn fun j => (k j).val) secret =
      encodeShares P ZMod.val (linearShare P k (secret : ZMod q)) := by
  have hq : q.Prime := Fact.out
  have hkey (r : ℕ) (p : Fin N) (hr : r < P.rowDim p) :
      ((linearShareWithKey (FieldOps.zmodBinOps q) w
        (List.ofFn fun j => (k j).val) secret).getD p.val []).getD r 0 < q := by
    have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
    have hrow := hw.rowDim_eq p
    rw [List.getD_eq_getElem _ _ hp] at hrow
    have hrw : r < w.partyRows[p.val].length := hrow.symm ▸ hr
    dsimp only [linearShareWithKey]
    rw [List.getD_eq_getElem _ [] (by simpa using hp), List.getElem_map,
      List.getD_eq_getElem _ 0 (by simpa using hrw), List.getElem_map]
    exact FieldOps.zmodBinOps_dot_lt hq.pos _ _
  dsimp only [encodeShares]
  refine List.ext_getElem (by simp [linearShareWithKey, hw.partyRows_length])
    fun i hi _ => ?_
  have hiN : i < N := by simpa [linearShareWithKey, hw.partyRows_length] using hi
  let p : Fin N := ⟨i, hiN⟩
  have htp := toField_getD_linearShareWithKey FieldOps.zmodBinOps_ringLawful hw
    (List.ofFn fun j => (k j).val) secret p
  rw [← List.getD_eq_getElem _ [] hi, List.getElem_ofFn]
  refine List.ext_getElem (by simpa using htp.1) fun r hr _ => ?_
  have hrP : r < P.rowDim p := htp.1 ▸ hr
  rw [← List.getD_eq_getElem _ 0 hr, List.getElem_ofFn]
  have hcast := htp.2 ⟨r, hrP⟩
  simp only [List.getD_ofFn, ZMod.natCast_zmod_val] at hcast
  have hval := congrArg ZMod.val hcast
  exact (ZMod.val_natCast_of_lt (hkey r p hrP)).symm.trans hval

private theorem maskShares_encodeShares {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (sh : (i : Fin N) → LinearShare P i) :
    maskShares coal (encodeShares P toNat sh) = encodeView P toNat s fun i => sh i.val := by
  refine List.ext_getElem (by simp [maskShares, encodeShares, encodeView]) fun i hi _ => ?_
  have hiN : i < N := by simpa [maskShares, encodeShares] using hi
  simp only [maskShares, encodeShares, encodeView, List.getElem_map, List.getElem_zipIdx,
    Nat.zero_add, List.getElem_ofFn]
  by_cases his : (⟨i, hiN⟩ : Fin N) ∈ s
  · rw [ite_eq_left (by simp [decide_eq_true ((hcoal ⟨i, hiN⟩).2 his)]), dite_eq_left his]
  · rw [ite_eq_right (by simp [decide_eq_false (mt (hcoal ⟨i, hiN⟩).1 his)]), dite_eq_right his]

/-- Intermediate statistical closeness step toward [BonehShoup2023], Theorem 22.13 (p. 980): over
any prime field `ZMod q`, `linearShareWord n q w secret` is within total-variation distance `2⁻ⁿ`
of the ideal `linearUniformAccessScheme P` distribution (yielding `2 * 2⁻ⁿ` statistical privacy
rather than Theorem 22.13's exact equality of unauthorized views). -/
theorem closeTo_linearShareWord_linearUniformAccessScheme {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P) (secret : ℕ) :
    CloseTo
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (secret : ZMod q)).map (encodeShares P ZMod.val))
      (ProbComp.eval (linearShareWord n q w secret)) ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hrep := ProbComp.closeTo_replicate_sampleModNat_add_size w.tailDim n q
  rw [one_div, ENNReal.inv_pow] at hrep
  have hmap := hrep.map (fun k => linearShareWithKey (FieldOps.zmodBinOps q) w k secret)
  rw [PMF.map_comp] at hmap
  rw [linearShareWord, ProbComp.eval_map]
  have hid :
      ((uniformOfFintype (Fin w.tailDim → ZMod q)).map
        fun v => linearShareWithKey (FieldOps.zmodBinOps q) w (List.ofFn fun j => (v j).val)
          secret) =
        ((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
          (secret : ZMod q)).map (encodeShares P ZMod.val) := by
    let e : (Fin w.tailDim → ZMod q) ≃ LinearKey P :=
      Equiv.piCongrLeft' (fun _ => ZMod q) (Fin.castOrderIso hw.tailDim_eq).toEquiv
    rw [AccessScheme.shareDist, PMF.map_comp]
    simp only [linearUniformAccessScheme, AccessScheme.monoSources, linearAccessScheme,
      Function.comp_def]
    relabel_uniform e.symm with k
    have hek : List.ofFn (fun j => (e.symm k j).val) =
        List.ofFn (fun j : Fin P.tailDim => (k j).val) :=
      List.ext_getElem (by simp [hw.tailDim_eq]) fun j hj _ => by simp [e, hw.tailDim_eq]
    rw [hek]
    exact (linearShareWithKey_zmodBin_eq_encodeShares hw k secret).symm
  simpa only [Function.comp_def, hid] using hmap

/-- Intermediate statistical privacy step toward [BonehShoup2023], Theorem 22.13 (p. 980): for
every unauthorized coalition `s`, the masked views of any two secrets are within statistical
distance `2 * 2⁻ⁿ` (statistical privacy rather than Definition 22.20 / Theorem 22.13's exact
equality of unauthorized views). -/
theorem closeTo_view_linearShareWord_of_not_accepts {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : ¬ P.Accepts s) (m₀ m₁ : ℕ) :
    CloseTo
      ((ProbComp.eval (linearShareWord n q w m₀)).map (maskShares coal))
      ((ProbComp.eval (linearShareWord n q w m₁)).map (maskShares coal))
      (2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
  have h₀ := ((closeTo_linearShareWord_linearUniformAccessScheme (n := n) hw m₀).map
    (maskShares coal)).symm
  have h₁ := (closeTo_linearShareWord_linearUniformAccessScheme (n := n) hw m₁).map
    (maskShares coal)
  have hfactor (m : ℕ) :
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) =
      ((linearUniformAccessScheme P).viewDist (uniformOfFintype (LinearKey P)) s
        (m : ZMod q)).map (encodeView P ZMod.val s) := by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext k
    exact maskShares_encodeShares P ZMod.val coal s hcoal _
  have hideal :
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m₀ : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) =
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m₁ : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) := by
    rw [hfactor m₀, hfactor m₁,
      (linearUniformAccessScheme P).viewDist_eq_of_not_authorized (Set.mem_singleton_self _) hs
        (m₀ : ZMod q) (m₁ : ZMod q)]
  simpa only [two_mul] using h₀.trans (hideal ▸ h₁)

/-- `linearCombineWord` unconditionally rejects the empty coalition `[]`. -/
theorem linearCombineWord_eq_none_of_nil {α : Type} [DecidableEq α] (ops : FieldOps α)
    (w : WordMSP α) (shares : List (List α)) :
    linearCombineWord ops w [] shares = none := by
  dsimp only [linearCombineWord]
  split_ifs
  · rw [WordMSP.recombinationWord?_eq_none_of_nil]
    rfl
  · rfl

/-- `linearCombineWord` unconditionally rejects any coalition with an out-of-range party index
`i ≥ w.partyRows.length`. -/
theorem linearCombineWord_eq_none_of_mem_ge {α : Type} [DecidableEq α] (ops : FieldOps α)
    (w : WordMSP α) {coal : List ℕ} {i : ℕ} (hi : i ∈ coal) (hge : w.partyRows.length ≤ i)
    (shares : List (List α)) :
    linearCombineWord ops w coal shares = none := by
  dsimp only [linearCombineWord]
  split_ifs
  · rw [WordMSP.recombinationWord?_eq_none_of_mem_ge ops w hi hge]
    rfl
  · rfl

/-- `linearCombineWord` rejects every unauthorized coalition (`¬ P.Accepts s`) over any lawful
`ops`, regardless of the supplied share profile. -/
theorem linearCombineWord_eq_none_of_not_accepts {α : Type} {F : Type*} [Field F]
    [DecidableEq α] {ops : FieldOps α} {toField : α → F} {q N : ℕ}
    (h : ops.Lawful toField q) {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)}
    (hw : RepresentsMSP ops toField w P) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (hs : ¬ P.Accepts s)
    (shares : List (List α)) :
    linearCombineWord ops w coal shares = none := by
  dsimp only [linearCombineWord]
  split_ifs
  · rw [(WordMSP.recombinationWord?_eq_none_iff h hw coal s hcoal).2 (Or.inr hs)]
    rfl
  · rfl

/-- **Correctness of word-level combining** over any lawful `ops`: for any accepted in-range
coalition `s`, `linearCombineWord` returns `some v` with `toField v = toField secret` on
`linearShareWithKey` shares. -/
theorem toField_linearCombineWord_linearShareWithKey {α : Type} {F : Type*} [Field F]
    [DecidableEq α] {ops : FieldOps α} {toField : α → F} {q N : ℕ}
    (h : ops.Lawful toField q) {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)}
    (hw : RepresentsMSP ops toField w P) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (hcoal_lt : ∀ i ∈ coal, i < N)
    (hs : P.Accepts s) (k : List α) (secret : α) :
    ∃ v, linearCombineWord ops w coal (linearShareWithKey ops w k secret) = some v ∧
      toField v = toField secret := by
  classical
  have hrec := toField_recombinationWord h hw coal s hcoal
  have hrecSome : w.recombinationWord? ops coal = some (w.recombinationWord ops coal) :=
    (WordMSP.recombinationWord?_eq_some_iff h hw coal s hcoal).2 ⟨hcoal_lt, hs⟩
  have hshOk :
      (decide ((linearShareWithKey ops w k secret).length = w.partyRows.length) &&
        ((List.range w.partyRows.length).filter fun i => decide (i ∈ coal)).all fun i =>
          decide (((linearShareWithKey ops w k secret).getD i []).length =
            (w.partyRows.getD i []).length)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter,
      List.mem_range]
    refine ⟨by simp [linearShareWithKey], fun i hi => ?_⟩
    dsimp only [linearShareWithKey]
    rw [List.getD_eq_getElem _ [] (by simpa using hi.1), List.getElem_map, List.length_map,
      List.getD_eq_getElem _ [] hi.1]
  let kF : LinearKey P := fun j => toField (k.getD j.val ops.zero)
  refine ⟨ops.norm (((List.range w.partyRows.length).filter fun i => decide (i ∈ coal)).foldl
      (fun acc i => ops.add acc (ops.dot ((w.recombinationWord ops coal).getD i [])
        ((linearShareWithKey ops w k secret).getD i []))) ops.zero),
    by simp only [linearCombineWord, hshOk, ↓reduceIte, hrecSome, Option.map_some], ?_⟩
  rw [h.toRing_norm, hw.partyRows_length,
    WordMSP.toRing_foldl_coal_eq_sum h.toRingLawful coal s hcoal _
      (fun p => P.recombination s p.val ⬝ᵥ linearShare P kF (toField secret) p.val) (fun p => ?_)]
  · exact sum_recombination_dotProduct_linearShare P hs kF (toField secret)
  · have hsh := toField_getD_linearShareWithKey h.toRingLawful hw k secret p.val
    have hmin : min ((w.recombinationWord ops coal).getD p.val.val []).length
        ((linearShareWithKey ops w k secret).getD p.val.val []).length ≤ P.rowDim p.val := by
      rw [(hrec.2 p.val).1, hsh.1, min_self]
    rw [h.toRingLawful.toRing_dot _ _ hmin]
    exact congrArg₂ dotProduct (funext fun r => (hrec.2 p.val).2 r) (funext hsh.2)

/-- **End-to-end correctness of word-level `ZMod q` LSSS**: for every prime `q`, accepted in-range
coalition `s`, and share profile `sh` supported by `linearShareWord n q w secret`,
`linearCombineWord` returns `some (secret % q)`. -/
theorem linearCombineWord_linearShareWord_eq_mod {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hcoal_lt : ∀ i ∈ coal, i < N) (hs : P.Accepts s) (secret : ℕ) {sh : List (List ℕ)}
    (hsh : sh ∈ (ProbComp.eval (linearShareWord n q w secret)).support) :
    linearCombineWord (FieldOps.zmodBinOps q) w coal sh = some (secret % q) := by
  have hq : q.Prime := Fact.out
  rw [linearShareWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hsh
  rcases hsh with ⟨k, _, rfl⟩
  obtain ⟨v, hv, hcast⟩ := toField_linearCombineWord_linearShareWithKey
    (FieldOps.zmodBinOps_lawful (p := q)) hw coal s hcoal hcoal_lt hs k secret
  have hlt : v < q := by
    dsimp only [linearCombineWord] at hv
    split_ifs at hv
    cases hrec : w.recombinationWord? (FieldOps.zmodBinOps q) coal with
    | none => simp [hrec] at hv
    | some _ =>
      simp only [hrec, Option.map_some, Option.some.injEq] at hv
      rw [← hv]
      exact FieldOps.zmodBinOps_norm_lt hq.pos _
  have heq : v = secret % q := by
    simpa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] using congrArg ZMod.val hcast
  exact hv.trans (congrArg some heq)

section WordLSSSPolyTime

open ComputableInPolyTime

/-- Uniform polynomial-time certificate for `linearShareWithKey`. -/
theorem computableInPolyTime_linearShareWithKey {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {k : γ → List α} {secret : γ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hk : ComputableInPolyTime k encIn (encList encα))
    (hsec : ComputableInPolyTime secret encIn encα) :
    ComputableInPolyTime (fun x => linearShareWithKey (ops (s x)) (w x) (k x) (secret x))
      encIn (encWordMatrix encα) := by
  dsimp only [encWordMatrix]
  have hkey_elem : ComputableInPolyTime (fun p : γ × ℕ => (k p.1).getD p.2 (ops (s p.1)).zero)
      (encProd encIn encUnary) encα :=
    listGetD_dyn (hk.comp (fst encIn encUnary)) (snd encIn encUnary)
      ((h.zero hs).comp (fst encIn encUnary))
  have _ := hkey_elem
  have hkey : ComputableInPolyTime (fun x => secret x :: (List.range (w x).tailDim).map fun j =>
      (k x).getD j (ops (s x)).zero) encIn (encList encα) := by
    realize_ppt
  have hdot : ComputableInPolyTime
      (fun p : (γ × List (List α)) × List α =>
        (ops (s p.1.1)).dot p.2
          (secret p.1.1 :: (List.range (w p.1.1).tailDim).map fun j =>
            (k p.1.1).getD j (ops (s p.1.1)).zero))
      (encProd (encProd encIn (encList (encList encα))) (encList encα)) encα :=
    h.dot (hs.comp ((fst _ _).comp (fst _ _))) (snd _ _) (hkey.comp ((fst _ _).comp (fst _ _)))
  have _ := hdot
  unfold linearShareWithKey
  realize_ppt

/-- Compositional uniform strict-PPT sharing certificate (intermediate step toward [BonehShoup2023],
Theorem 22.13, p. 980; #5293): `linearShareWord` over `ZMod q` runs in uniform strict
probabilistic polynomial time on computed `n` (unary), `q` (binary), `w` (`encWordMSP`), and
`secret` (binary), yielding `2 * 2⁻ⁿ` statistical privacy rather than exact view equality. -/
@[fun_prop]
theorem isPPTOn_linearShareWord {γ : Type} {encIn : γ ↪ List Bool}
    {n q : γ → ℕ} {w : γ → WordMSP ℕ} {secret : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hsec : ComputableInPolyTime secret encIn encNat) :
    IsPPTOn encIn (encWordMatrix encNat)
      (fun x => linearShareWord (n x) (q x) (w x) (secret x)) := by
  unfold linearShareWord
  exact ((isPPTOn_sampleModNat (by realize_ppt) hq).replicate (by realize_ppt)).map_with
    (computableInPolyTime_linearShareWithKey FieldOps.zmodBinOps_isPolyTime
      (hq.comp (fst _ _)) (hw.comp (fst _ _)) (snd _ _) (hsec.comp (fst _ _)))

/-- Uniform polynomial-time combining certificate (intermediate step toward [BonehShoup2023],
Theorem 22.13, p. 980; #5293): `linearCombineWord` is polynomial-time over any
`FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_linearCombineWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ} {sh : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encα)) :
    ComputableInPolyTime (fun x => linearCombineWord (ops (s x)) (w x) (coal x) (sh x))
      encIn (encOption encα) := by
  dsimp only [encWordMatrix] at hsh
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  let E := encProd encIn (encList (encList encα))
  let B' (p : γ × List (List α)) := B (s p.1) + (encα (ops (s p.1)).zero).length
  have hsE : ComputableInPolyTime (fun p : γ × List (List α) => s p.1) E encπ :=
    hs.comp (fst encIn _)
  have hidxs : ComputableInPolyTime
      (fun x => (List.range (w x).partyRows.length).filter fun i => decide (i ∈ coal x))
      encIn (encList encUnary) := by
    realize_ppt
  have hshOk : ComputableInPolyTime (fun x =>
      decide ((sh x).length = (w x).partyRows.length) &&
        ((List.range (w x).partyRows.length).filter fun i => decide (i ∈ coal x)).all
          fun i => decide (((sh x).getD i []).length = ((w x).partyRows.getD i []).length))
      encIn encBool := by
    realize_ppt
  have hstep : ComputableInPolyTime
      (fun q : ((γ × List (List α)) × α) × ℕ => (ops (s q.1.1.1)).add q.1.2
        ((ops (s q.1.1.1)).dot (q.1.1.2.getD q.2 []) ((sh q.1.1.1).getD q.2 [])))
      (encProd (encProd E encα) encUnary) encα :=
    h.add (hsE.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _))
      (h.dot (hsE.comp ((fst _ _).comp (fst _ _))) (by dsimp only [E]; realize_ppt)
        (by dsimp only [E]; realize_ppt))
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encα) (par := fun p : γ × List (List α) => p)
    (list := fun p : γ × List (List α) =>
      (List.range (w p.1).partyRows.length).filter fun i => decide (i ∈ coal p.1))
    (init := fun p : γ × List (List α) => (ops (s p.1)).zero)
    (step := fun p acc i => (ops (s p.1)).add acc
      ((ops (s p.1)).dot (p.2.getD i []) ((sh p.1).getD i [])))
    id' (hidxs.comp (fst encIn _)) (h.zero hsE) hstep
    (fun p _ acc => (encα acc).length ≤ B' p) (fun _ => Nat.le_add_left _ _)
    (fun p _ _ _ _ _ => (hadd_le (s p.1) _ _).trans (Nat.le_add_right _ _))
    (size := B') ((hB.comp hsE.polyBounded_length).add (h.zero hsE).polyBounded_length)
    (fun _ _ _ _ hacc => hacc)).1
  have hmap := optionMapWithInput (encB := encWordMatrix encα)
    (f := fun x recomb => (ops (s x)).norm (((List.range (w x).partyRows.length).filter
      fun i => decide (i ∈ coal x)).foldl (fun acc i => (ops (s x)).add acc
        ((ops (s x)).dot (recomb.getD i []) ((sh x).getD i []))) (ops (s x)).zero))
    (computableInPolyTime_recombinationWord? h hs hw hcoal) (h.norm hsE hfold)
  simpa only [linearCombineWord] using ComputableInPolyTime.ite hshOk hmap (const none)

/-- Uniform binary polynomial-time combining certificate over `ZMod q` (`FieldOps.zmodBinOps`). -/
@[fun_prop]
theorem computableInPolyTime_linearCombineWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ} {sh : γ → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encNat)) :
    ComputableInPolyTime (fun x =>
        linearCombineWord (FieldOps.zmodBinOps (q x)) (w x) (coal x) (sh x))
      encIn (encOption encNat) :=
  computableInPolyTime_linearCombineWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal hsh

end WordLSSSPolyTime

end WordLSSS

/-! ### Deterministic uniform threshold formula compiler (step toward Theorem 22.16; #5684) -/

section ThresholdFormulaCompiler

/-- Postorder instruction token for serializing `ThresholdFormula ℕ`: either a leaf party index
(`isGate = false`, `arg1 = p`) or a threshold gate (`isGate = true`, `arg1 = k`, `arg2 = m`). -/
structure FormulaToken where
  /-- `false` for a leaf party, `true` for a threshold gate. -/
  isGate : Bool
  /-- Party label for a leaf, or threshold `k` for a gate. -/
  arg1 : ℕ
  /-- Unused (`0`) for a leaf, or child arity `m` for a gate. -/
  arg2 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary-compatible framed encoding of `FormulaToken` with unary party/threshold/arity. -/
enc_structure encFormulaToken : FormulaToken where
  isGate : encBool,
  arg1 : encUnary,
  arg2 : encUnary

namespace ThresholdFormula

mutual

/-- Postorder linearization of a `ThresholdFormula ℕ`. -/
@[expose] def toPostorder : ThresholdFormula ℕ → List FormulaToken
  | .leaf p => [{ isGate := false, arg1 := p, arg2 := 0 }]
  | .threshold k args =>
    toPostorderList args ++ [{ isGate := true, arg1 := k, arg2 := args.length }]

/-- Helper linearizing a list of child threshold formulas in order. -/
@[expose] def toPostorderList : List (ThresholdFormula ℕ) → List FormulaToken
  | [] => []
  | c :: cs => c.toPostorder ++ toPostorderList cs

end

private def parsePostorder :
    List (ThresholdFormula ℕ) → List FormulaToken → Option (List (ThresholdFormula ℕ))
  | stk, [] => some stk
  | stk, tok :: rest =>
    if tok.isGate then
      if tok.arg2 ≤ stk.length then
        parsePostorder (.threshold tok.arg1 (stk.take tok.arg2).reverse :: stk.drop tok.arg2) rest
      else
        none
    else
      parsePostorder (.leaf tok.arg1 :: stk) rest

private theorem parsePostorder_toPostorder_append (φ : ThresholdFormula ℕ)
    (stk : List (ThresholdFormula ℕ)) (rest : List FormulaToken) :
    parsePostorder stk (φ.toPostorder ++ rest) = parsePostorder (φ :: stk) rest := by
  induction φ using ThresholdFormula.recOn' generalizing stk rest with
  | leaf p => rfl
  | threshold k args ih =>
    have hlist (xs acc : List (ThresholdFormula ℕ)) (rest' : List FormulaToken)
        (hih : ∀ c ∈ xs, ∀ s r, parsePostorder s (c.toPostorder ++ r) = parsePostorder (c :: s) r) :
        parsePostorder acc (toPostorderList xs ++ rest') =
          parsePostorder (xs.reverse ++ acc) rest' := by
      induction xs generalizing acc with
      | nil => rfl
      | cons c cs ihcs =>
        rw [toPostorderList]
        simp only [List.append_assoc, List.reverse_cons, List.singleton_append]
        rw [hih c (by simp), ihcs (c :: acc) (fun x hx => hih x (by simp [hx]))]
    simp only [toPostorder, List.append_assoc, List.singleton_append]
    rw [hlist args stk (({ isGate := true, arg1 := k, arg2 := args.length } : FormulaToken) :: rest)
      ih]
    simp [parsePostorder, List.length_reverse]

/-- `ThresholdFormula.toPostorder` is injective (uniquely parsable). -/
theorem toPostorder_injective : Function.Injective toPostorder := by
  intro φ₁ φ₂ h
  have hparse : parsePostorder [] φ₁.toPostorder = parsePostorder [] φ₂.toPostorder := by rw [h]
  have h1 : parsePostorder [] φ₁.toPostorder = some [φ₁] := by
    simpa [parsePostorder] using parsePostorder_toPostorder_append φ₁ [] []
  have h2 : parsePostorder [] φ₂.toPostorder = some [φ₂] := by
    simpa [parsePostorder] using parsePostorder_toPostorder_append φ₂ [] []
  rw [h1, h2] at hparse
  simpa using hparse

/-- Embed a finite-party `ThresholdFormula (Fin N)` into `ThresholdFormula ℕ` via `Fin.val`. -/
@[expose] def toNat {N : ℕ} : ThresholdFormula (Fin N) → ThresholdFormula ℕ
  | .leaf p => .leaf p.val
  | .threshold k args => .threshold k (args.map toNat)

@[simp]
private theorem toPostorder_foldl_maxFanin (φ : ThresholdFormula ℕ) :
    φ.toPostorder.foldl (fun acc tok => max acc (if tok.isGate then tok.arg2 else 0)) 0 =
      φ.maxFanin := by
  let arity (tok : FormulaToken) : ℕ := if tok.isGate then tok.arg2 else 0
  have hassoc (ns : List ℕ) (a : ℕ) : ns.foldl max a = max a (ns.foldl max 0) := by
    nth_rw 1 [← Nat.max_zero a]
    exact List.foldl_assoc (l := ns)
  rw [← List.foldl_map (f := arity)]
  induction φ using ThresholdFormula.recOn' with
  | leaf p => rfl
  | threshold k args ih =>
    have hlist : ∀ xs : List (ThresholdFormula ℕ),
        (∀ c ∈ xs, (c.toPostorder.map arity).foldl max 0 = c.maxFanin) →
          ((toPostorderList xs).map arity).foldl max 0 = maxFaninList xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons c cs ihcs =>
        rw [toPostorderList, List.map_append, List.foldl_append, hassoc, hxs c (by simp),
          ihcs (fun x hx => hxs x (by simp [hx])), maxFaninList]
    rw [toPostorder, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
      List.foldl_nil, hlist args ih, maxFanin]
    simp [arity, max_comm]

end ThresholdFormula

/-- Canonical framed postorder encoding of `ThresholdFormula ℕ` using unary (`encUnary`) leaf
party indices, gate thresholds, and gate arities via `encList encFormulaToken`. -/
@[expose] def encThresholdFormula : ThresholdFormula ℕ ↪ List Bool where
  toFun φ := encList encFormulaToken φ.toPostorder
  inj' := (encList encFormulaToken).injective.comp ThresholdFormula.toPostorder_injective

section WordCompilerDefs

private def ofPartyWord {α : Type} (ops : FieldOps α) (numParties p : ℕ) : WordMSP α where
  tailDim := 0
  partyRows := (List.range numParties).map fun q => if q = p then [[ops.one]] else []

private def thresholdComposeRow {α : Type} (ops : FieldOps α) (k : ℕ) (pts : List α)
    (offsets : List ℕ) (totalSubTail idx : ℕ) (subw : WordMSP α) (row : List α) : List α :=
  ops.norm (row.getD 0 ops.zero) ::
    ((((List.range (k - 1)).map fun j => ops.pow (pts.getD idx ops.zero) (j + 1)).map
      fun pv => ops.mul (row.getD 0 ops.zero) pv) ++
    List.replicate (offsets.getD idx 0) ops.zero ++
    ((List.range subw.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)) ++
    List.replicate (totalSubTail - offsets.getD idx 0 - subw.tailDim) ops.zero)

private def thresholdComposeWord {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) : WordMSP α :=
  let subTails := subs.map WordMSP.tailDim
  let offsets := subTails.partialSums.dropLast
  let totalSubTail := subTails.sum
  { tailDim := (k - 1) + totalSubTail
    partyRows := (List.range numParties).map fun q =>
      subs.zipIdx.flatMap fun sm =>
        (sm.1.partyRows.getD q []).map
          (thresholdComposeRow ops k pts offsets totalSubTail sm.2 sm.1) }

private def compilePostorderStep {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (stk : List (WordMSP α)) (tok : FormulaToken) : List (WordMSP α) :=
  if tok.isGate then
    thresholdComposeWord ops numParties tok.arg1 pts (stk.take tok.arg2).reverse ::
      stk.drop tok.arg2
  else
    ofPartyWord ops numParties tok.arg1 :: stk

private def compilePostorder {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (tokens : List FormulaToken) : List (WordMSP α) :=
  tokens.foldl (compilePostorderStep ops numParties pts) []

private def validFormulaTokens (numParties : ℕ) (tokens : List FormulaToken) : Bool :=
  tokens.all fun tok =>
    if tok.isGate then decide (1 ≤ tok.arg1 ∧ tok.arg1 ≤ tok.arg2)
    else decide (tok.arg1 < numParties)

private def validEvalNodes {α : Type} [DecidableEq α] (ops : FieldOps α) (m : ℕ) : Bool :=
  let z0 := ops.norm ops.zero
  let normPts := (List.range m).map fun i => ops.norm (ops.node (i + 1))
  decide (ops.norm ops.one ≠ z0) &&
    normPts.all (fun x => decide (x ≠ z0)) &&
    decide normPts.Nodup

/-- Validated deterministic word-level threshold formula MSP compiler (intermediate step toward
[BonehShoup2023], Section 22.5.2.4 (pp. 982-984), Theorem 22.16 (statement p. 983,
sketch/worked MSP pp. 983-984); #5684): checks gate validity (`ThresholdFormula.IsValid`), leaf
party bounds (`< numParties`), nontrivial field normalization (`ops.norm ops.one ≠ ops.norm
ops.zero`), and pairwise distinct nonzero normalized evaluation nodes `ops.node (i + 1)`
(`i < φ.maxFanin`), returning `some` of the compiled `WordMSP α` over `numParties` parties and
`none` otherwise. -/
def compileThresholdWord {α : Type} [DecidableEq α] (ops : FieldOps α) (numParties : ℕ)
    (φ : ThresholdFormula ℕ) : Option (WordMSP α) :=
  let tokens := φ.toPostorder
  if validFormulaTokens numParties tokens && validEvalNodes ops φ.maxFanin then
    let pts := (List.range φ.maxFanin).map fun i => ops.node (i + 1)
    some ((compilePostorder ops numParties pts tokens).headD ⟨0, []⟩)
  else
    none

private def compileThresholdWordRec {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) : ThresholdFormula ℕ → WordMSP α
  | .leaf p => ofPartyWord ops numParties p
  | .threshold k args =>
    thresholdComposeWord ops numParties k pts
      (args.map (compileThresholdWordRec ops numParties pts))

end WordCompilerDefs

section ThresholdFormulaCorrectness

private theorem compilePostorderStep_append {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (φ : ThresholdFormula ℕ) (stk : List (WordMSP α)) (rest : List FormulaToken) :
    (φ.toPostorder ++ rest).foldl (compilePostorderStep ops numParties pts) stk =
      rest.foldl (compilePostorderStep ops numParties pts)
        (compileThresholdWordRec ops numParties pts φ :: stk) := by
  induction φ using ThresholdFormula.recOn' generalizing stk rest with
  | leaf p => simp [ThresholdFormula.toPostorder, compilePostorderStep, compileThresholdWordRec]
  | threshold k args ih =>
    have hlist (xs : List (ThresholdFormula ℕ)) (acc : List (WordMSP α))
        (rest' : List FormulaToken)
        (hih : ∀ c ∈ xs, ∀ s r,
          (c.toPostorder ++ r).foldl (compilePostorderStep ops numParties pts) s =
            r.foldl (compilePostorderStep ops numParties pts)
              (compileThresholdWordRec ops numParties pts c :: s)) :
        (ThresholdFormula.toPostorderList xs ++ rest').foldl
            (compilePostorderStep ops numParties pts) acc =
          rest'.foldl (compilePostorderStep ops numParties pts)
            ((xs.map (compileThresholdWordRec ops numParties pts)).reverse ++ acc) := by
      induction xs generalizing acc with
      | nil => simp [ThresholdFormula.toPostorderList]
      | cons c cs ihcs =>
        simp only [ThresholdFormula.toPostorderList, List.append_assoc, List.map_cons,
          List.reverse_cons, List.singleton_append]
        rw [hih c (by simp), ihcs (compileThresholdWordRec ops numParties pts c :: acc)
          (fun x hx => hih x (by simp [hx]))]
    simp only [ThresholdFormula.toPostorder, List.append_assoc, List.singleton_append]
    rw [hlist args stk ({ isGate := true, arg1 := k, arg2 := args.length } :: rest) ih]
    simp [compilePostorderStep, compileThresholdWordRec, List.length_reverse]

private theorem compilePostorder_headD_eq_rec {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (φ : ThresholdFormula ℕ) :
    (compilePostorder ops numParties pts φ.toPostorder).headD ⟨0, []⟩ =
      compileThresholdWordRec ops numParties pts φ := by
  unfold compilePostorder
  simpa using congrArg (fun l => l.headD ⟨0, []⟩)
    (compilePostorderStep_append ops numParties pts φ [] [])

private theorem validFormulaTokens_toPostorder_toNat {N : ℕ} (φ : ThresholdFormula (Fin N)) :
    validFormulaTokens N φ.toNat.toPostorder = true ↔ φ.IsValid := by
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    simp [validFormulaTokens, ThresholdFormula.toNat, ThresholdFormula.toPostorder,
      ThresholdFormula.IsValid, ThresholdFormula.isValidBool, p.isLt]
  | threshold k args ih =>
    have hlist : ∀ xs : List (ThresholdFormula (Fin N)),
        (∀ c ∈ xs, validFormulaTokens N c.toNat.toPostorder = true ↔ c.IsValid) →
          (validFormulaTokens N (ThresholdFormula.toPostorderList (xs.map ThresholdFormula.toNat)) =
            true ↔ ∀ c ∈ xs, c.IsValid) := by
      intro xs hxs
      induction xs with
      | nil => simp [validFormulaTokens, ThresholdFormula.toPostorderList]
      | cons c cs ihcs =>
        simp only [List.map_cons, ThresholdFormula.toPostorderList, validFormulaTokens,
          List.all_append, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
        exact and_congr (hxs c (by simp)) (ihcs fun x hx => hxs x (by simp [hx]))
    simp only [ThresholdFormula.toNat, ThresholdFormula.toPostorder, validFormulaTokens,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, List.length_map,
      Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq, ThresholdFormula.isValid_threshold_iff]
    rw [← validFormulaTokens, hlist args ih]
    tauto

private theorem maxFanin_toNat {N : ℕ} (φ : ThresholdFormula (Fin N)) :
    φ.toNat.maxFanin = φ.maxFanin := by
  induction φ using ThresholdFormula.recOn' with
  | leaf _ => simp [ThresholdFormula.toNat, ThresholdFormula.maxFanin]
  | threshold k args ih =>
    have hl : ThresholdFormula.maxFaninList (args.map ThresholdFormula.toNat) =
        ThresholdFormula.maxFaninList args := by
      induction args with
      | nil => rfl
      | cons c cs ihcs =>
        simp only [List.map_cons, ThresholdFormula.maxFaninList, ih c (by simp),
          ihcs (fun x hx => ih x (by simp [hx]))]
    simp [ThresholdFormula.toNat, ThresholdFormula.maxFanin, hl]

private theorem validEvalNodes_zmodBinOps_iff (q m : ℕ) :
    validEvalNodes (FieldOps.zmodBinOps q) m = true ↔ 2 ≤ q ∧ m < q := by
  simp only [validEvalNodes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp only [FieldOps.zmodBinOps, FieldOps.zmodOps, id_eq, Nat.zero_mod]
  constructor
  · rintro ⟨⟨h01, hnz⟩, _⟩
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have h1 : q - 1 + 1 = 1 := by omega
      simp [h1] at h01
    refine ⟨hq2, by_contra fun hle => ?_⟩
    have hqeq : q - 1 + 1 = q := by omega
    have hzero := hnz (q - 1) (by omega)
    rw [hqeq, Nat.mod_self] at hzero
    exact hzero rfl
  · rintro ⟨hq2, hmq⟩
    have hqeq : q - 1 + 1 = q := by omega
    rw [hqeq]
    refine ⟨⟨by rw [Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt (by omega : 1 < q)]
                decide,
        fun i hi => by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩, ?_⟩
    exact (List.nodup_range).map_on fun i hi j hj hij => by
      simp only [List.mem_range] at hi hj
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
      omega

private theorem validEvalNodes_of_lawful {α : Type} {F : Type*} [Field F] [DecidableEq α]
    {ops : FieldOps α} {toField : α → F} {q : ℕ} (h : ops.Lawful toField q) {m : ℕ} (hm : m < q) :
    validEvalNodes ops m = true := by
  have h01 : ops.norm ops.one ≠ ops.norm ops.zero := fun heq =>
    one_ne_zero (h.toRing_one ▸ h.toRing_zero ▸ (h.norm_eq_iff _ _).1 heq)
  simp only [validEvalNodes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
    List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨⟨h01, fun i hi heq => ?_⟩, (List.nodup_range).map_on fun i hi j hj hij => ?_⟩
  · have heq' := (h.norm_eq_iff _ _).1 heq
    rw [h.toRing_zero, ← h.toField_node_zero] at heq'
    have := h.node_injOn (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) heq'
    omega
  · simp only [List.mem_range] at hi hj
    have := h.node_injOn (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
      ((h.norm_eq_iff _ _).1 hij)
    omega

private theorem compileThresholdWord_eq_some_iff_rec {α : Type} [DecidableEq α] (ops : FieldOps α)
    (numParties : ℕ) (φ : ThresholdFormula ℕ) (w : WordMSP α) :
    compileThresholdWord ops numParties φ = some w ↔
      validFormulaTokens numParties φ.toPostorder = true ∧
      validEvalNodes ops φ.maxFanin = true ∧
      w = compileThresholdWordRec ops numParties
        ((List.range φ.maxFanin).map fun i => ops.node (i + 1)) φ := by
  dsimp only [compileThresholdWord]
  rw [compilePostorder_headD_eq_rec]
  by_cases hv : validFormulaTokens numParties φ.toPostorder = true ∧
      validEvalNodes ops φ.maxFanin = true
  · simp only [hv.1, hv.2, Bool.and_self, ↓reduceIte, Option.some.injEq, true_and]
    exact eq_comm
  · have hfalse : (validFormulaTokens numParties φ.toPostorder &&
        validEvalNodes ops φ.maxFanin) = false := by
      cases h1 : validFormulaTokens numParties φ.toPostorder <;>
        cases h2 : validEvalNodes ops φ.maxFanin <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h1 h2 _
    exact hv ⟨h1, h2⟩

private theorem length_thresholdComposeWord_row {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) {mat : List (List α)} {row : List α}
    (hmat : mat ∈ (thresholdComposeWord ops numParties k pts subs).partyRows)
    (hrow : row ∈ mat) :
    row.length = (thresholdComposeWord ops numParties k pts subs).tailDim + 1 := by
  rcases List.mem_map.1 hmat with ⟨q, _, rfl⟩
  rcases List.mem_flatMap.1 hrow with ⟨⟨sub, i⟩, hmem, hrow'⟩
  rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, heq⟩
  have hidx' : idx < subs.length := by simpa using hidx
  obtain ⟨rfl, rfl⟩ : subs[idx] = sub ∧ idx = i := by simpa [List.getElem_zipIdx] using heq
  rcases List.mem_map.1 hrow' with ⟨r₀, _, rfl⟩
  have htake : ((subs.map WordMSP.tailDim).take idx).sum + subs[idx].tailDim ≤
      (subs.map WordMSP.tailDim).sum := by
    rw [← List.sum_take_add_sum_drop (subs.map WordMSP.tailDim) idx,
      List.drop_eq_getElem_cons (by simp [hidx']), List.sum_cons, List.getElem_map]
    omega
  dsimp only [thresholdComposeRow, thresholdComposeWord]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  rw [List.getD_eq_getElem _ _ (by simp [hidx']), List.getElem_dropLast, List.getElem_partialSums]
  omega

private theorem representsMSP_ofPartyWord {α : Type} {R : Type*} [CommRing R] {ops : FieldOps α}
    {toRing : α → R} {N : ℕ} (h : ops.RingLawful toRing) (p : Fin N) :
    RepresentsMSP ops toRing (ofPartyWord ops N p.val) (MonotoneSpanProgram.ofParty R p) := by
  refine ⟨by simp [ofPartyWord], rfl, fun q' => by
    simp only [ofPartyWord, List.getD_map_range _ _ q'.isLt, MonotoneSpanProgram.ofParty,
      Fin.ext_iff]
    split_ifs <;> simp, fun q' r c => ?_⟩
  fin_cases c
  have hqp : q' = p := by_contra fun hne =>
    Nat.not_lt_zero r.val (by simpa [MonotoneSpanProgram.ofParty, hne] using r.isLt)
  subst hqp
  simp [ofPartyWord, MonotoneSpanProgram.ofParty, h.toRing_one,
    Nat.lt_one_iff.1 (by simpa [MonotoneSpanProgram.ofParty] using r.isLt)]

private theorem thresholdComposeWord_entry_inr {α : Type} {R : Type*} [CommRing R]
    {ops : FieldOps α} {toRing : α → R} {N m : ℕ} (h : ops.RingLawful toRing)
    (k : ℕ) (ptsR : Fin m → R)
    {subw : WordMSP α} {sub : Fin m → MonotoneSpanProgram R (Fin N)} {p : Fin N} {i : Fin m}
    {ri : Fin ((sub i).rowDim p)} (hw : RepresentsMSP ops toRing subw (sub i))
    (off totalSubTail : ℕ) (hoff : off = Cslib.Packing.offset (fun x => (sub x).tailDim) id i)
    (htotal : totalSubTail = ∑ x : Fin m, (sub x).tailDim) (row : List α)
    (hrow : row = (subw.partyRows.getD p.val []).getD ri.val []) (powsMul : List α)
    (hpows : powsMul.length = k - 1) (i' : Fin m) (ci' : Fin ((sub i').tailDim)) :
    let rightTail := (List.range subw.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)
    let after := totalSubTail - off - subw.tailDim
    let outRow := ops.norm (row.getD 0 ops.zero) ::
      (powsMul ++ List.replicate off ops.zero ++ rightTail ++ List.replicate after ops.zero)
    let cs : Fin (∑ x : Fin m, (sub x).tailDim) := finSigmaFinEquiv ⟨i', ci'⟩
    toRing (outRow.getD (Fin.succ (finSumFinEquiv (Sum.inr cs :
        Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim)))).val ops.zero) =
      (MonotoneSpanProgram.thresholdCompose k ptsR sub).matrix p
        (MonotoneSpanProgram.composeRowEquiv k ptsR sub p ⟨i, ri⟩)
        (Fin.succ (MonotoneSpanProgram.composeTailEquiv k ptsR sub (Sum.inr ⟨i', ci'⟩))) := by
  intro rightTail after outRow cs
  have htail_i := hw.tailDim_eq
  have hrt : rightTail.length = subw.tailDim := by simp [rightTail]
  have hcs_eq : (cs : ℕ) = Cslib.Packing.offset (fun x => (sub x).tailDim) id i' + ci'.val := by
    simp only [cs, finSigmaFinEquiv_apply, Cslib.Packing.offset_id_eq_sum]
  simp only [outRow, Fin.val_succ, finSumFinEquiv_apply_right, Fin.val_natAdd, List.getD_cons_succ,
    List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega),
    show (k - 1) + (cs : ℕ) - powsMul.length = (cs : ℕ) by omega,
    MonotoneSpanProgram.thresholdCompose_matrix_succ_inr]
  rcases lt_trichotomy i' i with hlt | rfl | hgt
  · have hcs_off : (cs : ℕ) < off := by
      have := Cslib.Packing.offset_add_le_offset (fun x => (sub x).tailDim) id hlt
      omega
    rw [List.getD_append _ _ _ _ (by simpa), List.getD_replicate _ hcs_off, h.toRing_zero,
      dite_eq_right hlt.ne]
  · rw [List.getD_append_right _ _ _ _ (List.length_replicate.symm ▸ (by omega : off ≤ (cs : ℕ))),
      List.length_replicate, show (cs : ℕ) - off = ci'.val by omega,
      List.getD_append _ _ _ _ (by simp [hrt, htail_i, ci'.isLt]), List.getD_map_range _ _
      (by omega), h.toRing_norm, hrow, ← Fin.val_succ ci', hw.entry_eq p ri ci'.succ,
      dite_eq_left rfl]
    rfl
  · have hcs_lt : (cs : ℕ) < totalSubTail := htotal.symm ▸ cs.isLt
    have hcs_ge : off + subw.tailDim ≤ (cs : ℕ) := by
      have := Cslib.Packing.offset_add_le_offset (fun x => (sub x).tailDim) id hgt
      omega
    rw [List.getD_append_right _ _ _ _ ((List.length_replicate (n := off) (a := ops.zero)).symm ▸
      (Nat.le_add_right _ _).trans hcs_ge), List.length_replicate,
      List.getD_append_right _ _ _ _ (hrt ▸ Nat.le_sub_of_add_le' hcs_ge), hrt,
      List.getD_replicate _ (by omega), h.toRing_zero, dite_eq_right hgt.ne']

private theorem representsMSP_thresholdComposeWord {α : Type} {R : Type*} [CommRing R]
    {ops : FieldOps α} {toRing : α → R} {N m : ℕ} (h : ops.RingLawful toRing)
    (k : ℕ) (pts : List α) (ptsR : Fin m → R)
    (hpts : ∀ i : Fin m, toRing (pts.getD i.val ops.zero) = ptsR i)
    (subs : List (WordMSP α)) (sub : Fin m → MonotoneSpanProgram R (Fin N))
    (hsubs_len : subs.length = m)
    (hsubs : ∀ i : Fin m, RepresentsMSP ops toRing (subs.getD i.val ⟨0, []⟩) (sub i)) :
    RepresentsMSP ops toRing (thresholdComposeWord ops N k pts subs)
      (MonotoneSpanProgram.thresholdCompose k ptsR sub) := by
  let subTails := subs.map WordMSP.tailDim
  have hsubTails : subTails = List.ofFn (fun x : Fin m => (sub x).tailDim) :=
    List.ext_getElem (by simp [subTails, hsubs_len]) fun idx hidx _ => by
      have hidx' : idx < m := by simpa [subTails, hsubs_len] using hidx
      rw [List.getElem_map, List.getElem_ofFn, ← List.getD_eq_getElem subs ⟨0, []⟩
        (hsubs_len.symm ▸ hidx'), (hsubs ⟨idx, hidx'⟩).tailDim_eq]
  have htotal : subTails.sum = ∑ x : Fin m, (sub x).tailDim := hsubTails ▸ List.sum_ofFn
  let blocks (p : Fin N) := subs.zipIdx.map fun sm => (sm.1.partyRows.getD p.val []).map
    (thresholdComposeRow ops k pts subTails.partialSums.dropLast subTails.sum sm.2 sm.1)
  have hblocks_len (p : Fin N) : (blocks p).length = m := by simp [blocks, hsubs_len]
  have hblocks_row (p : Fin N) (i : Fin m) :
      ((blocks p)[i.val]'((hblocks_len p).symm ▸ i.isLt)).length = (sub i).rowDim p := by
    simp only [blocks, List.getElem_map, List.getElem_zipIdx, List.length_map]
    rw [← List.getD_eq_getElem subs ⟨0, []⟩ (i.isLt.trans_eq hsubs_len.symm)]
    exact (hsubs i).rowDim_eq p
  have hparty (p : Fin N) : (thresholdComposeWord ops N k pts subs).partyRows.getD p.val [] =
      (blocks p).flatten := by
    rw [thresholdComposeWord, List.getD_map_range _ _ p.isLt, List.flatten_eq_flatMap,
      List.flatMap_map]
    rfl
  refine ⟨by simp [thresholdComposeWord], by simpa [thresholdComposeWord,
      MonotoneSpanProgram.thresholdCompose] using congrArg ((k - 1) + ·) htotal,
    fun p => by
      rw [hparty p, List.length_flatten]
      simpa [MonotoneSpanProgram.thresholdCompose, ← List.sum_ofFn] using congrArg List.sum
        (List.ext_getElem (by simp [hblocks_len p]) fun i hi _ => by
          simpa [List.getElem_ofFn] using hblocks_row p ⟨i, by simpa [hblocks_len p] using hi⟩),
    fun p r c => ?_⟩
  obtain ⟨⟨i, ri⟩, rfl⟩ := (MonotoneSpanProgram.composeRowEquiv k ptsR sub p).surjective r
  obtain ⟨hlt₁, _, heq⟩ := Cslib.ForMathlib.List.getElem_flatten_of_finSigmaFinEquiv _
    (hblocks_len p) (hblocks_row p) ⟨i, ri⟩
  have hsub_at : subs[i.val]'(i.isLt.trans_eq hsubs_len.symm) = subs.getD i.val ⟨0, []⟩ :=
    (List.getD_eq_getElem subs ⟨0, []⟩ _).symm
  rw [hparty p, show (MonotoneSpanProgram.composeRowEquiv k ptsR sub p ⟨i, ri⟩ : ℕ) =
    (finSigmaFinEquiv (n := fun x : Fin m => (sub x).rowDim p) ⟨i, ri⟩ : ℕ) from rfl,
    List.getD_eq_getElem _ _ hlt₁, heq]
  simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, thresholdComposeRow]
  rw [← List.getD_eq_getElem _ [] (hsub_at ▸ ((hsubs i).rowDim_eq p).symm ▸ ri.isLt), hsub_at]
  have h0_eq : toRing ((((subs.getD i.val ⟨0, []⟩).partyRows.getD p.val []).getD ri.val []).getD 0
      ops.zero) = (sub i).matrix p ri 0 := (hsubs i).entry_eq p ri 0
  refine Fin.cases (by rw [Fin.val_zero, List.getD_cons_zero, h.toRing_norm, h0_eq,
      MonotoneSpanProgram.thresholdCompose_matrix_zero]) (fun ct => ?_) c
  obtain ⟨j | ⟨i', ci'⟩, rfl⟩ := (MonotoneSpanProgram.composeTailEquiv k ptsR sub).surjective ct
  · simp only [Fin.val_succ, show (MonotoneSpanProgram.composeTailEquiv k ptsR sub
      (Sum.inl j) : ℕ) = j.val from rfl, List.getD_cons_succ, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp [j.isLt]), List.map_map, Function.comp_def,
      List.getD_map_range _ _ j.isLt, h.toRing_mul, h.toRing_pow, hpts i, h0_eq]
    exact (MonotoneSpanProgram.thresholdCompose_matrix_succ_inl k ptsR sub p i ri j).symm
  · exact thresholdComposeWord_entry_inr h k ptsR (hsubs i)
      (subTails.partialSums.dropLast.getD i.val 0) subTails.sum (by
        rw [hsubTails, Cslib.ForMathlib.List.partialSums_dropLast_ofFn,
          List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        exact (Cslib.Packing.offset_id_eq_sum (fun x => (sub x).tailDim) i).symm)
      htotal _ rfl _ (by simp) i' ci'

private theorem compileThresholdWordRec_toNat_representsMSP {α : Type} {R : Type*} [CommRing R]
    {ops : FieldOps α} {toRing : α → R} {N n : ℕ} (h : ops.RingLawful toRing)
    (pts : List α) (ptsR : Fin n → R)
    (hpts : ∀ i : Fin n, toRing (pts.getD i.val ops.zero) = ptsR i)
    (φ : ThresholdFormula (Fin N)) (hφ : φ.maxFanin ≤ n) :
    RepresentsMSP ops toRing (compileThresholdWordRec ops N pts φ.toNat)
      (φ.toMonotoneSpanProgram ptsR hφ) := by
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    unfold ThresholdFormula.toNat compileThresholdWordRec ThresholdFormula.toMonotoneSpanProgram
    exact representsMSP_ofPartyWord h p
  | threshold k args ih =>
    unfold ThresholdFormula.toNat compileThresholdWordRec ThresholdFormula.toMonotoneSpanProgram
    refine representsMSP_thresholdComposeWord h k pts _
      (fun i => hpts (Fin.castLE ((le_max_left _ _).trans hφ) i)) _ _ (by simp) fun i => ?_
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_map,
      ThresholdFormula.compileList_apply]
    exact ih args[i.val] (List.getElem_mem i.isLt)
      (((ThresholdFormula.maxFanin_le_of_mem_maxFaninList (List.getElem_mem i.isLt)).trans
        (le_max_right _ _)).trans hφ)

/-- Exact rejection characterization of `compileThresholdWord` over `FieldOps.zmodBinOps q`:
compilation fails with `none` iff `φ` has an invalid gate, `q < 2`, or `q ≤ φ.maxFanin`
(preventing Vandermonde evaluation-point wraparound to `0` or colliding nodes). -/
theorem compileThresholdWord_zmodBin_eq_none_iff (q N : ℕ) (φ : ThresholdFormula (Fin N)) :
    compileThresholdWord (FieldOps.zmodBinOps q) N φ.toNat = none ↔
      ¬ φ.IsValid ∨ q < 2 ∨ q ≤ φ.maxFanin := by
  dsimp only [compileThresholdWord]
  split_ifs with h
  · simp only [Bool.and_eq_true, validFormulaTokens_toPostorder_toNat, maxFanin_toNat,
      validEvalNodes_zmodBinOps_iff] at h
    rcases h with ⟨hvalid, hq2, hmq⟩
    simp only [false_iff, not_or, not_not, not_lt, not_le]
    exact ⟨hvalid, hq2, hmq⟩
  · simp only [Bool.and_eq_true, validFormulaTokens_toPostorder_toNat, maxFanin_toNat,
      validEvalNodes_zmodBinOps_iff, not_and_or, not_le, not_lt] at h
    simpa only [true_iff, or_assoc] using h

/-- Success guarantee for `compileThresholdWord` over any lawful `ops`: every valid `φ` with
`φ.maxFanin < q` compiles to `some w`. -/
theorem compileThresholdWord_isSome_of_lawful {α : Type} {F : Type*} [Field F] [DecidableEq α]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q) :
    (compileThresholdWord ops N φ.toNat).isSome = true := by
  have hv1 : validFormulaTokens N φ.toNat.toPostorder = true :=
    (validFormulaTokens_toPostorder_toNat φ).2 hvalid
  have hv2 : validEvalNodes ops φ.toNat.maxFanin = true :=
    maxFanin_toNat φ ▸ validEvalNodes_of_lawful h hq
  simp [compileThresholdWord, hv1, hv2]

/-- Uniform correctness of `compileThresholdWord` (intermediate step toward [BonehShoup2023],
Section 22.5.2.4 (pp. 982-984), Theorem 22.16 (statement p. 983, sketch/worked MSP pp. 983-984);
#5684): whenever `compileThresholdWord ops N φ.toNat = some w` over any ring-lawful `ops`, `w`
represents `φ.toMonotoneSpanProgram (fun i => toRing (ops.node (i + 1))) le_rfl`. -/
theorem representsMSP_compileThresholdWord {α : Type} {R : Type*} [CommRing R] [DecidableEq α]
    {ops : FieldOps α} {toRing : α → R} {N : ℕ} (h : ops.RingLawful toRing)
    (φ : ThresholdFormula (Fin N)) {w : WordMSP α}
    (hw : compileThresholdWord ops N φ.toNat = some w) :
    RepresentsMSP ops toRing w
      (φ.toMonotoneSpanProgram (fun i : Fin φ.maxFanin => toRing (ops.node (i.val + 1)))
        le_rfl) := by
  obtain ⟨_, _, rfl⟩ := (compileThresholdWord_eq_some_iff_rec ops N φ.toNat w).1 hw
  rw [maxFanin_toNat]
  exact compileThresholdWordRec_toNat_representsMSP h _ _
    (fun i => by rw [List.getD_map_range _ _ i.isLt]) φ le_rfl

/-- Per-party share row count (intermediate step toward [BonehShoup2023], Section 22.5.2.4
(pp. 982-984), Theorem 22.16 (statement p. 983, sketch/worked MSP pp. 983-984)): whenever
`compileThresholdWord ops N φ.toNat = some w`, party `p` receives exactly `φ.leafCountOf p` rows. -/
theorem rowDim_compileThresholdWord {α : Type} [DecidableEq α] (ops : FieldOps α) {N : ℕ}
    (φ : ThresholdFormula (Fin N)) {w : WordMSP α}
    (hw : compileThresholdWord ops N φ.toNat = some w) (p : Fin N) :
    (w.partyRows.getD p.val []).length = φ.leafCountOf p := by
  have htriv : ops.RingLawful (fun _ => (0 : ZMod 1)) := by
    constructor <;> intros <;> exact Subsingleton.elim _ _
  exact ((representsMSP_compileThresholdWord htriv φ hw).rowDim_eq p).trans
    (ThresholdFormula.rowDim_toMonotoneSpanProgram _ φ le_rfl p)

/-- Total row count (intermediate step toward [BonehShoup2023], Section 22.5.2.4 (pp. 982-984),
Theorem 22.16 (statement p. 983, sketch/worked MSP pp. 983-984)): whenever
`compileThresholdWord ops N φ.toNat = some w`, `w` has total row count `φ.leafCount`. -/
theorem sum_rowDim_compileThresholdWord {α : Type} [DecidableEq α] (ops : FieldOps α) {N : ℕ}
    (φ : ThresholdFormula (Fin N)) {w : WordMSP α}
    (hw : compileThresholdWord ops N φ.toNat = some w) :
    ∑ p : Fin N, (w.partyRows.getD p.val []).length = φ.leafCount := by
  simp_rw [rowDim_compileThresholdWord ops φ hw]
  exact φ.sum_leafCountOf

/-- Column bound (intermediate step toward [BonehShoup2023], Section 22.5.2.4 (pp. 982-984),
Theorem 22.16 (statement p. 983, sketch/worked MSP pp. 983-984)): whenever
`compileThresholdWord ops N φ.toNat = some w`, `w` has at most `φ.leafCount` columns
(`φ.IsValid` is already enforced by `compileThresholdWord`). -/
theorem tailDim_compileThresholdWord_add_one_le {α : Type} [DecidableEq α] (ops : FieldOps α)
    {N : ℕ} (φ : ThresholdFormula (Fin N)) {w : WordMSP α}
    (hw : compileThresholdWord ops N φ.toNat = some w) :
    w.tailDim + 1 ≤ φ.leafCount := by
  have htriv : ops.RingLawful (fun _ => (0 : ZMod 1)) := by
    constructor <;> intros <;> exact Subsingleton.elim _ _
  have hvalid : φ.IsValid :=
    (validFormulaTokens_toPostorder_toNat φ).1
      ((compileThresholdWord_eq_some_iff_rec ops N φ.toNat w).1 hw).1
  exact (congrArg (· + 1) (representsMSP_compileThresholdWord htriv φ hw).tailDim_eq).trans_le
    (ThresholdFormula.tailDim_toMonotoneSpanProgram_add_one_le _ φ hvalid le_rfl)

private theorem accepts_toMonotoneSpanProgram_node_iff {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    (s : Finset (Fin N)) :
    (φ.toMonotoneSpanProgram (fun i : Fin φ.maxFanin => toField (ops.node (i.val + 1)))
      le_rfl).Accepts s ↔ φ.eval s = true := by
  let ptsF : Fin φ.maxFanin → F := fun i => toField (ops.node (i.val + 1))
  have hinj : Function.Injective ptsF := fun i j hij => by
    have hi : i.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have hj : j.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    exact Fin.ext (Nat.succ.inj (h.node_injOn hi hj hij))
  have hnz : ∀ i : Fin φ.maxFanin, ptsF i ≠ 0 := fun i hi0 => by
    have hi : i.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have heq := h.node_injOn hi h0 (hi0.trans h.toField_node_zero.symm)
    omega
  exact ThresholdFormula.accepts_toMonotoneSpanProgram_iff hinj hnz φ hvalid le_rfl s

private lemma entry_closure_compilePostorderStep {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) {P : α → Prop} (h0 : P ops.zero) (h1 : P ops.one)
    (hnorm : ∀ a, P (ops.norm a)) (hmul : ∀ a b, P (ops.mul a b))
    {stk : List (WordMSP α)}
    (hstk : ∀ w ∈ stk, ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, P v)
    (tok : FormulaToken) :
    ∀ w ∈ compilePostorderStep ops numParties pts stk tok,
      ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, P v := by
  intro w hw mat hmat row hrow v hv
  by_cases hgate : tok.isGate
  · simp only [compilePostorderStep, hgate, ↓reduceIte, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rcases List.mem_map.1 hmat with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.1 hrow with ⟨⟨_, _⟩, _, hr'⟩
      rcases List.mem_map.1 hr' with ⟨_, _, rfl⟩
      dsimp only [thresholdComposeRow] at hv
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hv
      rcases hv with rfl | (((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩) <;>
        first | exact hmul _ _ | exact hnorm _ | exact h0
    · exact hstk w (List.mem_of_mem_drop hw) mat hmat row hrow v hv
  · simp only [compilePostorderStep, hgate, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rcases List.mem_map.1 hmat with ⟨_, _, rfl⟩
      split_ifs at hrow <;> simp_all [ofPartyWord]
    · exact hstk w hw mat hmat row hrow v hv

/-- Every matrix entry produced by `compileThresholdWord (FieldOps.zmodBinOps q)` is `< q`
(`2 ≤ q` is enforced by `compileThresholdWord`). -/
theorem allLt_compileThresholdWord {q N : ℕ} (φ : ThresholdFormula ℕ) {w : WordMSP ℕ}
    (hw : compileThresholdWord (FieldOps.zmodBinOps q) N φ = some w) :
    w.AllLt q := by
  let pts := (List.range φ.maxFanin).map fun i => (FieldOps.zmodBinOps q).node (i + 1)
  have hq : 0 < q := by
    have hvalid := ((compileThresholdWord_eq_some_iff_rec _ N φ w).1 hw).2.1
    have := ((validEvalNodes_zmodBinOps_iff q φ.maxFanin).1 hvalid).1
    omega
  have hstk : ∀ u ∈ compilePostorder (FieldOps.zmodBinOps q) N pts φ.toPostorder, u.AllLt q :=
    φ.toPostorder.foldlRecOn (motive := fun stk : List (WordMSP ℕ) => ∀ u ∈ stk, u.AllLt q) _
      (fun _ hu => by cases hu)
      (fun _ hrec tok _ => entry_closure_compilePostorderStep (FieldOps.zmodBinOps q) N pts
        (P := (· < q)) (FieldOps.zmodBinOps_zero_lt hq) (FieldOps.zmodBinOps_one_lt hq)
        (fun a => FieldOps.zmodBinOps_norm_lt hq a)
        (fun a b => FieldOps.zmodBinOps_mul_lt hq a b) hrec tok)
  dsimp only [compileThresholdWord] at hw
  split_ifs at hw
  simp only [Option.some.injEq] at hw
  rw [← hw]
  cases hl : compilePostorder (FieldOps.zmodBinOps q) N pts φ.toPostorder with
  | nil => simp [WordMSP.AllLt]
  | cons u us => exact hstk u (by simp [hl])

end ThresholdFormulaCorrectness

section ThresholdFormulaPolyTime

open ComputableInPolyTime

/-- Uniform polynomial-time exposure of `ThresholdFormula.toPostorder` under
`encThresholdFormula`. -/
@[fun_prop]
theorem computableInPolyTime_toPostorder {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → ThresholdFormula ℕ} (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => (φ x).toPostorder) encIn (encList encFormulaToken) :=
  (of_eq (f := ThresholdFormula.toPostorder) (encIn := encThresholdFormula)
    (encOut := encList encFormulaToken) fun _ => rfl).comp hφ

/-- Uniform polynomial-time computation of `ThresholdFormula.maxFanin`. -/
@[fun_prop]
theorem computableInPolyTime_maxFanin {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → ThresholdFormula ℕ} (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => (φ x).maxFanin) encIn encUnary := by
  have htok := computableInPolyTime_toPostorder hφ
  let B (x : γ) := (encList encFormulaToken (φ x).toPostorder).length + 1
  have hB : PolyBounded (fun x => (encIn x).length) B := htok.polyBounded_length.add (.const 1)
  have hfold := (foldlWith_spec (encA := encFormulaToken) (encL := encList encFormulaToken)
    (encB := encUnary) (encP := encUnary) (par := fun _ => (0 : ℕ))
    (list := fun x => (φ x).toPostorder) (init := fun _ => 0)
    (step := fun _ acc tok => max acc (if tok.isGate then tok.arg2 else 0))
    (const 0) htok (const 0) (by realize_ppt)
    (fun x _ acc => acc ≤ (encList encFormulaToken (φ x).toPostorder).length)
    (fun _ => Nat.zero_le _)
    (fun x _ acc tok hpref hacc => by
      refine max_le hacc ?_
      have htok_le := SizedListEncoding.length_elem_le (encA := encFormulaToken)
        (encL := encList encFormulaToken) (φ x).toPostorder tok (hpref.mem (by simp))
      have harg_le : tok.arg2 ≤ (encFormulaToken tok).length := by
        enc_len [encFormulaToken_apply, encFormulaTokenFields, encProd_apply, encUnary_apply,
          encBool_apply]
      by_cases hg : tok.isGate
      · simp only [hg, ↓reduceIte]
        exact harg_le.trans htok_le
      · simp [hg])
    (size := B) hB fun x _ acc _ hacc => by
      dsimp only [B]
      enc_len).1
  simpa only [ThresholdFormula.toPostorder_foldl_maxFanin] using hfold

@[local fun_prop]
private theorem computableInPolyTime_ofPartyWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties p : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => ofPartyWord (ops (s x)) (numParties x) (p x))
      encIn (encWordMSP α encα) := by
  have _ := h.one hs
  unfold ofPartyWord
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_thresholdComposeWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties k : γ → ℕ} {pts : γ → List α} {subs : γ → List (WordMSP α)}
    (hs : ComputableInPolyTime s encIn encπ) (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (hsubs : ComputableInPolyTime subs encIn (encList (encWordMSP α encα))) :
    ComputableInPolyTime
      (fun x => thresholdComposeWord (ops (s x)) (numParties x) (k x) (pts x) (subs x))
      encIn (encWordMSP α encα) := by
  let E₁ := encProd encIn encUnary
  let E₂ := encProd E₁ (encProd (encWordMSP α encα) encUnary)
  let E₄ := encProd E₂ (encList encα)
  let s₂ : (γ × ℕ) × WordMSP α × ℕ → π := fun p => s p.1.1
  let s₄ : ((γ × ℕ) × WordMSP α × ℕ) × List α → π := fun p => s p.1.1.1
  have hs₂ : ComputableInPolyTime s₂ E₂ encπ := hs.comp ((fst _ _).comp (fst _ _))
  have hs₄ : ComputableInPolyTime s₄ E₄ encπ := hs₂.comp (fst _ _)
  have ha₄ := listGetD_dyn (snd E₂ (encList encα)) (const 0) (h.zero hs₄)
  have hpows := listTabulate (g := fun (p : (γ × ℕ) × WordMSP α × ℕ) j =>
      (ops (s₂ p)).pow ((pts p.1.1).getD p.2.2 (ops (s₂ p)).zero) (j + 1))
    (unary_sub' (hk.comp ((fst _ _).comp (fst _ _))) (const 1))
    (h.pow (hs₂.comp (fst _ _)) (listGetD_dyn (hpts.comp ((fst _ _).comp ((fst _ _).comp
      (fst _ _)))) ((snd _ _).comp ((snd _ _).comp (fst _ _))) (h.zero (hs₂.comp (fst _ _))))
      (unary_to_binary.comp (unary_add.comp ((snd _ _).prod (const 1)))))
  have hpows_mul := mapWithInput (f := fun (p : ((γ × ℕ) × WordMSP α × ℕ) × List α) (pv : α) =>
      (ops (s₄ p)).mul (p.2.getD 0 (ops (s₄ p)).zero) pv)
    (hpows.comp (fst E₂ (encList encα))) (h.mul (hs₄.comp (fst _ _)) (ha₄.comp (fst _ _)) (snd _ _))
  have htd₄ : ComputableInPolyTime (fun p : ((γ × ℕ) × WordMSP α × ℕ) × List α =>
      p.1.2.1.tailDim) E₄ encUnary := by
    dsimp only [E₄, E₂, E₁]
    realize_ppt
  have hright := listTabulate (g := fun (p : ((γ × ℕ) × WordMSP α × ℕ) × List α) c =>
      (ops (s₄ p)).norm (p.2.getD (c + 1) (ops (s₄ p)).zero)) htd₄
    (h.norm (hs₄.comp (fst _ _)) (listGetD_dyn ((snd _ _).comp (fst _ _))
      (unary_add.comp ((snd _ _).prod (const 1))) (h.zero (hs₄.comp (fst _ _)))))
  have hrep1 : ComputableInPolyTime (fun p : ((γ × ℕ) × WordMSP α × ℕ) × List α =>
      ((subs p.1.1.1).map WordMSP.tailDim).partialSums.dropLast.getD p.1.2.2 0) E₄ encUnary := by
    dsimp only [E₄, E₂, E₁]
    realize_ppt
  have hrep2 : ComputableInPolyTime (fun p : ((γ × ℕ) × WordMSP α × ℕ) × List α =>
      ((subs p.1.1.1).map WordMSP.tailDim).sum -
        ((subs p.1.1.1).map WordMSP.tailDim).partialSums.dropLast.getD p.1.2.2 0 -
        p.1.2.1.tailDim) E₄ encUnary := by
    dsimp only [E₄, E₂, E₁]
    realize_ppt
  have hpr₂ : ComputableInPolyTime (fun p : (γ × ℕ) × WordMSP α × ℕ =>
      p.2.1.partyRows.getD p.1.2 []) E₂ (encList (encList encα)) := by
    dsimp only [E₂, E₁]
    realize_ppt
  let rowFn (p : γ × ℕ) (sm : WordMSP α × ℕ) : List α → List α :=
    thresholdComposeRow (ops (s p.1)) (k p.1) (pts p.1)
      ((subs p.1).map WordMSP.tailDim).partialSums.dropLast
      ((subs p.1).map WordMSP.tailDim).sum sm.2 sm.1
  have hz₄ := h.zero hs₄
  have hsm := mapWithInput (f := fun (q : (γ × ℕ) × WordMSP α × ℕ) => rowFn q.1 q.2) hpr₂
    ((ComputableInPolyTime.cons encα).comp ((h.norm hs₄ ha₄).prod ((listAppend encα).comp
      (((listAppend encα).comp (((listAppend encα).comp (hpows_mul.prod
      (ComputableInPolyTime.replicate hrep1 hz₄))).prod hright)).prod
      (ComputableInPolyTime.replicate hrep2 hz₄)))))
  have _ := listTabulate (g := fun x q => (subs x).zipIdx.flatMap fun sm => (sm.1.partyRows.getD
      q []).map (rowFn (x, q) sm)) hnum (flatMapWithInput (f := fun (p : γ × ℕ)
      (sm : WordMSP α × ℕ) => (sm.1.partyRows.getD p.2 []).map (rowFn p sm))
      ((ComputableInPolyTime.zipIdx (encWordMSP α encα)).comp (hsubs.comp (fst _ _))) hsm)
  unfold thresholdComposeWord
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_compilePostorderStep {π α γ : Type}
    {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {pts : γ → List α}
    {stk : γ → List (WordMSP α)} {tok : γ → FormulaToken}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (hstk : ComputableInPolyTime stk encIn (encList (encWordMSP α encα)))
    (htok : ComputableInPolyTime tok encIn encFormulaToken) :
    ComputableInPolyTime
      (fun x => compilePostorderStep (ops (s x)) (numParties x) (pts x) (stk x) (tok x))
      encIn (encList (encWordMSP α encα)) := by
  have _ := computableInPolyTime_thresholdComposeWord h hs hnum
    (k := fun x => (tok x).arg1) (subs := fun x => ((stk x).take (tok x).arg2).reverse)
    (by realize_ppt) hpts (by realize_ppt)
  have _ := computableInPolyTime_ofPartyWord h hs hnum (p := fun x => (tok x).arg1) (by realize_ppt)
  unfold compilePostorderStep
  realize_ppt

private lemma length_encWordMSP_le {α : Type} (encα : α ↪ List Bool) (w : WordMSP α)
    {N R C T B : ℕ} (hN : w.partyRows.length ≤ N) (hT : w.tailDim ≤ T)
    (hR : ∀ mat ∈ w.partyRows, mat.length ≤ R)
    (hC : ∀ mat ∈ w.partyRows, ∀ row ∈ mat, row.length ≤ C)
    (hB : ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, (encα v).length ≤ B) :
    (encWordMSP α encα w).length ≤
      2 * (T + 1) + 1 + N * (2 * (R * (2 * (C * (2 * B + 1)) + 1)) + 1) := by
  have hrows : (encList (encList (encList encα)) w.partyRows).length ≤
      N * (2 * (R * (2 * (C * (2 * B + 1)) + 1)) + 1) := by
    refine (length_encList_le (encList (encList encα)) w.partyRows fun mat hmat => ?_).trans
      (Nat.mul_le_mul_right _ hN)
    refine (length_encList_le (encList encα) mat fun row hrow => ?_).trans
      (Nat.mul_le_mul_right _ (hR mat hmat))
    exact (length_encList_le encα row (hB mat hmat row hrow)).trans
      (Nat.mul_le_mul_right _ (hC mat hmat row hrow))
  rw [encWordMSP_apply]
  change (encProd encUnary (encList (encList (encList encα))) (w.tailDim, w.partyRows)).length ≤ _
  enc_len

private def WordInv {α : Type} (encα : α ↪ List Bool) (numParties B : ℕ) (w : WordMSP α) : Prop :=
  w.partyRows.length = numParties ∧
  (∀ mat ∈ w.partyRows, ∀ row ∈ mat, row.length = w.tailDim + 1) ∧
  (∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, (encα v).length ≤ B)

private def PostorderInv {α : Type} (encα : α ↪ List Bool) (numParties B : ℕ)
    (pref : List FormulaToken) (stk : List (WordMSP α)) : Prop :=
  stk.length ≤ pref.length ∧
  ((stk.map fun w => (w.partyRows.map List.length).sum).sum ≤ pref.length) ∧
  ((stk.map WordMSP.tailDim).sum ≤
    (pref.map fun tok => if tok.isGate then tok.arg1 else 0).sum) ∧
  ∀ w ∈ stk, WordInv encα numParties B w

private lemma totalRows_ofPartyWord_le_one {α : Type} (ops : FieldOps α) (numParties p : ℕ) :
    ((ofPartyWord ops numParties p).partyRows.map List.length).sum ≤ 1 := by
  have hsum : ((List.range numParties).map fun q => if q = p then 1 else 0).sum ≤ 1 := by
    rw [List.sum_map_range, Finset.sum_boole]
    exact Nat.cast_id _ ▸ Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega)
  simpa [ofPartyWord, List.map_map, Function.comp_def, apply_ite List.length] using hsum

private lemma totalRows_thresholdComposeWord {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) (hsubs : ∀ w ∈ subs, w.partyRows.length = numParties) :
    ((thresholdComposeWord ops numParties k pts subs).partyRows.map List.length).sum =
      (subs.map fun w => (w.partyRows.map List.length).sum).sum := by
  have hlen_sum (ws : List (WordMSP α)) (hws : ∀ w ∈ ws, w.partyRows.length = numParties) :
      List.sum ((List.range numParties).map fun q =>
        (ws.map fun w => (w.partyRows.getD q []).length).sum) =
        (ws.map fun w => (w.partyRows.map List.length).sum).sum := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.sum_map_add,
        ih (fun x hx => hws x (by simp [hx]))]
      exact congrArg (· + _) (congrArg List.sum (List.ext_getElem (by simp [hws w (by simp)])
        fun q _ hx => by simp [List.getElem?_eq_getElem (l := w.partyRows) (by simpa using hx)]))
  rw [← hlen_sum subs hsubs, thresholdComposeWord, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun q _ => (List.length_flatMap).trans
    (congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp)))

private lemma postorderInv_step {α : Type} (ops : FieldOps α) (encα : α ↪ List Bool)
    {numParties B : ℕ} (h0 : (encα ops.zero).length ≤ B) (h1 : (encα ops.one).length ≤ B)
    (hnorm : ∀ a, (encα (ops.norm a)).length ≤ B)
    (hmul : ∀ a b, (encα (ops.mul a b)).length ≤ B) (pts : List α)
    {pref : List FormulaToken} {stk : List (WordMSP α)} {tok : FormulaToken}
    (hinv : PostorderInv encα numParties B pref stk) :
    PostorderInv encα numParties B (pref ++ [tok])
      (compilePostorderStep ops numParties pts stk tok) := by
  rcases hinv with ⟨hstk_len, htotal_rows, htail_sum, hword⟩
  have hmem := entry_closure_compilePostorderStep ops numParties pts h0 h1 hnorm hmul
    (fun u hu => (hword u hu).2.2) tok
  by_cases hgate : tok.isGate
  · let w := thresholdComposeWord ops numParties tok.arg1 pts (stk.take tok.arg2).reverse
    have hword_w : WordInv encα numParties B w := ⟨by simp [w, thresholdComposeWord],
      fun _ hm _ hr => length_thresholdComposeWord_row ops numParties tok.arg1 pts _ hm hr,
      hmem w (by simp [compilePostorderStep, hgate, w])⟩
    simp only [compilePostorderStep, hgate, ↓reduceIte]
    have hsplit (f : WordMSP α → ℕ) : ((stk.take tok.arg2).map f).sum +
        ((stk.drop tok.arg2).map f).sum = (stk.map f).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    have hrows_w := totalRows_thresholdComposeWord ops numParties tok.arg1 pts
      (stk.take tok.arg2).reverse
      fun u hu => (hword u (List.mem_of_mem_take (List.mem_reverse.1 hu))).1
    refine ⟨by simpa [List.length_drop, List.length_append] using
        Nat.add_le_add_right ((Nat.sub_le _ _).trans hstk_len) 1,
      by simpa [hrows_w, hsplit _] using htotal_rows.trans (Nat.le_succ _), ?_,
      List.forall_mem_cons.2 ⟨hword_w, fun u hu => hword u (List.mem_of_mem_drop hu)⟩⟩
    simp only [thresholdComposeWord, hgate, ↓reduceIte, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
    have := hsplit WordMSP.tailDim
    omega
  · have hword_p : WordInv encα numParties B (ofPartyWord ops numParties tok.arg1) :=
      ⟨by simp [ofPartyWord], fun _ hm _ hr => by
        rcases List.mem_map.1 hm with ⟨_, _, rfl⟩
        split_ifs at hr <;> simp_all [ofPartyWord],
      hmem _ (by simp [compilePostorderStep, hgate])⟩
    simp only [compilePostorderStep, hgate, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simpa [List.length_append] using Nat.add_le_add_right hstk_len 1, by
        simpa [List.length_append, add_comm] using Nat.add_le_add (totalRows_ofPartyWord_le_one
        _ _ _) htotal_rows, by simpa [Bool.eq_false_iff.2 hgate, ofPartyWord] using htail_sum,
      List.forall_mem_cons.2 ⟨hword_p, hword⟩⟩

private theorem computableInPolyTime_compilePostorder {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {pts : γ → List α} {tokens : γ → List FormulaToken}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (htokens : ComputableInPolyTime tokens encIn (encList encFormulaToken)) :
    ComputableInPolyTime
      (fun x => compilePostorder (ops (s x)) (numParties x) (pts x) (tokens x))
      encIn (encList (encWordMSP α encα)) := by
  obtain ⟨B₀, hB₀, hnorm_le, _, _, hmul_le⟩ := h.elemBound
  let B (x : γ) := B₀ (s x) + (encα (ops (s x)).one).length + (encα (ops (s x)).zero).length
  have hB : PolyBounded (fun x => (encIn x).length) B := ((hB₀.comp
    hs.polyBounded_length).add (h.one hs).polyBounded_length).add (h.zero hs).polyBounded_length
  let T (x : γ) := (encList encFormulaToken (tokens x)).length
  have hT : PolyBounded (fun x => (encIn x).length) T := htokens.polyBounded_length
  have hN : PolyBounded (fun x => (encIn x).length) numParties := by
    simpa [encUnary_apply] using hnum.polyBounded_length
  have _ := computableInPolyTime_compilePostorderStep h (hs.comp ((fst _ _).comp (fst _ _)))
    (hnum.comp ((fst _ _).comp (fst _ _))) (hpts.comp ((fst _ _).comp (fst _ _)))
    ((snd _ _).comp (fst _ _)) (snd _ _)
  refine (foldlWith_spec (encA := encFormulaToken) (encL := encList encFormulaToken)
    (encB := encList (encWordMSP α encα)) (par := fun x => x) (list := tokens) (init := fun _ => [])
    (step := fun x stk tok => compilePostorderStep (ops (s x)) (numParties x) (pts x) stk tok) id'
    htokens (const []) (by realize_ppt) (fun x pref stk => PostorderInv encα (numParties x) (B x)
    pref stk) (fun _ => ⟨by simp, by simp, by simp, by simp⟩) (fun x _ _ _ _ hinv =>
    postorderInv_step (ops (s x)) encα (Nat.le_add_left _ _) ((Nat.le_add_left _ _).trans
    (Nat.le_add_right _ _)) (fun a => (hnorm_le (s x) a).trans ((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _))) (fun a b => (hmul_le (s x) a b).trans ((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _))) (pts x) hinv) (size := fun x => T x * (2 * (2 * (T x + 1) + 1 +
    numParties x * (2 * (T x * (2 * ((T x + 1) * (2 * B x + 1)) + 1)) + 1)) + 1)) (by growth_poly)
    (fun x pref stk hpre hinv => by
      rcases hinv with ⟨hstk_len, htotal_rows, htail_sum, hword⟩
      have hsub := length_encList_sublist encFormulaToken hpre.sublist
      have hlen_pre : pref.length ≤ T x := (length_le_length_encList _ pref).trans hsub
      have htail_pre : (pref.map fun tok => if tok.isGate then tok.arg1 else 0).sum ≤ T x :=
        (List.sum_le_sum fun tok _ => by
          have : tok.arg1 ≤ (encFormulaToken tok).length := by enc_len [encFormulaToken_apply,
            encFormulaTokenFields, encProd_apply, encUnary_apply, encBool_apply]
          split_ifs <;> omega).trans ((sum_length_le_length_encList _ pref).trans hsub)
      have htail_w (w : WordMSP α) (hw : w ∈ stk) : w.tailDim ≤ T x :=
        (List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)).trans (htail_sum.trans htail_pre)
      refine (length_encList_le (encWordMSP α encα) stk fun w hw => length_encWordMSP_le encα w
        (hword w hw).1.le (htail_w w hw) (fun _ hm => ((List.le_sum_of_mem (List.mem_map.2
        ⟨_, hm, rfl⟩)).trans (List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩))).trans
        (htotal_rows.trans hlen_pre)) (fun _ hm _ hr => (hword w hw).2.1 _ hm _ hr ▸
        Nat.add_le_add_right (htail_w w hw) 1) (hword w hw).2.2).trans (Nat.mul_le_mul_right _
        (hstk_len.trans hlen_pre)))).1

/-- Uniform polynomial-time threshold compilation certificate (intermediate step toward
[BonehShoup2023], Section 22.5.2.4 (pp. 982-984), Theorem 22.16 (statement p. 983,
sketch/worked MSP pp. 983-984); #5684): `compileThresholdWord` runs in uniform
polynomial time over any `FieldOps.IsPolyTime` carrier with `[DecidableEq α]`. -/
theorem computableInPolyTime_compileThresholdWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => compileThresholdWord (ops (s x)) (numParties x) (φ x))
      encIn (encOption (encWordMSP α encα)) := by
  have hmax := computableInPolyTime_maxFanin hφ
  have htok := computableInPolyTime_toPostorder hφ
  have hpts := listTabulate (g := fun x i => (ops (s x)).node (i + 1)) hmax
    (h.node (hs.comp (fst encIn encUnary)) (unary_add.comp ((snd encIn encUnary).prod (const 1))))
  have hnormPts := listTabulate (g := fun x i => (ops (s x)).norm ((ops (s x)).node (i + 1))) hmax
    (h.norm (hs.comp (fst encIn encUnary)) (h.node (hs.comp (fst encIn encUnary))
      (unary_add.comp ((snd encIn encUnary).prod (const 1)))))
  have hvalidTok : ComputableInPolyTime
      (fun x => validFormulaTokens (numParties x) (φ x).toPostorder) encIn encBool := by
    unfold validFormulaTokens
    realize_ppt
  have hz0 := h.norm hs (h.zero hs)
  have h01 : ComputableInPolyTime
      (fun x => decide ((ops (s x)).norm (ops (s x)).one ≠ (ops (s x)).norm (ops (s x)).zero))
      encIn encBool :=
    (bool_not.comp (decide_eq' (h.norm hs (h.one hs)) hz0)).of_enc_eq fun x => by
      simp [encBool_apply]
  have hnz := allWithInput
    (test := fun x v => decide (v ≠ (ops (s x)).norm (ops (s x)).zero)) hnormPts
    ((bool_not.comp (decide_eq' (snd encIn encα) (hz0.comp (fst encIn encα)))).of_enc_eq
      fun p => by simp [encBool_apply])
  have hvalidNodes : ComputableInPolyTime
      (fun x => validEvalNodes (ops (s x)) (φ x).maxFanin) encIn encBool :=
    (h01.bool_and' hnz).bool_and' (decide_nodup hnormPts)
  have _ := computableInPolyTime_compilePostorder h hs hnum hpts htok
  have hhead : ComputableInPolyTime (fun x =>
      some ((compilePostorder (ops (s x)) (numParties x)
        ((List.range (φ x).maxFanin).map fun i => (ops (s x)).node (i + 1))
        (φ x).toPostorder).headD ⟨0, []⟩)) encIn (encOption (encWordMSP α encα)) :=
    (optionSome (encWordMSP α encα)).comp (by realize_ppt)
  simpa only [compileThresholdWord] using
    ComputableInPolyTime.ite (hvalidTok.bool_and' hvalidNodes) hhead (const none)

/-- Uniform binary polynomial-time threshold compilation certificate over `ZMod q`
(`FieldOps.zmodBinOps`). -/
@[fun_prop]
theorem computableInPolyTime_compileThresholdWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime
      (fun x => compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x))
      encIn (encOption (encWordMSP ℕ encNat)) :=
  computableInPolyTime_compileThresholdWord FieldOps.zmodBinOps_isPolyTime hq hnum hφ

end ThresholdFormulaPolyTime

section ThresholdLSSSEndpoints

/-- Validated uniform strict-PPT sharing over `ZMod q` for a compiled `ThresholdFormula ℕ`
(intermediate step toward [BonehShoup2023], Section 22.5.2.4 (pp. 982-984), Theorem 22.16
(statement p. 983, sketch/worked MSP pp. 983-984); #5684, with `2 * 2⁻ⁿ` statistical privacy via
`ProbComp.sampleModNat`): validates `secret < q` and `compileThresholdWord` (requiring `φ.IsValid`,
leaf bounds `< numParties`, `2 ≤ q`, and `φ.maxFanin < q`), returning `pure none` outside that
domain and `some <$> linearShareWord n q w secret` otherwise. -/
noncomputable def thresholdShareWord (n q numParties : ℕ) (φ : ThresholdFormula ℕ)
    (secret : ℕ) : ProbComp (Option (List (List ℕ))) :=
  if decide (secret < q) then
    match compileThresholdWord (FieldOps.zmodBinOps q) numParties φ with
    | none => pure none
    | some w => some <$> linearShareWord n q w secret
  else
    pure none

/-- Validated deterministic polynomial-time combining over `ops` for a compiled `ThresholdFormula ℕ`
(intermediate step toward [BonehShoup2023], Section 22.5.2.4 (pp. 982-984), Theorem 22.16
(statement p. 983, sketch/worked MSP pp. 983-984); #5684): returns `none` whenever formula
compilation or `linearCombineWord` rejects. -/
@[expose] def thresholdCombineWord {α : Type} [DecidableEq α] (ops : FieldOps α)
    (numParties : ℕ) (φ : ThresholdFormula ℕ) (coal : List ℕ) (shares : List (List α)) :
    Option α :=
  (compileThresholdWord ops numParties φ).bind fun w =>
    linearCombineWord ops w coal shares

/-- Compositional uniform strict-PPT threshold-formula sharing (intermediate step toward
[BonehShoup2023], Section 22.5, Definition 22.20 (p. 976), and Section 22.5.2 (pp. 977-984;
Construction 22.2 on pp. 979-980, Theorem 22.13 on p. 980, and Section 22.5.2.4, pp. 982-984,
Theorem 22.16, statement p. 983, sketch/worked MSP pp. 983-984); #5684): `thresholdShareWord` runs
in uniform strict PPT over computed `n` (unary), `q` (binary), `numParties` (unary),
`φ` (`encThresholdFormula`), and `secret` (binary), returning `encOption (encWordMatrix encNat)`. -/
@[fun_prop]
theorem isPPTOn_thresholdShareWord {γ : Type} {encIn : γ ↪ List Bool}
    {n q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ} {secret : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hsec : ComputableInPolyTime secret encIn encNat) :
    IsPPTOn encIn (encOption (encWordMatrix encNat))
      (fun x => thresholdShareWord (n x) (q x) (numParties x) (φ x) (secret x)) := by
  have _ := computableInPolyTime_compileThresholdWord_zmodBin hq hnum hφ
  have hcond : ComputableInPolyTime (fun x =>
      decide (secret x < q x) &&
        (compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x)).isSome)
      encIn encBool := by
    realize_ppt
  have hw : ComputableInPolyTime (fun x =>
      (compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x)).getD ⟨0, []⟩)
      encIn (encWordMSP ℕ encNat) := by
    realize_ppt
  have hshare : IsPPTOn encIn (encOption (encWordMatrix encNat)) (fun x =>
      some <$> linearShareWord (n x) (q x)
        ((compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x)).getD ⟨0, []⟩)
        (secret x)) :=
    (isPPTOn_linearShareWord hn hq hw hsec).map (ComputableInPolyTime.optionSome _)
  have hbranch := IsPPTOn.cond hcond hshare (ComputableInPolyTime.const none).isPPTOn
  have heq : (fun x => if (decide (secret x < q x) &&
        (compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x)).isSome) = true then
      some <$> linearShareWord (n x) (q x)
        ((compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x)).getD ⟨0, []⟩)
        (secret x)
      else pure none) =
      (fun x => thresholdShareWord (n x) (q x) (numParties x) (φ x) (secret x)) := by
    funext x
    unfold thresholdShareWord
    cases hsecLt : decide (secret x < q x) <;>
      cases hcw : compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x) <;>
      simp
  exact heq ▸ hbranch

/-- Uniform polynomial-time threshold-formula combining (intermediate step toward [BonehShoup2023],
Section 22.5.2.4 (pp. 982-984), Theorem 22.16 (statement p. 983, sketch/worked MSP pp. 983-984);
#5684) over any `FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_thresholdCombineWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    {coal : γ → List ℕ} {sh : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encα)) :
    ComputableInPolyTime
      (fun x => thresholdCombineWord (ops (s x)) (numParties x) (φ x) (coal x) (sh x))
      encIn (encOption encα) := by
  have _ := computableInPolyTime_compileThresholdWord h hs hnum hφ
  have _ := computableInPolyTime_linearCombineWord h (hs.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) (hcoal.comp (ComputableInPolyTime.fst _ _))
    (hsh.comp (ComputableInPolyTime.fst _ _))
  unfold thresholdCombineWord
  realize_ppt

/-- Uniform binary polynomial-time threshold-formula combining over `ZMod q`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdCombineWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    {coal : γ → List ℕ} {sh : γ → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encNat)) :
    ComputableInPolyTime (fun x =>
        thresholdCombineWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x) (coal x) (sh x))
      encIn (encOption encNat) :=
  computableInPolyTime_thresholdCombineWord FieldOps.zmodBinOps_isPolyTime hq hnum hφ hcoal hsh

/-- Exact rejection characterization of `thresholdShareWord`: sharing returns `pure none` iff `φ`
is invalid, `q < 2`, `q ≤ φ.maxFanin`, or `q ≤ secret`. -/
theorem thresholdShareWord_eq_pure_none_iff (n q N : ℕ) (φ : ThresholdFormula (Fin N))
    (secret : ℕ) :
    thresholdShareWord n q N φ.toNat secret = pure none ↔
      ¬ φ.IsValid ∨ q < 2 ∨ q ≤ φ.maxFanin ∨ q ≤ secret := by
  unfold thresholdShareWord
  by_cases hsec : secret < q
  · simp only [decide_eq_true hsec, ↓reduceIte]
    cases hcw : compileThresholdWord (FieldOps.zmodBinOps q) N φ.toNat with
    | none =>
      have hrej := (compileThresholdWord_zmodBin_eq_none_iff q N φ).1 hcw
      simp only [true_iff]
      rcases hrej with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    | some w =>
      have hok : ¬ (¬ φ.IsValid ∨ q < 2 ∨ q ≤ φ.maxFanin) := by
        rw [← compileThresholdWord_zmodBin_eq_none_iff, hcw]
        intro h
        cases h
      have hne : some <$> linearShareWord n q w secret ≠ pure none := by
        intro heq
        have hmem : none ∈ (ProbComp.eval (some <$> linearShareWord n q w secret)).support := by
          rw [heq, ProbComp.eval_pure, PMF.mem_support_pure_iff]
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨_, _, hcon⟩
        cases hcon
      simp only [hne, false_iff]
      intro hbad
      rcases hbad with h | h | h | h
      · exact hok (Or.inl h)
      · exact hok (Or.inr (Or.inl h))
      · exact hok (Or.inr (Or.inr h))
      · omega
  · simp only [decide_eq_false hsec, Bool.false_eq_true, ↓reduceIte, true_iff]
    exact Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt hsec)))

/-- Exact support-validity characterization of `thresholdShareWord`: `none` lies outside its
support iff `φ.IsValid`, `2 ≤ q`, `φ.maxFanin < q`, and `secret < q`. -/
theorem none_notMem_support_thresholdShareWord_iff (n q N : ℕ) (φ : ThresholdFormula (Fin N))
    (secret : ℕ) :
    none ∉ (ProbComp.eval (thresholdShareWord n q N φ.toNat secret)).support ↔
      φ.IsValid ∧ 2 ≤ q ∧ φ.maxFanin < q ∧ secret < q := by
  by_cases hbad : ¬ φ.IsValid ∨ q < 2 ∨ q ≤ φ.maxFanin ∨ q ≤ secret
  · have hnone := (thresholdShareWord_eq_pure_none_iff n q N φ secret).2 hbad
    rw [hnone, ProbComp.eval_pure, PMF.mem_support_pure_iff]
    simp only [not_true_eq_false, false_iff]
    rintro ⟨h1, h2, h3, h4⟩
    rcases hbad with h | h | h | h
    · exact h h1
    · omega
    · omega
    · omega
  · have ⟨h1, h2, h3, h4⟩ : φ.IsValid ∧ 2 ≤ q ∧ φ.maxFanin < q ∧ secret < q := by
      simp only [not_or, not_not, not_lt, not_le] at hbad
      exact hbad
    have hcw_ne : compileThresholdWord (FieldOps.zmodBinOps q) N φ.toNat ≠ none := by
      intro hnone
      rw [compileThresholdWord_zmodBin_eq_none_iff] at hnone
      rcases hnone with h | h | h
      · exact h h1
      · omega
      · omega
    rcases Option.ne_none_iff_exists'.1 hcw_ne with ⟨w, hcw⟩
    simp only [thresholdShareWord, decide_eq_true h4, ↓reduceIte, hcw, ProbComp.eval_map,
      PMF.mem_support_map_iff, reduceCtorEq, and_false, exists_false, not_false_eq_true,
      true_iff]
    exact ⟨h1, h2, h3, h4⟩

/-- Intermediate statistical closeness step toward [BonehShoup2023], Section 22.5.2 (pp. 977-984;
Theorem 22.13 on p. 980) and Section 22.5.2.4 (pp. 982-984), Theorem 22.16 (statement p. 983,
sketch/worked MSP pp. 983-984): for every prime `q` (`[Fact q.Prime]`), valid `φ` with
`φ.maxFanin < q`, and `secret < q`, `thresholdShareWord` is within total-variation distance `2⁻ⁿ`
of `some ∘ encodeShares` on `linearUniformAccessScheme` for the compiled monotone span program. -/
theorem closeTo_thresholdShareWord_linearUniformAccessScheme {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    {secret : ℕ} (hsec : secret < q) :
    CloseTo
      (((linearUniformAccessScheme (φ.toMonotoneSpanProgram
          (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
          le_rfl)).shareDist
        (uniformOfFintype (LinearKey (φ.toMonotoneSpanProgram
          (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
          le_rfl)))
        (secret : ZMod q)).map
          (some ∘ encodeShares (φ.toMonotoneSpanProgram
            (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
            le_rfl) ZMod.val))
      (ProbComp.eval (thresholdShareWord n q N φ.toNat secret)) ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  have hsome := compileThresholdWord_isSome_of_lawful (FieldOps.zmodBinOps_lawful (p := q))
    φ hvalid hq
  rcases Option.isSome_iff_exists.1 hsome with ⟨w, hcw⟩
  have hrep := representsMSP_compileThresholdWord (FieldOps.zmodBinOps_ringLawful (p := q)) φ hcw
  have hclose := (closeTo_linearShareWord_linearUniformAccessScheme (n := n) hrep secret).map some
  rw [PMF.map_comp] at hclose
  simpa only [thresholdShareWord, decide_eq_true hsec, ↓reduceIte, hcw, ProbComp.eval_map]
    using hclose

private theorem zmodBin_valid_of_compile_eq_some {q N : ℕ} {φ : ThresholdFormula (Fin N)}
    {w : WordMSP ℕ} (hcw : compileThresholdWord (FieldOps.zmodBinOps q) N φ.toNat = some w) :
    φ.IsValid ∧ φ.maxFanin < q := by
  have ⟨h1, h2, _⟩ := (compileThresholdWord_eq_some_iff_rec _ N φ.toNat w).1 hcw
  rw [validFormulaTokens_toPostorder_toNat] at h1
  rw [maxFanin_toNat, validEvalNodes_zmodBinOps_iff] at h2
  exact ⟨h1, h2.2⟩

/-- Unconditional statistical privacy step toward [BonehShoup2023], Section 22.5, Definition 22.20
(p. 976), and Section 22.5.2 (pp. 977-984; Construction 22.2 on pp. 979-980, Theorem 22.13 on
p. 980, and Section 22.5.2.4, pp. 982-984, Theorem 22.16, statement p. 983, sketch/worked MSP
pp. 983-984): for every prime `q`, every formula `φ` (valid or invalid, any fan-in), every
unauthorized coalition `φ.eval s ≠ true`, and any two in-range secrets `m₀, m₁ < q`, the masked
optional views are within statistical distance `2 * 2⁻ⁿ` (falling back to identical `pure none`
outside the valid compiler domain). -/
theorem closeTo_view_thresholdShareWord_of_not_authorized {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (hs : φ.eval s ≠ true)
    {m₀ m₁ : ℕ} (hm₀ : m₀ < q) (hm₁ : m₁ < q) :
    CloseTo
      ((ProbComp.eval (thresholdShareWord n q N φ.toNat m₀)).map (Option.map (maskShares coal)))
      ((ProbComp.eval (thresholdShareWord n q N φ.toNat m₁)).map (Option.map (maskShares coal)))
      (2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
  cases hcw : compileThresholdWord (FieldOps.zmodBinOps q) N φ.toNat with
  | none =>
    simp only [thresholdShareWord, decide_eq_true hm₀, decide_eq_true hm₁, ↓reduceIte, hcw]
    exact (CloseTo.refl _).mono zero_le
  | some w =>
    obtain ⟨hvalid, hq⟩ := zmodBin_valid_of_compile_eq_some hcw
    have hz := FieldOps.zmodBinOps_lawful (p := q)
    have hacc : ¬ (φ.toMonotoneSpanProgram
        (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
        le_rfl).Accepts s := by
      rw [accepts_toMonotoneSpanProgram_node_iff hz φ hvalid hq s]
      exact hs
    have hview := (closeTo_view_linearShareWord_of_not_accepts (n := n)
      (representsMSP_compileThresholdWord hz.toRingLawful φ hcw) coal s hcoal hacc m₀ m₁).map some
    have hfn : (Option.map (maskShares coal) ∘ some) = (some ∘ maskShares coal) := rfl
    simp only [thresholdShareWord, decide_eq_true hm₀, decide_eq_true hm₁, ↓reduceIte, hcw,
      ProbComp.eval_map, PMF.map_comp, hfn]
    simpa only [PMF.map_comp] using hview

/-- End-to-end reconstruction correctness of threshold-formula sharing and combining (intermediate
step toward [BonehShoup2023], Section 22.5.2 (pp. 977-984; Theorem 22.13 on p. 980) and
Section 22.5.2.4 (pp. 982-984), Theorem 22.16 (statement p. 983, sketch/worked MSP pp. 983-984)):
for every prime `q`, every authorized in-range coalition `φ.eval s = true`, and every `some sh`
in the support of `thresholdShareWord n q N φ.toNat secret`, `thresholdCombineWord` returns
`some secret` (`φ.IsValid`, `φ.maxFanin < q`, and `secret < q` are guaranteed by `hsh`). -/
theorem thresholdCombineWord_thresholdShareWord_eq_some {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (hcoal_lt : ∀ i ∈ coal, i < N)
    (hs : φ.eval s = true) (secret : ℕ) {sh : List (List ℕ)}
    (hsh : some sh ∈ (ProbComp.eval (thresholdShareWord n q N φ.toNat secret)).support) :
    thresholdCombineWord (FieldOps.zmodBinOps q) N φ.toNat coal sh = some secret := by
  unfold thresholdShareWord at hsh
  by_cases hsec : secret < q
  · simp only [decide_eq_true hsec, ↓reduceIte] at hsh
    cases hcw : compileThresholdWord (FieldOps.zmodBinOps q) N φ.toNat with
    | none =>
      simp [hcw, ProbComp.eval_pure] at hsh
    | some w =>
      simp only [hcw, ProbComp.eval_map, PMF.mem_support_map_iff, Option.some.injEq,
        exists_eq_right] at hsh
      obtain ⟨hvalid, hq⟩ := zmodBin_valid_of_compile_eq_some hcw
      have hz := FieldOps.zmodBinOps_lawful (p := q)
      have hacc := (accepts_toMonotoneSpanProgram_node_iff hz φ hvalid hq s).2 hs
      have hcomb := linearCombineWord_linearShareWord_eq_mod
        (representsMSP_compileThresholdWord hz.toRingLawful φ hcw) coal s hcoal hcoal_lt hacc
        secret hsh
      rw [Nat.mod_eq_of_lt hsec] at hcomb
      simp [thresholdCombineWord, hcw, hcomb]
  · simp [decide_eq_false hsec, ProbComp.eval_pure] at hsh

/-- Unconditional unauthorized-coalition rejection of `thresholdCombineWord`: for every prime `q`,
every formula `φ` (valid or invalid, any fan-in), every unauthorized coalition `φ.eval s ≠ true`,
and any share profile `shares`, `thresholdCombineWord` returns `none`. -/
theorem thresholdCombineWord_eq_none_of_not_authorized {q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (hs : φ.eval s ≠ true)
    (shares : List (List ℕ)) :
    thresholdCombineWord (FieldOps.zmodBinOps q) N φ.toNat coal shares = none := by
  unfold thresholdCombineWord
  cases hcw : compileThresholdWord (FieldOps.zmodBinOps q) N φ.toNat with
  | none => rfl
  | some w =>
    obtain ⟨hvalid, hq⟩ := zmodBin_valid_of_compile_eq_some hcw
    have hz := FieldOps.zmodBinOps_lawful (p := q)
    have hacc : ¬ (φ.toMonotoneSpanProgram
        (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
        le_rfl).Accepts s := by
      rw [accepts_toMonotoneSpanProgram_node_iff hz φ hvalid hq s]
      exact hs
    exact linearCombineWord_eq_none_of_not_accepts hz
      (representsMSP_compileThresholdWord hz.toRingLawful φ hcw) coal s hcoal hacc shares

end ThresholdLSSSEndpoints

end ThresholdFormulaCompiler

end Cslib.Crypto.Protocols.SecretSharing
