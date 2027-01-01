/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.HintlessPIR.Protocol

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal Word-Level Codecs and Approximate Samplers for Offline-Online HintlessPIR

Internal scaffolding (privately imported by `OfflineOnline.HintlessPIR.Privacy`) providing
executable fixed-width RLWE/HintlessPIR word codecs, `ProbComp.sampleModNat`-based approximate
uniform samplers, exact distributional equivalences, `CloseTo` statistical closeness bounds, and
uniform strict-PPT / polynomial-time certificates.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.gridColVal`: column coordinate
  projection on `Fin r × Fin c`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.sampleApproxRLWECtVecFixed`,
  `hintlessApproxSimQueryWord`, `hintlessSimQueryWordSamp`, `hintlessQueryWordSamp`,
  `hintlessApproxQueryWordLaw`: approximate nonzero RLWE ciphertext, simulator, and query samplers.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.extractCenteredRLWECtVecFixed`:
  word-level fixed-width extractor from serialized `ModuleLWE` samples and centered LWE secrets.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.isPPTOn_sampleApproxRLWECtVecFixed`,
  `isPPT_hintlessSimQueryWordSamp`, `computableInPolyTime_extractCenteredRLWECtVecFixed`,
  `isPPT_hintlessQueryWordSamp`, `computableInPolyTime_gridColVal`: uniform strict-PPT and
  polynomial-time realizability certificates.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal.closeTo_exact_approxRLWECtVecFixed`,
  `closeTo_hintlessQueryWordLaw_approx`: statistical closeness bounds for approximate
  `sampleModNat` RLWE sampling.

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 1. Shared Fixed-Width RLWE Serializer & Centered Lift Helpers -/

private theorem flatMap_rlweCtVecFixed_eq {n d Q : ℕ} (f g : ℕ → ℕ → ℕ)
    (ct : Fin n → Ciphertext d Q)
    (hf : ∀ (k : Fin n) (t : Fin d), f k.val t.val = ((ct k).mask.coeffs t).val)
    (hg : ∀ (k : Fin n) (t : Fin d), g k.val t.val = ((ct k).body.coeffs t).val) :
    ((List.range n).flatMap fun k =>
      ((List.range d).flatMap fun t => Cslib.BitString.lowBits Q.size (f k t)) ++
      ((List.range d).flatMap fun t => Cslib.BitString.lowBits Q.size (g k t))) =
      serializeRLWECtVecFixed ct := by
  simp only [serializeRLWECtVecFixed, List.flatMap_def, List.map_range_eq_ofFn, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => congrArg₂ (· ++ ·) ?_ ?_)) <;>
    exact congrArg List.flatten (congrArg List.ofFn (funext fun t =>
      congrArg (Cslib.BitString.lowBits Q.size) (by first | exact hf k t | exact hg k t)))

private def centeredSecretLift (w sk : ℕ) : ℤ :=
  if decide (2 * sk ≤ 2 ^ w) then (sk : ℤ) else (sk : ℤ) - (2 ^ w : ℤ)

private theorem centeredSecretLift_binaryEntry {n w : ℕ} (sWord : List Bool) (k : Fin n) :
    centeredSecretLift w (Cslib.Matrix.binaryEntry n w sWord 0 k.val) =
      (LWE.decodeSecret n w sWord k).valMinAbs := by
  have : NeZero (2 ^ w) := ⟨(Nat.two_pow_pos w).ne'⟩
  rw [← LWE.val_decodeSecret n w sWord k, centeredSecretLift, ZMod.valMinAbs_def_pos]
  have hle : (2 * (LWE.decodeSecret n w sWord k).val ≤ 2 ^ w) ↔
      (LWE.decodeSecret n w sWord k).val ≤ 2 ^ w / 2 := by omega
  simp only [hle, decide_eq_true_eq]
  split_ifs <;> rfl

@[local fun_prop] private theorem computableInPolyTime_centeredSecretLift {α : Type}
    {input : α ↪ List Bool} {w sk : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (hsk : ComputableInPolyTime sk input encNat) :
    ComputableInPolyTime (fun a => centeredSecretLift (w a) (sk a)) input encIntBin := by
  unfold centeredSecretLift
  have _ := hw
  have _ := hsk
  polytime

/-- Column coordinate of a grid index `Fin r × Fin c`. -/
@[expose] def gridColVal {r c : ℕ} (idx : Fin r × Fin c) : ℕ := idx.2.val

/-- `gridColVal` is polynomial-time computable on any encoding of `Fin r × Fin c`. -/
@[fun_prop] theorem computableInPolyTime_gridColVal {α : Type} {input : α ↪ List Bool}
    {r c : ℕ} {encIdx : Fin r × Fin c ↪ List Bool} {f : α → Fin r × Fin c}
    (hf : ComputableInPolyTime f input encIdx) :
    ComputableInPolyTime (fun a => gridColVal (f a)) input encUnary :=
  (ComputableInPolyTime.of_finite gridColVal).comp hf

/-! ### 2. Approximate Nonzero RLWE Samplers, Ciphertext-Vector Sampler & Simulator -/

/-- Exact sampler for `n` RLWE ciphertexts with uniform nonzero mask vector and uniform body. -/
@[expose] noncomputable def nonzeroMaskRLWECtVecSamp (n d Q : ℕ) [NeZero Q] :
    ProbComp (Fin n → Ciphertext d Q) := do
  let mask ← sampleNonzero (Fin n → Fin d → ZMod Q)
  let body ← ProbComp.uniform (Fin n → Fin d → ZMod Q)
  return rlweCtVecOfCoeffs (mask, body)

private def isZeroPolyList (Q : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun x => decide (x % Q = 0)

private def isZeroMatList (Q : ℕ) (xss : List (List ℕ)) : Bool :=
  xss.all (isZeroPolyList Q)

private def decodePolyList (d Q : ℕ) (xs : List ℕ) : Fin d → ZMod Q :=
  fun t => (xs.getD t.val 0 : ZMod Q)

/-- Decode a list of polynomial coefficient lists into `Fin n → Fin d → ZMod Q`. -/
@[expose] def decodeMatList (n d Q : ℕ) (xss : List (List ℕ)) : Fin n → Fin d → ZMod Q :=
  fun k t => ((xss.getD k.val []).getD t.val 0 : ZMod Q)

private theorem isZeroPolyList_eq_decide {d Q : ℕ} {xs : List ℕ} (hlen : xs.length = d) :
    isZeroPolyList Q xs = decide (decodePolyList d Q xs = 0) := by
  rw [Bool.eq_iff_iff]
  simp only [isZeroPolyList, List.all_eq_true, decide_eq_true_eq, funext_iff, Pi.zero_apply,
    decodePolyList, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h t
    have hget : xs.getD t.val 0 = xs[t.val]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show t.val < xs.length by omega]
    rw [hget]
    exact h _ (List.getElem_mem _)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hget : xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [← hget]
    exact h ⟨i, by omega⟩

private theorem isZeroMatList_eq_decide {n d Q : ℕ} {xss : List (List ℕ)}
    (hlen : xss.length = n) (hrows : ∀ xs ∈ xss, xs.length = d) :
    isZeroMatList Q xss = decide (decodeMatList n d Q xss = 0) := by
  rw [Bool.eq_iff_iff]
  simp only [isZeroMatList, List.all_eq_true, decide_eq_true_eq, funext_iff, Pi.zero_apply]
  constructor
  · intro h k t
    have hget : xss.getD k.val [] = xss[k.val]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show k.val < xss.length by omega]
    have hrow := h _ (List.getElem_mem (show k.val < xss.length by omega))
    rw [isZeroPolyList_eq_decide (hrows _ (List.getElem_mem _)), decide_eq_true_eq] at hrow
    rw [decodeMatList, hget]
    exact congrFun hrow t
  · intro h xs hxs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxs
    have hget : xss.getD i [] = xss[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [isZeroPolyList_eq_decide (hrows _ (List.getElem_mem _)), decide_eq_true_eq]
    funext t
    have ht := h ⟨i, by omega⟩ t
    rw [decodeMatList, hget] at ht
    exact ht

private theorem closeTo_decodePolyList_replicate (d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q))).map
        (decodePolyList d Q))
      (PMF.uniformOfFintype (Fin d → ZMod Q))
      (((d : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ prec) := by
  have hi := (closeTo_uniform_sampleModNat_residue Q prec).iid d
  have hlaw : (ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (Q.size + prec) Q))).map (decodePolyList d Q) =
      PMF.iid ((ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map
        (Nat.cast : ℕ → ZMod Q)) d := by
    conv_rhs =>
      rw [PMF.iid_eq_pi, ← ProbComp.eval_map, ← ProbComp.eval_replicateFin,
        ProbComp.eval_replicateFin_map_coords]
    rw [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => funext fun t => ?_)
    simp [decodePolyList, List.getD_eq_getElem?_getD, t.isLt]
  rw [hlaw, ← PMF.pi_uniformOfFintype, ← PMF.iid_eq_pi]
  simpa only [mul_one_div] using hi.symm

/-- Approximate uniform sampler for an `n × d` list of natural-number residues modulo `Q` with
`prec` oversampling bits. -/
@[expose] noncomputable def sampleApproxMatList (n d Q prec : ℕ) : ProbComp (List (List ℕ)) :=
  OracleComp.replicate n (OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q))

/-- `ProbComp.sampleModNat ((q a).size + prec a) (q a)` is uniform strict-PPT. -/
@[fun_prop] theorem isPPTOn_sampleModNat_prec {α : Type} {input : α ↪ List Bool}
    {q prec : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hprec : ComputableInPolyTime prec input encUnary) :
    IsPPTOn input encNat (fun a => ProbComp.sampleModNat ((q a).size + prec a) (q a)) :=
  isPPTOn_sampleModNat (by
    have _ := ComputableInPolyTime.binary_size.comp hq
    realize_ppt) hq

/-- `sampleApproxMatList` is uniform strict-PPT. -/
@[fun_prop] theorem isPPTOn_sampleApproxMatList {α : Type} {input : α ↪ List Bool}
    {n d Q prec : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hprec : ComputableInPolyTime prec input encUnary) :
    IsPPTOn input (encList (encList encNat))
      (fun a => sampleApproxMatList (n a) (d a) (Q a) (prec a)) :=
  ((isPPTOn_sampleModNat_prec hQ hprec).replicate hd).replicate hn

/-- Statistical closeness of `decodeMatList` on `sampleApproxMatList n d Q prec` to uniform
`Fin n → Fin d → ZMod Q`. -/
theorem closeTo_decodeMatList_replicate (n d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((ProbComp.eval (sampleApproxMatList n d Q prec)).map (decodeMatList n d Q))
      (PMF.uniformOfFintype (Fin n → Fin d → ZMod Q))
      ((((n * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
  have hi := (closeTo_decodePolyList_replicate d Q prec).iid n
  have hlaw : (ProbComp.eval (sampleApproxMatList n d Q prec)).map (decodeMatList n d Q) =
      PMF.iid ((ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (Q.size + prec) Q))).map (decodePolyList d Q)) n := by
    conv_rhs =>
      rw [PMF.iid_eq_pi, ← ProbComp.eval_map, ← ProbComp.eval_replicateFin,
        ProbComp.eval_replicateFin_map_coords]
    rw [sampleApproxMatList, ← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => funext fun k => funext fun t => ?_)
    simp [decodeMatList, decodePolyList, List.getD_eq_getElem?_getD, k.isLt]
  rw [hlaw, ← PMF.pi_uniformOfFintype, ← PMF.iid_eq_pi]
  exact hi.mono (by
    rw [← mul_div_assoc, ← Nat.cast_mul, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
      ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat])

private noncomputable def sampleApproxNonzeroPolyList (d Q prec : ℕ) : ProbComp (List ℕ) :=
  firstNonzero (isZeroPolyList Q) [] <$>
    OracleComp.replicate prec (OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q))

private noncomputable def sampleApproxNonzeroMatList (n d Q prec : ℕ) :
    ProbComp (List (List ℕ)) :=
  firstNonzero (isZeroMatList Q) [] <$>
    OracleComp.replicate prec (sampleApproxMatList n d Q prec)

private theorem closeTo_decodePolyList_sampleApproxNonzeroPolyList (d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((ProbComp.eval (sampleApproxNonzeroPolyList d Q prec)).map (decodePolyList d Q))
      (ProbComp.eval (sampleNonzero (Fin d → ZMod Q)))
      ((((prec * d + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
  have h := closeTo_replicate_firstNonzero
    (OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q))
    (decodePolyList d Q) (isZeroPolyList Q) [] (((d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec) prec
    ((closeTo_decodePolyList_replicate d Q prec).mono (by
      rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
        ENNReal.coe_ofNat]))
    fun xs hxs => isZeroPolyList_eq_decide ((ProbComp.mem_support_replicate_iff _ _ _).mp hxs).1
  rw [sampleApproxNonzeroPolyList, ProbComp.eval_map, PMF.map_comp]
  refine h.mono (ENNReal.coe_le_coe.mpr (le_of_eq ?_))
  rw [← mul_div_assoc, ← Nat.cast_mul, inv_pow, ← one_div, ← add_div, ← Nat.cast_add_one]

private theorem closeTo_decodeMatList_sampleApproxNonzeroMatList (n d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((ProbComp.eval (sampleApproxNonzeroMatList n d Q prec)).map (decodeMatList n d Q))
      (ProbComp.eval (sampleNonzero (Fin n → Fin d → ZMod Q)))
      ((((prec * n * d + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
  have h := closeTo_replicate_firstNonzero
    (sampleApproxMatList n d Q prec)
    (decodeMatList n d Q) (isZeroMatList Q) [] (((n * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec) prec
    (closeTo_decodeMatList_replicate n d Q prec) fun xss hxss => by
      rcases (ProbComp.mem_support_replicate_iff _ _ _).mp hxss with ⟨hlen, hrows⟩
      exact isZeroMatList_eq_decide hlen fun xs hxs =>
        ((ProbComp.mem_support_replicate_iff _ _ _).mp (hrows xs hxs)).1
  rw [sampleApproxNonzeroMatList, ProbComp.eval_map, PMF.map_comp]
  refine h.mono (ENNReal.coe_le_coe.mpr (le_of_eq ?_))
  rw [← mul_div_assoc, ← Nat.cast_mul, ← mul_assoc, inv_pow, ← one_div, ← add_div,
    ← Nat.cast_add_one]

private theorem isPPTOn_sampleApproxNonzeroPolyList {α : Type} {input : α ↪ List Bool}
    {d Q prec : α → ℕ}
    (hd : ComputableInPolyTime d input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hprec : ComputableInPolyTime prec input encUnary) :
    IsPPTOn input (encList encNat)
      (fun a => sampleApproxNonzeroPolyList (d a) (Q a) (prec a)) := by
  have htrials := ((isPPTOn_sampleModNat_prec hQ hprec).replicate hd).replicate hprec
  have hsel : ComputableInPolyTime
      (fun p : α × List (List ℕ) => firstNonzero (isZeroPolyList (Q p.1)) [] p.2)
      (encProd input (encList (encList encNat))) (encList encNat) := by
    have _ := hQ.comp (ComputableInPolyTime.fst input (encList (encList encNat)))
    realize_ppt [firstNonzero, isZeroPolyList]
  exact htrials.map_with hsel

private theorem isPPTOn_sampleApproxNonzeroMatList {α : Type} {input : α ↪ List Bool}
    {n d Q prec : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hprec : ComputableInPolyTime prec input encUnary) :
    IsPPTOn input (encList (encList encNat))
      (fun a => sampleApproxNonzeroMatList (n a) (d a) (Q a) (prec a)) := by
  have htrials := (isPPTOn_sampleApproxMatList hn hd hQ hprec).replicate hprec
  have hsel : ComputableInPolyTime
      (fun p : α × List (List (List ℕ)) => firstNonzero (isZeroMatList (Q p.1)) [] p.2)
      (encProd input (encList (encList (encList encNat)))) (encList (encList encNat)) := by
    have _ := hQ.comp (ComputableInPolyTime.fst input (encList (encList (encList encNat))))
    realize_ppt [firstNonzero, isZeroMatList, isZeroPolyList]
  exact htrials.map_with hsel

private def encodeRLWEPairList (n d Q : ℕ) (aList bList : List (List ℕ)) : List Bool :=
  (List.range n).flatMap fun k =>
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size ((aList.getD k []).getD t 0 % Q)) ++
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size ((bList.getD k []).getD t 0 % Q))

private theorem encodeRLWEPairList_eq {n d Q : ℕ} (aList bList : List (List ℕ)) :
    encodeRLWEPairList n d Q aList bList =
      serializeRLWECtVecFixed
        (rlweCtVecOfCoeffs (decodeMatList n d Q aList, decodeMatList n d Q bList)) :=
  flatMap_rlweCtVecFixed_eq _ _ _
    (fun k t => by simp [rlweCtVecOfCoeffs, decodeMatList, ZMod.val_natCast])
    (fun k t => by simp [rlweCtVecOfCoeffs, decodeMatList, ZMod.val_natCast])

/-- Uniform strict-PPT sampler producing `n` approximate RLWE ciphertexts with nonzero masks and
uniform bodies modulo `Q` in `serializeRLWECtVecFixed` wire format. -/
noncomputable def sampleApproxRLWECtVecFixed (n d Q prec : ℕ) : ProbComp (List Bool) := do
  let aList ← sampleApproxNonzeroMatList n d Q prec
  let bList ← sampleApproxMatList n d Q prec
  return encodeRLWEPairList n d Q aList bList

/-- Statistical closeness between exact `hintlessExactCtSamp` and `sampleApproxRLWECtVecFixed`. -/
theorem closeTo_exact_approxRLWECtVecFixed (n m Q prec : ℕ) [NeZero Q] :
    CloseTo
      (ProbComp.eval (hintlessExactCtSamp n m Q))
      (ProbComp.eval (sampleApproxRLWECtVecFixed n (2 ^ m) Q prec))
      (((((prec + 1) * n * 2 ^ m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  have ha := (closeTo_decodeMatList_sampleApproxNonzeroMatList n (2 ^ m) Q prec).symm
  have hb := (closeTo_decodeMatList_replicate n (2 ^ m) Q prec).symm
  have hcomb : CloseTo (ProbComp.eval (hintlessExactCtSamp n m Q))
      (ProbComp.eval (sampleApproxRLWECtVecFixed n (2 ^ m) Q prec))
      (((((prec * n * 2 ^ m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) +
        ((((n * 2 ^ m : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞)) := by
    simp only [hintlessExactCtSamp, sampleApproxRLWECtVecFixed, encodeRLWEPairList_eq,
      ProbComp.eval_uniform, pmf_norm]
    have hstep := ha.bind fun mask _ => by
      simpa only [PMF.bind_map, Function.comp_def, add_zero] using
        hb.bind fun body _ =>
          CloseTo.refl (PMF.pure (serializeRLWECtVecFixed (rlweCtVecOfCoeffs (mask, body))))
    simpa only [PMF.bind_map, Function.comp_def] using hstep
  refine hcomb.mono ?_
  rw [← ENNReal.coe_add, ← add_div, ← Nat.cast_add,
    show prec * n * 2 ^ m + 1 + n * 2 ^ m = (prec + 1) * n * 2 ^ m + 1 by ring]

/-- `sampleApproxRLWECtVecFixed` is uniform strict-PPT. -/
@[fun_prop] theorem isPPTOn_sampleApproxRLWECtVecFixed {n d Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxRLWECtVecFixed (n κ) (d κ) (Q κ) κ) := by
  have _ := isPPTOn_sampleApproxNonzeroMatList hn hd hQ ComputableInPolyTime.id'
  realize_ppt [sampleApproxRLWECtVecFixed, encodeRLWEPairList]

/-- Approximate index-independent query-wire simulator replacing exact RLWE uniform sampling with
`sampleApproxRLWECtVecFixed`. -/
@[expose] noncomputable def hintlessApproxSimQueryWord (n w m Q c κ : ℕ) : ProbComp (List Bool) :=
  hintlessSimOf c w (sampleApproxRLWECtVecFixed n (2 ^ m) Q κ)

/-- Uniform strict-PPT simulator matching `hintlessApproxSimQueryWord`. -/
noncomputable def hintlessSimQueryWordSamp (n w m Q c κ : ℕ) : ProbComp (List Bool) := do
  let uWord ← BitString.sampleList (c * w)
  let ctWord ← sampleApproxRLWECtVecFixed n (2 ^ m) Q κ
  return uWord ++ ctWord

/-- `hintlessSimQueryWordSamp` has the exact law of `hintlessApproxSimQueryWord`. -/
theorem eval_hintlessSimQueryWordSamp_eq (n w m Q c κ : ℕ) :
    ProbComp.eval (hintlessSimQueryWordSamp n w m Q c κ) =
      ProbComp.eval (hintlessApproxSimQueryWord n w m Q c κ) := by
  simp only [hintlessSimQueryWordSamp, hintlessApproxSimQueryWord, hintlessSimOf,
    BitString.eval_sampleList, LWE.eval_sampleVector, ← LWE.map_toBinary_rowVec_uniform c w,
    pmf_norm]

/-- `hintlessSimQueryWordSamp` is uniform strict-PPT. -/
theorem isPPT_hintlessSimQueryWordSamp {n w m Q : ℕ → ℕ} (c : ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ) := by
  have hct := isPPTOn_sampleApproxRLWECtVecFixed hn hd hQ
  realize_ppt [hintlessSimQueryWordSamp]

/-! ### 3. Module-LWE Fixed-Width Sample Extraction Codec -/

private def rlweCtEntryShift (n w Q : ℕ) (sWord : List Bool) (k t cur : ℕ) : ℕ :=
  if decide (t = 0) then
    let sInt := centeredSecretLift w (Cslib.Matrix.binaryEntry n w sWord 0 k)
    (((cur : ℤ) + ((Q / 2 ^ w : ℕ) : ℤ) * sInt) % (Q : ℤ)).toNat
  else cur

/-- Extract `serializeRLWECtVecFixed (moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs) p)`
from `LWE.serializeSecret s` and `ModuleLWE.encodeSample p`. -/
def extractCenteredRLWECtVecFixed (n d w Q : ℕ) (sWord rlweWord : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode rlweWord
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  (List.range n).flatMap fun k =>
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size ((mat.getD (k * d + t) []).getD 0 0)) ++
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size
        (rlweCtEntryShift n w Q sWord k t (p.2.getD (k * d + t) 0)))

/-- `extractCenteredRLWECtVecFixed` matches `serializeRLWECtVecFixed ∘ moduleLWEPairToRLWECtVecOf`
under centered `valMinAbs` lifting for any secret bit-word `sWord`. -/
theorem extractCenteredRLWECtVecFixed_encodeSample {n d w Q : ℕ} [NeZero Q]
    (sWord : List Bool)
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    extractCenteredRLWECtVecFixed n d w Q sWord (ModuleLWE.encodeSample p) =
      serializeRLWECtVecFixed (moduleLWEPairToRLWECtVecOf w
        (fun k => (LWE.decodeSecret n w sWord k).valMinAbs) p) := by
  rcases p with ⟨A, b⟩
  have hfinIdx (k : Fin n) (t : Fin d) :
      ∃ hidx : k.val * d + t.val < n * d,
        (⟨k.val * d + t.val, hidx⟩ : Fin (n * d)) = finProdFinEquiv (k, t) := by
    have hval : (finProdFinEquiv (k, t)).val = k.val * d + t.val := by
      simp [finProdFinEquiv_apply_val]
      ring
    exact ⟨hval ▸ (finProdFinEquiv (k, t)).isLt, Fin.ext hval.symm⟩
  unfold extractCenteredRLWECtVecFixed ModuleLWE.encodeSample ModuleSIS.encodeMatrix
    SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  refine flatMap_rlweCtVecFixed_eq _ _ _ (fun k t => ?_) (fun k t => ?_)
  · obtain ⟨hidx, hp⟩ := hfinIdx k t
    have h0 : 0 < 1 * d := by simpa using t.pos
    have hc : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨0, t.pos⟩) :=
      Fin.ext (by simp [finProdFinEquiv_apply_val])
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, dite_eq_left h0,
      Option.getD_some, moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs]
    change (expandModuleMatrix A ⟨k.val * d + t.val, hidx⟩ ⟨0, h0⟩).val = _
    rw [hp, hc, expandModuleMatrix_apply]
    simp [rotMatrix, show (⟨0, t.pos⟩ : Fin d) ≤ t from Nat.zero_le t.val]
  · obtain ⟨hidx, hp⟩ := hfinIdx k t
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some,
      flattenPolyVec_apply, hp]
    rcases t with ⟨_ | t', htlt⟩
    · simp only [rlweCtEntryShift, decide_true, ↓reduceIte, centeredSecretLift_binaryEntry,
        moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs]
      rw [← ZMod.val_intCast, Int.toNat_natCast]
      congr 1
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    · simp only [rlweCtEntryShift, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
        moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs, add_zero]

@[local fun_prop] private theorem computableInPolyTime_rlweCtEntryShift {α : Type}
    {input : α ↪ List Bool} {n w Q k t cur : α → ℕ} {sWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hcur : ComputableInPolyTime cur input encNat) :
    ComputableInPolyTime
      (fun a => rlweCtEntryShift (n a) (w a) (Q a) (sWord a) (k a) (t a) (cur a))
      input encNat := by
  realize_ppt [rlweCtEntryShift]

/-- `extractCenteredRLWECtVecFixed` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractCenteredRLWECtVecFixed {α : Type}
    {input : α ↪ List Bool} {n d w Q : α → ℕ} {sWord rlweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (hrlwe : ComputableInPolyTime rlweWord input encBits) :
    ComputableInPolyTime
      (fun a => extractCenteredRLWECtVecFixed (n a) (d a) (w a) (Q a) (sWord a) (rlweWord a))
      input encBits := by
  realize_ppt [extractCenteredRLWECtVecFixed]

/-! ### 4. Executable Query Word Builder & Approximate Query Sampler -/

private def negacyclicMulBodyEntry (d w Q : ℕ) (aList sList : List ℕ) (erList : List ℤ)
    (sInt : ℤ) (t : ℕ) : ℕ :=
  let conv : ℤ := ((List.range d).map fun j =>
    let bj : ℤ := (sList.getD j 0 : ℤ)
    if decide (j ≤ t) then (aList.getD (t - j) 0 : ℤ) * bj
    else -((aList.getD (d + t - j) 0 : ℤ) * bj)).sum
  ((conv + erList.getD t 0 +
    if decide (t = 0) then ((Q / 2 ^ w : ℕ) : ℤ) * sInt else 0) % (Q : ℤ)).toNat

@[local fun_prop] private theorem computableInPolyTime_negacyclicMulBodyEntry {α : Type}
    {input : α ↪ List Bool} {d w Q t : α → ℕ}
    {aList sList : α → List ℕ} {erList : α → List ℤ} {sInt : α → ℤ}
    (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (ha : ComputableInPolyTime aList input (encList encNat))
    (hs : ComputableInPolyTime sList input (encList encNat))
    (her : ComputableInPolyTime erList input (encList encIntBin))
    (hsInt : ComputableInPolyTime sInt input encIntBin)
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime
      (fun a => negacyclicMulBodyEntry (d a) (w a) (Q a) (aList a) (sList a) (erList a)
        (sInt a) (t a))
      input encNat := by
  unfold negacyclicMulBodyEntry
  polytime

private def computeHintlessQueryWord (n w m Q c B j : ℕ) (crsWord sWord : List Bool)
    (eList : List ℤ) (srList : List ℕ) (ArList : List (List ℕ)) (erList : List (List ℤ)) :
    List Bool :=
  computeSimplePIRQueryWord n w c B j crsWord sWord eList ++
    (List.range n).flatMap fun k =>
      let sInt := centeredSecretLift w (Cslib.Matrix.binaryEntry n w sWord 0 k)
      let ak := ArList.getD k []
      let ek := erList.getD k []
      ((List.range (2 ^ m)).flatMap fun t => Cslib.BitString.lowBits Q.size (ak.getD t 0 % Q)) ++
      ((List.range (2 ^ m)).flatMap fun t =>
        Cslib.BitString.lowBits Q.size (negacyclicMulBodyEntry (2 ^ m) w Q ak srList ek sInt t))

private theorem computeHintlessQueryWord_eq {r c B n w m Q : ℕ} [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (sWord : List Bool)
    (e : Fin c → ℤ) (j : Fin c) (srList : List ℕ) (ArList : List (List ℕ))
    (e_r : Fin n → Fin (2 ^ m) → ℤ) :
    computeHintlessQueryWord n w m Q c B j.val (Cslib.Matrix.toBinary A) sWord (List.ofFn e)
        srList ArList (List.ofFn fun k => List.ofFn (e_r k)) =
      serializeHintlessQueryFixed
        (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
          A (LWE.decodeSecret n w sWord) (fun k => ((LWE.decodeSecret n w sWord) k).valMinAbs)
          e j (Negacyclic.ofCoeffs (decodePolyList (2 ^ m) Q srList))
          (fun k => Negacyclic.ofCoeffs (decodeMatList n (2 ^ m) Q ArList k))
          (fun k => Negacyclic.ofCoeffs (e_r k))) := by
  simp only [computeHintlessQueryWord, serializeHintlessQueryFixed, computeSimplePIRQueryWord_eq]
  refine congrArg₂ (· ++ ·) rfl (flatMap_rlweCtVecFixed_eq _ _ _ (fun k t => ?_) (fun k t => ?_))
  · simp only [hintlessQuery, decodeMatList, Negacyclic.coeffs_ofCoeffs, ZMod.val_natCast]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, t.isLt, ↓reduceDIte,
      Option.getD_some, centeredSecretLift_binaryEntry, negacyclicMulBodyEntry,
      List.map_range_eq_ofFn, List.sum_ofFn]
    rw [← ZMod.val_intCast, Int.toNat_natCast]
    congr 1
    simp only [hintlessQuery, HintlessPIRParams.rlweScale, HintlessPIRParams.q, decodePolyList,
      Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_mul, negacyclicMul,
      _root_.Matrix.mulVec, dotProduct, castPoly, coeffs_mapPoly, Algebra.algebraMap_eq_smul_one,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one,
      Int.coe_castRingHom, Int.cast_add, Int.cast_sum, Fin.eta]
    rw [add_right_comm]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => ?_) ?_) rfl
    · by_cases hle : u ≤ t
      · have hle' : u.val ≤ t.val := hle
        simp [hle, hle', rotMatrix, decodeMatList]
      · have hle' : ¬ u.val ≤ t.val := hle
        simp [hle, hle', rotMatrix, neg_mul, decodeMatList]
    · rcases t with ⟨_ | t', htlt⟩ <;> simp [-Int.natCast_ediv]

@[local fun_prop] private theorem computableInPolyTime_computeHintlessQueryWord {α : Type}
    {input : α ↪ List Bool} {n w m Q j : α → ℕ} {crsWord sWord : α → List Bool}
    {eList : α → List ℤ} {srList : α → List ℕ}
    {ArList : α → List (List ℕ)} {erList : α → List (List ℤ)} (c B : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hd : ComputableInPolyTime (fun a => 2 ^ m a) input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hj : ComputableInPolyTime j input encUnary)
    (hcrs : ComputableInPolyTime crsWord input encBits)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (he : ComputableInPolyTime eList input (encList encIntBin))
    (hsr : ComputableInPolyTime srList input (encList encNat))
    (hAr : ComputableInPolyTime ArList input (encList (encList encNat)))
    (her : ComputableInPolyTime erList input (encList (encList encIntBin))) :
    ComputableInPolyTime
      (fun a => computeHintlessQueryWord (n a) (w a) (m a) (Q a) c B (j a)
        (crsWord a) (sWord a) (eList a) (srList a) (ArList a) (erList a))
      input encBits := by
  realize_ppt [computeHintlessQueryWord]

/-- Uniform strict-PPT word-level query sampler for `hintlessApproxQueryWordLaw`. -/
noncomputable def hintlessQueryWordSamp (n w η m Q η_rlwe : ℕ → ℕ)
    (r c B : ℕ) (κ : ℕ) (crsWord : List Bool) (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let sWord ← sampleApproxNonzeroBits (n κ * w κ) κ
  let eList ← OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η κ))
  let s_rList ← sampleApproxNonzeroPolyList (2 ^ m κ) (Q κ) κ
  let A_rList ← sampleApproxNonzeroMatList (n κ) (2 ^ m κ) (Q κ) κ
  let e_rList ← OracleComp.replicate (n κ)
    (OracleComp.replicate (2 ^ m κ) (ProbComp.sampleCenteredBinomial (η_rlwe κ)))
  return computeHintlessQueryWord (n κ) (w κ) (m κ) (Q κ) c B (gridColVal idx) crsWord sWord eList
    s_rList A_rList e_rList

/-- Approximate per-query wire distribution replacing exact nonzero uniform sampling in
`hintlessQueryWordLaw` with rejection-trial `sampleApproxNonzero*` samplers. -/
noncomputable def hintlessApproxQueryWordLaw {r : ℕ} (n w η m Q η_rlwe : ℕ)
    (c B prec : ℕ) (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
    (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let sWord ← sampleApproxNonzeroBits (n * w) prec
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  let s_rList ← sampleApproxNonzeroPolyList (2 ^ m) Q prec
  let A_rList ← sampleApproxNonzeroMatList n (2 ^ m) Q prec
  let e_r ← OracleComp.replicateFin n
    (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
  let P : HintlessPIRParams := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
  let s := LWE.decodeSecret n w sWord
  let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
    (Negacyclic.ofCoeffs (decodePolyList (2 ^ m) Q s_rList))
    (fun k => Negacyclic.ofCoeffs (decodeMatList n (2 ^ m) Q A_rList k))
    (fun k => Negacyclic.ofCoeffs (e_r k))
  return serializeHintlessQueryFixed q

/-- `hintlessQueryWordSamp` has the exact law of `hintlessApproxQueryWordLaw`. -/
theorem eval_hintlessQueryWordSamp_eq {n w η m Q η_rlwe : ℕ → ℕ} {r c B κ : ℕ}
    [NeZero (Q κ)] (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (idx : Fin r × Fin c) :
    ProbComp.eval (hintlessQueryWordSamp n w η m Q η_rlwe r c B κ (Cslib.Matrix.toBinary A) idx) =
      ProbComp.eval (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ)
        c B κ A idx) := by
  simp only [hintlessQueryWordSamp, hintlessApproxQueryWordLaw, gridColVal,
    ← OracleComp.map_ofFn_replicateFin, ProbComp.eval_replicateFin_map_coords (n κ) _ List.ofFn,
    pmf_norm]
  exact congrArg (PMF.bind _) (funext fun sWord => congrArg (PMF.bind _) (funext fun e =>
    congrArg (PMF.bind _) (funext fun srList => congrArg (PMF.bind _) (funext fun ArList =>
      congrArg (PMF.bind _) (funext fun e_r =>
        congrArg PMF.pure (computeHintlessQueryWord_eq A sWord e idx.2 srList ArList e_r))))))

/-- `hintlessQueryWordSamp` is uniform strict-PPT. -/
theorem isPPT_hintlessQueryWordSamp {n w η m Q η_rlwe : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => hintlessQueryWordSamp n w η m Q η_rlwe r c B p.1 p.2.1 p.2.2) := by
  have hcb : IsPPTOn encUnary encIntBin (fun κ => ProbComp.sampleCenteredBinomial (η κ)) :=
    ComputableInPolyTime.sampleCenteredBinomial hη
  have hcbR : IsPPTOn encUnary encIntBin (fun κ => ProbComp.sampleCenteredBinomial (η_rlwe κ)) :=
    ComputableInPolyTime.sampleCenteredBinomial hη_rlwe
  have hs : IsPPTOn encUnary encBits (fun κ => sampleApproxNonzeroBits (n κ * w κ) κ) :=
    isPPTOn_sampleApproxNonzeroBits (by realize_ppt) ComputableInPolyTime.id'
  have hsr : IsPPTOn encUnary (encList encNat)
      (fun κ => sampleApproxNonzeroPolyList (2 ^ m κ) (Q κ) κ) :=
    isPPTOn_sampleApproxNonzeroPolyList hd hQ ComputableInPolyTime.id'
  have hAr : IsPPTOn encUnary (encList (encList encNat))
      (fun κ => sampleApproxNonzeroMatList (n κ) (2 ^ m κ) (Q κ) κ) :=
    isPPTOn_sampleApproxNonzeroMatList hn hd hQ ComputableInPolyTime.id'
  realize_ppt [hintlessQueryWordSamp]

/-! ### 5. Statistical Closeness Bounds -/

/-- Statistical closeness between exact `hintlessQueryWordLaw` and `hintlessApproxQueryWordLaw`. -/
theorem closeTo_hintlessQueryWordLaw_approx {r : ℕ} (n w η m Q η_rlwe c B prec : ℕ)
    [NeZero Q] (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    CloseTo
      (ProbComp.eval (hintlessQueryWordLaw n w η m Q η_rlwe c B A idx))
      (ProbComp.eval (hintlessApproxQueryWordLaw n w η m Q η_rlwe c B prec A idx))
      ((((prec * (1 + n) * 2 ^ m + 3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
  have hs := (closeTo_decodeSecret_sampleApproxNonzeroBits n w prec).symm
  let eS : (Fin (2 ^ m) → ZMod Q) ≃ (Fin 1 → Fin (2 ^ m) → ZMod Q) :=
    (Equiv.funUnique (Fin 1) (Fin (2 ^ m) → ZMod Q)).symm
  have hsr : CloseTo (ProbComp.eval (sampleNonzero (Fin 1 → Fin (2 ^ m) → ZMod Q)))
      ((ProbComp.eval (sampleApproxNonzeroPolyList (2 ^ m) Q prec)).map
        (fun xs => eS (decodePolyList (2 ^ m) Q xs)))
      ((((prec * 2 ^ m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
    have h := (closeTo_decodePolyList_sampleApproxNonzeroPolyList (2 ^ m) Q prec).symm.map eS
    rwa [eval_sampleNonzero_map_equiv eS rfl, PMF.map_comp] at h
  let eM : (Fin n → Fin (2 ^ m) → ZMod Q) ≃
      _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) :=
    Equiv.piCongrRight fun _ => eS
  have hAr : CloseTo (ProbComp.eval (sampleNonzero
        (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))))
      ((ProbComp.eval (sampleApproxNonzeroMatList n (2 ^ m) Q prec)).map
        (fun xss => eM (decodeMatList n (2 ^ m) Q xss)))
      ((((prec * n * 2 ^ m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0)) := by
    have h := (closeTo_decodeMatList_sampleApproxNonzeroMatList n (2 ^ m) Q prec).symm.map eM
    rwa [eval_sampleNonzero_map_equiv eM rfl, PMF.map_comp] at h
  simp only [hintlessQueryWordLaw, hintlessApproxQueryWordLaw, pmf_norm]
  have hstep := hs.bind fun s _ =>
    CloseTo.bind_right
      (ProbComp.eval (OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η))) fun e _ =>
      hsr.bind fun s_r _ =>
        hAr.bind fun A_r _ =>
          CloseTo.refl ((ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
            (ProbComp.sampleCenteredBinomial η_rlwe)))).bind fun e_r =>
            PMF.pure (serializeHintlessQueryFixed
              (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q } A s
                (fun k => (s k).valMinAbs) e idx.2 (Negacyclic.ofCoeffs (s_r 0))
                (fun k => Negacyclic.ofCoeffs (A_r k 0)) fun k => Negacyclic.ofCoeffs (e_r k))))
  simp only [PMF.bind_map, Function.comp_def, eS, eM] at hstep
  refine hstep.mono ?_
  rw [add_zero, ← ENNReal.coe_pow, ← ENNReal.coe_add, ← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
  rw [inv_pow, ← one_div, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_one_add,
    show 1 + (prec * 2 ^ m + 1 + (prec * n * 2 ^ m + 1)) = prec * (1 + n) * 2 ^ m + 3 by ring]

/-! ### 6. Rank-1 Module-LWE Sample Word Codecs -/

/-- Decides whether row `0` of an encoded rank-1 Module-LWE sample word `sw` is all zero. -/
@[expose] def isZeroMLWERow0Word (d : ℕ) (sw : List Bool) : Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode sw
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  (List.range d).all fun t => decide ((mat.getD t []).getD 0 0 = 0)

/-- `isZeroMLWERow0Word` matches `decide (A ⟨0, hn⟩ 0 = 0)` on `ModuleLWE.encodeSample`. -/
theorem isZeroMLWERow0Word_encodeSample {n d Q : ℕ} [NeZero Q] (hn : 0 < n)
    (A : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q)) (b : Fin n → Fin d → ZMod Q) :
    isZeroMLWERow0Word d (ModuleLWE.encodeSample (A, b)) = decide (A ⟨0, hn⟩ 0 = 0) := by
  unfold isZeroMLWERow0Word ModuleLWE.encodeSample ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, funext_iff, Pi.zero_apply]
  have hcell (t : Fin d) :
      ((List.ofFn fun i : Fin (n * d) => List.ofFn fun j : Fin (1 * d) =>
        (expandModuleMatrix A i j).val).getD t.val []).getD 0 0 = (A ⟨0, hn⟩ 0 t).val := by
    have hidx : t.val < n * d := lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left d hn)
    have h0 : 0 < 1 * d := by simpa using t.pos
    have hp : (⟨t.val, hidx⟩ : Fin (n * d)) = finProdFinEquiv (⟨0, hn⟩, t) :=
      Fin.ext (by simp [finProdFinEquiv_apply_val])
    have hc : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨0, t.pos⟩) :=
      Fin.ext (by simp [finProdFinEquiv_apply_val])
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, dite_eq_left h0,
      Option.getD_some, hp, hc, expandModuleMatrix_apply, rotMatrix, _root_.Matrix.of_apply,
      Nat.zero_le, ↓reduceDIte, Nat.sub_zero, Fin.eta]
  refine ⟨fun h t => ?_, fun h t ht => ?_⟩
  · have ht := h t.val t.isLt
    rw [hcell t] at ht
    exact ZMod.val_injective Q (by simpa using ht)
  · rw [hcell ⟨t, ht⟩, h ⟨t, ht⟩]
    exact ZMod.val_zero

private def rotMatEntryList (d Q : ℕ) (aRow : List ℕ) (r s : ℕ) : ℕ :=
  if decide (s ≤ r) then aRow.getD (r - s) 0 % Q
  else (Q - aRow.getD (d + r - s) 0 % Q) % Q

/-- Executable word builder for the hybrid rank-1 Module-LWE sample `(A', v)`. -/
def buildHybridMLWESampleWord (n d Q jNat : ℕ) (aList uList : List (List ℕ))
    (sw : List Bool) (eList : List (List ℤ)) : List Bool :=
  let b0List := ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode sw).2
  let j := jNat % n
  let matRows : List (List ℕ) := (List.range n).flatMap fun k =>
    let aRow := aList.getD k []
    (List.range d).map fun r => (List.range d).map fun s => rotMatEntryList d Q aRow r s
  let bVec : List ℕ := (List.range n).flatMap fun k =>
    (List.range d).map fun t =>
      if decide (k < j) then (uList.getD k []).getD t 0 % Q
      else if decide (k = j) then b0List.getD t 0
      else (((eList.getD k []).getD t 0) % (Q : ℤ)).toNat
  encProd encBits (encList encNat) (encList (encList encNat) matRows, bVec)

/-- `buildHybridMLWESampleWord` matches `ModuleLWE.encodeSample (A', v)`. -/
theorem buildHybridMLWESampleWord_eq {n d Q : ℕ} [NeZero Q] (hn : 0 < n) (jNat : ℕ)
    (A : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q)) (b : Fin n → Fin d → ZMod Q)
    (aList uList : List (List ℕ)) (e : Fin n → Fin d → ℤ) :
    let j : Fin n := ⟨jNat % n, Nat.mod_lt jNat hn⟩
    let A' : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) :=
      _root_.Matrix.of fun k _ => decodeMatList n d Q aList k
    let v : Fin n → Fin d → ZMod Q := fun k =>
      if k.val < j.val then decodeMatList n d Q uList k
      else if k = j then b ⟨0, hn⟩
      else fun t => (e k t : ZMod Q)
    buildHybridMLWESampleWord n d Q jNat aList uList (ModuleLWE.encodeSample (A, b))
        (List.ofFn fun k => List.ofFn (e k)) =
      ModuleLWE.encodeSample (A', v) := by
  intro j A' v
  have hflat {α : Type} (f : ℕ → ℕ → α) :
      ((List.range n).flatMap fun k => (List.range d).map fun r => f k r) =
        List.ofFn fun i : Fin (n * d) =>
          f (finProdFinEquiv.symm i).1.val (finProdFinEquiv.symm i).2.val := by
    rw [← List.flatMap_ofFn_prod (f := fun (k : Fin n) (r : Fin d) => f k.val r.val),
      List.flatMap_def, List.flatMap_def, List.map_range_eq_ofFn, ← List.ofFn_eq_map]
    exact congrArg List.flatten (congrArg List.ofFn (funext fun k => List.map_range_eq_ofFn _ _))
  unfold buildHybridMLWESampleWord ModuleLWE.encodeSample ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat))
    (Prod.ext (congrArg (encList (encList encNat)) ?_) ?_)
  · rw [hflat]
    refine congrArg List.ofFn (funext fun i => ?_)
    obtain ⟨⟨k, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Equiv.symm_apply_apply, List.map_range_eq_ofFn]
    refine List.ext_getElem (by simp) fun col h1 _ => ?_
    have hcol : col < d := by simpa using h1
    have hc : (⟨col, by omega⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨col, hcol⟩) :=
      Fin.ext (by simp [finProdFinEquiv_apply_val])
    rw [List.getElem_ofFn, List.getElem_ofFn, hc, expandModuleMatrix_apply]
    simp only [rotMatEntryList, rotMatrix, _root_.Matrix.of_apply, A', decodeMatList]
    by_cases hle : col ≤ r.val
    · simp [hle, ZMod.val_natCast]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      set x : ZMod Q := (((aList.getD k.val []).getD (d + r.val - col) 0 : ℕ) : ZMod Q)
      have hxval : x.val = (aList.getD k.val []).getD (d + r.val - col) 0 % Q := by
        simp [x, ZMod.val_natCast]
      rw [← hxval, ZMod.neg_val']
  · dsimp only
    rw [hflat]
    refine congrArg List.ofFn (funext fun i => ?_)
    obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Equiv.symm_apply_apply, flattenPolyVec_apply]
    change (if decide (k.val < j.val) then _ else if decide (k.val = j.val) then _ else _) = _
    by_cases hlt : k.val < j.val
    · simp [hlt, show k < j from hlt, v, decodeMatList, ZMod.val_natCast]
    · by_cases heq : k = j
      · subst heq
        have htlt : t.val < n * d := lt_of_lt_of_le t.isLt (Nat.le_mul_of_pos_left d hn)
        have hp : (⟨t.val, htlt⟩ : Fin (n * d)) = finProdFinEquiv (⟨0, hn⟩, t) :=
          Fin.ext (by simp [finProdFinEquiv_apply_val])
        simp [v, List.getD_eq_getElem?_getD, htlt, hp]
      · simp only [hlt, show k.val ≠ j.val from fun h => heq (Fin.ext h), decide_false,
          Bool.false_eq_true, ↓reduceIte, heq, v, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          k.isLt, t.isLt, ↓reduceDIte, Option.getD_some, ← ZMod.val_intCast, Int.toNat_natCast]

/-- `buildHybridMLWESampleWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_buildHybridMLWESampleWord {α : Type}
    {input : α ↪ List Bool}
    {n d Q jNat : α → ℕ} {aList uList : α → List (List ℕ)} {sw : α → List Bool}
    {eList : α → List (List ℤ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hj : ComputableInPolyTime jNat input encNat)
    (ha : ComputableInPolyTime aList input (encList (encList encNat)))
    (hu : ComputableInPolyTime uList input (encList (encList encNat)))
    (hsw : ComputableInPolyTime sw input encBits)
    (he : ComputableInPolyTime eList input (encList (encList encIntBin))) :
    ComputableInPolyTime
      (fun a => buildHybridMLWESampleWord (n a) (d a) (Q a) (jNat a) (aList a) (uList a) (sw a)
        (eList a))
      input encBits := by
  have hmat : ComputableInPolyTime (fun a =>
      (List.range (n a)).flatMap fun k =>
        let aRow := (aList a).getD k []
        (List.range (d a)).map fun r =>
          (List.range (d a)).map fun s => rotMatEntryList (d a) (Q a) aRow r s)
      input (encList (encList encNat)) := by realize_ppt [rotMatEntryList]
  have hb0 : ComputableInPolyTime (fun a =>
      ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (sw a)).2)
      input (encList encNat) := by realize_ppt
  have hjMod : ComputableInPolyTime (fun a => jNat a % n a) input encNat := by
    have _ := ComputableInPolyTime.unary_to_binary.comp hn
    realize_ppt
  have hb : ComputableInPolyTime (fun a =>
      (List.range (n a)).flatMap fun k =>
        (List.range (d a)).map fun t =>
          if decide (k < jNat a % n a) then ((uList a).getD k []).getD t 0 % Q a
          else if decide (k = jNat a % n a) then
            (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (sw a)).2).getD t 0
          else ((((eList a).getD k []).getD t 0) % (Q a : ℤ)).toNat)
      input (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have h1 := ComputableInPolyTime.fst input encUnary
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hd.comp h1)) ?_
    have h2 := ComputableInPolyTime.fst (encProd input encUnary) encUnary
    have h12 := h1.comp h2
    have hkb := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd input encUnary).comp h2)
    have _ := hu.comp h12
    have _ := hQ.comp h12
    have _ := hb0.comp h12
    exact (ComputableInPolyTime.binary_lt.comp (hkb.prod (hjMod.comp h12))).ite (by realize_ppt)
      ((ComputableInPolyTime.beq hkb (hjMod.comp h12)).ite (by realize_ppt)
        (ComputableInPolyTime.intBin_emodNat' (by
          have _ := he.comp h12
          realize_ppt) (hQ.comp h12)))
  exact (ComputableInPolyTime.of_eq (f := encProd encBits (encList encNat))
    (encIn := encProd encBits (encList encNat)) (encOut := encBits) fun _ => rfl).comp
    (((ComputableInPolyTime.of_eq (f := encList (encList encNat))
      (encIn := encList (encList encNat)) (encOut := encBits) fun _ => rfl).comp hmat).prod hb)

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIRInternal
