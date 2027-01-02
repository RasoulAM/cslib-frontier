/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import CslibFrontier.Probability.Uniform.Nonzero

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Nonzero-Sampling LWE Reductions and Word Codecs for Offline-Online PIR

Factors the LWE nonzero-CRS / nonzero-secret conditioning reduction, CRS extraction codec, and
bounded-trial approximate nonzero bit-word samplers shared by both offline-hint SimplePIR
(`OfflineOnline.SimplePIR`) and zero-hint HintlessPIR (`OfflineOnline.HintlessPIR`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.lweMaskNonzeroCRS`: masks an LWE distinguisher to
  output `false` on `A = 0` in positive dimensions.
* `Cslib.Crypto.Protocols.PIR.Computational.lweZeroSecretHybridDist`: coordinate-`j` row-0
  zero-secret LWE hybrid distinguisher.
* `Cslib.Crypto.Protocols.PIR.Computational.extractSimplePIRCRSWord`: extracts
  `Cslib.Matrix.toBinary A` from a serialized LWE augmented matrix `[b | A]`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.exists_ne_zero_vec`,
  `Cslib.Crypto.Protocols.PIR.Computational.exists_ne_zero_mat`: positive-dimension LWE secret and
  matrix spaces contain nonzero elements.
* `Cslib.Crypto.Protocols.PIR.Computational.advantage_lwe_sampleNonzero_le`: unconditional concrete
  reduction from nonzero-CRS, nonzero-secret LWE to standard uniform `LWE.advantage`.
* `Cslib.Crypto.Protocols.PIR.Computational.negligible_lwe_sampleNonzero`: asymptotic uniform
  strict-PPT lifting from `DecisionLWE` to nonzero-CRS, nonzero-secret LWE.
* `Cslib.Crypto.Protocols.PIR.Computational.extractSimplePIRCRSWord_eq`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_extractSimplePIRCRSWord`:
  correctness and polynomial-time computability of CRS extraction.
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_sampleApproxNonzeroBits`,
  `Cslib.Crypto.Protocols.PIR.Computational.closeTo_decodeSecret_sampleApproxNonzeroBits`,
  `Cslib.Crypto.Protocols.PIR.Computational.closeTo_ofBinary_sampleApproxNonzeroBits`:
  uniform strict-PPT realization and statistical closeness of `sampleApproxNonzeroBits` for LWE
  secrets and matrices.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-- Positive-dimension vector space over `ZMod (2 ^ w)` contains a nonzero element. -/
theorem exists_ne_zero_vec {n w : ℕ} (hn : 0 < n) (hw : 0 < w) :
    ∃ s : Fin n → ZMod (2 ^ w), s ≠ 0 := by
  have : Fact (1 < 2 ^ w) := ⟨Nat.one_lt_two_pow hw.ne'⟩
  refine ⟨LWE.fallbackSecret n w, fun h => one_ne_zero (α := ZMod (2 ^ w)) ?_⟩
  simpa [LWE.fallbackSecret] using congrFun h ⟨0, hn⟩

/-- Positive-dimension matrix space over `ZMod (2 ^ w)` contains a nonzero element. -/
theorem exists_ne_zero_mat {c n w : ℕ} (hc : 0 < c) (hn : 0 < n) (hw : 0 < w) :
    ∃ A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)), A ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_ne_zero_vec hn hw
  refine ⟨_root_.Matrix.of fun _ => s, fun h => hs (funext fun k => ?_)⟩
  simpa using congrFun (congrFun h ⟨0, hc⟩) k

/-- Mask an LWE distinguisher to output `false` when `A = 0` in positive dimensions. -/
@[expose] def lweMaskNonzeroCRS {c n w : ℕ}
    (D : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)) → (Fin c → ZMod (2 ^ w)) → ProbComp Bool)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    ProbComp Bool :=
  if 0 < c ∧ 0 < n ∧ 0 < w ∧ A = 0 then pure false else D A b

/-- Coordinate-`j` zero-secret LWE hybrid distinguisher: triggers when row `0` of `A` is zero
(giving `b 0 = e 0` in the real game and uniform `b 0` in the random game), resamples `(A', u, e)`,
plugs `b 0` into slot `j`, and invokes `lweMaskNonzeroCRS D`. -/
@[expose] noncomputable def lweZeroSecretHybridDist {c n w : ℕ} (η : ℕ)
    (D : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)) → (Fin c → ZMod (2 ^ w)) → ProbComp Bool)
    (j : Fin c) (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
    (b : Fin c → ZMod (2 ^ w)) : ProbComp Bool :=
  let row0 : Fin c := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  if A row0 = 0 then do
    let A' ← LWE.sampleMatrix c n w
    let u ← LWE.sampleVector c w
    let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
    let v : Fin c → ZMod (2 ^ w) := fun i =>
      if i.val < j.val then u i else if i = j then b row0 else (e i : ZMod (2 ^ w))
    lweMaskNonzeroCRS D A' v
  else pure false

/-- **Generic nonzero-CRS and nonzero-secret LWE reduction**: distinguishing a nonzero-CRS,
nonzero-secret LWE sample from a nonzero-CRS uniform sample costs at most `4` times the masked
`LWE.advantage` plus the `c`-term zero-secret coordinate hybrid sum, unconditionally across all
dimensions `(c, n, w, η)`. -/
theorem advantage_lwe_sampleNonzero_le (c n w η : ℕ)
    (D : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)) → (Fin c → ZMod (2 ^ w)) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval do
          let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
          let s ← sampleNonzero (Fin n → ZMod (2 ^ w))
          let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
          D A (A *ᵥ s + fun k => (e k : ZMod (2 ^ w))))
        (ProbComp.eval do
          let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
          let b ← LWE.sampleVector c w
          D A b) ≤
      4 * (LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
            (PMF.pi fun _ : Fin c => LWE.noiseLaw w η) (lweMaskNonzeroCRS D) +
          ∑ j : Fin c,
            LWE.advantage (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
              (PMF.pi fun _ : Fin c => LWE.noiseLaw w η) (lweZeroSecretHybridDist η D j)) := by
  let μA := PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
  let μS := PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  let μE := PMF.pi fun _ : Fin c => LWE.noiseLaw w η
  conv_lhs => simp only [LWE.eval_sampleVector, pmf_norm, show ∀ A s,
    (ProbComp.eval (OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η))).bind
      (fun e => ProbComp.eval (D A (A *ᵥ s + fun k => (e k : ZMod (2 ^ w))))) =
    μE.bind fun e => ProbComp.eval (D A (A *ᵥ s + e)) from fun A s => by
      simp only [μE, ← LWE.eval_errorVector_mod c w η, PMF.bind_map, Function.comp_def]]
  by_cases hpos : 0 < c ∧ 0 < n ∧ 0 < w
  · rcases hpos with ⟨hc, hn, hw⟩
    refine (advantage_sampleNonzero_pair_le (exists_ne_zero_mat hc hn hw)
      (fun A s => μE.bind fun e => ProbComp.eval (D A (A *ᵥ s + e)))
      (fun A => (PMF.uniformOfFintype _).bind fun b => ProbComp.eval (D A b))
      (fun A s => μE.bind fun e => ProbComp.eval (lweMaskNonzeroCRS D A (A *ᵥ s + e)))
      (fun A => (PMF.uniformOfFintype _).bind fun b => ProbComp.eval (lweMaskNonzeroCRS D A b))
      (fun A _ => by by_cases hA : A = 0 <;> simp [hA, lweMaskNonzeroCRS, hc, hn, hw,
        PMF.bind_const])
      (fun A => by by_cases hA : A = 0 <;> simp [hA, lweMaskNonzeroCRS, hc, hn, hw,
        PMF.bind_const])
      ).trans (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_) ?_) bot_le)
    · refine congrArg₂ Game.advantage ?_ ?_
      · simp only [LWE.realGame, LWE.eval_realExperiment, μE]
        pmf_swap
      · simp [LWE.randomGame, LWE.eval_randomExperiment]
    · have h0 := advantage_row0_hybrid_sum_le (Row := Fin n → ZMod (2 ^ w))
        (sampleRow := fun A s e => A *ᵥ s + e)
        (fun A s e i hi => by simp [_root_.Matrix.mulVec, dotProduct, hi])
        (LWE.noiseLaw w η) (lweMaskNonzeroCRS D)
      simp only [← show μA = PMF.uniformOfFintype (Fin c → Fin n → ZMod (2 ^ w)) by congr 1] at h0
      refine (le_of_eq ?_).trans (h0.trans_eq (Finset.sum_congr rfl fun j _ => ?_))
      · simp only [μE, _root_.Matrix.mulVec_zero, zero_add]
        congr 1
      · have heval A b : ProbComp.eval (lweZeroSecretHybridDist η D j A b) =
            if A ⟨0, Nat.zero_lt_of_lt j.isLt⟩ = 0 then μA.bind fun A' =>
              (PMF.uniformOfFintype (Fin c → ZMod (2 ^ w))).bind fun u => μE.bind fun e =>
                ProbComp.eval (lweMaskNonzeroCRS D A' fun i => if i.val < j.val then u i
                  else if i = j then b ⟨0, Nat.zero_lt_of_lt j.isLt⟩ else e i)
            else PMF.pure false := by
          dsimp only [lweZeroSecretHybridDist]
          split_ifs <;> simp only [LWE.eval_sampleMatrix, LWE.eval_sampleVector, μA, μE,
            ← LWE.eval_errorVector_mod c w η, pmf_norm]
        refine congrArg₂ Game.advantage ?_ ?_
        · simp only [LWE.realGame, LWE.eval_realExperiment, heval, μA, μE, pmf_norm]
          pmf_swap
        · simp only [LWE.randomGame, LWE.eval_randomExperiment, heval, μA, μE, pmf_norm]
          congr!
  · rcases (by omega : (c = 0 ∨ w = 0) ∨ n = 0) with hsub | rfl
    · have : Subsingleton (Fin c → ZMod (2 ^ w)) := hsub.elim (· ▸ inferInstance)
        (· ▸ inferInstanceAs (Subsingleton (Fin c → ZMod 1)))
      simp [show ∀ A v, D A v = D A 0 from fun A v => congrArg (D A) (Subsingleton.elim v 0),
        PMF.bind_const]
    · rw [eval_sampleNonzero_of_forall_eq_zero (fun (_ : _root_.Matrix (Fin c) (Fin 0) _) =>
          Matrix.ext fun _ j => j.elim0),
        eval_sampleNonzero_of_forall_eq_zero (fun (_ : Fin 0 → _) => funext fun i => i.elim0),
        show lweMaskNonzeroCRS D = D from funext₂ fun _ _ => by simp [lweMaskNonzeroCRS]]
      refine (le_of_eq (congrArg₂ Game.advantage ?_ ?_)).trans
        (le_self_add.trans (le_mul_of_one_le_left bot_le (by norm_num)))
      · simp only [LWE.realGame, LWE.eval_realExperiment, μE]
        pmf_swap
      · simp [LWE.randomGame, LWE.eval_randomExperiment]

/-! ### CRS Extraction Codec and Approximate Nonzero Bit-Word Samplers -/

/-- Extract the serialized CRS matrix word `Cslib.Matrix.toBinary A` from a serialized LWE
augmented matrix `[b | A]`. -/
def extractSimplePIRCRSWord (c n w : ℕ) (matWord : List Bool) : List Bool :=
  (List.range c).flatMap fun row =>
    (List.range n).flatMap fun col =>
      Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w matWord row (col + 1))

/-- `extractSimplePIRCRSWord` recovers `Cslib.Matrix.toBinary A` from
`Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)`. -/
theorem extractSimplePIRCRSWord_eq {c n w : ℕ}
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    extractSimplePIRCRSWord c n w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      Cslib.Matrix.toBinary A := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [extractSimplePIRCRSWord, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val, LWE.binaryEntry_toBinary_augmentedMatrix_succ]

/-- `extractSimplePIRCRSWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractSimplePIRCRSWord {α : Type} {input : α ↪ List Bool}
    {n w : α → ℕ} {matWord : α → List Bool} (c : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hmat : ComputableInPolyTime matWord input encBits) :
    ComputableInPolyTime
      (fun a => extractSimplePIRCRSWord c (n a) (w a) (matWord a)) input encBits := by
  unfold extractSimplePIRCRSWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range c)) ?_
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst input encUnary))) ?_
  have hfirst := (ComputableInPolyTime.fst input encUnary).comp
    (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
  have hn1 := hn.comp hfirst
  have hw1 := hw.comp hfirst
  have hmat1 := hmat.comp hfirst
  realize_ppt

/-- `sampleApproxNonzeroBits` is uniform strict-PPT for unary length and trial count. -/
@[fun_prop] theorem isPPTOn_sampleApproxNonzeroBits {α : Type} {input : α ↪ List Bool}
    {len trials : α → ℕ}
    (hlen : ComputableInPolyTime len input encUnary)
    (htrials : ComputableInPolyTime trials input encUnary) :
    IsPPTOn input encBits (fun a => sampleApproxNonzeroBits (len a) (trials a)) := by
  have hrep : IsPPTOn input (encList encBits)
      (fun a => OracleComp.replicate (trials a) (BitString.sampleList (len a))) :=
    (ComputableInPolyTime.sampleList hlen).replicate htrials
  have hsel : ComputableInPolyTime
      (fun p : α × List (List Bool) =>
        firstNonzero (fun word : List Bool => !word.any id) (Cslib.BitString.lowBits (len p.1) 1)
          p.2)
      (encProd input (encList encBits)) encBits := by
    have _ := hlen.comp (ComputableInPolyTime.fst input (encList encBits))
    realize_ppt [firstNonzero]
  simpa only [sampleApproxNonzeroBits] using hrep.map_with hsel

/-- Decoding `sampleApproxNonzeroBits (n * w) t` via `LWE.decodeSecret` is within `(2⁻¹) ^ t` of
`sampleNonzero (Fin n → ZMod (2 ^ w))`. -/
theorem closeTo_decodeSecret_sampleApproxNonzeroBits (n w t : ℕ) :
    CloseTo
      ((ProbComp.eval (sampleApproxNonzeroBits (n * w) t)).map (LWE.decodeSecret n w))
      (ProbComp.eval (sampleNonzero (Fin n → ZMod (2 ^ w))))
      ((2 : ℝ≥0)⁻¹ ^ t) := by
  have hclose : CloseTo ((ProbComp.eval (BitString.sampleList (n * w))).map (LWE.decodeSecret n w))
      (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (0 : ℝ≥0) := by
    rw [BitString.eval_sampleList, LWE.map_ofRowWord_uniformList]
    exact CloseTo.refl _
  have hzero : ∀ b ∈ (ProbComp.eval (BitString.sampleList (n * w))).support,
      (!b.any id) = decide (LWE.decodeSecret n w b = 0) := by
    intro b hb
    rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hb
    have hany := Cslib.Matrix.any_toBinary_eq_decide_ne_zero (Cslib.Matrix.ofBinary 1 n w b)
    rw [Cslib.Matrix.toBinary_ofBinary (rows := 1) (cols := n) (w := w)
      (by simpa only [Nat.one_mul] using hb)] at hany
    have hmat : (Cslib.Matrix.ofBinary 1 n w b ≠ 0) ↔ LWE.decodeSecret n w b ≠ 0 :=
      ⟨fun hne h0 => hne (Matrix.ext fun i j => Fin.eq_zero i ▸ congrFun h0 j),
       fun hne h0 => hne (funext fun j => congrFun (congrFun h0 0) j)⟩
    rw [hany]
    by_cases hs : LWE.decodeSecret n w b = 0 <;> simp [hmat, hs]
  simpa only [sampleApproxNonzeroBits, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
    mul_zero, zero_add, ENNReal.coe_pow] using
    closeTo_replicate_firstNonzero (BitString.sampleList (n * w)) (LWE.decodeSecret n w)
      (fun word => !word.any id) (Cslib.BitString.lowBits (n * w) 1) 0 t hclose hzero

/-- Decoding `sampleApproxNonzeroBits (c * n * w) t` via `Cslib.Matrix.ofBinary c n w` is within
`(2⁻¹) ^ t` of `sampleNonzero (Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))`. -/
theorem closeTo_ofBinary_sampleApproxNonzeroBits (c n w t : ℕ) :
    CloseTo
      ((ProbComp.eval (sampleApproxNonzeroBits (c * n * w) t)).map (Cslib.Matrix.ofBinary c n w))
      (ProbComp.eval (sampleNonzero (_root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))))
      ((2 : ℝ≥0)⁻¹ ^ t) := by
  have hclose : CloseTo
      ((ProbComp.eval (BitString.sampleList (c * n * w))).map (Cslib.Matrix.ofBinary c n w))
      (PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))) (0 : ℝ≥0) := by
    rw [BitString.eval_sampleList, ← LWE.map_toBinary_matrix_uniform c n w, PMF.map_comp,
      show Cslib.Matrix.ofBinary c n w ∘ Cslib.Matrix.toBinary = id from
        funext Cslib.Matrix.ofBinary_toBinary, PMF.map_id]
    exact CloseTo.refl _
  have hzero : ∀ b ∈ (ProbComp.eval (BitString.sampleList (c * n * w))).support,
      (!b.any id) = decide (Cslib.Matrix.ofBinary c n w b = 0) := by
    intro b hb
    rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hb
    have hany := Cslib.Matrix.any_toBinary_eq_decide_ne_zero (Cslib.Matrix.ofBinary c n w b)
    rw [Cslib.Matrix.toBinary_ofBinary (rows := c) (cols := n) (w := w) hb] at hany
    rw [hany]
    by_cases hM : Cslib.Matrix.ofBinary c n w b = 0 <;> simp [hM]
  simpa only [sampleApproxNonzeroBits, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
    mul_zero, zero_add, ENNReal.coe_pow] using
    closeTo_replicate_firstNonzero (BitString.sampleList (c * n * w)) (Cslib.Matrix.ofBinary c n w)
      (fun word => !word.any id) (Cslib.BitString.lowBits (c * n * w) 1) 0 t hclose hzero

/-! ### Asymptotic Uniform Strict-PPT Nonzero-LWE Lifting -/

private theorem isPPT_lweMaskNonzeroCRS {n w : ℕ → ℕ} {c : ℕ}
    {D : LWE.Distinguisher n (fun _ => c) w}
    (hD : LWE.Distinguisher.IsPPT D)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    LWE.Distinguisher.IsPPT (n := n) (m := fun _ => c) (w := w)
      (fun κ => lweMaskNonzeroCRS (D κ)) := by
  obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor (words := encProd encUnary encBits)
    (toWords := LWE.Input.words) (fun _ => rfl)
  let wordD : Crypto.Distinguisher := fun κ matWord =>
    if decide (0 < c) && decide (0 < n κ) && decide (0 < w κ) &&
        !(extractSimplePIRCRSWord c (n κ) (w κ) matWord).any id then
      pure false
    else W (κ, matWord)
  have hwordD : IsPPT encBool wordD := by
    realize_ppt [wordD]
  refine (hwordD.on.preprocess (prepare := LWE.Input.words) (.of_eq fun _ => rfl)).congr fun x => ?_
  dsimp only [wordD, lweMaskNonzeroCRS, LWE.Input.words]
  rw [extractSimplePIRCRSWord_eq, Cslib.Matrix.any_toBinary_eq_decide_ne_zero]
  by_cases hcond' : 0 < c ∧ 0 < n x.secParam ∧ 0 < w x.secParam ∧ x.matrix = 0
  · rcases hcond' with ⟨hc, hn', hw', hA⟩
    simp [hc, hn', hw', hA]
  · have hbool : (decide (0 < c) && decide (0 < n x.secParam) && decide (0 < w x.secParam) &&
        !decide (x.matrix ≠ 0)) = false := by
      by_cases hc : 0 < c <;> by_cases hn' : 0 < n x.secParam <;>
        by_cases hw' : 0 < w x.secParam <;> by_cases hA : x.matrix = 0 <;> simp_all
    rw [hbool, ite_eq_right Bool.false_ne_true, ite_eq_right hcond']
    exact congrArg ProbComp.eval (hWD x).symm

private def buildHybridLWEMatWord (c n w j : ℕ) (aWord uWord matWord : List Bool)
    (eList : List ℤ) : List Bool :=
  (List.range c).flatMap fun row =>
    let bEntry : List Bool :=
      if decide (row < j) then
        Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry c w uWord 0 row)
      else if decide (row = j) then
        Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w matWord 0 0)
      else
        Cslib.BitString.lowBits w ((eList.getD row 0 % ((2 ^ w : ℕ) : ℤ)).toNat)
    bEntry ++ (List.range n).flatMap fun col =>
      Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry n w aWord row col)

private theorem buildHybridLWEMatWord_eq {c n w : ℕ} (j : Fin c)
    (A A' : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
    (b u : Fin c → ZMod (2 ^ w)) (e : Fin c → ℤ) :
    buildHybridLWEMatWord c n w j.val (Cslib.Matrix.toBinary A') (LWE.serializeSecret u)
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) (List.ofFn e) =
      Cslib.Matrix.toBinary (LWE.augmentedMatrix A' (fun i =>
        if i.val < j.val then u i else if i = j then b ⟨0, Nat.zero_lt_of_lt j.isLt⟩
        else (e i : ZMod (2 ^ w)))) := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [buildHybridLWEMatWord, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  rw [List.ofFn_succ, List.flatten_cons]
  refine congrArg₂ (· ++ ·) ?_ (congrArg List.flatten (congrArg List.ofFn (funext fun col => by
    simp only [Cslib.BitString.lowBits_eq_ofFn_val, LWE.augmentedMatrix, Fin.cons_succ,
      Cslib.Matrix.binaryEntry_toBinary])))
  by_cases hlt : row.val < j.val
  · have hu := LWE.decode_serializeSecret u ▸ LWE.val_decodeSecret c w (LWE.serializeSecret u) row
    simp [hlt, LWE.augmentedMatrix, Cslib.BitString.lowBits_eq_ofFn_val, ← hu]
  · by_cases heq : row = j
    · subst heq
      simp [LWE.augmentedMatrix, Cslib.BitString.lowBits_eq_ofFn_val,
        LWE.binaryEntry_toBinary_augmentedMatrix_zero A b ⟨0, Nat.zero_lt_of_lt row.isLt⟩]
    · simp only [hlt, show row.val ≠ j.val from fun h => heq (Fin.ext h), decide_false,
        Bool.false_eq_true, ↓reduceIte, heq, LWE.augmentedMatrix, Fin.cons_zero,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, row.isLt, ↓reduceDIte, Option.getD_some,
        Cslib.BitString.lowBits_eq_ofFn_val, ← ZMod.val_intCast, Int.toNat_natCast,
        ZMod.natCast_zmod_val]

private theorem row0Zero_extractSimplePIRCRSWord {c n w : ℕ} (hc : 0 < c)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    (!((extractSimplePIRCRSWord c n w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))).take
        (n * w)).any id) =
      decide (A ⟨0, hc⟩ = 0) := by
  rcases c with _ | c'
  · omega
  · rw [extractSimplePIRCRSWord_eq, show (Cslib.Matrix.toBinary A).take (n * w) =
        Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => A 0) by
      simp [Cslib.Matrix.toBinary_eq, List.ofFn_succ, List.take_left', List.length_flatten,
        List.map_ofFn, Function.comp_def], Cslib.Matrix.any_toBinary_eq_decide_ne_zero]
    by_cases hr : A 0 = 0
    · simp only [Fin.zero_eta, hr, decide_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact Matrix.ext fun _ _ => rfl
    · simp only [Fin.zero_eta, hr, decide_false, Bool.not_eq_false', decide_eq_true_eq]
      exact fun h0 => hr (funext fun k => by simpa using congrFun (congrFun h0 0) k)

private theorem isPPT_lweZeroSecretHybridDist {n w η : ℕ → ℕ} {c : ℕ}
    {D : LWE.Distinguisher n (fun _ => c) w}
    (hD : LWE.Distinguisher.IsPPT D)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (j : Fin c) :
    LWE.Distinguisher.IsPPT (n := n) (m := fun _ => c) (w := w)
      (fun κ => lweZeroSecretHybridDist (η κ) (D κ) j) := by
  obtain ⟨W, hW, hWM⟩ := (isPPT_lweMaskNonzeroCRS hD hn hw).exists_bool_factor
    (words := encProd encUnary encBits) (toWords := LWE.Input.words) (fun _ => rfl)
  let wordD : Crypto.Distinguisher := fun κ matWord =>
    if (!((extractSimplePIRCRSWord c (n κ) (w κ) matWord).take (n κ * w κ)).any id) then do
      let aWord ← BitString.sampleList (c * n κ * w κ)
      let uWord ← BitString.sampleList (c * w κ)
      let eList ← OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η κ))
      W (κ, buildHybridLWEMatWord c (n κ) (w κ) j.val aWord uWord matWord eList)
    else pure false
  have hwordD : IsPPT encBool wordD := by
    have _ := ComputableInPolyTime.sampleCenteredBinomial hη
    realize_ppt [wordD, buildHybridLWEMatWord]
  refine (hwordD.on.preprocess (prepare := LWE.Input.words) (.of_eq fun _ => rfl)).congr
    fun ⟨κ, A, b⟩ => ?_
  dsimp only [wordD, lweZeroSecretHybridDist, LWE.Input.words]
  rw [row0Zero_extractSimplePIRCRSWord (Nat.zero_lt_of_lt j.isLt) A b]
  by_cases hr : A ⟨0, Nat.zero_lt_of_lt j.isLt⟩ = 0
  · simp only [hr, decide_true, ↓reduceIte, BitString.eval_sampleList,
      ← LWE.map_toBinary_matrix_uniform c (n κ) (w κ), ← LWE.map_toBinary_rowVec_uniform c (w κ),
      ← OracleComp.map_ofFn_replicateFin, LWE.eval_sampleMatrix, LWE.eval_sampleVector, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun A' => congrArg (PMF.bind _) (funext fun u =>
      congrArg (PMF.bind _) (funext fun e =>
        buildHybridLWEMatWord_eq j A A' b u e ▸ congrArg ProbComp.eval (hWM ⟨κ, A', _⟩).symm)))
  · simp [hr]

/-- Under `DecisionLWE`, distinguishing a nonzero-CRS, nonzero-secret LWE sample from a
nonzero-CRS uniform sample has negligible advantage for every uniform strict-PPT distinguisher. -/
theorem negligible_lwe_sampleNonzero {n w η : ℕ → ℕ} {c : ℕ}
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    {D : LWE.Distinguisher n (fun _ => c) w} (hD : LWE.Distinguisher.IsPPT D) :
    Negligible (fun κ =>
      Game.advantage
        (ProbComp.eval do
          let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
          let s ← sampleNonzero (Fin (n κ) → ZMod (2 ^ w κ))
          let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
          D κ A (A *ᵥ s + fun k => (e k : ZMod (2 ^ w κ))))
        (ProbComp.eval do
          let A ← sampleNonzero (_root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
          let b ← LWE.sampleVector c (w κ)
          D κ A b)) := by
  have _ := hLWE _ (isPPT_lweMaskNonzeroCRS hD hn hw)
  have _ := Negligible.sum (s := Finset.univ) fun j : Fin c =>
    fun _ => hLWE _ (isPPT_lweZeroSecretHybridDist hD hn hw hη j)
  have hbound (κ : ℕ) := advantage_lwe_sampleNonzero_le c (n κ) (w κ) (η κ) (D κ)
  simp only [Finset.sum_fn, LWE.advantage] at *
  negligible using hbound

end Cslib.Crypto.Protocols.PIR.Computational
