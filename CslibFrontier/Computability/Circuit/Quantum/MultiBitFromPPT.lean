/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Output
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Foundations.Data.BitString.List

import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling.Prefix
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.CoinTape

/-!
# Multi-Bit Classical `IsPPTOn` Realization in `UniformCircuitFamily`

Generalizes the 1-bit classical-to-quantum embedding
(`CslibFrontier.Computability.Circuit.Quantum.Oracle.FromPPT`) to arbitrary multi-bit strict
probabilistic polynomial-time bitstring algorithms `W : List Bool → ProbComp (List Bool)` with
polynomial-time output bit length `outLen : ℕ → ℕ`.

The compiled circuit prepares a uniform coin superposition via `hadamardCodes`, computes a total
seeded evaluator reversibly via `exists_reversibleXorFamily_param`, and relocates the `outLen`
output bits to the leading wires via `GateCode.prefixSwapCodes`, yielding exact multi-bit
measurement agreement (`exists_uniformCircuitFamily_of_isPPTOn`).

## Main results

* `Cslib.Quantum.measure_run_hadamard_append_classical`: measuring a Hadamard coin layer followed
  by a classical `GateCode` circuit distributes uniformly over coin strings pushed forward by
  `classicalRun`.
* `Cslib.Quantum.exists_uniformCircuitFamily_of_isPPTOn`: every multi-bit strict-PPT bitstring
  program compiles to a `UniformCircuitFamily` with identical leading `outLen`-bit output law.

## References

Cited only as general background (internal section and theorem locators are omitted):

* [J. Watrous, *Quantum computational complexity*][Watrous2008], via `HadamardLayer`.
-/

public section

namespace Cslib.Quantum

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Quantum.GateCode
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal Real

/-- Measuring a Hadamard coin layer followed by a classical `GateCode` circuit `C` distributes
uniformly over the `2 ^ p` coin strings pushed forward by `classicalRun C`. -/
theorem measure_run_hadamard_append_classical {W o p : ℕ} (ho : o + p ≤ W)
    {C : List GateCode} (hC : IsClassical W C) (X : Fin W → Bool)
    (hX : ∀ i : Fin p, X (blockEmb o ho i) = false) :
    Circuit.measure (Circuit.ofCodes W (hadamardCodes o p ++ C)) X =
      (PMF.uniformOfFintype (Fin p → Bool)).map
        fun r => classicalRun C (glue (blockEmb o ho) r X) := by
  have hrun : Circuit.run (Circuit.ofCodes W (hadamardCodes o p ++ C)) X =
      ∑ r : Fin p → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p •
        ket (classicalRun C (glue (blockEmb o ho) r X)) := by
    rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append, eval_hadamardCodes_ket ho X hX,
      map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, Circuit.eval_ofCodes_ket hC]
  have hinj : Function.Injective (fun r : Fin p → Bool =>
      classicalRun C (glue (blockEmb o ho) r X)) := fun r₁ r₂ heq => by
    dsimp only at heq
    have h1 : glue (blockEmb o ho) r₁ X = glue (blockEmb o ho) r₂ X := by
      rw [← classicalUnrun_classicalRun hC (glue (blockEmb o ho) r₁ X),
        ← classicalUnrun_classicalRun hC (glue (blockEmb o ho) r₂ X), heq]
    exact funext fun i => by simpa only [glue_apply_emb] using congrFun h1 (blockEmb o ho i)
  ext y
  rw [Circuit.measure_apply, hrun, PMF.map_apply, tsum_fintype]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply, mul_ite, mul_one, mul_zero, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  by_cases hy : ∃ r : Fin p → Bool, classicalRun C (glue (blockEmb o ho) r X) = y
  · obtain ⟨r₀, rfl⟩ := hy
    have hsel {α : Type} [AddCommMonoid α] (v : α) :
        (∑ r : Fin p → Bool, if classicalRun C (glue (blockEmb o ho) r₀ X) =
            classicalRun C (glue (blockEmb o ho) r X) then v else 0) = v := by
      rw [Finset.sum_eq_single r₀ (fun r _ hne => ite_eq_right fun h => hne (hinj h.symm))
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp
    rw [hsel (α := ℂ), hsel (α := ℝ≥0∞), norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow,
      ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt zero_le_two,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  · push Not at hy
    simp [fun r => Ne.symm (hy r)]

private theorem measure_hadamard_rev_swap_eq {ℓ coinB slot outLen Wq : ℕ}
    (hslot : ℓ + coinB + outLen ≤ slot) (hle : slot + outLen ≤ Wq)
    {rev : List GateCode} (hcls : IsClassical Wq rev)
    {eval : List Bool → List Bool → List Bool}
    (hket : ∀ (b : BitString slot) (y : BitString outLen),
      (Circuit.ofCodes Wq rev).eval (ket (inputState Wq (List.ofFn b ++ List.ofFn y))) =
        ket (inputState Wq (List.ofFn b ++ List.ofFn (y + BitString.ofList outLen
          (eval ((List.ofFn b).take ℓ) (((List.ofFn b).drop ℓ).take coinB))))))
    (x : List Bool) (hx : x.length = ℓ) :
    (Circuit.measure (Circuit.ofCodes Wq
        (hadamardCodes ℓ coinB ++ rev ++ prefixSwapCodes slot outLen))
        (inputState Wq x)).map
        (fun y => List.ofFn fun i : Fin outLen => readBit y i.val) =
      (BitString.uniformList coinB).map
        (fun c => List.ofFn (BitString.ofList outLen (eval x c))) := by
  have hcoin_le : ℓ + coinB ≤ Wq := by omega
  have hC_cls : IsClassical Wq (rev ++ prefixSwapCodes slot outLen) :=
    IsClassical.append.mpr ⟨hcls, isClassical_prefixSwapCodes (by omega) hle⟩
  have hzeroH : ∀ i : Fin coinB, inputState Wq x (blockEmb ℓ hcoin_le i) = false := fun i => by
    have hval : (blockEmb ℓ hcoin_le i).val = i.val + ℓ := rfl
    have h := readBit_inputState_of_le (m := Wq) (x := x) (c := (blockEmb ℓ hcoin_le i).val)
      (by omega)
    rwa [readBit_of_lt _ (blockEmb ℓ hcoin_le i).isLt] at h
  rw [List.append_assoc, measure_run_hadamard_append_classical hcoin_le hC_cls _ hzeroH,
    BitString.uniformList, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  set Y := glue (blockEmb ℓ hcoin_le) r (inputState Wq x)
  have hYz : ZeroFrom slot Y := zeroFrom_iff_readBit.mpr fun j hj => by
    rw [readBit_glue_blockEmb hcoin_le, dite_eq_right (by omega)]
    exact readBit_inputState_of_le (by omega)
  have htake : (List.ofFn fun j : Fin slot => readBit Y j.val).take ℓ = x :=
    List.ext_getElem (by simp [show ℓ ≤ slot by omega, hx]) fun j hj _ => by
      have hj' : j < ℓ := by simp [show ℓ ≤ slot by omega] at hj; omega
      rw [List.getElem_take, List.getElem_ofFn, Fin.val_mk, readBit_glue_blockEmb hcoin_le,
        dite_eq_right (by omega), readBit_inputState (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hx.symm ▸ hj'), Option.getD_some]
  have hdrop : ((List.ofFn fun j : Fin slot => readBit Y j.val).drop ℓ).take coinB =
      List.ofFn r :=
    List.ext_getElem (by simp; omega) fun j hj _ => by
      have hj' : j < coinB := by simp at hj; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, readBit_glue_blockEmb hcoin_le,
        dite_eq_left (by omega : ℓ ≤ ℓ + j ∧ ℓ + j < ℓ + coinB)]
      simp
  refine congrArg List.ofFn (funext fun i => ?_)
  dsimp only
  rw [classicalRun_append, readBit_classicalRun_prefixSwapCodes (by omega) hle _ i.isLt,
    classicalRun_eq_glue_of_xor (f := fun w => eval (w.take ℓ) ((w.drop ℓ).take coinB))
      hle hcls hket Y hYz,
    readBit_glue_blockEmb hle, dite_eq_left ⟨Nat.le_add_right _ _, by omega⟩]
  simp only [Nat.add_sub_cancel_left, htake, hdrop, BitString.ofList]

/-- Multi-bit classical `IsPPTOn` to `UniformCircuitFamily` compiler: every strict-PPT bitstring
algorithm `W : List Bool → ProbComp (List Bool)` with unary polynomial-time output bit length
`outLen : ℕ → ℕ` is simulated identically on its first `outLen x.length` output bits by a uniform
unitary `{H, NOT, CNOT, Toffoli}` circuit family `F`. -/
theorem exists_uniformCircuitFamily_of_isPPTOn {W : List Bool → ProbComp (List Bool)}
    (hW : IsPPTOn encBits encBits W) {outLen : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ F : UniformCircuitFamily,
      (∀ ℓ, outLen ℓ ≤ F.width ℓ) ∧
      ∀ x : List Bool,
        (Circuit.measure (Circuit.ofCodes (F.width x.length) (F.gates x.length))
            (inputState (F.width x.length) x)).map
            (fun y => List.ofFn fun i : Fin (outLen x.length) => readBit y i.val) =
          (ProbComp.eval (W x)).map
            (fun w => List.ofFn (BitString.ofList (outLen x.length) w)) := by
  obtain ⟨c, d, eval, heval, -, hlaw⟩ := hW.exists_total_seeded_evaluator
  let coinB (ℓ : ℕ) : ℕ := c * (ℓ + 1) ^ d
  let slot (ℓ : ℕ) : ℕ := ℓ + coinB ℓ + outLen ℓ + 1
  have hcoin_pt : ComputableInPolyTime coinB encUnary encUnary :=
    unary_mul' (const c) ((unary_pow d).comp (unary_add' id' (const 1)))
  have hslot_pt : ComputableInPolyTime slot encUnary encUnary :=
    unary_add' (unary_add' (unary_add' id' hcoin_pt) hout) (const 1)
  let f (p : ℕ × List Bool) : List Bool :=
    eval (p.2.take p.1) ((p.2.drop p.1).take (coinB p.1))
  have hf_pt : ComputableInPolyTime f (encProd encUnary encBits) encBits :=
    heval.comp ((bitsTakeWithInput (snd encUnary encBits) (fst encUnary encBits)).prod
      (bitsTakeWithInput (bitsDropWithInput (snd encUnary encBits) (fst encUnary encBits))
        (hcoin_pt.comp (fst encUnary encBits))))
  obtain ⟨wRev, rev, -, hwRev, hrev, hleRev, -, hclsRev, hRevKet⟩ :=
    exists_reversibleXorFamily_param hslot_pt hout hf_pt
  let F : UniformCircuitFamily :=
    { width := wRev
      gates := fun ℓ => hadamardCodes ℓ (coinB ℓ) ++ rev ℓ ++ prefixSwapCodes (slot ℓ) (outLen ℓ)
      le_width := fun ℓ => (by dsimp [slot]; omega : ℓ ≤ slot ℓ + outLen ℓ).trans (hleRev ℓ)
      width_pos := fun ℓ =>
        lt_of_lt_of_le (by dsimp [slot]; omega : 0 < slot ℓ + outLen ℓ) (hleRev ℓ)
      wellFormed := fun ℓ g hg => by
        simp only [List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · exact wellFormed_hadamardCodes (by have := hleRev ℓ; dsimp [slot] at *; omega) g hg
        · exact (hclsRev ℓ g hg).2
        · exact (isClassical_prefixSwapCodes (by dsimp [slot]; omega) (hleRev ℓ) g hg).2
      computableInPolyTime_width := hwRev
      computableInPolyTime_gates :=
        (listAppend encGateCode).comp
          (((listAppend encGateCode).comp
            ((computableInPolyTime_hadamardCodes id' hcoin_pt).prod hrev)).prod
            (computableInPolyTime_prefixSwapCodes hslot_pt hout)) }
  refine ⟨F, fun ℓ => (by dsimp [slot]; omega : outLen ℓ ≤ slot ℓ + outLen ℓ).trans (hleRev ℓ),
    fun x => ?_⟩
  have hket' : ∀ (b : BitString (slot x.length)) (y : BitString (outLen x.length)),
      (Circuit.ofCodes (wRev x.length) (rev x.length)).eval
          (ket (inputState (wRev x.length) (List.ofFn b ++ List.ofFn y))) =
        ket (inputState (wRev x.length) (List.ofFn b ++ List.ofFn (y + BitString.ofList
          (outLen x.length) (eval ((List.ofFn b).take x.length)
            (((List.ofFn b).drop x.length).take (coinB x.length)))))) :=
    hRevKet x.length (wRev x.length) le_rfl
  rw [hlaw x (coinB x.length) (by simp [coinB]), PMF.map_comp]
  simpa only [F, Function.comp_def] using
    measure_hadamard_rev_swap_eq (by dsimp [slot]; omega) (hleRev x.length) (hclsRev x.length)
      hket' x rfl

end Cslib.Quantum

end
