/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.HofmeisterCompiler
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.FramedDecode
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerifyExt
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.ClauseBits
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Wire-Evaluator SAT-to-Lower-Bound Bridge for `TC⁰`

This module implements intermediate conditional wire-evaluator SAT-to-lower-bound bridges
(after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2, pp. 8, 13, and
Section 5) for constant-depth majority (`Unbounded.extSignature` under `majority`, reusing
`HasForallPolySavingsMajDepthSATDecider` from `HofmeisterCompiler`) and binary-encoded
integer-weight threshold (`IntThreshold.signature`, reusing
`HasForallPolySavingsIntThrDepthSATDecider`) circuits. Taking the weaker `(a, k)`-dependent
`O(2 ^ n / (n + 1) ^ k)` hypotheses (implied by the `k`-uniform `HasSuperpolySavings*` predicates)
makes the conditional lower-bound transfers strictly stronger. Discharging the assumed `TC⁰`-SAT
hypotheses remains open; no unconditional `TC⁰` lower bound or `register_result` entry is claimed.

1. **Gate-consistency + UNSAT verifier (`verifyUnsatDeMorganExt`)**: composes
   `AlgorithmsToLowerBounds.verifyDeMorganExt` with `AlgorithmsToLowerBounds.extractOutput0Ext` via
   a binary `OR`, yielding an `Unbounded.extSignature` circuit of depth `≤ E.depth + 5` that is
   unsatisfiable iff `E` evaluates every gate of `Q` faithfully and `Q` is unsatisfiable.
2. **Conditional `TC⁰`-SAT to `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰`**: combines
   `AlgorithmsToLowerBounds.exists_wireEvaluatorExt_of_circuitEval_mem_TC0`,
   `Unbounded.decodeExtCircuit`, `Unbounded.padTo`, `setOf_exists_mem_NTIME_of_eventually`,
   `exists_NTIME_two_pow_div_pow_ssubset`, and `EasyWitness` / `E^NP` witness circuits
   (`exists_mem_NEXP_notMem_TC0_of_extMajSAT`, `exists_mem_ENP_notMem_TC0_of_extMajSAT`).
3. **Pullback from constant-depth `IntThreshold`-SAT**: pulls back directly through the
   depth-preserving gate embedding `extToIntThresholdSigma` (`Hofmeister.Encoding`) via
   `lift_forall_poly_savings_via_polytime` (without invoking Hofmeister weight reduction), yielding
   `exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT` and
   `exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_NEXP_notMem_TC0_of_extMajSAT`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_ENP_notMem_TC0_of_extMajSAT`:
  conditional wire-evaluator bridges from `∀ d, HasForallPolySavingsMajDepthSATDecider d` to
  `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT`:
  conditional pullback corollaries from `∀ d, HasForallPolySavingsIntThrDepthSATDecider d` to
  `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 full version, Section 3,
  Theorem 3.2 (pp. 8, 13) and Section 5][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Constant-depth UNSAT verifier built on `AlgorithmsToLowerBounds.verifyDeMorganExt` -/

private def verifyUnsatDeMorganExt {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) : Circuit Unbounded.extSignature q 1 :=
  (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).comp
    ((AlgorithmsToLowerBounds.verifyDeMorganExt Q E).append
      (AlgorithmsToLowerBounds.extractOutput0Ext Q E))

private theorem depth_verifyUnsatDeMorganExt_le {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyUnsatDeMorganExt Q E).depth ≤ E.depth + 5 := by
  have := AlgorithmsToLowerBounds.depth_verifyDeMorganExt_le Q E
  have := AlgorithmsToLowerBounds.depth_extractOutput0Ext_le Q E
  circuit_bound [verifyUnsatDeMorganExt]

private theorem not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff (g : ∀ k, BooleanFunction k)
    {q : ℕ} (Q : Circuit Boolean.signature q 1) (E : Circuit Unbounded.extSignature q Q.size) :
    (⟨q, verifyUnsatDeMorganExt Q E⟩ ∉ SignatureCircuitSAT (Unbounded.extInterpretation g)) ↔
      E.eval (Unbounded.extInterpretation g) = Q.program.eval Boolean.interpretation ∧
      ⟨q, Q⟩ ∉ CircuitSAT := by
  set I := Unbounded.extInterpretation g
  have h1 : (⟨q, verifyUnsatDeMorganExt Q E⟩ ∉ SignatureCircuitSAT I) ↔
      (∀ x : BitString q, (AlgorithmsToLowerBounds.verifyDeMorganExt Q E).eval I x 0 = false) ∧
      (∀ x : BitString q, Wire.elim x (E.eval I x) (Q.outputs 0) = false) := by
    simp only [I, mem_SignatureCircuitSAT, verifyUnsatDeMorganExt, Circuit.eval_comp,
      Circuit.eval_oneGate, Circuit.eval_append,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, Fin.exists_fin_two,
      decide_eq_true_eq, not_exists, not_or, Bool.not_eq_true, forall_and, id_eq]
    refine and_congr (forall_congr' fun x => Iff.rfl) (forall_congr' fun x => ?_)
    change Fin.append ((AlgorithmsToLowerBounds.verifyDeMorganExt Q E).eval I x)
      ((AlgorithmsToLowerBounds.extractOutput0Ext Q E).eval I x) (Fin.natAdd 1 0) = false ↔ _
    rw [Fin.append_right, AlgorithmsToLowerBounds.eval_extractOutput0Ext g Q E x]
  rw [h1, forall_congr' (fun x =>
      AlgorithmsToLowerBounds.eval_verifyDeMorganExt_eq_false_iff g Q E x),
    ← funext_iff]
  refine and_congr_right fun heq => ?_
  simp only [mem_CircuitSAT, not_exists, Bool.not_eq_true]
  exact forall_congr' fun x => by rw [show Wire.elim x (E.eval I x) (Q.outputs 0) =
    Q.eval Boolean.interpretation x 0 from by rw [heq]; rfl]

private def verifyUnsatDeMorganExtCode (q : ℕ) (Qcode : List (Boolean.Op × List ℕ) × List ℕ)
    (Ecode : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Unbounded.ExtOp × List ℕ) × List ℕ :=
  Circuit.compCode q ([(.ac (.or 2), [0, 1])], [2])
    (Circuit.appendCode q
      (AlgorithmsToLowerBounds.verifyDeMorganExtCode q Qcode.1 Ecode)
      (AlgorithmsToLowerBounds.extractOutput0ExtCode q Qcode.2 Ecode))

private theorem code_verifyUnsatDeMorganExt {q : ℕ} (Q : Circuit Boolean.signature q 1)
    (E : Circuit Unbounded.extSignature q Q.size) :
    (verifyUnsatDeMorganExt Q E).code = verifyUnsatDeMorganExtCode q Q.code E.code := by
  have hor2 : (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 2)) id).code =
      ([(.ac (.or 2), [0, 1])], [2]) := by
    rw [Circuit.code_oneGate]; simp [List.ofFn_succ]
  unfold verifyUnsatDeMorganExt verifyUnsatDeMorganExtCode
  rw [Circuit.code_comp, Circuit.code_append, AlgorithmsToLowerBounds.code_verifyDeMorganExt,
    AlgorithmsToLowerBounds.code_extractOutput0Ext, hor2]

private theorem cpt_verifyUnsatDeMorganExtCode {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {Qcode : α → List (Boolean.Op × List ℕ) × List ℕ}
    {Ecode : α → List (Unbounded.ExtOp × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q enc encUnary)
    (hQ : ComputableInPolyTime Qcode enc Boolean.encCode)
    (hE : ComputableInPolyTime Ecode enc (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime (fun a => verifyUnsatDeMorganExtCode (q a) (Qcode a) (Ecode a))
      enc (Circuit.encCode Unbounded.encExtOp) := by
  open ComputableInPolyTime in
  have hq_bin : ComputableInPolyTime q enc encNat := by polytime
  have hdm := AlgorithmsToLowerBounds.computableInPolyTime_verifyDeMorganExtCode.comp
    (hq.prod (hQ.fst'.prod hE))
  have hout := AlgorithmsToLowerBounds.computableInPolyTime_extractOutput0ExtCode.comp
    (hq.prod (hQ.snd'.prod hE))
  exact Circuit.computableInPolyTime_compCode hq_bin
    (const ([(Unbounded.ExtOp.ac (.or 2), [0, 1])], [2]))
    (Circuit.computableInPolyTime_appendCode hq_bin hdm hout)

private def tc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
  let wW := p.2.take (Boolean.certLength (r p.1) (s p.1))
  let wE := p.2.drop (Boolean.certLength (r p.1) (s p.1))
  let Q := SuccinctVerifier.certificateCircuit (D p.1) (s p.1) wW
  ⟨q p.1,
    match Unbounded.decodeExtCircuit dE (q p.1) Q.size wE with
    | some E => verifyUnsatDeMorganExt Q E
    | none => Unbounded.constCircuit Unbounded.toExt true⟩

private theorem depth_tc0VerifyCircuit_le (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) :
    (tc0VerifyCircuit dE D s p).snd.depth ≤ dE + 5 := by
  unfold tc0VerifyCircuit
  dsimp only
  cases h : Unbounded.decodeExtCircuit dE (q p.1) _ _ with
  | none => exact (Unbounded.depth_constCircuit_le true).trans (by omega)
  | some E =>
    exact (depth_verifyUnsatDeMorganExt_le _ E).trans
      (Nat.add_le_add_right (Unbounded.depth_and_codeLength_of_decodeExtCircuit_eq_some h).1 5)

private theorem computableInPolyTime_tc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hs : ComputableInPolyTime s encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (tc0VerifyCircuit dE D s)
      (encProd encBits encBits) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let wW (p : List Bool × List Bool) := p.2.take (Boolean.certLength (r p.1) (s p.1))
  let wE (p : List Bool × List Bool) := p.2.drop (Boolean.certLength (r p.1) (s p.1))
  let Q (p : List Bool × List Bool) := SuccinctVerifier.certificateCircuit (D p.1) (s p.1) (wW p)
  have hcl : ComputableInPolyTime (fun p : List Bool × List Bool =>
      Boolean.certLength (r p.1) (s p.1)) (encProd encBits encBits) encUnary :=
    (show ComputableInPolyTime (fun x => Boolean.certLength (r x) (s x)) encBits encUnary by
      unfold Boolean.certLength; fun_prop).comp (fst encBits encBits)
  have hwW : ComputableInPolyTime wW (encProd encBits encBits) encBits :=
    bitsTakeWithInput (snd encBits encBits) hcl
  have hwE : ComputableInPolyTime wE (encProd encBits encBits) encBits :=
    bitsDropWithInput (snd encBits encBits) hcl
  have hQcode : ComputableInPolyTime (fun p => (Q p).code)
      (encProd encBits encBits) Boolean.encCode :=
    (Circuit.computableInPolyTime_arity_code (σ := Boolean.signature) Boolean.encOp 1).snd'.comp
      ((AlgorithmsToLowerBounds.computableInPolyTime_certificateQuery hq hr hs hD).comp
        ((fst encBits encBits).prod hwW))
  have hq_p := hq.comp (fst encBits encBits)
  have hQsz : ComputableInPolyTime (fun p => (Q p).size) (encProd encBits encBits) encUnary :=
    ((length (enc := Boolean.encGate)).comp hQcode.fst').of_enc_eq fun p =>
      congrArg encUnary (Circuit.length_code_fst (Q p)).symm
  have hEopt := Unbounded.computableInPolyTime_decodeExtCircuitCode hq_p hQsz hwE dE
  have hbadCode : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (Unbounded.constCircuit (n := q p.1) Unbounded.toExt true).code)
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) :=
    (show ComputableInPolyTime (fun p : List Bool × List Bool =>
        ([(Unbounded.ExtOp.ac (.and 0), ([] : List ℕ))], [q p.1]))
        (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) by polytime).of_enc_eq
      fun _ => rfl
  have hstep := cpt_verifyUnsatDeMorganExtCode
    (hq_p.comp (fst (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp)))
    (hQcode.comp (fst (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp)))
    (snd (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp))
  have hcode : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((Unbounded.decodeExtCircuit dE (q p.1) (Q p).size (wE p)).map Circuit.code).elim
          (Unbounded.constCircuit (n := q p.1) Unbounded.toExt true).code
          (fun c => verifyUnsatDeMorganExtCode (q p.1) (Q p).code c))
      (encProd encBits encBits) (Circuit.encCode Unbounded.encExtOp) :=
    optionElimWithInput hEopt hbadCode hstep
  refine (hq_p.prod hcode).of_enc_eq fun p => ?_
  rw [Unbounded.encExtCircuit, Circuit.encCircuit_apply]
  refine congrArg _ (Prod.ext rfl ?_)
  dsimp only [tc0VerifyCircuit]
  cases Unbounded.decodeExtCircuit dE (q p.1) (Q p).size (wE p) with
  | none => rfl
  | some E => exact code_verifyUnsatDeMorganExt (Q p) E

private def padTc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (p : List Bool × List Bool) : Σ n, Circuit Unbounded.extSignature n 1 :=
  ⟨max p.1.length (q p.1),
    Unbounded.padTo (tc0VerifyCircuit dE D s p).snd (max p.1.length (q p.1))
      (le_max_right p.1.length (q p.1))⟩

private theorem computableInPolyTime_padTc0VerifyCircuit (dE : ℕ) {q r : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r x + 1))) (s : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hs : ComputableInPolyTime s encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (padTc0VerifyCircuit dE D s)
      (encProd encBits encBits) (Unbounded.encExtCircuit 1) :=
  Unbounded.computableInPolyTime_padTo (fun p => le_max_right p.1.length (q p.1))
    (computableInPolyTime_tc0VerifyCircuit dE D s hq hr hs hD) (by polytime)

/-! ### 2. `NTIME(2^n / (n + 1)^k)` simulation from `HasForallPolySavingsMajDepthSATDecider` -/

private theorem two_pow_div_quasilinear_le {c s k_t n m : ℕ}
    (hnm : n ≤ m) (hm : m ≤ n + c * Nat.log 2 (n + 2) + s) :
    2 ^ m / (m + 1) ^ (k_t + c) ≤ 2 ^ (s + c) * (2 ^ n / (n + 1) ^ k_t) + 2 ^ (s + c) := by
  have hpos : 0 < (n + 1) ^ k_t := Nat.pow_pos (Nat.succ_pos n)
  have hlog : 2 ^ Nat.log 2 (n + 2) ≤ 2 * (n + 1) :=
    (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  have h2m : 2 ^ m ≤ (n + 1) ^ c * (2 ^ (s + c) * 2 ^ n) :=
    calc 2 ^ m ≤ 2 ^ (n + c * Nat.log 2 (n + 2) + s) := Nat.pow_le_pow_right two_pos hm
      _ = 2 ^ s * (2 ^ Nat.log 2 (n + 2)) ^ c * 2 ^ n := by rw [pow_add, pow_add, pow_mul]; ring
      _ ≤ 2 ^ s * (2 * (n + 1)) ^ c * 2 ^ n := by gcongr
      _ = (n + 1) ^ c * (2 ^ (s + c) * 2 ^ n) := by rw [mul_pow, pow_add]; ring
  have hdiv : 2 ^ m / (m + 1) ^ (k_t + c) ≤ (2 ^ (s + c) * 2 ^ n) / (n + 1) ^ k_t := by
    refine (Nat.div_le_div_left (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_pos (Nat.succ_pos n))).trans ?_
    rw [pow_add, mul_comm ((n + 1) ^ k_t)]
    exact (Nat.div_le_div_right h2m).trans_eq
      (Nat.mul_div_mul_left _ _ (Nat.pow_pos (Nat.succ_pos n)))
  have hdm : 2 ^ n ≤ (n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t + 1) := by
    have := Nat.div_add_mod (2 ^ n) ((n + 1) ^ k_t)
    have := Nat.mod_lt (2 ^ n) hpos
    nlinarith
  exact hdiv.trans (Nat.div_le_of_le_mul <|
    calc 2 ^ (s + c) * 2 ^ n
        ≤ 2 ^ (s + c) * ((n + 1) ^ k_t * (2 ^ n / (n + 1) ^ k_t + 1)) := Nat.mul_le_mul_left _ hdm
      _ = (n + 1) ^ k_t * (2 ^ (s + c) * (2 ^ n / (n + 1) ^ k_t) + 2 ^ (s + c)) := by ring)

private theorem mem_NTIME_two_pow_div_pow_of_unsat
    (hSAT : ∀ d : ℕ, HasForallPolySavingsMajDepthSATDecider d) (k_t d_max c_ql s_ql : ℕ)
    {H : Set (List Bool)} {ℓ : List Bool → ℕ}
    {g : List Bool × List Bool → Σ n, Circuit Unbounded.extSignature n 1}
    (hℓ_pt : ComputableInPolyTime ℓ encBits encUnary)
    (hg_pt : ComputableInPolyTime g (encProd encBits encBits) (Unbounded.encExtCircuit 1))
    (hdepth : ∀ p, (g p).snd.depth ≤ d_max)
    (hn_le : ∀ p, p.1.length ≤ (g p).fst)
    (hql_vars : ∀ p, (g p).fst ≤ p.1.length + c_ql * Nat.log 2 (p.1.length + 2) + s_ql)
    (hH : ∀ x, x ∈ H ↔ ∃ w : List Bool, w.length = ℓ x ∧
      g (x, w) ∉ SignatureCircuitSAT (Unbounded.extInterpretation majority)) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k_t) := by
  classical
  obtain ⟨Tℓ, _, hTℓ_poly, _, hℓO⟩ := hℓ_pt.exists_computableInO
  obtain ⟨TB, _, hTB_poly, _, hBO⟩ := hg_pt.exists_computableInO
  obtain ⟨cL, eL, hlen_out⟩ := hg_pt.polyBounded_length.exists_le
  obtain ⟨cℓ, eℓ, hℓ_le⟩ := hℓ_pt.polyBounded_length.exists_le
  obtain ⟨cTℓ, eTℓ, hTℓ_le⟩ := hTℓ_poly.exists_le
  obtain ⟨cTB, eTB, hTB_le⟩ := hTB_poly.exists_le
  let pPair (n : ℕ) := 2 * n + 1 + cℓ * (n + 1) ^ eℓ
  have hpair_le (x w : List Bool) (hw : w.length = ℓ x) :
      (encProd encBits encBits (x, w)).length ≤ pPair x.length := by
    have hℓx : ℓ x ≤ cℓ * (x.length + 1) ^ eℓ := by simpa [encUnary_apply] using hℓ_le x
    enc_len [pPair] at hw hℓx ⊢
  obtain ⟨cE, a_enc, hpEnc⟩ := polynomiallyBounded_iff_le.1
    (show PolynomiallyBounded fun n => cL * (pPair n + 1) ^ eL by dsimp [pPair]; fun_prop)
  have hlen_g_pow (x w : List Bool) (hw : w.length = ℓ x) (hx : cE ≤ x.length) :
      (Unbounded.encExtCircuit 1 (g (x, w))).length ≤ ((g (x, w)).fst + 1) ^ (a_enc + 1) :=
    ((hlen_out (x, w)).trans (Nat.mul_le_mul_left cL
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hpair_le x w hw) 1) eL))).trans <|
      (hpEnc x.length).trans <| (Nat.mul_le_mul_right _ (by omega : cE ≤ x.length + 1)).trans <|
        (pow_succ' _ _).symm.trans_le
          (Nat.pow_le_pow_left (Nat.add_le_add_right (hn_le (x, w)) 1) _)
  have hmaj_dep (p : List Bool × List Bool) : (g p).snd.depthWith majorityCost ≤ d_max :=
    (Circuit.depthWith_le_depth
      (fun op => by rcases op with ((_ | (_ | _) | (_ | _)) | _) <;> simp [majorityCost])
      (g p).snd).trans (hdepth p)
  obtain ⟨n_sat, decideSAT, T_sat, _, hSATO, hSAT_spec, M_sat, hSAT_time⟩ :=
    hSAT d_max (a_enc + 1) (k_t + c_ql)
  let N₀ : ℕ := max cE n_sat
  obtain ⟨decShort, hdecShort_pt, hdecShort_spec⟩ := Cslib.Complexity.mem_P.mp
    (((List.finite_length_lt Bool N₀).inter_of_left H).mem_P (enc := encBits))
  obtain ⟨Tsh, _, _, _, hshO⟩ :=
    (hdecShort_pt.comp (ComputableInPolyTime.fst encBits encBits)).exists_computableInO
  obtain ⟨Tc, _, hTc_poly, _, hcO⟩ := (show ComputableInPolyTime
    (fun p : List Bool × List Bool => decide (p.1.length < N₀))
    (encProd encBits encBits) encBool by polytime).exists_computableInO
  obtain ⟨cTc, eTc, hTc_le⟩ := hTc_poly.exists_le
  let pOv (n : ℕ) :=
    n + cTℓ * (n + 1) ^ eTℓ + cTc * (pPair n + 1) ^ eTc + cTB * (pPair n + 1) ^ eTB
  obtain ⟨N_ov, hNov⟩ := Filter.eventually_atTop.mp <|
    PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => pOv n * (n + 1) ^ k_t) (by dsimp [pOv, pPair]; fun_prop)
  let V (p : List Bool × List Bool) : Bool :=
    if decide (p.1.length < N₀) then decShort p.1 else !decideSAT (g p)
  rw [show H = {x : List Bool | ∃ w : List Bool, w.length = ℓ x ∧ V (x, w) = true} by
    ext x; by_cases hlt : x.length < N₀
    · simp only [Set.mem_ofPred_eq, V, decide_eq_true hlt, ↓reduceIte, ← hdecShort_spec,
        Set.mem_inter_iff]
      exact ⟨fun hx => ⟨List.replicate (ℓ x) false, List.length_replicate, hlt, hx⟩,
        fun ⟨_, _, _, h⟩ => h⟩
    · simp only [Set.mem_ofPred_eq, V, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
        Bool.not_eq_true', hH x]
      refine exists_congr fun w => and_congr_right fun hw => ?_
      have hxn : x.length ≤ (g (x, w)).fst := hn_le (x, w)
      rw [Bool.eq_false_iff, ne_eq, hSAT_spec (g (x, w)) (by omega) (hmaj_dep (x, w))
        ((hdepth (x, w)).trans (by omega)) (hlen_g_pow x w hw (by omega))]]
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := max N₀ N_ov)
    (C₀ := 1 + M_sat * 2 ^ (s_ql + c_ql) + M_sat) hℓO (hcO.ite hshO (hSATO.comp hBO).not')
    fun x w hge hw => ?_
  simp only [encBits_apply] at hge hTℓ_le ⊢
  have hge0 : N₀ ≤ x.length := (le_max_left _ _).trans hge
  have hov : x.length + Tℓ x + Tc (x, w) + TB (x, w) ≤ 2 ^ x.length / (x.length + 1) ^ k_t := by
    have h1 := (hTc_le (x, w)).trans (Nat.mul_le_mul_left cTc
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hpair_le x w hw) 1) eTc))
    have h2 := (hTB_le (x, w)).trans (Nat.mul_le_mul_left cTB
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hpair_le x w hw) 1) eTB))
    have h3 : x.length + Tℓ x + Tc (x, w) + TB (x, w) ≤ pOv x.length := by
      have := hTℓ_le x; dsimp only [pOv]; omega
    exact h3.trans ((Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).2
      (hNov x.length ((le_max_right _ _).trans hge)).le)
  have hxn : x.length ≤ (g (x, w)).fst := hn_le (x, w)
  have hts : T_sat (g (x, w)) ≤
      M_sat * (2 ^ (s_ql + c_ql) * (2 ^ x.length / (x.length + 1) ^ k_t) + 2 ^ (s_ql + c_ql)) +
        M_sat :=
    (hSAT_time (g (x, w)) (by omega) (hmaj_dep (x, w))
      ((hdepth (x, w)).trans (by omega)) (hlen_g_pow x w hw (by omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left M_sat
        (two_pow_div_quasilinear_le hxn (hql_vars (x, w)))) M_sat)
  simp only [decide_eq_false (Nat.not_lt.mpr hge0), Bool.false_eq_true, ↓reduceIte]
  nlinarith only [hov, hts]

private theorem mem_iff_exists_padTc0VerifyCircuit_unsat
    {dE cE kE : ℕ} {H : Set (List Bool)}
    (R : CookLevin.Quasilinear.PolySuccinctReduction H)
    (D : ∀ x, Circuit Boolean.signature (R.addressBits x) (3 * (R.variableBits x + 1)))
    (hD_eval : ∀ x (b : BitString (R.addressBits x)) (w : Fin (3 * (R.variableBits x + 1))),
      (D x).eval Boolean.interpretation b w =
        (CookLevin.Quasilinear.clauseOutputBits (R.variableBits x)
          (R.clause (x, Cslib.BitString.binaryValue (List.ofFn b)))).getD w false)
    (s_cap L_E : List Bool → ℕ)
    (hLE : ∀ x, cE * (R.addressBits x + ((D x).size + 3 * s_cap x + 17) + 1) ^ kE ≤ L_E x)
    (hWE : ∀ {q m_out : ℕ} (Q : Circuit Boolean.signature q m_out),
      ∃ E : Circuit Unbounded.extSignature q Q.size,
        E.eval (Unbounded.extInterpretation majority) = Q.program.eval Boolean.interpretation ∧
        E.depth ≤ dE + 1 ∧
        (Circuit.encCode Unbounded.encExtOp E.code).length ≤ cE * (q + Q.size + 1) ^ kE)
    (hW_poly : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (R.variableBits x) 1,
      W.size ≤ s_cap x ∧
      (R.formula x).eval (fun v => W.eval Boolean.interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true)
    (x : List Bool) :
    x ∈ H ↔ ∃ w : List Bool,
      w.length = Boolean.certLength (R.variableBits x) (s_cap x) + (2 * L_E x + 1) ∧
      padTc0VerifyCircuit (dE + 1) D s_cap (x, w) ∉
        SignatureCircuitSAT (Unbounded.extInterpretation majority) := by
  have hpad_iff (w : List Bool) := Unbounded.padTo_mem_SignatureCircuitSAT_iff majority
    (tc0VerifyCircuit (dE + 1) D s_cap (x, w)).snd (max x.length (R.addressBits x))
    (le_max_right x.length (R.addressBits x))
  constructor
  · intro hx
    obtain ⟨W, hW_sz, hW_sat⟩ := hW_poly x hx
    let wW := Boolean.certificate (R.variableBits x) (s_cap x) W.code.1 (W.outputs 0).toNat
    have hwW_len : wW.length = Boolean.certLength (R.variableBits x) (s_cap x) :=
      Boolean.length_certificate_code W hW_sz
    set Q := SuccinctVerifier.certificateCircuit (D x) (s_cap x) wW with hQ_def
    have hQ_unsat : (⟨R.addressBits x, Q⟩ : Σ n, Circuit Boolean.signature n 1) ∉ CircuitSAT :=
      (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff (D x) (s_cap x) wW).2
        ⟨W, by simpa using SuccinctVerifier.decodeCertificate_certificate_append W hW_sz [],
          (SuccinctVerifier.eval_toCNF_eq_true_iff (D x) _).2 <|
            (CookLevin.Quasilinear.forall_eval_decodeClause_iff R
              (fun b => (D x).eval Boolean.interpretation b) (hD_eval x) _).2 hW_sat⟩
    obtain ⟨E, hE_eval, hE_depth, hE_len⟩ := hWE Q
    have hE_len_le : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ L_E x :=
      hE_len.trans <| (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by
        have := SuccinctVerifier.size_certificateCircuit_le (D x) (s_cap x) wW
        dsimp only [Q]; omega) kE)).trans (hLE x)
    let wE_core := delimit (Circuit.encCode Unbounded.encExtOp E.code)
    have hwE_core_le : wE_core.length ≤ 2 * L_E x + 1 := by enc_len [wE_core] at hE_len_le ⊢
    let pad := List.replicate (2 * L_E x + 1 - wE_core.length) false
    refine ⟨wW ++ (wE_core ++ pad), by simp [List.length_append, hwW_len, pad]; omega, ?_⟩
    rw [padTc0VerifyCircuit, hpad_iff]
    dsimp only [tc0VerifyCircuit]
    rw [← hwW_len, List.take_left, List.drop_left, ← hQ_def,
      Unbounded.decodeExtCircuit_delimit_append E hE_depth pad]
    exact (not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority Q E).2
      ⟨hE_eval, hQ_unsat⟩
  · rintro ⟨w, -, hunsat⟩
    rw [padTc0VerifyCircuit, hpad_iff w] at hunsat
    simp only [tc0VerifyCircuit] at hunsat
    set wW := w.take (Boolean.certLength (R.variableBits x) (s_cap x))
    set Q := SuccinctVerifier.certificateCircuit (D x) (s_cap x) wW
    cases hdecE : Unbounded.decodeExtCircuit (dE + 1) (R.addressBits x) Q.size
        (w.drop (Boolean.certLength (R.variableBits x) (s_cap x))) with
    | none => rw [hdecE] at hunsat; exact False.elim (hunsat ⟨fun _ => false, by simp⟩)
    | some E =>
      rw [hdecE] at hunsat
      obtain ⟨W, -, hW_cnf⟩ := (SuccinctVerifier.not_mem_CircuitSAT_certificateCircuit_iff
        (D x) (s_cap x) wW).1
        ((not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority Q E).1 hunsat).2
      exact (R.mem_iff x).2
        ((CookLevin.Quasilinear.satisfiable_toCNF_iff_formula R (hD_eval x)).1 ⟨_, hW_cnf⟩)

private theorem mem_NTIME_two_pow_div_pow_of_polyWitness
    (hSAT : ∀ d : ℕ, HasForallPolySavingsMajDepthSATDecider d) (k_t : ℕ)
    (hEval_tc0 : circuitEvalLanguage ∈ TC0)
    {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H)
    {cW kW : ℕ}
    (hW_poly : ∀ x ∈ H, ∃ W : Circuit Boolean.signature (R.variableBits x) 1,
      W.size ≤ cW * (x.length + 1) ^ kW ∧
      (R.formula x).eval (fun v => W.eval Boolean.interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k_t) := by
  classical
  obtain ⟨dE, cE, kE, hWE⟩ :=
    AlgorithmsToLowerBounds.exists_wireEvaluatorExt_of_circuitEval_mem_TC0 hEval_tc0
  obtain ⟨D, hD_pt, hD_eval⟩ := CircuitValue.exists_uniformCircuitFamily
    R.addressBits_polyTime R.clauseBitsWidth_polyTime R.clauseOutputBits_polyTime
  obtain ⟨cD, kD, hDsize_le⟩ :=
    (((ComputableInPolyTime.length (enc := Boolean.encGate)).comp hD_pt.fst').of_enc_eq fun x =>
      congrArg encUnary (Circuit.length_code_fst (D x)).symm).polyBounded_length.exists_le
  let s_cap (x : List Bool) := cW * (x.length + 1) ^ kW
  obtain ⟨cL, kL, hLE_poly⟩ := polynomiallyBounded_iff_le.1
    (show PolynomiallyBounded fun n =>
      cE * (((6 + R.slack) * (n + 1) + 10) +
        (cD * (n + 1) ^ kD + 3 * (cW * (n + 1) ^ kW) + 17) + 1) ^ kE by fun_prop)
  let L_E (x : List Bool) := cL * (x.length + 1) ^ kL
  let ℓ (x : List Bool) := Boolean.certLength (R.variableBits x) (s_cap x) + (2 * L_E x + 1)
  have hs_cap_pt : ComputableInPolyTime s_cap encBits encUnary := by dsimp only [s_cap]; polytime
  have hℓ_pt : ComputableInPolyTime ℓ encBits encUnary := by
    have _ := R.variableBits_polyTime
    dsimp only [ℓ, L_E, s_cap, Boolean.certLength]; polytime
  exact mem_NTIME_two_pow_div_pow_of_unsat hSAT k_t (dE + 1 + 5) 5 R.slack hℓ_pt
    (computableInPolyTime_padTc0VerifyCircuit (dE + 1) D s_cap
      R.addressBits_polyTime R.variableBits_polyTime hs_cap_pt hD_pt)
    (fun p => (Unbounded.depth_padTo_le _ _ _).trans (depth_tc0VerifyCircuit_le (dE + 1) D s_cap p))
    (fun p => le_max_left _ _)
    (fun p => max_le (by omega) (R.addressBits_le p.1))
    (mem_iff_exists_padTc0VerifyCircuit_unsat R D hD_eval s_cap L_E (fun x =>
      have hq : R.addressBits x ≤ (6 + R.slack) * (x.length + 1) + 10 := by
        have := Nat.log_le_self 2 (x.length + 2); have := R.addressBits_le x; nlinarith
      have hDs : (D x).size ≤ cD * (x.length + 1) ^ kD := by
        simpa [encUnary_apply] using hDsize_le x
      (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (by dsimp only [s_cap]; omega) kE)).trans
        (hLE_poly x.length))
      (fun Q => let ⟨E, h1, h2, _, _, h5⟩ := hWE Q; ⟨E, h1, h2, h5⟩) hW_poly)

/-! ### 3. `NEXP ⊄ TC⁰` and `E^NP ⊄ TC⁰` from constant-depth `majority` / `IntThreshold`-SAT -/

/-- **Conditional `TC⁰` lower-bound transfer for `NEXP`** (wire-evaluator SAT-to-lower-bound step
after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2, pp. 8, 13): assuming an
`(a, k)`-dependent `O(2 ^ n / (n + 1) ^ k)` exact SAT algorithm family across all constant majority
depths (`∀ d, HasForallPolySavingsMajDepthSATDecider d`, strictly weaker than `k`-uniform
`HasSuperpolySavingsMajDepthSATDecider`, and still open), `NEXP ⊄ TC⁰`. No unconditional `TC⁰`
separation is claimed. -/
theorem exists_mem_NEXP_notMem_TC0_of_extMajSAT
    (hSAT : ∀ d : ℕ, HasForallPolySavingsMajDepthSATDecider d) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 := by
  by_contra h
  push Not at h
  have hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly :=
    fun L hL => NC_subset_PPoly 1 (TC0_subset_NC_one (h L hL))
  have hEval_tc0 : circuitEvalLanguage ∈ TC0 :=
    h circuitEvalLanguage (EXP_subset_NEXP (P_subset_EXP circuitEvalLanguage_mem_P))
  obtain ⟨k_t, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_in, hH_out⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_in
  obtain ⟨cW, hW⟩ := EasyWitness.succinctWitness_of_NEXP_subset_PPoly hPPoly R
  exact hH_out (mem_NTIME_two_pow_div_pow_of_polyWitness hSAT k_t hEval_tc0 R hW)

/-- **Conditional `TC⁰` lower-bound transfer for `E^NP`** (wire-evaluator SAT-to-lower-bound step
after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2, pp. 8, 13, and Section 5):
assuming `∀ d, HasForallPolySavingsMajDepthSATDecider d` (strictly weaker than `k`-uniform
`HasSuperpolySavingsMajDepthSATDecider`, and still open), `E^NP ⊄ TC⁰`. No unconditional `TC⁰`
separation is claimed. -/
theorem exists_mem_ENP_notMem_TC0_of_extMajSAT
    (hSAT : ∀ d : ℕ, HasForallPolySavingsMajDepthSATDecider d) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ TC0 := by
  classical
  by_contra h
  push Not at h
  have hEval_tc0 : circuitEvalLanguage ∈ TC0 :=
    h circuitEvalLanguage (NP_subset_ENP (P_subset_NP circuitEvalLanguage_mem_P))
  obtain ⟨k_t, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_in, hH_out⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH_in
  have hW_PPoly : R.witnessLanguage ∈ PPoly :=
    NC_subset_PPoly 1 (TC0_subset_NC_one (h R.witnessLanguage R.witnessLanguage_mem_ENP))
  obtain ⟨C, p, hp, hC⟩ := mem_PPoly_iff_exists_circuits.1 hW_PPoly
  obtain ⟨cp, kp, hp_le⟩ := polynomiallyBounded_iff_le.1 hp
  let M_len : ℕ := 8 + R.slack + 12
  refine hH_out (mem_NTIME_two_pow_div_pow_of_polyWitness hSAT k_t hEval_tc0 R
    (cW := 2 + cp * M_len ^ kp) (kW := kp) fun x hx => ?_)
  let W : Circuit Boolean.signature (R.variableBits x) 1 :=
    Boolean.prefixCircuit (delimit x) (C ((delimit x).length + R.variableBits x))
  have hlen_sum : (delimit x).length + R.variableBits x + 1 ≤ M_len * (x.length + 1) := by
    have := Nat.log_le_self 2 (x.length + 2)
    have := R.variableBits_le x
    rw [length_delimit]
    dsimp only [M_len]
    nlinarith
  have hW_sz : W.size ≤ (2 + cp * M_len ^ kp) * (x.length + 1) ^ kp := by
    have hpos : 1 ≤ (x.length + 1) ^ kp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc W.size = 2 + (C ((delimit x).length + R.variableBits x)).size :=
          Boolean.size_prefixCircuit _ _
      _ ≤ 2 + p ((delimit x).length + R.variableBits x) := Nat.add_le_add_left (hC _).1 2
      _ ≤ 2 + cp * ((delimit x).length + R.variableBits x + 1) ^ kp :=
          Nat.add_le_add_left (hp_le _) 2
      _ ≤ 2 + cp * (M_len * (x.length + 1)) ^ kp :=
          Nat.add_le_add_left (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left hlen_sum kp)) 2
      _ = 2 + (cp * M_len ^ kp) * (x.length + 1) ^ kp := by rw [mul_pow, mul_assoc]
      _ ≤ (2 + cp * M_len ^ kp) * (x.length + 1) ^ kp := by rw [add_mul]; nlinarith
  refine ⟨W, hW_sz, R.eval_formula_of_agree_witnessBit hx
    (f := fun bv => W.eval Boolean.interpretation bv 0) fun bv => ?_⟩
  have happ : List.ofFn (Fin.append (fun i : Fin (delimit x).length => (delimit x)[i.val]) bv) =
      delimit x ++ List.ofFn bv := by
    rw [List.ofFn_fin_append, List.ofFn_getElem]
  dsimp only [W]
  rw [Boolean.eval_prefixCircuit, congrFun ((hC _).2 _) 0]
  simp only [single_apply, Language.slice, happ, decide_eq_true_eq]
  exact R.delimit_append_mem_witnessLanguage_iff x bv

private theorem hasForallPolySavingsMajDepthSAT_of_intThrDepthSAT (d : ℕ)
    (hSAT : HasForallPolySavingsIntThrDepthSATDecider (2 * (d + 1))) :
    HasForallPolySavingsMajDepthSATDecider d :=
  fun a k => by
    obtain ⟨n₀, alg, T, S, hO, hSpec, M, hT⟩ :=
      lift_forall_poly_savings_via_polytime
        (encG := encBool) (sizeA := Sigma.fst) (sizeB := Sigma.fst)
        (P := fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
          c.snd.depthWith majorityCost ≤ d ∧ c.snd.depth ≤ 2 * (d + 1))
        (Q := fun b : Σ n, Circuit IntThreshold.signature n 1 => b.snd.depth ≤ 2 * (d + 1))
        (SpecA := fun c res =>
          res = true ↔ c ∈ SignatureCircuitSAT (Unbounded.extInterpretation majority))
        (SpecB := fun b res => res = true ↔ b ∈ SignatureCircuitSAT IntThreshold.interpretation)
        computableInPolyTime_extToIntThresholdSigma (fun _ => rfl)
        (fun c hP => by
          simpa only [extToIntThresholdSigma, depth_extToIntThresholdCircuit] using hP.2)
        (fun c res _ hiff => by
          rw [hiff]
          simp only [mem_SignatureCircuitSAT, extToIntThresholdSigma,
            eval_extToIntThresholdCircuit])
        hSAT a k
    exact ⟨n₀, alg, T, S, hO, fun c hn hdm hd hlen => hSpec c hn ⟨hdm, hd⟩ hlen,
      M, fun c hn hdm hd hlen => hT c hn ⟨hdm, hd⟩ hlen⟩

/-- **Conditional `TC⁰` lower-bound transfer for `NEXP` from `IntThreshold`-SAT** (pullback
corollary of `exists_mem_NEXP_notMem_TC0_of_extMajSAT` via the depth-preserving gate embedding
`extToIntThresholdSigma` and `lift_forall_poly_savings_via_polytime`, without invoking Hofmeister
weight reduction; after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2,
pp. 8, 13): assuming `∀ d, HasForallPolySavingsIntThrDepthSATDecider d` (strictly weaker than
`k`-uniform `HasSuperpolySavingsIntThrDepthSATDecider`, and still open), `NEXP ⊄ TC⁰`. No
unconditional `TC⁰` separation is claimed. -/
theorem exists_mem_NEXP_notMem_TC0_of_superpoly_intThrSAT
    (hSAT : ∀ d : ℕ, HasForallPolySavingsIntThrDepthSATDecider d) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 :=
  exists_mem_NEXP_notMem_TC0_of_extMajSAT fun d =>
    hasForallPolySavingsMajDepthSAT_of_intThrDepthSAT d (hSAT (2 * (d + 1)))

/-- **Conditional `TC⁰` lower-bound transfer for `E^NP` from `IntThreshold`-SAT** (pullback
corollary of `exists_mem_ENP_notMem_TC0_of_extMajSAT` via the depth-preserving gate embedding
`extToIntThresholdSigma` and `lift_forall_poly_savings_via_polytime`, without invoking Hofmeister
weight reduction; after [Williams2014], July 31, 2012 full version, Section 3, Theorem 3.2,
pp. 8, 13, and Section 5): assuming `∀ d, HasForallPolySavingsIntThrDepthSATDecider d` (strictly
weaker than `k`-uniform `HasSuperpolySavingsIntThrDepthSATDecider`, and still open), `E^NP ⊄ TC⁰`.
No unconditional `TC⁰` separation is claimed. -/
theorem exists_mem_ENP_notMem_TC0_of_superpoly_intThrSAT
    (hSAT : ∀ d : ℕ, HasForallPolySavingsIntThrDepthSATDecider d) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ TC0 :=
  exists_mem_ENP_notMem_TC0_of_extMajSAT fun d =>
    hasForallPolySavingsMajDepthSAT_of_intThrDepthSAT d (hSAT (2 * (d + 1)))

/-! ### 4. Inline boundary witnesses for `verifyUnsatDeMorganExt` -/

-- Concrete UNSAT witness (faithful evaluator on `x ∧ ¬x`) and SAT rejection witnesses
-- (lying wire evaluator on UNSAT `x ∧ ¬x`, and faithful evaluator on SAT `¬x`).
private example :
    let qUnsat : Circuit Boolean.signature 1 1 :=
      (Circuit.oneGate (σ := Boolean.signature) .and id).comp
        ((Circuit.wiring Boolean.signature (fun _ : Fin 1 => (0 : Fin 1))).append
          (Circuit.oneGate (σ := Boolean.signature) .not (fun _ => 0)))
    let eFaithful : Circuit Unbounded.extSignature 1 qUnsat.size :=
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) (fun _ => 0)).append
        (Unbounded.constCircuit Unbounded.toExt false)
    let eLying : Circuit Unbounded.extSignature 1 qUnsat.size :=
      (Unbounded.constCircuit Unbounded.toExt false).append
        (Unbounded.constCircuit Unbounded.toExt false)
    let qSat : Circuit Boolean.signature 1 1 :=
      Circuit.oneGate (σ := Boolean.signature) .not (fun _ => 0)
    let eSatFaithful : Circuit Unbounded.extSignature 1 qSat.size :=
      Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) (fun _ => 0)
    (⟨1, verifyUnsatDeMorganExt qUnsat eFaithful⟩ ∉
      SignatureCircuitSAT (Unbounded.extInterpretation majority)) ∧
    (⟨1, verifyUnsatDeMorganExt qUnsat eLying⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation majority)) ∧
    (⟨1, verifyUnsatDeMorganExt qSat eSatFaithful⟩ ∈
      SignatureCircuitSAT (Unbounded.extInterpretation majority)) := by
  intro qUnsat eFaithful eLying qSat eSatFaithful
  refine ⟨?_, ?_, ?_⟩
  · rw [not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff]
    refine ⟨funext fun x => funext fun k => ?_, ?_⟩
    · have hxeq : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hxeq]
      cases x 0 <;> fin_cases k <;> decide
    · rw [mem_CircuitSAT]
      rintro ⟨x, hx⟩
      have hxeq : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hxeq] at hx
      cases hb : x 0 <;> (rw [hb] at hx; revert hx; decide)
  · by_contra hnot
    have heq := (not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority qUnsat eLying).1
      hnot |>.1
    have h0 := congrFun (congrFun heq (fun _ => false)) ⟨0, by decide⟩
    revert h0
    decide
  · by_contra hnot
    have hunsat :=
      ((not_mem_SignatureCircuitSAT_verifyUnsatDeMorganExt_iff majority qSat eSatFaithful).1 hnot).2
    exact hunsat ⟨fun _ => false, by decide⟩

end Cslib.Circuits.Boolean.WeightedThreshold
