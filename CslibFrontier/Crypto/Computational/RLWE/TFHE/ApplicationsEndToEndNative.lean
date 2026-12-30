/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.DecisionTreeNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.GatesNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.HomomorphicDFANative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.ObliviousArrayNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.QuantizedNNNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNative

import CslibFrontier.Tactic.RealizePPT

/-!
# End-to-End Native TFHE Application Pipelines

Composes six native TFHE application modules into verified evaluation-followed-by-phase/decode
pipelines with named `enc_structure` parameter and output bundles, exact semantic equivalences,
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses assembled from the
imported module theorems, and active pinned witnesses (background:
[ChillottiGamaGeorgievaIzabachene2016], [ChillottiGamaGeorgievaIzabachene2017],
[GentrySahaiWaters2013]):

1. **Bootstrapped boolean gates** (`tfheGateEvalDecodeResidues`): composes
   `BootBinGate.applyResidues` and `decodeBoolResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/GatesNative.lean`.
2. **Radix-`B` unsigned arithmetic and comparison** (`tfheRadixArithPhaseResidues`): composes
   `tfheRadixAddResidues`, `tfheRadixSubResidues`, and `tfheRadixLtResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixArithNative.lean` with `lwePhaseResidues`.
3. **Oblivious array execution** (`tfheArrayExecPhaseResidues`): composes
   `tfheArrayExecResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/ObliviousArrayNative.lean` with
   `sampleExtractResidues` and `lwePhaseResidues`.
4. **Bootstrapped LWE DFA evaluation** (`tfheDFAEvalPhaseResidues`): composes
   `lweDFAEvalResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/HomomorphicDFANative.lean` with
   `lwePhaseResidues`.
5. **Quantized multi-layer perceptron** (`tfheMLPEvalPhaseResidues`): composes `tfheMLPResidues`
   from `CslibFrontier/Crypto/Computational/RLWE/TFHE/QuantizedNNNative.lean` with
   `lwePhaseResidues`.
6. **Threshold comparisons, decision trees, and weighted forests**
   (`tfheThresholdCmpPhaseResidues`, `tfheDecisionTreePhaseResidues`,
   `tfheDecisionForestPhaseResidues`): composes all four evaluators and both record encodings from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/DecisionTreeNative.lean` with
   `lwePhaseResidues`.

## Scope

Composes existing native residue evaluators with `sampleExtractResidues`, `lwePhaseResidues`, and
`decodeBoolResidues` without proving new noise bounds or security reductions. Guard conditions are
as follows: `tfheGateEvalDecodeResidues_eq`, `tfheDFAEvalPhaseResidues_eq`,
`tfheThresholdCmpPhaseResidues_eq`, `tfheDecisionTreePhaseResidues_eq`, and
`tfheDecisionForestPhaseResidues_eq` require no `0 < q` guard (the latter two retain only the
tree/forest `Odd q` zero-collapse guards); `tfheRadixArithPhaseResidues_eq` guards `0 < q` on
`k = 0 → n ≠ 0 →`, `tfheMLPEvalPhaseResidues_eq` guards `0 < q` on
`net.depth = 0 → m_out ≠ 0 → n ≠ 0 →`, and `tfheArrayExecPhaseResidues_eq` guards `0 < q`
unconditionally (since `2 ^ k ≥ 1`). Parameter bundles use binary `encNat` except for
`TFHECircuitBootParams.ellOut` (`encUnary`, required by `circuitBootstrapResidues`). Unary scalar
inputs on the PPT theorems are only `d` (all pipelines), `ellOut` via `encTFHECircuitBootParams`
(circuit-bootstrapping pipelines), and `n` on `tfheRadixArithPhaseResidues` (required by
`tfheRadixSubResidues` and `tfheRadixLtResidues`). Headline theorems are collected in the result
registry entry `tfhe-applications-end-to-end-native`
(`CslibFrontierResults.Entries.TFHEApplicationsNative`).

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.TFHEPBSParams`, `Cslib.Crypto.RLWE.TFHE.encTFHEPBSParams`,
  `Cslib.Crypto.RLWE.TFHE.TFHECircuitBootParams`,
  `Cslib.Crypto.RLWE.TFHE.encTFHECircuitBootParams`,
  `Cslib.Crypto.RLWE.TFHE.TFHERadixArithPhases`,
  `Cslib.Crypto.RLWE.TFHE.encTFHERadixArithPhases`: named parameter and output records with
  `enc_structure` encodings.
* `Cslib.Crypto.RLWE.TFHE.tfheGateEvalDecodeResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixArithPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayExecPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheDFAEvalPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheMLPEvalPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheThresholdCmpPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreePhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionForestPhaseResidues`: end-to-end native Eval→Phase/Decode
  pipelines.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheGateEvalDecodeResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixArithPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheArrayExecPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheDFAEvalPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheMLPEvalPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheThresholdCmpPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionTreePhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.tfheDecisionForestPhaseResidues_eq`: exact semantic equivalences.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheGateEvalDecodeResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixArithPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheArrayExecPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheDFAEvalPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheMLPEvalPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheThresholdCmpPhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheDecisionTreePhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheDecisionForestPhaseResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances
  in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 377–408, Springer, 2017.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Named Parameter and Output Records -/

/-- Binary decomposition parameters shared by single-PBS TFHE pipelines. -/
@[ext] structure TFHEPBSParams where
  /-- Blind-rotation gadget bit-width. -/
  bG : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHEPBSParams` via `enc_structure`. -/
enc_structure encTFHEPBSParams : TFHEPBSParams where
  bG : encNat, bKs : encNat, ellBr : encNat, ellKs : encNat

/-- Gadget parameters shared by circuit-bootstrapping TFHE pipelines. -/
@[ext] structure TFHECircuitBootParams where
  /-- Blind-rotation gadget bit-width. -/
  bBr : ℕ
  /-- Key-switching gadget bit-width. -/
  bKs : ℕ
  /-- Private functional key-switching gadget bit-width. -/
  bPf : ℕ
  /-- Output RGSW gadget bit-width. -/
  bOut : ℕ
  /-- Blind-rotation gadget digit count. -/
  ellBr : ℕ
  /-- Key-switching gadget digit count. -/
  ellKs : ℕ
  /-- Private functional key-switching gadget digit count. -/
  ellPf : ℕ
  /-- Output RGSW gadget digit count (encoded in unary). -/
  ellOut : ℕ
  deriving DecidableEq

/-- Encoding of `TFHECircuitBootParams` via `enc_structure` (`ellOut` in unary, rest binary). -/
enc_structure encTFHECircuitBootParams : TFHECircuitBootParams where
  bBr : encNat, bKs : encNat, bPf : encNat, bOut : encNat,
  ellBr : encNat, ellKs : encNat, ellPf : encNat, ellOut : encUnary

/-- Decrypted LWE phase outputs of radix-`B` addition, subtraction, and strict comparison. -/
@[ext] structure TFHERadixArithPhases where
  /-- Per-limb phases of the radix-`B` sum. -/
  addLimbs : List ℕ
  /-- Phase of the addition carry-out ciphertext. -/
  addCarry : ℕ
  /-- Per-limb phases of the radix-`B` difference. -/
  subLimbs : List ℕ
  /-- Phase of the subtraction carry-out ciphertext. -/
  subCarry : ℕ
  /-- Phase of the strict less-than comparison ciphertext. -/
  lt : ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHERadixArithPhases` via `enc_structure`. -/
enc_structure encTFHERadixArithPhases : TFHERadixArithPhases where
  addLimbs : (encList encNat), addCarry : encNat, subLimbs : (encList encNat),
  subCarry : encNat, lt : encNat

/-! ### 2. End-to-End Native Eval→Phase/Decode Pipelines -/

/-- Native bootstrapped boolean gate evaluation followed by `decodeBoolResidues`. -/
@[expose] def tfheGateEvalDecodeResidues (d q : ℕ) (p : TFHEPBSParams)
    (ek : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × List (List (List ℕ × ℕ)))
    (ct₁ ct₂ : List ℕ × ℕ) (op : BootBinGate) (s : List ℕ) : Bool :=
  decodeBoolResidues q s (op.applyResidues d q p.bG p.bKs p.ellBr p.ellKs ek ct₁ ct₂)

/-- Native radix-`B` add, subtract, and less-than evaluation followed by `lwePhaseResidues`. -/
@[expose] def tfheRadixArithPhaseResidues (n d q B : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A B_ct : List (List ℕ × ℕ)) (ct_cin : List ℕ × ℕ) (s : List ℕ) : TFHERadixArithPhases :=
  let addR := tfheRadixAddResidues d q B p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A B_ct ct_cin
  let subR := tfheRadixSubResidues n d q B p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A B_ct
  let ltR := tfheRadixLtResidues n d q B p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A B_ct
  ⟨addR.1.map (lwePhaseResidues q s), lwePhaseResidues q s addR.2,
    subR.1.map (lwePhaseResidues q s), lwePhaseResidues q s subR.2,
    lwePhaseResidues q s ltR⟩

/-- Native oblivious array execution followed by sample extraction and `lwePhaseResidues`. -/
@[expose] def tfheArrayExecPhaseResidues (d q k : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ops : List ArrayOpResidues)
    (arr : List (List ℕ × List ℕ)) (s : List ℕ) : List ℕ :=
  (tfheArrayExecResidues d q k p.bBr p.bPf p.bOut p.ellBr p.ellPf p.ellOut
    p.bKs p.ellKs cbk ksk ops arr).map fun ct =>
      lwePhaseResidues q s (sampleExtractResidues d q ct)

/-- Native bootstrapped LWE DFA evaluation followed by `lwePhaseResidues`. -/
@[expose] def tfheDFAEvalPhaseResidues (d q : ℕ) (p : TFHEPBSParams)
    (step : List (List ℕ)) (q₀ : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (stream : List (List ℕ × ℕ)) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s (lweDFAEvalResidues d q p.bG p.bKs p.ellBr p.ellKs step q₀ bk ksk stream)

/-- Native quantized MLP evaluation followed by per-neuron `lwePhaseResidues`. -/
@[expose] def tfheMLPEvalPhaseResidues (d q negPad posPad : ℕ) (p : TFHEPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (net : List QuantLayerResidues)
    (cts : List (List ℕ × ℕ)) (s : List ℕ) : List ℕ :=
  (tfheMLPResidues d q negPad posPad p.bG p.bKs p.ellBr p.ellKs bk ksk net cts).map
    (lwePhaseResidues q s)

/-- Native threshold comparison followed by `lwePhaseResidues`. -/
@[expose] def tfheThresholdCmpPhaseResidues (d q M : ℕ) (p : TFHEPBSParams)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (thresh : ℤ) (ct : List ℕ × ℕ) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s
    (lweThresholdCmpResidues d q M p.bG p.bKs p.ellBr p.ellKs bk ksk thresh ct)

/-- Native LWE decision-tree evaluation followed by `lwePhaseResidues`. -/
@[expose] def tfheDecisionTreePhaseResidues (d q M P_out : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (steps : List DecisionTreeStep)
    (cts : List (List ℕ × ℕ)) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s (tfheDecisionTreeLWEResidues d q M P_out p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk steps cts)

/-- Native weighted decision-forest evaluation followed by `lwePhaseResidues`. -/
@[expose] def tfheDecisionForestPhaseResidues (d q M P_out : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (forest : DecisionForestResidues)
    (cts : List (List ℕ × ℕ)) (s : List ℕ) : ℕ :=
  lwePhaseResidues q s (tfheDecisionForestResidues d q M P_out p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk forest cts)

/-! ### 3. Exact End-to-End Semantic Equivalences -/

/-- Unconditional agreement between `tfheGateEvalDecodeResidues` and
`decodeBool q s (op.apply ...)`. -/
theorem tfheGateEvalDecodeResidues_eq {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) (ct₁ ct₂ : LWECiphertext n q) (op : BootBinGate)
    (s : Fin n → Bool) :
    tfheGateEvalDecodeResidues d q ⟨b_g, b_ks, ℓ, ℓ_ks⟩ (evalKeyResidues ek)
        (lweCtResidues ct₁) (lweCtResidues ct₂) op (polyResidues (binarySecret q s)) =
      decodeBool q s (op.apply b_g b_ks ek ct₁ ct₂) := by
  rw [tfheGateEvalDecodeResidues, op.applyResidues_eq b_g b_ks ek ct₁ ct₂, decodeBoolResidues_eq]

private theorem lwePhaseResidues_eq_of_zero_or_pos {n q : ℕ} (s : Fin n → ZMod q)
    (ct : LWECiphertext n q) (h : q = 0 → n = 0 ∨ lweCtResidues ct = (List.replicate n 0, 0)) :
    lwePhaseResidues q (polyResidues s) (lweCtResidues ct) = (ct.phase s).val := by
  cases q with
  | succ q' =>
    have : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
    exact lwePhaseResidues_eq s ct
  | zero =>
    rcases h rfl with rfl | h0
    · simp [lwePhaseResidues, lweCtResidues, polyResidues, LWECiphertext.phase, dotProduct]
    · have hm : ct.mask = 0 := funext fun i => by
        have hi := congrArg (fun l => l.getD i.val 0) (congrArg Prod.fst h0)
        simpa [lweCtResidues, polyResidues, List.getD_eq_getElem?_getD, i.isLt] using hi
      have hb : ct.body = 0 := by simpa [lweCtResidues] using congrArg Prod.snd h0
      have hdot : (((List.replicate n 0).zip (polyResidues s)).map fun x => x.1 * x.2 % 0).sum =
          0 :=
        List.sum_eq_zero fun v hv => by
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hv
          simp [List.eq_of_mem_replicate (List.of_mem_zip hab).1]
      rw [h0, LWECiphertext.phase, hm, hb, lwePhaseResidues, hdot]
      simp

private theorem radixAdd_q_zero {n d ℓ_br ℓ_ks ℓ_pf m : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d 0 ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n 0 ℓ_ks)
    (a b : Fin m → LWECiphertext n 0) (c : LWECiphertext n 0) (hm : m ≠ 0) :
    (∀ i, (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk a b c).1 i = ⟨0, 0⟩) ∧
      (tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk a b c).2 = ⟨0, 0⟩ := by
  have hl (g : ℕ → ℕ) : radixLUT (2 * B) d 0 g = fun _ => 0 :=
    funext fun _ => by simp [radixLUT]
  induction m with
  | zero => exact absurd rfl hm
  | succ m ih =>
    simp only [tfheRadixAdd, hl, fullDomainPBS_zero_lut, materializeLWECt_eq]
    refine ⟨fun i => Fin.lastCases (by simp) (fun j => ?_) i, trivial⟩
    simpa only [Fin.snoc_castSucc] using
      (ih (Fin.init a) (Fin.init b) (Nat.ne_zero_of_lt j.isLt)).1 j

/-- `tfheRadixArithPhaseResidues` agrees with the exact phases of `tfheRadixAdd`, `tfheRadixSub`,
and `tfheRadixLt` whenever `k = 0 → n ≠ 0 → 0 < q` and the radix `Odd q` guard holds. -/
theorem tfheRadixArithPhaseResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B b_br b_ks b_pf b_out ℓ_out : ℕ) (hq : k = 0 → n ≠ 0 → 0 < q)
    (hq_odd : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A B_ct : Fin k → LWECiphertext n q) (ct_cin : LWECiphertext n q) (s : Fin n → ZMod q) :
    tfheRadixArithPhaseResidues n d q B ⟨b_br, b_ks, b_pf, b_out, ℓ_br, ℓ_ks, ℓ_pf, ℓ_out⟩
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i)) (List.ofFn fun i => lweCtResidues (B_ct i))
        (lweCtResidues ct_cin) (polyResidues s) =
      let addR := tfheRadixAdd B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin
      let subR := tfheRadixSub B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
      let ltR := tfheRadixLt B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
      ⟨List.ofFn fun i => ((addR.1 i).phase s).val, (addR.2.phase s).val,
        List.ofFn fun i => ((subR.1 i).phase s).val, (subR.2.phase s).val,
        (ltR.phase s).val⟩ := by
  have hph (ct : LWECiphertext n q) (hz : q = 0 → k ≠ 0 → ct = ⟨0, 0⟩) :
      lwePhaseResidues q (polyResidues s) (lweCtResidues ct) = (ct.phase s).val :=
    lwePhaseResidues_eq_of_zero_or_pos s ct fun hq0 => by
      by_cases hk : k = 0
      · exact .inl (by_contra fun hn => (hq hk hn).ne' hq0)
      · subst hq0
        exact .inr (by simp [hz rfl hk, lweCtResidues, polyResidues_zero])
  rw [tfheRadixArithPhaseResidues]
  dsimp only
  rw [tfheRadixAddResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd cbk ksk A B_ct ct_cin,
    tfheRadixSubResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd cbk ksk A B_ct,
    tfheRadixLtResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd cbk ksk A B_ct]
  refine TFHERadixArithPhases.ext ?_ ?_ ?_ ?_ ?_
  · simp only [List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i => hph _ fun hq0 hk => by
      subst hq0
      exact (radixAdd_q_zero B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin hk).1 i
  · exact hph _ fun hq0 hk => by
      subst hq0
      exact (radixAdd_q_zero B b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct ct_cin hk).2
  · simp only [List.map_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    dsimp only [Function.comp_apply, tfheRadixSub]
    exact hph _ fun hq0 hk => by
      subst hq0
      exact (radixAdd_q_zero B b_br b_ks b_pf b_out ℓ_out cbk ksk A
        (fun j => negateLimb B 0 (B_ct j)) (lweConst (2 * B) 0 1) hk).1 i
  · dsimp only [tfheRadixSub]
    exact hph _ fun hq0 hk => by
      subst hq0
      exact (radixAdd_q_zero B b_br b_ks b_pf b_out ℓ_out cbk ksk A
        (fun j => negateLimb B 0 (B_ct j)) (lweConst (2 * B) 0 1) hk).2
  · exact hph _ fun hq0 hk => by
      subst hq0
      simp only [tfheRadixLt, tfheRadixSub,
        (radixAdd_q_zero B b_br b_ks b_pf b_out ℓ_out cbk ksk A
          (fun j => negateLimb B 0 (B_ct j)) (lweConst (2 * B) 0 1) hk).2]
      ext i <;> simp [lweConst]

/-- `tfheArrayExecPhaseResidues` agrees with the extracted coefficient-`0` phases of
`tfheArrayExec` whenever `0 < q` and the array `Odd q` guard holds. -/
theorem tfheArrayExecPhaseResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k b_br b_pf b_out ℓ_out b_ks : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ops : List (ArrayOp n d q)) (hq : 0 < q)
    (hodd : k ≠ 0 → ops ≠ [] → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (arr : Vector (Ciphertext d q) (2 ^ k)) (s : Fin d → ZMod q) :
    tfheArrayExecPhaseResidues d q k ⟨b_br, b_ks, b_pf, b_out, ℓ_br, ℓ_ks, ℓ_pf, ℓ_out⟩
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (ops.map arrayOpResidues)
        (List.ofFn fun j : Fin (2 ^ k) => ctResidues arr[j.val]) (polyResidues s) =
      List.ofFn fun j : Fin (2 ^ k) =>
        ((sampleExtract (tfheArrayExec k b_br b_pf b_out ℓ_out b_ks cbk ksk ops arr)[j.val]).phase
          s).val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [tfheArrayExecPhaseResidues,
    tfheArrayExecResidues_eq k b_br b_pf b_out ℓ_out b_ks cbk ksk ops
      (fun _ _ _ _ => hq) hodd arr, List.map_ofFn]
  exact congrArg List.ofFn <| funext fun _ => by
    simp only [Function.comp_apply, sampleExtractResidues_eq, lwePhaseResidues_eq]

/-- Unconditional agreement between `tfheDFAEvalPhaseResidues` and the exact phase of `lweDFAEval`
(including `q = 0`). -/
theorem tfheDFAEvalPhaseResidues_eq {numStates A d q ℓ_br ℓ_ks n L : ℕ} [NeZero d]
    (b_g b_ks : ℕ)
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (stream : Fin L → LWECiphertext n q) (s : Fin n → ZMod q) :
    tfheDFAEvalPhaseResidues d q ⟨b_g, b_ks, ℓ_br, ℓ_ks⟩
        (List.ofFn fun st => List.ofFn fun a => (step st a).val) q₀.val
        (bkResidues bk) (lweKSKResidues ksk)
        (List.ofFn fun t => lweCtResidues (stream t)) (polyResidues s) =
      ((lweDFAEval b_g b_ks step q₀ bk ksk stream).phase s).val := by
  rw [tfheDFAEvalPhaseResidues, lweDFAEvalResidues_eq]
  refine lwePhaseResidues_eq_of_zero_or_pos s _ fun hq0 => .inr ?_
  subst hq0
  cases L with
  | zero => simp [lweDFAEval, lweCtResidues, polyResidues_zero]
  | succ t =>
    have hl0 : lweDFATransitionLUT d 0 step = fun _ => 0 :=
      funext fun _ => by simp [lweDFATransitionLUT, halfTorusBucketLUT]
    simp [lweDFAEval, Fin.foldl_succ_last, hl0, materializeLWECt_eq, pbs_zero_lut_eq,
      lweCtResidues, polyResidues_zero]

/-- `tfheMLPEvalPhaseResidues` agrees with the per-neuron phases of `tfheMLP` whenever
`net.depth = 0 → m_out ≠ 0 → n ≠ 0 → 0 < q`. -/
theorem tfheMLPEvalPhaseResidues_eq {m_in m_out d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (negPad posPad b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (net : QuantMLP m_in m_out) (hq : net.depth = 0 → m_out ≠ 0 → n ≠ 0 → 0 < q)
    (cts : Vector (LWECiphertext n q) m_in) (s : Fin n → ZMod q) :
    tfheMLPEvalPhaseResidues d q negPad posPad ⟨b_g, b_ks, ℓ_br, ℓ_ks⟩
        (bkResidues bk) (lweKSKResidues ksk) (quantMLPResidues negPad posPad net)
        (List.ofFn fun j : Fin m_in => lweCtResidues cts[j.val]) (polyResidues s) =
      List.ofFn fun i : Fin m_out =>
        (((tfheMLP negPad posPad b_g b_ks bk ksk net cts)[i.val]).phase s).val := by
  have hmlp0 : ∀ {mi mo : ℕ} (bk0 : Fin n → RGSWCiphertext d 0 ℓ_br)
      (ksk0 : LWEKeySwitchKey d n 0 ℓ_ks) (net' : QuantMLP mi mo)
      (cts' : Vector (LWECiphertext n 0) mi) (i : Fin mo), net'.depth ≠ 0 →
      (tfheMLP negPad posPad b_g b_ks bk0 ksk0 net' cts')[i.val] = ⟨0, 0⟩ := by
    intro mi mo bk0 ksk0 net'
    induction net' with
    | nil =>
      intro _ _ hd
      exact absurd rfl hd
    | cons layer rest ih =>
      intro cts' i _
      cases rest with
      | nil =>
        have hl0 : quantActLUT d 0 negPad posPad layer.act = fun _ => 0 :=
          funext fun _ => by simp [quantActLUT, halfTorusBucketLUT]
        simp [tfheMLP, tfheQuantLayer, hl0, materializeLWECt_eq, pbs_zero_lut_eq]
      | cons l2 r2 =>
        exact ih _ i (by simp [QuantMLP.depth])
  rw [tfheMLPEvalPhaseResidues, tfheMLPResidues_eq, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i =>
    lwePhaseResidues_eq_of_zero_or_pos s _ fun hq0 => ?_
  by_cases hn : n = 0
  · exact .inl hn
  · subst hq0
    have hd : net.depth ≠ 0 := fun h0 => (hq h0 (Nat.ne_zero_of_lt i.isLt) hn).ne' rfl
    exact .inr (by simp [hmlp0 bk ksk net cts i hd, lweCtResidues, polyResidues_zero])

/-- Unconditional agreement between `tfheThresholdCmpPhaseResidues` and the exact phase of
`lweThresholdCmp` (including `q = 0` and `M = 0`). -/
theorem tfheThresholdCmpPhaseResidues_eq {d q ℓ_br ℓ_ks n : ℕ} [NeZero d]
    (M b_br b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (thresh : ℤ) (ct : LWECiphertext n q) (s : Fin n → ZMod q) :
    tfheThresholdCmpPhaseResidues d q M ⟨b_br, b_ks, ℓ_br, ℓ_ks⟩
        (bkResidues bk) (lweKSKResidues ksk) thresh (lweCtResidues ct) (polyResidues s) =
      ((lweThresholdCmp M b_br b_ks bk ksk thresh ct).phase s).val := by
  rw [tfheThresholdCmpPhaseResidues, lweThresholdCmpResidues_eq]
  refine lwePhaseResidues_eq_of_zero_or_pos s _ fun hq0 => .inr ?_
  subst hq0
  have hl0 : constSignLUT d 0 0 = fun _ => 0 := funext fun _ => by simp [constSignLUT]
  simp [lweThresholdCmp, materializeLWECt_eq, hl0, pbs_zero_lut_eq,
    lweCtResidues, polyResidues_zero]

/-- `tfheDecisionTreePhaseResidues` agrees with the exact phase of `tfheDecisionTreeLWE` whenever
the tree `Odd q` guard holds (including `q = 0`). -/
theorem tfheDecisionTreePhaseResidues_eq {numFeat n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ) (t : ThresholdTree numFeat)
    (hq : t.depth ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (cts : Vector (LWECiphertext n q) numFeat) (s : Fin d → ZMod q) :
    tfheDecisionTreePhaseResidues d q M P_out ⟨b_br, b_ks, b_pf, b_out, ℓ_br, ℓ_ks, ℓ_pf, ℓ_out⟩
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (thresholdTreeSteps t)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]) (polyResidues s) =
      ((tfheDecisionTreeLWE M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk t cts).phase s).val := by
  have heq := tfheDecisionTreeLWEResidues_eq M P_out b_br b_ks b_pf b_out ℓ_out t hq cbk ksk cts
  rw [tfheDecisionTreePhaseResidues, heq]
  refine lwePhaseResidues_eq_of_zero_or_pos s _ fun hq0 => .inr ?_
  subst hq0
  rw [← heq, tfheDecisionTreeLWEResidues, tfheDecisionTreeResidues]
  have hnil : ∀ xs : List DecisionTreeStep,
      xs.foldl (fun (_ : List (List ℕ × List ℕ)) (_ : DecisionTreeStep) => []) [] = [] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp only [Nat.zero_div, Nat.mod_zero, decide_true, Bool.or_true, ↓reduceIte, hnil,
    List.getD_nil]
  refine Prod.ext (List.ext_getElem (by simp [sampleExtractResidues, sampleExtractAtResidues])
    fun _ _ _ => by simp [sampleExtractResidues, sampleExtractAtResidues, NeZero.pos d])
    (by simp [sampleExtractResidues, sampleExtractAtResidues, NeZero.pos d])

/-- `tfheDecisionForestPhaseResidues` agrees with the exact phase of `tfheDecisionForest` whenever
the forest `Odd q` guard holds (including `q = 0`). -/
theorem tfheDecisionForestPhaseResidues_eq {numFeat numTrees n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (M P_out b_br b_ks b_pf b_out ℓ_out : ℕ) (F : DecisionForest numFeat numTrees)
    (hq : (∃ k : Fin numTrees, (F.weights k : ZMod q) ≠ 0 ∧ (F.trees k).depth ≠ 0) →
      ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → q / P_out % q ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (cts : Vector (LWECiphertext n q) numFeat) (s : Fin d → ZMod q) :
    tfheDecisionForestPhaseResidues d q M P_out
        ⟨b_br, b_ks, b_pf, b_out, ℓ_br, ℓ_ks, ℓ_pf, ℓ_out⟩
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (decisionForestResidues F)
        (List.ofFn fun f : Fin numFeat => lweCtResidues cts[f.val]) (polyResidues s) =
      ((tfheDecisionForest M P_out b_br b_ks b_pf b_out ℓ_out cbk ksk F cts).phase s).val := by
  have heq := tfheDecisionForestResidues_eq M P_out b_br b_ks b_pf b_out ℓ_out F hq cbk ksk cts
  rw [tfheDecisionForestPhaseResidues, heq]
  refine lwePhaseResidues_eq_of_zero_or_pos s _ fun hq0 => .inr ?_
  subst hq0
  rw [← heq, tfheDecisionForestResidues]
  simp

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `tfheGateEvalDecodeResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_tfheGateEvalDecodeResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {p : α → TFHEPBSParams}
    {ek : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × List (List (List ℕ × ℕ))}
    {ct₁ ct₂ : α → List ℕ × ℕ} {op : α → BootBinGate} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hek : ComputableInPolyTime ek enc (encProd encBKResidues encLWEKSKResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encLWECtResidues)
    (hop : ComputableInPolyTime op enc encBootBinGate)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheGateEvalDecodeResidues (d x) (q x) (p x) (ek x) (ct₁ x) (ct₂ x) (op x) (s x))
      enc encBool :=
  computableInPolyTime_decodeBoolResidues hq hs
    (computableInPolyTime_applyResidues hd hq (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) hek h₁ h₂ hop)

/-- `tfheRadixArithPhaseResidues` is computable in uniform polynomial time with unary `n`, `d`, and
`TFHECircuitBootParams.ellOut`. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixArithPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {n d q B : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A B_ct : α → List (List ℕ × ℕ)} {ct_cin : α → List ℕ × ℕ} {s : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hB : ComputableInPolyTime B enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hB_ct : ComputableInPolyTime B_ct enc (encList encLWECtResidues))
    (hcin : ComputableInPolyTime ct_cin enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheRadixArithPhaseResidues (n x) (d x) (q x) (B x) (p x) (cbk x) (ksk x)
        (A x) (B_ct x) (ct_cin x) (s x))
      enc encTFHERadixArithPhases := by
  have hb_br : ComputableInPolyTime (fun x => (p x).bBr) enc encNat := by realize_ppt
  have hb_ks : ComputableInPolyTime (fun x => (p x).bKs) enc encNat := by realize_ppt
  have hb_pf : ComputableInPolyTime (fun x => (p x).bPf) enc encNat := by realize_ppt
  have hb_out : ComputableInPolyTime (fun x => (p x).bOut) enc encNat := by realize_ppt
  have hℓ_br : ComputableInPolyTime (fun x => (p x).ellBr) enc encNat := by realize_ppt
  have hℓ_ks : ComputableInPolyTime (fun x => (p x).ellKs) enc encNat := by realize_ppt
  have hℓ_pf : ComputableInPolyTime (fun x => (p x).ellPf) enc encNat := by realize_ppt
  have hℓ_out : ComputableInPolyTime (fun x => (p x).ellOut) enc encUnary := by realize_ppt
  have hadd := computableInPolyTime_tfheRadixAddResidues hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hB_ct hcin
  have hsub := computableInPolyTime_tfheRadixSubResidues hn hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hB_ct
  have hlt := computableInPolyTime_tfheRadixLtResidues hn hd hq hB hb_br hb_ks hb_pf hb_out
    hℓ_br hℓ_ks hℓ_pf hℓ_out hcbk hksk hA hB_ct
  realize_ppt [tfheRadixArithPhaseResidues]

/-- `tfheArrayExecPhaseResidues` is computable in uniform polynomial time with unary `d` and
`TFHECircuitBootParams.ellOut`. -/
@[fun_prop]
theorem computableInPolyTime_tfheArrayExecPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q k : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {ops : α → List ArrayOpResidues} {arr : α → List (List ℕ × List ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hops : ComputableInPolyTime ops enc (encList encArrayOpResidues))
    (harr : ComputableInPolyTime arr enc (encList encCtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheArrayExecPhaseResidues (d x) (q x) (k x) (p x) (cbk x) (ksk x)
        (ops x) (arr x) (s x))
      enc (encList encNat) := by
  have hb_br : ComputableInPolyTime (fun x => (p x).bBr) enc encNat := by realize_ppt
  have hb_pf : ComputableInPolyTime (fun x => (p x).bPf) enc encNat := by realize_ppt
  have hb_out : ComputableInPolyTime (fun x => (p x).bOut) enc encNat := by realize_ppt
  have hℓ_br : ComputableInPolyTime (fun x => (p x).ellBr) enc encNat := by realize_ppt
  have hℓ_pf : ComputableInPolyTime (fun x => (p x).ellPf) enc encNat := by realize_ppt
  have hℓ_out : ComputableInPolyTime (fun x => (p x).ellOut) enc encUnary := by realize_ppt
  have hb_ks : ComputableInPolyTime (fun x => (p x).bKs) enc encNat := by realize_ppt
  have hℓ_ks : ComputableInPolyTime (fun x => (p x).ellKs) enc encNat := by realize_ppt
  have hexec := computableInPolyTime_tfheArrayExecResidues hd hq hk hb_br hb_pf hb_out
    hℓ_br hℓ_pf hℓ_out hb_ks hℓ_ks hcbk hksk hops harr
  realize_ppt [tfheArrayExecPhaseResidues]

/-- `tfheDFAEvalPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_tfheDFAEvalPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q q₀ : α → ℕ} {p : α → TFHEPBSParams} {step : α → List (List ℕ)}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {stream : α → List (List ℕ × ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hstep : ComputableInPolyTime step enc encDFATable)
    (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hstream : ComputableInPolyTime stream enc (encList encLWECtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheDFAEvalPhaseResidues (d x) (q x) (p x) (step x) (q₀ x) (bk x) (ksk x)
        (stream x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_lweDFAEvalResidues hd hq (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) hstep hq₀ hbk hksk hstream)

/-- `tfheMLPEvalPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_tfheMLPEvalPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q negPad posPad : α → ℕ} {p : α → TFHEPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {net : α → List QuantLayerResidues} {cts : α → List (List ℕ × ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hneg : ComputableInPolyTime negPad enc encNat) (hpos : ComputableInPolyTime posPad enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hnet : ComputableInPolyTime net enc (encList encQuantLayerResidues))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheMLPEvalPhaseResidues (d x) (q x) (negPad x) (posPad x) (p x) (bk x) (ksk x)
        (net x) (cts x) (s x))
      enc (encList encNat) := by
  have hb_g : ComputableInPolyTime (fun x => (p x).bG) enc encNat := by realize_ppt
  have hb_ks : ComputableInPolyTime (fun x => (p x).bKs) enc encNat := by realize_ppt
  have hℓ_br : ComputableInPolyTime (fun x => (p x).ellBr) enc encNat := by realize_ppt
  have hℓ_ks : ComputableInPolyTime (fun x => (p x).ellKs) enc encNat := by realize_ppt
  have hmlp := computableInPolyTime_tfheMLPResidues hd hq hneg hpos hb_g hb_ks hℓ_br hℓ_ks
    hbk hksk hnet hcts
  realize_ppt [tfheMLPEvalPhaseResidues]

/-- `tfheThresholdCmpPhaseResidues` is computable in uniform polynomial time with unary `d`. -/
@[fun_prop]
theorem computableInPolyTime_tfheThresholdCmpPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q M : α → ℕ} {p : α → TFHEPBSParams}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {thresh : α → ℤ} {ct : α → List ℕ × ℕ} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat)
    (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hthr : ComputableInPolyTime thresh enc encIntBin)
    (hct : ComputableInPolyTime ct enc encLWECtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheThresholdCmpPhaseResidues (d x) (q x) (M x) (p x) (bk x) (ksk x)
        (thresh x) (ct x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_lweThresholdCmpResidues hd hq hM (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) hbk hksk hthr hct)

/-- `tfheDecisionTreePhaseResidues` is computable in uniform polynomial time with unary `d` and
`TFHECircuitBootParams.ellOut`. -/
@[fun_prop]
theorem computableInPolyTime_tfheDecisionTreePhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q M P_out : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {steps : α → List DecisionTreeStep} {cts : α → List (List ℕ × ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hP : ComputableInPolyTime P_out enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hsteps : ComputableInPolyTime steps enc (encList encDecisionTreeStep))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheDecisionTreePhaseResidues (d x) (q x) (M x) (P_out x) (p x) (cbk x) (ksk x)
        (steps x) (cts x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_tfheDecisionTreeLWEResidues hd hq hM hP (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) hcbk hksk hsteps hcts)

/-- `tfheDecisionForestPhaseResidues` is computable in uniform polynomial time with unary `d` and
`TFHECircuitBootParams.ellOut`. -/
@[fun_prop]
theorem computableInPolyTime_tfheDecisionForestPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q M P_out : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {forest : α → DecisionForestResidues} {cts : α → List (List ℕ × ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hM : ComputableInPolyTime M enc encNat) (hP : ComputableInPolyTime P_out enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hforest : ComputableInPolyTime forest enc encDecisionForestResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheDecisionForestPhaseResidues (d x) (q x) (M x) (P_out x) (p x) (cbk x) (ksk x)
        (forest x) (cts x) (s x))
      enc encNat :=
  computableInPolyTime_lwePhaseResidues hq hs
    (computableInPolyTime_tfheDecisionForestResidues hd hq hM hP (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) hcbk hksk hforest hcts)

/-! ### 5. Concrete Active and Guard-Separation Witnesses -/

private def appPoly (a b : ℕ) : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![a, b]
private def appCBK : CircuitBootKey 1 2 17 1 1 :=
  let a := appPoly 1 2
  let b := appPoly 3 1
  { bk := ![⟨![⟨a, b⟩], ![⟨b, a⟩]⟩]
    pfksMask := ⟨![⟨![⟨a, b⟩]⟩, ⟨![⟨b, b⟩]⟩], ⟨![⟨b, a⟩]⟩⟩
    pfksBody := ⟨![⟨![⟨b, a⟩]⟩, ⟨![⟨a, a⟩]⟩], ⟨![⟨a, b⟩]⟩⟩ }
private def appKSK : LWEKeySwitchKey 2 1 17 1 := ⟨![![⟨![1], 2⟩], ![⟨![3], 4⟩]]⟩
private def appSec1 : Fin 1 → ZMod 17 := ![3]
private def appSec2 : Fin 2 → ZMod 17 := ![2, 5]
private def appCBParams : TFHECircuitBootParams := ⟨3, 3, 3, 3, 1, 1, 1, 1⟩
private def appPBSParams : TFHEPBSParams := ⟨3, 3, 1, 1⟩

-- Witness 1: Active end-to-end execution across all 8 pipelines at `d = 2, n = 1, q = 17`
-- (`q = 16` for boolean gate decoding so `8 ∣ 16`), linking each to its `*_eq` theorem.
private example :
    let gateEK : TFHEEvalKey 2 1 16 1 1 :=
      { bk := ![⟨![⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]⟩],
          ![⟨Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![1, 3]⟩]⟩]
        ksk := ⟨![![⟨![1], 2⟩], ![⟨![2], 1⟩]]⟩ }
    let g1 : LWECiphertext 1 16 := ⟨![3], 5⟩
    let g2 : LWECiphertext 1 16 := ⟨![1], 9⟩
    let gs : Fin 1 → Bool := ![true]
    let cbkR := circuitBootKeyResidues appCBK
    let kskR := lweKSKResidues appKSK
    let ctA : LWECiphertext 1 17 := ⟨![2], 5⟩
    let ctB : LWECiphertext 1 17 := ⟨![1], 3⟩
    let ctC : LWECiphertext 1 17 := ⟨![0], 1⟩
    let arr : Vector (Ciphertext 2 17) 2 := ⟨#[⟨appPoly 1 2, appPoly 3 4⟩,
      ⟨appPoly 2 1, appPoly 5 0⟩], rfl⟩
    let ops : List (ArrayOp 1 2 17) := [.write ctA ⟨appPoly 0 1, appPoly 2 3⟩]
    let dfaStep : Fin 2 → Fin 2 → Fin 2 := fun st a => if st = a then 0 else 1
    let mlpNet : QuantMLP 1 1 := .cons ⟨fun _ _ => 1, fun _ => 0, fun z => z⟩ .nil
    let t1 : ThresholdTree 1 := .node ⟨0, 1⟩ (.leaf 1) (.leaf 2)
    let F : DecisionForest 1 1 := ⟨![t1], ![2], 1⟩
    let ctsV : Vector (LWECiphertext 1 17) 1 := ⟨#[ctA], rfl⟩
    let ctsR := [lweCtResidues ctA]
    tfheGateEvalDecodeResidues 2 16 ⟨2, 2, 1, 1⟩ (evalKeyResidues gateEK)
        (lweCtResidues g1) (lweCtResidues g2) .and (polyResidues (binarySecret 16 gs)) =
      decodeBool 16 gs (BootBinGate.and.apply 2 2 gateEK g1 g2) ∧
    tfheRadixArithPhaseResidues 1 2 17 2 appCBParams cbkR kskR [lweCtResidues ctA]
        [lweCtResidues ctB] (lweCtResidues ctC) (polyResidues appSec1) =
      (let addR := tfheRadixAdd 2 3 3 3 3 1 appCBK appKSK ![ctA] ![ctB] ctC
       let subR := tfheRadixSub 2 3 3 3 3 1 appCBK appKSK ![ctA] ![ctB]
       let ltR := tfheRadixLt 2 3 3 3 3 1 appCBK appKSK ![ctA] ![ctB]
       ⟨[(((addR.1 0).phase appSec1).val)], (addR.2.phase appSec1).val,
         [(((subR.1 0).phase appSec1).val)], (subR.2.phase appSec1).val,
         (ltR.phase appSec1).val⟩) ∧
    tfheArrayExecPhaseResidues 2 17 1 appCBParams cbkR kskR (ops.map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr[j.val]) (polyResidues appSec2) =
      (List.ofFn fun j : Fin 2 =>
        ((sampleExtract (tfheArrayExec 1 3 3 3 1 3 appCBK appKSK ops arr)[j.val]).phase
          appSec2).val) ∧
    tfheDFAEvalPhaseResidues 2 17 appPBSParams
        (List.ofFn fun st => List.ofFn fun a => (dfaStep st a).val) 0 cbkR.1 kskR
        [lweCtResidues ctA] (polyResidues appSec1) =
      ((lweDFAEval 3 3 dfaStep 0 appCBK.bk appKSK ![ctA]).phase appSec1).val ∧
    tfheMLPEvalPhaseResidues 2 17 1 1 appPBSParams cbkR.1 kskR
        (quantMLPResidues 1 1 mlpNet) ctsR (polyResidues appSec1) =
      [(((tfheMLP 1 1 3 3 appCBK.bk appKSK mlpNet ctsV)[0]).phase appSec1).val] ∧
    tfheThresholdCmpPhaseResidues 2 17 4 appPBSParams cbkR.1 kskR 1 (lweCtResidues ctA)
        (polyResidues appSec1) =
      ((lweThresholdCmp 4 3 3 appCBK.bk appKSK 1 ctA).phase appSec1).val ∧
    tfheDecisionTreePhaseResidues 2 17 4 4 appCBParams cbkR kskR (thresholdTreeSteps t1)
        ctsR (polyResidues appSec2) =
      ((tfheDecisionTreeLWE 4 4 3 3 3 3 1 appCBK appKSK t1 ctsV).phase appSec2).val ∧
    tfheDecisionForestPhaseResidues 2 17 4 4 appCBParams cbkR kskR (decisionForestResidues F)
        ctsR (polyResidues appSec2) =
      ((tfheDecisionForest 4 4 3 3 3 3 1 appCBK appKSK F ctsV).phase appSec2).val := by
  intro gateEK g1 g2 gs cbkR kskR ctA ctB ctC arr ops dfaStep mlpNet t1 F ctsV ctsR
  have hctsR : ctsR = List.ofFn fun f : Fin 1 => lweCtResidues ctsV[f.val] := by
    simp [ctsR, ctsV]
  have hrad := tfheRadixArithPhaseResidues_eq (k := 1) (q := 17) 2 3 3 3 3 1
    (fun h => absurd h (by decide)) (fun _ _ _ _ _ _ _ _ => by decide)
    appCBK appKSK ![ctA] ![ctB] ctC appSec1
  have hmlp := tfheMLPEvalPhaseResidues_eq (q := 17) 1 1 3 3 appCBK.bk appKSK
    mlpNet (fun _ _ _ => by decide) ctsV appSec1
  have hdt := tfheDecisionTreePhaseResidues_eq (q := 17) 4 4 3 3 3 3 1 t1
    (fun _ _ _ _ _ _ => by decide) appCBK appKSK ctsV appSec2
  have hfor := tfheDecisionForestPhaseResidues_eq (q := 17) 4 4 3 3 3 3 1 F
    (fun _ _ _ _ _ _ => by decide) appCBK appKSK ctsV appSec2
  exact ⟨tfheGateEvalDecodeResidues_eq 2 2 gateEK g1 g2 .and gs,
    by simpa [List.ofFn_succ, List.ofFn_zero, appCBParams] using hrad,
    tfheArrayExecPhaseResidues_eq 1 3 3 3 1 3 appCBK appKSK ops (by decide)
      (fun _ _ _ _ _ _ => by decide) arr appSec2,
    tfheDFAEvalPhaseResidues_eq 3 3 dfaStep 0 appCBK.bk appKSK ![ctA] appSec1,
    by simpa [hctsR, List.ofFn_succ, List.ofFn_zero, appPBSParams, cbkR, kskR,
      circuitBootKeyResidues] using hmlp,
    tfheThresholdCmpPhaseResidues_eq 4 3 3 appCBK.bk appKSK 1 ctA appSec1,
    by simpa [hctsR, appCBParams] using hdt,
    by simpa [hctsR, appCBParams] using hfor⟩

-- Witness 2: Pinned outputs across all 8 active pipelines via `decide +kernel`, `q = 0` boundary
-- agreements (including `n = 0`), and `q = 0` separations for `tfheRadixArithPhaseResidues_eq`
-- (`k = 0, n = 1`), `tfheArrayExecPhaseResidues_eq` (`ops = []`), and
-- `tfheMLPEvalPhaseResidues_eq` (`net = .nil, m_out = 1, n = 1`).
private example :
    let gateEK : TFHEEvalKey 2 1 16 1 1 :=
      { bk := ![⟨![⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]⟩],
          ![⟨Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![1, 3]⟩]⟩]
        ksk := ⟨![![⟨![1], 2⟩], ![⟨![2], 1⟩]]⟩ }
    let cbkR := circuitBootKeyResidues appCBK
    let kskR := lweKSKResidues appKSK
    let ctA : LWECiphertext 1 17 := ⟨![2], 5⟩
    let ctB : LWECiphertext 1 17 := ⟨![1], 3⟩
    let ctC : LWECiphertext 1 17 := ⟨![0], 1⟩
    let arr : Vector (Ciphertext 2 17) 2 := ⟨#[⟨appPoly 1 2, appPoly 3 4⟩,
      ⟨appPoly 2 1, appPoly 5 0⟩], rfl⟩
    let ops : List (ArrayOp 1 2 17) := [.write ctA ⟨appPoly 0 1, appPoly 2 3⟩]
    let dfaStep : Fin 2 → Fin 2 → Fin 2 := fun st a => if st = a then 0 else 1
    let mlpNet : QuantMLP 1 1 := .cons ⟨fun _ _ => 1, fun _ => 0, fun z => z⟩ .nil
    let t1 : ThresholdTree 1 := .node ⟨0, 1⟩ (.leaf 1) (.leaf 2)
    let F : DecisionForest 1 1 := ⟨![t1], ![2], 1⟩
    let ctsR := [lweCtResidues ctA]
    let cbk0 : CircuitBootKey 1 1 0 0 0 :=
      { bk := ![⟨Fin.elim0, Fin.elim0⟩]
        pfksMask := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ }
        pfksBody := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ } }
    let ksk0 : LWEKeySwitchKey 1 1 0 0 := ⟨![Fin.elim0]⟩
    let cbk00 : CircuitBootKey 0 1 0 0 0 :=
      { bk := Fin.elim0
        pfksMask := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ }
        pfksBody := { maskKeys := ![⟨Fin.elim0⟩], bodyKey := ⟨Fin.elim0⟩ } }
    let ksk00 : LWEKeySwitchKey 1 0 0 0 := ⟨![Fin.elim0]⟩
    let ct0 : Vector (LWECiphertext 1 0) 1 := ⟨#[⟨![1], 0⟩], rfl⟩
    let ct00 : Vector (LWECiphertext 0 0) 1 := ⟨#[⟨Fin.elim0, 1⟩], rfl⟩
    let arr0 : Vector (Ciphertext 1 0) 1 :=
      ⟨#[⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩], rfl⟩
    let s0 : Fin 1 → ZMod 0 := ![2]
    let s00 : Fin 0 → ZMod 0 := Fin.elim0
    let dfa0 : Fin 1 → Fin 1 → Fin 1 := fun _ _ => 0
    let mlp0 : QuantMLP 1 1 := .cons ⟨fun _ _ => 1, fun _ => 0, fun z => z⟩ .nil
    let t0 : ThresholdTree 1 := .node ⟨0, 0⟩ (.leaf 0) (.leaf 1)
    let F0 : DecisionForest 1 1 := ⟨![t0], ![1], 0⟩
    tfheGateEvalDecodeResidues 2 16 ⟨2, 2, 1, 1⟩ (evalKeyResidues gateEK)
        ([3], 5) ([1], 9) .and (polyResidues (binarySecret 16 (![true] : Fin 1 → Bool))) = false ∧
    tfheRadixArithPhaseResidues 1 2 17 2 appCBParams cbkR kskR ctsR [lweCtResidues ctB]
        (lweCtResidues ctC) (polyResidues appSec1) = ⟨[10], 8, [0], 4, 0⟩ ∧
    tfheArrayExecPhaseResidues 2 17 1 appCBParams cbkR kskR (ops.map arrayOpResidues)
        (List.ofFn fun j : Fin 2 => ctResidues arr[j.val]) (polyResidues appSec2) = [7, 11] ∧
    tfheDFAEvalPhaseResidues 2 17 appPBSParams
        (List.ofFn fun st => List.ofFn fun a => (dfaStep st a).val) 0 cbkR.1 kskR
        ctsR (polyResidues appSec1) = 2 ∧
    tfheMLPEvalPhaseResidues 2 17 1 1 appPBSParams cbkR.1 kskR
        (quantMLPResidues 1 1 mlpNet) ctsR (polyResidues appSec1) = [2] ∧
    tfheThresholdCmpPhaseResidues 2 17 4 appPBSParams cbkR.1 kskR 1 (lweCtResidues ctA)
        (polyResidues appSec1) = 4 ∧
    tfheDecisionTreePhaseResidues 2 17 4 4 appCBParams cbkR kskR (thresholdTreeSteps t1)
        ctsR (polyResidues appSec2) = 14 ∧
    tfheDecisionForestPhaseResidues 2 17 4 4 appCBParams cbkR kskR (decisionForestResidues F)
        ctsR (polyResidues appSec2) = 15 ∧
    tfheRadixArithPhaseResidues 0 1 0 1 ⟨1, 1, 1, 1, 0, 0, 0, 0⟩ (circuitBootKeyResidues cbk00)
        (lweKSKResidues ksk00) [] [] (lweCtResidues ct00[0]) (polyResidues s00) =
      ⟨[], (ct00[0].phase s00).val, [], ((lweConst 2 0 1).phase s00).val,
        ((tfheRadixLt 1 1 1 1 1 0 cbk00 ksk00 (Fin.elim0 : Fin 0 → _) Fin.elim0).phase s00).val⟩ ∧
    tfheRadixArithPhaseResidues 1 1 0 1 ⟨1, 1, 1, 1, 0, 0, 0, 0⟩ (circuitBootKeyResidues cbk0)
        (lweKSKResidues ksk0) [lweCtResidues ct0[0]] [lweCtResidues ct0[0]]
        (lweCtResidues ct0[0]) (polyResidues s0) =
      (let aR := tfheRadixAdd 1 1 1 1 1 0 cbk0 ksk0 ![ct0[0]] ![ct0[0]] ct0[0]
       let sR := tfheRadixSub 1 1 1 1 1 0 cbk0 ksk0 ![ct0[0]] ![ct0[0]]
       let lR := tfheRadixLt 1 1 1 1 1 0 cbk0 ksk0 ![ct0[0]] ![ct0[0]]
       ⟨[((aR.1 0).phase s0).val], (aR.2.phase s0).val,
         [((sR.1 0).phase s0).val], (sR.2.phase s0).val, (lR.phase s0).val⟩) ∧
    tfheDFAEvalPhaseResidues 1 0 ⟨1, 1, 0, 0⟩ [[0]] 0 (bkResidues cbk0.bk) (lweKSKResidues ksk0)
        [lweCtResidues ct0[0]] (polyResidues s0) =
      ((lweDFAEval 1 1 dfa0 0 cbk0.bk ksk0 ![ct0[0]]).phase s0).val ∧
    tfheMLPEvalPhaseResidues 1 0 1 1 ⟨1, 1, 0, 0⟩ (bkResidues cbk00.bk) (lweKSKResidues ksk00)
        (quantMLPResidues 1 1 (.nil : QuantMLP 1 1)) [lweCtResidues ct00[0]] (polyResidues s00) =
      [(((tfheMLP 1 1 1 1 cbk00.bk ksk00 (.nil : QuantMLP 1 1) ct00)[0]).phase s00).val] ∧
    tfheMLPEvalPhaseResidues 1 0 1 1 ⟨1, 1, 0, 0⟩ (bkResidues cbk0.bk) (lweKSKResidues ksk0)
        (quantMLPResidues 1 1 mlp0) [lweCtResidues ct0[0]] (polyResidues s0) =
      [(((tfheMLP 1 1 1 1 cbk0.bk ksk0 mlp0 ct0)[0]).phase s0).val] ∧
    tfheThresholdCmpPhaseResidues 1 0 1 ⟨1, 1, 0, 0⟩ (bkResidues cbk0.bk) (lweKSKResidues ksk0)
        0 (lweCtResidues ct0[0]) (polyResidues s0) =
      ((lweThresholdCmp 1 1 1 cbk0.bk ksk0 0 ct0[0]).phase s0).val ∧
    tfheDecisionTreePhaseResidues 1 0 1 1 ⟨1, 1, 1, 1, 0, 0, 0, 0⟩ (circuitBootKeyResidues cbk0)
        (lweKSKResidues ksk0) (thresholdTreeSteps t0) [lweCtResidues ct0[0]] (polyResidues s0) =
      ((tfheDecisionTreeLWE 1 1 1 1 1 1 0 cbk0 ksk0 t0 ct0).phase s0).val ∧
    tfheDecisionForestPhaseResidues 1 0 1 1 ⟨1, 1, 1, 1, 0, 0, 0, 0⟩ (circuitBootKeyResidues cbk0)
        (lweKSKResidues ksk0) (decisionForestResidues F0) [lweCtResidues ct0[0]] (polyResidues s0) =
      ((tfheDecisionForest 1 1 1 1 1 1 0 cbk0 ksk0 F0 ct0).phase s0).val ∧
    tfheRadixArithPhaseResidues 1 1 0 1 ⟨1, 1, 1, 1, 0, 0, 0, 0⟩ (circuitBootKeyResidues cbk0)
        (lweKSKResidues ksk0) [] [] ([1], 0) [2] ≠
      ⟨[], ((tfheRadixAdd 1 1 1 1 1 0 cbk0 ksk0 (Fin.elim0 : Fin 0 → _) Fin.elim0 ct0[0]).2.phase
          s0).val,
        [], ((tfheRadixSub 1 1 1 1 1 0 cbk0 ksk0 (Fin.elim0 : Fin 0 → _) Fin.elim0).2.phase
          s0).val,
        ((tfheRadixLt 1 1 1 1 1 0 cbk0 ksk0 (Fin.elim0 : Fin 0 → _) Fin.elim0).phase s0).val⟩ ∧
    tfheArrayExecPhaseResidues 1 0 0 ⟨1, 1, 1, 1, 0, 0, 0, 0⟩ (circuitBootKeyResidues cbk0)
        (lweKSKResidues ksk0) [] (List.ofFn fun j : Fin 1 => ctResidues arr0[j.val]) [2] ≠
      (List.ofFn fun j : Fin 1 =>
        ((sampleExtract (tfheArrayExec 0 1 1 1 0 1 cbk0 ksk0 [] arr0)[j.val]).phase s0).val) ∧
    tfheMLPEvalPhaseResidues 1 0 1 1 ⟨1, 1, 0, 0⟩ (bkResidues cbk0.bk) (lweKSKResidues ksk0)
        (quantMLPResidues 1 1 (.nil : QuantMLP 1 1)) [([1], 0)] [2] ≠
      List.ofFn fun i : Fin 1 =>
        (((tfheMLP 1 1 1 1 cbk0.bk ksk0 (.nil : QuantMLP 1 1) ct0)[i.val]).phase s0).val := by
  intro gateEK cbkR kskR ctA ctB ctC arr ops dfaStep mlpNet t1 F ctsR cbk0 ksk0 cbk00 ksk00
    ct0 ct00 arr0 s0 s00 dfa0 mlp0 t0 F0
  have hr0 := tfheRadixArithPhaseResidues_eq (k := 1) (q := 0) 1 1 1 1 1 0
    (fun h => absurd h (by decide)) (fun _ h => absurd rfl h)
    cbk0 ksk0 ![ct0[0]] ![ct0[0]] ct0[0] s0
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    tfheRadixArithPhaseResidues_eq (k := 0) (q := 0) 1 1 1 1 1 0
      (fun _ h => absurd rfl h) (fun h => absurd rfl h) cbk00 ksk00 Fin.elim0 Fin.elim0 ct00[0]
      s00,
    by simpa [List.ofFn_succ, List.ofFn_zero] using hr0,
    tfheDFAEvalPhaseResidues_eq 1 1 dfa0 0 cbk0.bk ksk0 ![ct0[0]] s0,
    by simpa [List.ofFn_succ, List.ofFn_zero] using
      tfheMLPEvalPhaseResidues_eq 1 1 1 1 cbk00.bk ksk00
        (.nil : QuantMLP 1 1) (fun _ _ h => absurd rfl h) ct00 s00,
    by simpa [List.ofFn_succ, List.ofFn_zero] using
      tfheMLPEvalPhaseResidues_eq 1 1 1 1 cbk0.bk ksk0 mlp0 (fun h => absurd h (by decide)) ct0 s0,
    tfheThresholdCmpPhaseResidues_eq 1 1 1 cbk0.bk ksk0 0 ct0[0] s0,
    tfheDecisionTreePhaseResidues_eq 1 1 1 1 1 1 0 t0 (fun _ h => absurd rfl h) cbk0 ksk0 ct0 s0,
    tfheDecisionForestPhaseResidues_eq 1 1 1 1 1 1 0 F0 (fun _ h => absurd rfl h) cbk0 ksk0 ct0
      s0,
    by decide +kernel,
    by
      simp only [tfheArrayExecPhaseResidues, tfheArrayExecResidues, tfheArrayExec,
        lwePhaseResidues, sampleExtractResidues, sampleExtractAtResidues, sampleExtract_mask,
        sampleExtract_body, LWECiphertext.phase, dotProduct, ctResidues, polyResidues, arr0, s0,
        Fin.val_eq_zero, List.ofFn_succ, List.ofFn_zero, Nat.pow_zero, ne_eq]
      decide,
    by decide +kernel⟩

end Cslib.Crypto.RLWE.TFHE
