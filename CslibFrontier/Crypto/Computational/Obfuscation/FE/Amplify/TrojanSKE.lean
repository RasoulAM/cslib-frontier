/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.CompactFE
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Circuit.Boolean.Comparison.PolyTime
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.UniformRelabel

/-!
# De Morgan Trojan circuits and `TrojanSKE`

Formalizes the De Morgan Trojan-branch circuit (`trojanCircuit`, reusing
`Cslib.Circuits.Boolean.muxCircuit`) and symmetric-key Trojan encryption interface (`TrojanSKE`,
`prgTrojanSKE`, `otpTrojanSKE`) used by the `ABSV15` / `JKMS20` parallel `CompactSKFE` combiner
(`Combiner.lean`).

Given any multi-output De Morgan circuit `f : MultiBoolCircuit` and decryption circuit
`d : Circuit signature keyLen f.numOutputs`, `trojanCircuit f d` computes
`F[f, d](s, K, b) := if b then d(K) else f(s)` with exact gate count
`f.circuit.size + d.size + (3 * f.numOutputs + 1)` and uniform polynomial-time circuit
construction. `prgTrojanSKE` builds a `TrojanSKE` from any De Morgan PRG circuit family plus a
bitwise `xorConstLayer` of size at most `outLen`, and `otpTrojanSKE` specializes it to a
zero-gate cyclic pad with exact 0-error 1-time IND security (`otpTrojanSKE_ind_zero`).

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.Amplify.trojanCircuit`: De Morgan Trojan-branch circuit built on
  `Cslib.Circuits.Boolean.muxCircuit`.
* `Cslib.Crypto.Obfuscation.FE.Amplify.TrojanSKE`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.TrojanSKE.IsPPT`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.TrojanSKE.Correct`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.TrojanSKE.HasCompactParams`: Trojan SKE interface.
* `Cslib.Crypto.Obfuscation.FE.Amplify.xorConstLayer`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.prgTrojanSKE`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.otpTrojanSKE`: bitwise XOR decryption layer and concrete
  PRG / OTP realizations.

## Main results

* `Cslib.Crypto.Obfuscation.FE.Amplify.trojanCircuit_size`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.trojanCircuit_evalList_false`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.trojanCircuit_evalList_true`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.computableInPolyTime_trojanCircuit`: exact Trojan circuit
  size, semantics, and polynomial-time construction.
* `Cslib.Crypto.Obfuscation.FE.Amplify.prgTrojanSKE_isPPT`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.prgTrojanSKE_correct`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.prgTrojanSKE_hasCompactParams`: efficiency, unconditional
  correctness, and linear-size compactness of `prgTrojanSKE`.
* `Cslib.Crypto.Obfuscation.FE.Amplify.otpTrojanSKE_isPPT`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.otpTrojanSKE_correct`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.otpTrojanSKE_hasCompactParams`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.otpTrojanSKE_ind_zero`: exact 0-error 1-time IND security
  for `otpTrojanSKE`.

## References

* P. Ananth, Z. Brakerski, G. Segev, V. Vaikuntanathan, *From Selective to Adaptive Security in
  Functional Encryption*, CRYPTO 2015 (ePrint 2015/794).
* A. Jain, A. Korb, N. Manohar, A. Sahai, *Amplifying the Security of Functional Encryption,
  Unconditionally*, CRYPTO 2020 (ePrint 2020/951).
* F. Kitagawa, R. Nishimaki, *Functional Encryption with Secure Key Leasing*, Section 5
  (arXiv:2209.13081).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.Amplify

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Crypto Cslib.Crypto.Obfuscation.FE Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### De Morgan Trojan circuits (built on `muxCircuit`) -/

/-- **De Morgan Trojan circuit** `F[f, d](s, K, b) := if b then d(K) else f(s)` with input layout
`s (length f.numInputs) ++ K (length keyLen) ++ [b]` and output arity `f.numOutputs`. -/
@[expose] def trojanCircuit (f : MultiBoolCircuit) {keyLen : ℕ}
    (d : Circuit signature keyLen f.numOutputs) : MultiBoolCircuit where
  numInputs := f.numInputs + keyLen + 1
  numOutputs := f.numOutputs
  circuit :=
    let sel := Circuit.wiring signature fun _ : Fin 1 =>
      (⟨f.numInputs + keyLen, by omega⟩ : Fin (f.numInputs + keyLen + 1))
    let dLift := d.comp (Circuit.wiring signature fun i : Fin keyLen =>
      ⟨f.numInputs + i.val, by omega⟩)
    let fLift := f.circuit.comp (Circuit.wiring signature fun i : Fin f.numInputs =>
      ⟨i.val, by omega⟩)
    (muxCircuit f.numOutputs).comp (sel.append (dLift.append fLift))

/-- Input arity of `trojanCircuit f d`. -/
@[simp, scoped grind =]
theorem trojanCircuit_numInputs (f : MultiBoolCircuit) {keyLen : ℕ}
    (d : Circuit signature keyLen f.numOutputs) :
    (trojanCircuit f d).numInputs = f.numInputs + keyLen + 1 := rfl

/-- Output arity of `trojanCircuit f d`. -/
@[simp, scoped grind =]
theorem trojanCircuit_numOutputs (f : MultiBoolCircuit) {keyLen : ℕ}
    (d : Circuit signature keyLen f.numOutputs) :
    (trojanCircuit f d).numOutputs = f.numOutputs := rfl

/-- Exact gate count of `trojanCircuit f d`: `f.circuit.size + d.size + (3 * f.numOutputs + 1)`. -/
@[simp, scoped grind =]
theorem trojanCircuit_size (f : MultiBoolCircuit) {keyLen : ℕ}
    (d : Circuit signature keyLen f.numOutputs) :
    (trojanCircuit f d).circuit.size = f.circuit.size + d.size + (3 * f.numOutputs + 1) := by
  simp only [trojanCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    size_muxCircuit]
  omega

private theorem ofList_trojan_input {n k : ℕ} {s K : List Bool} {b : Bool}
    (hs : s.length = n) (hK : K.length = k) :
    (∀ i : Fin n, ofList (n + k + 1) (s ++ K ++ [b]) ⟨i.val, by omega⟩ = ofList n s i) ∧
    (∀ i : Fin k, ofList (n + k + 1) (s ++ K ++ [b]) ⟨n + i.val, by omega⟩ = ofList k K i) ∧
    ofList (n + k + 1) (s ++ K ++ [b]) ⟨n + k, by omega⟩ = b := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · simp only [ofList, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left (show i.val < s.length by omega)]
  · simp only [ofList, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (show s.length ≤ n + i.val by omega), hs, Nat.add_sub_cancel_left,
      List.getElem?_append_left (show i.val < K.length by omega)]
  · simp only [ofList, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (show (s ++ K).length ≤ n + k by simp [hs, hK]),
      List.length_append, hs, hK, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem eval_trojanCircuit_at (f : MultiBoolCircuit) {keyLen : ℕ}
    (d : Circuit signature keyLen f.numOutputs) (x : BitString (f.numInputs + keyLen + 1)) :
    (trojanCircuit f d).circuit.eval interpretation x =
      if x ⟨f.numInputs + keyLen, by omega⟩ then
        d.eval interpretation (fun i : Fin keyLen => x ⟨f.numInputs + i.val, by omega⟩)
      else
        f.circuit.eval interpretation (fun i : Fin f.numInputs => x ⟨i.val, by omega⟩) := by
  simpa only [trojanCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    Function.comp_def] using
    eval_muxCircuit (x ⟨f.numInputs + keyLen, by omega⟩)
      (d.eval interpretation fun i : Fin keyLen => x ⟨f.numInputs + i.val, by omega⟩)
      (f.circuit.eval interpretation fun i : Fin f.numInputs => x ⟨i.val, by omega⟩)

/-- On `b = false`, `trojanCircuit f d` evaluates `f` on the first `f.numInputs` bits. -/
theorem trojanCircuit_evalList_false (f : MultiBoolCircuit) {keyLen : ℕ}
    (d : Circuit signature keyLen f.numOutputs) {s K : List Bool}
    (hs : s.length = f.numInputs) (hK : K.length = keyLen) :
    (trojanCircuit f d).evalList (s ++ K ++ [false]) = f.evalList s := by
  obtain ⟨h1, -, h3⟩ := ofList_trojan_input (b := false) hs hK
  refine (congrArg List.ofFn (eval_trojanCircuit_at f d
    (ofList (f.numInputs + keyLen + 1) (s ++ K ++ [false])))).trans ?_
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun v => List.ofFn (f.circuit.eval interpretation v)) (funext h1)

/-- On `b = true`, `trojanCircuit f d` evaluates the Trojan decryption circuit `d` on `K`. -/
theorem trojanCircuit_evalList_true (f : MultiBoolCircuit) {keyLen : ℕ}
    (d : Circuit signature keyLen f.numOutputs) {s K : List Bool}
    (hs : s.length = f.numInputs) (hK : K.length = keyLen) :
    (trojanCircuit f d).evalList (s ++ K ++ [true]) =
      List.ofFn (d.eval interpretation (ofList keyLen K)) := by
  obtain ⟨-, h2, h3⟩ := ofList_trojan_input (b := true) hs hK
  refine (congrArg List.ofFn (eval_trojanCircuit_at f d
    (ofList (f.numInputs + keyLen + 1) (s ++ K ++ [true])))).trans ?_
  simp only [h3, ↓reduceIte]
  exact congrArg (fun v => List.ofFn (d.eval interpretation v)) (funext h2)

/-- Building `trojanCircuit (f a) (d a)` is deterministic polynomial time in `f`, `keyLen`, and
`(d a).code`. -/
theorem computableInPolyTime_trojanCircuit {α : Type} {enc : α ↪ List Bool}
    {f : α → MultiBoolCircuit} {keyLen : α → ℕ}
    {d : (a : α) → Circuit signature (keyLen a) (f a).numOutputs}
    (hf : ComputableInPolyTime f enc encMultiBoolCircuit)
    (hk : ComputableInPolyTime keyLen enc encUnary)
    (hd : ComputableInPolyTime (fun a => (d a).code) enc encCode) :
    ComputableInPolyTime (fun a => trojanCircuit (f a) (d a)) enc encMultiBoolCircuit := by
  have hfPair : ComputableInPolyTime
      (fun a => ((f a).numOutputs, encCircuit (f a).numOutputs ⟨(f a).numInputs, (f a).circuit⟩))
      enc (encProd encUnary encBits) :=
    ComputableInPolyTime.of_enc_eq hf fun _ => rfl
  have hm : ComputableInPolyTime (fun a => (f a).numOutputs) enc encUnary := hfPair.fst'
  have hfc : ComputableInPolyTime (fun a => ((f a).numInputs, (f a).circuit.code))
      enc (encProd encUnary encCode) :=
    ComputableInPolyTime.of_enc_eq hfPair.snd' fun _ => rfl
  have hnF : ComputableInPolyTime (fun a => (f a).numInputs) enc encUnary := hfc.fst'
  have hfCode : ComputableInPolyTime (fun a => (f a).circuit.code) enc encCode := hfc.snd'
  have hTotU : ComputableInPolyTime (fun a => (f a).numInputs + keyLen a + 1) enc encUnary := by
    polytime
  have hTotB : ComputableInPolyTime (fun a => (f a).numInputs + keyLen a + 1) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hTotU
  have hfWire : ComputableInPolyTime
      (fun a => (Circuit.wiring signature fun i : Fin (f a).numInputs =>
        (⟨i.val, by omega⟩ : Fin ((f a).numInputs + keyLen a + 1))).code) enc encCode :=
    Circuit.computableInPolyTime_code_wiring hnF
      (Circuit.computableInPolyTime_withFinUnary_val_binary (enc := enc)
        (k := fun a => (f a).numInputs) ComputableInPolyTime.id')
  have hdWire : ComputableInPolyTime
      (fun a => (Circuit.wiring signature fun i : Fin (keyLen a) =>
        (⟨(f a).numInputs + i.val, by omega⟩ : Fin ((f a).numInputs + keyLen a + 1))).code)
      enc encCode := by
    refine Circuit.computableInPolyTime_code_wiring hk ?_
    have h1 := (ComputableInPolyTime.unary_to_binary.comp hnF).comp
      (Circuit.computableInPolyTime_withFinUnary_fst (enc := enc) (k := keyLen)
        ComputableInPolyTime.id')
    have h2 := Circuit.computableInPolyTime_withFinUnary_val_binary
      (enc := enc) (k := keyLen) ComputableInPolyTime.id'
    polytime
  have hSel : ComputableInPolyTime
      (fun a => (Circuit.wiring signature fun _ : Fin 1 =>
        (⟨(f a).numInputs + keyLen a, by omega⟩ : Fin ((f a).numInputs + keyLen a + 1))).code)
      enc encCode := by
    refine Circuit.computableInPolyTime_code_wiring (ComputableInPolyTime.const 1) ?_
    have hfst := Circuit.computableInPolyTime_withFinUnary_fst (enc := enc) (k := fun _ => 1)
      ComputableInPolyTime.id'
    have _ := (ComputableInPolyTime.unary_to_binary.comp hnF).comp hfst
    have _ := (ComputableInPolyTime.unary_to_binary.comp hk).comp hfst
    polytime
  have hCode : ComputableInPolyTime (fun a => (trojanCircuit (f a) (d a)).circuit.code)
      enc encCode :=
    Circuit.computableInPolyTime_code_comp hTotB (computableInPolyTime_muxCircuit.comp hm)
      (Circuit.computableInPolyTime_code_append hTotB hSel
        (Circuit.computableInPolyTime_code_append hTotB
          (Circuit.computableInPolyTime_code_comp hTotB hd hdWire)
          (Circuit.computableInPolyTime_code_comp hTotB hfCode hfWire)))
  have hInner : ComputableInPolyTime
      (fun a => encCircuit (f a).numOutputs
        ⟨(trojanCircuit (f a) (d a)).numInputs, (trojanCircuit (f a) (d a)).circuit⟩)
      enc encBits :=
    ComputableInPolyTime.of_enc_eq (hTotU.prod hCode) fun _ => rfl
  exact ComputableInPolyTime.of_enc_eq (hm.prod hInner) fun _ => rfl

/-! ### `TrojanSKE` interface, `prgTrojanSKE`, and `otpTrojanSKE` -/

/-- **Trojan symmetric-key encryption (`TrojanSKE`)** with explicit De Morgan decryption circuit
`decCircuit κ sct outLen : Circuit signature (keyLen κ) outLen`, matching the `ABSV15` / `JKMS20`
Trojan-branch primitive. -/
structure TrojanSKE where
  /-- Key length `keyLen κ` in bits. -/
  keyLen : ℕ → ℕ
  /-- Probabilistic key generator `KeyGen(1^κ)`. -/
  keyGen : (κ : ℕ) → ProbComp (List Bool)
  /-- Probabilistic encryption `Enc(1^κ, K, msg)`. -/
  enc : (κ : ℕ) → (key msg : List Bool) → ProbComp (List Bool)
  /-- Deterministic De Morgan decryption circuit `Dec(·, sct)` mapping a `keyLen κ`-bit key to
  `outLen` output bits. -/
  decCircuit : (κ : ℕ) → (sct : List Bool) → (outLen : ℕ) → Circuit signature (keyLen κ) outLen
  /-- Gate-count bound for `decCircuit κ sct outLen`. -/
  decSizeBound : (κ outLen : ℕ) → ℕ

namespace TrojanSKE

/-- Uniform strict-PPT efficiency of `TrojanSKE`. -/
structure IsPPT (S : TrojanSKE) : Prop where
  /-- `keyLen` is computable in unary polynomial time. -/
  keyLen_poly : ComputableInPolyTime S.keyLen encUnary encUnary
  /-- `keyGen` is uniform strict PPT. -/
  keyGen_ppt : IsPPTOn encUnary encBits S.keyGen
  /-- `enc` is uniform strict PPT. -/
  enc_ppt : IsPPTOn (encProd (encProd encUnary encBits) encBits) encBits
    (fun p => S.enc p.1.1 p.1.2 p.2)
  /-- Emitting the raw code of `decCircuit κ sct outLen` is deterministic polynomial time. -/
  decCircuit_code_poly : ComputableInPolyTime
    (fun p : (ℕ × List Bool) × ℕ => (S.decCircuit p.1.1 p.1.2 p.2).code)
    (encProd (encProd encUnary encBits) encUnary) encCode
  /-- `decSizeBound` is computable in unary polynomial time. -/
  decSizeBound_poly : ComputableInPolyTime
    (fun p : ℕ × ℕ => S.decSizeBound p.1 p.2) (encProd encUnary encUnary) encUnary

/-- Functional correctness and size soundness of `TrojanSKE`. -/
structure Correct (S : TrojanSKE) : Prop where
  /-- Supported keys have exact length `S.keyLen κ`. -/
  keyLen_spec : ∀ κ, ∀ key ∈ (ProbComp.eval (S.keyGen κ)).support, key.length = S.keyLen κ
  /-- `decCircuit` obeys `decSizeBound`. -/
  decSize_le : ∀ κ sct outLen, (S.decCircuit κ sct outLen).size ≤ S.decSizeBound κ outLen
  /-- `decSizeBound` is monotone in `outLen`. -/
  decSize_mono : ∀ κ {m₁ m₂}, m₁ ≤ m₂ → S.decSizeBound κ m₁ ≤ S.decSizeBound κ m₂
  /-- Decrypting any supported ciphertext `sct ← S.enc κ key msg` recovers `msg` exactly. -/
  dec_enc : ∀ κ, ∀ key ∈ (ProbComp.eval (S.keyGen κ)).support, ∀ msg : List Bool,
    ∀ sct ∈ (ProbComp.eval (S.enc κ key msg)).support,
      List.ofFn ((S.decCircuit κ sct msg.length).eval interpretation
        (ofList (S.keyLen κ) key)) = msg

/-- Polynomial key length and linear-in-output decryption-circuit size for compactness. -/
structure HasCompactParams (S : TrojanSKE) : Prop where
  /-- Key length is polynomially bounded in `κ`. -/
  keyLen_poly : PolynomiallyBounded S.keyLen
  /-- Decryption circuit size grows at most linearly in `outLen + 1`. -/
  decSize_linear : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ κ outLen, S.decSizeBound κ outLen ≤ p κ * (outLen + 1)

end TrojanSKE

/-- Bitwise XOR-with-constant De Morgan circuit layer `x ↦ (ct.getD j false) ^^ x j`, using at
most `m` NOT gates. -/
@[expose] def xorConstLayer (m : ℕ) (ct : List Bool) : Circuit signature m m :=
  Circuit.pi fun j : Fin m =>
    if ct.getD j.val false then Circuit.oneGate Op.not (fun _ => j)
    else Circuit.wiring signature (fun _ => j)

/-- `xorConstLayer m ct` uses at most `m` gates. -/
theorem size_xorConstLayer_le (m : ℕ) (ct : List Bool) : (xorConstLayer m ct).size ≤ m := by
  rw [xorConstLayer, Circuit.size_pi]
  have h1 : ∀ j : Fin m,
      (if ct.getD j.val false then Circuit.oneGate Op.not (fun _ => j)
        else Circuit.wiring signature (fun _ => j)).size ≤ 1 := fun j => by
    split_ifs <;> simp
  exact (Finset.sum_le_sum fun j _ => h1 j).trans (by simp)

/-- `xorConstLayer m ct` XORs coordinate `j` with `ct.getD j false`. -/
@[simp, scoped grind =]
theorem eval_xorConstLayer (m : ℕ) (ct : List Bool) (x : Fin m → Bool) (j : Fin m) :
    (xorConstLayer m ct).eval interpretation x j = xor (ct.getD j.val false) (x j) := by
  rw [xorConstLayer, Circuit.eval_pi]
  dsimp only
  split_ifs with h
  · rw [h]
    simp [interpretation]
  · rw [Bool.eq_false_iff.mpr h]
    simp

private theorem xorConstLayer_code_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool => (xorConstLayer p.1 p.2).code)
      (encProd encUnary encBits) encCode := by
  refine Circuit.computableInPolyTime_code_pi
    (hn := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _))
    (hk := ComputableInPolyTime.fst _ _) ?_
  have hfst := Circuit.computableInPolyTime_withFinUnary_fst
    (enc := encProd encUnary encBits) (k := Prod.fst) ComputableInPolyTime.id'
  have hct := (ComputableInPolyTime.snd encUnary encBits).comp hfst
  have hjU := Circuit.computableInPolyTime_withFinUnary_val
    (enc := encProd encUnary encBits) (k := Prod.fst) ComputableInPolyTime.id'
  have hjB := Circuit.computableInPolyTime_withFinUnary_val_binary
    (enc := encProd encUnary encBits) (k := Prod.fst) ComputableInPolyTime.id'
  have hmB := (ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.fst encUnary encBits)).comp hfst
  have hcond : ComputableInPolyTime
      (fun q : Σ p : ℕ × List Bool, Fin p.1 => q.1.2.getD q.2.val false)
      (Circuit.encWithFinUnary (encProd encUnary encBits) Prod.fst) encBool := by
    have _ := hct
    have _ := hjU
    polytime
  have hnot : ComputableInPolyTime
      (fun q : Σ p : ℕ × List Bool, Fin p.1 =>
        (Circuit.oneGate (σ := signature) Op.not (fun _ => q.2)).code)
      (Circuit.encWithFinUnary (encProd encUnary encBits) Prod.fst) encCode :=
    Circuit.computableInPolyTime_code_oneGate (σ := signature) (encOp := Boolean.encOp)
      Op.not hmB fun _ => hjB
  have hwire : ComputableInPolyTime
      (fun q : Σ p : ℕ × List Bool, Fin p.1 =>
        (Circuit.wiring signature (fun _ : Fin 1 => q.2)).code)
      (Circuit.encWithFinUnary (encProd encUnary encBits) Prod.fst) encCode :=
    Circuit.computableInPolyTime_code_wiring (ComputableInPolyTime.const 1)
      (hjB.comp (Circuit.computableInPolyTime_withFinUnary_fst
        (enc := Circuit.encWithFinUnary (encProd encUnary encBits) Prod.fst)
        (k := fun _ => 1) ComputableInPolyTime.id'))
  simpa only [apply_ite Circuit.code] using ComputableInPolyTime.ite hcond hnot hwire

/-- **PRG + one-time-pad `TrojanSKE`**: given any De Morgan circuit family
`gen κ outLen : Circuit signature (seedLen κ) outLen` of size at most `genSize κ * (outLen + 1)`,
encrypts `msg` as `gen(K) ⊕ msg` and decrypts via
`(xorConstLayer outLen sct).comp (gen κ outLen)`. -/
@[expose] noncomputable def prgTrojanSKE (seedLen : ℕ → ℕ)
    (gen : (κ outLen : ℕ) → Circuit signature (seedLen κ) outLen)
    (genSize : ℕ → ℕ) : TrojanSKE where
  keyLen := seedLen
  keyGen κ := sampleList (seedLen κ)
  enc κ key msg :=
    let pad := List.ofFn ((gen κ msg.length).eval interpretation (ofList (seedLen κ) key))
    pure (List.zipWith xor pad msg)
  decCircuit κ sct outLen := (xorConstLayer outLen sct).comp (gen κ outLen)
  decSizeBound κ outLen := genSize κ * (outLen + 1) + outLen

/-- `prgTrojanSKE` is uniform strict PPT whenever `seedLen`, `gen.code`, and `genSize` are
polynomial-time computable. -/
theorem prgTrojanSKE_isPPT {seedLen genSize : ℕ → ℕ}
    {gen : (κ outLen : ℕ) → Circuit signature (seedLen κ) outLen}
    (hSeed : ComputableInPolyTime seedLen encUnary encUnary)
    (hGen : ComputableInPolyTime (fun p : ℕ × ℕ => (gen p.1 p.2).code)
      (encProd encUnary encUnary) encCode)
    (hGenSize : ComputableInPolyTime genSize encUnary encUnary) :
    (prgTrojanSKE seedLen gen genSize).IsPPT where
  keyLen_poly := hSeed
  keyGen_ppt := hSeed.sampleList
  enc_ppt := by
    have hEval : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          List.zipWith xor
            (evalCircuitOutputs (gen p.1.1 p.2.length).code
              (List.ofFn (ofList (seedLen p.1.1) p.1.2))) p.2)
        (encProd (encProd encUnary encBits) encBits) encBits := by
      have _ : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool => (gen p.1.1 p.2.length).code)
          (encProd (encProd encUnary encBits) encBits) encCode := by polytime
      have _ : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool => List.ofFn (ofList (seedLen p.1.1) p.1.2))
          (encProd (encProd encUnary encBits) encBits) encBits := by
        have htake : ComputableInPolyTime
            (fun p : (ℕ × List Bool) × List Bool =>
              (p.1.2 ++ List.replicate (seedLen p.1.1) false).take (seedLen p.1.1))
            (encProd (encProd encUnary encBits) encBits) encBits := by polytime
        exact htake.of_enc_eq fun p => by
          simp [Turing.MultiTapeTM.encBits_apply, ofFn_ofList_eq_take]
      polytime
    exact (hEval.of_enc_eq fun p => by
      simp [Turing.MultiTapeTM.encBits_apply, evalCircuitOutputs_code]).isPPTOn
  decCircuit_code_poly := by
    have _ := xorConstLayer_code_poly
    exact Circuit.computableInPolyTime_code_comp
      (hn := ComputableInPolyTime.unary_to_binary.comp' (by polytime))
      (hd := by polytime) (hc := by polytime)
  decSizeBound_poly := by polytime [prgTrojanSKE]

/-- `prgTrojanSKE` is unconditionally correct for every plaintext length whenever
`(gen κ outLen).size ≤ genSize κ * (outLen + 1)`. -/
theorem prgTrojanSKE_correct {seedLen genSize : ℕ → ℕ}
    {gen : (κ outLen : ℕ) → Circuit signature (seedLen κ) outLen}
    (hSize : ∀ κ outLen, (gen κ outLen).size ≤ genSize κ * (outLen + 1)) :
    (prgTrojanSKE seedLen gen genSize).Correct where
  keyLen_spec κ key hkey := by
    simp only [prgTrojanSKE, eval_sampleList, mem_support_uniformList_iff] at hkey
    exact hkey
  decSize_le κ sct outLen := by
    simp only [prgTrojanSKE, Circuit.size_comp]
    exact Nat.add_le_add (hSize κ outLen) (size_xorConstLayer_le outLen sct)
  decSize_mono κ {m₁ m₂} hle := by
    dsimp only [prgTrojanSKE]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1)) hle
  dec_enc κ key _ msg sct hsct := by
    simp only [prgTrojanSKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsct
    subst hsct
    refine List.ext_getElem (by simp) fun j h₁ _ => ?_
    have hj : j < msg.length := by simpa using h₁
    simp only [prgTrojanSKE, List.getElem_ofFn, Circuit.eval_comp, eval_xorConstLayer]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hj]), Option.getD_some, List.getElem_zipWith,
      List.getElem_ofFn]
    cases ((gen κ msg.length).eval interpretation (ofList (seedLen κ) key) ⟨j, hj⟩) <;>
      cases msg[j] <;> rfl

/-- `prgTrojanSKE` satisfies `HasCompactParams` when `seedLen` and `genSize` are polynomially
bounded. -/
theorem prgTrojanSKE_hasCompactParams {seedLen genSize : ℕ → ℕ}
    {gen : (κ outLen : ℕ) → Circuit signature (seedLen κ) outLen}
    (hSeed : PolynomiallyBounded seedLen) (hGen : PolynomiallyBounded genSize) :
    (prgTrojanSKE seedLen gen genSize).HasCompactParams where
  keyLen_poly := hSeed
  decSize_linear := ⟨fun κ => genSize κ + 1, by fun_prop, fun κ outLen => by
    dsimp only [prgTrojanSKE]
    nlinarith⟩

/-- **Concrete one-time-pad `TrojanSKE`** with fixed key length `outMax > 0` (0-gate cyclic wire
projection, unconditional exact 0-error 1-time IND security for every plaintext of length
`≤ outMax`). -/
@[expose] noncomputable def otpTrojanSKE (outMax : ℕ) (hPos : 0 < outMax) : TrojanSKE :=
  prgTrojanSKE (fun _ => outMax)
    (fun _ outLen => Circuit.wiring signature fun j : Fin outLen =>
      ⟨j.val % outMax, Nat.mod_lt _ hPos⟩)
    (fun _ => 0)

/-- `otpTrojanSKE` is uniform strict PPT. -/
theorem otpTrojanSKE_isPPT (outMax : ℕ) (hPos : 0 < outMax) :
    (otpTrojanSKE outMax hPos).IsPPT := by
  refine prgTrojanSKE_isPPT (ComputableInPolyTime.const outMax) ?_ (ComputableInPolyTime.const 0)
  refine Circuit.computableInPolyTime_code_wiring (ComputableInPolyTime.snd _ _) ?_
  have _ := Circuit.computableInPolyTime_withFinUnary_val_binary
    (enc := encProd encUnary encUnary) (k := Prod.snd) ComputableInPolyTime.id'
  polytime

/-- `otpTrojanSKE` is unconditionally correct. -/
theorem otpTrojanSKE_correct (outMax : ℕ) (hPos : 0 < outMax) :
    (otpTrojanSKE outMax hPos).Correct :=
  prgTrojanSKE_correct fun _ _ => by simp

/-- `otpTrojanSKE` satisfies `HasCompactParams`. -/
theorem otpTrojanSKE_hasCompactParams (outMax : ℕ) (hPos : 0 < outMax) :
    (otpTrojanSKE outMax hPos).HasCompactParams :=
  prgTrojanSKE_hasCompactParams (by fun_prop) (by fun_prop)

/-- **Exact 0-error 1-time IND security of `otpTrojanSKE`**: for any equal-length messages
`m₀, m₁` of length at most `outMax`, encrypting under a fresh OTP key produces the exact uniform
distribution `uniformList m₀.length`, hence `CircuitIndistinguishableAt` with `err = 0`. -/
theorem otpTrojanSKE_ind_zero {outMax : ℕ} (hPos : 0 < outMax) {κ w T : ℕ}
    {m₀ m₁ : List Bool} (hlen : m₀.length = m₁.length) (hle : m₀.length ≤ outMax)
    (hw : m₀.length ≤ w) :
    CircuitIndistinguishableAt w T 0
      (ProbComp.eval ((otpTrojanSKE outMax hPos).keyGen κ >>= fun k =>
        (otpTrojanSKE outMax hPos).enc κ k m₀))
      (ProbComp.eval ((otpTrojanSKE outMax hPos).keyGen κ >>= fun k =>
        (otpTrojanSKE outMax hPos).enc κ k m₁)) := by
  have hUnif (m : List Bool) (hm : m.length ≤ outMax) :
      ProbComp.eval ((otpTrojanSKE outMax hPos).keyGen κ >>= fun k =>
        (otpTrojanSKE outMax hPos).enc κ k m) = uniformList m.length := by
    simp only [otpTrojanSKE, prgTrojanSKE, ProbComp.eval_bind, eval_sampleList, ProbComp.eval_pure,
      uniformList, PMF.bind_map]
    have hProj : (PMF.uniformOfFintype (BitString outMax)).map
          (fun k : BitString outMax => fun j : Fin m.length =>
            k ⟨j.val % outMax, Nat.mod_lt _ hPos⟩) =
        PMF.uniformOfFintype (BitString m.length) := by
      have hEq : (fun (k : BitString outMax) (j : Fin m.length) =>
            k ⟨j.val % outMax, Nat.mod_lt _ hPos⟩) =
          fun k j => k (Fin.castLEEmb hm j) := by
        funext k j
        exact congrArg k (Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hm)))
      rw [hEq]
      exact PMF.uniformOfFintype_pi_map_comp_embedding (α := Bool) (Fin.castLEEmb hm)
    have hStep : (fun k : BitString outMax => List.zipWith xor
          (List.ofFn ((Circuit.wiring signature fun j : Fin m.length =>
            (⟨j.val % outMax, Nat.mod_lt _ hPos⟩ : Fin outMax)).eval interpretation
              (ofList outMax (List.ofFn k)))) m) =
        (fun y : BitString m.length => List.ofFn (y + ofList m.length m)) ∘
          (fun k : BitString outMax => fun j : Fin m.length =>
            k ⟨j.val % outMax, Nat.mod_lt _ hPos⟩) := by
      funext k
      simp only [Function.comp_apply, Circuit.eval_wiring, ofList_ofFn, ofFn_add,
        ofFn_ofList (rfl : m.length = m.length)]
      rfl
    change (PMF.uniformOfFintype (BitString outMax)).map
        (fun k : BitString outMax => List.zipWith xor
          (List.ofFn ((Circuit.wiring signature fun j : Fin m.length =>
            (⟨j.val % outMax, Nat.mod_lt _ hPos⟩ : Fin outMax)).eval interpretation
              (ofList outMax (List.ofFn k)))) m) =
      (PMF.uniformOfFintype (BitString m.length)).map List.ofFn
    rw [hStep, ← PMF.map_comp, hProj]
    relabel_uniform (Equiv.addRight (ofList m.length m)) with y
  rw [hUnif m₀ hle, hUnif m₁ (hlen ▸ hle), hlen]
  exact CircuitIndistinguishableAt.refl fun bs hbs =>
    (length_of_mem_support_uniformList hbs).le.trans (hlen ▸ hw)

end Cslib.Crypto.Obfuscation.FE.Amplify
