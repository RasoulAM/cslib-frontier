/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.Obfuscation.Basic
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Compact 1-key weakly-selective functional encryption (`CompactSKFE` and `CompactPKFE`)

Freezes Day-1 interfaces for 1-key weakly-selective `CompactSKFE` (multi-ciphertext, matching
JLS21 Appendix A Definitions A.3-A.4, p. 37) and `CompactPKFE` (1-ciphertext with exposed `mpk`)
over multi-output De Morgan circuits `MultiBoolCircuit` (JLS21 Theorems 5.2-5.4, pp. 21-22;
`JKMS20`; `AJ15`/`BV15`).

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.MultiBoolCircuit`, `encMultiBoolCircuit`,
  `MultiBoolCircuit.evalList`: multi-output De Morgan circuits with bundled arities and framed
  binary encoding.
* `Cslib.Crypto.Obfuscation.FE.IsSublinearBound`, `HasSublinearCiphertextWith`,
  `HasSublinearEncTimeWith`: shared sublinear ciphertext-size and encryption-time predicates.
* `Cslib.Crypto.Obfuscation.FE.FESetupInput`, `FEKeyGenInput`, `FEEncInput`, `FEDecInput`,
  `MasterKeyPair`, `SKFEView`, `PKFEView`, `FEChallenge`, `FEChallenge.Admissible`: structured
  inputs, views, and named-field challenge admissibility.
* `Cslib.Crypto.Obfuscation.FE.CompactSKFE`, `Cslib.Crypto.Obfuscation.FE.CompactPKFE`:
  multi-CT compact SK-FE and 1-CT compact PK-FE syntax, `IsPPT`, `Correct`, compactness, and
  concrete/weak/sub-exponential IND security.

## Main results

* `Cslib.Crypto.Obfuscation.FE.le_length_encMultiBoolCircuit`: circuit encoding length bounds both
  input and output arities.
* `Cslib.Crypto.Obfuscation.FE.CompactSKFE.HasSublinearEncTime.toSublinearCiphertext`,
  `CompactPKFE.HasSublinearEncTime.toSublinearCiphertext`: sublinear encryption time implies
  sublinear ciphertext size.
* `Cslib.Crypto.Obfuscation.FE.CompactPKFE.toCompactSKFE_isPPT`,
  `CompactPKFE.toCompactSKFE_correct`, `CompactPKFE.toCompactSKFE_hasSublinearCiphertext`,
  `CompactPKFE.toCompactSKFE_isSubExpIND`: canonical PK-FE to multi-CT SK-FE conversion.

## References

* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorems 5.2-5.4 (pp. 21-22), Appendix A Definitions A.3-A.4
  (p. 37), and Appendix B (pp. 38-40).
* P. Ananth, A. Jain (CRYPTO 2015); N. Bitansky, V. Vaikuntanathan (FOCS 2015 / JACM 2018);
  A. Jain, A. Korb, N. Manohar, A. Sahai (CRYPTO 2020, ePrint 2020/951).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Obfuscation
open Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal

/-! ### Multi-output De Morgan circuits and sublinear growth bounds -/

/-- A multi-output De Morgan circuit with bundled input arity `numInputs` and output arity
`numOutputs`. -/
structure MultiBoolCircuit where
  /-- Number of Boolean input wires `n`. -/
  numInputs : ℕ
  /-- Number of Boolean output wires `m`. -/
  numOutputs : ℕ
  /-- Underlying De Morgan circuit of shape `numInputs → numOutputs`. -/
  circuit : Circuit signature numInputs numOutputs

/-- Evaluate a `MultiBoolCircuit` on an input bit list (read via `BitString.ofList`), returning
the full `numOutputs`-bit output vector as a `List Bool`. -/
@[expose] def MultiBoolCircuit.evalList (C : MultiBoolCircuit) (msg : List Bool) : List Bool :=
  List.ofFn (C.circuit.eval interpretation (Cslib.BitString.ofList C.numInputs msg))

/-- Framed binary encoding of `MultiBoolCircuit`: `numOutputs` in unary via `encUnary`, paired
with `encCircuit numOutputs ⟨numInputs, circuit⟩`. -/
@[expose] def encMultiBoolCircuit : MultiBoolCircuit ↪ List Bool :=
  ⟨fun C => encProd encUnary encBits
      (C.numOutputs, encCircuit C.numOutputs ⟨C.numInputs, C.circuit⟩), by
    rintro ⟨n₁, m₁, c₁⟩ ⟨n₂, m₂, c₂⟩ h
    obtain ⟨rfl, hc⟩ := Prod.mk.inj ((encProd encUnary encBits).injective h)
    have hsig := (encCircuit m₁).injective hc
    cases hsig
    rfl⟩

/-- The encoded length of a `MultiBoolCircuit` bounds both `numOutputs` and `numInputs`. -/
theorem le_length_encMultiBoolCircuit (C : MultiBoolCircuit) :
    C.numOutputs + C.numInputs ≤ (encMultiBoolCircuit C).length := by
  have hin : C.numInputs ≤ (encCircuit C.numOutputs ⟨C.numInputs, C.circuit⟩).length :=
    le_length_encCircuit ⟨C.numInputs, C.circuit⟩
  simp only [encMultiBoolCircuit, Function.Embedding.coeFn_mk, encProd_apply, encUnary_apply,
    encBits_apply, List.length_append, Cslib.Encoding.length_delimit, List.length_replicate]
  omega

/-- Rational-exponent sublinear bound `val ≤ p (κ + msgLen) * (sizeBound + 1) ^ (num / den)`
in pure `ℕ` arithmetic: `val ^ den ≤ p (κ + msgLen) ^ den * (sizeBound + 1) ^ num`. -/
@[expose] def IsSublinearBound (num den : ℕ) (p : ℕ → ℕ) (κ msgLen sizeBound val : ℕ) : Prop :=
  val ^ den ≤ p (κ + msgLen) ^ den * (sizeBound + 1) ^ num

/-- Shrinking `val` preserves `IsSublinearBound`. -/
theorem IsSublinearBound.mono_val {num den κ msgLen sizeBound val₁ val₂ : ℕ} {p : ℕ → ℕ}
    (h : IsSublinearBound num den p κ msgLen sizeBound val₂) (hle : val₁ ≤ val₂) :
    IsSublinearBound num den p κ msgLen sizeBound val₁ := (Nat.pow_le_pow_left hle den).trans h

/-! ### Structured inputs, key pairs, views, and challenges -/

/-- Input record to FE `Setup(1^κ, 1^l, 1^S)`. -/
structure FESetupInput where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Message bit-length `l` (unary). -/
  msgLen : ℕ
  /-- Circuit gate-count bound `S` (unary). -/
  sizeBound : ℕ

/-- Framed binary encoding of `FESetupInput`. -/
enc_structure encFESetupInput : FESetupInput where
  secParam : encUnary, msgLen : encUnary, sizeBound : encUnary

/-- Input record to FE `KeyGen(1^κ, msk, C)`. -/
structure FEKeyGenInput where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Master secret key word `msk`. -/
  msk : List Bool
  /-- Multi-output De Morgan circuit `C`. -/
  circuit : MultiBoolCircuit

/-- Framed binary encoding of `FEKeyGenInput`. -/
enc_structure encFEKeyGenInput : FEKeyGenInput where
  secParam : encUnary, msk : encBits, circuit : encMultiBoolCircuit

/-- Input record to FE `Enc(1^κ, key, msg)` (`key` is `msk` for SK-FE or `mpk` for PK-FE). -/
structure FEEncInput where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Encryption key word. -/
  key : List Bool
  /-- Message bit string `x`. -/
  msg : List Bool

/-- Framed binary encoding of `FEEncInput`. -/
enc_structure encFEEncInput : FEEncInput where
  secParam : encUnary, key : encBits, msg : encBits

/-- Input record to FE `Dec(1^κ, sk, ct)`. -/
structure FEDecInput where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Function secret key word `sk_C`. -/
  sk : List Bool
  /-- Ciphertext word `ct`. -/
  ct : List Bool

/-- Framed binary encoding of `FEDecInput`. -/
enc_structure encFEDecInput : FEDecInput where
  secParam : encUnary, sk : encBits, ct : encBits

/-- Master public/secret key pair `(mpk, msk)` output by `CompactPKFE.setup`. -/
structure MasterKeyPair where
  /-- Master public key word `mpk`. -/
  mpk : List Bool
  /-- Master secret key word `msk`. -/
  msk : List Bool

/-- Framed binary encoding of `MasterKeyPair`. -/
enc_structure encMasterKeyPair : MasterKeyPair where
  mpk : encBits, msk : encBits

/-- Total decoder inverting `encMasterKeyPair`. -/
@[expose] def decMasterKeyPair (bs : List Bool) : MasterKeyPair :=
  ⟨Cslib.Encoding.undelimit bs, Cslib.Encoding.dropDelimited bs⟩

/-- `decMasterKeyPair` is a left inverse to `encMasterKeyPair`. -/
@[scoped grind =] theorem decMasterKeyPair_encMasterKeyPair (kp : MasterKeyPair) :
    decMasterKeyPair (encMasterKeyPair kp) = kp := by
  simp [decMasterKeyPair, encMasterKeyPair_apply, encMasterKeyPairFields,
    Turing.MultiTapeTM.encProd_apply]

/-- Multi-ciphertext 1-key SK-FE challenge view `(sk_C, ct^*, [ct_1, ..., ct_{Q_ct}])`. -/
structure SKFEView where
  /-- Function secret key word `sk_C`. -/
  sk : List Bool
  /-- Challenge ciphertext word `ct^*`. -/
  ct : List Bool
  /-- Additional honest ciphertexts encrypted under the same `msk`. -/
  auxCts : List (List Bool)

/-- Framed binary encoding of `SKFEView`. -/
enc_structure encSKFEView : SKFEView where
  sk : encBits, ct : encBits, auxCts : (encList encBits)

/-- 1-key PK-FE challenge view `(mpk, sk_C, ct)`. -/
structure PKFEView where
  /-- Master public key word `mpk`. -/
  mpk : List Bool
  /-- Function secret key word `sk_C`. -/
  sk : List Bool
  /-- Challenge ciphertext word `ct`. -/
  ct : List Bool

/-- Framed binary encoding of `PKFEView`. -/
enc_structure encPKFEView : PKFEView where
  mpk : encBits, sk : encBits, ct : encBits

/-- Total decoder inverting `encPKFEView`. -/
@[expose] def decPKFEView (bs : List Bool) : PKFEView :=
  ⟨Cslib.Encoding.undelimit bs, Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited bs),
    Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited bs)⟩

/-- `decPKFEView` is a left inverse to `encPKFEView`. -/
@[scoped grind =] theorem decPKFEView_encPKFEView (v : PKFEView) :
    decPKFEView (encPKFEView v) = v := by
  simp [decPKFEView, encPKFEView_apply, encPKFEViewFields, Turing.MultiTapeTM.encProd_apply]

/-- A 1-key weakly-selective FE challenge: a multi-output circuit and challenge message pair. -/
structure FEChallenge where
  /-- Target multi-output De Morgan circuit `C`. -/
  circuit : MultiBoolCircuit
  /-- Challenge message `x₀`. -/
  msg₀ : List Bool
  /-- Challenge message `x₁`. -/
  msg₁ : List Bool

/-- Admissibility of a 1-key FE challenge at gate-count bound `sizeBound`. -/
structure FEChallenge.Admissible (sizeBound : ℕ) (ch : FEChallenge) : Prop where
  /-- Circuit gate count is at most `sizeBound`. -/
  size_le : ch.circuit.circuit.size ≤ sizeBound
  /-- Left challenge message has length `ch.circuit.numInputs`. -/
  msg₀_length : ch.msg₀.length = ch.circuit.numInputs
  /-- Right challenge message has length `ch.circuit.numInputs`. -/
  msg₁_length : ch.msg₁.length = ch.circuit.numInputs
  /-- Both challenge messages yield the exact same full `m`-bit output vector. -/
  eval_eq : ch.circuit.evalList ch.msg₀ = ch.circuit.evalList ch.msg₁

/-- Enlarging `sizeBound` preserves challenge admissibility. -/
theorem FEChallenge.Admissible.mono {S₁ S₂ : ℕ} {ch : FEChallenge} (h : ch.Admissible S₁)
    (hle : S₁ ≤ S₂) : ch.Admissible S₂ :=
  ⟨h.size_le.trans hle, h.msg₀_length, h.msg₁_length, h.eval_eq⟩

/-- Swapping `msg₀` and `msg₁` preserves challenge admissibility. -/
theorem FEChallenge.Admissible.symm {S : ℕ} {ch : FEChallenge} (h : ch.Admissible S) :
    (⟨ch.circuit, ch.msg₁, ch.msg₀⟩ : FEChallenge).Admissible S :=
  ⟨h.size_le, h.msg₁_length, h.msg₀_length, h.eval_eq.symm⟩

/-! ### Shared compactness and sub-exponential-to-weak IND helpers -/

/-- Shared sublinear ciphertext-size predicate for encryption-key sampler `keySamp` and `enc`. -/
@[expose] def HasSublinearCiphertextWith (keySamp : ℕ → ℕ → ℕ → ProbComp (List Bool))
    (enc : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  ∃ (num den : ℕ) (p : ℕ → ℕ), 0 < den ∧ num < den ∧ PolynomiallyBounded p ∧
    ∀ (κ msgLen sizeBound : ℕ) (msg : List Bool), msg.length = msgLen →
      ∀ key ∈ (ProbComp.eval (keySamp κ msgLen sizeBound)).support,
        ∀ ct ∈ (ProbComp.eval (enc κ key msg)).support,
          IsSublinearBound num den p κ msgLen sizeBound ct.length

/-- Shared sublinear encryption-time predicate via `ComputesInTimeOn`. -/
@[expose] def HasSublinearEncTimeWith (keySamp : ℕ → ℕ → ℕ → ProbComp (List Bool))
    (enc : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  ∃ (num den : ℕ) (p : ℕ → ℕ) (t : FEEncInput → ℕ), 0 < den ∧ num < den ∧ PolynomiallyBounded p ∧
    ComputesInTimeOn encFEEncInput encBits t (fun x => enc x.secParam x.key x.msg) ∧
    ∀ (κ msgLen sizeBound : ℕ) (msg : List Bool), msg.length = msgLen →
      ∀ key ∈ (ProbComp.eval (keySamp κ msgLen sizeBound)).support,
        IsSublinearBound num den p κ msgLen sizeBound (t ⟨κ, key, msg⟩)

private theorem hasSublinearEncTimeWith_toCiphertext {keySamp : ℕ → ℕ → ℕ → ProbComp (List Bool)}
    {enc : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (h : HasSublinearEncTimeWith keySamp enc) : HasSublinearCiphertextWith keySamp enc := by
  obtain ⟨num, den, p, t, hden, hlt, hp, hcomp, hbound⟩ := h
  refine ⟨num, den, p, hden, hlt, hp, fun κ msgLen sizeBound msg hmsg key hkey ct hct =>
    (hbound κ msgLen sizeBound msg hmsg key hkey).mono_val ?_⟩
  simpa only [Turing.MultiTapeTM.encBits_apply] using hcomp.length_le ⟨κ, key, msg⟩ hct

/-! ### 1-key multi-CT compact secret-key functional encryption (`CompactSKFE`) -/

/-- **1-key compact secret-key functional encryption (`CompactSKFE`)** for `MultiBoolCircuit`
(JLS21, Theorem 5.2 and Appendix A Definitions A.3-A.4, pp. 21, 37). -/
structure CompactSKFE where
  /-- Setup `Setup(1^κ, 1^l, 1^S)` returning `msk`. -/
  setup : (κ msgLen sizeBound : ℕ) → ProbComp (List Bool)
  /-- Key generation `KeyGen(1^κ, msk, C)` returning `sk_C`. -/
  keyGen : (κ : ℕ) → (msk : List Bool) → (C : MultiBoolCircuit) → ProbComp (List Bool)
  /-- Encryption `Enc(1^κ, msk, msg)` returning `ct`. -/
  enc : (κ : ℕ) → (msk msg : List Bool) → ProbComp (List Bool)
  /-- Deterministic decryption `Dec(1^κ, sk_C, ct)` returning the full `m`-bit output vector. -/
  dec : (κ : ℕ) → (sk ct : List Bool) → List Bool

namespace CompactSKFE
variable (E : CompactSKFE)

/-- Uniform strict-PPT efficiency of `CompactSKFE`. -/
structure IsPPT : Prop where
  /-- `setup` is uniform strict PPT. -/
  setup_ppt : IsPPTOn encFESetupInput encBits (fun x => E.setup x.secParam x.msgLen x.sizeBound)
  /-- `keyGen` is uniform strict PPT. -/
  keyGen_ppt : IsPPTOn encFEKeyGenInput encBits (fun x => E.keyGen x.secParam x.msk x.circuit)
  /-- `enc` is uniform strict PPT. -/
  enc_ppt : IsPPTOn encFEEncInput encBits (fun x => E.enc x.secParam x.key x.msg)
  /-- `dec` is deterministic polynomial time. -/
  dec_poly : ComputableInPolyTime (fun x => E.dec x.secParam x.sk x.ct) encFEDecInput encBits

/-- Perfect functional correctness of `CompactSKFE` on multi-output circuits. -/
@[expose] def Correct : Prop :=
  ∀ (κ sizeBound : ℕ) (C : MultiBoolCircuit), C.circuit.size ≤ sizeBound → ∀ msg : List Bool,
    msg.length = C.numInputs → ∀ msk ∈ (ProbComp.eval (E.setup κ C.numInputs sizeBound)).support,
      ∀ sk ∈ (ProbComp.eval (E.keyGen κ msk C)).support,
        ∀ ct ∈ (ProbComp.eval (E.enc κ msk msg)).support,
          E.dec κ sk ct = C.evalList msg

/-- Sublinear ciphertext size `|ct| ≤ poly(κ, l) * (S + 1)^(1 - σ)` for `CompactSKFE`. -/
@[expose] def HasSublinearCiphertext : Prop := HasSublinearCiphertextWith E.setup E.enc

/-- Sublinear encryption time `T_Enc ≤ poly(κ, l) * (S + 1)^(1 - σ)` for `CompactSKFE`. -/
@[expose] def HasSublinearEncTime : Prop := HasSublinearEncTimeWith E.setup E.enc

/-- Sublinear encryption time implies sublinear ciphertext size for `CompactSKFE`. -/
theorem HasSublinearEncTime.toSublinearCiphertext {E : CompactSKFE} (h : E.HasSublinearEncTime) :
    E.HasSublinearCiphertext := hasSublinearEncTimeWith_toCiphertext h

/-- Encoded multi-CT 1-key SK-FE challenge view `(sk_C, ct^*, [ct_1, ..., ct_{Q_ct}])` encrypted
under the same `msk`. -/
@[expose] noncomputable def viewDist (κ sizeBound : ℕ) (C : MultiBoolCircuit)
    (msg : List Bool) (auxMsgs : List (List Bool)) : PMF (List Bool) :=
  (ProbComp.eval do
    let msk ← E.setup κ C.numInputs sizeBound
    let sk ← E.keyGen κ msk C
    let ct ← E.enc κ msk msg
    let auxCts ← auxMsgs.mapM (E.enc κ msk)
    return (⟨sk, ct, auxCts⟩ : SKFEView)).map encSKFEView

/-- Concrete `(T, err)` multi-CT 1-key weakly-selective IND security on `(ch, auxMsgs)`. -/
@[expose] def IsINDAt (κ sizeBound w T : ℕ) (err : ℝ≥0) (ch : FEChallenge)
    (auxMsgs : List (List Bool)) : Prop :=
  CircuitIndistinguishableAt w T err
    (E.viewDist κ sizeBound ch.circuit ch.msg₀ auxMsgs)
    (E.viewDist κ sizeBound ch.circuit ch.msg₁ auxMsgs)

/-- Monotonicity of concrete multi-CT 1-key SK-FE IND security in `(T, err)`. -/
theorem IsINDAt.mono {E : CompactSKFE} {κ sizeBound w T₁ T₂ : ℕ} {err₁ err₂ : ℝ≥0}
    {ch : FEChallenge} {auxMsgs : List (List Bool)}
    (h : E.IsINDAt κ sizeBound w T₂ err₁ ch auxMsgs) (hT : T₁ ≤ T₂) (herr : err₁ ≤ err₂) :
    E.IsINDAt κ sizeBound w T₁ err₂ ch auxMsgs :=
  CircuitIndistinguishableAt.mono h hT herr

/-- Weak sub-exponential-size `γ`-IND security for multi-CT 1-key weakly-selective `CompactSKFE`
(1 challenge pair plus arbitrary polynomially bounded `auxMsgs` under the same `msk`). -/
@[expose] def IsWeakIND (γ : ℕ → ℝ≥0) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (sizeBound : ℕ → ℕ) (ch : ℕ → FEChallenge) (auxMsgs : ℕ → List (List Bool)),
    PolynomiallyBounded
      (fun κ => sizeBound κ + (encMultiBoolCircuit (ch κ).circuit).length + (auxMsgs κ).length) →
    (∀ κ, (ch κ).Admissible (sizeBound κ)) →
    (∀ κ, ∀ m ∈ auxMsgs κ, m.length = (ch κ).circuit.numInputs) →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
      E.IsINDAt κ (sizeBound κ) (width κ) (2 ^ m) (γ κ) (ch κ) (auxMsgs κ)

/-- Enlarging `γ` preserves `CompactSKFE.IsWeakIND`. -/
theorem IsWeakIND.mono {E : CompactSKFE} {γ₁ γ₂ : ℕ → ℝ≥0} (h : E.IsWeakIND γ₁)
    (hγ : ∀ᶠ κ in atTop, γ₁ κ ≤ γ₂ κ) : E.IsWeakIND γ₂ := by
  obtain ⟨d, hd, hsec⟩ := h
  refine ⟨d, hd, fun sizeBound ch auxMsgs hPoly hAdm hAux => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec sizeBound ch auxMsgs hPoly hAdm hAux
  exact ⟨w, hw, hS.mp (hγ.mono fun κ hle hκ m hm => (hκ m hm).mono le_rfl hle)⟩

/-- Full sub-exponential multi-CT 1-key weakly-selective IND security for `CompactSKFE`. -/
@[expose] def IsSubExpIND : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (sizeBound : ℕ → ℕ) (ch : ℕ → FEChallenge) (auxMsgs : ℕ → List (List Bool)),
    PolynomiallyBounded
      (fun κ => sizeBound κ + (encMultiBoolCircuit (ch κ).circuit).length + (auxMsgs κ).length) →
    (∀ κ, (ch κ).Admissible (sizeBound κ)) →
    (∀ κ, ∀ m ∈ auxMsgs κ, m.length = (ch κ).circuit.numInputs) →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ SubExpCircuitIndistinguishableWithExp d width
      (fun κ => E.viewDist κ (sizeBound κ) (ch κ).circuit (ch κ).msg₀ (auxMsgs κ))
      (fun κ => E.viewDist κ (sizeBound κ) (ch κ).circuit (ch κ).msg₁ (auxMsgs κ))

/-- Full sub-exponential SK-FE IND security implies weak `γ`-IND security for any `γ > 0`. -/
theorem IsSubExpIND.toWeakIND_const {E : CompactSKFE} (h : E.IsSubExpIND)
    {γ : ℝ≥0} (hγ : 0 < γ) : E.IsWeakIND (fun _ => γ) := by
  obtain ⟨d, hd, hsec⟩ := h
  refine ⟨d, hd, fun sizeBound ch auxMsgs hPoly hAdm hAux => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec sizeBound ch auxMsgs hPoly hAdm hAux
  exact ⟨w, hw, hS.eventually_const_error hγ⟩
end CompactSKFE

/-! ### 1-key compact public-key functional encryption (`CompactPKFE`) -/

/-- **1-key compact public-key functional encryption (`CompactPKFE`)** for `MultiBoolCircuit`
(JLS21 Theorems 5.3-5.4, pp. 21-22; `AJ15`/`BV15`). -/
structure CompactPKFE where
  /-- Setup `Setup(1^κ, 1^l, 1^S)` returning `(mpk, msk)`. -/
  setup : (κ msgLen sizeBound : ℕ) → ProbComp MasterKeyPair
  /-- Key generation `KeyGen(1^κ, msk, C)` returning `sk_C`. -/
  keyGen : (κ : ℕ) → (msk : List Bool) → (C : MultiBoolCircuit) → ProbComp (List Bool)
  /-- Encryption `Enc(1^κ, mpk, msg)` returning `ct`. -/
  enc : (κ : ℕ) → (mpk msg : List Bool) → ProbComp (List Bool)
  /-- Deterministic decryption `Dec(1^κ, sk_C, ct)` returning the full `m`-bit output vector. -/
  dec : (κ : ℕ) → (sk ct : List Bool) → List Bool

namespace CompactPKFE
variable (E : CompactPKFE)

/-- Uniform strict-PPT efficiency of `CompactPKFE`. -/
structure IsPPT : Prop where
  /-- `setup` is uniform strict PPT. -/
  setup_ppt : IsPPTOn encFESetupInput encMasterKeyPair
    (fun x => E.setup x.secParam x.msgLen x.sizeBound)
  /-- `keyGen` is uniform strict PPT. -/
  keyGen_ppt : IsPPTOn encFEKeyGenInput encBits (fun x => E.keyGen x.secParam x.msk x.circuit)
  /-- `enc` is uniform strict PPT. -/
  enc_ppt : IsPPTOn encFEEncInput encBits (fun x => E.enc x.secParam x.key x.msg)
  /-- `dec` is deterministic polynomial time. -/
  dec_poly : ComputableInPolyTime (fun x => E.dec x.secParam x.sk x.ct) encFEDecInput encBits

/-- Perfect functional correctness of `CompactPKFE` on multi-output circuits. -/
@[expose] def Correct : Prop :=
  ∀ (κ sizeBound : ℕ) (C : MultiBoolCircuit), C.circuit.size ≤ sizeBound → ∀ msg : List Bool,
    msg.length = C.numInputs → ∀ kp ∈ (ProbComp.eval (E.setup κ C.numInputs sizeBound)).support,
      ∀ sk ∈ (ProbComp.eval (E.keyGen κ kp.msk C)).support,
        ∀ ct ∈ (ProbComp.eval (E.enc κ kp.mpk msg)).support,
          E.dec κ sk ct = C.evalList msg

/-- Sublinear ciphertext size `|ct| ≤ poly(κ, l) * (S + 1)^(1 - σ)` for `CompactPKFE`. -/
@[expose] def HasSublinearCiphertext : Prop :=
  HasSublinearCiphertextWith (fun κ l S => MasterKeyPair.mpk <$> E.setup κ l S) E.enc

/-- Sublinear encryption time `T_Enc ≤ poly(κ, l) * (S + 1)^(1 - σ)` for `CompactPKFE`. -/
@[expose] def HasSublinearEncTime : Prop :=
  HasSublinearEncTimeWith (fun κ l S => MasterKeyPair.mpk <$> E.setup κ l S) E.enc

/-- Sublinear encryption time implies sublinear ciphertext size for `CompactPKFE`. -/
theorem HasSublinearEncTime.toSublinearCiphertext {E : CompactPKFE} (h : E.HasSublinearEncTime) :
    E.HasSublinearCiphertext := hasSublinearEncTimeWith_toCiphertext h

/-- Encoded 1-key PK-FE challenge view `(mpk, sk_C, ct)`. -/
@[expose] noncomputable def viewDist (κ sizeBound : ℕ) (C : MultiBoolCircuit)
    (msg : List Bool) : PMF (List Bool) :=
  (ProbComp.eval do
    let kp ← E.setup κ C.numInputs sizeBound
    let sk ← E.keyGen κ kp.msk C
    let ct ← E.enc κ kp.mpk msg
    return (⟨kp.mpk, sk, ct⟩ : PKFEView)).map encPKFEView

/-- Concrete `(T, err)` 1-key weakly-selective IND security for `CompactPKFE`. -/
@[expose] def IsINDAt (κ sizeBound w T : ℕ) (err : ℝ≥0) (ch : FEChallenge) : Prop :=
  CircuitIndistinguishableAt w T err
    (E.viewDist κ sizeBound ch.circuit ch.msg₀) (E.viewDist κ sizeBound ch.circuit ch.msg₁)

/-- Monotonicity of concrete 1-key PK-FE IND security in `(T, err)`. -/
theorem IsINDAt.mono {E : CompactPKFE} {κ sizeBound w T₁ T₂ : ℕ} {err₁ err₂ : ℝ≥0}
    {ch : FEChallenge} (h : E.IsINDAt κ sizeBound w T₂ err₁ ch) (hT : T₁ ≤ T₂)
    (herr : err₁ ≤ err₂) : E.IsINDAt κ sizeBound w T₁ err₂ ch :=
  CircuitIndistinguishableAt.mono h hT herr

/-- Weak sub-exponential-size `γ`-IND security for 1-key weakly-selective `CompactPKFE`. -/
@[expose] def IsWeakIND (γ : ℕ → ℝ≥0) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (sizeBound : ℕ → ℕ) (ch : ℕ → FEChallenge),
    PolynomiallyBounded (fun κ => sizeBound κ + (encMultiBoolCircuit (ch κ).circuit).length) →
    (∀ κ, (ch κ).Admissible (sizeBound κ)) →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
      E.IsINDAt κ (sizeBound κ) (width κ) (2 ^ m) (γ κ) (ch κ)

/-- Enlarging `γ` preserves `CompactPKFE.IsWeakIND`. -/
theorem IsWeakIND.mono {E : CompactPKFE} {γ₁ γ₂ : ℕ → ℝ≥0} (h : E.IsWeakIND γ₁)
    (hγ : ∀ᶠ κ in atTop, γ₁ κ ≤ γ₂ κ) : E.IsWeakIND γ₂ := by
  obtain ⟨d, hd, hsec⟩ := h
  refine ⟨d, hd, fun sizeBound ch hPoly hAdm => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec sizeBound ch hPoly hAdm
  exact ⟨w, hw, hS.mp (hγ.mono fun κ hle hκ m hm => (hκ m hm).mono le_rfl hle)⟩

/-- Full sub-exponential 1-key weakly-selective IND security for `CompactPKFE`. -/
@[expose] def IsSubExpIND : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (sizeBound : ℕ → ℕ) (ch : ℕ → FEChallenge),
    PolynomiallyBounded (fun κ => sizeBound κ + (encMultiBoolCircuit (ch κ).circuit).length) →
    (∀ κ, (ch κ).Admissible (sizeBound κ)) →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ SubExpCircuitIndistinguishableWithExp d width
      (fun κ => E.viewDist κ (sizeBound κ) (ch κ).circuit (ch κ).msg₀)
      (fun κ => E.viewDist κ (sizeBound κ) (ch κ).circuit (ch κ).msg₁)

/-- Full sub-exponential PK-FE IND security implies weak `γ`-IND security for `γ > 0`. -/
theorem IsSubExpIND.toWeakIND_const {E : CompactPKFE} (h : E.IsSubExpIND)
    {γ : ℝ≥0} (hγ : 0 < γ) : E.IsWeakIND (fun _ => γ) := by
  obtain ⟨d, hd, hsec⟩ := h
  refine ⟨d, hd, fun sizeBound ch hPoly hAdm => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec sizeBound ch hPoly hAdm
  exact ⟨w, hw, hS.eventually_const_error hγ⟩

/-- Canonical conversion of `CompactPKFE` to `CompactSKFE` via `encMasterKeyPair`. -/
@[expose] def toCompactSKFE : CompactSKFE where
  setup κ msgLen sizeBound := encMasterKeyPair <$> E.setup κ msgLen sizeBound
  keyGen κ mskWord C := E.keyGen κ (decMasterKeyPair mskWord).msk C
  enc κ mskWord msg := E.enc κ (decMasterKeyPair mskWord).mpk msg
  dec := E.dec

/-- `CompactPKFE.toCompactSKFE` preserves uniform strict-PPT efficiency. -/
theorem toCompactSKFE_isPPT {E : CompactPKFE} (h : E.IsPPT) : E.toCompactSKFE.IsPPT where
  setup_ppt := isPPTOn_iff_encoded.mp h.setup_ppt
  keyGen_ppt := h.keyGen_ppt.preprocess <| encFEKeyGenInput_mk_polyTime
    (encFEKeyGenInput_secParam_polyTime ComputableInPolyTime.id')
    (ComputableInPolyTime.dropDelimited.comp
      (encFEKeyGenInput_msk_polyTime ComputableInPolyTime.id'))
    (encFEKeyGenInput_circuit_polyTime ComputableInPolyTime.id')
  enc_ppt := h.enc_ppt.preprocess <| encFEEncInput_mk_polyTime
    (encFEEncInput_secParam_polyTime ComputableInPolyTime.id')
    (ComputableInPolyTime.undelimit.comp (encFEEncInput_key_polyTime ComputableInPolyTime.id'))
    (encFEEncInput_msg_polyTime ComputableInPolyTime.id')
  dec_poly := h.dec_poly

/-- `CompactPKFE.toCompactSKFE` preserves perfect correctness. -/
theorem toCompactSKFE_correct {E : CompactPKFE} (h : E.Correct) : E.toCompactSKFE.Correct := by
  intro κ sizeBound C hC msg hmsg mskWord hmskWord sk hsk ct hct
  simp only [toCompactSKFE, ProbComp.eval_map, PMF.mem_support_map_iff] at hmskWord
  obtain ⟨kp, hkp, rfl⟩ := hmskWord
  simp only [toCompactSKFE, decMasterKeyPair_encMasterKeyPair] at hsk hct
  exact h κ sizeBound C hC msg hmsg kp hkp sk hsk ct hct

/-- `CompactPKFE.toCompactSKFE` preserves sublinear ciphertext size. -/
theorem toCompactSKFE_hasSublinearCiphertext {E : CompactPKFE}
    (h : E.HasSublinearCiphertext) : E.toCompactSKFE.HasSublinearCiphertext := by
  obtain ⟨num, den, p, hden, hlt, hp, hbound⟩ := h
  refine ⟨num, den, p, hden, hlt, hp, fun κ l S msg hmsg mskWord hmskWord ct hct => ?_⟩
  simp only [toCompactSKFE, ProbComp.eval_map, PMF.mem_support_map_iff] at hmskWord
  obtain ⟨kp, hkp, rfl⟩ := hmskWord
  simp only [toCompactSKFE, decMasterKeyPair_encMasterKeyPair] at hct
  exact hbound κ l S msg hmsg kp.mpk
    (by simp only [ProbComp.eval_map, PMF.mem_support_map_iff]; exact ⟨kp, hkp, rfl⟩) ct hct

private theorem decPKFEView_field_lengths_le (v : List Bool) :
    (decPKFEView v).mpk.length ≤ v.length ∧
      (decPKFEView v).sk.length ≤ v.length ∧ (decPKFEView v).ct.length ≤ v.length := by
  have h1 := length_undelimit_add_dropDelimited_le v
  have h2 := length_undelimit_add_dropDelimited_le (Cslib.Encoding.dropDelimited v)
  simp only [decPKFEView]
  omega

private theorem length_encList_encFEEncInput_le (κ w : ℕ) (v : List Bool)
    (auxMsgs : List (List Bool)) {l : ℕ} (hv : v.length ≤ w) (haux : ∀ m ∈ auxMsgs, m.length = l) :
    (encList encFEEncInput (auxMsgs.map fun m => (⟨κ, (decPKFEView v).mpk, m⟩ : FEEncInput))).length
      ≤ auxMsgs.length * (2 * (2 * κ + 1 + (2 * w + 1 + l)) + 1) :=
  length_encList_le_mul encFEEncInput (List.length_map _).le fun x hx => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    have hmpk := (decPKFEView_field_lengths_le v).1.trans hv
    simp only [encFEEncInput_apply, encFEEncInputFields, encProd_apply, encUnary_apply,
      encBits_apply, List.length_append, Cslib.Encoding.length_delimit, List.length_replicate,
      haux m hm]
    omega

private def postSKFEView (evalAux : List FEEncInput → List Bool → List (List Bool))
    (κ : ℕ) (auxMsgs : List (List Bool)) (coins v : List Bool) : List Bool :=
  encSKFEView ⟨(decPKFEView v).sk, (decPKFEView v).ct,
    evalAux (auxMsgs.map fun m => ⟨κ, (decPKFEView v).mpk, m⟩) coins⟩

private theorem toCompactSKFE_viewDist_eq_bind_map {E : CompactPKFE}
    {evalAux : List FEEncInput → List Bool → List (List Bool)}
    {κ sizeBound len : ℕ} {C : MultiBoolCircuit} {msg : List Bool} {auxMsgs : List (List Bool)}
    (hlaw : ∀ v ∈ (E.viewDist κ sizeBound C msg).support,
      ProbComp.eval ((auxMsgs.map fun m => (⟨κ, (decPKFEView v).mpk, m⟩ : FEEncInput)).mapM
        fun x => E.enc x.secParam x.key x.msg) =
      (Cslib.BitString.uniformList len).map
        (evalAux (auxMsgs.map fun m => (⟨κ, (decPKFEView v).mpk, m⟩ : FEEncInput)))) :
    E.toCompactSKFE.viewDist κ sizeBound C msg auxMsgs =
      (Cslib.BitString.uniformList len).bind fun coins =>
        (E.viewDist κ sizeBound C msg).map (postSKFEView evalAux κ auxMsgs coins) := by
  refine Eq.trans ?_ (PMF.bind_comm (E.viewDist κ sizeBound C msg) _ _)
  simp only [CompactSKFE.viewDist, viewDist, toCompactSKFE, pmf_norm,
    decMasterKeyPair_encMasterKeyPair]
  refine PMF.bind_congr_on_support _ _ _ fun kp hkp => PMF.bind_congr_on_support _ _ _ fun sk hsk =>
    PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  have hlaw' := hlaw (encPKFEView ⟨kp.mpk, sk, ct⟩) (by
    simp only [viewDist, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_map_iff,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨⟨kp.mpk, sk, ct⟩, ⟨kp, hkp, sk, hsk, ct, hct, rfl⟩, rfl⟩)
  simp only [decPKFEView_encPKFEView, List.mapM_map, Function.comp_def] at hlaw'
  rw [hlaw', PMF.bind_map]
  simp only [postSKFEView, decPKFEView_encPKFEView, Function.comp_def]

private theorem multiCT_post_circuit_family
    {evalAux : List FEEncInput → List Bool → List (List Bool)}
    (heval : ComputableInPolyTime (fun p : List FEEncInput × List Bool => evalAux p.1 p.2)
      (encProd (encList encFEEncInput) encBits) (encList encBits)) :
    let encAux := encProd (encProd encUnary (encList encBits)) encBits
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ (κ : ℕ) (auxMsgs : List (List Bool)) (coins : List Bool) (w₁ w₂ : ℕ),
        ∃ F : Circuit signature (2 * w₁ + 1) (2 * w₂ + 1),
          F.size ≤ p ((encAux ((κ, auxMsgs), coins)).length + (2 * w₁ + 1) + (2 * w₂ + 1)) ∧
          ∀ v : List Bool, v.length ≤ w₁ →
            F.eval interpretation (toFixedBitString w₁ v) =
              toFixedBitString w₂ (postSKFEView evalAux κ auxMsgs coins v) := by
  intro encAux
  have hF : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List Bool) × List Bool =>
      Cslib.Encoding.delimit
        (postSKFEView evalAux q.1.1.1 q.1.1.2 q.1.2 (Cslib.Encoding.undelimit q.2)))
      (encProd encAux encBits) encBits := by
    unfold postSKFEView decPKFEView
    polytime
  obtain ⟨p, hpPoly, hpMono, hp⟩ := exists_multiOutput_circuit_of_computableInPolyTime_aux hF
  refine ⟨p, hpPoly, hpMono, fun κ auxMsgs coins w₁ w₂ => ?_⟩
  obtain ⟨F, hFsize, hFeval⟩ := hp ((κ, auxMsgs), coins) (2 * w₁ + 1) (2 * w₂ + 1)
  exact ⟨F, hFsize, fun v hv => (hFeval (toFixedBitString w₁ v)).trans
    (congrArg (toFixedBitString w₂ ∘ postSKFEView evalAux κ auxMsgs coins)
      (undelimit_ofFn_toFixedBitString hv))⟩

/-- `CompactPKFE.toCompactSKFE` lifts 1-CT sub-exponential PK-FE IND security (with uniform
strict-PPT encryption) to full **multi-CT** sub-exponential SK-FE IND security. -/
theorem toCompactSKFE_isSubExpIND {E : CompactPKFE}
    (hEnc : IsPPTOn encFEEncInput encBits (fun x => E.enc x.secParam x.key x.msg))
    (h : E.IsSubExpIND) : E.toCompactSKFE.IsSubExpIND := by
  obtain ⟨d, hd, hsec⟩ := h
  obtain ⟨c, dC, evalAux, heval, hsupp, hlaw⟩ := hEnc.mapM.exists_total_seeded_evaluator
  obtain ⟨cL, dL, hlenAux⟩ := hEnc.mapM.length_le
  obtain ⟨p, hpPoly, hpMono, hcirc⟩ := multiCT_post_circuit_family heval
  refine ⟨d + 1, Nat.succ_pos d, fun sizeBound ch auxMsgs hPoly hAdm hAux => ?_⟩
  have hPolyBase := hPoly.mono (Eventually.of_forall fun κ => Nat.le_add_right _ _)
  obtain ⟨w, hw, -, hX, hY, hS⟩ := hsec sizeBound ch hPolyBase hAdm
  have hlenQ := hPoly.mono (Eventually.of_forall fun κ => Nat.le_add_left _ _)
  have hnumIn := hPolyBase.mono (Eventually.of_forall fun κ =>
    ((Nat.le_add_left _ _).trans (le_length_encMultiBoolCircuit _)).trans (Nat.le_add_left _ _))
  let inB κ := (auxMsgs κ).length * (2 * (2 * κ + 1 + (2 * w κ + 1 + (ch κ).circuit.numInputs)) + 1)
  let coinLen κ := c * (inB κ + 1) ^ dC
  let w₂ κ := 2 * w κ + 1 + (2 * w κ + 1 + cL * (inB κ + 1) ^ dL)
  let auxB κ := 2 * (2 * κ + 1 + (auxMsgs κ).length * (2 * (ch κ).circuit.numInputs + 1)) + 1 +
    coinLen κ + (2 * w κ + 1) + (2 * w₂ κ + 1)
  have hw₂Poly : PolynomiallyBounded w₂ := by fun_prop
  obtain ⟨C, k, hCk⟩ := polynomiallyBounded_iff_le.mp
    ((PolynomiallyBounded.const 2).mul (hpPoly.comp (g := auxB) (by fun_prop)))
  have hPostLe κ coins v (hv : v.length ≤ w κ) :
      (postSKFEView evalAux κ (auxMsgs κ) coins v).length ≤ w₂ κ := by
    have hfl := decPKFEView_field_lengths_le v
    have hcts := (hlenAux _ _ (hsupp _ coins)).trans (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left
      (Nat.add_le_add_right (length_encList_encFEEncInput_le κ (w κ) v _ hv (hAux κ)) 1) dL))
    simp only [postSKFEView, encSKFEView_apply, encSKFEViewFields, encProd_apply, encBits_apply,
      List.length_append, Cslib.Encoding.length_delimit, w₂, inB]
    omega
  have hEqV κ msg (hM : ∀ v ∈ (E.viewDist κ (sizeBound κ) (ch κ).circuit msg).support,
      v.length ≤ w κ) :=
    toCompactSKFE_viewDist_eq_bind_map (len := coinLen κ) fun v hv => hlaw _ _
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right
        (length_encList_encFEEncInput_le κ (w κ) v _ (hM v hv) (hAux κ)) 1) dC))
  have hSup {msg : ℕ → List Bool} (hM : ∀ κ v,
      v ∈ (E.viewDist κ (sizeBound κ) (ch κ).circuit (msg κ)).support → v.length ≤ w κ) κ bs
      (hbs : bs ∈ (E.toCompactSKFE.viewDist κ (sizeBound κ)
        (ch κ).circuit (msg κ) (auxMsgs κ)).support) : bs.length ≤ w₂ κ := by
    rw [hEqV κ (msg κ) (hM κ), PMF.mem_support_bind_iff] at hbs
    obtain ⟨coins, -, v, hv', rfl⟩ := by simpa only [PMF.mem_support_map_iff] using hbs
    exact hPostLe κ coins v (hM κ v hv')
  refine ⟨w₂, hw₂Poly, Nat.succ_pos d, hSup hX, hSup hY, ?_⟩
  filter_upwards [hS, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 1 1,
    (Nat.eventually_mul_pow_le_two_pow_nthRoot hd C k).mono fun κ h => (hCk κ).trans h]
    with κ hκ hsh hbig m hm
  have hroot := (Nat.le_nthRoot_iff hd.ne').2 (by simpa only [one_mul] using hsh m hm)
  have h2m : 2 * 2 ^ m ≤ 2 ^ Nat.nthRoot d κ :=
    (pow_succ' 2 m).symm.le.trans (Nat.pow_le_pow_right (by omega) hroot)
  rw [hEqV κ _ (hX κ), hEqV κ _ (hY κ)]
  refine CircuitIndistinguishableAt.bind_of_support _ _ _ fun coins hcoins => ?_
  obtain ⟨F, hFsize, hFeval⟩ := hcirc κ (auxMsgs κ) coins (w κ) (w₂ κ)
  have hFbig : F.size ≤ p (auxB κ) := hFsize.trans (hpMono (by
    simp only [encProd_apply, encUnary_apply, encBits_apply, List.length_append,
      Cslib.Encoding.length_delimit, List.length_replicate,
      Cslib.BitString.length_of_mem_support_uniformList hcoins,
      length_encList_of_forall encBits (auxMsgs κ) (hAux κ), auxB]
    omega))
  have herr : ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := inv_anti₀ (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : m ≤ Nat.nthRoot d κ))
  exact ((hκ (Nat.nthRoot d κ) (Nat.pow_nthRoot_le (.inl hd.ne'))).mono (by omega) herr).map_circuit
    F hFbig (fun v hv => hPostLe κ coins v (hX κ v hv)) (fun v hv => hPostLe κ coins v (hY κ v hv))
    (fun v hv => hFeval v (hX κ v hv)) (fun v hv => hFeval v (hY κ v hv))
end CompactPKFE

end Cslib.Crypto.Obfuscation.FE
