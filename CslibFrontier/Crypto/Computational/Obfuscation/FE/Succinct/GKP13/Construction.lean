/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.Construction
public import CslibFrontier.Crypto.Computational.GGM.Evaluation
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Succinct.GKP13.DecryptionGarble
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Succinct.GKP13.PolicyCircuits
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Primitives.PRG.NC0

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.EncryptOfVal
import CslibFrontier.Crypto.Primitives.Garbling.FoundationsAsymptotic
import CslibFrontier.Crypto.Primitives.Garbling.SubExp
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# GKP+13 Succinct 1-Key PK-FE Construction, Uniform PPT, Compactness, and Exact Correctness

This module formalizes the Goldwasser-Kalai-Popa-Vaikuntanathan-Zeldovich (`GKP+13`, STOC 2013)
succinct 1-key public-key functional encryption (PK-FE) construction for bounded-depth multi-output
De Morgan circuits `MultiBoolCircuit`, combining:
* `BGG14` KP-ABE (`CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Construction.lean`),
* `PrimeGSW` leveled FHE (`CslibFrontier/Crypto/Computational/Homomorphic/PrimeGSW/Basic.lean`)
  with its certified `NC^1` decryption circuit compiled into the secret-independent BHR12 topology
  `decValidCircuit` / `decValidTopo`
  (`CslibFrontier/Crypto/Computational/Obfuscation/FE/Succinct/GKP13/DecryptionGarble.lean`),
* Point-and-permute Yao garbled circuits (`PointPermute.scheme (GGM.eval prg.doublingWord)`), and
* Tagged single-instance BGG+14 policy circuits `policyCircuit`
  (`CslibFrontier/Crypto/Computational/Obfuscation/FE/Succinct/GKP13/PolicyCircuits.lean`).

Explicit encryption-time bounds (`ComputesInTimeOn`) and full 1-key selective SIM/IND security are
left to follow-up work (planned `EncTime` and `Security` modules).

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.GKP13.GKP13Params`, `GKP13Params.encCompact`, `GKP13Params.enc`,
  `GKP13Params.WellFormed`: scheme parameter bundle with both compact (binary `outLen`) and unary
  encodings.
* `Cslib.Crypto.Obfuscation.FE.GKP13.GKP13Sk`, `GKP13OutputCt`, `GKP13Ct`: function secret keys
  and ciphertexts (master keys reuse `BGG14Mpk` and `BGG14Msk` directly).
* `Cslib.Crypto.Obfuscation.FE.GKP13.KeyGenInput`, `EncInput` (`encCompact`, `enc`),
  `EncShared`, `DecInput`: runtime input structures with framing encodings.
* `Cslib.Crypto.Obfuscation.FE.GKP13.setup`, `keyGen`, `encBase`, `encOneOutput`, `enc`,
  `decOneOutput`, `dec`: full GKP+13 PK-FE algorithms.
* `Cslib.Crypto.Obfuscation.FE.GKP13.garbledFnLen`, `outputCtMaxLen`, `ctMaxLen`: explicit
  ciphertext length bounds independent of circuit size `S`, where `ctMaxLen P` is the positive
  base FHE-ciphertext framing term (retained when `P.outLen = 0`) plus `P.outLen` times the
  per-output term `2 * outputCtMaxLen P + 1` evaluated at the supplied parameters (see
  `polynomiallyBounded_ctMaxLen` for the checked polynomial bound in the encoded parameters).

## Main results

* `Cslib.Crypto.Obfuscation.FE.GKP13.isPPTOn_setup_compact`, `isPPTOn_setup`, `isPPTOn_keyGen`,
  `isPPTOn_encBase_compact`, `isPPTOn_encOneOutput_compact`, `isPPTOn_enc`,
  `computableInPolyTime_dec`: uniform strict-PPT and polynomial-time efficiency certificates.
* `Cslib.Crypto.Obfuscation.FE.GKP13.length_encOutputCt_le`, `length_encCt_le`,
  `polynomiallyBounded_garbledFnLen`, `polynomiallyBounded_ctMaxLen`: succinct ciphertext length
  independent of circuit size `S`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.decrypt_correct`: exact zero-error decryption
  `dec prg sk ct = C.evalList msg` for all bounded-depth multi-output circuits `C`.

## References

* S. Goldwasser, Y. Kalai, R. A. Popa, V. Vaikuntanathan, and N. Zeldovich, *Reusable Garbled
  Circuits and Succinct Functional Encryption*, STOC 2013 (ePrint 2012/733; bibliographic
  background; exact section/lemma locators are not audited here).
* Builds natively on `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, `origin/main` commit `bc35376e4625ddece4e44cce147c862fe533ccef`):
  `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Construction.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/EncryptOfVal.lean`,
  `CslibFrontier/Crypto/Computational/GGM/Evaluation.lean`,
  `CslibFrontier/Crypto/Computational/Homomorphic/PrimeGSW/Basic.lean`,
  `CslibFrontier/Crypto/Primitives/Garbling/PointPermute.lean`,
  `CslibFrontier/Crypto/Primitives/Garbling/SubExp.lean`,
  `CslibFrontier/Crypto/Primitives/PRG/NC0.lean`,
  `CslibFrontier/Crypto/Computational/Obfuscation/FE/Succinct/GKP13/PolicyCircuits.lean`,
  `CslibFrontier/Crypto/Computational/Obfuscation/FE/Succinct/GKP13/DecryptionGarble.lean`, and
  `CslibFrontier/Languages/Probabilistic/Traverse.lean` (Samuel Schlesinger), and
  `CslibFrontier/Crypto/Primitives/Garbling/FoundationsAsymptotic.lean`
  (Samuel Schlesinger, Phillipp Schoppmann).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.GKP13

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open Cslib.Crypto Cslib.Crypto.AdvancedEnc Cslib.Crypto.Homomorphic
open Cslib.Crypto.AdvancedEnc.BGG14 (BGG14Params BGG14Mpk BGG14Msk BGG14Sk BGG14Ct boolCircuit1Enc)
open Cslib.Crypto.Homomorphic.PrimeGSW (bitWidth rows secretWidth ciphertextWidth
  computableInPolyTime_ciphertextWidth)
open Cslib.Crypto.Garbling Cslib.Crypto.Garbling.PointPermute
open Cslib.Crypto.Obfuscation.FE Turing.MultiTapeTM
open scoped BGG14.BGG14Params BGG14.BGG14Mpk BGG14.BGG14Msk BGG14.BGG14Sk BGG14.BGG14Ct

/-! ### 1. Parameters, keys, ciphertexts, and runtime inputs -/

/-- Parameter bundle for GKP+13 succinct 1-key PK-FE for depth-`<= maxDepth`, `msgLen`-input,
`outLen`-output De Morgan circuits. -/
structure GKP13Params where
  /-- Underlying BGG+14 KP-ABE parameter bundle. -/
  abe : BGG14Params
  /-- PrimeGSW LWE secret dimension `k_F` (unary). -/
  fheK : ℕ
  /-- PrimeGSW public-key row count `m_F` (unary). -/
  fheM : ℕ
  /-- PrimeGSW prime modulus `p_F` (binary). -/
  fheP : ℕ
  /-- PrimeGSW uniform-sampling extra bit precision (unary). -/
  fhePrec : ℕ
  /-- Garbled-circuit security parameter `k_GC` (unary). -/
  gcK : ℕ
  /-- Message bit length `l` (unary). -/
  msgLen : ℕ
  /-- Circuit output bit length `outLen` (binary in `encCompact`, unary in `enc`). -/
  outLen : ℕ
  /-- Supported De Morgan circuit depth bound `D` (unary). -/
  maxDepth : ℕ
  deriving DecidableEq, Repr

namespace GKP13Params

/-- Compact framing encoding of `GKP13Params` with `outLen` encoded in binary (`encNat`), so its
length is logarithmic in `outLen` and independent of circuit size `S`. -/
enc_structure encCompact : GKP13Params where
  abe : BGG14Params.enc, fheK : encUnary, fheM : encUnary, fheP : encNat,
  fhePrec : encUnary, gcK : encUnary, msgLen : encUnary, outLen : encNat, maxDepth : encUnary

/-- Standard framing encoding of `GKP13Params` with `outLen` encoded in unary (`encUnary`). -/
enc_structure enc : GKP13Params where
  abe : BGG14Params.enc, fheK : encUnary, fheM : encUnary, fheP : encNat,
  fhePrec : encUnary, gcK : encUnary, msgLen : encUnary, outLen : encUnary, maxDepth : encUnary

/-- Well-formedness linking the BGG+14 attribute length and depth cap to the tagged FHE evaluation
policy circuits, together with `2 <= fheP` and `0 < gcK`. -/
structure WellFormed (P : GKP13Params) : Prop where
  /-- BGG+14 attribute length matches `attrLen P.fheK P.fheP P.msgLen P.outLen`. -/
  abe_attrLen : P.abe.attrLen = attrLen P.fheK P.fheP P.msgLen P.outLen
  /-- BGG+14 circuit depth bound matches `policyMaxDepth P.fheK P.fheP P.outLen P.maxDepth`. -/
  abe_maxDepth : P.abe.maxDepth = policyMaxDepth P.fheK P.fheP P.outLen P.maxDepth
  /-- PrimeGSW modulus is at least `2`, ensuring `decInLen P.fheK P.fheP = ciphertextWidth`. -/
  two_le_fheP : 2 ≤ P.fheP
  /-- Garbling security parameter is positive. -/
  pos_gcK : 0 < P.gcK

end GKP13Params

open scoped GKP13Params

/-- GKP+13 function secret key for a multi-output circuit `C`, carrying `2 * outLen * cW` BGG+14
secret keys indexed by `o * (2 * cW) + 2 * j + b.toNat`. -/
structure GKP13Sk where
  /-- Multi-output De Morgan circuit `C`. -/
  circuit : MultiBoolCircuit
  /-- Number of output bits `outLen` (unary). -/
  outLen : ℕ
  /-- PrimeGSW secret dimension `k_F` (unary). -/
  fheK : ℕ
  /-- PrimeGSW prime modulus `p_F` (binary). -/
  fheP : ℕ
  /-- Garbled-circuit security parameter `k_GC` (unary). -/
  gcK : ℕ
  /-- Flattened list of BGG+14 secret keys for `policyCircuit P.fheK P.fheP P.outLen C o j b`. -/
  abeKeys : List BGG14Sk

namespace GKP13Sk

/-- Framing encoding of `GKP13Sk`. -/
enc_structure enc : GKP13Sk where
  circuit : encMultiBoolCircuit, outLen : encUnary, fheK : encUnary, fheP : encNat,
  gcK : encUnary, abeKeys : (encList BGG14Sk.enc)

end GKP13Sk

open scoped GKP13Sk

/-- Per-output ciphertext block: one garbled `PrimeGSW` decryption circuit `(F_o, d_o)` plus
`2 * cW * (gcK + 2)` BGG+14 ciphertexts encrypting all wire-label bits. -/
structure GKP13OutputCt where
  /-- Garbled decryption circuit `F_o`. -/
  garbledFn : List Bool
  /-- Garbled decoding information `d_o`. -/
  decInfo : List Bool
  /-- BGG+14 ciphertexts encrypting each bit of `e_o`, indexed by
  `(2 * j + b.toNat) * (gcK + 2) + t`. -/
  labelCts : List BGG14Ct
  deriving DecidableEq, Repr

namespace GKP13OutputCt

/-- Framing encoding of `GKP13OutputCt`. -/
enc_structure enc : GKP13OutputCt where
  garbledFn : encBits, decInfo : encBits, labelCts : (encList BGG14Ct.enc)

end GKP13OutputCt

open scoped GKP13OutputCt

/-- GKP+13 ciphertext: fresh `PrimeGSW` encryptions of the message bits together with one
`GKP13OutputCt` per circuit output bit. -/
structure GKP13Ct where
  /-- Fresh `PrimeGSW` ciphertexts encrypting the message bits `msg`. -/
  fheCts : List (List Bool)
  /-- Per-output garbled-decryption ciphertext blocks `outputCts[o]` for `o < outLen`. -/
  outputCts : List GKP13OutputCt
  deriving DecidableEq, Repr

namespace GKP13Ct

/-- Framing encoding of `GKP13Ct`. -/
enc_structure enc : GKP13Ct where
  fheCts : (encList encBits), outputCts : (encList GKP13OutputCt.enc)

end GKP13Ct

open scoped GKP13Ct

/-- Runtime input bundle for `keyGen`. -/
structure KeyGenInput where
  /-- GKP+13 parameter bundle. -/
  params : GKP13Params
  /-- Master secret key. -/
  msk : BGG14Msk
  /-- Target multi-output circuit. -/
  circuit : MultiBoolCircuit

namespace KeyGenInput

/-- Framing encoding of `KeyGenInput`. -/
enc_structure enc : KeyGenInput where
  params : GKP13Params.enc, msk : BGG14Msk.enc, circuit : encMultiBoolCircuit

end KeyGenInput

open scoped KeyGenInput

/-- Runtime input bundle for `enc`. -/
structure EncInput where
  /-- GKP+13 parameter bundle. -/
  params : GKP13Params
  /-- Master public key. -/
  mpk : BGG14Mpk
  /-- Plaintext message bit string `msg`. -/
  msg : List Bool
  deriving DecidableEq, Repr

namespace EncInput

/-- Compact framing encoding of `EncInput` with `params.outLen` in binary (`encCompact`), so its
length is `poly(λ, l, D, log outLen)`, independent of circuit size `S`. -/
enc_structure encCompact : EncInput where
  params : GKP13Params.encCompact, mpk : BGG14Mpk.enc, msg : encBits

/-- Standard framing encoding of `EncInput` with `params.outLen` in unary. -/
enc_structure enc : EncInput where
  params : GKP13Params.enc, mpk : BGG14Mpk.enc, msg : encBits

end EncInput

open scoped EncInput

/-- Shared state passed from `encBase` to each per-output encryption call `encOneOutput`. -/
structure EncShared (α : Type) where
  /-- Compact input handle `a : α`. -/
  input : α
  /-- Fresh `PrimeGSW` secret key word. -/
  skFhe : List Bool
  /-- Fresh `PrimeGSW` ciphertexts encrypting `msg`. -/
  fheCts : List (List Bool)

/-- Framing encoding of `EncShared α` parameterized by `e : α ↪ List Bool`. -/
@[expose] def encShared {α : Type} (e : α ↪ List Bool) : EncShared α ↪ List Bool :=
  ⟨fun s => encProd e (encProd encBits (encList encBits)) (s.input, (s.skFhe, s.fheCts)),
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
      have hp := (encProd e (encProd encBits (encList encBits))).injective h
      cases hp
      rfl⟩

/-- Runtime input bundle for `dec`. -/
structure DecInput where
  /-- Function secret key `sk_C`. -/
  sk : GKP13Sk
  /-- Ciphertext `ct`. -/
  ct : GKP13Ct

namespace DecInput

/-- Framing encoding of `DecInput`. -/
enc_structure enc : DecInput where
  sk : GKP13Sk.enc, ct : GKP13Ct.enc

end DecInput

open scoped DecInput

/-! ### 2. GKP+13 PK-FE algorithms -/

/-- GKP+13 master setup: generates a single BGG+14 KP-ABE master key pair `(mpk, msk)`. -/
@[expose] noncomputable def setup (P : GKP13Params) : ProbComp (BGG14Mpk × BGG14Msk) :=
  BGG14.setup P.abe

/-- GKP+13 key generation for a multi-output circuit `C`: issues `2 * P.outLen * cW` BGG+14 secret
keys for the tagged homomorphic-evaluation policies `policyCircuit P.fheK P.fheP P.outLen C o j b`.
-/
@[expose] noncomputable def keyGen (P : GKP13Params) (msk : BGG14Msk) (C : MultiBoolCircuit) :
    ProbComp GKP13Sk := do
  let cW := ciphertextWidth P.fheK P.fheP
  let abeKeys ← (List.range (P.outLen * (2 * cW))).mapM fun idx =>
    let o := idx / (2 * cW)
    let rem := idx % (2 * cW)
    let j := rem / 2
    let b := decide (rem % 2 = 1)
    BGG14.keyGen P.abe msk ⟨_, policyCircuit P.fheK P.fheP P.outLen C o j b⟩
  return ⟨C, P.outLen, P.fheK, P.fheP, P.gcK, abeKeys⟩

/-- Shared first stage of GKP+13 encryption: samples a fresh `PrimeGSW` key pair `(pkFhe, skFhe)`
and encrypts each message bit under `pkFhe`, returning `(skFhe, fheCts)`. -/
@[expose] noncomputable def encBase (P : GKP13Params) (fheNoise : ProbComp (ZMod P.fheP))
    (msg : List Bool) : ProbComp (List Bool × List (List Bool)) := do
  let (pkFhe, skFhe) ← PrimeGSW.keyGenSerialized P.fheK P.fheM P.fheP P.fhePrec fheNoise
  let fheCts ← msg.mapM fun b => PrimeGSW.encryptSerialized P.fheK P.fheM P.fheP pkFhe b
  return (skFhe, fheCts)

/-- Single-output stage of GKP+13 encryption for output index `o`: garbles
`decValidCircuit P.fheK P.fheP skFhe` via `PointPermute.scheme (GGM.eval prg.doublingWord)` and
BGG+14-encrypts all `2 * cW * (P.gcK + 2)` wire-label bits under the tagged attributes
`attrBits P.fheK P.fheP P.msgLen P.outLen fheCts o j b`. -/
@[expose] noncomputable def encOneOutput (P : GKP13Params)
    (abeNoise : ProbComp (ZMod P.abe.modulus)) (prg : PRG.NC0PRGFamily)
    (mpk : BGG14Mpk) (skFhe : List Bool) (fheCts : List (List Bool)) (o : ℕ) :
    ProbComp GKP13OutputCt := do
  let f := decValidCircuit P.fheK P.fheP skFhe
  let g ← (PointPermute.scheme (GGM.eval prg.doublingWord)).garble P.gcK f
  let cW := ciphertextWidth P.fheK P.fheP
  let lblLen := P.gcK + 2
  let labelCts ← (List.range (2 * cW * lblLen)).mapM fun idx =>
    let slot := idx / lblLen
    let j := slot / 2
    let b := decide (slot % 2 = 1)
    let t := idx % lblLen
    let bit := g.encInfo.getD (slot * lblLen + t) false
    let attrs := attrBits P.fheK P.fheP P.msgLen P.outLen fheCts o j b
    BGG14.encrypt P.abe abeNoise mpk attrs bit
  return ⟨g.fn, g.decInfo, labelCts⟩

/-- GKP+13 encryption of `msg` under `mpk`, parameterized by the BGG+14 and `PrimeGSW` noise
samplers and the `NC^0` PRG family `prg`. -/
@[expose] noncomputable def enc (P : GKP13Params)
    (abeNoise : ProbComp (ZMod P.abe.modulus)) (fheNoise : ProbComp (ZMod P.fheP))
    (prg : PRG.NC0PRGFamily) (mpk : BGG14Mpk) (msg : List Bool) : ProbComp GKP13Ct := do
  let (skFhe, fheCts) ← encBase P fheNoise msg
  let outputCts ← (List.range P.outLen).mapM (encOneOutput P abeNoise prg mpk skFhe fheCts)
  return ⟨fheCts, outputCts⟩

/-- Deterministic single-output GKP+13 decryption for output wire `o`: homomorphically evaluates
output `o` of `sk.circuit` on `ct.fheCts`, decrypts the active wire labels via `BGG14.decrypt`,
and evaluates and decodes the garbled decryption circuit. -/
@[expose] def decOneOutput (prg : PRG.NC0PRGFamily) (sk : GKP13Sk) (ct : GKP13Ct) (o : ℕ) :
    Bool :=
  let cW := ciphertextWidth sk.fheK sk.fheP
  let lblLen := sk.gcK + 2
  let cEval := fheEvalOut sk.fheK sk.fheP sk.circuit o ct.fheCts
  let outCt := ct.outputCts.getD o ⟨[], [], []⟩
  let inputLabels : List Bool :=
    ((List.range cW).map fun j =>
      let b := cEval.getD j false
      let slot := 2 * j + b.toNat
      let abeSk := sk.abeKeys.getD (o * (2 * cW) + slot)
        ⟨⟨0, falseWordCircuit 0 1⟩, [], [], 0, 0, 0, 0⟩
      (List.range lblLen).map fun t =>
        let abeCt := outCt.labelCts.getD (slot * lblLen + t) ⟨[], [], [], 0⟩
        (BGG14.decrypt abeSk abeCt).getD false).flatten
  let Y := PointPermute.evalWord (GGM.eval prg.doublingWord) outCt.garbledFn inputLabels
  ((PointPermute.decodeWord outCt.decInfo Y).getD []).getD 0 false

/-- Deterministic GKP+13 decryption recovering all `sk.outLen` output bits. -/
@[expose] def dec (prg : PRG.NC0PRGFamily) (sk : GKP13Sk) (ct : GKP13Ct) : List Bool :=
  (List.range sk.outLen).map (decOneOutput prg sk ct)

/-! ### 3. Uniform strict-PPT and polynomial-time certificates -/

section Efficiency

open ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool}

/-- `setup` runs in uniform strict PPT on compact parameters (`outLen` in binary). -/
@[program_certificate]
theorem isPPTOn_setup_compact :
    IsPPTOn GKP13Params.encCompact (encProd BGG14Mpk.enc BGG14Msk.enc) setup :=
  BGG14.isPPTOn_setup.preprocess (GKP13Params.encCompact_abe_polyTime id')

/-- `setup` runs in uniform strict PPT on standard parameters (`outLen` in unary). -/
@[program_certificate]
theorem isPPTOn_setup :
    IsPPTOn GKP13Params.enc (encProd BGG14Mpk.enc BGG14Msk.enc) setup :=
  BGG14.isPPTOn_setup.preprocess (GKP13Params.enc_abe_polyTime id')

private theorem computableInPolyTime_modTwoBit {f : α → ℕ}
    (hf : ComputableInPolyTime f e encNat) :
    ComputableInPolyTime (fun a => decide (f a % 2 = 1)) e encBool :=
  (binary_le' (const 1) (binary_mod' hf (const 2))).of_enc_eq fun a => by
    apply congrArg encBool
    exact decide_eq_decide.mpr (by omega)

/-- Projecting `EncShared.input` is computable in polynomial time under `encShared`. -/
@[fun_prop]
theorem encShared_input_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → EncShared α}
    (hf : ComputableInPolyTime f encIn (encShared e)) :
    ComputableInPolyTime (fun x => (f x).input) encIn e :=
  (fst e (encProd encBits (encList encBits))).comp (hf.of_enc_eq fun _ => rfl)

/-- Projecting `EncShared.skFhe` is computable in polynomial time under `encShared`. -/
@[fun_prop]
theorem encShared_skFhe_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → EncShared α}
    (hf : ComputableInPolyTime f encIn (encShared e)) :
    ComputableInPolyTime (fun x => (f x).skFhe) encIn encBits :=
  (fst encBits (encList encBits)).comp
    ((snd e (encProd encBits (encList encBits))).comp (hf.of_enc_eq fun _ => rfl))

/-- Projecting `EncShared.fheCts` is computable in polynomial time under `encShared`. -/
@[fun_prop]
theorem encShared_fheCts_polyTime {γ : Type} {encIn : γ ↪ List Bool} {f : γ → EncShared α}
    (hf : ComputableInPolyTime f encIn (encShared e)) :
    ComputableInPolyTime (fun x => (f x).fheCts) encIn (encList encBits) :=
  (snd encBits (encList encBits)).comp
    ((snd e (encProd encBits (encList encBits))).comp (hf.of_enc_eq fun _ => rfl))

private theorem computableInPolyTime_keyGenPolicy :
    ComputableInPolyTime
      (fun q : KeyGenInput × ℕ =>
        let cW := ciphertextWidth q.1.params.fheK q.1.params.fheP
        let o := q.2 / (2 * cW)
        let rem := q.2 % (2 * cW)
        (⟨attrLen q.1.params.fheK q.1.params.fheP q.1.circuit.numInputs q.1.params.outLen,
          policyCircuit q.1.params.fheK q.1.params.fheP q.1.params.outLen q.1.circuit o
            (rem / 2) (decide (rem % 2 = 1))⟩ : Σ ℓ, Circuit signature ℓ 1))
      (encProd KeyGenInput.enc encUnary) boolCircuit1Enc := by
  let encQ := encProd KeyGenInput.enc encUnary
  have hinp := fst KeyGenInput.enc encUnary
  have hP := KeyGenInput.enc_params_polyTime hinp
  have hk := GKP13Params.enc_fheK_polyTime hP
  have hp := GKP13Params.enc_fheP_polyTime hP
  have h2cW : ComputableInPolyTime (fun q : KeyGenInput × ℕ =>
      2 * ciphertextWidth q.1.params.fheK q.1.params.fheP) encQ encNat := by
    have _ := computableInPolyTime_ciphertextWidth hk hp
    exact unary_to_binary.comp (by polytime)
  have hidxB := unary_to_binary.comp (snd KeyGenInput.enc encUnary)
  have hremB := binary_mod' hidxB h2cW
  exact (computableInPolyTime_policyCircuit hk hp
    (unary_to_binary.comp (GKP13Params.enc_outLen_polyTime hP))
    (KeyGenInput.enc_circuit_polyTime hinp) (binary_div' hidxB h2cW)
    (binary_div' hremB (const 2)) (computableInPolyTime_modTwoBit hremB)).of_enc_eq fun _ => rfl

/-- `keyGen` runs in uniform strict PPT on `KeyGenInput.enc`. -/
@[program_certificate]
theorem isPPTOn_keyGen :
    IsPPTOn KeyGenInput.enc GKP13Sk.enc (fun inp => keyGen inp.params inp.msk inp.circuit) := by
  let encQ := encProd KeyGenInput.enc encUnary
  have hinp := fst KeyGenInput.enc encUnary
  have hP := KeyGenInput.enc_params_polyTime hinp
  have hstep : IsPPTOn encQ BGG14Sk.enc
      (fun q =>
        let cW := ciphertextWidth q.1.params.fheK q.1.params.fheP
        let o := q.2 / (2 * cW)
        let rem := q.2 % (2 * cW)
        BGG14.keyGen q.1.params.abe q.1.msk
          ⟨attrLen q.1.params.fheK q.1.params.fheP q.1.circuit.numInputs q.1.params.outLen,
            policyCircuit q.1.params.fheK q.1.params.fheP q.1.params.outLen q.1.circuit o
              (rem / 2) (decide (rem % 2 = 1))⟩) :=
    BGG14.isPPTOn_keyGen.preprocess (BGG14.KeyGenInput.enc_mk_polyTime
      (GKP13Params.enc_abe_polyTime hP) (KeyGenInput.enc_msk_polyTime hinp)
      computableInPolyTime_keyGenPolicy)
  have hlenU : ComputableInPolyTime
      (fun inp : KeyGenInput =>
        inp.params.outLen * (2 * ciphertextWidth inp.params.fheK inp.params.fheP))
      KeyGenInput.enc encUnary := by
    have hP0 := KeyGenInput.enc_params_polyTime id'
    have _ := GKP13Params.enc_outLen_polyTime hP0
    have _ := computableInPolyTime_ciphertextWidth
      (GKP13Params.enc_fheK_polyTime hP0) (GKP13Params.enc_fheP_polyTime hP0)
    polytime
  have hmap := IsPPTOn.mapMWith (element := encUnary) (output := BGG14Sk.enc)
    (program := fun (inp : KeyGenInput) (idx : ℕ) =>
      let cW := ciphertextWidth inp.params.fheK inp.params.fheP
      let o := idx / (2 * cW)
      let rem := idx % (2 * cW)
      BGG14.keyGen inp.params.abe inp.msk
        ⟨attrLen inp.params.fheK inp.params.fheP inp.circuit.numInputs inp.params.outLen,
          policyCircuit inp.params.fheK inp.params.fheP inp.params.outLen inp.circuit o
            (rem / 2) (decide (rem % 2 = 1))⟩)
    hstep (range.comp hlenU)
  have hmk : ComputableInPolyTime
      (fun p : KeyGenInput × List BGG14Sk =>
        GKP13Sk.mk p.1.circuit p.1.params.outLen p.1.params.fheK p.1.params.fheP p.1.params.gcK p.2)
      (encProd KeyGenInput.enc (encList BGG14Sk.enc)) GKP13Sk.enc := by
    have h1 := fst KeyGenInput.enc (encList BGG14Sk.enc)
    have hP1 := KeyGenInput.enc_params_polyTime h1
    exact GKP13Sk.enc_mk_polyTime (KeyGenInput.enc_circuit_polyTime h1)
      (GKP13Params.enc_outLen_polyTime hP1) (GKP13Params.enc_fheK_polyTime hP1)
      (GKP13Params.enc_fheP_polyTime hP1) (GKP13Params.enc_gcK_polyTime hP1)
      (snd KeyGenInput.enc (encList BGG14Sk.enc))
  refine (hmap.keep_input.map hmk).congr fun inp => ?_
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

private theorem isPPTOn_gswKeyGen_of_val {k m p prec : α → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hm : ComputableInPolyTime m e encUnary)
    (hp : ComputableInPolyTime p e encNat) (hprec : ComputableInPolyTime prec e encUnary)
    {fheNoise : (a : α) → ProbComp (ZMod (p a))}
    (hval : IsPPTOn e encNat (fun a => ZMod.val <$> fheNoise a)) :
    IsPPTOn e (encProd encBits encBits)
      (fun a => PrimeGSW.keyGenSerialized (k a) (m a) (p a) (prec a) (fheNoise a)) := by
  have _ := @isPPTOn_sampleModNat
  realize_ppt [PrimeGSW.keyGenSerialized]

/-- `encBase` runs in uniform strict PPT on compact inputs (`outLen` in binary). -/
theorem isPPTOn_encBase_compact {inp : α → EncInput}
    (hinp : ComputableInPolyTime inp e EncInput.encCompact)
    {fheNoise : (a : α) → ProbComp (ZMod (inp a).params.fheP)}
    (hfhe : IsPPTOn e encNat (fun a => ZMod.val <$> fheNoise a)) :
    IsPPTOn e (encProd encBits (encList encBits))
      (fun a => encBase (inp a).params (fheNoise a) (inp a).msg) := by
  let encKS := encProd e (encProd encBits encBits)
  have hP := EncInput.encCompact_params_polyTime hinp
  have hkg := isPPTOn_gswKeyGen_of_val (GKP13Params.encCompact_fheK_polyTime hP)
    (GKP13Params.encCompact_fheM_polyTime hP) (GKP13Params.encCompact_fheP_polyTime hP)
    (GKP13Params.encCompact_fhePrec_polyTime hP) hfhe
  have haM : ComputableInPolyTime (fun p : (α × (List Bool × List Bool)) × Bool => p.1.1)
      (encProd encKS encBool) e := (fst e (encProd encBits encBits)).comp (fst encKS encBool)
  have hpkM : ComputableInPolyTime (fun p : (α × (List Bool × List Bool)) × Bool => p.1.2.1)
      (encProd encKS encBool) encBits :=
    (fst encBits encBits).comp ((snd e (encProd encBits encBits)).comp (fst encKS encBool))
  have hPM := hP.comp haM
  have henc : IsPPTOn (encProd encKS encBool) encBits
      (fun p => PrimeGSW.encryptSerialized (inp p.1.1).params.fheK (inp p.1.1).params.fheM
        (inp p.1.1).params.fheP p.1.2.1 p.2) :=
    PrimeGSW.isPPTOn_encryptSerialized (GKP13Params.encCompact_fheK_polyTime hPM)
      (GKP13Params.encCompact_fheM_polyTime hPM) (GKP13Params.encCompact_fheP_polyTime hPM)
      hpkM (snd encKS encBool)
  have hmsgKS : ComputableInPolyTime (fun p : α × (List Bool × List Bool) => (inp p.1).msg)
      encKS (encList encBool) :=
    bitsToList.comp ((EncInput.encCompact_msg_polyTime hinp).comp (fst e (encProd encBits encBits)))
  have hmap := IsPPTOn.mapMWith (element := encBool) (output := encBits)
    (program := fun (q : α × (List Bool × List Bool)) (μ : Bool) =>
      PrimeGSW.encryptSerialized (inp q.1).params.fheK (inp q.1).params.fheM
        (inp q.1).params.fheP q.2.1 μ)
    henc hmsgKS
  have hproj : ComputableInPolyTime
      (fun r : (α × (List Bool × List Bool)) × List (List Bool) => (r.1.2.2, r.2))
      (encProd encKS (encList encBits)) (encProd encBits (encList encBits)) :=
    ((snd encBits encBits).comp ((snd e (encProd encBits encBits)).comp
      (fst encKS (encList encBits)))).prod (snd encKS (encList encBits))
  refine ((hkg.keep_input.bind hmap.keep_input).map hproj).congr fun a => ?_
  simp only [encBase, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

private theorem computableInPolyTime_encLabelAttr {inp : α → EncInput}
    (hinp : ComputableInPolyTime inp e EncInput.encCompact) :
    ComputableInPolyTime
      (fun r : ((EncShared α × ℕ) × Scheme.Garbled) × ℕ =>
        let lblLen := (inp r.1.1.1.input).params.gcK + 2
        let slot := r.2 / lblLen
        attrBits (inp r.1.1.1.input).params.fheK (inp r.1.1.1.input).params.fheP
          (inp r.1.1.1.input).params.msgLen (inp r.1.1.1.input).params.outLen r.1.1.1.fheCts
          r.1.1.2 (slot / 2) (decide (slot % 2 = 1)))
      (encProd (encProd (encProd (encShared e) encNat) Scheme.encGarbled) encUnary) encBits := by
  let encQ := encProd (encShared e) encNat
  let encR := encProd (encProd encQ Scheme.encGarbled) encUnary
  have hq0 := (fst encQ Scheme.encGarbled).comp (fst (encProd encQ Scheme.encGarbled) encUnary)
  have hshR := (fst (encShared e) encNat).comp hq0
  have hPR := EncInput.encCompact_params_polyTime (hinp.comp (encShared_input_polyTime hshR))
  have hlblB : ComputableInPolyTime
      (fun r : ((EncShared α × ℕ) × Scheme.Garbled) × ℕ => (inp r.1.1.1.input).params.gcK + 2)
      encR encNat := by
    have _ := GKP13Params.encCompact_gcK_polyTime hPR
    exact unary_to_binary.comp (by polytime)
  have hslotB := binary_div' (unary_to_binary.comp (snd (encProd encQ Scheme.encGarbled) encUnary))
    hlblB
  exact computableInPolyTime_attrBits
    (GKP13Params.encCompact_fheK_polyTime hPR) (GKP13Params.encCompact_fheP_polyTime hPR)
    (GKP13Params.encCompact_msgLen_polyTime hPR) (GKP13Params.encCompact_outLen_polyTime hPR)
    (encShared_fheCts_polyTime hshR) ((snd (encShared e) encNat).comp hq0)
    (binary_div' hslotB (const 2)) (computableInPolyTime_modTwoBit hslotB)

private theorem isPPTOn_encOneOutput_labelCts {inp : α → EncInput}
    (hinp : ComputableInPolyTime inp e EncInput.encCompact)
    {abeNoise : (a : α) → ProbComp (ZMod (inp a).params.abe.modulus)}
    (habe : IsPPTOn e encNat (fun a => ZMod.val <$> abeNoise a)) :
    IsPPTOn (encProd (encProd (encShared e) encNat) Scheme.encGarbled) (encList BGG14Ct.enc)
      (fun p => (List.range (2 * ciphertextWidth (inp p.1.1.input).params.fheK
        (inp p.1.1.input).params.fheP * ((inp p.1.1.input).params.gcK + 2))).mapM fun idx =>
          let lblLen := (inp p.1.1.input).params.gcK + 2
          let slot := idx / lblLen
          BGG14.encrypt (inp p.1.1.input).params.abe (abeNoise p.1.1.input) (inp p.1.1.input).mpk
            (attrBits (inp p.1.1.input).params.fheK (inp p.1.1.input).params.fheP
              (inp p.1.1.input).params.msgLen (inp p.1.1.input).params.outLen p.1.1.fheCts p.1.2
              (slot / 2) (decide (slot % 2 = 1)))
            (p.2.encInfo.getD (slot * lblLen + idx % lblLen) false)) := by
  let encQ := encProd (encShared e) encNat
  let encP := encProd encQ Scheme.encGarbled
  have haP := encShared_input_polyTime
    ((fst (encShared e) encNat).comp (fst encQ Scheme.encGarbled))
  have hPP := EncInput.encCompact_params_polyTime (hinp.comp haP)
  have hqR := fst encP encUnary
  have hbgg := BGG14.isPPTOn_encrypt_of_val
    (BGG14.EncryptInput.enc_mk_polyTime
      (GKP13Params.encCompact_abe_polyTime (hPP.comp hqR))
      ((EncInput.encCompact_mpk_polyTime (hinp.comp haP)).comp hqR)
      (computableInPolyTime_encLabelAttr hinp)
      (bitsGetDWithInput
        (Scheme.encGarbled_encInfo_polyTime ((snd encQ Scheme.encGarbled).comp hqR))
        ((snd encP encUnary).of_enc_eq fun r =>
          congrArg encUnary (Nat.div_add_mod' r.2 ((inp r.1.1.1.input).params.gcK + 2)))
        false))
    (habe.preprocess (haP.comp hqR))
  refine hbgg.mapMWith (range.comp ?_)
  have _ := computableInPolyTime_ciphertextWidth
    (GKP13Params.encCompact_fheK_polyTime hPP) (GKP13Params.encCompact_fheP_polyTime hPP)
  have _ := GKP13Params.encCompact_gcK_polyTime hPP
  polytime

/-- `encOneOutput` runs in uniform strict PPT on compact shared state and binary output index `o`
(`encProd (encShared e) encNat`), so its time and coin budget are polynomial in the compact input
size `poly(λ, l, D, log outLen)` and independent of `S`. -/
theorem isPPTOn_encOneOutput_compact (prg : PRG.NC0PRGFamily) {inp : α → EncInput}
    (hinp : ComputableInPolyTime inp e EncInput.encCompact)
    {abeNoise : (a : α) → ProbComp (ZMod (inp a).params.abe.modulus)}
    (habe : IsPPTOn e encNat (fun a => ZMod.val <$> abeNoise a)) :
    IsPPTOn (encProd (encShared e) encNat) GKP13OutputCt.enc
      (fun q => encOneOutput (inp q.1.input).params (abeNoise q.1.input) prg
        (inp q.1.input).mpk q.1.skFhe q.1.fheCts q.2) := by
  let encQ := encProd (encShared e) encNat
  have hsh := fst (encShared e) encNat
  have hP := EncInput.encCompact_params_polyTime (hinp.comp (encShared_input_polyTime hsh))
  have hgarb := (Scheme.isPPTOn_garble (pointPermute_nc0_isEfficient prg)).preprocess
    ((GKP13Params.encCompact_gcK_polyTime hP).prod
      (computableInPolyTime_decValidCircuit (GKP13Params.encCompact_fheK_polyTime hP)
        (GKP13Params.encCompact_fheP_polyTime hP) (encShared_skFhe_polyTime hsh)))
  have hstep := hgarb.keep_input.bind (isPPTOn_encOneOutput_labelCts hinp habe).keep_input
  have hmk : ComputableInPolyTime
      (fun r : ((EncShared α × ℕ) × Scheme.Garbled) × List BGG14Ct =>
        GKP13OutputCt.mk r.1.2.fn r.1.2.decInfo r.2)
      (encProd (encProd encQ Scheme.encGarbled) (encList BGG14Ct.enc)) GKP13OutputCt.enc := by
    have hg := (snd encQ Scheme.encGarbled).comp
      (fst (encProd encQ Scheme.encGarbled) (encList BGG14Ct.enc))
    exact GKP13OutputCt.enc_mk_polyTime (Scheme.encGarbled_fn_polyTime hg)
      (Scheme.encGarbled_decInfo_polyTime hg)
      (snd (encProd encQ Scheme.encGarbled) (encList BGG14Ct.enc))
  refine (hstep.map hmk).congr fun q => ?_
  simp only [encOneOutput, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

/-- `enc` runs in uniform strict PPT on standard inputs `EncInput.enc` (`outLen` in unary). -/
theorem isPPTOn_enc (prg : PRG.NC0PRGFamily) {inp : α → EncInput}
    (hinp : ComputableInPolyTime inp e EncInput.enc)
    {abeNoise : (a : α) → ProbComp (ZMod (inp a).params.abe.modulus)}
    (habe : IsPPTOn e encNat (fun a => ZMod.val <$> abeNoise a))
    {fheNoise : (a : α) → ProbComp (ZMod (inp a).params.fheP)}
    (hfhe : IsPPTOn e encNat (fun a => ZMod.val <$> fheNoise a)) :
    IsPPTOn e GKP13Ct.enc
      (fun a => enc (inp a).params (abeNoise a) (fheNoise a) prg (inp a).mpk (inp a).msg) := by
  have hP := EncInput.enc_params_polyTime hinp
  have hPComp : ComputableInPolyTime (fun a => (inp a).params) e GKP13Params.encCompact :=
    GKP13Params.encCompact_mk_polyTime (GKP13Params.enc_abe_polyTime hP)
      (GKP13Params.enc_fheK_polyTime hP) (GKP13Params.enc_fheM_polyTime hP)
      (GKP13Params.enc_fheP_polyTime hP) (GKP13Params.enc_fhePrec_polyTime hP)
      (GKP13Params.enc_gcK_polyTime hP) (GKP13Params.enc_msgLen_polyTime hP)
      (unary_to_binary.comp (GKP13Params.enc_outLen_polyTime hP))
      (GKP13Params.enc_maxDepth_polyTime hP)
  have hinpComp := EncInput.encCompact_mk_polyTime hPComp (EncInput.enc_mpk_polyTime hinp)
    (EncInput.enc_msg_polyTime hinp)
  have hbase := isPPTOn_encBase_compact hinpComp hfhe
  have hsh : IsPPTOn e (encShared e)
      (fun a => (fun p => EncShared.mk a p.1 p.2) <$>
        encBase (inp a).params (fheNoise a) (inp a).msg) :=
    (hbase.keep_input.map (ComputableInPolyTime.of_eq
      (encIn := encProd e (encProd encBits (encList encBits))) (encOut := encShared e)
      (f := fun p : α × (List Bool × List (List Bool)) => EncShared.mk p.1 p.2.1 p.2.2)
      fun _ => rfl)).congr fun a => by
        simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  have hone : IsPPTOn (encProd (encShared e) encUnary) GKP13OutputCt.enc
      (fun p => encOneOutput (inp p.1.input).params (abeNoise p.1.input) prg
        (inp p.1.input).mpk p.1.skFhe p.1.fheCts p.2) :=
    (isPPTOn_encOneOutput_compact prg hinpComp habe).preprocess
      ((fst (encShared e) encUnary).prod (unary_to_binary.comp (snd (encShared e) encUnary)))
  have houtU : ComputableInPolyTime (fun s : EncShared α => (inp s.input).params.outLen)
      (encShared e) encUnary :=
    (GKP13Params.enc_outLen_polyTime hP).comp
      ((fst e (encProd encBits (encList encBits))).comp
        (ComputableInPolyTime.of_eq
          (f := fun s : EncShared α => (s.input, (s.skFhe, s.fheCts))) fun _ => rfl))
  have hall := IsPPTOn.mapMWith (element := encUnary) (output := GKP13OutputCt.enc)
    (program := fun (s : EncShared α) (o : ℕ) =>
      encOneOutput (inp s.input).params (abeNoise s.input) prg
        (inp s.input).mpk s.skFhe s.fheCts o)
    hone (range.comp houtU)
  have hmk : ComputableInPolyTime
      (fun q : EncShared α × List GKP13OutputCt => GKP13Ct.mk q.1.fheCts q.2)
      (encProd (encShared e) (encList GKP13OutputCt.enc)) GKP13Ct.enc :=
    GKP13Ct.enc_mk_polyTime
      ((snd encBits (encList encBits)).comp ((snd e (encProd encBits (encList encBits))).comp
        ((fst (encShared e) _).of_enc_eq fun _ => rfl)))
      (snd (encShared e) (encList GKP13OutputCt.enc))
  refine ((hsh.bind hall.keep_input).map hmk).congr fun a => ?_
  simp only [enc, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

@[local fun_prop]
private theorem computableInPolyTime_decOneOutput (prg : PRG.NC0PRGFamily)
    {sk : α → GKP13Sk} {ct : α → GKP13Ct} {o : α → ℕ}
    (hsk : ComputableInPolyTime sk e GKP13Sk.enc) (hct : ComputableInPolyTime ct e GKP13Ct.enc)
    (ho : ComputableInPolyTime o e encUnary) :
    ComputableInPolyTime (fun a => decOneOutput prg (sk a) (ct a) (o a)) e encBool := by
  have heff := pointPermute_nc0_isEfficient prg
  have _ : ComputableInPolyTime
      (fun p : List Bool × List Bool => PointPermute.evalWord (GGM.eval prg.doublingWord) p.1 p.2)
      (encProd encBits encBits) encBits := heff.evalGarbled
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool => PointPermute.decodeWord p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := heff.decode
  have _ := @computableInPolyTime_fheEvalOut
  have _ := BGG14.computableInPolyTime_decrypt
  have _ := @flatMapToBitsWithInput
  realize_ppt [decOneOutput]

/-- `dec` runs in deterministic polynomial time on `DecInput.enc`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_dec (prg : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun inp : DecInput => dec prg inp.sk inp.ct) DecInput.enc encBits := by
  realize_ppt [dec]

end Efficiency

/-! ### 4. Ciphertext compactness (base term plus `P.outLen` output blocks, independent of `S`) -/

/-- Exact bit length of the garbled `PrimeGSW` decryption circuit `F_o`, depending only on
`(gcK, fheK, fheP)` and independent of `skFhe`, `outLen`, and circuit size `S`. -/
@[expose] def garbledFnLen (gcK fheK fheP : ℕ) : ℕ :=
  let n := decInLen fheK fheP
  let q := secretWidth fheK fheP + (PrimeGSW.DecryptionCircuit.circuit fheK fheP).size + 1
  2 * (encHeader (gcK, n, 1, q)).length + 1 + q * (2 * wireWidth n q + 4 * (gcK + 2))

/-- Explicit upper bound on `(GKP13OutputCt.enc outCt).length`, depending only on
`(P.abe, P.fheK, P.fheP, P.gcK)` and completely independent of circuit size `S`. -/
@[expose] def outputCtMaxLen (P : GKP13Params) : ℕ :=
  2 * garbledFnLen P.gcK P.fheK P.fheP + 1 +
    (2 * 1 + 1 +
      2 * ciphertextWidth P.fheK P.fheP * (P.gcK + 2) *
        (2 * BGG14.ctMaxLen P.abe.attrLen P.abe.n P.abe.mbar P.abe.width P.abe.modulus + 1))

/-- Explicit upper bound on `(GKP13Ct.enc ct).length`, independent of circuit size `S`: the
positive base FHE-ciphertext framing term (retained even when `P.outLen = 0`) plus `P.outLen` times
the per-output term `2 * outputCtMaxLen P + 1`, evaluated at the supplied parameters `P` (affine in
`P.outLen` for fixed remaining parameters). See `polynomiallyBounded_ctMaxLen` for the checked
polynomial bound in the encoded parameters `(GKP13Params.enc (P κ)).length`. -/
@[expose] def ctMaxLen (P : GKP13Params) : ℕ :=
  2 * (P.msgLen * (2 * ciphertextWidth P.fheK P.fheP + 1)) + 1 +
    P.outLen * (2 * outputCtMaxLen P + 1)

private theorem fheCts_lengths_of_encryptSerialized {k m p : ℕ} {pk : List Bool}
    {bits : List Bool} {fheCts : List (List Bool)}
    (h : fheCts ∈ (ProbComp.eval (bits.mapM (PrimeGSW.encryptSerialized k m p pk))).support) :
    fheCts.length = bits.length ∧ ∀ c ∈ fheCts, c.length = ciphertextWidth k p := by
  have hfa := (ProbComp.mem_support_mapM_iff ..).mp h
  refine ⟨hfa.length_eq.symm, fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hmem : fheCts[i] ∈ (ProbComp.eval (PrimeGSW.encryptSerialized k m p pk
      (bits[i]'(hfa.length_eq.symm ▸ hi)))).support := by
    simpa only [List.get_eq_getElem] using
      (List.forall₂_iff_get.mp hfa).2 i (hfa.length_eq.symm ▸ hi) hi
  supp_cases hmem [PrimeGSW.encryptSerialized] with ⟨coins, -, hEq⟩
  rw [hEq]
  exact PrimeGSW.length_encryptWithCoinsSerialized ..

/-- Encoded length bound for a list of `2 * ciphertextWidth * (gcK + 2)` per-output BGG+14
wire-label ciphertexts encrypted under `attrBits`. -/
theorem length_encList_labelCts_le {P : GKP13Params} (hWF : P.WellFormed)
    (abeNoise : ProbComp (ZMod P.abe.modulus)) (mpk : BGG14Mpk) (fheCts : List (List Bool))
    (o : ℕ) (bitOf : ℕ → Bool) {labelCts : List BGG14Ct}
    (hcts : labelCts ∈ (ProbComp.eval ((List.range (2 * ciphertextWidth P.fheK P.fheP *
      (P.gcK + 2))).mapM fun idx =>
        let slot := idx / (P.gcK + 2)
        BGG14.encrypt P.abe abeNoise mpk
          (attrBits P.fheK P.fheP P.msgLen P.outLen fheCts o (slot / 2)
            (decide (slot % 2 = 1))) (bitOf idx))).support) :
    (encList BGG14Ct.enc labelCts).length ≤
      2 * ciphertextWidth P.fheK P.fheP * (P.gcK + 2) *
        (2 * BGG14.ctMaxLen P.abe.attrLen P.abe.n P.abe.mbar P.abe.width P.abe.modulus + 1) := by
  have hfa := (ProbComp.mem_support_mapM_iff ..).mp hcts
  refine length_encList_le_mul BGG14Ct.enc (by simpa using hfa.length_eq.symm.le) fun ct hct => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hct
  have hi' : i < (List.range (2 * ciphertextWidth P.fheK P.fheP * (P.gcK + 2))).length :=
    hfa.length_eq.symm ▸ hi
  have hattrs : (attrBits P.fheK P.fheP P.msgLen P.outLen fheCts o
      ((List.range _)[i] / (P.gcK + 2) / 2)
      (decide ((List.range _)[i] / (P.gcK + 2) % 2 = 1))).length ≤ P.abe.attrLen := by
    rw [length_attrBits, hWF.abe_attrLen]
  exact BGG14.length_encCt_le abeNoise mpk hattrs _ ((List.forall₂_iff_get.mp hfa).2 i hi' hi)

/-- Every per-output ciphertext in the support of `encOneOutput` encodes in at most
`outputCtMaxLen P` bits, independent of circuit size `S`. -/
theorem length_encOutputCt_le {P : GKP13Params} (hWF : P.WellFormed)
    (abeNoise : ProbComp (ZMod P.abe.modulus)) (prg : PRG.NC0PRGFamily)
    (mpk : BGG14Mpk) (skFhe : List Bool) (fheCts : List (List Bool)) (o : ℕ)
    {outCt : GKP13OutputCt}
    (hout : outCt ∈ (ProbComp.eval (encOneOutput P abeNoise prg mpk skFhe fheCts o)).support) :
    (GKP13OutputCt.enc outCt).length ≤ outputCtMaxLen P := by
  supp_cases hout [encOneOutput] with ⟨g, hg, labelCts, hcts, rfl⟩
  have hctsLen := length_encList_labelCts_le hWF abeNoise mpk fheCts o _ hcts
  obtain ⟨coins, -, rfl⟩ := (PointPermute.scheme _).mem_support_eval_garble_iff.mp hg
  have hfn : (fnWord (GGM.eval prg.doublingWord) P.gcK
      (decValidCircuit P.fheK P.fheP skFhe).val coins).length =
      garbledFnLen P.gcK P.fheK P.fheP := by
    rw [length_fnWord, decValidCircuit_n, decValidCircuit_m, decValidCircuit_q]
    rfl
  have hdec : (decInfoWord (decValidCircuit P.fheK P.fheP skFhe).val coins).length = 1 := by
    simp [decInfoWord, decValidCircuit_m]
  unfold outputCtMaxLen
  simp only [GKP13OutputCt.enc_apply, GKP13OutputCt.encFields, length_encProd, encBits_apply,
    PointPermute.scheme, hfn, hdec]
  omega

/-- Every ciphertext in the support of `enc` encodes in at most `ctMaxLen P` bits, independent of
circuit size `S`: the positive base FHE-ciphertext framing term (still present when `P.outLen = 0`,
which `P.WellFormed` admits) plus `P.outLen` times the per-output term `2 * outputCtMaxLen P + 1`,
evaluated at the supplied parameters `P` (affine in `P.outLen` for fixed remaining parameters).
`P.WellFormed` imposes no growth bounds on the remaining `BGG14` or FHE parameters; see
`polynomiallyBounded_ctMaxLen` for the checked polynomial bound in the encoded parameters. -/
theorem length_encCt_le {P : GKP13Params} (hWF : P.WellFormed)
    (abeNoise : ProbComp (ZMod P.abe.modulus)) (fheNoise : ProbComp (ZMod P.fheP))
    (prg : PRG.NC0PRGFamily) (mpk : BGG14Mpk) {msg : List Bool} (hmsg : msg.length = P.msgLen)
    {ct : GKP13Ct}
    (hct : ct ∈ (ProbComp.eval (enc P abeNoise fheNoise prg mpk msg)).support) :
    (GKP13Ct.enc ct).length ≤ ctMaxLen P := by
  supp_cases hct [enc] with ⟨⟨skFhe, fheCts⟩, hbase, outputCts, houtCts, rfl⟩
  supp_cases hbase [encBase] with ⟨⟨pkFhe, skFhe'⟩, -, fheCts', hfheCts, hEq⟩
  obtain ⟨rfl, rfl⟩ := hEq
  obtain ⟨hflen0, hfeach⟩ := fheCts_lengths_of_encryptSerialized hfheCts
  have hfheEnc : (encList encBits fheCts).length ≤
      P.msgLen * (2 * ciphertextWidth P.fheK P.fheP + 1) :=
    length_encList_le_mul encBits (hflen0.trans hmsg).le fun c hc => by simp [hfeach c hc]
  have hfaO := (ProbComp.mem_support_mapM_iff ..).mp houtCts
  have houtEnc : (encList GKP13OutputCt.enc outputCts).length ≤
      P.outLen * (2 * outputCtMaxLen P + 1) := by
    refine length_encList_le_mul GKP13OutputCt.enc
      (by simpa using hfaO.length_eq.symm.le) fun oCt ho => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
    have hi' : i < (List.range P.outLen).length := hfaO.length_eq.symm ▸ hi
    exact length_encOutputCt_le hWF abeNoise prg mpk skFhe fheCts _
      ((List.forall₂_iff_get.mp hfaO).2 i hi' hi)
  unfold ctMaxLen
  simp only [GKP13Ct.enc_apply, GKP13Ct.encFields, length_encProd]
  omega

/-- Every scalar field of `GKP13Params` and `P.abe.enc` is bounded by `(GKP13Params.enc P).length`.
-/
theorem GKP13Params.field_le_enc (P : GKP13Params) :
    (BGG14Params.enc P.abe).length ≤ (GKP13Params.enc P).length ∧
    P.fheK + P.fheM + bitWidth P.fheP + P.gcK + P.msgLen + P.outLen + P.abe.attrLen ≤
      (GKP13Params.enc P).length := by
  simp only [GKP13Params.enc_apply, GKP13Params.encFields, BGG14Params.enc_apply,
    BGG14Params.encFields, length_encProd, encUnary_apply, List.length_replicate,
    length_encNat_eq_size, bitWidth]
  omega

private theorem poly_bggCtMaxLen {P : ℕ → GKP13Params}
    (hP : PolynomiallyBounded fun κ => (GKP13Params.enc (P κ)).length) :
    PolynomiallyBounded fun κ =>
      BGG14.ctMaxLen (P κ).abe.attrLen (P κ).abe.n (P κ).abe.mbar (P κ).abe.width
        (P κ).abe.modulus := by
  have habe : PolynomiallyBounded fun κ => (BGG14Params.enc (P κ).abe).length :=
    PolynomiallyBounded.mono_of_le hP fun κ => (P κ).field_le_enc.1
  have habeFields : ∀ κ, (P κ).abe.attrLen + (P κ).abe.n + (P κ).abe.mbar + (P κ).abe.width +
      (P κ).abe.modulus.size ≤ (BGG14Params.enc (P κ).abe).length := fun κ => by
    simp only [BGG14Params.enc_apply, BGG14Params.encFields, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size]
    omega
  exact BGG14.polynomiallyBounded_ctMaxLen
    (PolynomiallyBounded.mono_of_le habe fun κ =>
      le_trans (show (P κ).abe.attrLen ≤ _ by omega) (habeFields κ))
    (PolynomiallyBounded.mono_of_le habe fun κ =>
      le_trans (show (P κ).abe.n ≤ _ by omega) (habeFields κ))
    (PolynomiallyBounded.mono_of_le habe fun κ =>
      le_trans (show (P κ).abe.mbar ≤ _ by omega) (habeFields κ))
    (PolynomiallyBounded.mono_of_le habe fun κ =>
      le_trans (show (P κ).abe.width ≤ _ by omega) (habeFields κ))
    (PolynomiallyBounded.mono_of_le habe fun κ =>
      le_trans (show (P κ).abe.modulus.size ≤ _ by omega) (habeFields κ))

/-- Polynomial growth of `garbledFnLen` from polynomial `(fheK, bitWidth fheP, gcK)`. -/
theorem polynomiallyBounded_garbledFnLen {P : ℕ → GKP13Params}
    (hkF : PolynomiallyBounded fun κ => (P κ).fheK)
    (hpF : PolynomiallyBounded fun κ => bitWidth (P κ).fheP)
    (hgc : PolynomiallyBounded fun κ => (P κ).gcK) :
    PolynomiallyBounded fun κ => garbledFnLen (P κ).gcK (P κ).fheK (P κ).fheP := by
  have hshape := polynomiallyBounded_decValidShape hkF hpF
  refine PolynomiallyBounded.mono_of_le (by fun_prop : PolynomiallyBounded fun κ =>
    16 * ((P κ).gcK + decValidShape (P κ).fheK (P κ).fheP + 1) *
      (6 * (decValidShape (P κ).fheK (P κ).fheP + (P κ).gcK + 2))) fun κ => ?_
  have hsh : decInLen (P κ).fheK (P κ).fheP + 1 +
      (secretWidth (P κ).fheK (P κ).fheP +
        (PrimeGSW.DecryptionCircuit.circuit (P κ).fheK (P κ).fheP).size + 1) =
      decValidShape (P κ).fheK (P κ).fheP := by
    simpa only [decValidCircuit_n, decValidCircuit_m, decValidCircuit_q] using
      decValidCircuit_shape_eq (P κ).fheK (P κ).fheP []
  have hww : wireWidth (decInLen (P κ).fheK (P κ).fheP)
      (secretWidth (P κ).fheK (P κ).fheP +
        (PrimeGSW.DecryptionCircuit.circuit (P κ).fheK (P κ).fheP).size + 1) ≤
      decValidShape (P κ).fheK (P κ).fheP := (Nat.size_le_self _).trans (by omega)
  simp only [garbledFnLen, encHeader, length_encProd, encUnary_apply, List.length_replicate]
  nlinarith

/-- `ctMaxLen (P κ)` is polynomially bounded whenever the underlying ABE, FHE, garbling, message,
and output-length parameters are polynomially bounded, independent of circuit size `S`. -/
theorem polynomiallyBounded_ctMaxLen {P : ℕ → GKP13Params}
    (hP : PolynomiallyBounded fun κ => (GKP13Params.enc (P κ)).length) :
    PolynomiallyBounded fun κ => ctMaxLen (P κ) := by
  have mono : ∀ f : GKP13Params → ℕ, (∀ Q, f Q ≤ (GKP13Params.enc Q).length) →
      PolynomiallyBounded fun κ => f (P κ) := fun f hf =>
    PolynomiallyBounded.mono_of_le hP fun κ => hf (P κ)
  have hkF := mono (·.fheK) fun Q => le_trans (show Q.fheK ≤ _ by omega) Q.field_le_enc.2
  have hpF := mono (fun Q => bitWidth Q.fheP) fun Q =>
    le_trans (show bitWidth Q.fheP ≤ _ by omega) Q.field_le_enc.2
  have hgcK := mono (·.gcK) fun Q => le_trans (show Q.gcK ≤ _ by omega) Q.field_le_enc.2
  have hmsg := mono (·.msgLen) fun Q => le_trans (show Q.msgLen ≤ _ by omega) Q.field_le_enc.2
  have hout := mono (·.outLen) fun Q => le_trans (show Q.outLen ≤ _ by omega) Q.field_le_enc.2
  have hbggCt := poly_bggCtMaxLen hP
  have hgarb := polynomiallyBounded_garbledFnLen hkF hpF hgcK
  have hcW : PolynomiallyBounded fun κ => ciphertextWidth (P κ).fheK (P κ).fheP := by
    unfold ciphertextWidth rows
    fun_prop
  unfold ctMaxLen outputCtMaxLen
  fun_prop

/-! ### 5. Exact zero-error decryption correctness -/

private theorem slot_div_mod {q r k j : ℕ} {b : Bool} (hq : r < k) :
    (q * k + r) / k = q ∧ (q * k + r) % k = r ∧
      (2 * j + b.toNat) / 2 = j ∧ decide ((2 * j + b.toNat) % 2 = 1) = b := by
  refine ⟨?_, ?_, by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega,
    by cases b <;> simp⟩
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

private theorem recoveredLabels_eq_projectiveEncode {P : GKP13Params} (hWF : P.WellFormed)
    {sk : GKP13Sk} {ct : GKP13Ct} {g : Scheme.Garbled} {o : ℕ} {cEval : List Bool}
    (hcEvalLen : cEval.length = ciphertextWidth P.fheK P.fheP)
    (heLen : g.encInfo.length = 2 * ciphertextWidth P.fheK P.fheP * (P.gcK + 2))
    (hsk_fheK : sk.fheK = P.fheK) (hsk_fheP : sk.fheP = P.fheP) (hsk_gcK : sk.gcK = P.gcK)
    (hbit : ∀ j < ciphertextWidth P.fheK P.fheP, ∀ t < P.gcK + 2,
      let slot := 2 * j + (cEval.getD j false).toNat
      let abeSk := sk.abeKeys.getD (o * (2 * ciphertextWidth P.fheK P.fheP) + slot)
        ⟨⟨0, falseWordCircuit 0 1⟩, [], [], 0, 0, 0, 0⟩
      let outCt := ct.outputCts.getD o ⟨[], [], []⟩
      let abeCt := outCt.labelCts.getD (slot * (P.gcK + 2) + t) ⟨[], [], [], 0⟩
      BGG14.decrypt abeSk abeCt = some (g.encInfo.getD (slot * (P.gcK + 2) + t) false)) :
    ((List.range (ciphertextWidth sk.fheK sk.fheP)).map fun j =>
      let b := cEval.getD j false
      let slot := 2 * j + b.toNat
      let abeSk := sk.abeKeys.getD (o * (2 * ciphertextWidth sk.fheK sk.fheP) + slot)
        ⟨⟨0, falseWordCircuit 0 1⟩, [], [], 0, 0, 0, 0⟩
      (List.range (sk.gcK + 2)).map fun t =>
        let abeCt := (ct.outputCts.getD o ⟨[], [], []⟩).labelCts.getD (slot * (sk.gcK + 2) + t)
          ⟨[], [], [], 0⟩
        (BGG14.decrypt abeSk abeCt).getD false).flatten =
      projectiveEncode g.encInfo cEval := by
  rw [hsk_fheK, hsk_fheP, hsk_gcK]
  have hcWpos : 0 < ciphertextWidth P.fheK P.fheP := by
    have := decInLen_eq_of_two_le (kF := P.fheK) hWF.two_le_fheP
    unfold decInLen at this
    omega
  have hdiv : g.encInfo.length / (2 * ciphertextWidth P.fheK P.fheP) = P.gcK + 2 := by
    rw [heLen, Nat.mul_div_cancel_left _ (by omega)]
  unfold projectiveEncode
  rw [hcEvalLen]
  refine congrArg List.flatten (List.map_congr_left fun j hj => ?_)
  unfold projectiveToken
  rw [hdiv, show (if cEval.getD j false then 2 * j + 1 else 2 * j) =
    2 * j + (cEval.getD j false).toNat by cases cEval.getD j false <;> simp]
  refine List.ext_getElem (by simp) fun t ht _ => ?_
  have ht' : t < P.gcK + 2 := by simpa using ht
  simpa [BitString.getElem_listRow ht'] using
    congrArg (·.getD false) (hbit j (List.mem_range.mp hj) t ht')

private theorem decrypt_labelBit_eq {P : GKP13Params} (hWF : P.WellFormed)
    (hqw : P.abe.modulus ≤ 2 ^ P.abe.width)
    {abeNoise : ProbComp (ZMod P.abe.modulus)} {abeNoiseBound keyBound : ℕ}
    (habeNoise : ∀ e ∈ (ProbComp.eval abeNoise).support,
      (ZMod.valMinAbs e).natAbs ≤ abeNoiseBound)
    {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (P.abe.sSq : ℝ) = s ^ 2) (hsG_eq : (P.abe.sGSq : ℝ) = sG ^ 2)
    (hgap : ∀ R : _root_.Matrix (Fin P.abe.mbar) (Fin P.abe.n × Fin P.abe.width) ℤ,
      (∀ j p, (R j p).natAbs ≤ P.abe.trapdoorBound) →
      (P.abe.sGSq : ℝ) * (1 + LWE.Trapdoor.trapdoorSpectralNorm R ^ 2) < (P.abe.sSq : ℝ) ∧
      s * Real.sqrt (P.abe.mKey : ℕ) *
          ((P.abe.tail : ℝ) +
            3 / Real.sqrt ((P.abe.sSq : ℝ) -
              (P.abe.sGSq : ℝ) * (1 + LWE.Trapdoor.trapdoorSpectralNorm R ^ 2))) +
        Real.sqrt (1 + LWE.Trapdoor.trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.abe.mG : ℕ) *
          ((P.abe.tail : ℝ) * sG + 3 * Real.sqrt 5) ≤ (keyBound : ℝ))
    (hmod : 4 * BGG14.totalNoiseBound P.abe abeNoiseBound keyBound + 2 < P.abe.modulus)
    {mpk : BGG14Mpk} {msk : BGG14Msk}
    (hkeys : (mpk, msk) ∈ (ProbComp.eval (setup P)).support)
    {C : MultiBoolCircuit} (hIn : C.numInputs = P.msgLen) (hOut : C.numOutputs = P.outLen)
    (hDepth : C.circuit.depth ≤ P.maxDepth)
    {fheCts : List (List Bool)} (hfheLen : fheCts.length = C.numInputs)
    (hfheEach : ∀ c ∈ fheCts, c.length = ciphertextWidth P.fheK P.fheP)
    {abeKeys : List BGG14Sk}
    (habeKeys : abeKeys ∈ (ProbComp.eval ((List.range (P.outLen *
      (2 * ciphertextWidth P.fheK P.fheP))).mapM fun idx =>
        let cW := ciphertextWidth P.fheK P.fheP
        let o := idx / (2 * cW)
        let rem := idx % (2 * cW)
        BGG14.keyGen P.abe msk
          ⟨_, policyCircuit P.fheK P.fheP P.outLen C o (rem / 2) (decide (rem % 2 = 1))⟩)).support)
    {g : Scheme.Garbled} {labelCts : List BGG14Ct} {o : ℕ} (ho : o < P.outLen)
    (hlabelCts : labelCts ∈ (ProbComp.eval ((List.range (2 * ciphertextWidth P.fheK P.fheP *
      (P.gcK + 2))).mapM fun idx =>
        let slot := idx / (P.gcK + 2)
        BGG14.encrypt P.abe abeNoise mpk
          (attrBits P.fheK P.fheP P.msgLen P.outLen fheCts o (slot / 2) (decide (slot % 2 = 1)))
          (g.encInfo.getD (slot * (P.gcK + 2) + idx % (P.gcK + 2)) false))).support)
    {j t : ℕ} (hj : j < ciphertextWidth P.fheK P.fheP) (ht : t < P.gcK + 2) :
    let slot := 2 * j + ((fheEvalOut P.fheK P.fheP C o fheCts).getD j false).toNat
    let abeSk := abeKeys.getD (o * (2 * ciphertextWidth P.fheK P.fheP) + slot)
      ⟨⟨0, falseWordCircuit 0 1⟩, [], [], 0, 0, 0, 0⟩
    let abeCt := labelCts.getD (slot * (P.gcK + 2) + t) ⟨[], [], [], 0⟩
    BGG14.decrypt abeSk abeCt = some (g.encInfo.getD (slot * (P.gcK + 2) + t) false) := by
  set b := (fheEvalOut P.fheK P.fheP C o fheCts).getD j false
  set slot := 2 * j + b.toNat
  have hslot_lt : slot < 2 * ciphertextWidth P.fheK P.fheP := by
    have : b.toNat ≤ 1 := by cases b <;> decide
    omega
  obtain ⟨hd1, hm1, hd2, hm2⟩ := slot_div_mod (q := o) (j := j) (b := b) hslot_lt
  obtain ⟨hdS, hmS, -, -⟩ := slot_div_mod (q := slot) (j := j) (b := b) ht
  have hskMem := ProbComp.mem_support_mapM_range_getD habeKeys
    ⟨⟨0, falseWordCircuit 0 1⟩, [], [], 0, 0, 0, 0⟩
    (i := o * (2 * ciphertextWidth P.fheK P.fheP) + slot) (by nlinarith)
  have hctMem := ProbComp.mem_support_mapM_range_getD hlabelCts ⟨[], [], [], 0⟩
    (i := slot * (P.gcK + 2) + t) (by nlinarith)
  simp only [hd1, hm1, slot, hd2, hm2] at hskMem
  simp only [hdS, hmS, slot, hd2, hm2] at hctMem
  have hAL : attrLen P.fheK P.fheP C.numInputs P.outLen = P.abe.attrLen :=
    hIn ▸ hWF.abe_attrLen.symm
  have hcast : ∀ {n₂ : ℕ} (h : attrLen P.fheK P.fheP C.numInputs P.outLen = n₂),
      let pc := policyCircuit P.fheK P.fheP P.outLen C o j b
      (h ▸ pc : Circuit signature n₂ 1).depth = pc.depth ∧
      (∀ bs, (h ▸ pc : Circuit signature n₂ 1).eval interpretation (BitString.ofList n₂ bs) 0 =
        pc.eval interpretation (BitString.ofList _ bs) 0) ∧
      (⟨n₂, (h ▸ pc : Circuit signature n₂ 1)⟩ : Σ ℓ, Circuit signature ℓ 1) = ⟨_, pc⟩ := by
    rintro _ rfl
    exact ⟨rfl, fun _ => rfl, rfl⟩
  obtain ⟨hdepthEq, hevalEq, hsigEq⟩ := hcast hAL
  refine BGG14.decrypt_correct hqw habeNoise hs hsG hs_eq hsG_eq hgap hmod hkeys
    (hAL ▸ policyCircuit P.fheK P.fheP P.outLen C o j b) ?_
    (BitString.ofList P.abe.attrLen (attrBits P.fheK P.fheP P.msgLen P.outLen fheCts o j b))
    ((hevalEq _).trans (by simpa only [hIn] using eval_policyCircuit_active C hj hfheLen hfheEach))
    _ (hsigEq.symm ▸ hskMem)
    ((BitString.ofFn_ofList ((length_attrBits ..).trans hWF.abe_attrLen.symm)).symm ▸ hctMem)
  rw [hdepthEq, hWF.abe_maxDepth]
  have := Nat.mul_le_mul_right (nandDepthBound P.fheK P.fheP) (Nat.mul_le_mul_left 2 hDepth)
  exact (depth_policyCircuit_le P.fheK P.fheP P.outLen C (hOut.symm ▸ ho) j b).trans (by
    dsimp only [policyMaxDepth]
    omega)

/-- Exact zero-error decryption correctness of GKP+13 PK-FE: for any bounded-depth multi-output
circuit `C` with `C.numInputs = P.msgLen`, `C.numOutputs = P.outLen`, and
`C.circuit.depth <= P.maxDepth`, whenever both the `PrimeGSW` homomorphic evaluation noise margin
and the `BGG14` KP-ABE decryption noise margin hold, `dec prg sk ct = C.evalList msg`. -/
theorem decrypt_correct {P : GKP13Params} (hWF : P.WellFormed)
    (hqw : P.abe.modulus ≤ 2 ^ P.abe.width)
    {abeNoise : ProbComp (ZMod P.abe.modulus)} {abeNoiseBound keyBound : ℕ}
    (habeNoise : ∀ e ∈ (ProbComp.eval abeNoise).support,
      (ZMod.valMinAbs e).natAbs ≤ abeNoiseBound)
    {s sG : ℝ} (hs : 0 < s) (hsG : 0 < sG)
    (hs_eq : (P.abe.sSq : ℝ) = s ^ 2) (hsG_eq : (P.abe.sGSq : ℝ) = sG ^ 2)
    (hgap : ∀ R : _root_.Matrix (Fin P.abe.mbar) (Fin P.abe.n × Fin P.abe.width) ℤ,
      (∀ j p, (R j p).natAbs ≤ P.abe.trapdoorBound) →
      (P.abe.sGSq : ℝ) * (1 + LWE.Trapdoor.trapdoorSpectralNorm R ^ 2) < (P.abe.sSq : ℝ) ∧
      s * Real.sqrt (P.abe.mKey : ℕ) *
          ((P.abe.tail : ℝ) +
            3 / Real.sqrt ((P.abe.sSq : ℝ) -
              (P.abe.sGSq : ℝ) * (1 + LWE.Trapdoor.trapdoorSpectralNorm R ^ 2))) +
        Real.sqrt (1 + LWE.Trapdoor.trapdoorSpectralNorm R ^ 2) * Real.sqrt (P.abe.mG : ℕ) *
          ((P.abe.tail : ℝ) * sG + 3 * Real.sqrt 5) ≤ (keyBound : ℝ))
    (hmod : 4 * BGG14.totalNoiseBound P.abe abeNoiseBound keyBound + 2 < P.abe.modulus)
    {fheNoise : ProbComp (ZMod P.fheP)} {fheNoiseBound : ℕ}
    (hfheNoise : ∀ e ∈ (ProbComp.eval fheNoise).support,
      (ZMod.valMinAbs e).natAbs ≤ fheNoiseBound)
    (hfheMargin : 8 * P.fheM * fheNoiseBound * (rows P.fheK P.fheP + 1) ^ (2 * P.maxDepth) < P.fheP)
    (prg : PRG.NC0PRGFamily)
    {mpk : BGG14Mpk} {msk : BGG14Msk}
    (hkeys : (mpk, msk) ∈ (ProbComp.eval (setup P)).support)
    (C : MultiBoolCircuit) (hIn : C.numInputs = P.msgLen) (hOut : C.numOutputs = P.outLen)
    (hDepth : C.circuit.depth ≤ P.maxDepth)
    {sk : GKP13Sk} (hsk : sk ∈ (ProbComp.eval (keyGen P msk C)).support)
    {msg : List Bool} (hmsg : msg.length = P.msgLen)
    {ct : GKP13Ct} (hct : ct ∈ (ProbComp.eval (enc P abeNoise fheNoise prg mpk msg)).support) :
    dec prg sk ct = C.evalList msg := by
  supp_cases hsk [keyGen] with ⟨abeKeys, habeKeys, rfl⟩
  supp_cases hct [enc] with ⟨⟨skFhe, fheCts⟩, hbase, outCts, houtCts, rfl⟩
  supp_cases hbase [encBase] with ⟨⟨pkFhe, skFhe'⟩, hFheKeys, fheCts', hfheCts, rfl, rfl⟩
  have hskLen : skFhe.length = secretWidth P.fheK P.fheP := by
    supp_cases hFheKeys [PrimeGSW.keyGenSerialized] with ⟨_, _, sVals, _, _, _, _, rfl⟩
    simp [PrimeGSW.secretWord, secretWidth]
  obtain ⟨hfheLen0, hfheEach⟩ := fheCts_lengths_of_encryptSerialized hfheCts
  have hfheLen : fheCts.length = C.numInputs := hfheLen0.trans (hmsg.trans hIn.symm)
  refine List.ext_getElem (by simp [MultiBoolCircuit.evalList, dec, hOut]) fun o ho1 _ => ?_
  have ho : o < P.outLen := by simpa [dec] using ho1
  have hoC : o < C.numOutputs := hOut.symm ▸ ho
  simp only [dec, List.getElem_map, List.getElem_range, MultiBoolCircuit.evalList,
    List.getElem_ofFn]
  have houtMem := ProbComp.mem_support_mapM_range_getD houtCts ⟨[], [], []⟩ ho
  supp_cases houtMem [encOneOutput] with ⟨g, hg, labelCts, hlabelCts, houtEq⟩
  have hmar : 8 * P.fheM * fheNoiseBound *
      (rows P.fheK P.fheP + 1) ^ (2 * (singleOutCircuit C o).depth) < P.fheP :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mul_le_mul_left 2 ((depth_singleOutCircuit_le hoC).trans hDepth)))) hfheMargin
  have hfheCorr := PrimeGSW.evaluateCircuit_correct hWF.two_le_fheP hfheNoise hFheKeys
    ⟨C.numInputs, singleOutCircuit C o⟩ hmar (hmsg.trans hIn.symm)
    ((ProbComp.mem_support_mapM_iff ..).mp hfheCts)
  have hgbCorr := (PointPermute.scheme_isValid (GGM.eval prg.doublingWord)).correct P.gcK
    hWF.pos_gcK (decValidCircuit P.fheK P.fheP skFhe) (fheEvalOut P.fheK P.fheP C o fheCts)
    (by
      simpa [PointPermute.scheme, fheEvalOut, decInLen_eq_of_two_le hWF.two_le_fheP] using
        hfheCorr.1) g hg
  have heLen : g.encInfo.length = 2 * ciphertextWidth P.fheK P.fheP * (P.gcK + 2) := by
    obtain ⟨coins, -, rfl⟩ := (PointPermute.scheme _).mem_support_eval_garble_iff.mp hg
    simpa [PointPermute.scheme, decInLen_eq_of_two_le hWF.two_le_fheP] using
      length_encInfoWord P.gcK (decValidCircuit P.fheK P.fheP skFhe).val coins
  have hrec := recoveredLabels_eq_projectiveEncode (sk := ⟨C, P.outLen, P.fheK, P.fheP, P.gcK,
      abeKeys⟩) (ct := ⟨fheCts, outCts⟩) (o := o) (cEval := fheEvalOut P.fheK P.fheP C o fheCts)
    hWF hfheCorr.1 heLen rfl rfl rfl fun j hj t ht => by
      simpa only [houtEq] using decrypt_labelBit_eq hWF hqw habeNoise hs hsG hs_eq hsG_eq hgap
        hmod hkeys hIn hOut hDepth hfheLen hfheEach habeKeys ho hlabelCts hj ht
  dsimp only [PointPermute.scheme] at hgbCorr
  simp only [decOneOutput]
  rw [hrec, houtEq, hgbCorr, evalCirc_decValidCircuit P.fheK P.fheP skFhe
    (fheEvalOut P.fheK P.fheP C o fheCts) hskLen hfheCorr.1]
  simpa only [fheEvalOut, Option.getD_some, List.getD, List.getElem?_cons_zero,
    eval_singleOutCircuit hoC] using hfheCorr.2

end Cslib.Crypto.Obfuscation.FE.GKP13
