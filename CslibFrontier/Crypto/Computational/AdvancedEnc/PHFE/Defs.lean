/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Secret-key partially-hiding functional encryption (`SKPHFE`) interfaces

Freezes the Day-1 interface for multi-ciphertext, multi-output, weakly-selective simulation-secure
`SKPHFE` over `ZMod (prime κ)` (JLS21, Appendix A, Definitions A.1-A.3, pp. 36-37). Supports one
simulated challenge ciphertext alongside `Q_ct(κ)` additional honest ciphertexts under the same
`msk` (simulated via `encSim2`) and an explicit unary output-magnitude search bound `outBound` in
`Dec` so bounded discrete-log decryption works across arbitrary runtime dimensions.

## Main definitions

* `Cslib.Crypto.PHFE.PHFEFunctionality`, `PHFEFunctionality.OutBounded`, `PHFEInputPair`,
  `PHFEFunctionality.IsValidQuery`, `PHFEPPGenInput`, `PHFESetupInput`, `PHFEKeyGenInput`,
  `PHFEEncInput`, `PHFEDecInput`, `PHFEOutput`, `PHFEView`, `PHFESimState`, `PHFESimInput`,
  `PHFESimEncInput`, `Cslib.Crypto.PHFE.SKPHFE`, `Cslib.Crypto.PHFE.PHFESimulator`.

## Main results

* `Cslib.Crypto.PHFE.PHFEFunctionality.OutBounded.mono`,
  `Cslib.Crypto.PHFE.encPHFESimInput_fields_polyTime`,
  `Cslib.Crypto.PHFE.SKPHFE.IsSimSecureAt.mono`, `IsSimSecureAt.ind_of_same_eval`,
  `IsSubExpSimSecure.eventually_isSimSecureAt`, `IsSubExpSimSecure.subExpIND_of_same_eval`,
  `IsSubExpSimSecure.nonuniformSim`.

## References

* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Appendix A, Definitions A.1-A.3, pp. 36-37.
-/

public section

namespace Cslib.Crypto.PHFE

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal

/-! ### Functionality class and structured records -/

/-- Prime-modulus multi-output partially-hiding functionality class over `(X, Y)`. -/
structure PHFEFunctionality where
  /-- Prime modulus schedule `p(κ)`. -/
  prime : ℕ → ℕ
  /-- Primality of `prime κ` for every `κ`. -/
  [prime_fact : ∀ κ, Fact (Nat.Prime (prime κ))]
  /-- Type of function descriptors at parameter `κ`. -/
  Fn : ℕ → Type
  /-- Injective bit-string encoding of function descriptors at parameter `κ`. -/
  encFn : (κ : ℕ) → Fn κ ↪ List Bool
  /-- Public input length `|X|`. -/
  pubLen : (κ : ℕ) → Fn κ → ℕ
  /-- Private input length `|Y|`. -/
  privLen : (κ : ℕ) → Fn κ → ℕ
  /-- Output vector length `m`. -/
  outLen : (κ : ℕ) → Fn κ → ℕ
  /-- Multi-output evaluation `f(X, Y) ∈ (ZMod p)^m`. -/
  eval : (κ : ℕ) → (f : Fn κ) → (Fin (pubLen κ f) → ZMod (prime κ)) →
    (Fin (privLen κ f) → ZMod (prime κ)) → (Fin (outLen κ f) → ZMod (prime κ))

attribute [instance] PHFEFunctionality.prime_fact

/-- One public/private input pair `(X_i, Y_i)` for an additional honest ciphertext under `msk`. -/
structure PHFEInputPair (F : PHFEFunctionality) (κ : ℕ) (f : F.Fn κ) where
  /-- Public input vector `X_i`. -/
  pubIn : Fin (F.pubLen κ f) → ZMod (F.prime κ)
  /-- Private input vector `Y_i`. -/
  privIn : Fin (F.privLen κ f) → ZMod (F.prime κ)

namespace PHFEFunctionality
variable (F : PHFEFunctionality)

/-- Public input vector type `(ZMod (F.prime κ))^{F.pubLen κ f}`. -/
abbrev PubVec (κ : ℕ) (f : F.Fn κ) := Fin (F.pubLen κ f) → ZMod (F.prime κ)

/-- Private input vector type `(ZMod (F.prime κ))^{F.privLen κ f}`. -/
abbrev PrivVec (κ : ℕ) (f : F.Fn κ) := Fin (F.privLen κ f) → ZMod (F.prime κ)

/-- Output vector type `(ZMod (F.prime κ))^{F.outLen κ f}`. -/
abbrev OutVec (κ : ℕ) (f : F.Fn κ) := Fin (F.outLen κ f) → ZMod (F.prime κ)

/-- Centered-magnitude output bound `(ZMod.valMinAbs (f(X, Y)_j)).natAbs ≤ B` for every `j`. -/
@[expose] def OutBounded (B κ : ℕ) (f : F.Fn κ) (X : F.PubVec κ f) (Y : F.PrivVec κ f) : Prop :=
  ∀ j, (ZMod.valMinAbs (F.eval κ f X Y j)).natAbs ≤ B

/-- Enlarging the magnitude bound preserves `OutBounded`. -/
theorem OutBounded.mono {F : PHFEFunctionality} {B₁ B₂ κ : ℕ} {f : F.Fn κ}
    {X : F.PubVec κ f} {Y : F.PrivVec κ f} (h : F.OutBounded B₁ κ f X Y) (hle : B₁ ≤ B₂) :
    F.OutBounded B₂ κ f X Y :=
  fun j => (h j).trans hle

/-- Query family `(f, auxInputs)` with polynomially bounded prime bit-length, descriptor length,
public/private/output vector lengths, and additional honest ciphertext count `Q_ct`. -/
@[expose] def IsValidQuery (f : (κ : ℕ) → F.Fn κ)
    (auxInputs : (κ : ℕ) → List (PHFEInputPair F κ (f κ))) : Prop :=
  PolynomiallyBounded fun κ =>
    Nat.log 2 (F.prime κ) + (F.encFn κ (f κ)).length +
      F.pubLen κ (f κ) + F.privLen κ (f κ) + F.outLen κ (f κ) + (auxInputs κ).length
end PHFEFunctionality

/-- Input record to `PPGen(1^κ, 1^{|X|}, 1^{|Y|})`. -/
structure PHFEPPGenInput where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Public input length `|X|` (unary). -/
  nPub : ℕ
  /-- Private input length `|Y|` (unary). -/
  nPriv : ℕ

/-- Framed binary encoding of `PHFEPPGenInput`. -/
enc_structure encPHFEPPGenInput : PHFEPPGenInput where
  secParam : encUnary, nPub : encUnary, nPriv : encUnary

/-- Input record to `Setup(1^κ, pp)`. -/
structure PHFESetupInput where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Public parameters word `pp`. -/
  pp : List Bool

/-- Framed binary encoding of `PHFESetupInput`. -/
enc_structure encPHFESetupInput : PHFESetupInput where
  secParam : encUnary, pp : encBits

/-- Input record to `KeyGen(1^κ, pp, msk, f)`. -/
structure PHFEKeyGenInput (F : PHFEFunctionality) where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Public parameters word `pp`. -/
  pp : List Bool
  /-- Master secret key word `msk`. -/
  msk : List Bool
  /-- Function descriptor `f : F.Fn secParam`. -/
  fn : F.Fn secParam

/-- Framed binary encoding of `PHFEKeyGenInput F`. -/
enc_structure encPHFEKeyGenInput (F : PHFEFunctionality) : PHFEKeyGenInput F where
  secParam : encUnary, pp : encBits, msk : encBits,
  fn : (F.encFn secParam) using (F.encFn secParam).injective

/-- Input record to `Enc(1^κ, pp, msk, X, Y)`. -/
structure PHFEEncInput (F : PHFEFunctionality) where
  /-- Security parameter and input dimensions `(κ, |X|, |Y|)`. -/
  dims : PHFEPPGenInput
  /-- Public parameters word `pp`. -/
  pp : List Bool
  /-- Master secret key word `msk`. -/
  msk : List Bool
  /-- Public input vector `X`. -/
  pubIn : Fin dims.nPub → ZMod (F.prime dims.secParam)
  /-- Private input vector `Y`. -/
  privIn : Fin dims.nPriv → ZMod (F.prime dims.secParam)

/-- Framed binary encoding of `PHFEEncInput F`. -/
enc_structure encPHFEEncInput (F : PHFEFunctionality) : PHFEEncInput F where
  dims : encPHFEPPGenInput, pp : encBits, msk : encBits,
  pubIn : (PrimeLWE.encZModVec dims.nPub (F.prime dims.secParam))
    using (PrimeLWE.encZModVec dims.nPub (F.prime dims.secParam)).injective,
  privIn : (PrimeLWE.encZModVec dims.nPriv (F.prime dims.secParam))
    using (PrimeLWE.encZModVec dims.nPriv (F.prime dims.secParam)).injective

/-- Input record to `Dec(1^κ, 1^B, pp, sk, X, ct)` with explicit unary output-bound and dimension
fields. -/
structure PHFEDecInput (F : PHFEFunctionality) where
  /-- Security parameter `κ` (unary). -/
  secParam : ℕ
  /-- Output-magnitude search bound `B` (unary). -/
  outBound : ℕ
  /-- Public input length `|X|` (unary). -/
  nPub : ℕ
  /-- Output vector length `m` (unary). -/
  outLen : ℕ
  /-- Public parameters word `pp`. -/
  pp : List Bool
  /-- Function secret key word `sk_f`. -/
  sk : List Bool
  /-- Public input vector `X`. -/
  pubIn : Fin nPub → ZMod (F.prime secParam)
  /-- Ciphertext word `ct`. -/
  ct : List Bool

/-- Framed binary encoding of `PHFEDecInput F`. -/
enc_structure encPHFEDecInput (F : PHFEFunctionality) : PHFEDecInput F where
  secParam : encUnary, outBound : encUnary, nPub : encUnary, outLen : encUnary,
  pp : encBits, sk : encBits,
  pubIn : (PrimeLWE.encZModVec nPub (F.prime secParam))
    using (PrimeLWE.encZModVec nPub (F.prime secParam)).injective,
  ct : encBits

/-- Output record of `Dec`: security parameter, output length `m`, and optional vector. -/
structure PHFEOutput (F : PHFEFunctionality) where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Output vector length `m` (unary). -/
  outLen : ℕ
  /-- Optional decrypted vector (`none` represents rejection). -/
  out? : Option (Fin outLen → ZMod (F.prime secParam))

/-- Framed binary encoding of `PHFEOutput F`. -/
enc_structure encPHFEOutput (F : PHFEFunctionality) : PHFEOutput F where
  secParam : encUnary, outLen : encUnary,
  out? : (encOption (PrimeLWE.encZModVec outLen (F.prime secParam)))
    using (encOption (PrimeLWE.encZModVec outLen (F.prime secParam))).injective

/-- Multi-ciphertext challenge view `(pp, sk_f, ct^*, [ct_1, ..., ct_{Q_ct}])` (JLS21 Def. A.3,
p. 37). -/
structure PHFEView where
  /-- Public parameters word `pp`. -/
  pp : List Bool
  /-- Function secret key word `sk_f`. -/
  sk : List Bool
  /-- Challenge ciphertext word `ct^*`. -/
  ct : List Bool
  /-- Additional honest ciphertexts encrypted under the same `msk`. -/
  auxCts : List (List Bool)

/-- Framed binary encoding of `PHFEView`. -/
enc_structure encPHFEView : PHFEView where
  pp : encBits, sk : encBits, ct : encBits, auxCts : (encList encBits)

/-- Output of the challenge-slot simulator `simChallenge`: public parameters, simulated master
state `mskSim` for `encSim2`, function key `sk`, and challenge ciphertext `ct`. -/
structure PHFESimState where
  /-- Simulated public parameters word `pp`. -/
  pp : List Bool
  /-- Simulated master state `mskSim` passed to `encSim2`. -/
  mskSim : List Bool
  /-- Simulated function secret key word `sk_f`. -/
  sk : List Bool
  /-- Simulated challenge ciphertext word `ct^*`. -/
  ct : List Bool

/-- Framed binary encoding of `PHFESimState`. -/
enc_structure encPHFESimState : PHFESimState where
  pp : encBits, mskSim : encBits, sk : encBits, ct : encBits

/-- Input record to `PHFESimulator.simChallenge`: `(secParam, fn, pubIn, evalOut)`. -/
structure PHFESimInput (F : PHFEFunctionality) where
  /-- Security parameter (unary). -/
  secParam : ℕ
  /-- Function descriptor `f`. -/
  fn : F.Fn secParam
  /-- Public input `X`. -/
  pubIn : F.PubVec secParam fn
  /-- Evaluation output `z = f(X, Y)`. -/
  evalOut : F.OutVec secParam fn

/-- Tuple encoding for `encPHFESimInput F`: unary `secParam`, unary `privLen`, encoded function
descriptor, public input vector, and evaluation output vector. -/
abbrev encPHFESimInputFields :=
  encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encBits)))

/-- Framed binary encoding of `PHFESimInput F`: `(1^κ, 1^{|Y|}, F.encFn κ fn, pubIn, evalOut)`.
Including `encUnary (F.privLen secParam fn)` ensures a strict-PPT simulator receives `|Y|` in unary
so its running time and simulated public-parameter length can scale with `|Y|`, matching
`PPGen(1^κ, 1^{|X|}, 1^{|Y|})`. -/
@[expose] def encPHFESimInput (F : PHFEFunctionality) : PHFESimInput F ↪ List Bool :=
  ⟨fun x => encPHFESimInputFields
      (x.secParam, F.privLen x.secParam x.fn, F.encFn x.secParam x.fn,
        PrimeLWE.encZModVec (F.pubLen x.secParam x.fn) (F.prime x.secParam) x.pubIn,
        PrimeLWE.encZModVec (F.outLen x.secParam x.fn) (F.prime x.secParam) x.evalOut), by
    rintro ⟨κ₁, f₁, X₁, z₁⟩ ⟨κ₂, f₂, X₂, z₂⟩ h
    have h0 := encPHFESimInputFields.injective h
    simp only [Prod.mk.injEq] at h0
    obtain ⟨rfl, -, hf, hX, hz⟩ := h0
    have hf' := (F.encFn κ₁).injective hf
    subst hf'
    have hX' := (PrimeLWE.encZModVec (F.pubLen κ₁ f₁) (F.prime κ₁)).injective hX
    have hz' := (PrimeLWE.encZModVec (F.outLen κ₁ f₁) (F.prime κ₁)).injective hz
    subst hX'
    subst hz'
    rfl⟩

/-- Unfolding lemma for `encPHFESimInput`. -/
@[simp] theorem encPHFESimInput_apply (F : PHFEFunctionality) (x : PHFESimInput F) :
    encPHFESimInput F x = encPHFESimInputFields
      (x.secParam, F.privLen x.secParam x.fn, F.encFn x.secParam x.fn,
        PrimeLWE.encZModVec (F.pubLen x.secParam x.fn) (F.prime x.secParam) x.pubIn,
        PrimeLWE.encZModVec (F.outLen x.secParam x.fn) (F.prime x.secParam) x.evalOut) := rfl

/-- Projecting the encoded field tuple `(secParam, privLen, fn, pubIn, evalOut)` from
`encPHFESimInput F` is computable in polynomial time. -/
theorem encPHFESimInput_fields_polyTime (F : PHFEFunctionality) :
    ComputableInPolyTime
      (fun x : PHFESimInput F =>
        (x.secParam, F.privLen x.secParam x.fn, F.encFn x.secParam x.fn,
          PrimeLWE.encZModVec (F.pubLen x.secParam x.fn) (F.prime x.secParam) x.pubIn,
          PrimeLWE.encZModVec (F.outLen x.secParam x.fn) (F.prime x.secParam) x.evalOut))
      (encPHFESimInput F) encPHFESimInputFields :=
  ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl

/-- Input record to `PHFESimulator.encSim2(1^κ, mskSim, X_i, Y_i)`. -/
structure PHFESimEncInput (F : PHFEFunctionality) where
  /-- Security parameter and input dimensions `(κ, |X|, |Y|)`. -/
  dims : PHFEPPGenInput
  /-- Simulated master state word `mskSim`. -/
  mskSim : List Bool
  /-- Public input vector `X_i`. -/
  pubIn : Fin dims.nPub → ZMod (F.prime dims.secParam)
  /-- Private input vector `Y_i`. -/
  privIn : Fin dims.nPriv → ZMod (F.prime dims.secParam)

/-- Framed binary encoding of `PHFESimEncInput F`. -/
enc_structure encPHFESimEncInput (F : PHFEFunctionality) : PHFESimEncInput F where
  dims : encPHFEPPGenInput, mskSim : encBits,
  pubIn : (PrimeLWE.encZModVec dims.nPub (F.prime dims.secParam))
    using (PrimeLWE.encZModVec dims.nPub (F.prime dims.secParam)).injective,
  privIn : (PrimeLWE.encZModVec dims.nPriv (F.prime dims.secParam))
    using (PrimeLWE.encZModVec dims.nPriv (F.prime dims.secParam)).injective

/-! ### `SKPHFE` syntax, efficiency, correctness, linear ciphertext size, and SIM security -/

/-- **Secret-key PHFE (`SKPHFE`)** for functionality `F` (JLS21, Appendix A, Def A.1, p. 36). -/
structure SKPHFE (F : PHFEFunctionality) where
  /-- Public-parameter generation `PPGen(1^κ, 1^{|X|}, 1^{|Y|})`. -/
  ppGen : (κ nPub nPriv : ℕ) → ProbComp (List Bool)
  /-- Master secret key setup `Setup(1^κ, pp)`. -/
  setup : (κ : ℕ) → (pp : List Bool) → ProbComp (List Bool)
  /-- Secret key generation `KeyGen(1^κ, pp, msk, f)`. -/
  keyGen : (κ : ℕ) → (pp msk : List Bool) → (f : F.Fn κ) → ProbComp (List Bool)
  /-- Encryption `Enc(1^κ, pp, msk, X, Y)` of public/private input split `(X, Y)`. -/
  enc : (κ : ℕ) → (pp msk : List Bool) → (nPub nPriv : ℕ) →
    (Fin nPub → ZMod (F.prime κ)) → (Fin nPriv → ZMod (F.prime κ)) → ProbComp (List Bool)
  /-- Deterministic decryption `Dec(1^κ, 1^B, pp, sk_f, X, ct)` searching outputs in `[-B, B]`. -/
  dec : (κ outBound : ℕ) → (pp sk : List Bool) → (nPub m : ℕ) →
    (Fin nPub → ZMod (F.prime κ)) → (ct : List Bool) → Option (Fin m → ZMod (F.prime κ))

/-- Simulator for multi-CT weakly-selective PHFE security (JLS21, Definition A.3, p. 37):
`simChallenge` simulates `(pp, mskSim, sk_f, ct^*)` from `(1^κ, f, X, f(X, Y))` alone, and
`encSim2` simulates each additional honest ciphertext `ct_i` from `(1^κ, mskSim, X_i, Y_i)`. -/
structure PHFESimulator (F : PHFEFunctionality) where
  /-- Challenge-slot simulator `Sim(1^κ, f, X, z) → (pp, mskSim, sk_f, ct^*)`. -/
  simChallenge : (κ : ℕ) → (f : F.Fn κ) → F.PubVec κ f → F.OutVec κ f → ProbComp PHFESimState
  /-- Honest-slot ciphertext simulator `Enc~_2(1^κ, mskSim, X_i, Y_i)`. -/
  encSim2 : (κ : ℕ) → (mskSim : List Bool) → (nPub nPriv : ℕ) →
    (Fin nPub → ZMod (F.prime κ)) → (Fin nPriv → ZMod (F.prime κ)) → ProbComp (List Bool)

namespace PHFESimulator
/-- Uniform strict-PPT efficiency of a multi-CT PHFE simulator. -/
structure IsPPT {F : PHFEFunctionality} (Sim : PHFESimulator F) : Prop where
  /-- `simChallenge` is uniform strict PPT. -/
  simChallenge_ppt : IsPPTOn (encPHFESimInput F) encPHFESimState
    (fun x => Sim.simChallenge x.secParam x.fn x.pubIn x.evalOut)
  /-- `encSim2` is uniform strict PPT. -/
  encSim2_ppt : IsPPTOn (encPHFESimEncInput F) encBits
    (fun x => Sim.encSim2 x.dims.secParam x.mskSim x.dims.nPub x.dims.nPriv x.pubIn x.privIn)

/-- Ideal encoded multi-CT view distribution produced by `Sim` on `(κ, f, X, f(X, Y))` and
additional honest inputs `auxInputs`. -/
@[expose] noncomputable def idealViewDist {F : PHFEFunctionality} (Sim : PHFESimulator F)
    (κ : ℕ) (f : F.Fn κ) (X : F.PubVec κ f) (Y : F.PrivVec κ f)
    (auxInputs : List (PHFEInputPair F κ f)) : PMF (List Bool) :=
  (ProbComp.eval do
    let st ← Sim.simChallenge κ f X (F.eval κ f X Y)
    let auxCts ← auxInputs.mapM fun p =>
      Sim.encSim2 κ st.mskSim (F.pubLen κ f) (F.privLen κ f) p.pubIn p.privIn
    return (⟨st.pp, st.sk, st.ct, auxCts⟩ : PHFEView)).map encPHFEView
end PHFESimulator

namespace SKPHFE
variable {F : PHFEFunctionality} (E : SKPHFE F)

/-- Uniform strict-PPT efficiency of `SKPHFE`. -/
structure IsPPT : Prop where
  /-- `ppGen` is uniform strict PPT. -/
  ppGen_ppt : IsPPTOn encPHFEPPGenInput encBits (fun x => E.ppGen x.secParam x.nPub x.nPriv)
  /-- `setup` is uniform strict PPT. -/
  setup_ppt : IsPPTOn encPHFESetupInput encBits (fun x => E.setup x.secParam x.pp)
  /-- `keyGen` is uniform strict PPT. -/
  keyGen_ppt : IsPPTOn (encPHFEKeyGenInput F) encBits (fun x => E.keyGen x.secParam x.pp x.msk x.fn)
  /-- `enc` is uniform strict PPT. -/
  enc_ppt : IsPPTOn (encPHFEEncInput F) encBits
    (fun x => E.enc x.dims.secParam x.pp x.msk x.dims.nPub x.dims.nPriv x.pubIn x.privIn)
  /-- `dec` is deterministic polynomial time on `(1^κ, 1^B, pp, sk, X, ct)`. -/
  dec_poly : ComputableInPolyTime
    (fun x : PHFEDecInput F =>
      (⟨x.secParam, x.outLen,
        E.dec x.secParam x.outBound x.pp x.sk x.nPub x.outLen x.pubIn x.ct⟩ : PHFEOutput F))
    (encPHFEDecInput F) (encPHFEOutput F)

/-- **Bounded-output correctness** (JLS21 Appendix A, Definition A.2, p. 36): for every runtime
output-magnitude bound `outBound`, function `f`, and `(X, Y)` with `OutBounded outBound`,
decryption with unary bound `outBound` recovers `some (F.eval κ f X Y)`. -/
@[expose] def Correct : Prop :=
  ∀ (κ outBound : ℕ) (f : F.Fn κ) (X : F.PubVec κ f) (Y : F.PrivVec κ f),
    F.OutBounded outBound κ f X Y →
    ∀ pp ∈ (ProbComp.eval (E.ppGen κ (F.pubLen κ f) (F.privLen κ f))).support,
      ∀ msk ∈ (ProbComp.eval (E.setup κ pp)).support,
        ∀ sk ∈ (ProbComp.eval (E.keyGen κ pp msk f)).support,
          ∀ ct ∈ (ProbComp.eval (E.enc κ pp msk _ _ X Y)).support,
            E.dec κ outBound pp sk _ _ X ct = some (F.eval κ f X Y)

/-- **Linear ciphertext size** (JLS21 Appendix A, linear efficiency property, p. 36):
`|ct| ≤ p κ * (|X| + |Y| + 1)`. -/
@[expose] def HasLinearCiphertext : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ (κ nPub nPriv : ℕ) (X : Fin nPub → ZMod (F.prime κ)) (Y : Fin nPriv → ZMod (F.prime κ)),
      ∀ pp ∈ (ProbComp.eval (E.ppGen κ nPub nPriv)).support,
        ∀ msk ∈ (ProbComp.eval (E.setup κ pp)).support,
          ∀ ct ∈ (ProbComp.eval (E.enc κ pp msk nPub nPriv X Y)).support,
            ct.length ≤ p κ * (nPub + nPriv + 1)

/-- Real encoded multi-CT weakly-selective view `(pp, sk_f, ct^*, [ct_1, ..., ct_{Q_ct}])`. -/
@[expose] noncomputable def realViewDist (κ : ℕ) (f : F.Fn κ)
    (X : F.PubVec κ f) (Y : F.PrivVec κ f)
    (auxInputs : List (PHFEInputPair F κ f)) : PMF (List Bool) :=
  (ProbComp.eval do
    let pp ← E.ppGen κ (F.pubLen κ f) (F.privLen κ f)
    let msk ← E.setup κ pp
    let sk ← E.keyGen κ pp msk f
    let ct ← E.enc κ pp msk _ _ X Y
    let auxCts ← auxInputs.mapM fun p =>
      E.enc κ pp msk (F.pubLen κ f) (F.privLen κ f) p.pubIn p.privIn
    return (⟨pp, sk, ct, auxCts⟩ : PHFEView)).map encPHFEView

/-- Concrete `(sizeBound, err)` multi-CT multi-output weakly-selective SIM security on a concrete
query `(f, X, Y, auxInputs)` at parameter `κ` and width `w` (JLS21 Appendix A, Definition A.3,
p. 37). -/
@[expose] def IsSimSecureAt (Sim : PHFESimulator F) (κ w sizeBound : ℕ) (err : ℝ≥0)
    (f : F.Fn κ) (X : F.PubVec κ f) (Y : F.PrivVec κ f)
    (auxInputs : List (PHFEInputPair F κ f)) : Prop :=
  CircuitIndistinguishableAt w sizeBound err
    (E.realViewDist κ f X Y auxInputs) (Sim.idealViewDist κ f X Y auxInputs)

/-- Monotonicity of concrete multi-CT weakly-selective SIM security in `(sizeBound, err)`. -/
theorem IsSimSecureAt.mono {E : SKPHFE F} {Sim : PHFESimulator F}
    {κ w sizeBound₁ sizeBound₂ : ℕ} {err₁ err₂ : ℝ≥0}
    {f : F.Fn κ} {X : F.PubVec κ f} {Y : F.PrivVec κ f}
    {auxInputs : List (PHFEInputPair F κ f)}
    (h : E.IsSimSecureAt Sim κ w sizeBound₂ err₁ f X Y auxInputs)
    (hsize : sizeBound₁ ≤ sizeBound₂) (herr : err₁ ≤ err₂) :
    E.IsSimSecureAt Sim κ w sizeBound₁ err₂ f X Y auxInputs :=
  CircuitIndistinguishableAt.mono h hsize herr

/-- Concrete multi-CT weakly-selective `SIM → IND` with factor-`2` error loss on same-eval
pairs. -/
theorem IsSimSecureAt.ind_of_same_eval {E : SKPHFE F} {Sim : PHFESimulator F}
    {κ w sizeBound : ℕ} {err : ℝ≥0} {f : F.Fn κ} {X : F.PubVec κ f} {Y₀ Y₁ : F.PrivVec κ f}
    {auxInputs : List (PHFEInputPair F κ f)}
    (h₀ : E.IsSimSecureAt Sim κ w sizeBound err f X Y₀ auxInputs)
    (h₁ : E.IsSimSecureAt Sim κ w sizeBound err f X Y₁ auxInputs)
    (hEq : F.eval κ f X Y₀ = F.eval κ f X Y₁) :
    CircuitIndistinguishableAt w sizeBound (2 * err)
      (E.realViewDist κ f X Y₀ auxInputs) (E.realViewDist κ f X Y₁ auxInputs) := by
  have hId : Sim.idealViewDist κ f X Y₀ auxInputs = Sim.idealViewDist κ f X Y₁ auxInputs := by
    simp only [PHFESimulator.idealViewDist, hEq]
  dsimp only [IsSimSecureAt] at h₀ h₁
  rw [← hId] at h₁
  simpa only [two_mul] using h₀.trans h₁.symm

/-- **Sub-exponential multi-CT multi-output weakly-selective SIM security** (JLS21 Appendix A,
Definition A.3, p. 37). -/
@[expose] def IsSubExpSimSecure : Prop :=
  ∃ (Sim : PHFESimulator F), Sim.IsPPT ∧ ∃ d : ℕ, 0 < d ∧
    ∀ (f : (κ : ℕ) → F.Fn κ) (X : (κ : ℕ) → F.PubVec κ (f κ))
      (Y : (κ : ℕ) → F.PrivVec κ (f κ))
      (auxInputs : (κ : ℕ) → List (PHFEInputPair F κ (f κ))),
      F.IsValidQuery f auxInputs →
      ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
        SubExpCircuitIndistinguishableWithExp d width
          (fun κ => E.realViewDist κ (f κ) (X κ) (Y κ) (auxInputs κ))
          (fun κ => Sim.idealViewDist κ (f κ) (X κ) (Y κ) (auxInputs κ))

/-- Sub-exponential multi-CT weakly-selective SIM security yields concrete `IsSimSecureAt` bounds
at every sufficiently large `κ` and `m ^ d ≤ κ` for every valid query family. -/
theorem IsSubExpSimSecure.eventually_isSimSecureAt {E : SKPHFE F} (h : E.IsSubExpSimSecure) :
    ∃ (Sim : PHFESimulator F), Sim.IsPPT ∧ ∃ d : ℕ, 0 < d ∧
      ∀ (f : (κ : ℕ) → F.Fn κ) (X : (κ : ℕ) → F.PubVec κ (f κ))
        (Y : (κ : ℕ) → F.PrivVec κ (f κ))
        (auxInputs : (κ : ℕ) → List (PHFEInputPair F κ (f κ))),
        F.IsValidQuery f auxInputs →
        ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
          ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
            E.IsSimSecureAt Sim κ (width κ) (2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹
              (f κ) (X κ) (Y κ) (auxInputs κ) := by
  obtain ⟨Sim, hPPT, d, hd, hsec⟩ := h
  refine ⟨Sim, hPPT, d, hd, fun f X Y auxInputs hV => ?_⟩
  obtain ⟨w, hw, -, -, -, hS⟩ := hsec f X Y auxInputs hV
  exact ⟨w, hw, hS⟩

/-- Sub-exponential multi-CT weakly-selective `SIM → IND` for same-evaluation pairs. -/
theorem IsSubExpSimSecure.subExpIND_of_same_eval {E : SKPHFE F}
    (h : E.IsSubExpSimSecure) (f : (κ : ℕ) → F.Fn κ)
    (X : (κ : ℕ) → F.PubVec κ (f κ)) (Y₀ Y₁ : (κ : ℕ) → F.PrivVec κ (f κ))
    (auxInputs : (κ : ℕ) → List (PHFEInputPair F κ (f κ)))
    (hV : F.IsValidQuery f auxInputs)
    (hEq : ∀ κ, F.eval κ (f κ) (X κ) (Y₀ κ) = F.eval κ (f κ) (X κ) (Y₁ κ)) :
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ SubExpCircuitIndistinguishable width
      (fun κ => E.realViewDist κ (f κ) (X κ) (Y₀ κ) (auxInputs κ))
      (fun κ => E.realViewDist κ (f κ) (X κ) (Y₁ κ) (auxInputs κ)) := by
  obtain ⟨Sim, -, _, _, hsec⟩ := h
  obtain ⟨w₀, hw₀, h0⟩ := hsec f X Y₀ auxInputs hV
  obtain ⟨w₁, hw₁, h1⟩ := hsec f X Y₁ auxInputs hV
  have h1' := h1.of_width_le fun κ => Nat.le_add_left (w₁ κ) (w₀ κ)
  have hId : (fun κ => Sim.idealViewDist κ (f κ) (X κ) (Y₀ κ) (auxInputs κ)) =
      (fun κ => Sim.idealViewDist κ (f κ) (X κ) (Y₁ κ) (auxInputs κ)) :=
    funext fun κ => by simp only [PHFESimulator.idealViewDist, hEq κ]
  rw [← hId] at h1'
  exact ⟨fun κ => w₀ κ + w₁ κ, by fun_prop,
    ((h0.of_width_le fun κ => Nat.le_add_right (w₀ κ) (w₁ κ)).trans h1'.symm).subExp⟩

/-- Sub-exponential multi-CT weakly-selective SIM security implies nonuniform `P/poly` SIM
security. -/
theorem IsSubExpSimSecure.nonuniformSim {E : SKPHFE F} (h : E.IsSubExpSimSecure) :
    ∃ Sim : PHFESimulator F, Sim.IsPPT ∧
      ∀ (f : (κ : ℕ) → F.Fn κ) (X : (κ : ℕ) → F.PubVec κ (f κ))
        (Y : (κ : ℕ) → F.PrivVec κ (f κ))
        (auxInputs : (κ : ℕ) → List (PHFEInputPair F κ (f κ))),
        F.IsValidQuery f auxInputs →
        NonuniformlyIndistinguishable
          (fun κ => E.realViewDist κ (f κ) (X κ) (Y κ) (auxInputs κ))
          (fun κ => Sim.idealViewDist κ (f κ) (X κ) (Y κ) (auxInputs κ)) := by
  obtain ⟨Sim, hPPT, _, _, hsec⟩ := h
  exact ⟨Sim, hPPT, fun f X Y auxInputs hV =>
    let ⟨_, hw, hSub⟩ := hsec f X Y auxInputs hV; hSub.nonuniformlyIndistinguishable hw⟩
end SKPHFE

end Cslib.Crypto.PHFE
