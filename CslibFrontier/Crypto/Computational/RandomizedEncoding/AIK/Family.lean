/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Basic
public import CslibFrontier.Foundations.Data.BitString.List

import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform Families and Strict-PPT Boolean Randomized Encodings

Defines uniform word-level input records (`EncodeInput`, `DecodeInput`, `SimInput`), their readable
injective encodings (`encEncodeInput`, `encDecodeInput`, `encSimInput`), description-indexed
families of Boolean randomized encodings (`BitRandomizedEncodingFamily`,
`BitRandomizedEncodingFamily.comap`), and the uniform polynomial-time / strict-PPT efficiency
certificate (`BitRandomizedEncodingFamily.IsUniformPPT`) together with pullback composition
(`IsUniformPPT.comp`) and the derived strict-PPT randomized encoder (`IsUniformPPT.encode_ppt`).

## Main definitions

* `Cslib.Crypto.RandomizedEncoding.AIK.EncodeInput`, `DecodeInput`, `SimInput`: input records for
  uniform deterministic encoding, deterministic decoding, and probabilistic simulation.
* `Cslib.Crypto.RandomizedEncoding.AIK.encEncodeInput`, `encDecodeInput`, `encSimInput`: readable
  injective bit-list encodings generated via `enc_structure`.
* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncodingFamily`,
  `BitRandomizedEncodingFamily.comap`: description-indexed randomized encoding families and
  pullback along description compilers.
* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncodingFamily.IsUniformPPT`: uniform
  polynomial-time / strict-PPT efficiency predicate over an encoding `encDesc : Desc ↪ List Bool`.

## Main results

* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncodingFamily.IsUniformPPT.comp`: pulling back
  a uniformly efficient family along a polynomial-time compiler preserves `IsUniformPPT`.
* `Cslib.Crypto.RandomizedEncoding.AIK.BitRandomizedEncodingFamily.IsUniformPPT.encode_ppt`:
  derives a uniform strict-PPT randomized encoder from `IsUniformPPT`.

## References

* B. Applebaum, Y. Ishai, E. Kushilevitz, *Cryptography in NC^0*, FOCS 2004 / SIAM J. Comput.,
  2006.
* [Y. Ishai, E. Kushilevitz, *Perfect constant-round secure computation via perfect randomizing
  polynomials*][IshaiKushilevitz2002].
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `4da8150a4b18a572c4207698f845d581e345ee3d`):
  - Bolton Bailey and Samuel Schlesinger:
    `CslibFrontier/Foundations/Data/BitString/List.lean` (`BitString.ofList`,
    `BitString.ofList_ofFn`).
  - Christian Reitwiessner and Samuel Schlesinger:
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`.
  - Samuel Schlesinger:
    `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Basic.lean`,
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/BitString.lean`,
    `CslibFrontier/Computability/Probabilistic/PPT.lean`,
    `CslibFrontier/Computability/Probabilistic/PPT/Capture.lean`,
    `CslibFrontier/Computability/Probabilistic/Sampling/BitString.lean`, and
    `CslibFrontier/Tactic/PolyTime.lean`.
-/

public section

namespace Cslib.Crypto.RandomizedEncoding.AIK

open Cslib Cslib.BitString Cslib.Probability
open Turing.MultiTapeTM

/-- Input record for uniform deterministic encoding: a scheme description `desc` paired with raw
input bits `input` and randomness bits `rand`. -/
structure EncodeInput (Desc : Type) where
  /-- Encoded scheme or circuit description. -/
  desc : Desc
  /-- Raw input bit string. -/
  input : List Bool
  /-- Raw randomness bit string. -/
  rand : List Bool

/-- Input record for uniform deterministic decoding: a scheme description `desc` paired with a raw
encoded bit string `encoding`. -/
structure DecodeInput (Desc : Type) where
  /-- Encoded scheme or circuit description. -/
  desc : Desc
  /-- Raw encoded bit string. -/
  encoding : List Bool

/-- Input record for uniform simulation: a scheme description `desc` paired with the target Boolean
output `output`. -/
structure SimInput (Desc : Type) where
  /-- Encoded scheme or circuit description. -/
  desc : Desc
  /-- Target Boolean output bit to simulate. -/
  output : Bool

/-- Injective bit-list encoding of `EncodeInput Desc`: `desc` followed by `input` and `rand`. -/
enc_structure encEncodeInput (Desc : Type) (encDesc : Desc ↪ List Bool) : EncodeInput Desc where
  desc : encDesc,
  input : encBits,
  rand : encBits

/-- Injective bit-list encoding of `DecodeInput Desc`: `desc` followed by `encoding`. -/
enc_structure encDecodeInput (Desc : Type) (encDesc : Desc ↪ List Bool) : DecodeInput Desc where
  desc : encDesc,
  encoding : encBits

/-- Injective bit-list encoding of `SimInput Desc`: `desc` followed by `output`. -/
enc_structure encSimInput (Desc : Type) (encDesc : Desc ↪ List Bool) : SimInput Desc where
  desc : encDesc,
  output : encBool

/-- A family of randomized encodings indexed by scheme/circuit descriptions `Desc`. -/
structure BitRandomizedEncodingFamily (Desc : Type) where
  /-- Input bit length for each description `d`. -/
  inputLen : Desc → ℕ
  /-- Concrete randomized encoding for description `d`. -/
  encoding : (d : Desc) → BitRandomizedEncoding (inputLen d)

/-- Pull back a `BitRandomizedEncodingFamily` along a description compiler `compile`. -/
@[expose] def BitRandomizedEncodingFamily.comap {Desc₁ Desc₂ : Type}
    (F : BitRandomizedEncodingFamily Desc₂) (compile : Desc₁ → Desc₂) :
    BitRandomizedEncodingFamily Desc₁ where
  inputLen d := F.inputLen (compile d)
  encoding d := F.encoding (compile d)

/-- Uniform polynomial-time / strict-PPT efficiency certificate for a family of randomized
encodings over `encDesc : Desc ↪ List Bool`. -/
structure BitRandomizedEncodingFamily.IsUniformPPT {Desc : Type} (encDesc : Desc ↪ List Bool)
    (F : BitRandomizedEncodingFamily Desc) : Prop where
  /-- Randomness length is computable in polynomial time in unary. -/
  randLen_poly : ComputableInPolyTime (fun d => (F.encoding d).randLen) encDesc encUnary
  /-- Output length is computable in polynomial time in unary. -/
  outLen_poly : ComputableInPolyTime (fun d => (F.encoding d).outLen) encDesc encUnary
  /-- Deterministic encoding `(d, x, r) ↦ E_d(x; r)` is computable in polynomial time. -/
  encode_poly : ComputableInPolyTime
    (fun inp : EncodeInput Desc =>
      List.ofFn ((F.encoding inp.desc).encode
        (BitString.ofList (F.inputLen inp.desc) inp.input)
        (BitString.ofList (F.encoding inp.desc).randLen inp.rand)))
    (encEncodeInput Desc encDesc) encBits
  /-- Deterministic decoding `(d, y) ↦ Dec_d(y)` is computable in polynomial time. -/
  decode_poly : ComputableInPolyTime
    (fun inp : DecodeInput Desc =>
      (F.encoding inp.desc).decode (BitString.ofList (F.encoding inp.desc).outLen inp.encoding))
    (encDecodeInput Desc encDesc) encBool
  /-- Ideal simulator `(d, b) ↦ Sim_d(b)` is uniform strict PPT. -/
  sim_ppt : IsPPTOn (encSimInput Desc encDesc) encBits
    (fun inp : SimInput Desc =>
      encBitString (F.encoding inp.desc).outLen <$> (F.encoding inp.desc).sim inp.output)

/-- Pulling back a uniformly efficient family along a polynomial-time compiler preserves
`IsUniformPPT`. -/
theorem BitRandomizedEncodingFamily.IsUniformPPT.comp {Desc₁ Desc₂ : Type}
    {encDesc₁ : Desc₁ ↪ List Bool} {encDesc₂ : Desc₂ ↪ List Bool}
    {F : BitRandomizedEncodingFamily Desc₂} (hF : F.IsUniformPPT encDesc₂)
    {compile : Desc₁ → Desc₂} (hcomp : ComputableInPolyTime compile encDesc₁ encDesc₂) :
    (F.comap compile).IsUniformPPT encDesc₁ where
  randLen_poly := hF.randLen_poly.comp hcomp
  outLen_poly := hF.outLen_poly.comp hcomp
  encode_poly :=
    (hF.encode_poly.comp (by polytime : ComputableInPolyTime
      (fun inp : EncodeInput Desc₁ => EncodeInput.mk (compile inp.desc) inp.input inp.rand)
      (encEncodeInput Desc₁ encDesc₁) (encEncodeInput Desc₂ encDesc₂))).of_enc_eq fun _ => rfl
  decode_poly :=
    (hF.decode_poly.comp (by polytime : ComputableInPolyTime
      (fun inp : DecodeInput Desc₁ => DecodeInput.mk (compile inp.desc) inp.encoding)
      (encDecodeInput Desc₁ encDesc₁) (encDecodeInput Desc₂ encDesc₂))).of_enc_eq fun _ => rfl
  sim_ppt :=
    (hF.sim_ppt.preprocess (by polytime : ComputableInPolyTime
      (fun inp : SimInput Desc₁ => SimInput.mk (compile inp.desc) inp.output)
      (encSimInput Desc₁ encDesc₁) (encSimInput Desc₂ encDesc₂))).congr fun _ => rfl

/-- Uniform strict-PPT randomized encoder derived from `IsUniformPPT`: samples uniform randomness
of length `randLen d` and runs `encode_poly`. -/
theorem BitRandomizedEncodingFamily.IsUniformPPT.encode_ppt {Desc : Type}
    {encDesc : Desc ↪ List Bool} {F : BitRandomizedEncodingFamily Desc}
    (h : F.IsUniformPPT encDesc) :
    IsPPTOn (encProd encDesc encBits) encBits
      (fun p : Desc × List Bool =>
        encBitString (F.encoding p.1).outLen <$>
          (F.encoding p.1).encComp (BitString.ofList (F.inputLen p.1) p.2)) := by
  have hrand : IsPPTOn (encProd encDesc encBits) encBits
      (fun p : Desc × List Bool =>
        encBitString (F.encoding p.1).randLen <$>
          ProbComp.uniform (BitString (F.encoding p.1).randLen)) :=
    (h.randLen_poly.comp (by polytime)).uniformBitString
  have hpack : ComputableInPolyTime
      (fun q : (Desc × List Bool) × List Bool => EncodeInput.mk q.1.1 q.1.2 q.2)
      (encProd (encProd encDesc encBits) encBits) (encEncodeInput Desc encDesc) := by
    polytime
  refine (hrand.keep_input.map (h.encode_poly.comp hpack)).congr fun p => ?_
  simp only [BitRandomizedEncoding.encComp, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
    encBitString_apply, BitString.ofList_ofFn]

end Cslib.Crypto.RandomizedEncoding.AIK
