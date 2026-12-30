/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearZip
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.DualPairingAlgebra
public import CslibFrontier.Crypto.Computational.Pairing.BoundedDLog
public import CslibFrontier.Crypto.Computational.Pairing.SXDH
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Linear-`msk` Function-Hiding IPFE Core (Nested `ALS16`)

Implements the strictly additive linear-`msk` multi-key multi-ciphertext function-hiding
inner-product functional encryption (`FH-IPFE`) scheme over asymmetric prime-order bilinear groups
(`BiDecodablePairingGroupFamily` and `PrimePairingSetup`) using nested `k = 1`
Agrawal-Libert-Stehle (CRYPTO 2016) in the double-slot architecture of Lin (CRYPTO 2017,
Section 4.1).

The master secret key stores `8 * ℓ + 6` scalars modulo `q` (two DDH secrets `(a, b)`, four header
mask scalars `(w'0, w'1, v'0, v'1)`, and `2 * ℓ` four-scalar slot entries `((w_i, v_i), (w'_i,
v'_i))`), eliminating `O(ℓ^2)` dual-basis matrices and `GL_N` matrix inversion completely. Both
keys (`G₀^{2 * ℓ + 4}`) and ciphertexts (`G₁^{2 * ℓ + 4}`) have size linear in `ℓ + 1`, and the
streaming ciphertext builder (`linFHEncDetWord`) avoids logarithmic zip overhead via `LinearZip`.

This module provides the core scheme algorithms, exact inner-product cancellation, bounded-`GT`
decryption correctness/soundness/rejection, an unconditional degree-1/1 `O(|encList encNat v| + ℓ)`
certificate for `padZero`, a `ComputableInOWithOutput` certificate for `decLinFHMskData.decode` in
`O(|w| + (|frames| + 1) * (maxFrameLen + 1) ^ d)`, and generic in-the-exponent key/ciphertext
encoders (`linFHKeyInExp`, `linFHEncInExp`). Explicit linear-in-`ℓ` (times `poly(κ)`) streaming
runtime / `IsPPTOn` certificates for `linFHEncDetWord` and `linFHEnc` and sub-exponential 5-stage
security from `SubExpSXDH` live in companion modules.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.LinFHSlot`, `encLinFHSlot`, `decLinFHSlot`, `LinFHMskData`,
  `encLinFHMskData`, `decLinFHMskData`, `LinFHMsk`, `encLinFHMsk`: linear-size (`8 * ℓ + 6`
  scalars) master secret key and total decoders (`dec_structure`).
* `Cslib.Crypto.AdvancedEnc.IPFE.twoSlot`, `leftSlot`, `linFHKeyExps`, `linFHCtExps`:
  double-slot embeddings and nested `ALS16` exponent vectors of length `min |slots| |vec| + 4`.
* `Cslib.Crypto.AdvancedEnc.IPFE.linFHSetupGivenDesc`, `linFHSetup`, `linFHKeyGen`, `linFHEnc`,
  `linFHDecGT`, `linFHDec`, `linFHViewComp`, `linFHViewEnsemble`: word-level `ProbComp` / `Option`
  / `PMF` `FH-IPFE` algorithms and real-view distribution (`noncomputable` specifications; uniform
  strict-PPT / polynomial-time certificates live in the companion Time module).
* `Cslib.Crypto.AdvancedEnc.IPFE.linFHEncDetWord`, `linFHKeyInExp`, `linFHEncInExp`:
  streaming ciphertext builder and generic in-the-exponent key/ciphertext encoders.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.dotProduct_linFHKeyExps_linFHCtExps`,
  `linFHDecGT_correct`, `linFHDec_correct`, `linFHDec_correct_valMinAbs`, `linFHDec_sound`,
  `linFHDec_eq_none_of_length_ne`, `linFHDec_eq_none_of_gt`: exact inner-product cancellation,
  bounded-`GT` decryption correctness, soundness, and malformed/out-of-range rejection.
* `Cslib.Crypto.AdvancedEnc.IPFE.linFHKeyInExp_eq`, `linFHEncInExp_eq`: exact algebraic
  agreement of the in-the-exponent encoders with `linFHKeyExps` and `linFHCtExps`.
* `Cslib.Crypto.AdvancedEnc.IPFE.computableInDegree_padZero`,
  `computableInOWithOutput_padZero`, `linFHMsk_length_linear`,
  `computableInOWithOutput_decLinFHMskData`, `linFHEncDetWord_eq`: degree-1/1 zero-padding
  certificate, linear `msk` size, streaming `msk` decoder certificate, and exact agreement of
  streaming encryption with `linFHCtExps`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; Appendix A & B).
* [M. Abdalla, F. Bourse, A. De Caro, D. Pointcheval, *Simple Functional Encryption Schemes for
  Inner Products*][AbdallaBourseDeCaroPointcheval2015] (PKC 2015; inner-product FE background).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (p. 625).
* Nested `ALS16`-in-`ALS16` linear-`msk` FH-IPFE follows S. Agrawal, B. Libert, D. Stehle
  (CRYPTO 2016) and H. Lin (CRYPTO 2017, Section 4.1).
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `8b755031fb6c092f1aca190f0e1644b2e5198d9f`), including
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger), transitive
  `length_encNat_mono` (Christian Reitwiessner) and `PrimeOrderGroupFamily.groupMsmWord` /
  `negModNat` (Phillipp Schoppmann), and `LinearZip.lean`, `Decoder.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Decoder/Commands.lean`,
  `StreamPasses.lean`, `DualPairingAlgebra.lean`, `BoundedDLog.lean`, `SXDH.lean`,
  `CslibFrontier/Tactic/PolyTime.lean`, and `CslibFrontier/Tactic/SuppCases.lean`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Matrix

/-! ### 1. Unconditional degree-1/1 certificate for `padZero` -/

private theorem padZero_eq_take_append (ℓ : ℕ) (v : List ℕ) :
    padZero ℓ v = (v ++ List.replicate ℓ 0).take ℓ := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [length_padZero] at hi
  rw [getElem_padZero, List.getElem_take, List.getD_eq_getElem?_getD]
  by_cases hlt : i < v.length
  · rw [List.getElem_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
  · have hge : v.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge, List.getElem_replicate, List.getElem?_eq_none hge,
      Option.getD_none]

/-- Unconditional degree-1/1 linear-time and linear-space certificate for `padZero`. -/
theorem computableInDegree_padZero :
    ComputableInDegree (fun p : ℕ × List ℕ => padZero p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat) 1 1 :=
  (ComputableInDegree.padRight_of_enc_nil (encA := encNat) (a := 0) rfl).of_enc_eq fun p =>
    congrArg (encList encNat) (padZero_eq_take_append p.1 p.2)

/-- Unconditional `O(|encList encNat v| + ℓ)` time and charged-workspace certificate for
`padZero`. -/
theorem computableInOWithOutput_padZero :
    ComputableInOWithOutput (fun p : ℕ × List ℕ => padZero p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat)
      (fun p => (encList encNat p.2).length + p.1)
      (fun p => (encList encNat p.2).length + p.1) :=
  computableInDegree_padZero.inO_one.mono 3 (fun p => by enc_len) (fun p => by enc_len)

/-! ### 2. Linear-size master secret key (`8 * ℓ + 6` scalars) and streaming decoder -/

/-- One double-slot coordinate of the nested `ALS16` master secret key:
`(w_i, v_i, w'_{2 + i}, v'_{2 + i})`. -/
@[ext] structure LinFHSlot where
  /-- Outer `G₁` mask scalar `w_i`. -/ w : ℕ
  /-- Outer `G₁` mask scalar `v_i`. -/ v : ℕ
  /-- Inner `G₀` mask scalar `w'_{2 + i}`. -/ w' : ℕ
  /-- Inner `G₀` mask scalar `v'_{2 + i}`. -/ v' : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding and total polynomial-time decoder for `LinFHSlot`. -/
dec_structure encLinFHSlot decLinFHSlot : LinFHSlot where
  w : Decoder.nat, v : Decoder.nat, w' : Decoder.nat, v' : Decoder.nat

@[scoped grind =]
theorem decLinFHSlot_encLinFHSlot (sl : LinFHSlot) : decLinFHSlot.decode (encLinFHSlot sl) = sl :=
  decLinFHSlot.decode_enc sl

/-- Pure scalar payload of the linear-`msk` FH-IPFE master secret key (`8 * ℓ + 6` scalars). -/
structure LinFHMskData where
  /-- Outer `G₁`-DDH secret `a`. -/
  a : ℕ
  /-- Inner `G₀`-DDH secret `b`. -/
  b : ℕ
  /-- Inner header mask `w'_0` for coordinate `2`. -/
  w'0 : ℕ
  /-- Inner header mask `w'_1` for coordinate `3`. -/
  w'1 : ℕ
  /-- Inner header mask `v'_0` for coordinate `2`. -/
  v'0 : ℕ
  /-- Inner header mask `v'_1` for coordinate `3`. -/
  v'1 : ℕ
  /-- `2 * ℓ` four-scalar slot entries `((w_i, v_i), (w'_{2 + i}, v'_{2 + i}))`. -/
  slots : List LinFHSlot

/-- Framed binary encoding and total polynomial-time decoder for `LinFHMskData`. -/
dec_structure encLinFHMskData decLinFHMskData : LinFHMskData where
  a : Decoder.nat,
  b : Decoder.nat,
  w'0 : Decoder.nat,
  w'1 : Decoder.nat,
  v'0 : Decoder.nat,
  v'1 : Decoder.nat,
  slots : (Decoder.list decLinFHSlot)

/-- Tail bit word of `encLinFHMskData` holding the framed `slots` list. -/
@[expose] def linFHMskDataSlotsTail (w : List Bool) : List Bool :=
  dropDelimited (dropDelimited (dropDelimited (dropDelimited (dropDelimited (dropDelimited w)))))

private theorem decLinFHMskData_cost_bound (dm cfr : ℕ) (w : List Bool)
    (hfr : (encList encBits (frames (linFHMskDataSlotsTail w))).length ≤ cfr * (w.length + 1)) :
    w.length + (w.length + (w.length + (w.length + (w.length + (w.length +
      (w.length + ((encList encBits (frames (linFHMskDataSlotsTail w))).length +
        ((frames (linFHMskDataSlotsTail w)).length + 1) *
          (listMax (fun a => (encBits a).length) (frames (linFHMskDataSlotsTail w)) + 1) ^
            dm))))))) ≤
    (cfr + 10) * (w.length +
      ((frames (linFHMskDataSlotsTail w)).length + 1) *
        (listMax List.length (frames (linFHMskDataSlotsTail w)) + 1) ^ dm + 1) := by
  have hlm : listMax (fun a => (encBits a).length) (frames (linFHMskDataSlotsTail w)) =
      listMax List.length (frames (linFHMskDataSlotsTail w)) := by
    simp only [encBits_apply]
  rw [hlm]
  set X := ((frames (linFHMskDataSlotsTail w)).length + 1) *
    (listMax List.length (frames (linFHMskDataSlotsTail w)) + 1) ^ dm
  have hX : X ≤ (cfr + 10) * X := Nat.le_mul_of_pos_left X (by omega)
  nlinarith

/-- Streaming `ComputableInOWithOutput` certificate for `decLinFHMskData.decode`: time and charged
workspace are `O(|w| + (|frames| + 1) * (maxFrameLen + 1) ^ d)` (linear in the number of slot
frames, polynomial in maximum frame length). -/
theorem computableInOWithOutput_decLinFHMskData :
    ∃ d, ComputableInOWithOutput decLinFHMskData.decode encBits encLinFHMskData
      (fun w => w.length + ((frames (linFHMskDataSlotsTail w)).length + 1) *
        (listMax List.length (frames (linFHMskDataSlotsTail w)) + 1) ^ d)
      (fun w => w.length + ((frames (linFHMskDataSlotsTail w)).length + 1) *
        (listMax List.length (frames (linFHMskDataSlotsTail w)) + 1) ^ d) := by
  have hund : ComputableInOWithOutput undelimit encBits encBits
      (fun w => w.length) (fun w => w.length) :=
    ComputableInOWithOutput.of_linear Internal.DecoderWords.undelimit_degree
  have hdrop : ComputableInOWithOutput dropDelimited encBits encBits
      (fun w => w.length) (fun w => w.length) :=
    ComputableInOWithOutput.of_linear Internal.DecoderWords.dropDelimited_degree
  have hnat : ComputableInOWithOutput ofBits encBits encNat
      (fun w => w.length) (fun w => w.length) := ComputableInOWithOutput.bitsToNat
  have hfr : ComputableInOWithOutput frames encBits (encList encBits)
      (fun w => w.length) (fun w => w.length) :=
    ComputableInOWithOutput.of_linear computableInDegree_frames
  have hw0 : ComputableInOWithOutput (id : List Bool → List Bool) encBits encBits
      (fun w => w.length) (fun w => w.length) := ComputableInOWithOutput.id'
  have hw1 := hdrop.comp_linear hw0
  have hw2 := hdrop.comp_linear hw1
  have hw3 := hdrop.comp_linear hw2
  have hw4 := hdrop.comp_linear hw3
  have hw5 := hdrop.comp_linear hw4
  have hw6 := hdrop.comp_linear hw5
  have hf0 := hnat.comp_linear (hund.comp_linear hw0)
  have hf1 := hnat.comp_linear (hund.comp_linear hw1)
  have hf2 := hnat.comp_linear (hund.comp_linear hw2)
  have hf3 := hnat.comp_linear (hund.comp_linear hw3)
  have hf4 := hnat.comp_linear (hund.comp_linear hw4)
  have hf5 := hnat.comp_linear (hund.comp_linear hw5)
  obtain ⟨dm, hm⟩ := ComputableInOWithOutput.streamMap
    (encA := encBits) (encB := encLinFHSlot) decLinFHSlot.computableInPolyTime
  have hslots := hm.comp (hfr.comp_linear hw6)
  have hall := hf0.prod (hf1.prod (hf2.prod (hf3.prod (hf4.prod (hf5.prod hslots)))))
  obtain ⟨cfr, hcfr⟩ := (hfr.comp_linear hw6).length_le
  refine ⟨dm, (hall.mono (cfr + 10) (fun w => ?_) (fun w => ?_)).of_enc_eq fun w => by
    simp only [encLinFHMskData_apply]
    rfl⟩
  · simpa only [Function.comp_def, id_eq, linFHMskDataSlotsTail] using
      decLinFHMskData_cost_bound dm cfr w (hcfr w)
  · have h := decLinFHMskData_cost_bound dm cfr w (hcfr w)
    dsimp only [Function.comp_def, id_eq, linFHMskDataSlotsTail] at h ⊢
    omega

/-- Bundled linear-`msk` FH-IPFE master secret key `(desc, dim, data)`. -/
structure LinFHMsk (F : PrimeOrderGroupFamily) where
  /-- Public group description. -/
  desc : F.Desc
  /-- Message / key inner-product dimension `ℓ`. -/
  dim : ℕ
  /-- `8 * ℓ + 6` master secret scalars. -/
  data : LinFHMskData

/-- Framed binary encoding of `LinFHMsk F`. -/
enc_structure encLinFHMsk (F : PrimeOrderGroupFamily) : LinFHMsk F where
  desc : F.encDesc,
  dim : encUnary,
  data : encLinFHMskData

/-- Canonical-residue and length invariant for `LinFHMskData` at modulus `q` and dimension `ℓ`. -/
@[expose] def LinFHMskData.IsBounded (q ℓ : ℕ) (d : LinFHMskData) : Prop :=
  d.a < q ∧ d.b < q ∧ d.w'0 < q ∧ d.w'1 < q ∧ d.v'0 < q ∧ d.v'1 < q ∧
    d.slots.length = 2 * ℓ ∧
    ∀ sl ∈ d.slots, sl.w < q ∧ sl.v < q ∧ sl.w' < q ∧ sl.v' < q

/-- Encoded bit-length bound for a single `LinFHSlot` whose four scalars lie below `q`. -/
theorem length_encLinFHSlot_le {q : ℕ} {sl : LinFHSlot}
    (h : sl.w < q ∧ sl.v < q ∧ sl.w' < q ∧ sl.v' < q) :
    (encLinFHSlot sl).length ≤ 9 * (encNat q).length + 4 := by
  have h1 := length_encNat_mono h.1.le
  have h2 := length_encNat_mono h.2.1.le
  have h3 := length_encNat_mono h.2.2.1.le
  have h4 := length_encNat_mono h.2.2.2.le
  rw [encLinFHSlot_apply]
  enc_len

/-- Linear bit-length bound for `encLinFHMskData` under `IsBounded q ℓ`. -/
theorem length_encLinFHMskData_le {q ℓ : ℕ} {d : LinFHMskData} (hb : d.IsBounded q ℓ) :
    (encLinFHMskData d).length ≤ (2 * ℓ + 1) * (18 * (encNat q).length + 12) +
      64 * (encNat q).length + 64 := by
  rcases hb with ⟨ha, hb0, hw0, hw1, hv0, hv1, hslen, hsl⟩
  have ha' := length_encNat_mono ha.le
  have hb' := length_encNat_mono hb0.le
  have hw0' := length_encNat_mono hw0.le
  have hw1' := length_encNat_mono hw1.le
  have hv0' := length_encNat_mono hv0.le
  have hv1' := length_encNat_mono hv1.le
  have hslots : (encList encLinFHSlot d.slots).length ≤
      2 * ℓ * (2 * (9 * (encNat q).length + 4) + 1) := by
    simpa only [hslen] using
      length_encList_le encLinFHSlot d.slots fun sl hmem => length_encLinFHSlot_le (hsl sl hmem)
  rw [encLinFHMskData_apply, length_encProd, length_encProd, length_encProd, length_encProd,
    length_encProd, length_encProd]
  nlinarith

/-! ### 3. Double-slot embeddings, nested `ALS16` exponents, and FH-IPFE algorithms -/

/-- Concatenate two zero-padded `ℓ`-dimensional vectors into a `2 * ℓ`-dimensional double-slot
vector. -/
@[expose] def twoSlot (ℓ : ℕ) (xL xR : List ℕ) : List ℕ :=
  padZero ℓ xL ++ padZero ℓ xR

/-- Embed an `ℓ`-dimensional vector into the left slot `(x, 0^ℓ)` of length `2 * ℓ`. -/
@[expose] def leftSlot (ℓ : ℕ) (x : List ℕ) : List ℕ :=
  twoSlot ℓ x []

@[simp, scoped grind =]
theorem length_twoSlot (ℓ : ℕ) (xL xR : List ℕ) : (twoSlot ℓ xL xR).length = 2 * ℓ := by
  simp [twoSlot]
  omega

@[simp, scoped grind =]
theorem length_leftSlot (ℓ : ℕ) (x : List ℕ) : (leftSlot ℓ x).length = 2 * ℓ :=
  length_twoSlot ℓ x []

theorem toZModVec_twoSlot_apply (q ℓ : ℕ) (xL xR : List ℕ) (i : Fin (2 * ℓ)) :
    toZModVec q (2 * ℓ) (twoSlot ℓ xL xR) i =
      if i.val < ℓ then (xL.getD i.val 0 : ZMod q) else (xR.getD (i.val - ℓ) 0 : ZMod q) := by
  simp only [toZModVec_apply, twoSlot, List.getD_eq_getElem?_getD, List.getElem?_append,
    length_padZero]
  by_cases h : i.val < ℓ
  · simp [h, padZero]
  · have h2 : i.val - ℓ < ℓ := by omega
    simp [h, h2, padZero]

/-- Inner product of two double-slot vectors splits as `⟨xL, yL⟩ + ⟨xR, yR⟩`. -/
theorem dotProduct_twoSlot (q ℓ : ℕ) (xL xR yL yR : List ℕ) :
    dotProduct (toZModVec q (2 * ℓ) (twoSlot ℓ xL xR)) (toZModVec q (2 * ℓ) (twoSlot ℓ yL yR)) =
      dotProduct (toZModVec q ℓ xL) (toZModVec q ℓ yL) +
        dotProduct (toZModVec q ℓ xR) (toZModVec q ℓ yR) := by
  have hterm (i : Fin (2 * ℓ)) :
      toZModVec q (2 * ℓ) (twoSlot ℓ xL xR) i * toZModVec q (2 * ℓ) (twoSlot ℓ yL yR) i =
      (if i.val < ℓ then (xL.getD i.val 0 : ZMod q) * (yL.getD i.val 0 : ZMod q) else 0) +
      (if ¬ i.val < ℓ then (xR.getD (i.val - ℓ) 0 : ZMod q) * (yR.getD (i.val - ℓ) 0 : ZMod q)
        else 0) := by
    rw [toZModVec_twoSlot_apply, toZModVec_twoSlot_apply]
    split_ifs <;> simp
  simp only [dotProduct, hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  · symm
    refine Finset.sum_bij (fun (j : Fin ℓ) _ => (⟨j.val, by omega⟩ : Fin (2 * ℓ)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ => by simp [toZModVec_apply]
  · symm
    refine Finset.sum_bij (fun (j : Fin ℓ) _ => (⟨j.val + ℓ, by omega⟩ : Fin (2 * ℓ)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp
        omega⟩)
      (fun _ _ _ _ h => Fin.ext (by
        have := congrArg Fin.val h
        dsimp at this
        omega))
      (fun i hi => ⟨⟨i.val - ℓ, by
        have := (Finset.mem_filter.mp hi).2
        omega⟩, Finset.mem_univ _,
        Fin.ext (by
          have := (Finset.mem_filter.mp hi).2
          dsimp
          omega)⟩)
      fun j _ => by simp [toZModVec_apply]

/-- Nested `ALS16` key-exponent vector of length `min data.slots.length x2.length + 4` in `G₀`. -/
@[expose] def linFHKeyExps (q : ℕ) (data : LinFHMskData) (x2 : List ℕ) (r : ℕ) : List ℕ :=
  let rb := (r * data.b) % q
  let paired := data.slots.zip x2
  let dotW := paired.foldl (fun acc (sl, x) => (acc + sl.w * x) % q) 0
  let dotV := paired.foldl (fun acc (sl, x) => (acc + sl.v * x) % q) 0
  let h0 := r % q
  let h1 := rb
  let h2 := (negModNat q dotW + r * data.w'0 + rb * data.v'0) % q
  let h3 := (negModNat q dotV + r * data.w'1 + rb * data.v'1) % q
  let tail := paired.map fun (sl, x) => (x + r * sl.w' + rb * sl.v') % q
  [h0, h1, h2, h3] ++ tail

/-- Single-pass modular header-sum fold `(∑ w'_i * y_tilde_i, ∑ v'_i * y_tilde_i)` with
explicit modulus-zero guard for streaming state-size control. -/
@[expose] def linFHFoldSums (q initW initV : ℕ) (slotY : List ((ℕ × ℕ) × ℕ)) : ℕ × ℕ :=
  let st := slotY.foldl
    (fun (s : (ℕ × ℕ) × ℕ) (p : (ℕ × ℕ) × ℕ) =>
      let ((qm, sw), sv) := s
      let ((w', v'), yt) := p
      if qm == 0 then ((0, 0), 0)
      else ((qm, (sw + w' * yt) % qm), (sv + v' * yt) % qm))
    ((q, if q == 0 then 0 else initW % q), if q == 0 then 0 else initV % q)
  let ((_, sw), sv) := st
  (sw, sv)

/-- Nested `ALS16` ciphertext-exponent vector of length `min data.slots.length y2.length + 4` in
`G₁`. -/
@[expose] def linFHCtExps (q : ℕ) (data : LinFHMskData) (y2 : List ℕ) (s : ℕ) : List ℕ :=
  let sa := (s * data.a) % q
  let slotY := (data.slots.zip y2).map fun (sl, y) =>
    ((sl.w', sl.v'), (y + s * sl.w + sa * sl.v) % q)
  let sums := linFHFoldSums q (data.w'0 * s + data.w'1 * sa) (data.v'0 * s + data.v'1 * sa) slotY
  [negModNat q sums.1, negModNat q sums.2, s % q, sa] ++ slotY.map Prod.snd

@[simp, scoped grind =]
theorem length_linFHKeyExps {q : ℕ} {data : LinFHMskData} {x2 : List ℕ} {r : ℕ}
    (hlen : x2.length = data.slots.length) :
    (linFHKeyExps q data x2 r).length = data.slots.length + 4 := by
  simp [linFHKeyExps, hlen]

@[simp, scoped grind =]
theorem length_linFHCtExps {q : ℕ} {data : LinFHMskData} {y2 : List ℕ} {s : ℕ}
    (hlen : y2.length = data.slots.length) :
    (linFHCtExps q data y2 s).length = data.slots.length + 4 := by
  simp [linFHCtExps, hlen]

/-- Streaming intermediate list `slotY = [((w'_i, v'_i), y_tilde_i)]` constructed via `leftSlot`
and `zipFixed`. -/
@[expose] def linFHEncSlotY (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (data : LinFHMskData) (y : List ℕ) (s : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let q := P.G₀.order d
  let W := 9 * (encNat q).length + 8
  let sa := (s * data.a) % q
  let y2 := leftSlot ℓ (y.map (· % q))
  let paired := zipFixed encLinFHSlot encNat decLinFHSlot.decode ofBits W data.slots y2
  paired.map fun (sl, yi) => ((sl.w', sl.v'), (yi + s * sl.w + sa * sl.v) % q)

/-- Streaming word-level deterministic ciphertext builder using `linFHEncSlotY`, realizing
`linFHCtExps` in `G₁` without logarithmic zip overhead (linear-in-`ℓ` times `poly(κ)` runtime
certificates live in the companion Time module). -/
@[expose] def linFHEncDetWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (data : LinFHMskData) (y : List ℕ) (s : ℕ) : List (List Bool) :=
  let q := P.G₀.order d
  let g1 := P.G₁.encode d (P.G₁.generator d)
  let sa := (s * data.a) % q
  let slotY := linFHEncSlotY P d ℓ data y s
  let sums := linFHFoldSums q (data.w'0 * s + data.w'1 * sa) (data.v'0 * s + data.v'1 * sa) slotY
  let hdr := [P.G₁.smul (d, negModNat q sums.1, g1), P.G₁.smul (d, negModNat q sums.2, g1),
    P.G₁.smul (d, s % q, g1), P.G₁.smul (d, sa, g1)]
  hdr ++ slotY.map fun p => P.G₁.smul (d, p.2, g1)

/-- Sample one 4-scalar slot entry `((w, v), (w', v'))` via four independent `sampleExp` draws. -/
@[expose] noncomputable def linFHSampleSlot (F : PrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc) :
    ProbComp LinFHSlot := do
  let w ← F.sampleExp κ d
  let v ← F.sampleExp κ d
  let w' ← F.sampleExp κ d
  let v' ← F.sampleExp κ d
  pure ⟨w, v, w', v'⟩

/-- Sample a linear-`msk` FH-IPFE master secret key given a fixed group description `d`. -/
@[expose] noncomputable def linFHSetupGivenDesc (F : PrimeOrderGroupFamily) (κ ℓ : ℕ) (d : F.Desc) :
    ProbComp (LinFHMsk F) := do
  let a ← F.sampleExp κ d
  let b ← F.sampleExp κ d
  let w'0 ← F.sampleExp κ d
  let w'1 ← F.sampleExp κ d
  let v'0 ← F.sampleExp κ d
  let v'1 ← F.sampleExp κ d
  let slots ← OracleComp.replicate (2 * ℓ) (linFHSampleSlot F κ d)
  pure ⟨d, ℓ, ⟨a, b, w'0, w'1, v'0, v'1, slots⟩⟩

/-- Setup algorithm of linear-`msk` FH-IPFE over `S : PrimePairingSetup`. -/
@[expose] noncomputable def linFHSetup (S : PrimePairingSetup) (κ ℓ : ℕ) :
    ProbComp (LinFHMsk S.P.G₀) := do
  let d ← S.setup κ
  linFHSetupGivenDesc S.P.G₀ κ ℓ d

/-- Functional key generation for vector `x` in `G₀^{2 * ℓ + 4}`. -/
@[expose] noncomputable def linFHKeyGen (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (msk : LinFHMsk P.G₀) (x : List ℕ) : ProbComp (List (List Bool)) := do
  let r ← P.G₀.sampleExp κ msk.desc
  let exps := linFHKeyExps (P.G₀.order msk.desc) msk.data (leftSlot msk.dim x) r
  let g0 := P.G₀.encode msk.desc (P.G₀.generator msk.desc)
  pure (exps.map fun e => P.G₀.smul (msk.desc, e, g0))

/-- Streaming encryption of vector `y` in `G₁^{2 * ℓ + 4}` (uniform strict-PPT and linear-in-`ℓ`
times `poly(κ)` runtime certificates live in the companion Time module). -/
@[expose] noncomputable def linFHEnc (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (msk : LinFHMsk P.G₀) (y : List ℕ) : ProbComp (List (List Bool)) := do
  let s ← P.G₀.sampleExp κ msk.desc
  pure (linFHEncDetWord P msk.desc msk.dim msk.data y s)

/-- Validated pairing decryption recovering `[⟨x, y⟩]_T` in `GT`, or `none` on malformed inputs. -/
@[expose] noncomputable def linFHDecGT (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (sk ct : List (List Bool)) : Option (List Bool) :=
  dpvsPairWord P d (2 * ℓ + 4) sk ct

/-- Bounded-range decryption recovering `⟨x, y⟩ ∈ [-B, B]`, or `none` if malformed or outside
`[-B, B]`. -/
@[expose] noncomputable def linFHDec (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (ℓ B : ℕ)
    (sk ct : List (List Bool)) : Option ℤ :=
  match linFHDecGT P d ℓ sk ct with
  | none => none
  | some gtWord => P.boundedDLogGT d B gtWord

/-- Multi-key multi-ciphertext real view `(d, [sk_i], [ct_j])` as a `DPVSView` (`ProbComp`
specification; uniform strict-PPT realization lives in the companion Time module). -/
@[expose] noncomputable def linFHViewComp (P : BiDecodablePairingGroupFamily) (κ ℓ : ℕ)
    (d : P.G₀.Desc) (X Y : List (List ℕ)) : ProbComp (DPVSView P.G₀) := do
  let msk ← linFHSetupGivenDesc P.G₀ κ ℓ d
  let sks ← X.mapM (linFHKeyGen P κ msk)
  let cts ← Y.mapM (linFHEnc P κ msk)
  pure ⟨d, sks, cts⟩

/-- Setup-averaged encoded multi-key multi-ciphertext FH-IPFE word ensemble. -/
@[expose] noncomputable def linFHViewEnsemble (S : PrimePairingSetup) (κ ℓ : ℕ)
    (X Y : List (List ℕ)) : PMF (List Bool) :=
  (S.setupLaw κ).bind fun d =>
    (ProbComp.eval (linFHViewComp S.P κ ℓ d X Y)).map (encDPVSView S.P.G₀)

/-! ### 4. Generic in-the-exponent key and ciphertext encoders (for downstream PHFE reductions) -/

/-- Compute a nested `ALS16` key vector in `G₀^{2 * ℓ + 4}` directly from encoded `G₀` elements
`x2Words = [x2_0]_0, ..., [x2_{2ℓ-1}]_0`, scalar `r`, and `data`. -/
@[expose] def linFHKeyInExp (F : PrimeOrderGroupFamily) (d : F.Desc) (data : LinFHMskData)
    (r : ℕ) (x2Words : List (List Bool)) : List (List Bool) :=
  let q := F.order d
  let rb := (r * data.b) % q
  let g0 := F.encode d (F.generator d)
  let h0 := F.smul (d, r % q, g0)
  let h1 := F.smul (d, rb, g0)
  let h2 := F.add (d, F.groupMsmWord d (data.slots.map fun sl => negModNat q sl.w) x2Words,
    F.smul (d, (r * data.w'0 + rb * data.v'0) % q, g0))
  let h3 := F.add (d, F.groupMsmWord d (data.slots.map fun sl => negModNat q sl.v) x2Words,
    F.smul (d, (r * data.w'1 + rb * data.v'1) % q, g0))
  let tail := (data.slots.zip x2Words).map fun (sl, xw) =>
    F.add (d, xw, F.smul (d, (r * sl.w' + rb * sl.v') % q, g0))
  [h0, h1, h2, h3] ++ tail

/-- Compute a nested `ALS16` ciphertext vector in `G₁^{2 * ℓ + 4}` directly from encoded `G₁`
elements `y2Words = [y2_0]_1, ..., [y2_{2ℓ-1}]_1`, scalar `s`, and `data`. -/
@[expose] def linFHEncInExp (F : PrimeOrderGroupFamily) (d : F.Desc) (data : LinFHMskData)
    (s : ℕ) (y2Words : List (List Bool)) : List (List Bool) :=
  let q := F.order d
  let sa := (s * data.a) % q
  let g1 := F.encode d (F.generator d)
  let yTilde := (data.slots.zip y2Words).map fun (sl, yw) =>
    F.add (d, yw, F.smul (d, (s * sl.w + sa * sl.v) % q, g1))
  let h0 := F.add (d, F.smul (d, negModNat q ((data.w'0 * s + data.w'1 * sa) % q), g1),
    F.groupMsmWord d (data.slots.map fun sl => negModNat q sl.w') yTilde)
  let h1 := F.add (d, F.smul (d, negModNat q ((data.v'0 * s + data.v'1 * sa) % q), g1),
    F.groupMsmWord d (data.slots.map fun sl => negModNat q sl.v') yTilde)
  let h2 := F.smul (d, s % q, g1)
  let h3 := F.smul (d, sa, g1)
  [h0, h1, h2, h3] ++ yTilde

/-! ### 5. Support invariants, exact algebraic cancellation, and decryption correctness -/

/-- Every master secret key sampled by `linFHSetupGivenDesc` satisfies `IsBounded` and
preserves `(desc, dim)`. -/
theorem mem_support_linFHSetupGivenDesc {F : PrimeOrderGroupFamily} {κ ℓ : ℕ} {d : F.Desc}
    {msk : LinFHMsk F} (h : msk ∈ (ProbComp.eval (linFHSetupGivenDesc F κ ℓ d)).support) :
    msk.desc = d ∧ msk.dim = ℓ ∧ msk.data.IsBounded (F.order d) ℓ := by
  supp_cases h [linFHSetupGivenDesc] with ⟨a, ha, b, hb, w0, hw0, w1, hw1, v0, hv0, v1, hv1,
    slots, hslots, rfl⟩
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hslots
  refine ⟨rfl, rfl, F.lt_order_of_mem_support_sampleExp ha, F.lt_order_of_mem_support_sampleExp hb,
    F.lt_order_of_mem_support_sampleExp hw0, F.lt_order_of_mem_support_sampleExp hw1,
    F.lt_order_of_mem_support_sampleExp hv0, F.lt_order_of_mem_support_sampleExp hv1, hlen,
    fun sl hsl => ?_⟩
  have h1 := hmem sl hsl
  supp_cases h1 [linFHSampleSlot] with ⟨w, hw, v, hv, w', hw', v', hv', rfl⟩
  exact ⟨F.lt_order_of_mem_support_sampleExp hw, F.lt_order_of_mem_support_sampleExp hv,
    F.lt_order_of_mem_support_sampleExp hw', F.lt_order_of_mem_support_sampleExp hv'⟩

/-- Linear `msk` size theorem: every master secret key sampled by `linFHSetup S κ ℓ` has encoded
length at most `p κ * (ℓ + 1)` for a polynomial `p`. -/
theorem linFHMsk_length_linear (S : PrimePairingSetup) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ κ ℓ msk, msk ∈ (ProbComp.eval (linFHSetup S κ ℓ)).support →
        (encLinFHMsk S.P.G₀ msk).length ≤ p κ * (ℓ + 1) := by
  obtain ⟨cq, dq, hq⟩ := S.primeOrder_poly.polyBounded_length.exists_le
  let p : ℕ → ℕ := fun κ =>
    2 * S.descLenBound κ + 4 + 96 * (cq * (κ + 1) ^ dq) + 96
  refine ⟨p, by
      dsimp only [p]
      have := S.polynomiallyBounded_descLenBound
      fun_prop,
    fun κ ℓ msk hmsk => ?_⟩
  supp_cases hmsk [linFHSetup] with ⟨d, hd, hgiven⟩
  obtain ⟨rfl, rfl, hb⟩ := mem_support_linFHSetupGivenDesc hgiven
  have hord : S.P.G₀.order msk.desc = S.primeOrder κ := S.order_eq_primeOrder hd
  have hdLen := S.length_encDesc_le_descLenBound hd
  have hqLen : (encNat (S.P.G₀.order msk.desc)).length ≤ cq * (κ + 1) ^ dq := by
    rw [hord]
    simpa only [encUnary_apply, List.length_replicate] using hq κ
  have hdata := length_encLinFHMskData_le hb
  rw [encLinFHMsk_apply, length_encProd, length_encProd, encUnary_apply, List.length_replicate]
  dsimp only [p]
  nlinarith

private theorem foldl_mod_sum_cast (q : ℕ) {α : Type} (f : α → ℕ) (l : List α) (init : ℕ) :
    ((l.foldl (fun acc x => (acc + f x) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) + (l.map fun x => (f x : ZMod q)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add,
      add_assoc]

private theorem linFHFoldSums_cast {q : ℕ} (hq : q ≠ 0) (initW initV : ℕ)
    (slotY : List ((ℕ × ℕ) × ℕ)) :
    ((linFHFoldSums q initW initV slotY).1 : ZMod q) =
      (initW : ZMod q) + (slotY.map fun p => (p.1.1 : ZMod q) * p.2).sum ∧
    ((linFHFoldSums q initW initV slotY).2 : ZMod q) =
      (initV : ZMod q) + (slotY.map fun p => (p.1.2 : ZMod q) * p.2).sum := by
  have hgen : ∀ (l : List ((ℕ × ℕ) × ℕ)) (a b : ℕ),
      let st := l.foldl (fun (s : (ℕ × ℕ) × ℕ) (p : (ℕ × ℕ) × ℕ) =>
        let ((qm, sw), sv) := s
        let ((w', v'), yt) := p
        if qm == 0 then ((0, 0), 0)
        else ((qm, (sw + w' * yt) % qm), (sv + v' * yt) % qm)) ((q, a), b)
      st.1.1 = q ∧
        (st.1.2 : ZMod q) = (a : ZMod q) + (l.map fun p => (p.1.1 : ZMod q) * p.2).sum ∧
        (st.2 : ZMod q) = (b : ZMod q) + (l.map fun p => (p.1.2 : ZMod q) * p.2).sum := by
    intro l
    induction l with
    | nil =>
      intro a b
      simp
    | cons p l ih =>
      intro a b
      rw [List.foldl_cons]
      have hne : (q == 0) = false := beq_false_of_ne hq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih ((a + p.1.1 * p.2) % q) ((b + p.1.2 * p.2) % q)
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
          add_assoc]
      · rw [h3, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
          add_assoc]
  have hne : (q == 0) = false := beq_false_of_ne hq
  unfold linFHFoldSums
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, h2, h3⟩ := hgen slotY (initW % q) (initV % q)
  exact ⟨by simpa only [ZMod.natCast_mod] using h2, by simpa only [ZMod.natCast_mod] using h3⟩

/-- `linFHEncDetWord` equals `linFHCtExps` encoded in `G₁` whenever `data.IsBounded q ℓ`. -/
theorem linFHEncDetWord_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ}
    {data : LinFHMskData} (hb : data.IsBounded (P.G₀.order d) ℓ) (y : List ℕ) (s : ℕ) :
    linFHEncDetWord P d ℓ data y s =
      (linFHCtExps (P.G₀.order d) data (leftSlot ℓ y) s).map
        fun e => P.G₁.smul (d, e, P.G₁.encode d (P.G₁.generator d)) := by
  set q := P.G₀.order d
  have hq : 0 < q := (P.G₀.prime_order d).pos
  set W := 9 * (encNat q).length + 8
  have hy2 : ∀ a ∈ leftSlot ℓ (y.map (· % q)), (encNat a).length ≤ W := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
      by_cases hi : i < (y.map (· % q)).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        rcases List.mem_map.mp (List.getElem_mem hi) with ⟨z, _, hz⟩
        rw [← hz]
        exact (length_encNat_mono (Nat.mod_lt z hq).le).trans (by omega)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none]
        simp [encNat_apply]
    · rcases List.mem_map.mp h with ⟨_, _, rfl⟩
      simp [encNat_apply]
  have hslotY : linFHEncSlotY P d ℓ data y s =
      (data.slots.zip (leftSlot ℓ y)).map fun (sl, yi) =>
        ((sl.w', sl.v'), (yi + s * sl.w + s * data.a % q * sl.v) % q) := by
    unfold linFHEncSlotY
    dsimp only
    rw [show P.G₀.order d = q from rfl,
      zipFixed_eq_zip decLinFHSlot_encLinFHSlot
        (fun n => show ofBits (encNat n) = n from Decoder.nat.decode_enc n)
        (fun sl hsl => (length_encLinFHSlot_le (hb.2.2.2.2.2.2.2 sl hsl)).trans (by omega)) hy2]
    refine List.ext_getElem (by simp [leftSlot, twoSlot]) fun i hi _ => ?_
    simp only [List.length_map, List.length_zip, length_leftSlot] at hi
    have hlen1 : (leftSlot ℓ (y.map (· % q))).length = ℓ + ℓ := by simp [leftSlot, twoSlot]
    have hlen2 : (leftSlot ℓ y).length = ℓ + ℓ := by simp [leftSlot, twoSlot]
    have hp1 : (padZero ℓ (y.map (· % q))).length = ℓ := length_padZero _ _
    have hp2 : (padZero ℓ y).length = ℓ := length_padZero _ _
    have hmod : (leftSlot ℓ (y.map (· % q)))[i]'(by omega) % q =
        (leftSlot ℓ y)[i]'(by omega) % q := by
      simp only [leftSlot, twoSlot]
      by_cases hlt : i < ℓ
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        simp only [padZero, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_map]
        cases y[i]? <;> simp
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp
    simp only [List.getElem_map, List.getElem_zip]
    refine Prod.ext rfl ?_
    change ((leftSlot ℓ (y.map (· % q)))[i]'(by omega) + s * (data.slots[i]'(by omega)).w +
          s * data.a % q * (data.slots[i]'(by omega)).v) % q =
      ((leftSlot ℓ y)[i]'(by omega) + s * (data.slots[i]'(by omega)).w +
          s * data.a % q * (data.slots[i]'(by omega)).v) % q
    rw [Nat.add_mod, Nat.add_mod ((leftSlot ℓ (y.map (· % q)))[i]'(by omega)), hmod]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  unfold linFHEncDetWord linFHCtExps
  rw [hslotY]
  simp [List.map_map, Function.comp_def, q]

private theorem sum_fin_add_four {M : Type*} [AddCommMonoid M] {L : ℕ} (f : Fin (L + 4) → M) :
    ∑ k : Fin (L + 4), f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
        ∑ i : Fin L, f ⟨i.val + 4, by omega⟩ := by
  let e : Fin (4 + L) ≃ Fin (L + 4) := finCongr (Nat.add_comm 4 L)
  rw [← e.sum_comp, Fin.sum_univ_add]
  have h4 : ∑ i : Fin 4, f (e (Fin.castAdd L i)) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    rw [Fin.sum_univ_four]
    simp only [e, finCongr_apply, add_assoc]
    rfl
  rw [h4]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp [e]))

/-- Exact `ZMod q` coordinates of `linFHKeyExps q data x2 r`. -/
theorem linFHKeyExps_zmod_coords {q L : ℕ} [NeZero q] (data : LinFHMskData)
    {x2 : List ℕ} (hs : data.slots.length = L) (hx : x2.length = L) (r : ℕ) :
    let v := toZModVec q (L + 4) (linFHKeyExps q data x2 r)
    let xZ : Fin L → ZMod q := toZModVec q L x2
    let wZ : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).w
    let vZ : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).v
    let w'Z : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).w'
    let v'Z : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).v'
    v ⟨0, by omega⟩ = (r : ZMod q) ∧ v ⟨1, by omega⟩ = (r : ZMod q) * data.b ∧
    v ⟨2, by omega⟩ = -(∑ i : Fin L, wZ i * xZ i) + r * data.w'0 + r * data.b * data.v'0 ∧
    v ⟨3, by omega⟩ = -(∑ i : Fin L, vZ i * xZ i) + r * data.w'1 + r * data.b * data.v'1 ∧
    ∀ i : Fin L, v ⟨i.val + 4, by omega⟩ = xZ i + r * w'Z i + r * data.b * v'Z i := by
  intro v xZ wZ vZ w'Z v'Z
  have hzipX : data.slots.zip x2 = List.ofFn fun i : Fin L =>
      (data.slots[i.val]'(hs.symm ▸ i.isLt), x2[i.val]'(hx.symm ▸ i.isLt)) :=
    List.ext_getElem (by simp [hs, hx]) fun i hi _ => by simp
  have hdot (f : LinFHSlot → ℕ) :
      (((data.slots.zip x2).foldl (fun acc (sl, x) => (acc + f sl * x) % q) 0 : ℕ) : ZMod q) =
        ∑ i : Fin L, (f (data.slots[i.val]'(hs.symm ▸ i.isLt)) : ZMod q) * xZ i := by
    rw [foldl_mod_sum_cast (f := fun p : LinFHSlot × ℕ => f p.1 * p.2), Nat.cast_zero, zero_add,
      hzipX, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : i.val < x2.length := hx.symm ▸ i.isLt
    simp only [Function.comp_apply, Nat.cast_mul, xZ, toZModVec_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hxi, Option.getD_some]
  refine ⟨by simp [v, toZModVec_apply, linFHKeyExps], by simp [v, toZModVec_apply, linFHKeyExps],
    ?_, ?_, fun i => ?_⟩
  · have h := hdot LinFHSlot.w
    simp only [v, toZModVec_apply, linFHKeyExps, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, negModNat_natCast, h]
    ring
  · have h := hdot LinFHSlot.v
    simp only [v, toZModVec_apply, linFHKeyExps, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, negModNat_natCast, h]
    ring
  · have hxi : i.val < x2.length := hx.symm ▸ i.isLt
    simp only [v, toZModVec_apply, linFHKeyExps, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), show ([_, _, _, _] : List ℕ).length = 4 from rfl,
      Nat.add_sub_cancel, List.getElem?_map, hzipX, List.getElem?_ofFn,
      dite_eq_left_of_eq_true (eq_true i.isLt)]
    simp only [Option.map_some, Option.getD_some, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      xZ, w'Z, v'Z, toZModVec_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi]

/-- Exact `ZMod q` coordinates of `linFHCtExps q data y2 s`. -/
theorem linFHCtExps_zmod_coords {q L : ℕ} [NeZero q] (data : LinFHMskData)
    {y2 : List ℕ} (hs : data.slots.length = L) (hy : y2.length = L) (s : ℕ) :
    let v := toZModVec q (L + 4) (linFHCtExps q data y2 s)
    let yZ : Fin L → ZMod q := toZModVec q L y2
    let wZ : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).w
    let vZ : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).v
    let w'Z : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).w'
    let v'Z : Fin L → ZMod q := fun i => (data.slots[i.val]'(hs.symm ▸ i.isLt)).v'
    let ytZ : Fin L → ZMod q := fun i => yZ i + s * wZ i + s * data.a * vZ i
    v ⟨0, by omega⟩ = -((data.w'0 : ZMod q) * s + data.w'1 * (s * data.a) +
      ∑ i : Fin L, w'Z i * ytZ i) ∧
    v ⟨1, by omega⟩ = -((data.v'0 : ZMod q) * s + data.v'1 * (s * data.a) +
      ∑ i : Fin L, v'Z i * ytZ i) ∧
    v ⟨2, by omega⟩ = (s : ZMod q) ∧ v ⟨3, by omega⟩ = (s : ZMod q) * data.a ∧
    ∀ i : Fin L, v ⟨i.val + 4, by omega⟩ = ytZ i := by
  intro v yZ wZ vZ w'Z v'Z ytZ
  have hzipY : data.slots.zip y2 = List.ofFn fun i : Fin L =>
      (data.slots[i.val]'(hs.symm ▸ i.isLt), y2[i.val]'(hy.symm ▸ i.isLt)) :=
    List.ext_getElem (by simp [hs, hy]) fun i hi _ => by simp
  have hsums := linFHFoldSums_cast (NeZero.ne q) (data.w'0 * s + data.w'1 * (s * data.a % q))
    (data.v'0 * s + data.v'1 * (s * data.a % q))
    ((data.slots.zip y2).map fun (sl, y) =>
      ((sl.w', sl.v'), (y + s * sl.w + s * data.a % q * sl.v) % q))
  have hsum (proj : ℕ × ℕ → ℕ) :
      ((((data.slots.zip y2).map fun (sl, y) =>
        ((sl.w', sl.v'), (y + s * sl.w + s * data.a % q * sl.v) % q)).map
        fun p => (proj p.1 : ZMod q) * p.2).sum) =
      ∑ i : Fin L, (proj ((data.slots[i.val]'(hs.symm ▸ i.isLt)).w',
        (data.slots[i.val]'(hs.symm ▸ i.isLt)).v') : ZMod q) * ytZ i := by
    rw [hzipY, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hyi : i.val < y2.length := hy.symm ▸ i.isLt
    simp only [Function.comp_apply, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ytZ, yZ,
      toZModVec_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyi,
      Option.getD_some, wZ, vZ]
  refine ⟨?_, ?_, by simp [v, toZModVec_apply, linFHCtExps],
    by simp [v, toZModVec_apply, linFHCtExps], fun i => ?_⟩
  · simp only [v, toZModVec_apply, linFHCtExps, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, Option.getD_some, negModNat_natCast, hsums.1,
      hsum Prod.fst, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
    ring
  · simp only [v, toZModVec_apply, linFHCtExps, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      negModNat_natCast, hsums.2, hsum Prod.snd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
    ring
  · have hyi : i.val < y2.length := hy.symm ▸ i.isLt
    simp only [v, toZModVec_apply, linFHCtExps, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), show ([_, _, _, _] : List ℕ).length = 4 from rfl,
      Nat.add_sub_cancel, List.getElem?_map, List.getElem?_map, hzipY, List.getElem?_ofFn,
      dite_eq_left_of_eq_true (eq_true i.isLt)]
    simp only [Option.map_some, Option.getD_some, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      ytZ, yZ, wZ, vZ, toZModVec_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyi]

/-- **Exact algebraic cancellation** of the nested `ALS16` exponent vectors:
`⟨linFHKeyExps q data x2 r, linFHCtExps q data y2 s⟩ = ⟨x2, y2⟩` in `ZMod q`. -/
theorem dotProduct_linFHKeyExps_linFHCtExps {q L : ℕ} [NeZero q] (data : LinFHMskData)
    {x2 y2 : List ℕ} (hs : data.slots.length = L) (hx : x2.length = L) (hy : y2.length = L)
    (r s : ℕ) :
    dotProduct (toZModVec q (L + 4) (linFHKeyExps q data x2 r))
        (toZModVec q (L + 4) (linFHCtExps q data y2 s)) =
      dotProduct (toZModVec q L x2) (toZModVec q L y2) := by
  obtain ⟨hK0, hK1, hK2, hK3, hK4⟩ := linFHKeyExps_zmod_coords (q := q) data hs hx r
  obtain ⟨hC0, hC1, hC2, hC3, hC4⟩ := linFHCtExps_zmod_coords (q := q) data hs hy s
  rw [dotProduct, sum_fin_add_four, hK0, hK1, hK2, hK3, hC0, hC1, hC2, hC3]
  have hsumEq : ∑ i : Fin L,
      toZModVec q (L + 4) (linFHKeyExps q data x2 r) ⟨i.val + 4, by omega⟩ *
        toZModVec q (L + 4) (linFHCtExps q data y2 s) ⟨i.val + 4, by omega⟩ =
      (∑ i : Fin L, toZModVec q L x2 i * toZModVec q L y2 i) +
      (s : ZMod q) * (∑ i : Fin L, ((data.slots[i.val]'(hs.symm ▸ i.isLt)).w : ZMod q) *
        toZModVec q L x2 i) +
      (s : ZMod q) * data.a * (∑ i : Fin L, ((data.slots[i.val]'(hs.symm ▸ i.isLt)).v : ZMod q) *
        toZModVec q L x2 i) +
      (r : ZMod q) * (∑ i : Fin L, ((data.slots[i.val]'(hs.symm ▸ i.isLt)).w' : ZMod q) *
        (toZModVec q L y2 i + s * ((data.slots[i.val]'(hs.symm ▸ i.isLt)).w : ZMod q) +
          s * data.a * ((data.slots[i.val]'(hs.symm ▸ i.isLt)).v : ZMod q))) +
      (r : ZMod q) * data.b * (∑ i : Fin L, ((data.slots[i.val]'(hs.symm ▸ i.isLt)).v' : ZMod q) *
        (toZModVec q L y2 i + s * ((data.slots[i.val]'(hs.symm ▸ i.isLt)).w : ZMod q) +
          s * data.a * ((data.slots[i.val]'(hs.symm ▸ i.isLt)).v : ZMod q))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hK4 i, hC4 i]
      ring
  rw [hsumEq, dotProduct]
  ring

/-- Target-group decryption correctness: pairing any supported key for `x` with any supported
ciphertext for `y` recovers `[⟨x, y⟩]_T`. -/
theorem linFHDecGT_correct (P : BiDecodablePairingGroupFamily) {κ ℓ : ℕ} {d : P.G₀.Desc}
    {msk : LinFHMsk P.G₀} {sk ct : List (List Bool)} {x y : List ℕ}
    (hmsk : msk ∈ (ProbComp.eval (linFHSetupGivenDesc P.G₀ κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (linFHKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (linFHEnc P κ msk y)).support) :
    linFHDecGT P d ℓ sk ct = some (P.GT.encode d
      (dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y) •
        P.GT.generator d)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  obtain ⟨rfl, rfl, hb⟩ := mem_support_linFHSetupGivenDesc hmsk
  supp_cases hsk [linFHKeyGen] with ⟨r, _, rfl⟩
  supp_cases hct [linFHEnc] with ⟨s, _, rfl⟩
  rw [linFHEncDetWord_eq P msk.desc hb y s, linFHDecGT, dpvsPairWord_eq_some_iff]
  let u : Fin (2 * msk.dim + 4) → ZMod (P.G₀.order msk.desc) :=
    toZModVec (P.G₀.order msk.desc) (2 * msk.dim + 4)
      (linFHKeyExps (P.G₀.order msk.desc) msk.data (leftSlot msk.dim x) r)
  let v : Fin (2 * msk.dim + 4) → ZMod (P.G₀.order msk.desc) :=
    toZModVec (P.G₀.order msk.desc) (2 * msk.dim + 4)
      (linFHCtExps (P.G₀.order msk.desc) msk.data (leftSlot msk.dim y) s)
  have hlenK : (linFHKeyExps (P.G₀.order msk.desc) msk.data (leftSlot msk.dim x) r).length =
      2 * msk.dim + 4 := by rw [length_linFHKeyExps (by simp [hb.2.2.2.2.2.2.1]), hb.2.2.2.2.2.2.1]
  have hlenC : (linFHCtExps (P.G₀.order msk.desc) msk.data (leftSlot msk.dim y) s).length =
      2 * msk.dim + 4 := by rw [length_linFHCtExps (by simp [hb.2.2.2.2.2.2.1]), hb.2.2.2.2.2.2.1]
  refine ⟨fun i => u i • P.G₀.generator msk.desc, fun i => v i • P.G₁.generator msk.desc,
    List.ext_getElem (by simp [hlenK]) fun i hi _ => ?_,
    List.ext_getElem (by simp [hlenC]) fun i hi _ => ?_, ?_⟩
  · have hiK : i < (linFHKeyExps (P.G₀.order msk.desc) msk.data (leftSlot msk.dim x) r).length := by
      simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, u, toZModVec_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiK, Option.getD_some, P.G₀.smul_encode]
  · have hiC : i < (linFHCtExps (P.G₀.order msk.desc) msk.data (leftSlot msk.dim y) s).length := by
      simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, v, toZModVec_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiC, Option.getD_some, P.G₁.smul_encode]
  · simp only [dpvsPair, P.pair_smul_generator_smul_generator, ← Finset.sum_smul]
    have hdot := dotProduct_linFHKeyExps_linFHCtExps (q := P.G₀.order msk.desc) (L := 2 * msk.dim)
      msk.data hb.2.2.2.2.2.2.1 (length_leftSlot msk.dim x) (length_leftSlot msk.dim y) r s
    have h2 := dotProduct_twoSlot (P.G₀.order msk.desc) msk.dim x [] y []
    have hzero : toZModVec (P.G₀.order msk.desc) msk.dim [] = 0 := by
      funext i
      simp [toZModVec_apply]
    rw [hzero, dotProduct_zero, add_zero] at h2
    exact congrArg (fun z => P.GT.encode msk.desc (z • P.GT.generator msk.desc))
      (hdot.trans h2).symm

/-- Exact bounded-range decryption correctness for any integer `z ∈ [-B, B]` realizing `⟨x, y⟩`
modulo `q` when `2 * B < q`. -/
theorem linFHDec_correct (P : BiDecodablePairingGroupFamily) {κ ℓ B : ℕ} {d : P.G₀.Desc}
    {msk : LinFHMsk P.G₀} {sk ct : List (List Bool)} {x y : List ℕ} {z : ℤ}
    (hmsk : msk ∈ (ProbComp.eval (linFHSetupGivenDesc P.G₀ κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (linFHKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (linFHEnc P κ msk y)).support)
    (hBq : 2 * B < P.G₀.order d) (hzB : |z| ≤ (B : ℤ))
    (hz : (z : ZMod (P.G₀.order d)) =
      dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y)) :
    linFHDec P d ℓ B sk ct = some z := by
  unfold linFHDec
  rw [linFHDecGT_correct P hmsk hsk hct, ← hz]
  exact P.boundedDLogGT_encode_smul hBq hzB

/-- Centered-representative bounded-range decryption correctness (`ZMod.valMinAbs`). -/
theorem linFHDec_correct_valMinAbs (P : BiDecodablePairingGroupFamily) {κ ℓ B : ℕ} {d : P.G₀.Desc}
    {msk : LinFHMsk P.G₀} {sk ct : List (List Bool)} {x y : List ℕ}
    (hmsk : msk ∈ (ProbComp.eval (linFHSetupGivenDesc P.G₀ κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (linFHKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (linFHEnc P κ msk y)).support)
    (hBq : 2 * B < P.G₀.order d)
    (hB : (ZMod.valMinAbs
      (dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y))).natAbs ≤ B) :
    linFHDec P d ℓ B sk ct = some (ZMod.valMinAbs
      (dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y))) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  exact linFHDec_correct P hmsk hsk hct hBq
    (by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hB) (ZMod.coe_valMinAbs _)

/-- Soundness of `linFHDec`: every accepted output `some z` satisfies `|z| ≤ B` and matches
`linFHDecGT`. -/
theorem linFHDec_sound (P : BiDecodablePairingGroupFamily) {d : P.G₀.Desc} {ℓ B : ℕ}
    {sk ct : List (List Bool)} {z : ℤ} (h : linFHDec P d ℓ B sk ct = some z) :
    |z| ≤ (B : ℤ) ∧
      linFHDecGT P d ℓ sk ct =
        some (P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d)) := by
  unfold linFHDec at h
  cases hgt : linFHDecGT P d ℓ sk ct with
  | none =>
    rw [hgt] at h
    cases h
  | some w =>
    rw [hgt] at h
    obtain ⟨hz, hw⟩ := P.boundedDLogGT_sound h
    exact ⟨hz, by rw [hw]⟩

/-- Strict malformed-length rejection for `linFHDec`. -/
theorem linFHDec_eq_none_of_length_ne (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (ℓ B : ℕ) {sk ct : List (List Bool)}
    (hne : sk.length ≠ 2 * ℓ + 4 ∨ ct.length ≠ 2 * ℓ + 4) :
    linFHDec P d ℓ B sk ct = none := by
  have hgt : linFHDecGT P d ℓ sk ct = none := by
    unfold linFHDecGT dpvsPairWord
    rcases hne with h | h <;> simp [h]
  simp [linFHDec, hgt]

/-- Strict out-of-range rejection when `|valMinAbs ⟨x, y⟩| > B`. -/
theorem linFHDec_eq_none_of_gt (P : BiDecodablePairingGroupFamily) {κ ℓ B : ℕ} {d : P.G₀.Desc}
    {msk : LinFHMsk P.G₀} {sk ct : List (List Bool)} {x y : List ℕ}
    (hmsk : msk ∈ (ProbComp.eval (linFHSetupGivenDesc P.G₀ κ ℓ d)).support)
    (hsk : sk ∈ (ProbComp.eval (linFHKeyGen P κ msk x)).support)
    (hct : ct ∈ (ProbComp.eval (linFHEnc P κ msk y)).support)
    (hgt : B < (ZMod.valMinAbs
      (dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y))).natAbs) :
    linFHDec P d ℓ B sk ct = none := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  set val := dotProduct (toZModVec (P.G₀.order d) ℓ x) (toZModVec (P.G₀.order d) ℓ y)
  have hle : val.valMinAbs.natAbs ≤ P.G₀.order d / 2 := ZMod.natAbs_valMinAbs_le val
  have hnowrap : val.valMinAbs.natAbs + B < P.G₀.order d := by omega
  unfold linFHDec
  rw [linFHDecGT_correct P hmsk hsk hct]
  dsimp only
  change P.boundedDLogGT d B (P.GT.encode d (val • P.GT.generator d)) = none
  rw [← ZMod.coe_valMinAbs val]
  exact P.boundedDLogGT_eq_none_of_gt hgt hnowrap

/-- Exact agreement of `linFHKeyInExp` with `linFHKeyExps` encoded in `F`. -/
theorem linFHKeyInExp_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (data : LinFHMskData)
    {x2 : List ℕ} (hlen : x2.length = data.slots.length) (r : ℕ) :
    linFHKeyInExp F d data r
        (x2.map fun (e : ℕ) => F.encode d ((e : ZMod (F.order d)) • F.generator d)) =
      (linFHKeyExps (F.order d) data x2 r).map fun e =>
        F.smul (d, e, F.encode d (F.generator d)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  set q := F.order d
  set L := data.slots.length
  let xFn : Fin L → F.Carrier d :=
    fun i => (x2[i.val]'(hlen.symm ▸ i.isLt) : ZMod q) • F.generator d
  have hxWords : (x2.map fun (e : ℕ) => F.encode d ((e : ZMod q) • F.generator d)) =
      List.ofFn fun i : Fin L => F.encode d (xFn i) :=
    List.ext_getElem (by simp [L, hlen]) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_ofFn, xFn]
  have hmsm (f : LinFHSlot → ℕ) :
      F.groupMsmWord d (data.slots.map fun sl => negModNat q (f sl))
        (List.ofFn fun i : Fin L => F.encode d (xFn i)) =
      F.encode d (((negModNat q ((data.slots.zip x2).foldl
        (fun acc p => (acc + f p.1 * p.2) % q) 0) : ℕ) : ZMod q) • F.generator d) := by
    rw [F.groupMsmWord_ofFn_nat, negModNat_natCast, foldl_mod_sum_cast, Nat.cast_zero, zero_add]
    have hzip : data.slots.zip x2 = List.ofFn fun i : Fin L =>
        (data.slots[i.val], x2[i.val]'(hlen.symm ▸ i.isLt)) :=
      List.ext_getElem (by simp [L, hlen]) fun i hi _ => by simp
    rw [hzip, List.map_ofFn, List.sum_ofFn, ← Finset.sum_neg_distrib, Finset.sum_smul]
    refine congrArg (F.encode d) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show i.val < data.slots.length from i.isLt), Option.map_some,
      Option.getD_some, negModNat_natCast, xFn, smul_smul, Function.comp_apply, Nat.cast_mul,
      neg_mul]
  unfold linFHKeyInExp linFHKeyExps
  simp only [List.map_cons, List.cons_append, List.nil_append]
  dsimp only [q] at hxWords hmsm ⊢
  rw [hxWords, hmsm LinFHSlot.w, hmsm LinFHSlot.v]
  simp only [F.smul_encode, F.add_encode, ← add_smul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    List.cons.injEq]
  refine ⟨trivial, trivial, congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)),
    congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)), ?_⟩
  refine List.ext_getElem (by simp [L, hlen]) fun i hi _ => ?_
  simp only [List.length_map, List.length_zip, List.length_ofFn] at hi
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, xFn, F.add_encode, ← add_smul,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  congr 2
  ring

/-- Exact agreement of `linFHEncInExp` with `linFHCtExps` encoded in `F`. -/
theorem linFHEncInExp_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (data : LinFHMskData)
    {y2 : List ℕ} (hlen : y2.length = data.slots.length) (s : ℕ) :
    linFHEncInExp F d data s
        (y2.map fun (e : ℕ) => F.encode d ((e : ZMod (F.order d)) • F.generator d)) =
      (linFHCtExps (F.order d) data y2 s).map fun e =>
        F.smul (d, e, F.encode d (F.generator d)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  set q := F.order d
  set L := data.slots.length
  set sa := s * data.a % q
  let ytFn : Fin L → ZMod q := fun i =>
    (y2[i.val]'(hlen.symm ▸ i.isLt) : ZMod q) + s * data.slots[i.val].w +
      sa * data.slots[i.val].v
  have hyt : ((data.slots.zip
      (y2.map fun (e : ℕ) => F.encode d ((e : ZMod q) • F.generator d))).map
      fun (sl, yw) => F.add (d, yw, F.smul (d, (s * sl.w + sa * sl.v) % q,
        F.encode d (F.generator d)))) =
      List.ofFn fun i : Fin L => F.encode d (ytFn i • F.generator d) :=
    List.ext_getElem (by simp [L, hlen]) fun i hi _ => by
      simp only [List.length_map, List.length_zip] at hi
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode,
        F.add_encode, ← add_smul, ytFn, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      congr 2
      ring
  have hsums := linFHFoldSums_cast (NeZero.ne q) (data.w'0 * s + data.w'1 * sa)
    (data.v'0 * s + data.v'1 * sa)
    ((data.slots.zip y2).map fun (sl, y) => ((sl.w', sl.v'), (y + s * sl.w + sa * sl.v) % q))
  have hmsm (f : LinFHSlot → ℕ) :
      F.groupMsmWord d (data.slots.map fun sl => negModNat q (f sl))
        (List.ofFn fun i : Fin L => F.encode d (ytFn i • F.generator d)) =
      F.encode d ((-(∑ i : Fin L, (f data.slots[i.val] : ZMod q) * ytFn i)) • F.generator d) := by
    rw [F.groupMsmWord_ofFn_nat, ← Finset.sum_neg_distrib, Finset.sum_smul]
    refine congrArg (F.encode d) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show i.val < data.slots.length from i.isLt), Option.map_some,
      Option.getD_some, negModNat_natCast, smul_smul, neg_mul]
  have hzip : data.slots.zip y2 = List.ofFn fun i : Fin L =>
      (data.slots[i.val], y2[i.val]'(hlen.symm ▸ i.isLt)) :=
    List.ext_getElem (by simp [L, hlen]) fun i hi _ => by simp
  have hsumEq (proj : ℕ × ℕ → ℕ) :
      ((((data.slots.zip y2).map fun (sl, y) =>
        ((sl.w', sl.v'), (y + s * sl.w + sa * sl.v) % q)).map
        fun p => (proj p.1 : ZMod q) * p.2).sum) =
      ∑ i : Fin L, (proj (data.slots[i.val].w', data.slots[i.val].v') : ZMod q) * ytFn i := by
    rw [hzip, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ytFn]
  unfold linFHEncInExp linFHCtExps
  simp only [List.map_cons, List.cons_append, List.nil_append]
  dsimp only [q, sa] at hyt hsums hmsm hzip hsumEq ⊢
  rw [hyt, hmsm LinFHSlot.w', hmsm LinFHSlot.v']
  simp only [F.smul_encode, F.add_encode, ← add_smul, negModNat_natCast, hsums.1, hsums.2,
    hsumEq Prod.fst, hsumEq Prod.snd, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    List.cons.injEq]
  refine ⟨congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)),
    congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)), trivial, trivial,
    List.ext_getElem (by simp [L, hlen]) fun i hi _ => by
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip, ytFn, sa, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul]⟩

end Cslib.Crypto.AdvancedEnc.IPFE
