/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Init

import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level BFV and BGV Public-Key Decryption and Failure Bounds

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` with executable word-level
decryption and fresh-encryption decryption-failure bounds for BFV and BGV over
`R_q = Negacyclic (ZMod q) d` (background: [LyubashevskyPeikertRegev2010],
[FanVercauteren2012], [BrakerskiGentryVaikuntanathan2014]):

1. **Word-level BFV and BGV decryption** (`phaseWordResidues`, `bfvDecryptWord`, `bgvDecryptWord`,
   `bfvDecryptWord_eq`, `bgvDecryptWord_eq`, `computableInPolyTime_phaseWordResidues`,
   `computableInPolyTime_bfvDecryptWord`, `computableInPolyTime_bgvDecryptWord`): validates
   canonical secret-key (`validMsgWord`) and ciphertext (`validPKWord`) wire encodings (returning
   `none` on malformed or non-canonical inputs), computes phase residues `b - a * s mod q`, applies
   integer-only nearest-integer modulus switching via `ZMod.modulusSwitchResidue` for BFV or
   centered reduction via `valMinAbsResidue` modulo `t` for BGV, agrees with `some` of
   `BFV.decrypt` and `BGV.decrypt` on canonical inputs, and is computable in uniform polynomial time
   for unary degree `d` and binary moduli `t, q`.
2. **Decryption-failure games and tail bounds** (`exceedsBoundRes`, `pkDecryptErrorGame`,
   `succProbability_bfvDecryptErrorGame_le`, `succProbability_bgvDecryptErrorGame_le`): bounds the
   probability that fresh key generation and encryption fail to decrypt back to `m` by the sum of
   the five sampler tail probabilities (`sampleS`, `sampleEPk`, `sampleU`, `sampleE0`, `sampleE1`)
   whenever the BFV or BGV `pkNoiseBound` margin holds.

## Scope

This module complements `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (public-key
encryption and `IND-CPA` security without word-level decryption or decryption-failure games),
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean` (evaluation-key generation and
conditional `IND-CPA` steps without word-level decryption), and
`CslibFrontier/Crypto/Computational/RLWE/BFV/Basic.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean` (deterministic algebraic decryptors over
`Ciphertext` without word encodings, uniform polynomial-time certificates, or sampled failure
games). The failure bounds hold for every positive modulus `q` regardless of mask-sampling bias,
because `bfv_decrypt_encryptDet` and `bgv_decrypt_encryptDet` hold for all masks `a`. No new
hardness assumption is introduced. Approximate CKKS decryption, decryption after homomorphic
evaluation, and evaluation-key security are outside scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.phaseWordResidues` (interface lemmas `phaseWordResidues_eq`,
  `phaseWordResidues_eq_none_iff`): fail-closed word-level modular phase residue extraction
  `b - a * s mod q` validating canonical `validMsgWord` secret keys and `validPKWord` ciphertexts.
* `Cslib.Crypto.RLWE.PublicKey.bfvDecryptWord` (interface lemmas `bfvDecryptWord_def`,
  `bfvDecryptWord_eq`, `bfvDecryptWord_eq_none_iff`),
  `Cslib.Crypto.RLWE.PublicKey.bgvDecryptWord` (interface lemmas `bgvDecryptWord_def`,
  `bgvDecryptWord_eq`, `bgvDecryptWord_eq_none_iff`): fail-closed word-level BFV and BGV decryption
  on canonical secret-key and ciphertext words.
* `Cslib.Crypto.RLWE.PublicKey.exceedsBoundRes`: Boolean residue-list predicate checking whether
  any of the first `d` coordinates has centered magnitude modulo `q` strictly greater than `B`.
* `Cslib.Crypto.RLWE.PublicKey.pkDecryptErrorGame`: fresh-encryption decryption-failure game for a
  public-key `Family` and word-level decryptor.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.decodePolyResidues_coeffResidues`,
  `Cslib.Crypto.RLWE.PublicKey.phaseWordResidues_eq`,
  `Cslib.Crypto.RLWE.PublicKey.phaseWordResidues_eq_none_iff`: residue round-trip, canonical
  word-level phase correctness, and fail-closed rejection characterization.
* `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_phaseWordResidues`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_bfvDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_bgvDecryptWord`: uniform polynomial-time
  realizability of `phaseWordResidues`, `bfvDecryptWord`, and `bgvDecryptWord`.
* `Cslib.Crypto.RLWE.PublicKey.succProbability_pkEncrypt_bind_le`: five-tail union bound over
  fresh public-key key generation and encryption.
* `Cslib.Crypto.RLWE.PublicKey.succProbability_bfvDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_bgvDecryptErrorGame_le`: five-tail
  decryption-failure probability bounds for fresh BFV and BGV public-key encryptions.

## References

Background references only.

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014 (ITCS
  2012; IACR ePrint 2011/277).
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Word-Level BFV and BGV Decryption -/

/-- Decoding the residue list `coeffResidues p` recovers `p`. -/
theorem decodePolyResidues_coeffResidues {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) :
    decodePolyResidues d q (coeffResidues p) = p := by
  rw [coeffResidues_eq_polyResidues, decodePolyResidues_polyResidues]

/-- Word-level phase residue extraction: validates canonical secret-key (`validMsgWord`) and
ciphertext (`validPKWord`) wire encodings, returning `some` length-`d` phase residues
`b - a * s mod q` on canonical inputs and `none` on malformed or non-canonical inputs. -/
@[expose] def phaseWordResidues (d q : ℕ) (sk ct : List Bool) : Option (List ℕ) :=
  if validMsgWord d q sk && validPKWord d q ct then
    let s := padResidues d q ((Decoder.list Decoder.nat).decode sk)
    let c := decodeRLWEBatchResidues 1 d ct
    some (subResidues q (padResidues d q (c.2.headD []))
      (negacyclicMulResidues d q (padResidues d q (c.1.headD [])) s))
  else
    none

/-- `phaseWordResidues` returns `none` iff either the secret-key word or the ciphertext word fails
canonical wire validation (`validMsgWord` / `validPKWord`). -/
@[simp] theorem phaseWordResidues_eq_none_iff (d q : ℕ) (sk ct : List Bool) :
    phaseWordResidues d q sk ct = none ↔
      validMsgWord d q sk = false ∨ validPKWord d q ct = false := by
  unfold phaseWordResidues
  cases validMsgWord d q sk <;> cases validPKWord d q ct <;> simp

/-- `phaseWordResidues` computes `some (polyResidues (ct.phase (decodePolyResidues d q sk)).coeffs)`
on canonical secret-key residue words and canonically encoded ciphertexts. -/
theorem phaseWordResidues_eq {d q : ℕ} [NeZero q] (sk : List ℕ)
    (hsk : validMsgWord d q (encList encNat sk) = true) (ct : Ciphertext d q) :
    phaseWordResidues d q (encList encNat sk) (encodeCiphertext ct) =
      some (polyResidues (ct.phase (decodePolyResidues d q sk)).coeffs) := by
  unfold phaseWordResidues
  simp only [hsk, validPKWord_encodeCiphertext, Bool.and_self, ↓reduceIte, Decoder.decode_enc,
    decode_encodeCiphertext, List.headD_cons, padResidues_eq_polyResidues,
    decodePolyResidues_polyResidues]
  refine congrArg some ?_
  change subResidues q (polyResidues ct.body.coeffs)
    (negacyclicMulResidues d q (List.ofFn fun i => (ct.mask.coeffs i).val)
      (List.ofFn fun i => ((decodePolyResidues d q sk).coeffs i).val)) = _
  rw [negacyclicMulResidues_ofFn (NeZero.pos q)]
  change subResidues q (polyResidues ct.body.coeffs) (polyResidues _) = _
  rw [subResidues_polyResidues]
  rfl

/-- Word-level BFV decryption: extracts canonical phase residues `b - a * s mod q` via
`phaseWordResidues` and applies integer-only nearest-integer modulus switching via
`ZMod.modulusSwitchResidue`, returning `none` on malformed or non-canonical inputs. -/
def bfvDecryptWord (d t q : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  (phaseWordResidues d q sk ct).map fun ph =>
    encList encNat (ph.map fun (r : ℕ) => ZMod.modulusSwitchResidue q t (r : ℤ))

/-- Unfolding interface lemma for `bfvDecryptWord`. -/
theorem bfvDecryptWord_def (d t q : ℕ) (sk ct : List Bool) :
    bfvDecryptWord d t q sk ct =
      (phaseWordResidues d q sk ct).map fun ph =>
        encList encNat (ph.map fun (r : ℕ) => ZMod.modulusSwitchResidue q t (r : ℤ)) :=
  by unfold bfvDecryptWord; rfl

/-- `bfvDecryptWord` returns `none` iff either the secret-key word or the ciphertext word fails
canonical wire validation. -/
@[simp] theorem bfvDecryptWord_eq_none_iff (d t q : ℕ) (sk ct : List Bool) :
    bfvDecryptWord d t q sk ct = none ↔
      validMsgWord d q sk = false ∨ validPKWord d q ct = false := by
  rw [bfvDecryptWord_def, Option.map_eq_none_iff, phaseWordResidues_eq_none_iff]

/-- Word-level BGV decryption: extracts canonical phase residues `b - a * s mod q` via
`phaseWordResidues`, takes centered lifts via `valMinAbsResidue`, and reduces modulo `t`,
returning `none` on malformed or non-canonical inputs. -/
def bgvDecryptWord (d t q : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  (phaseWordResidues d q sk ct).map fun ph =>
    encList encNat (ph.map fun r => (valMinAbsResidue q r % (t : ℤ)).toNat)

/-- Unfolding interface lemma for `bgvDecryptWord`. -/
theorem bgvDecryptWord_def (d t q : ℕ) (sk ct : List Bool) :
    bgvDecryptWord d t q sk ct =
      (phaseWordResidues d q sk ct).map fun ph =>
        encList encNat (ph.map fun r => (valMinAbsResidue q r % (t : ℤ)).toNat) :=
  by unfold bgvDecryptWord; rfl

/-- `bgvDecryptWord` returns `none` iff either the secret-key word or the ciphertext word fails
canonical wire validation. -/
@[simp] theorem bgvDecryptWord_eq_none_iff (d t q : ℕ) (sk ct : List Bool) :
    bgvDecryptWord d t q sk ct = none ↔
      validMsgWord d q sk = false ∨ validPKWord d q ct = false := by
  rw [bgvDecryptWord_def, Option.map_eq_none_iff, phaseWordResidues_eq_none_iff]

/-- `bfvDecryptWord` agrees with `some` of `BFV.decrypt` on canonical secret-key residue words and
canonically encoded ciphertexts. -/
theorem bfvDecryptWord_eq {d t q : ℕ} [NeZero q] [NeZero t] (sk : List ℕ)
    (hsk : validMsgWord d q (encList encNat sk) = true) (ct : Ciphertext d q) :
    bfvDecryptWord d t q (encList encNat sk) (encodeCiphertext ct) =
      some (encList encNat (coeffResidues (BFV.decrypt t (decodePolyResidues d q sk) ct))) := by
  unfold bfvDecryptWord
  rw [phaseWordResidues_eq sk hsk ct, Option.map_some, coeffResidues_eq_polyResidues]
  congr 2
  simp only [polyResidues, List.map_ofFn, Function.comp_def, BFV.decrypt, coeffs_ofCoeffs]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [ZMod.modulusSwitchResidue_eq_val (NeZero.pos q) (NeZero.pos t), Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- `bgvDecryptWord` agrees with `some` of `BGV.decrypt` on canonical secret-key residue words and
canonically encoded ciphertexts. -/
theorem bgvDecryptWord_eq {d t q : ℕ} [NeZero q] [NeZero t] (sk : List ℕ)
    (hsk : validMsgWord d q (encList encNat sk) = true) (ct : Ciphertext d q) :
    bgvDecryptWord d t q (encList encNat sk) (encodeCiphertext ct) =
      some (encList encNat (coeffResidues (BGV.decrypt t (decodePolyResidues d q sk) ct))) := by
  unfold bgvDecryptWord
  rw [phaseWordResidues_eq sk hsk ct, Option.map_some, coeffResidues_eq_polyResidues]
  congr 2
  simp only [polyResidues, List.map_ofFn, Function.comp_def, BGV.decrypt, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [valMinAbsResidue_val]
  exact (congrArg Int.toNat (ZMod.val_intCast _)).symm

/-- `phaseWordResidues` is computable in uniform polynomial time for unary `d` and binary `q`,
returning `encOption (encList encNat)`. -/
@[fun_prop]
theorem computableInPolyTime_phaseWordResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {sk ct : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hsk : ComputableInPolyTime sk enc encBits)
    (hct : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime (fun x => phaseWordResidues (d x) (q x) (sk x) (ct x))
      enc (encOption (encList encNat)) := by
  have _ : ComputableInPolyTime
      (fun x => encList encNat ((Decoder.list Decoder.nat).decode (sk x))) enc encBits :=
    ((Decoder.list Decoder.nat).computableInPolyTime.comp hsk).encoding_comp
  have _ : ComputableInPolyTime
      (fun x => ((Decoder.list Decoder.nat).decode (sk x)).all fun r => decide (r < q x))
      enc encBool :=
    ComputableInPolyTime.allWithInput (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun x => (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (ct x)).2).all
        fun r => decide (r < q x)) enc encBool :=
    ComputableInPolyTime.allWithInput (by realize_ppt) (by realize_ppt)
  realize_ppt [phaseWordResidues, validMsgWord, validPKWord, ctWord]

/-- `bfvDecryptWord` is computable in uniform polynomial time in `(1^κ, sk, ct)` for unary `d` and
binary `t, q`, returning `encOption encBits`. -/
theorem computableInPolyTime_bfvDecryptWord {d t q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      bfvDecryptWord (d p.1) (t p.1) (q p.1) p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encBits) := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [bfvDecryptWord]

/-- `bgvDecryptWord` is computable in uniform polynomial time in `(1^κ, sk, ct)` for unary `d` and
binary `t, q`, returning `encOption encBits`. -/
theorem computableInPolyTime_bgvDecryptWord {d t q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      bgvDecryptWord (d p.1) (t p.1) (q p.1) p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encBits) := by
  realize_ppt [bgvDecryptWord]

/-! ### 2. Decryption-Failure Games -/

/-- Returns `true` when any of the first `d` entries of `l` (defaulting to `0`) has centered
magnitude modulo `q` (measured by `valMinAbsResidue q`, which is the identity at `q = 0`)
strictly greater than `B`. -/
@[expose] def exceedsBoundRes (d q B : ℕ) (l : List ℕ) : Bool :=
  (List.range d).any fun i => decide ((B : ℤ) < |valMinAbsResidue q (l.getD i 0)|)

private theorem abs_centerLift_le_of_exceedsBoundRes_false {d q B : ℕ} {l : List ℕ}
    (h : exceedsBoundRes d q B l = false) (i : Fin d) :
    |(centerLiftPoly (decodePolyResidues d q l)).coeffs i| ≤ (B : ℤ) := by
  simp only [exceedsBoundRes, List.any_eq_false, List.mem_range, decide_eq_true_eq, not_lt] at h
  have hi := h i.val i.isLt
  rw [valMinAbsResidue_eq, Int.cast_natCast] at hi
  rwa [coeffs_centerLiftPoly, decodePolyResidues, coeffs_ofCoeffs]

/-- Decryption-failure game at security parameter `κ`: samples `(pk, sk) ← F.keyGen κ` and
`ct ← F.encrypt κ pk msg`, returning `true` when `dec sk ct ≠ some expected` (so decryption
rejection `none` fails closed as an error). -/
@[expose] noncomputable def pkDecryptErrorGame (F : Family)
    (dec : List Bool → List Bool → Option (List Bool)) (msg expected : List Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let (pk, sk) ← F.keyGen κ
    let ct ← F.encrypt κ pk msg
    return decide (dec sk ct ≠ some expected)

/-- Five-tail union bound over fresh public-key generation and encryption for any canonical
plaintext word (`validMsgWord (F.d κ) (F.q κ) msg = true`): if every bounded tuple
`(s, e, u, e₀, e₁)` (with `sL` in the support of `F.sampleS κ` and centered lifts within
`B_s, B_epk, B_u, B_e0, B_e1`) and every mask `a` satisfies `pred sk ct = false`, then sampling
`(pk, sk) ← F.keyGen κ` and `ct ← F.encrypt κ pk msg` returns `true` with probability at most
`δ_s + δ_epk + δ_u + δ_e0 + δ_e1`. -/
theorem succProbability_pkEncrypt_bind_le (F : Family) (κ : ℕ) (msg : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true)
    (B_s B_epk B_u B_e0 B_e1 : ℕ) (pred : List Bool → List Bool → Bool)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e0)) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e1)) ≤ δ_e1)
    (hgood : ∀ (s e u e₀ e₁ : Negacyclic ℤ (F.d κ)) (a : Negacyclic (ZMod (F.q κ)) (F.d κ))
      (sL : List ℕ),
      sL ∈ (ProbComp.eval (F.sampleS κ)).support →
      decodePolyResidues (F.d κ) (F.q κ) sL = castPoly s →
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) → (∀ i, |e.coeffs i| ≤ (B_epk : ℤ)) →
      (∀ i, |u.coeffs i| ≤ (B_u : ℤ)) → (∀ i, |e₀.coeffs i| ≤ (B_e0 : ℤ)) →
      (∀ i, |e₁.coeffs i| ≤ (B_e1 : ℤ)) →
      pred (encList encNat sL) (encodeCiphertext (encryptDet (F.η κ)
        (keyGenDet (F.η κ) (castPoly s) a (castPoly e)) (castPoly u) (castPoly e₀) (castPoly e₁)
        (decodePolyResidues (F.d κ) (F.q κ)
          ((Decoder.list Decoder.nat).decode msg)))) = false) :
    Game.succProbability (ProbComp.eval do
        let (pk, sk) ← F.keyGen κ
        let ct ← F.encrypt κ pk msg
        return pred sk ct) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  rw [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ← PMF.toOuterMeasure_apply_singleton]
  simp only [pmf_norm, F.eval_keyGen, F.eval_encrypt _ _ _ hmsg, ENNReal.coe_add]
  have hs := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδs
  have he := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδepk
  have hu := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδu
  have he0 := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδe0
  have he1 := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδe1
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true}
    ((δ_s : ℝ≥0∞) + ((δ_epk : ℝ≥0∞) + ((δ_u : ℝ≥0∞) + ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞)))))
    fun aL _ _ => ?_).trans (by simp [add_assoc])
  refine (PMF.toOuterMeasure_bind_le_add _ _ {s | exceedsBoundRes (F.d κ) (F.q κ) B_s s = true}
    {true} ((δ_epk : ℝ≥0∞) + ((δ_u : ℝ≥0∞) + ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞))))
    fun s hsSupp hsn => ?_).trans (add_le_add hs le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {e | exceedsBoundRes (F.d κ) (F.q κ) B_epk e = true}
    {true} ((δ_u : ℝ≥0∞) + ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞)))
    fun e _ hen => ?_).trans (add_le_add he le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {u | exceedsBoundRes (F.d κ) (F.q κ) B_u u = true}
    {true} ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞))
    fun u _ hun => ?_).trans (add_le_add hu le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {e₀ | exceedsBoundRes (F.d κ) (F.q κ) B_e0 e₀ = true}
    {true} (δ_e1 : ℝ≥0∞) fun e₀ _ he0n => ?_).trans (add_le_add he0 le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {e₁ | exceedsBoundRes (F.d κ) (F.q κ) B_e1 e₁ = true}
    {true} 0 fun e₁ _ he1n => ?_).trans (by simpa using he1)
  have hfalse := hgood
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) s))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) u))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e₀))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e₁))
    (decodePolyResidues (F.d κ) (F.q κ) aL) s hsSupp
    (castPoly_centerLiftPoly _).symm
    (abs_centerLift_le_of_exceedsBoundRes_false (Bool.eq_false_iff.mpr hsn))
    (abs_centerLift_le_of_exceedsBoundRes_false (Bool.eq_false_iff.mpr hen))
    (abs_centerLift_le_of_exceedsBoundRes_false (Bool.eq_false_iff.mpr hun))
    (abs_centerLift_le_of_exceedsBoundRes_false (Bool.eq_false_iff.mpr he0n))
    (abs_centerLift_le_of_exceedsBoundRes_false (Bool.eq_false_iff.mpr he1n))
  simp only [castPoly_centerLiftPoly] at hfalse
  simp [hfalse]

private theorem succProbability_decryptWord_le (F : Family) (κ t : ℕ)
    (dec : List Bool → List Bool → Option (List Bool))
    (decPoly : Negacyclic (ZMod (F.q κ)) (F.d κ) → Ciphertext (F.d κ) (F.q κ) →
      Negacyclic (ZMod t) (F.d κ))
    (msgPoly : Negacyclic (ZMod (F.q κ)) (F.d κ)) (m : Negacyclic (ZMod t) (F.d κ))
    (B_s B_epk B_u B_e' ηVal : ℕ) (hη : F.η κ = ηVal)
    (hs_valid : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
    (hdec : ∀ sk, validMsgWord (F.d κ) (F.q κ) (encList encNat sk) = true → ∀ ct,
      dec (encList encNat sk) (encodeCiphertext ct) =
        some (encList encNat (coeffResidues (decPoly (decodePolyResidues (F.d κ) (F.q κ) sk) ct))))
    (hcor : ∀ s e u e₀ e₁ : Negacyclic ℤ (F.d κ), ∀ a : Negacyclic (ZMod (F.q κ)) (F.d κ),
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) → (∀ i, |e.coeffs i| ≤ (B_epk : ℤ)) →
      (∀ i, |u.coeffs i| ≤ (B_u : ℤ)) → (∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ)) →
      (∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ)) →
      decPoly (castPoly s) (encryptDet ηVal (keyGenDet ηVal (castPoly s) a (castPoly e))
        (castPoly u) (castPoly e₀) (castPoly e₁) msgPoly) = m)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (pkDecryptErrorGame F dec
      (encList encNat (coeffResidues msgPoly)) (encList encNat (coeffResidues m)) κ) ≤
      δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  refine succProbability_pkEncrypt_bind_le F κ _ (validMsgWord_coeffResidues msgPoly)
    B_s B_epk B_u B_e' B_e'
    (fun sk ct => decide (dec sk ct ≠ some (encList encNat (coeffResidues m))))
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1
    fun s e u e₀ e₁ a sL hsSupp hsL hs he hu he0 he1 => ?_
  have hok : dec (encList encNat sL) (encodeCiphertext (encryptDet (F.η κ)
      (keyGenDet (F.η κ) (castPoly s) a (castPoly e)) (castPoly u) (castPoly e₀) (castPoly e₁)
      (decodePolyResidues (F.d κ) (F.q κ)
        ((Decoder.list Decoder.nat).decode (encList encNat (coeffResidues msgPoly)))))) =
      some (encList encNat (coeffResidues m)) := by
    rw [hdec sL (hs_valid sL hsSupp), hsL, hη, Decoder.decode_enc, decodePolyResidues_coeffResidues,
      hcor s e u e₀ e₁ a hs he hu he0 he1]
  simp [hok]

/-- **BFV public-key decryption-failure bound** (`F.η κ = 1`): under canonical secret-key sampling
(`hs_valid`) and the BFV noise budget `2 * (t * pkNoiseBound + (q % t) * (t - 1)) < q`, the failure
probability of `bfvDecryptWord` is at most the sum of the five sampler tail probabilities. -/
theorem succProbability_bfvDecryptErrorGame_le (F : Family) (κ t : ℕ) [NeZero t]
    (m : Negacyclic (ZMod t) (F.d κ)) (B_s B_epk B_u B_e' : ℕ) (hη : F.η κ = 1)
    (hs_valid : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
    (hq : 2 * (t * pkNoiseBound (F.d κ) B_s B_epk B_u B_e' + (F.q κ % t) * (t - 1)) < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (pkDecryptErrorGame F (bfvDecryptWord (F.d κ) t (F.q κ))
      (encList encNat (coeffResidues (castPoly (q := F.q κ)
        ((BFV.delta (F.q κ) t : ℤ) • BFV.plainLift m))))
      (encList encNat (coeffResidues m)) κ) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 :=
  succProbability_decryptWord_le F κ t (bfvDecryptWord (F.d κ) t (F.q κ)) (BFV.decrypt t)
    (castPoly (q := F.q κ) ((BFV.delta (F.q κ) t : ℤ) • BFV.plainLift m)) m B_s B_epk B_u B_e' 1
    hη hs_valid bfvDecryptWord_eq
    (fun s e u e₀ e₁ a hs he hu he0 he1 =>
      bfv_decrypt_encryptDet s e u e₀ e₁ a m hs he hu he0 he1 hq)
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1

/-- **BGV public-key decryption-failure bound** (`F.η κ = t`): under canonical secret-key sampling
(`hs_valid`) and the BGV noise budget `2 * (t / 2 + t * pkNoiseBound) < q`, the failure probability
of `bgvDecryptWord` is at most the sum of the five sampler tail probabilities. -/
theorem succProbability_bgvDecryptErrorGame_le (F : Family) (κ t : ℕ) [NeZero t]
    (m : Negacyclic (ZMod t) (F.d κ)) (B_s B_epk B_u B_e' : ℕ) (hη : F.η κ = t)
    (hs_valid : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
    (hq : 2 * (t / 2 + t * pkNoiseBound (F.d κ) B_s B_epk B_u B_e') < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (pkDecryptErrorGame F (bgvDecryptWord (F.d κ) t (F.q κ))
      (encList encNat (coeffResidues (castPoly (q := F.q κ) (centerLiftPoly m))))
      (encList encNat (coeffResidues m)) κ) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 :=
  succProbability_decryptWord_le F κ t (bgvDecryptWord (F.d κ) t (F.q κ)) (BGV.decrypt t)
    (castPoly (q := F.q κ) (centerLiftPoly m)) m B_s B_epk B_u B_e' t hη hs_valid bgvDecryptWord_eq
    (fun s e u e₀ e₁ a hs he hu he0 he1 =>
      bgv_decrypt_encryptDet s e u e₀ e₁ a m hs he hu he0 he1 hq)
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1

/-! ### 3. Inline Witnesses -/

-- Witness 1 (joint-satisfiability instantiation, via `*_eq` and `*_decrypt_encryptDet`, not an
-- independent numeric evaluation): word-level round-trip of `bfvDecryptWord` and `bgvDecryptWord`
-- at `d = 2, t = 3, q = 97` with nonzero secret `s = ![1, 2]` and message `m = ![2, 1]`.
private example :
    let s : Negacyclic (ZMod 97) 2 := ofCoeffs ![1, 2]
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![2, 1]
    let a : Negacyclic (ZMod 97) 2 := ofCoeffs ![5, 7]
    let ctBfv := encryptDet 1 (keyGenDet 1 s a 1) 1 1 1
      (castPoly ((BFV.delta 97 3 : ℤ) • BFV.plainLift m))
    let ctBgv := encryptDet 3 (keyGenDet 3 s a 1) 1 1 1 (castPoly (centerLiftPoly m))
    bfvDecryptWord 2 3 97 (encList encNat [1, 2]) (encodeCiphertext ctBfv) =
      some (encList encNat (coeffResidues m)) ∧
    bgvDecryptWord 2 3 97 (encList encNat [1, 2]) (encodeCiphertext ctBgv) =
      some (encList encNat (coeffResidues m)) := by
  intro s m a ctBfv ctBgv
  have hsk : validMsgWord 2 97 (encList encNat [1, 2]) = true :=
    validMsgWord_encList rfl (by decide)
  have hs : decodePolyResidues 2 97 [1, 2] = castPoly (ofCoeffs ![1, 2]) := by
    ext i
    fin_cases i <;> decide
  have hs' : s = castPoly (ofCoeffs ![1, 2]) := by
    ext i
    fin_cases i <;> decide
  have hone : (1 : Negacyclic (ZMod 97) 2) = castPoly 1 := by simp
  have h1 : ∀ i : Fin 2, |(1 : Negacyclic ℤ 2).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hs_bd : ∀ i : Fin 2, |(ofCoeffs ![1, 2] : Negacyclic ℤ 2).coeffs i| ≤ (2 : ℕ) := fun i => by
    fin_cases i <;> decide
  rw [bfvDecryptWord_eq _ hsk, bgvDecryptWord_eq _ hsk, hs]
  dsimp only [ctBfv, ctBgv]
  rw [hs', hone]
  exact ⟨congrArg (some ∘ encList encNat ∘ coeffResidues)
      (bfv_decrypt_encryptDet _ 1 1 1 1 a m hs_bd h1 h1 h1 h1 (by decide)),
    congrArg (some ∘ encList encNat ∘ coeffResidues)
      (bgv_decrypt_encryptDet _ 1 1 1 1 a m hs_bd h1 h1 h1 h1 (by decide))⟩

private noncomputable def witConstFamily (ηVal : ℕ) (e1Val : List ℕ) : Family where
  d _ := 2
  q _ := 97
  η _ := ηVal
  sampleS _ := pure [1, 0]
  sampleEPk _ := pure [1, 0]
  sampleU _ := pure [1, 0]
  sampleE0 _ := pure [1, 0]
  sampleE1 _ := pure e1Val

-- Witness 2a: non-vacuity of `succProbability_bfvDecryptErrorGame_le` and
-- `succProbability_bgvDecryptErrorGame_le` giving failure probability `0 < 1` at `d = 2, t = 3,
-- q = 97` with bounded nonzero constant samplers (`B = 1`).
private example :
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![2, 1]
    let msgBfv := encList encNat (coeffResidues (castPoly (q := 97)
      ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)))
    let msgBgv := encList encNat (coeffResidues (castPoly (q := 97) (centerLiftPoly m)))
    let exp := encList encNat (coeffResidues m)
    Game.succProbability (pkDecryptErrorGame (witConstFamily 1 [1, 0])
      (bfvDecryptWord 2 3 97) msgBfv exp 0) < 1 ∧
    Game.succProbability (pkDecryptErrorGame (witConstFamily 3 [1, 0])
      (bgvDecryptWord 2 3 97) msgBgv exp 0) < 1 := by
  intro m msgBfv msgBgv exp
  have h0_eq : exceedsBoundRes 2 97 1 [1, 0] = false := by decide
  have h0 : Game.succProbability ((ProbComp.eval (pure [1, 0])).map (exceedsBoundRes 2 97 1)) ≤ 0 :=
    by simp [h0_eq, pmf_norm, Game.succProbability]
  have hs_valid : ∀ s ∈ (ProbComp.eval (pure [1, 0] : ProbComp (List ℕ))).support,
      validMsgWord 2 97 (encList encNat s) = true := fun s hs => by
    simp only [pmf_norm, PMF.mem_support_pure_iff] at hs
    exact hs ▸ validMsgWord_encList rfl (by decide)
  refine ⟨?_, ?_⟩
  · exact (succProbability_bfvDecryptErrorGame_le (witConstFamily 1 [1, 0]) 0 3 m 1 1 1 1 rfl
      hs_valid (by decide) 0 0 0 0 0 h0 h0 h0 h0 h0).trans_lt (by norm_num)
  · exact (succProbability_bgvDecryptErrorGame_le (witConstFamily 3 [1, 0]) 0 3 m 1 1 1 1 rfl
      hs_valid (by decide) 0 0 0 0 0 h0 h0 h0 h0 h0).trans_lt (by norm_num)

-- Witness 2b (negative boundary witness for `pkDecryptErrorGame`): large constant error
-- `e₁ = [30, 0]` corrupts BFV decryption at `d = 2, t = 3, q = 97`, making `pkDecryptErrorGame`
-- succeed with probability `1`.
private example :
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![0, 0]
    let msgBfv := encList encNat (coeffResidues (castPoly (q := 97)
      ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)))
    let exp := encList encNat (coeffResidues m)
    Game.succProbability (pkDecryptErrorGame (witConstFamily 1 [30, 0])
      (bfvDecryptWord 2 3 97) msgBfv exp 0) = 1 := by
  intro m msgBfv exp
  have hneq (aL : List ℕ) :
      bfvDecryptWord 2 3 97 (encList encNat [1, 0])
        (encodeCiphertext (encryptDet 1
          (keyGenDet 1 (decodePolyResidues 2 97 [1, 0]) (decodePolyResidues 2 97 aL)
            (decodePolyResidues 2 97 [1, 0]))
          (decodePolyResidues 2 97 [1, 0]) (decodePolyResidues 2 97 [1, 0])
          (decodePolyResidues 2 97 [30, 0])
          (decodePolyResidues 2 97 (coeffResidues (castPoly (q := 97)
            ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)))))) ≠ some exp := by
    rw [bfvDecryptWord_eq [1, 0] (validMsgWord_encList (d := 2) (q := 97) rfl (by decide)),
      decodePolyResidues_coeffResidues]
    intro heq
    have h0 := congrArg (fun l => l.getD 0 0) ((encList encNat).injective (Option.some.inj heq))
    simp only [coeffResidues_eq_polyResidues, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, Nat.zero_lt_two, ↓reduceDIte, Option.getD_some, BFV.decrypt,
      phase_encryptDet_keyGenDet, Nat.cast_one, one_smul] at h0
    have hph : (decodePolyResidues 2 97 [1, 0] * decodePolyResidues 2 97 [1, 0] +
        decodePolyResidues 2 97 [30, 0] -
        decodePolyResidues 2 97 [1, 0] * decodePolyResidues 2 97 [1, 0] +
        castPoly (q := 97) ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)).coeffs ⟨0, by omega⟩ =
        ((30 : ℤ) : ZMod 97) := by
      have hpl : BFV.plainLift m = 0 := by
        ext i
        fin_cases i <;> rfl
      simp [hpl, decodePolyResidues]
    rw [hph, ← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)] at h0
    revert h0
    decide
  have hdec : (Decoder.list Decoder.nat).decode msgBfv =
      coeffResidues (castPoly (q := 97) ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)) :=
    Decoder.decode_enc _ _
  have hgame : pkDecryptErrorGame (witConstFamily 1 [30, 0]) (bfvDecryptWord 2 3 97) msgBfv exp 0 =
      PMF.pure true := by
    have hmsg : validMsgWord 2 97 msgBfv = true := validMsgWord_coeffResidues _
    simp only [pkDecryptErrorGame, pmf_norm, Family.eval_keyGen, Family.eval_encrypt,
      witConstFamily, hmsg, hdec]
    simp only [show ∀ aL, decide _ = true from fun aL => decide_eq_true (hneq aL), PMF.bind_const]
  simp [hgame, Game.succProbability]

end Cslib.Crypto.RLWE.PublicKey
