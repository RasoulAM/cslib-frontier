/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative.Core

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Chebyshev BSGS Evaluation

Re-exports the leveled CKKS Chebyshev BSGS native definitions, `q ≤ 1` collapse lemmas, exact
semantic equivalences, and decoding/error-bound bridges from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative/Core.lean`, and proves uniform
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates plus concrete active,
boundary, and input-separation witnesses (background:
[CheonHanKimKimSong2018, CheonKimKimSong2017]).

## Scope

The six registered headline PPT theorems (plus `ckksChebDouble` and `ckksChebCombineStep`) keep only
the ring degree `d` in unary (`encUnary`). Moduli `q`, `q'`, parameters `b`, `s`, `k`, `ℓ`, `keys`,
`leafCoeffs`, signed secret key `s_key` (reduced modulo both `q_{ℓ+b+s+1}` and `q_ℓ` in the decrypt
pipeline), mask `a`, message `m`, error `e`, and ciphertexts use binary encodings (`encNat`,
`encIntBin`, `encList`, `encCtResidues`, `encCKKSLeveledKeysResidues`). Scalar lists `cs` are also
binary. The three stage helpers `ckksChebBabyStep`, `ckksChebBabyTableResidues`, and
`ckksChebGiantChainResidues` take caller-supplied unary caps `maxBaby` and `maxSteps`, which are
derived from `leafCoeffs` inside `ckksChebBSGSResidues` so `b`, `s`, and `ℓ` stay binary
throughout. `leveledKeysResidues` and `chebBSGSLeafCoeffs` are noncomputable representation maps
passed as precomputed binary inputs (`leafCoeffs` has `2 ^ s` blocks of length `2 ^ b`, exponential
in binary `b` and `s`), so the PPT bounds are polynomial in their encoded sizes rather than in
binary `b`, `s`, or real coefficients.

The 14 headline theorems (6 `*_eq`, `decode_ckksChebBSGSDecryptResidues_eq_decrypt`,
`decode_ckksChebBSGSDecryptResidues_error_le`, and 6 headline `@[fun_prop]` PPT witnesses) are
registered in `CslibFrontierResults.Entries.CKKSChebyshevNative`. Eleven stage theorems (six `*_eq`
and five PPT) for `ckksChebDouble`, `ckksChebBabyStep`, `ckksChebBabyTableResidues`,
`ckksChebGiantChainResidues`, `ckksChebCombineStep`, and `ckksChebBSGSRec_fold_eq` remain public,
along with the reusable encoding-bound predicate `ctBounded` and helpers `ctBounded_enc_le`,
`ctBounded_input_le`, `keys_enc_le`, `keys_qs_getD_le`, `ckksScalarResidues_ctBounded`,
`ckksMulRescaleResidues_ctBounded`, `ckksChebBSGSResidues_ctBounded`,
`computableInPolyTime_keysLookup`, and `computableInPolyTime_ckksEncDec`.
Noise bounds are chained from `CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`.
Coefficient synthesis (Remez / Chebyshev interpolation), `ModRaise`, and linear transforms are out
of scope.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ctBounded`: reusable component length and per-residue bit-length bound
  for residue-list ciphertexts.
* `Cslib.Crypto.RLWE.CKKS.ckksTestRlk`: concrete degree-2 relinearization key residue fixture
  shared by downstream CKKS native witnesses.

## Main results

* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksScalarResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksLinCombRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDropLevelResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDropLevelsResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebDouble`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBabyStep`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBabyTableResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebGiantChainResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebCombineStep`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBSGSResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBSGSDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates (only `d` is unary on headline theorems, and
  `maxBaby`/`maxSteps` are derived from `leafCoeffs` inside `ckksChebBSGSResidues`).
* `Cslib.Crypto.RLWE.CKKS.ctBounded_enc_le`, `Cslib.Crypto.RLWE.CKKS.ctBounded_input_le`,
  `Cslib.Crypto.RLWE.CKKS.keys_enc_le`, `Cslib.Crypto.RLWE.CKKS.keys_qs_getD_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksScalarResidues_ctBounded`,
  `Cslib.Crypto.RLWE.CKKS.ckksMulRescaleResidues_ctBounded`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSResidues_ctBounded`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_keysLookup`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEncDec`: reusable ciphertext length/bit-length
  bounds, leveled-key field lookups, and encrypt-evaluate-decrypt wrapper for leveled CKKS
  polynomial-time composition.
* `Cslib.Crypto.RLWE.CKKS.ckksTestParams_exists`: concrete `LeveledParams 1` existence witness
  matching `ckksTestRlk`, shared by downstream CKKS native witnesses.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, pp. 360–384,
  Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Turing.MultiTapeTM

/-! ### 3. Encoding-Length Bounds and `@[fun_prop]` Polynomial-Time Certificates -/

/-- Component length and per-residue bit-length bound for a residue-list ciphertext. -/
@[expose] def ctBounded (maxLen maxBits : ℕ) (ct : List ℕ × List ℕ) : Prop :=
  ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen ∧
    (∀ r ∈ ct.1, (encNat r).length ≤ maxBits) ∧ (∀ r ∈ ct.2, (encNat r).length ≤ maxBits)

/-- A ciphertext satisfying `ctBounded maxLen maxBits` has encoded length at most
`3 * (maxLen * (2 * maxBits + 1)) + 1`. -/
theorem ctBounded_enc_le {maxLen maxBits : ℕ} {ct : List ℕ × List ℕ}
    (h : ctBounded maxLen maxBits ct) :
    (encCtResidues ct).length ≤ 3 * (maxLen * (2 * maxBits + 1)) + 1 := by
  obtain ⟨hl1, hl2, hb1, hb2⟩ := h
  have h1 := length_encList_le_mul encNat hl1 hb1
  have h2 := length_encList_le_mul encNat hl2 hb2
  enc_len [encCtResidues]

private theorem ctBounded_zero {d maxLen maxBits : ℕ} (hd : d ≤ maxLen)
    (hz : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (List.replicate d 0, List.replicate d 0) :=
  ⟨by simp [hd], by simp [hd], fun _ h => (List.eq_of_mem_replicate h).symm ▸ hz,
   fun _ h => (List.eq_of_mem_replicate h).symm ▸ hz⟩

private theorem ctAllZero_bounded {maxLen maxBits : ℕ} {ct : List ℕ × List ℕ}
    (h1 : ct.1.length ≤ maxLen) (h2 : ct.2.length ≤ maxLen)
    (hz1 : ∀ r ∈ ct.1, r = 0) (hz2 : ∀ r ∈ ct.2, r = 0)
    (hzB : (encNat 0).length ≤ maxBits) : ctBounded maxLen maxBits ct :=
  ⟨h1, h2, fun r hr => (hz1 r hr).symm ▸ hzB, fun r hr => (hz2 r hr).symm ▸ hzB⟩

/-- The encoded modulus and scale lists of `CKKSLeveledKeysResidues` are bounded by the encoded
bundle length. -/
theorem keys_enc_le (keys : CKKSLeveledKeysResidues) :
    (encList encNat keys.qs).length ≤ (encCKKSLeveledKeysResidues keys).length ∧
      (encList encIntBin keys.deltas).length ≤ (encCKKSLeveledKeysResidues keys).length := by
  enc_len [encCKKSLeveledKeysResidues_apply]

private theorem encElem_getD_le {β : Type} (e : β ↪ List Bool) {maxBits : ℕ}
    {xs : List β} {k : ℕ} (dflt : β)
    (hxs : (encList e xs).length ≤ maxBits) (hd : (e dflt).length ≤ maxBits) :
    (e (xs.getD k dflt)).length ≤ maxBits := by
  rcases List.getD_mem_or xs k dflt with hmem | hdef
  · have := length_two_encElem_le_encList e hmem
    omega
  · rw [hdef]
    exact hd

/-- The encoded modulus at index `k` (or default `0`) of `keys` has length at most `maxBits`. -/
theorem keys_qs_getD_le {maxBits : ℕ} (keys : CKKSLeveledKeysResidues) (k : ℕ)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (encNat (keys.qs.getD k 0)).length ≤ maxBits :=
  encElem_getD_le encNat 0 ((keys_enc_le keys).1.trans (by omega)) (by omega)

/-- A constant ciphertext emitted by `ckksScalarResidues` from `keys` obeys
`ctBounded maxLen maxBits`. -/
theorem ckksScalarResidues_ctBounded (d k maxLen maxBits : ℕ)
    (keys : CKKSLeveledKeysResidues) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encIntBin 0).length +
      (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksScalarResidues d (keys.qs.getD k 0) (keys.deltas.getD k 0)) := by
  if h0 : d = 0 then simp [ckksScalarResidues, h0, ctBounded] else
  simp only [ckksScalarResidues, h0, ↓reduceIte, ctBounded, List.length_replicate,
    List.length_cons, List.mem_cons, List.mem_replicate]
  refine ⟨hd, by omega, fun _ hr => hr.2.symm ▸ by omega,
    fun _ hr => hr.elim (· ▸ ?_) (fun h => h.2.symm ▸ by omega)⟩
  cases hq : keys.qs.getD k 0 with
  | zero =>
    exact (length_encNat_mono (show _ ≤ (keys.deltas.getD k 0).natAbs by omega)).trans
      ((by simp [encIntBin_apply, encNat_apply] : (encNat _).length ≤ _).trans
        (encElem_getD_le encIntBin (k := k) 0 ((keys_enc_le keys).2.trans (by omega)) (by omega)))
  | succ q' =>
    have hp : (0 : ℤ) < (q' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q')
    exact (length_encNat_mono ((Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr
      (Int.emod_lt_of_pos _ hp)).le).trans (hq ▸ keys_qs_getD_le keys k (by omega))

private theorem ctModSwitchResidues_zero_target (q maxLen : ℕ) (ct : List ℕ × List ℕ)
    (hl : ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen) :
    let out := ctModSwitchResidues q 0 ct
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  have hz (l : List ℕ) : ∀ r ∈ l.map (fun x : ℕ => ZMod.modulusSwitchResidue q 0 (x : ℤ)),
      r = 0 := fun _ hr => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr (Nat.zero_le 1)) _
  exact ⟨by simpa [ctModSwitchResidues] using hl.1, by simpa [ctModSwitchResidues] using hl.2,
    hz ct.1, hz ct.2⟩

private theorem ctModSwitchResidues_ctBounded (q q' maxLen maxBits : ℕ)
    (hq'B : (encNat q').length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits)
    (ct : List ℕ × List ℕ) (hl : ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen) :
    ctBounded maxLen maxBits (ctModSwitchResidues q q' ct) := by
  have hres (r : ℕ) : (encNat (ZMod.modulusSwitchResidue q q' (r : ℤ))).length ≤ maxBits := by
    by_cases h : q ≤ 1 ∨ q' ≤ 1
    · rw [Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one h]
      exact hzB
    · have hq : 0 < q := by omega
      have hq' : 0 < q' := by omega
      have : NeZero q' := ⟨hq'.ne'⟩
      rw [ZMod.modulusSwitchResidue_eq_val hq hq']
      exact (length_encNat_mono (ZMod.val_lt _).le).trans hq'B
  refine ⟨by simpa [ctModSwitchResidues] using hl.1, by simpa [ctModSwitchResidues] using hl.2,
    fun _ hr => ?_, fun _ hr => ?_⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact hres r
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact hres r

private theorem ctAddSub_ctBounded (q maxLen maxBits : ℕ) (hq : q ≠ 0)
    (hqB : (encNat q).length ≤ maxBits)
    (c₁ c₂ : List ℕ × List ℕ) (h₁ : c₁.1.length ≤ maxLen ∧ c₁.2.length ≤ maxLen) :
    ctBounded maxLen maxBits (ctAddResidues q c₁ c₂) ∧
      ctBounded maxLen maxBits (ctSubResidues q c₁ c₂) := by
  have hqP : 0 < q := Nat.pos_of_ne_zero hq
  have hbin (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b < q) (p₁ p₂ : List ℕ) (hl : p₁.length ≤ maxLen) :
      ((p₁.zip p₂).map fun x => f x.1 x.2).length ≤ maxLen ∧
        ∀ r ∈ (p₁.zip p₂).map (fun x => f x.1 x.2), (encNat r).length ≤ maxBits :=
    ⟨by simp only [List.length_map, List.length_zip]
        omega,
     fun _ hr =>
       let ⟨⟨a, b⟩, _, h⟩ := List.mem_map.mp hr
       h ▸ (length_encNat_mono (hf a b).le).trans hqB⟩
  have hmod (a b : ℕ) : (a + b) % q < q := Nat.mod_lt _ hqP
  have hsm (a b : ℕ) : (((a : ℤ) - b) % (q : ℤ)).toNat < q :=
    (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ (by omega))
  exact ⟨⟨(hbin _ hmod _ _ h₁.1).1, (hbin _ hmod _ _ h₁.2).1,
      (hbin _ hmod _ _ h₁.1).2, (hbin _ hmod _ _ h₁.2).2⟩,
    ⟨(hbin _ hsm _ _ h₁.1).1, (hbin _ hsm _ _ h₁.2).1,
      (hbin _ hsm _ _ h₁.1).2, (hbin _ hsm _ _ h₁.2).2⟩⟩

private theorem linComb_foldl_length_le (q maxLen : ℕ) :
    ∀ (ps : List (ℤ × (List ℕ × List ℕ))) (acc : List ℕ × List ℕ),
      acc.1.length ≤ maxLen ∧ acc.2.length ≤ maxLen →
      (ps.foldl (fun a p => ctAddResidues q a (ctScalarMulResidues q p.1 p.2)) acc).1.length ≤
        maxLen ∧
      (ps.foldl (fun a p => ctAddResidues q a (ctScalarMulResidues q p.1 p.2)) acc).2.length ≤
        maxLen
  | [], _, h => h
  | _ :: ps, acc, h => linComb_foldl_length_le q maxLen ps _
      ⟨by
          simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
          omega,
       by
          simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
          omega⟩

private theorem ckksLinCombRescaleResidues_zero_target (d q maxLen : ℕ) (cs : List ℤ)
    (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen) :
    let out := ckksLinCombRescaleResidues d q 0 cs cts
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  by_cases hq : q = 0
  · simp [ckksLinCombRescaleResidues, hq, hd]
  · simp only [ckksLinCombRescaleResidues, hq, ↓reduceIte]
    exact ctModSwitchResidues_zero_target q maxLen _
      (linComb_foldl_length_le q maxLen _ _ ⟨by simpa using hd, by simpa using hd⟩)

private theorem ckksLinCombRescaleResidues_ctBounded (d q q' maxLen maxBits : ℕ)
    (cs : List ℤ) (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen)
    (hq'B : (encNat q').length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksLinCombRescaleResidues d q q' cs cts) := by
  by_cases hq : q = 0
  · subst hq
    simpa [ckksLinCombRescaleResidues] using ctBounded_zero hd hzB
  · simp only [ckksLinCombRescaleResidues, hq, ↓reduceIte]
    exact ctModSwitchResidues_ctBounded q q' maxLen maxBits hq'B hzB _
      (linComb_foldl_length_le q maxLen _ _ ⟨by simpa using hd, by simpa using hd⟩)

private theorem ckksMulRescaleResidues_zero_target (d q b ℓ maxLen : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ : List ℕ × List ℕ) (hd : d ≤ maxLen) :
    let out := ckksMulRescaleResidues d q 0 b ℓ rlk c₁ c₂
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  cases q with
  | zero =>
    rw [ckksMulRescaleResidues_zero_q]
    exact ⟨by simp [hd], by simp [hd],
      fun _ hr => List.eq_of_mem_replicate hr, fun _ hr => List.eq_of_mem_replicate hr⟩
  | succ q'' =>
    have hb := relinResidues_bounds d (q'' + 1) b ℓ (fun _ => Nat.succ_ne_zero q'') rlk
      (ctTensorResidues d (q'' + 1) c₁ c₂)
    exact ctModSwitchResidues_zero_target (q'' + 1) maxLen _ ⟨hb.1.trans hd, hb.2.1.trans hd⟩

/-- Output ciphertext of `ckksMulRescaleResidues` obeys `ctBounded maxLen maxBits`. -/
theorem ckksMulRescaleResidues_ctBounded (d q q' b ℓ maxLen maxBits : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hq'B : (encNat q').length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂) := by
  cases q with
  | zero =>
    rw [ckksMulRescaleResidues_zero_q]
    exact ctBounded_zero hd hzB
  | succ q'' =>
    have hb := relinResidues_bounds d (q'' + 1) b ℓ (fun _ => Nat.succ_ne_zero q'') rlk
      (ctTensorResidues d (q'' + 1) c₁ c₂)
    exact ctModSwitchResidues_ctBounded (q'' + 1) q' maxLen maxBits hq'B hzB _
      ⟨hb.1.trans hd, hb.2.1.trans hd⟩

private theorem ctZip_zero_allZero {maxLen : ℕ} (f : ℕ → ℕ → ℕ) {a b : List ℕ × List ℕ}
    (ha : a.1.length ≤ maxLen ∧ a.2.length ≤ maxLen ∧ (∀ r ∈ a.1, r = 0) ∧ (∀ r ∈ a.2, r = 0))
    (h1 : ∀ x y, x = 0 → y ∈ b.1 → f x y = 0) (h2 : ∀ x y, x = 0 → y ∈ b.2 → f x y = 0) :
    let o := ((a.1.zip b.1).map fun p => f p.1 p.2, (a.2.zip b.2).map fun p => f p.1 p.2)
    o.1.length ≤ maxLen ∧ o.2.length ≤ maxLen ∧ (∀ r ∈ o.1, r = 0) ∧ (∀ r ∈ o.2, r = 0) :=
  ⟨by simp only [List.length_map, List.length_zip]
      omega,
   by simp only [List.length_map, List.length_zip]
      omega,
   fun _ hr => let ⟨⟨x, y⟩, h, heq⟩ := List.mem_map.mp hr
     heq ▸ h1 x y (ha.2.2.1 x (List.of_mem_zip h).1) (List.of_mem_zip h).2,
   fun _ hr => let ⟨⟨x, y⟩, h, heq⟩ := List.mem_map.mp hr
     heq ▸ h2 x y (ha.2.2.2 x (List.of_mem_zip h).1) (List.of_mem_zip h).2⟩

private theorem ctAdd_bounded_of_mul (d q_hi q_lo b ℓ_ks maxLen maxBits : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ rhs : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hqloB : (encNat q_lo).length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits)
    (hrhs : q_lo = 0 → (∀ r ∈ rhs.1, r = 0) ∧ ∀ r ∈ rhs.2, r = 0) :
    ctBounded maxLen maxBits
      (ctAddResidues q_lo (ckksMulRescaleResidues d q_hi q_lo b ℓ_ks rlk c₁ c₂) rhs) := by
  by_cases hq0 : q_lo = 0
  · subst hq0
    obtain ⟨z1, z2⟩ := hrhs rfl
    obtain ⟨a1, a2, az1, az2⟩ := ctZip_zero_allZero (fun x y => (x + y) % 0)
      (ckksMulRescaleResidues_zero_target d q_hi b ℓ_ks maxLen rlk c₁ c₂ hd)
      (fun _ _ hx hy => by simp [hx, z1 _ hy]) (fun _ _ hx hy => by simp [hx, z2 _ hy])
    exact ctAllZero_bounded a1 a2 az1 az2 hzB
  · have ht := ckksMulRescaleResidues_ctBounded d q_hi q_lo b ℓ_ks maxLen maxBits rlk c₁ c₂
      hd hqloB hzB
    exact (ctAddSub_ctBounded q_lo maxLen maxBits hq0 hqloB _ rhs ⟨ht.1, ht.2.1⟩).1

private theorem ctBounded_mulSub (d q_hi q_lo b ℓ_ks maxLen maxBits : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ rhs : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hqloB : (encNat q_lo).length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    let t := ckksMulRescaleResidues d q_hi q_lo b ℓ_ks rlk c₁ c₂
    ctBounded maxLen maxBits (ctSubResidues q_lo (ctAddResidues q_lo t t) rhs) := by
  by_cases hq0 : q_lo = 0
  · subst hq0
    have ht := ckksMulRescaleResidues_zero_target d q_hi b ℓ_ks maxLen rlk c₁ c₂ hd
    have ha := ctZip_zero_allZero (b := ckksMulRescaleResidues d q_hi 0 b ℓ_ks rlk c₁ c₂)
      (fun x y => (x + y) % 0) ht
      (fun _ _ hx hy => by simp [hx, ht.2.2.1 _ hy]) (fun _ _ hx hy => by simp [hx, ht.2.2.2 _ hy])
    obtain ⟨s1, s2, sz1, sz2⟩ := ctZip_zero_allZero (b := rhs)
      (fun x y => (((x : ℤ) - y) % (0 : ℤ)).toNat) ha
      (fun _ _ hx _ => by simp [hx]) (fun _ _ hx _ => by simp [hx])
    exact ctAllZero_bounded s1 s2 sz1 sz2 hzB
  · have h2 := ctAdd_bounded_of_mul d q_hi q_lo b ℓ_ks maxLen maxBits rlk c₁ c₂
      (ckksMulRescaleResidues d q_hi q_lo b ℓ_ks rlk c₁ c₂) hd hqloB hzB (fun h => (hq0 h).elim)
    exact (ctAddSub_ctBounded q_lo maxLen maxBits hq0 hqloB _ rhs ⟨h2.1, h2.2.1⟩).2

private theorem ckksChebDouble_ctBounded (d q_hi q_lo b ℓ_ks maxLen maxBits : ℕ)
    (d_lo : ℤ) (rlk : List (List ℕ × List ℕ)) (h : List ℕ × List ℕ)
    (hd : d ≤ maxLen) (hqloB : (encNat q_lo).length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksChebDouble d q_hi q_lo b ℓ_ks d_lo rlk h) :=
  ctBounded_mulSub d q_hi q_lo b ℓ_ks maxLen maxBits rlk h h _ hd hqloB hzB

private theorem ckksChebBabyStep_ctBounded (d lvl maxBaby maxLen maxBits : ℕ)
    (keys : CKKSLeveledKeysResidues) (prev : List (List ℕ × List ℕ)) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encIntBin 0).length +
      (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (ckksChebBabyStep d lvl maxBaby keys prev).length ≤ maxBaby + 1 ∧
      ∀ ct ∈ ckksChebBabyStep d lvl maxBaby keys prev, ctBounded maxLen maxBits ct := by
  have hqlo := keys_qs_getD_le (maxBits := maxBits) keys lvl (by omega)
  exact ⟨List.length_take_le _ _, fun _ hct => (List.mem_append.mp (List.mem_of_mem_take hct)).elim
    (fun hd' => (List.mem_cons.mp hd').elim
      (· ▸ ckksScalarResidues_ctBounded d lvl maxLen maxBits keys hd hk) fun h =>
        let ⟨_, _, h⟩ := List.mem_map.mp h
        h ▸ ckksLinCombRescaleResidues_ctBounded _ _ _ _ _ _ _ hd hqlo (by omega))
    fun hup => by split_ifs at hup
                  · exact List.mem_singleton.mp hup ▸ ckksChebDouble_ctBounded _ _ _ _ _ _ _ _ _ _
                      hd hqlo (by omega)
                  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hup
                    exact (List.mem_cons.mp hp).elim
                      (· ▸ ctBounded_mulSub _ _ _ _ _ _ _ _ p.2 p.1 _ hd hqlo (by omega)) (fun h =>
                        List.mem_singleton.mp h ▸ ckksChebDouble_ctBounded _ _ _ _ _ _ _ _ _ _ hd
                          hqlo (by omega))⟩

private theorem ctBounded_input_ct {d : ℕ} (ct : List ℕ × List ℕ) :
    ctBounded (d + (encCtResidues ct).length)
      ((encNat 0).length + (encCtResidues ct).length) ct := by
  have hl1 : ct.1.length ≤ (encList encNat ct.1).length :=
    Cslib.Encoding.length_le_length_encList encNat ct.1
  have hl2 : ct.2.length ≤ (encList encNat ct.2).length :=
    Cslib.Encoding.length_le_length_encList encNat ct.2
  have hc : (encList encNat ct.1).length ≤ (encCtResidues ct).length ∧
      (encList encNat ct.2).length ≤ (encCtResidues ct).length := by
    enc_len [encCtResidues]
  refine ⟨by omega, by omega, fun r hr => ?_, fun r hr => ?_⟩
  · have := length_two_encElem_le_encList encNat hr
    omega
  · have := length_two_encElem_le_encList encNat hr
    omega

/-- An input ciphertext `ct` satisfies `ctBounded (d + (encCtResidues ct).length) maxBits ct`
whenever `(encNat 0).length + (encCtResidues ct).length ≤ maxBits`. -/
theorem ctBounded_input_le {d maxBits : ℕ} (ct : List ℕ × List ℕ)
    (hb : (encNat 0).length + (encCtResidues ct).length ≤ maxBits) :
    ctBounded (d + (encCtResidues ct).length) maxBits ct :=
  let ⟨hl1, hl2, hb1, hb2⟩ := ctBounded_input_ct (d := d) ct
  ⟨hl1, hl2, fun r hr => (hb1 r hr).trans (by omega), fun r hr => (hb2 r hr).trans (by omega)⟩

private theorem computableInPolyTime_zeroCt {α : Type} {enc : α ↪ List Bool} {d : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues :=
  (ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (encOut := encNat) 0)).prod
    (ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (encOut := encNat) 0))

/-- Simultaneous uniform polynomial-time lookups of `qs`, `deltas`, `b`, `ksLens`, and `rlks`
from a `CKKSLeveledKeysResidues` bundle at binary levels `hi` and `lo`. -/
theorem computableInPolyTime_keysLookup {α : Type} {enc : α ↪ List Bool}
    {keys : α → CKKSLeveledKeysResidues} {hi lo : α → ℕ}
    (hk : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hhi : ComputableInPolyTime hi enc encNat) (hlo : ComputableInPolyTime lo enc encNat) :
    ComputableInPolyTime (fun x => (keys x).qs.getD (hi x) 0) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).qs.getD (lo x) 0) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).deltas.getD (hi x) 0) enc encIntBin ∧
    ComputableInPolyTime (fun x => (keys x).deltas.getD (lo x) 0) enc encIntBin ∧
    ComputableInPolyTime (fun x => (keys x).b) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).ksLens.getD (hi x) 0) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).rlks.getD (hi x) []) enc encKeySwitchKeyResidues := by
  have hqs : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) := by polytime
  have hds : ComputableInPolyTime (fun x => (keys x).deltas) enc (encList encIntBin) := by polytime
  have hks : ComputableInPolyTime (fun x => (keys x).ksLens) enc (encList encNat) := by polytime
  have hrk : ComputableInPolyTime (fun x => (keys x).rlks) enc
      (encList encKeySwitchKeyResidues) := by polytime
  exact ⟨ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hhi,
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hlo,
    ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0 hds hhi,
    ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0 hds hlo,
    by polytime,
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hks hhi,
    ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues) [] hrk hhi⟩

/-- `ckksScalarResidues` is computable in uniform polynomial time with unary `d` and binary `q`
and `c`. -/
@[fun_prop]
theorem computableInPolyTime_ckksScalarResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {c : α → ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encIntBin) :
    ComputableInPolyTime (fun x => ckksScalarResidues (d x) (q x) (c x)) enc encCtResidues := by
  have hzero := ComputableInPolyTime.const (encIn := enc) (encOut := encNat) 0
  simpa only [ckksScalarResidues, Nat.le_zero, decide_eq_true_eq, Function.comp_apply] using
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hd (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (encOut := encCtResidues) ([], []))
      ((ComputableInPolyTime.replicate hd hzero).prod
        ((ComputableInPolyTime.intBin_emodNat' hc hq).cons'
          (ComputableInPolyTime.replicate
            (ComputableInPolyTime.unary_sub.comp (hd.prod (ComputableInPolyTime.const 1))) hzero)))

/-- `ckksLinCombRescaleResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `q'`, `cs`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksLinCombRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' : α → ℕ} {cs : α → List ℤ} {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcs : ComputableInPolyTime cs enc (encList encIntBin))
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksLinCombRescaleResidues (d x) (q x) (q' x) (cs x) (cts x))
      enc encCtResidues := by
  let maxLen (x : α) := d x
  let maxBits (x : α) := (encNat 0).length + (encNat (q x)).length
  have hcond : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool := by realize_ppt
  have hzip := (ComputableInPolyTime.zip encIntBin encCtResidues).comp (hcs.prod hcts)
  have hinit := computableInPolyTime_zeroCt hd
  let encStep := encProd (encProd encNat encCtResidues) (encProd encIntBin encCtResidues)
  let hp1 := ComputableInPolyTime.fst (encProd encNat encCtResidues)
    (encProd encIntBin encCtResidues)
  let hp2 := ComputableInPolyTime.snd (encProd encNat encCtResidues)
    (encProd encIntBin encCtResidues)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (List ℕ × List ℕ)) × (ℤ × (List ℕ × List ℕ)) =>
        if p.1.1 = 0 then p.1.2
        else ctAddResidues p.1.1 p.1.2 (ctScalarMulResidues p.1.1 p.2.1 p.2.2))
      encStep encCtResidues := by
    have hz : ComputableInPolyTime
        (fun p : (ℕ × (List ℕ × List ℕ)) × (ℤ × (List ℕ × List ℕ)) => decide (p.1.1 = 0))
        encStep encBool := by realize_ppt
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hz hp1.snd'
      (computableInPolyTime_ctAddResidues hp1.fst' hp1.snd'
        (computableInPolyTime_ctScalarMulResidues hp1.fst' hp2.fst' hp2.snd'))
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (maxLen x * (2 * maxBits x + 1)) + 1) := by
    have _ := hd.polyBounded_length
    have _ := hq.polyBounded_length
    dsimp only [maxLen, maxBits]
    growth_poly
  have hacc := ComputableInPolyTime.foldlWith_inv
    (step := fun q acc (p : ℤ × (List ℕ × List ℕ)) =>
      if q = 0 then acc else ctAddResidues q acc (ctScalarMulResidues q p.1 p.2))
    hq hzip hinit hstep (fun x acc => ctBounded (maxLen x) (maxBits x) acc)
    (fun x => ctBounded_zero le_rfl (Nat.le_add_right _ _))
    (fun x acc p _ hinv => by
      by_cases hq0 : q x = 0
      · simpa only [hq0, ↓reduceIte] using hinv
      · simpa only [hq0, ↓reduceIte] using (ctAddSub_ctBounded (q x) (maxLen x) (maxBits x) hq0
          (Nat.le_add_left _ _) acc (ctScalarMulResidues (q x) p.1 p.2) ⟨hinv.1, hinv.2.1⟩).1)
    hsize (fun _ _ hinv => ctBounded_enc_le hinv)
  have heq : (fun x => if decide (q x = 0) = true
        then (List.replicate (d x) 0, List.replicate (d x) 0)
      else ctModSwitchResidues (q x) (q' x) (((cs x).zip (cts x)).foldl (fun acc p =>
        if q x = 0 then acc else ctAddResidues (q x) acc (ctScalarMulResidues (q x) p.1 p.2))
        (List.replicate (d x) 0, List.replicate (d x) 0))) =
      fun x => ckksLinCombRescaleResidues (d x) (q x) (q' x) (cs x) (cts x) := funext fun x => by
    by_cases hq0 : q x = 0
    · simp [ckksLinCombRescaleResidues, hq0]
    · simp only [ckksLinCombRescaleResidues, hq0, ↓reduceIte, decide_false, Bool.false_eq_true]
  exact heq ▸ ComputableInPolyTime.ite' hcond hinit
    (computableInPolyTime_ctModSwitchResidues hq hq' hacc)

/-- `ckksDropLevelResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `q'`, `delta`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDropLevelResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' : α → ℕ} {delta : α → ℤ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hdelta : ComputableInPolyTime delta enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksDropLevelResidues (d x) (q x) (q' x) (delta x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_ckksLinCombRescaleResidues hd hq hq'
    (hdelta.cons' (ComputableInPolyTime.const []))
    (hct.cons' (ComputableInPolyTime.const []))

/-- `ckksDropLevelsResidues` is computable in uniform polynomial time with unary `d` and binary
`k`, `ℓ`, `keys`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDropLevelsResidues {α : Type} {enc : α ↪ List Bool}
    {d k ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hk : ComputableInPolyTime k enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksDropLevelsResidues (d x) (k x) (ℓ x) (keys x) (ct x))
      enc encCtResidues := by
  let maxLen (x : α) := d x + (encCtResidues (ct x)).length
  let maxBits (x : α) := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct x)).length
  have hsteps := (ComputableInPolyTime.binary_min_unary'
    ((ComputableInPolyTime.length_list encNat).comp
      (by polytime : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat)))
    hk).of_enc_eq fun _ => congrArg encUnary (Nat.min_comm _ _)
  have hsteps_b : ComputableInPolyTime (fun x => min (k x) (keys x).qs.length) enc encNat := by
    realize_ppt
  have hrange := ComputableInPolyTime.range_binary' hsteps
  have hpar := (hd.prod hkeys).prod (hℓ.prod hsteps_b)
  let encStep := encProd (encProd (encProd (encProd encUnary encCKKSLeveledKeysResidues)
    (encProd encNat encNat)) encCtResidues) encNat
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × (List ℕ × List ℕ)) × ℕ =>
        let lvl := p.1.1.2.1 + p.1.1.2.2 - 1 - p.2
        ckksDropLevelResidues p.1.1.1.1 (p.1.1.1.2.qs.getD (lvl + 1) 0)
          (p.1.1.1.2.qs.getD lvl 0) (p.1.1.1.2.deltas.getD (lvl + 1) 0) p.1.2)
      encStep encCtResidues := by
    have ⟨hqh, hql, hdh, _⟩ := computableInPolyTime_keysLookup
      (by polytime : ComputableInPolyTime (fun p => p.1.1.1.2) encStep encCKKSLeveledKeysResidues)
      (by realize_ppt : ComputableInPolyTime
        (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × (List ℕ × List ℕ)) × ℕ =>
          p.1.1.2.1 + p.1.1.2.2 - 1 - p.2 + 1) encStep encNat)
      (by realize_ppt : ComputableInPolyTime
        (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × (List ℕ × List ℕ)) × ℕ =>
          p.1.1.2.1 + p.1.1.2.2 - 1 - p.2) encStep encNat)
    exact computableInPolyTime_ckksDropLevelResidues (by polytime) hqh hql hdh (by polytime)
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (maxLen x * (2 * maxBits x + 1)) + 1) := by
    have _ := hd.polyBounded_length
    have _ := hkeys.polyBounded_length
    have _ := hct.polyBounded_length
    dsimp only [maxLen, maxBits]
    growth_poly
  exact ComputableInPolyTime.foldlWith_inv
    (step := fun (par : (ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) acc i =>
      let lvl := par.2.1 + par.2.2 - 1 - i
      ckksDropLevelResidues par.1.1 (par.1.2.qs.getD (lvl + 1) 0) (par.1.2.qs.getD lvl 0)
        (par.1.2.deltas.getD (lvl + 1) 0) acc)
    hpar hrange hct hstep (fun x acc => ctBounded (maxLen x) (maxBits x) acc)
    (fun x => ctBounded_input_le (ct x) (Nat.add_le_add_right (Nat.le_add_right _ _) _))
    (fun x _ _ _ _ => ckksLinCombRescaleResidues_ctBounded _ _ _ (maxLen x) (maxBits x) _ _
      (Nat.le_add_right _ _) (keys_qs_getD_le (keys x) _ (Nat.le_add_right _ _))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    hsize (fun _ _ hinv => ctBounded_enc_le hinv)

/-- `ckksChebDouble` is computable in uniform polynomial time with unary `d` and binary `q_hi`,
`q_lo`, `b`, `ℓ_ks`, `delta_lo`, `rlk`, and `h`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebDouble {α : Type} {enc : α ↪ List Bool}
    {d q_hi q_lo b ℓ_ks : α → ℕ} {delta_lo : α → ℤ}
    {rlk : α → List (List ℕ × List ℕ)} {h : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqh : ComputableInPolyTime q_hi enc encNat)
    (hql : ComputableInPolyTime q_lo enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ_ks enc encNat)
    (hdlo : ComputableInPolyTime delta_lo enc encIntBin)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hh : ComputableInPolyTime h enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebDouble (d x) (q_hi x) (q_lo x) (b x) (ℓ_ks x) (delta_lo x) (rlk x) (h x))
      enc encCtResidues := by
  have ht := computableInPolyTime_ckksMulRescaleResidues hd hqh hql hb hℓ hrlk hh hh
  exact computableInPolyTime_ctSubResidues hql
    (computableInPolyTime_ctAddResidues hql ht ht)
    (computableInPolyTime_ckksScalarResidues hd hql hdlo)

/-- `ckksChebBabyStep` is computable in uniform polynomial time with unary `d` and `maxBaby`, and
binary `lvl`, `keys`, and `prev`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBabyStep {α : Type} {enc : α ↪ List Bool}
    {d lvl maxBaby : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {prev : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hlvl : ComputableInPolyTime lvl enc encNat)
    (hmax : ComputableInPolyTime maxBaby enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hprev : ComputableInPolyTime prev enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksChebBabyStep (d x) (lvl x) (maxBaby x) (keys x) (prev x))
      enc (encList encCtResidues) := by
  have ⟨hqh, hql, hdh, hdl, hb_k, hksl, hrlk⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => lvl x + 1) enc encNat) hlvl
  have hdrop := (computableInPolyTime_ckksScalarResidues hd hql hdl).cons'
    (ComputableInPolyTime.mapWith
      (computableInPolyTime_ckksDropLevelResidues (hd.comp (ComputableInPolyTime.fst _ _))
        (hqh.comp (ComputableInPolyTime.fst _ _)) (hql.comp (ComputableInPolyTime.fst _ _))
        (hdh.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.listDropWithInput hprev (ComputableInPolyTime.const 1)))
  have hp1 := ComputableInPolyTime.listGetD_dyn hprev (ComputableInPolyTime.const 1)
    (computableInPolyTime_zeroCt hd)
  have hcond : ComputableInPolyTime (fun x => decide ((prev x).length ≤ 2)) enc encBool := by
    realize_ppt
  have hle_br := (computableInPolyTime_ckksChebDouble hd hqh hql hb_k hksl hdl hrlk hp1)
    |>.cons' (ComputableInPolyTime.const (encOut := encList encCtResidues) [])
  have hhi := ComputableInPolyTime.listDropWithInput hprev
    ((ComputableInPolyTime.unary_div_const 2).comp (ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.length_list encCtResidues).comp hprev).prod
        (ComputableInPolyTime.const 1))))
  have hpairs := (ComputableInPolyTime.zip encCtResidues encCtResidues).comp
    (hhi.prod (ComputableInPolyTime.listDropWithInput hhi (ComputableInPolyTime.const 1)))
  have hx1 := computableInPolyTime_ckksDropLevelResidues hd hqh hql hdh hp1
  have hf := ComputableInPolyTime.fst enc (encProd encCtResidues encCtResidues)
  have hs := ComputableInPolyTime.snd enc (encProd encCtResidues encCtResidues)
  have ht := computableInPolyTime_ckksMulRescaleResidues (hd.comp hf) (hqh.comp hf)
    (hql.comp hf) (hb_k.comp hf) (hksl.comp hf) (hrlk.comp hf) hs.snd' hs.fst'
  have hgt_br := ComputableInPolyTime.flatMapWithInput
    (f := fun x (p : (List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
      let qh := (keys x).qs.getD (lvl x + 1) 0
      let ql := (keys x).qs.getD (lvl x) 0
      let t := ckksMulRescaleResidues (d x) qh ql (keys x).b
        ((keys x).ksLens.getD (lvl x + 1) 0) ((keys x).rlks.getD (lvl x + 1) []) p.2 p.1
      [ctSubResidues ql (ctAddResidues ql t t) (ckksDropLevelResidues (d x) qh ql
          ((keys x).deltas.getD (lvl x + 1) 0)
          ((prev x).getD 1 (List.replicate (d x) 0, List.replicate (d x) 0))),
       ckksChebDouble (d x) qh ql (keys x).b ((keys x).ksLens.getD (lvl x + 1) 0)
          ((keys x).deltas.getD (lvl x) 0) ((keys x).rlks.getD (lvl x + 1) []) p.2])
    hpairs ((computableInPolyTime_ctSubResidues (hql.comp hf)
      (computableInPolyTime_ctAddResidues (hql.comp hf) ht ht) (hx1.comp hf)).cons'
      ((computableInPolyTime_ckksChebDouble (hd.comp hf) (hqh.comp hf) (hql.comp hf)
        (hb_k.comp hf) (hksl.comp hf) (hdl.comp hf) (hrlk.comp hf) hs.snd').cons'
        (ComputableInPolyTime.const (encOut := encList encCtResidues) [])))
  have hres := ComputableInPolyTime.listTakeWithInput
    ((ComputableInPolyTime.listAppend encCtResidues).comp
      (hdrop.prod (ComputableInPolyTime.ite hcond hle_br hgt_br)))
    (ComputableInPolyTime.unary_succ.comp hmax)
  simpa only [Function.comp_apply, ckksChebBabyStep, decide_eq_true_eq] using hres

/-- `ckksChebBabyTableResidues` is computable in uniform polynomial time with unary `d` and
`maxBaby`, and binary `b`, `ℓ`, `keys`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBabyTableResidues {α : Type} {enc : α ↪ List Bool}
    {d b ℓ maxBaby : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hmax : ComputableInPolyTime maxBaby enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebBabyTableResidues (d x) (b x) (ℓ x) (maxBaby x) (keys x) (ct_x x))
      enc (encList encCtResidues) := by
  let maxLen (x : α) := d x + (encCtResidues (ct_x x)).length
  let maxBits (x : α) := (encNat 0).length + (encIntBin 0).length +
    (encCKKSLeveledKeysResidues (keys x)).length + (encCtResidues (ct_x x)).length
  have hsteps := (ComputableInPolyTime.binary_min_unary' hmax hb).of_enc_eq fun _ =>
    congrArg encUnary (Nat.min_comm _ _)
  have hl0 : ComputableInPolyTime (fun x => ℓ x + min (b x) (maxBaby x)) enc encNat := by
    realize_ppt
  have ⟨_, hq0, _, hd0, _⟩ := computableInPolyTime_keysLookup hkeys hl0 hl0
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => (maxBaby x + 2) * (2 * (3 * (maxLen x * (2 * maxBits x + 1)) + 1) + 1)) := by
    have ⟨_, _, _, _⟩ := (⟨hd.polyBounded_length, hmax.polyBounded_length,
      hkeys.polyBounded_length, hct.polyBounded_length⟩ : _ ∧ _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  exact ComputableInPolyTime.foldlWith_inv
    (step := fun (par : ((ℕ × ℕ) × CKKSLeveledKeysResidues) × (ℕ × ℕ)) prev i =>
      ckksChebBabyStep par.1.1.1 (par.2.1 + par.2.2 - 1 - i) par.1.1.2 par.1.2 prev)
    (((hd.prod hmax).prod hkeys).prod (hℓ.prod (by realize_ppt))) (.range_binary' hsteps)
    ((computableInPolyTime_ckksScalarResidues hd hq0 hd0).cons' (hct.cons' (.const [])))
    (computableInPolyTime_ckksChebBabyStep
      (by polytime) (by realize_ppt) (by polytime) (by polytime) (by polytime))
    (fun x prev => prev.length ≤ maxBaby x + 2 ∧ ∀ ct ∈ prev, ctBounded (maxLen x) (maxBits x) ct)
    (fun x => ⟨by simp, fun _ hct' => (List.mem_cons.mp hct').elim
      (· ▸ ckksScalarResidues_ctBounded _ _ _ _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (fun h => List.mem_singleton.mp h ▸ ctBounded_input_le (ct_x x)
        (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _))⟩)
    (fun x _ _ _ _ => And.imp_left Nat.le_succ_of_le (ckksChebBabyStep_ctBounded _ _ _ (maxLen x)
      (maxBits x) _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    hsize (fun _ _ h => length_encList_le_mul _ h.1 fun _ c => ctBounded_enc_le (h.2 _ c))

/-- `ckksChebGiantChainResidues` is computable in uniform polynomial time with unary `d` and
`maxSteps`, and binary `s`, `ℓ`, `keys`, and `g`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebGiantChainResidues {α : Type} {enc : α ↪ List Bool}
    {d s ℓ maxSteps : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {g : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hs : ComputableInPolyTime s enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hmax : ComputableInPolyTime maxSteps enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hg : ComputableInPolyTime g enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebGiantChainResidues (d x) (s x) (ℓ x) (maxSteps x) (keys x) (g x))
      enc (encList encCtResidues) := by
  let maxLen (x : α) := d x + (encCtResidues (g x)).length
  let maxBits (x : α) := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (g x)).length
  have hsteps := (ComputableInPolyTime.binary_min_unary' hmax hs).of_enc_eq fun _ =>
    congrArg encUnary (Nat.min_comm _ _)
  have hsteps_b : ComputableInPolyTime (fun x => min (s x) (maxSteps x)) enc encNat := by
    realize_ppt
  let encStep := encProd (encProd (encProd (encProd encUnary encCKKSLeveledKeysResidues)
    (encProd encNat encNat)) (encList encCtResidues)) encNat
  let hp1 := ComputableInPolyTime.fst (encProd (encProd (encProd encUnary
    encCKKSLeveledKeysResidues) (encProd encNat encNat)) (encList encCtResidues)) encNat
  have ⟨hqh, hql, _, hdl, hb_s, hksl, hrlk⟩ := computableInPolyTime_keysLookup
    hp1.fst'.fst'.snd'
    (by realize_ppt : ComputableInPolyTime
      (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × ℕ =>
        p.1.1.2.1 + p.1.1.2.2 - 1 - p.2 + 1) encStep encNat)
    (by realize_ppt : ComputableInPolyTime
      (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × ℕ =>
        p.1.1.2.1 + p.1.1.2.2 - 1 - p.2) encStep encNat)
  have hstep := (computableInPolyTime_ckksChebDouble hp1.fst'.fst'.fst' hqh hql hb_s hksl hdl hrlk
    (ComputableInPolyTime.listGetD_dyn hp1.snd' (ComputableInPolyTime.const 0)
      (computableInPolyTime_zeroCt hp1.fst'.fst'.fst'))).cons' hp1.snd'
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => (maxSteps x + 1) * (2 * (3 * (maxLen x * (2 * maxBits x + 1)) + 1) + 1)) := by
    have ⟨_, _, _, _⟩ := (⟨hd.polyBounded_length, hmax.polyBounded_length,
      hkeys.polyBounded_length, hg.polyBounded_length⟩ : _ ∧ _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (step := fun (par : (ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) acc i =>
      let lvl := par.2.1 + par.2.2 - 1 - i
      ckksChebDouble par.1.1 (par.1.2.qs.getD (lvl + 1) 0) (par.1.2.qs.getD lvl 0)
        par.1.2.b (par.1.2.ksLens.getD (lvl + 1) 0) (par.1.2.deltas.getD lvl 0)
        (par.1.2.rlks.getD (lvl + 1) [])
        (acc.getD 0 (List.replicate par.1.1 0, List.replicate par.1.1 0)) :: acc)
    ((hd.prod hkeys).prod (hℓ.prod hsteps_b))
    (ComputableInPolyTime.range_binary' (ComputableInPolyTime.unary_sub.comp
      (hsteps.prod (ComputableInPolyTime.const 1))))
    (hg.cons' (ComputableInPolyTime.const [])) hstep
    (fun x pre acc => acc.length ≤ pre.length + 1 ∧ ∀ ct ∈ acc, ctBounded (maxLen x) (maxBits x) ct)
    (fun x => ⟨by simp, fun _ hct' => List.mem_singleton.mp hct' ▸
      ctBounded_input_le (g x) (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩)
    (fun x _ _ _ _ hinv => ⟨by
      rw [List.length_cons, List.length_append]
      exact Nat.succ_le_succ hinv.1, fun ct hct' => (List.mem_cons.mp hct').elim
      (· ▸ ckksChebDouble_ctBounded _ _ _ _ _ (maxLen x) (maxBits x) _ _ _ (Nat.le_add_right _ _)
        (keys_qs_getD_le (keys x) _ (Nat.le_add_right _ _))
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (hinv.2 ct)⟩)
    hsize (fun x pre _ hpre hinv => by
      have hp : pre.length ≤ min (s x) (maxSteps x) - 1 := by simpa using hpre.length_le
      exact length_encList_le_mul encCtResidues (by omega) fun _ hct' =>
        ctBounded_enc_le (hinv.2 _ hct'))).1
  have hite := ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_le' hsteps (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const []) hfold
  simpa only [Function.comp_apply, ckksChebGiantChainResidues, Nat.le_zero, decide_eq_true_eq]
    using hite

/-- `ckksChebCombineStep` is computable in uniform polynomial time with unary `d` and binary
`keys`, `st`, and `giant`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebCombineStep {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {st : α → List (List ℕ × List ℕ) × ℕ} {giant : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hst : ComputableInPolyTime st enc (encProd (encList encCtResidues) encNat))
    (hg : ComputableInPolyTime giant enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksChebCombineStep (d x) (keys x) (st x) (giant x))
      enc (encProd (encList encCtResidues) encNat) := by
  let encP := encProd (encProd encUnary encCKKSLeveledKeysResidues) (encProd encNat encCtResidues)
  let hp := ComputableInPolyTime.fst (encProd encP encCtResidues) encCtResidues
  let hp1 := hp.fst'
  have ⟨hqh, hql, hdh, _, hb_q, hksl, hrlk⟩ := computableInPolyTime_keysLookup hp1.fst'.snd'
    hp1.snd'.fst' (by realize_ppt : ComputableInPolyTime
      (fun q : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × (List ℕ × List ℕ))) ×
        (List ℕ × List ℕ)) × (List ℕ × List ℕ) => q.1.1.2.1 - 1)
      (encProd (encProd encP encCtResidues) encCtResidues) encNat)
  have hpa := (ComputableInPolyTime.pairAdjacentWith (encP := encP)
    (f := fun (par : (ℕ × CKKSLeveledKeysResidues) × (ℕ × (List ℕ × List ℕ))) qCt rCt =>
      ctAddResidues (par.1.2.qs.getD (par.2.1 - 1) 0)
        (ckksMulRescaleResidues par.1.1 (par.1.2.qs.getD par.2.1 0)
          (par.1.2.qs.getD (par.2.1 - 1) 0) par.1.2.b (par.1.2.ksLens.getD par.2.1 0)
          (par.1.2.rlks.getD par.2.1 []) par.2.2 qCt)
        (ckksDropLevelResidues par.1.1 (par.1.2.qs.getD par.2.1 0)
          (par.1.2.qs.getD (par.2.1 - 1) 0) (par.1.2.deltas.getD par.2.1 0) rCt))
    (computableInPolyTime_ctAddResidues hql (computableInPolyTime_ckksMulRescaleResidues
      hp1.fst'.fst' hqh hql hb_q hksl hrlk hp1.snd'.snd' hp.snd')
      (computableInPolyTime_ckksDropLevelResidues hp1.fst'.fst' hqh hql hdh
        (ComputableInPolyTime.snd _ _)))).comp
    (((hd.prod hkeys).prod (hst.snd'.prod hg)).prod hst.fst')
  exact hpa.prod (by realize_ppt)

private theorem ckksChebCombineStep_ctBounded (d maxLen maxBits : ℕ)
    (keys : CKKSLeveledKeysResidues) (st : List (List ℕ × List ℕ) × ℕ) (g : List ℕ × List ℕ)
    (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    ∀ ct ∈ (ckksChebCombineStep d keys st g).1, ctBounded maxLen maxBits ct := fun _ hct' =>
  let ⟨qCt, _, rCt, _, h⟩ := (ComputableInOWithOutput.pairAdjacent_mem_args st.1).2 _ hct'
  h ▸ ctAdd_bounded_of_mul d (keys.qs.getD st.2 0) (keys.qs.getD (st.2 - 1) 0)
    keys.b (keys.ksLens.getD st.2 0) maxLen maxBits (keys.rlks.getD st.2 []) g qCt _ hd
    (keys_qs_getD_le keys _ hk) ((Nat.le_add_right _ _).trans hk) fun hq0 => by
      rw [hq0]
      exact (ckksLinCombRescaleResidues_zero_target d (keys.qs.getD st.2 0) maxLen
        [keys.deltas.getD st.2 0] [rCt] hd).2.2

/-- Every ciphertext produced by `ckksChebBSGSResidues` obeys `ctBounded maxLen maxBits` whenever
`d ≤ maxLen` and `(encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits`. -/
theorem ckksChebBSGSResidues_ctBounded (d b s ℓ maxLen maxBits : ℕ)
    (keys : CKKSLeveledKeysResidues) (leafCoeffs : List (List ℤ)) (ct_x : List ℕ × List ℕ)
    (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksChebBSGSResidues d b s ℓ keys leafCoeffs ct_x) := by
  have hzB : (encNat 0).length ≤ maxBits := (Nat.le_add_right _ _).trans hk
  have hfold : ∀ (gs : List (List ℕ × List ℕ)) (st : List (List ℕ × List ℕ) × ℕ),
      (∀ ct ∈ st.1, ctBounded maxLen maxBits ct) →
      ∀ ct ∈ (gs.foldl (ckksChebCombineStep d keys) st).1, ctBounded maxLen maxBits ct :=
    fun gs => List.rec (fun _ h => h)
      (fun g _ ih st _ => ih _ (ckksChebCombineStep_ctBounded d maxLen maxBits keys st g hd hk)) gs
  have hget (l : List (List ℕ × List ℕ)) (hl : ∀ ct ∈ l, ctBounded maxLen maxBits ct) :
      ctBounded maxLen maxBits (l.getD 0 (List.replicate d 0, List.replicate d 0)) := by
    cases l with
    | nil => exact ctBounded_zero hd hzB
    | cons c _ => exact hl c List.mem_cons_self
  exact hget _ (hfold _ _ fun _ hct => let ⟨_, _, h⟩ := List.mem_map.mp hct
    h ▸ ckksLinCombRescaleResidues_ctBounded _ _ _ maxLen maxBits _ _ hd
      (keys_qs_getD_le keys _ hk) hzB)

/-- `ckksChebBSGSResidues` is computable in uniform polynomial time with unary `d` and binary
`b`, `s`, `ℓ`, `keys`, `leafCoeffs`, and `ct_x` (`maxBaby` and `maxSteps` are derived from
`leafCoeffs`). -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBSGSResidues {α : Type} {enc : α ↪ List Bool}
    {d b s ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {leafCoeffs : α → List (List ℤ)} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hleaf : ComputableInPolyTime leafCoeffs enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebBSGSResidues (d x) (b x) (s x) (ℓ x) (keys x) (leafCoeffs x) (ct_x x))
      enc encCtResidues := by
  let maxLen (x : α) := d x + (encCtResidues (ct_x x)).length
  let maxBits (x : α) := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct_x x)).length
  have hzero := computableInPolyTime_zeroCt hd
  have hmaxB := (ComputableInPolyTime.length_list encIntBin).comp
    (ComputableInPolyTime.listGetDWithInput hleaf (.const 0) [])
  have hl0 : ComputableInPolyTime (fun x => ℓ x + s x) enc encNat := by realize_ppt
  have hl1 : ComputableInPolyTime (fun x => ℓ x + s x + 1) enc encNat := by realize_ppt
  have htbl := computableInPolyTime_ckksChebBabyTableResidues hd hb hl1 hmaxB hkeys hct
  have ⟨hq1, hq0, hd1, _⟩ := computableInPolyTime_keysLookup hkeys hl1 hl0
  have hgiants := computableInPolyTime_ckksChebGiantChainResidues hd hs hℓ
    ((ComputableInPolyTime.length_list (encList encIntBin)).comp hleaf) hkeys
    (computableInPolyTime_ckksDropLevelResidues hd hq1 hq0 hd1 (.listGetD_dyn htbl hmaxB hzero))
  have hcur0 := ComputableInPolyTime.mapWith (computableInPolyTime_ckksLinCombRescaleResidues
    (hd.comp (.fst _ _)) (hq1.comp (.fst _ _)) (hq0.comp (.fst _ _)) (.snd enc _)
    ((ComputableInPolyTime.listTakeWithInput htbl hmaxB).comp (.fst _ _))) .id' hleaf
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 2 * ((leafCoeffs x).length * (2 * (3 * (maxLen x * (2 * maxBits x + 1)) + 1) + 1))
        + 1 + (encNat (ℓ x + s x)).length) := by
    have ⟨_, _, _, _, _⟩ := (⟨hd.polyBounded_length, hkeys.polyBounded_length,
      hleaf.polyBounded_length, hct.polyBounded_length, hl0.polyBounded_length⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  have hres := ComputableInPolyTime.foldlWith_inv
    (step := fun (par : ℕ × CKKSLeveledKeysResidues) st g => ckksChebCombineStep par.1 par.2 st g)
    (hd.prod hkeys) ((ComputableInPolyTime.listReverse encCtResidues).comp hgiants) (hcur0.prod hl0)
    (computableInPolyTime_ckksChebCombineStep (by polytime) (by polytime) (by polytime)
      (by polytime))
    (fun x st => st.1.length ≤ (leafCoeffs x).length ∧ st.2 ≤ ℓ x + s x ∧
      ∀ ct ∈ st.1, ctBounded (maxLen x) (maxBits x) ct)
    (fun x => ⟨by simp, le_rfl, fun _ hct' => let ⟨_, _, h⟩ := List.mem_map.mp hct'
      h ▸ ckksLinCombRescaleResidues_ctBounded _ _ _ (maxLen x) (maxBits x) _ _ (Nat.le_add_right
        _ _) (keys_qs_getD_le _ _ (Nat.le_add_right _ _)) ((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _))⟩)
    (fun x st g _ hinv =>
      ⟨(ComputableInOWithOutput.pairAdjacent_mem_args st.1).1.trans hinv.1,
       (Nat.sub_le _ _).trans hinv.2.1,
       ckksChebCombineStep_ctBounded (d x) (maxLen x) (maxBits x) (keys x) st g
         (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩)
    hsize (fun _ _ hinv =>
      have := length_encList_le_mul encCtResidues hinv.1 fun _ h => ctBounded_enc_le (hinv.2.2 _ h)
      have := length_encNat_mono hinv.2.1
      by simpa only [encProd_apply, List.length_append, length_delimit] using by omega)
  exact ComputableInPolyTime.listGetD_dyn (.comp (.fst _ _) hres) (.const 0) hzero

/-- Encrypt-evaluate-decrypt uniform polynomial-time wrapper for leveled CKKS operators taking an
input ciphertext at level `idx x` and returning centered integer decryptions at level `ℓ x`. -/
theorem computableInPolyTime_ckksEncDec {α : Type} {enc : α ↪ List Bool}
    {d ℓ idx : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {s_key : α → List ℤ}
    {a : α → List ℕ} {msg e : α → List ℤ}
    {f : α → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin))
    (hf : ∀ ct, ComputableInPolyTime ct enc encCtResidues →
      ComputableInPolyTime (fun x => f x (ct x)) enc encCtResidues) :
    ComputableInPolyTime (fun x =>
      let q_top := (keys x).qs.getD (idx x) 0
      let q_out := (keys x).qs.getD (ℓ x) 0
      let s_top := (s_key x).map fun c => (c % (q_top : ℤ)).toNat
      let s_out := (s_key x).map fun c => (c % (q_out : ℤ)).toNat
      ckksDecryptIntResidues (d x) q_out s_out (f x (ckksEncryptResidues (d x) q_top s_top
        (a x) (msg x) (e x)))) enc (encList encIntBin) := by
  have hqs : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) := by polytime
  have hqt := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hidx
  have hq0 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hℓ
  have hst := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqt.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hskey
  have hs0 := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hq0.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hskey
  exact computableInPolyTime_ckksDecryptIntResidues hd hq0 hs0
    (hf _ (computableInPolyTime_ckksEncryptResidues hd hqt hst ha hm he))

/-- `ckksChebBSGSDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`b`, `s`, `ℓ`, `keys`, `leafCoeffs`, `s_key`, `a`, `m`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBSGSDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d b s ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {leafCoeffs : α → List (List ℤ)} {s_key : α → List ℤ}
    {a : α → List ℕ} {m e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hleaf : ComputableInPolyTime leafCoeffs enc (encList (encList encIntBin)))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime m enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksChebBSGSDecryptResidues (d x) (b x) (s x) (ℓ x) (keys x)
        (leafCoeffs x) (s_key x) (a x) (m x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksChebBSGSResidues hd hb hs hℓ hkeys hleaf hct

/-! ### 4. Concrete Active, Boundary, and Input-Separation Witnesses -/

/-- Concrete degree-2 relinearization key residue fixture at level `k`, shared by downstream
CKKS native witness suites. -/
@[expose] def ckksTestRlk (k : ℕ) : List (List ℕ × List ℕ) :=
  List.ofFn fun j : Fin (2 * k + 3) =>
    ([(2 * k + 3 * j.val + 5) % 2 ^ (5 + 4 * k), (3 * k + 5 * j.val + 7) % 2 ^ (5 + 4 * k)],
     [(5 * k + 7 * j.val + 11) % 2 ^ (5 + 4 * k), (7 * k + 11 * j.val + 13) % 2 ^ (5 + 4 * k)])

/-- Concrete `LeveledParams 1` and relinearization-key existence witness matching `ckksTestRlk`,
with `q j = 2 ^ (5 + 4 * j)`, `Δ j = 16`, `b = 2`, and `ksLen j = 2 * j + 3`. -/
theorem ckksTestParams_exists :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      (∀ j, P.q j = 2 ^ (5 + 4 * j)) ∧ (∀ j, P.Δ j = 16) ∧ P.b = 2 ∧
      (∀ j, P.ksLen j = 2 * j + 3) ∧ (∀ k, kskResidues (rlk k) = ckksTestRlk k) := by
  let P : LeveledParams 1 := {
    q := fun ℓ => 2 ^ (5 + 4 * ℓ)
    q_pos := fun _ => Nat.pow_pos (by decide)
    Δ := fun _ => 16
    Δ_pos := fun _ => by norm_num
    scale_step := fun ℓ => by
      rw [show 5 + 4 * (ℓ + 1) = (5 + 4 * ℓ) + 4 by omega, Nat.cast_pow, Nat.cast_pow,
        pow_add, Nat.cast_ofNat]
      have hpos : (2 : ℝ) ^ (5 + 4 * ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
      rw [pow_add]
      ring
    b := 2
    ksLen := fun ℓ => 2 * ℓ + 3
    q_le_gadget := fun _ => Nat.pow_le_pow_right (by decide) (by omega)
    kskBound := 1
    secretBound := 1
    freshBound := 1
  }
  refine ⟨P, fun k => ⟨fun j =>
      ⟨Negacyclic.ofCoeffs fun i => (((ckksTestRlk k).getD j.val ([], [])).1.getD i.val 0),
       Negacyclic.ofCoeffs fun i => (((ckksTestRlk k).getD j.val ([], [])).2.getD i.val 0)⟩⟩,
    fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun k => ?_⟩
  have hlen : (ckksTestRlk k).length = P.ksLen k := by simp only [ckksTestRlk, P, List.length_ofFn]
  refine List.ext_getElem (by
    rw [show (kskResidues _).length = P.ksLen k from List.length_ofFn]
    exact hlen.symm) fun j hj _ => ?_
  have hj' : j < (ckksTestRlk k).length := by
    have : j < P.ksLen k := by simpa only [kskResidues, List.length_ofFn] using hj
    omega
  have hval (n : ℕ) : (n : ZMod (P.q k)).val = n % 2 ^ (5 + 4 * k) :=
    ZMod.val_natCast (2 ^ (5 + 4 * k)) n
  simp only [kskResidues, List.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  simp only [ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, hval, List.getD_eq_getElem?_getD]
  simp only [ckksTestRlk, List.getElem_ofFn]
  simp

private def witKeys : CKKSLeveledKeysResidues where
  qs := [16, 32, 64, 128]
  deltas := [2, 2, 2, 2]
  b := 2
  ksLens := [2, 3, 4, 5]
  rlks := [
    [([3, 5], [7, 9]), ([11, 13], [1, 3])],
    [([5, 7], [11, 13]), ([17, 19], [23, 29]), ([3, 1], [9, 5])],
    [([13, 17], [19, 23]), ([29, 31], [37, 41]), ([7, 11], [13, 17]), ([5, 9], [3, 1])],
    [([19, 23], [29, 31]), ([37, 41], [43, 47]), ([11, 13], [17, 19]),
     ([7, 5], [3, 1]), ([2, 3], [5, 7])]
  ]

private def witCt : List ℕ × List ℕ := ([12, 5], [27, 3])
private def witCt2 : List ℕ × List ℕ := ([7, 9], [20, 14])
private def witLeaves : List (List ℤ) := [[3, -2], [1, 4]]
private def witLeavesB2 : List (List ℤ) := [[3, -2, 1, 5]]
private def witSKey : List ℤ := [-1, 1]
private def witA : List ℕ := [17, 29]
private def chebWitM : List ℤ := [48, -12]
private def witE : List ℤ := [1, -1]

-- Active evaluations matching `q ℓ = 2 ^ (4 + ℓ), Δ ℓ = 2, b = 2, ksLen ℓ = ℓ + 2`,
-- including `b = 2` baby-step doubling (the `prev.length > 2` branch) and `ckksChebCombineStep`.
private example :
    ckksScalarResidues 2 64 (-5) = ([0, 0], [59, 0]) ∧
    ckksLinCombRescaleResidues 2 64 32 [3, -2] [witCt, witCt2] = ([11, 31], [21, 23]) ∧
    ckksDropLevelResidues 2 64 32 2 witCt = ([12, 5], [27, 3]) ∧
    ckksDropLevelsResidues 2 2 0 witKeys witCt = ([12, 5], [11, 3]) ∧
    ckksChebBabyTableResidues 2 1 2 2 witKeys witCt =
      [([0, 0], [2, 0]), ([12, 5], [27, 3]), ([50, 34], [46, 52])] ∧
    ckksChebBabyTableResidues 2 2 0 4 witKeys witCt =
      [([0, 0], [2, 0]), ([12, 5], [11, 3]), ([4, 8], [14, 4]),
       ([14, 1], [9, 3]), ([4, 2], [12, 6])] ∧
    ckksChebGiantChainResidues 2 1 0 2 witKeys witCt = [witCt] ∧
    ckksChebGiantChainResidues 2 2 0 3 witKeys witCt = [([4, 24], [14, 20]), witCt] ∧
    ckksChebCombineStep 2 witKeys ([witCt, witCt2], 2) ([3, 1], [5, 7]) =
      ([([31, 19], [20, 5])], 1) ∧
    ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt = ([4, 2], [4, 14]) ∧
    ckksChebBSGSResidues 2 2 0 0 witKeys witLeavesB2 witCt = ([6, 12], [15, 10]) ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE = [2, 5] := by
  decide +kernel

-- Isolated boundary witnesses (`d = 0`, `q = 0`, `q' = 0`, `q = 1`, `cs = []`, `cts = []`,
-- `k = 0`, `k > qs.length`, `b = 0`, `maxBaby = 0`, `s = 0`, `maxSteps = 0`, empty `leafCoeffs`).
private example :
    ckksScalarResidues 0 64 5 = ([], []) ∧
    ckksScalarResidues 2 0 5 = ([0, 0], [5, 0]) ∧
    ckksDropLevelResidues 2 0 32 2 witCt = ([0, 0], [0, 0]) ∧
    ckksDropLevelResidues 2 64 0 2 witCt = ([0, 0], [0, 0]) ∧
    ckksDropLevelResidues 2 1 32 2 witCt = ([0, 0], [0, 0]) ∧
    ckksLinCombRescaleResidues 2 0 32 [3] [witCt] = ([0, 0], [0, 0]) ∧
    ckksLinCombRescaleResidues 2 64 32 [] [witCt] = ([0, 0], [0, 0]) ∧
    ckksLinCombRescaleResidues 2 64 32 [3] [] = ([0, 0], [0, 0]) ∧
    ckksDropLevelsResidues 2 0 0 witKeys witCt = witCt ∧
    ckksDropLevelsResidues 2 10 0 witKeys witCt = ckksDropLevelsResidues 2 4 0 witKeys witCt ∧
    ckksChebBabyTableResidues 2 0 2 1 witKeys witCt = [([0, 0], [2, 0]), witCt] ∧
    ckksChebBabyTableResidues 2 1 2 0 witKeys witCt = [([0, 0], [2, 0]), witCt] ∧
    ckksChebGiantChainResidues 2 0 0 2 witKeys witCt = [] ∧
    ckksChebGiantChainResidues 2 2 0 0 witKeys witCt = [] ∧
    ckksChebBSGSResidues 2 0 0 0 witKeys [[3]] witCt = ([0, 0], [3, 0]) ∧
    ckksChebBSGSResidues 2 1 1 0 witKeys [] witCt = ([0, 0], [0, 0]) := by
  decide +kernel

-- Isolated separations: `leafCoeffs`, `rlks`, `s_key`, `a`, `m`, `e`, short `keys` (`top`),
-- `maxBaby < 2 ^ b`, and `maxSteps < s`.
private example :
    ckksChebBSGSResidues 2 1 1 0 witKeys [[3, -2], [1, 5]] witCt ≠
      ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt ∧
    ckksChebBSGSResidues 2 1 1 0
        { witKeys with rlks := witKeys.rlks.set 1 [([1, 2], [3, 4]), ([5, 6], [7, 8]),
          ([9, 10], [11, 12])] } witLeaves witCt ≠
      ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves [1, 1] witA chebWitM witE ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey [18, 29] chebWitM witE ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA [49, -12] witE ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM [2, -1] ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSResidues 2 1 1 0 { witKeys with qs := witKeys.qs.take 2 } witLeaves witCt ≠
      ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt ∧
    ckksChebBabyTableResidues 2 2 0 2 witKeys witCt ≠
      ckksChebBabyTableResidues 2 2 0 4 witKeys witCt ∧
    ckksChebGiantChainResidues 2 2 0 1 witKeys witCt ≠
      ckksChebGiantChainResidues 2 2 0 2 witKeys witCt := by
  decide +kernel

-- Zero-binder semantic chain instantiating `*_eq` and `decode_*_eq_decrypt` on a genuine
-- `LeveledParams 1` (`q ℓ = 2 ^ (4 + ℓ), Δ ℓ = 2, b = 2, ksLen ℓ = ℓ + 2`) with pinned outputs.
private example :
    let P : LeveledParams 1 :=
      ⟨fun ℓ => 2 ^ (4 + ℓ), fun _ => Nat.pow_pos (by decide),
       fun _ => 2, fun _ => by norm_num,
       fun ℓ => by
         have : (2 : ℝ) ^ (4 + (ℓ + 1)) = (2 : ℝ) ^ (4 + ℓ) * 2 := by
           rw [show 4 + (ℓ + 1) = (4 + ℓ) + 1 by omega, pow_succ]
         have hpos : (2 : ℝ) ^ (4 + ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
         rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this]
         field_simp,
       2, fun ℓ => ℓ + 2, fun _ => Nat.pow_le_pow_right (by decide) (by omega), 1, 1, 1⟩
    let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) :=
      ⟨fun j => ⟨Negacyclic.ofCoeffs fun i =>
          (((witKeys.rlks.getD k []).getD j.val ([], [])).1.getD i.val 0 : ZMod (P.q k)),
        Negacyclic.ofCoeffs fun i =>
          (((witKeys.rlks.getD k []).getD j.val ([], [])).2.getD i.val 0 : ZMod (P.q k))⟩⟩
    let c : Fin (2 ^ (1 + 1)) → ℝ := ![1 / 2, 3 / 2, 3 / 2, -1 / 2]
    let s_key : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witSKey.getD i.val 0
    let a : Negacyclic (ZMod (P.q 3)) (2 ^ 1) := Negacyclic.ofCoeffs fun i => witA.getD i.val 0
    let msg : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => chebWitM.getD i.val 0
    let e : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witE.getD i.val 0
    let ct_x := encrypt (castPoly s_key) a msg e
    leveledKeysResidues P rlk 3 = witKeys ∧
    chebBSGSLeafCoeffs P 1 1 0 c = witLeaves ∧
    ctResidues ct_x = ckksEncryptResidues 2 128
      (witSKey.map fun z => (z % (128 : ℤ)).toNat) witA chebWitM witE ∧
    ctResidues (ckksChebBSGS P rlk 1 1 0 c ct_x) = ([5, 1], [12, 9]) ∧
    List.ofFn (centerLiftPoly ((ckksChebBSGS P rlk 1 1 0 c ct_x).phase
      (castPoly (q := P.q 0) s_key))).coeffs = [2, 5] ∧
    decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i =>
        (ckksChebBSGSDecryptResidues 2 1 1 0 (leveledKeysResidues P rlk 3)
          (chebBSGSLeafCoeffs P 1 1 0 c) (List.ofFn s_key.coeffs)
          (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksChebBSGS P rlk 1 1 0 c ct_x) := by
  intro P rlk c s_key a msg e ct_x
  have hkeys : leveledKeysResidues P rlk 3 = witKeys := by
    simp only [leveledKeysResidues, witKeys, kskResidues, ctResidues, polyResidues, P, rlk,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_zero,
      List.getD_cons_succ, ZMod.val_natCast, show round (2 : ℝ) = 2 by norm_num,
      CKKSLeveledKeysResidues.mk.injEq]
    norm_num
  have hleaves : chebBSGSLeafCoeffs P 1 1 0 c = witLeaves := by
    simp only [chebBSGSLeafCoeffs, chebQuot, chebRem, witLeaves, List.ofFn_succ, List.ofFn_zero,
      P, c, Fin.cast_mk]
    norm_num
  have hs' : List.ofFn s_key.coeffs = witSKey := by decide
  have ha' : polyResidues a.coeffs = witA := by
    simp only [polyResidues, a, witA, P, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ, ZMod.val_natCast]
    decide
  have hm' : List.ofFn msg.coeffs = chebWitM := by decide
  have he' : List.ofFn e.coeffs = witE := by decide
  have hsp : polyResidues (castPoly (q := P.q 3) s_key).coeffs =
      witSKey.map fun z => (z % (128 : ℤ)).toNat := by
    simp only [polyResidues, castPoly, s_key, witSKey, P, List.ofFn_succ, List.ofFn_zero,
      List.map_cons, List.map_nil]
    decide
  have hct : ctResidues ct_x = ckksEncryptResidues 2 128
      (witSKey.map fun z => (z % (128 : ℤ)).toNat) witA chebWitM witE := by
    rw [← ckksEncryptResidues_eq (by decide), hsp, ha', hm', he']
    rfl
  have heval : ctResidues (ckksChebBSGS P rlk 1 1 0 c ct_x) = ([5, 1], [12, 9]) := by
    rw [← ckksChebBSGSResidues_eq P rlk (fun _ => le_rfl) c ct_x, hkeys, hleaves, hct]
    decide +kernel
  have hdec : List.ofFn (centerLiftPoly ((ckksChebBSGS P rlk 1 1 0 c ct_x).phase
      (castPoly (q := P.q 0) s_key))).coeffs = [2, 5] := by
    rw [← ckksChebBSGSDecryptResidues_eq P rlk (fun _ => le_rfl) c s_key a msg e, hkeys, hleaves,
      hs', ha', hm', he']
    decide +kernel
  exact ⟨hkeys, hleaves, hct, heval, hdec,
    decode_ckksChebBSGSDecryptResidues_eq_decrypt P rlk (fun _ _ => le_rfl) c s_key a msg e⟩

end Cslib.Crypto.RLWE.CKKS
