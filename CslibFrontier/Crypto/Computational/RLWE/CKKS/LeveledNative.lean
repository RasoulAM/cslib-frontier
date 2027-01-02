/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledOps
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Native Residue Arithmetic for Leveled CKKS Operations

Key-bundle representation, native residue-list realizations, `q ≤ 1` collapse lemmas, exact
semantic equivalences, encoding-length bounds, and uniform `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` certificates for the Chebyshev-independent leveled CKKS
primitives in `CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledOps.lean` (background:
[CheonKimKimSong2017, CheonHanKimKimSong2018]).

## Scope

Depends only on `CKKS.LeveledOps`, `CKKS.Native`, and `Encodings.Structure` (zero Chebyshev
dependency). Exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every
level); `ckksDropLevelsResidues_eq` guards its table bound on `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`.
All `@[fun_prop]` PPT witnesses keep only ring degree `d` in unary (`encUnary`), keeping moduli
`q, q'`, step counts `k`, levels `ℓ`, key bundles `keys`, scalar lists `cs`, and ciphertexts in
binary. `ckksDropLevelsResidues` clamps step count to `min k keys.qs.length`. The four exactness
and four PPT headline theorems are registered in
`CslibFrontierResults.Entries.CKKSLeveledNative`.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSLeveledKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSLeveledKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.leveledKeysResidues`: named `@[ext]` bundle, `enc_structure` encoding,
  and noncomputable representation map for leveled CKKS moduli, rounded scales, gadget parameters,
  and per-level relinearization keys.
* `Cslib.Crypto.RLWE.CKKS.ckksScalarResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelsResidues`: native scalar encryption, linear-combination
  rescaling, and single- or multi-level drops.
* `Cslib.Crypto.RLWE.CKKS.ctLen`, `Cslib.Crypto.RLWE.CKKS.ctZ`: component-length predicate and
  all-zero residue-list ciphertext pair.
* `Cslib.Crypto.RLWE.CKKS.ctBounded`: component length and per-residue bit-length bound for
  residue-list ciphertexts.

## Main results

* `Cslib.Crypto.RLWE.CKKS.leveledKeys_qs_getD`,
  `Cslib.Crypto.RLWE.CKKS.leveledKeys_deltas_getD`,
  `Cslib.Crypto.RLWE.CKKS.leveledKeys_ksLens_getD`,
  `Cslib.Crypto.RLWE.CKKS.leveledKeys_rlks_getD`,
  `Cslib.Crypto.RLWE.CKKS.ctAddResidues_ctZ`, `Cslib.Crypto.RLWE.CKKS.ctSubResidues_ctZ`,
  `Cslib.Crypto.RLWE.CKKS.keys_q1`,
  `Cslib.Crypto.RLWE.CKKS.ctResidues_q1`, `Cslib.Crypto.RLWE.CKKS.phase_q1_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.centerLift_zero_of_q1`,
  `Cslib.Crypto.RLWE.CKKS.ckksScalar_len_q1`, `Cslib.Crypto.RLWE.CKKS.linComb_len_q1`,
  `Cslib.Crypto.RLWE.CKKS.mulRescale_len_q1`: shared lookup and `q ≤ 1` collapse lemmas.
* `Cslib.Crypto.RLWE.CKKS.ckksScalarResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelsResidues_eq`: exact semantic equivalences against
  `CKKS.LeveledOps`.
* `Cslib.Crypto.RLWE.CKKS.ctBounded_enc_le`, `Cslib.Crypto.RLWE.CKKS.ctBounded_zero`,
  `Cslib.Crypto.RLWE.CKKS.ctBounded_input_le`, `Cslib.Crypto.RLWE.CKKS.keys_qs_getD_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksScalarResidues_ctBounded`,
  `Cslib.Crypto.RLWE.CKKS.ctAddSub_ctBounded`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescaleResidues_zero_target`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescaleResidues_ctBounded`,
  `Cslib.Crypto.RLWE.CKKS.ckksMulRescaleResidues_zero_target`,
  `Cslib.Crypto.RLWE.CKKS.ckksMulRescaleResidues_ctBounded`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelsResidues_ctBounded`: reusable encoding-length and
  zero-target bounds.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_keysLookup`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksScalarResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksLinCombRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDropLevelResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDropLevelsResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksMulRescaleAt`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEncDec`: uniform `@[fun_prop]` polynomial-time
  certificates and encrypt-evaluate-decrypt wrapper.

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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Leveled Key Bundle and Native Operations -/

/-- Named residue-list bundle of leveled CKKS moduli, integer-rounded scaling factors, gadget
exponent, gadget lengths, and per-level relinearization keys. -/
@[ext] structure CKKSLeveledKeysResidues where
  /-- Ciphertext moduli `[q 0, ..., q top]`. -/
  qs : List ℕ
  /-- Integer-rounded scaling factors `[round (Δ 0), ..., round (Δ top)]`. -/
  deltas : List ℤ
  /-- Base exponent `b` of the `2 ^ b` key-switching gadget. -/
  b : ℕ
  /-- Gadget digit counts `[ksLen 0, ..., ksLen top]`. -/
  ksLens : List ℕ
  /-- Per-level relinearization keys `[kskResidues (rlk 0), ..., kskResidues (rlk top)]`. -/
  rlks : List (List (List ℕ × List ℕ))
  deriving DecidableEq

/-- Binary encoding of `CKKSLeveledKeysResidues` via `enc_structure`. -/
enc_structure encCKKSLeveledKeysResidues : CKKSLeveledKeysResidues where
  qs : (encList encNat), deltas : (encList encIntBin), b : encNat,
  ksLens : (encList encNat), rlks : (encList encKeySwitchKeyResidues)

/-- Canonical `CKKSLeveledKeysResidues` representation of leveled parameters `P` and
relinearization keys `rlk` up through level `top`. -/
@[expose] noncomputable def leveledKeysResidues {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (top : ℕ) :
    CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin (top + 1) => P.q k.val
  deltas := List.ofFn fun k : Fin (top + 1) => round (P.Δ k.val)
  b := P.b
  ksLens := List.ofFn fun k : Fin (top + 1) => P.ksLen k.val
  rlks := List.ofFn fun k : Fin (top + 1) => kskResidues (rlk k.val)

/-- Native trivial noiseless-mask CKKS scalar encryption matching `CKKS.ckksScalar`. -/
@[expose] def ckksScalarResidues (d q : ℕ) (c : ℤ) : List ℕ × List ℕ :=
  if d = 0 then ([], [])
  else (List.replicate d 0, (c % (q : ℤ)).toNat :: List.replicate (d - 1) 0)

/-- Native real-scalar linear combination and rescaling matching `CKKS.ckksLinCombRescale`,
reusing `ctScalarMulResidues`, `ctAddResidues`, and `ctModSwitchResidues`. -/
@[expose] def ckksLinCombRescaleResidues (d q q' : ℕ) (cs : List ℤ)
    (cts : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  if q = 0 then (List.replicate d 0, List.replicate d 0)
  else
    let acc := (cs.zip cts).foldl (fun acc p =>
      ctAddResidues q acc (ctScalarMulResidues q p.1 p.2))
      (List.replicate d 0, List.replicate d 0)
    ctModSwitchResidues q q' acc

/-- Native single-level drop matching `CKKS.ckksDropLevel`. -/
@[expose] def ckksDropLevelResidues (d q q' : ℕ) (delta : ℤ) (ct : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  ckksLinCombRescaleResidues d q q' [delta] [ct]

/-- Native multi-level drop matching `CKKS.ckksDropLevels`, clamping step count to
`min k keys.qs.length` so `k` remains binary. -/
@[expose] def ckksDropLevelsResidues (d k ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let steps := min k keys.qs.length
  (List.range steps).foldl (fun acc i =>
    let lvl := ℓ + steps - 1 - i
    ckksDropLevelResidues d (keys.qs.getD (lvl + 1) 0) (keys.qs.getD lvl 0)
      (keys.deltas.getD (lvl + 1) 0) acc) ct

/-! ### 2. Lookup, `q ≤ 1` Collapse Lemmas, and Exact Equivalences -/

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).qs` recovers `P.q k`. -/
theorem leveledKeys_qs_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).qs.getD k 0 = P.q k :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).deltas` recovers
`round (P.Δ k)`. -/
theorem leveledKeys_deltas_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).deltas.getD k 0 = round (P.Δ k) :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).ksLens` recovers `P.ksLen k`. -/
theorem leveledKeys_ksLens_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).ksLens.getD k 0 = P.ksLen k :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).rlks` recovers
`kskResidues (rlk k)`. -/
theorem leveledKeys_rlks_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).rlks.getD k [] = kskResidues (rlk k) :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) []

/-- Both components of a residue-list ciphertext have length `d`. -/
abbrev ctLen (d : ℕ) (c : List ℕ × List ℕ) := c.1.length = d ∧ c.2.length = d

/-- All-zero residue-list ciphertext pair of length `d`. -/
abbrev ctZ (d : ℕ) := (List.replicate d 0, List.replicate d 0)

/-- Adding two length-`d` all-zero residue-list ciphertexts yields `ctZ d` for every modulus `q`. -/
theorem ctAddResidues_ctZ (d q : ℕ) : ctAddResidues q (ctZ d) (ctZ d) = ctZ d := by
  simp [ctAddResidues, addResidues, ctZ, List.zip_replicate, List.map_replicate]

/-- Subtracting two length-`d` all-zero residue-list ciphertexts yields `ctZ d` for every modulus
`q`. -/
theorem ctSubResidues_ctZ (d q : ℕ) : ctSubResidues q (ctZ d) (ctZ d) = ctZ d := by
  simp [ctSubResidues, subResidues, ctZ, List.zip_replicate]

/-- When `P.q ℓ = 1`, `leveledKeysResidues` reports modulus `≤ 1` at level `ℓ`, and reports
scale `0` whenever the looked-up modulus is `0` (out of range). -/
theorem keys_q1 {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hq : P.q ℓ = 1) :
    let K := leveledKeysResidues P rlk top
    K.qs.getD ℓ 0 ≤ 1 ∧ (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) := by
  by_cases h : ℓ ≤ top
  · exact ⟨by rw [leveledKeys_qs_getD P rlk h, hq],
      fun h0 => absurd (by rwa [leveledKeys_qs_getD P rlk h, hq] at h0) one_ne_zero⟩
  · simp only [leveledKeysResidues, List.getD_eq_getElem?_getD]
    have hnone : top + 1 ≤ ℓ := Nat.lt_of_not_ge h
    rw [List.getElem?_eq_none (List.length_ofFn.symm ▸ hnone),
      List.getElem?_eq_none (List.length_ofFn.symm ▸ hnone)]
    simp

/-- A ciphertext modulo `P.q ℓ = 1` encodes as the pair of length-`2 ^ m` zero residue lists. -/
theorem ctResidues_q1 {m ℓ : ℕ} (P : LeveledParams m) (hq : P.q ℓ = 1)
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) :
    ctResidues ct = (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := by
  have : Subsingleton (ZMod (P.q ℓ)) := hq ▸ inferInstance
  have hz (p : Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) :
      polyResidues p.coeffs = List.replicate (2 ^ m) 0 := by
    simp [polyResidues, show ∀ i, p.coeffs i = 0 from fun i => Subsingleton.elim _ 0]
  exact Prod.ext (hz ct.mask) (hz ct.body)

/-- The phase of any ciphertext modulo `P.q ℓ = 1` is `0`. -/
theorem phase_q1_eq_zero {m ℓ : ℕ} (P : LeveledParams m) (hq : P.q ℓ = 1)
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) (s : Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) :
    ct.phase s = 0 := by
  have : Subsingleton (ZMod (P.q ℓ)) := hq ▸ inferInstance
  ext i
  exact Subsingleton.elim _ 0

/-- The centered integer coefficient list of any ciphertext phase modulo `P.q ℓ = 1` is all
zeros. -/
theorem centerLift_zero_of_q1 {m ℓ : ℕ} (P : LeveledParams m) (hq : P.q ℓ = 1)
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) (s : Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) :
    List.ofFn (centerLiftPoly (ct.phase s)).coeffs = List.replicate (2 ^ m) 0 := by
  rw [phase_q1_eq_zero P hq]
  simp [centerLiftPoly]

/-- `ckksScalarResidues` preserves component length `d` and collapses to zero when `q ≤ 1` and
`q = 0 → dl = 0`. -/
theorem ckksScalar_len_q1 (d q : ℕ) (dl : ℤ) :
    ((ckksScalarResidues d q dl).1.length = d ∧ (ckksScalarResidues d q dl).2.length = d) ∧
      (q ≤ 1 → (q = 0 → dl = 0) →
        ckksScalarResidues d q dl = (List.replicate d 0, List.replicate d 0)) := by
  refine ⟨by
      cases d with
      | zero => simp [ckksScalarResidues]
      | succ _ => simp [ckksScalarResidues], fun hq hd => ?_⟩
  cases d with
  | zero => simp [ckksScalarResidues]
  | succ d' =>
    cases q with
    | zero => simp [ckksScalarResidues, hd rfl, List.replicate_succ]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [ckksScalarResidues, List.replicate_succ]

private theorem linComb_foldl_len (d q : ℕ) :
    ∀ (ps : List (ℤ × (List ℕ × List ℕ))) a,
      (∀ p ∈ ps, d ≤ p.2.1.length ∧ d ≤ p.2.2.length) → ctLen d a →
      ctLen d (ps.foldl (fun a p => ctAddResidues q a (ctScalarMulResidues q p.1 p.2)) a)
  | [], _, _, ha => ha
  | p :: ps, _, hp, ha => linComb_foldl_len d q ps _ (fun x hx => hp x (.tail _ hx))
      ⟨by simp [ctAddResidues, addResidues, ctScalarMulResidues, ha.1,
            Nat.min_eq_left (hp p List.mem_cons_self).1],
       by simp [ctAddResidues, addResidues, ctScalarMulResidues, ha.2,
            Nat.min_eq_left (hp p List.mem_cons_self).2]⟩

/-- `ckksLinCombRescaleResidues` preserves component length `d` and collapses to zero when `q' ≤ 1`.
-/
theorem linComb_len_q1 (d q q' : ℕ) (cs : List ℤ) (cts : List (List ℕ × List ℕ))
    (hcts : ∀ c ∈ cts, d ≤ c.1.length ∧ d ≤ c.2.length) :
    ((ckksLinCombRescaleResidues d q q' cs cts).1.length = d ∧
      (ckksLinCombRescaleResidues d q q' cs cts).2.length = d) ∧
      (q' ≤ 1 → ckksLinCombRescaleResidues d q q' cs cts =
        (List.replicate d 0, List.replicate d 0)) := by
  by_cases hq : q = 0
  · simp [ckksLinCombRescaleResidues, hq]
  · have hl := linComb_foldl_len d q (cs.zip cts) (ctZ d)
      (fun p hp => hcts p.2 (List.of_mem_zip hp).2) (by simp)
    exact ⟨by simpa [ckksLinCombRescaleResidues, hq, ctModSwitchResidues, ctLen] using hl,
      fun hq' => by
        simp [ckksLinCombRescaleResidues, hq, ctModSwitchResidues,
          Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr hq'), hl.1, hl.2]⟩

/-- `ckksMulRescaleResidues` preserves component length `d` and collapses to zero when `q' ≤ 1`. -/
theorem mulRescale_len_q1 (d q q' b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (c₁ c₂ : List ℕ × List ℕ) :
    ((ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂).1.length = d ∧
      (ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂).2.length = d) ∧
      (q' ≤ 1 → ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂ =
        (List.replicate d 0, List.replicate d 0)) := by
  cases q with
  | zero => simp [ckksMulRescaleResidues_zero_q]
  | succ q'' =>
    have hl : ctLen d (mulRelinResidues d (q'' + 1) b ℓ rlk c₁ c₂) := by
      simp [ctLen, mulRelinResidues, relinResidues, keySwitchResidues, keySwitchWithResidues,
        ctSubResidues, subResidues, padResidues, negacyclicInnerResidues, ctTensorResidues]
    exact ⟨by simpa [ckksMulRescaleResidues, ctModSwitchResidues, ctLen] using hl, fun hq' => by
      simp [ckksMulRescaleResidues, ctModSwitchResidues,
        Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr hq'), hl.1, hl.2]⟩

/-- `ckksScalarResidues` agrees with `ctResidues (CKKS.ckksScalar P ℓ a)` for all `m, ℓ : ℕ`. -/
theorem ckksScalarResidues_eq {m ℓ : ℕ} (P : LeveledParams m) (a : ℝ) :
    ckksScalarResidues (2 ^ m) (P.q ℓ) (round (P.Δ ℓ * a)) =
      ctResidues (ckksScalar P ℓ a) := by
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  have hne : (2 ^ m : ℕ) ≠ 0 := pow_ne_zero m two_ne_zero
  simp only [ckksScalarResidues, hne, ↓reduceIte, ckksScalar, ctResidues]
  refine Prod.ext (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues])
    (List.ext_getElem (by
      have := Nat.two_pow_pos m
      simp only [polyResidues, List.length_cons, List.length_replicate, List.length_ofFn]
      omega) fun i hi _ => ?_)
  simp only [polyResidues, List.getElem_ofFn, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Negacyclic.coeffs_one]
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, ↓reduceIte, mul_one]
    rw [← ZMod.val_intCast, Int.toNat_natCast]
  | succ _ =>
    simp only [List.getElem_cons_succ, List.getElem_replicate, Nat.succ_ne_zero, ↓reduceIte,
      mul_zero, ZMod.val_zero]

/-- `ckksLinCombRescaleResidues` agrees with `ctResidues (CKKS.ckksLinCombRescale P ℓ c cts)`
for all `m, N, ℓ : ℕ` (including `N = 0`). -/
theorem ckksLinCombRescaleResidues_eq {m N ℓ : ℕ} (P : LeveledParams m)
    (c : Fin N → ℝ) (cts : Fin N → Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksLinCombRescaleResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ)
        (List.ofFn fun i => round (P.Δ (ℓ + 1) * c i))
        (List.ofFn fun i => ctResidues (cts i)) =
      ctResidues (ckksLinCombRescale P ℓ c cts) := by
  have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
  have hgen : ∀ (pairs : List (ℤ × Ciphertext (2 ^ m) (P.q (ℓ + 1))))
      (acc : Ciphertext (2 ^ m) (P.q (ℓ + 1))),
      (pairs.map fun p => (p.1, ctResidues p.2)).foldl
        (fun a p => ctAddResidues (P.q (ℓ + 1)) a (ctScalarMulResidues (P.q (ℓ + 1)) p.1 p.2))
        (ctResidues acc) =
      ctResidues (pairs.foldl (fun a p => a + (p.1 : ZMod (P.q (ℓ + 1))) • p.2) acc) := by
    intro pairs
    induction pairs with
    | nil =>
      intro _
      rfl
    | cons _ _ ih =>
      intro _
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ctScalarMulResidues_eq,
        ctAddResidues_eq]
      exact ih _
  have hzip : (List.ofFn fun i : Fin N => round (P.Δ (ℓ + 1) * c i)).zip
      (List.ofFn fun i : Fin N => ctResidues (cts i)) =
      (List.ofFn fun i : Fin N => (round (P.Δ (ℓ + 1) * c i), cts i)).map
        fun p => (p.1, ctResidues p.2) := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    rfl
  have hsum : (List.ofFn fun i : Fin N => (round (P.Δ (ℓ + 1) * c i), cts i)).foldl
      (fun a p => a + (p.1 : ZMod (P.q (ℓ + 1))) • p.2) 0 =
      ⟨∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).mask,
       ∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).body⟩ := by
    rw [List.foldl_ofFn]
    have hrec : ∀ (k : ℕ) (f : Fin k → Ciphertext (2 ^ m) (P.q (ℓ + 1))),
        Fin.foldl k (fun a i => a + f i) 0 = ⟨∑ i, (f i).mask, ∑ i, (f i).body⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Ciphertext.ext (by simp) (by simp)
      | succ k ih =>
        intro f
        rw [Fin.foldl_succ_last, ih]
        exact Ciphertext.ext (by simp [Fin.sum_univ_castSucc]) (by simp [Fin.sum_univ_castSucc])
    exact hrec N fun i => (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • cts i
  have hzero : (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
      ctResidues (0 : Ciphertext (2 ^ m) (P.q (ℓ + 1))) := ctResidues_zero.symm
  rw [ckksLinCombRescaleResidues, ite_eq_right (P.q_pos (ℓ + 1)).ne', hzip, hzero, hgen, hsum,
    ctModSwitchResidues_eq]
  exact Prod.ext
    (congrArg (fun p : Negacyclic (ZMod (P.q ℓ)) (2 ^ m) => polyResidues p.coeffs)
      (by
        ext i
        simp [ckksLinCombRescale, rescale_mask_coeffs, polyModSwitch_coeffs]))
    (congrArg (fun p : Negacyclic (ZMod (P.q ℓ)) (2 ^ m) => polyResidues p.coeffs)
      (by
        ext i
        simp [ckksLinCombRescale, rescale_body_coeffs, polyModSwitch_coeffs]))

/-- `ckksDropLevelResidues` agrees with `ctResidues (CKKS.ckksDropLevel P ℓ ct)` for all
`m, ℓ : ℕ`. -/
theorem ckksDropLevelResidues_eq {m ℓ : ℕ} (P : LeveledParams m)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksDropLevelResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) (round (P.Δ (ℓ + 1))) (ctResidues ct) =
      ctResidues (ckksDropLevel P ℓ ct) := by
  have h := ckksLinCombRescaleResidues_eq P (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ct)
  simpa only [ckksDropLevelResidues, ckksDropLevel, List.ofFn_succ, List.ofFn_zero, mul_one] using h

/-- `ckksDropLevelsResidues` agrees with `ctResidues (CKKS.ckksDropLevels P r ℓ ct)` for all
`m, r, ℓ, top : ℕ` with `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem ckksDropLevelsResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top) (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksDropLevelsResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top) (ctResidues ct) =
      ctResidues (ckksDropLevels P r ℓ ct) := by
  cases r with
  | zero => simp [ckksDropLevelsResidues, ckksDropLevels]
  | succ r' =>
    by_cases hq : P.q ℓ = 1
    · rw [ckksDropLevelsResidues, ctResidues_q1 P hq]
      generalize hst : min (r' + 1) (leveledKeysResidues P rlk top).qs.length = st
      cases st with
      | zero => simp [leveledKeysResidues] at hst
      | succ k =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen : ∀ n acc, ctLen (2 ^ m) acc → ctLen (2 ^ m)
            ((List.range n).foldl (fun a i => ckksDropLevelResidues (2 ^ m)
              ((leveledKeysResidues P rlk top).qs.getD (ℓ + (k + 1) - 1 - i + 1) 0)
              ((leveledKeysResidues P rlk top).qs.getD (ℓ + (k + 1) - 1 - i) 0)
              ((leveledKeysResidues P rlk top).deltas.getD
                (ℓ + (k + 1) - 1 - i + 1) 0) a) acc) := by
          intro n
          induction n with
          | zero => exact fun _ ha => ha
          | succ n ih =>
            intro acc ha
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact (linComb_len_q1 _ _ _ _ _ (by
              simpa using And.intro (ih acc ha).1.ge (ih acc ha).2.ge)).1
        rw [show ℓ + (k + 1) - 1 - k = ℓ by omega]
        have hk' := hlen k (ctResidues ct) (by simp [ctLen, ctResidues, polyResidues])
        exact (linComb_len_q1 _ _ _ _ _ (by
          simpa using And.intro hk'.1.ge hk'.2.ge)).2 (keys_q1 (top := top) P rlk hq).1
    · have htop' := htop (Nat.succ_ne_zero r') hq
      have hmin (k : ℕ) (hk : ℓ + k ≤ top) :
          min k (leveledKeysResidues P rlk top).qs.length = k := by
        simp only [leveledKeysResidues, List.length_ofFn]
        omega
      rw [ckksDropLevelsResidues, hmin (r' + 1) htop']
      dsimp only
      have hrange : List.range (r' + 1) = 0 :: (List.range r').map (· + 1) :=
        List.ext_getElem (by simp) fun i _ _ => by
          cases i with
          | zero => simp
          | succ _ => simp
      rw [hrange, List.foldl_cons, List.foldl_map, show ℓ + (r' + 1) - 1 - 0 = ℓ + r' by omega,
        leveledKeys_qs_getD P rlk (by omega : ℓ + r' + 1 ≤ top),
        leveledKeys_qs_getD P rlk (by omega : ℓ + r' ≤ top),
        leveledKeys_deltas_getD P rlk (by omega : ℓ + r' + 1 ≤ top),
        ckksDropLevelResidues_eq,
        List.foldl_ext _ _ _ fun acc i _ => by
          rw [show ℓ + (r' + 1) - 1 - (i + 1) = ℓ + r' - 1 - i by omega]]
      have hih := ckksDropLevelsResidues_eq (r := r') P rlk
        (fun _ _ => show ℓ + r' ≤ top by omega) (ckksDropLevel P (ℓ + r') ct)
      rw [ckksDropLevelsResidues, hmin r' (by omega)] at hih
      rw [ckksDropLevels]
      exact hih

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

/-- The all-zero residue-list ciphertext of length `d` obeys `ctBounded maxLen maxBits` whenever
`d ≤ maxLen` and `(encNat 0).length ≤ maxBits`. -/
theorem ctBounded_zero {d maxLen maxBits : ℕ} (hd : d ≤ maxLen)
    (hz : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (List.replicate d 0, List.replicate d 0) :=
  ⟨by simp [hd], by simp [hd], fun _ h => (List.eq_of_mem_replicate h).symm ▸ hz,
   fun _ h => (List.eq_of_mem_replicate h).symm ▸ hz⟩

private theorem keys_enc_le (keys : CKKSLeveledKeysResidues) :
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

/-- Any looked-up modulus `keys.qs.getD k 0` has encoded length at most `maxBits` whenever
`(encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits`. -/
theorem keys_qs_getD_le {maxBits : ℕ} (keys : CKKSLeveledKeysResidues) (k : ℕ)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (encNat (keys.qs.getD k 0)).length ≤ maxBits :=
  encElem_getD_le encNat 0 ((keys_enc_le keys).1.trans (by omega)) (by omega)

/-- `ckksScalarResidues` instantiated from `keys` at level `k` obeys `ctBounded maxLen maxBits`. -/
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

/-- For nonzero `q`, `ctAddResidues q` and `ctSubResidues q` obey `ctBounded maxLen maxBits` when
the first operand has lengths at most `maxLen` and `(encNat q).length ≤ maxBits`. -/
theorem ctAddSub_ctBounded (q maxLen maxBits : ℕ) (hq : q ≠ 0)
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

/-- `ckksLinCombRescaleResidues` with target modulus `0` yields bounded all-zero components. -/
theorem ckksLinCombRescaleResidues_zero_target (d q maxLen : ℕ) (cs : List ℤ)
    (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen) :
    let out := ckksLinCombRescaleResidues d q 0 cs cts
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  by_cases hq : q = 0
  · simp [ckksLinCombRescaleResidues, hq, hd]
  · simp only [ckksLinCombRescaleResidues, hq, ↓reduceIte]
    exact ctModSwitchResidues_zero_target q maxLen _
      (linComb_foldl_length_le q maxLen _ _ ⟨by simpa using hd, by simpa using hd⟩)

/-- `ckksLinCombRescaleResidues` obeys `ctBounded maxLen maxBits` whenever `d ≤ maxLen`,
`(encNat q').length ≤ maxBits`, and `(encNat 0).length ≤ maxBits`. -/
theorem ckksLinCombRescaleResidues_ctBounded (d q q' maxLen maxBits : ℕ)
    (cs : List ℤ) (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen)
    (hq'B : (encNat q').length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksLinCombRescaleResidues d q q' cs cts) := by
  by_cases hq : q = 0
  · subst hq
    simpa [ckksLinCombRescaleResidues] using ctBounded_zero hd hzB
  · simp only [ckksLinCombRescaleResidues, hq, ↓reduceIte]
    exact ctModSwitchResidues_ctBounded q q' maxLen maxBits hq'B hzB _
      (linComb_foldl_length_le q maxLen _ _ ⟨by simpa using hd, by simpa using hd⟩)

/-- `ckksMulRescaleResidues` with target modulus `0` yields bounded all-zero components. -/
theorem ckksMulRescaleResidues_zero_target (d q b ℓ maxLen : ℕ)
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

/-- `ckksMulRescaleResidues` obeys `ctBounded maxLen maxBits` whenever `d ≤ maxLen`,
`(encNat q').length ≤ maxBits`, and `(encNat 0).length ≤ maxBits`. -/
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

/-- Uniform polynomial-time lookups of moduli, scales, gadget base/length, and relinearization key
at binary level indices `hi` and `lo` in `CKKSLeveledKeysResidues`. -/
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
  have hd0 : ComputableInPolyTime (fun x => decide (d x = 0)) enc encBool := by realize_ppt
  have hcmod : ComputableInPolyTime (fun x => (c x % (q x : ℤ)).toNat) enc encNat :=
    ComputableInPolyTime.intBin_emodNat' hc hq
  have hrep1 : ComputableInPolyTime (fun x => List.replicate (d x) 0) enc (encList encNat) := by
    realize_ppt
  have hrep2 : ComputableInPolyTime (fun x => List.replicate (d x - 1) 0) enc (encList encNat) := by
    realize_ppt
  simpa only [ckksScalarResidues, decide_eq_true_eq] using
    ComputableInPolyTime.ite' hd0
      (ComputableInPolyTime.const (encOut := encCtResidues) ([], []))
      (hrep1.prod (hcmod.cons' hrep2))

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
  have hinit : ComputableInPolyTime (fun x => ctZ (d x)) enc encCtResidues := by realize_ppt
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

/-- `ckksDropLevelsResidues` preserves `ctBounded` whenever `d ≤ maxLen` and `keys` fits within
`maxBits`. -/
theorem ckksDropLevelsResidues_ctBounded (d maxLen maxBits : ℕ)
    (keys : CKKSLeveledKeysResidues) (k ℓ : ℕ) (ct : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits)
    (hct : ctBounded maxLen maxBits ct) :
    ctBounded maxLen maxBits (ckksDropLevelsResidues d k ℓ keys ct) :=
  Nat.rec (motive := fun n => ctBounded maxLen maxBits ((List.range n).foldl (fun acc i =>
      ckksDropLevelResidues d (keys.qs.getD (ℓ + min k keys.qs.length - 1 - i + 1) 0)
        (keys.qs.getD (ℓ + min k keys.qs.length - 1 - i) 0)
        (keys.deltas.getD (ℓ + min k keys.qs.length - 1 - i + 1) 0) acc) ct)) hct
    (fun _ _ => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ckksLinCombRescaleResidues_ctBounded d _ _ maxLen maxBits _ _ hd
        (keys_qs_getD_le keys _ hk) ((Nat.le_add_right _ _).trans hk))
    (min k keys.qs.length)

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
  have hqsLen : ComputableInPolyTime (fun x => (keys x).qs.length) enc encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (by polytime : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat))
  have hsteps : ComputableInPolyTime (fun x => min (k x) (keys x).qs.length) enc encUnary :=
    (show (fun x => min (k x) (keys x).qs.length) = fun x => min (keys x).qs.length (k x) from
      funext fun _ => Nat.min_comm _ _) ▸ ComputableInPolyTime.binary_min_unary' hqsLen hk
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

/-- Adjacent-level `ckksMulRescaleResidues` lookup at `(ℓ + 1, ℓ)` is computable in uniform
polynomial time with unary `d` and binary `ℓ`, `keys`, `c₁`, and `c₂`. -/
@[fun_prop]
theorem computableInPolyTime_ckksMulRescaleAt {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {c₁ c₂ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hc₁ : ComputableInPolyTime c₁ enc encCtResidues)
    (hc₂ : ComputableInPolyTime c₂ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksMulRescaleResidues (d x) ((keys x).qs.getD (ℓ x + 1) 0)
        ((keys x).qs.getD (ℓ x) 0) (keys x).b ((keys x).ksLens.getD (ℓ x + 1) 0)
        ((keys x).rlks.getD (ℓ x + 1) []) (c₁ x) (c₂ x))
      enc encCtResidues := by
  have ⟨hq1, hq0, _, _, hb_k, hks, hrlk⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hℓ
  exact computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 hb_k hks hrlk hc₁ hc₂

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

end Cslib.Crypto.RLWE.CKKS
