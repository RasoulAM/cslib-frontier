/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for InspiRING 2-KSK Ring Packing

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the two-key-
switching-key InspiRING LWE-to-RLWE ring-packing pipeline in
`CslibFrontier/Crypto/Computational/RLWE/InspiRING/Pack.lean`:

1. **Key encoding and residue projection** (`encKeyBundleResidues`, `keyBundleResidues`): reuses
   `encKeySwitchKeyResidues` and `kskResidues` for the pair `(ksk5, kskNeg)`.
2. **Negacyclic reversal** (`negacyclicRevResidues`): maps `a` to `[a[0] % q, (q - a[d - 1] % q)
   % q, ...]`, agreeing with `negacyclicRev` whenever `1 < d → 0 < q`.
3. **Horner `⟨5⟩`-chain and 2-KSK Galois trace chain** (`fiveChainStepsResidues`,
   `traceChain2KSKResidues`): reuses `ctAddResidues` and `automorphKeySwitchResidues`, failing
   closed to `([], [])` at `q = 0` when `steps ≠ 0` (or always in `traceChain2KSKResidues`).
4. **Offline CRS preprocessing and online ring packing** (`preprocessPackResidues`,
   `packResidues`): reuses `Turing.MultiTapeTM.BinaryGcd.modInv`, `scaleResidues`,
   `ctMulConstResidues`, `padResidues`, and `addResidues`.

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses for `negacyclicRev`, `fiveChainSteps`, `traceChain2KSK`, `preprocessPack`, and `pack`.
`fiveChainStepsResidues` encodes both ring degree `d` and iteration count `steps` in unary
(`encUnary`), while `negacyclicRevResidues`, `traceChain2KSKResidues`, `preprocessPackResidues`,
and `packResidues` encode only `d` in unary and keep `q`, `b`, `ℓ`, keys, and coefficient vectors
in binary (`encNat`). Noise sampling, fixed-query pseudorandomness, and full PIR protocols belong
to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.InspiRING.encKeyBundleResidues`: pair-framed binary residue encoding for
  `(ksk5, kskNeg)`.
* `Cslib.Crypto.RLWE.InspiRING.keyBundleResidues`: canonical residue projection of `KeyBundle`.
* `Cslib.Crypto.RLWE.InspiRING.negacyclicRevResidues`: native negacyclic coefficient reversal.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainStepsResidues`: native Horner `⟨5⟩`-automorphism
  accumulation chain.
* `Cslib.Crypto.RLWE.InspiRING.traceChain2KSKResidues`: native two-KSK Galois trace chain.
* `Cslib.Crypto.RLWE.InspiRING.preprocessPackResidues`: native offline mask-only CRS
  preprocessing.
* `Cslib.Crypto.RLWE.InspiRING.packResidues`: native single-addition online ring packing.

## Main results

* `Cslib.Crypto.RLWE.InspiRING.negacyclicRevResidues_eq`: agreement with `negacyclicRev` whenever
  `1 < d → 0 < q`.
* `Cslib.Crypto.RLWE.InspiRING.fiveChainStepsResidues_eq`: agreement with `fiveChainSteps`
  whenever `d ≠ 0 → steps ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.InspiRING.traceChain2KSKResidues_eq`: agreement with `traceChain2KSK`
  whenever `0 < q`.
* `Cslib.Crypto.RLWE.InspiRING.preprocessPackResidues_eq`: agreement with `preprocessPack`
  whenever `0 < q` and `m ≠ 0 → Odd q`.
* `Cslib.Crypto.RLWE.InspiRING.packResidues_eq`: agreement with `pack` whenever `d ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.InspiRING.computableInPolyTime_negacyclicRevResidues`,
  `Cslib.Crypto.RLWE.InspiRING.computableInPolyTime_fiveChainStepsResidues`,
  `Cslib.Crypto.RLWE.InspiRING.computableInPolyTime_traceChain2KSKResidues`,
  `Cslib.Crypto.RLWE.InspiRING.computableInPolyTime_preprocessPackResidues`,
  `Cslib.Crypto.RLWE.InspiRING.computableInPolyTime_packResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], 2026 IEEE Symposium on Security and
  Privacy (SP), pp. 1463–1482, IEEE, 2026.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], Applied Cryptography and Network Security (ACNS 2021),
  Lecture Notes in Computer Science, vol. 12726, pp. 460–479, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.InspiRING

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Key Encoding and Native InspiRING Operations -/

/-- Pair-framed binary residue encoding of a two-KSK InspiRING bundle `(ksk5, kskNeg)`, reusing
`encKeySwitchKeyResidues`. -/
abbrev encKeyBundleResidues :
    (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ↪ List Bool :=
  encProd encKeySwitchKeyResidues encKeySwitchKeyResidues

/-- Canonical residue projection `(kskResidues kb.ksk5, kskResidues kb.kskNeg)` of a `KeyBundle`. -/
@[expose] def keyBundleResidues {d q ℓ : ℕ} (kb : KeyBundle d q ℓ) :
    List (List ℕ × List ℕ) × List (List ℕ × List ℕ) :=
  (kskResidues kb.ksk5, kskResidues kb.kskNeg)

/-- Native negacyclic reversal of a degree-`d` coefficient residue list modulo `q`: sends index
`0` to `a.getD 0 0 % q` and index `j ≥ 1` to `(q - a.getD (d - j) 0 % q) % q`. -/
@[expose] def negacyclicRevResidues (d q : ℕ) (a : List ℕ) : List ℕ :=
  (List.range d).map fun j =>
    if j = 0 then a.getD 0 0 % q else (q - a.getD (d - j) 0 % q) % q

/-- Native Horner `⟨5⟩`-automorphism accumulation chain of depth `steps`. Returns `ct` when
`steps = 0`, and fails closed to `([], [])` when `steps ≠ 0` and `q = 0`. -/
@[expose] def fiveChainStepsResidues (d q b ℓ steps : ℕ) (ksk5 : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if steps = 0 then ct
  else if q = 0 then ([], [])
  else (List.range steps).foldl
    (fun acc _ => ctAddResidues q ct (automorphKeySwitchResidues d q b ℓ 5 ksk5 acc)) ct

/-- Native two-KSK Galois trace chain over degree-`d` residue lists. Fails closed to `([], [])`
when `q = 0`. -/
@[expose] def traceChain2KSKResidues (d q b ℓ : ℕ)
    (kb : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let sum5 := fiveChainStepsResidues d q b ℓ (d / 2 - 1) kb.1 ct
    ctAddResidues q sum5 (automorphKeySwitchResidues d q b ℓ (2 * d - 1) kb.2 sum5)

/-- Native offline CRS preprocessing for InspiRING ring packing, using `BinaryGcd.modInv d q`,
`negacyclicRevResidues`, `scaleResidues`, `traceChain2KSKResidues`, and `ctMulConstResidues`.
Fails closed to `([], [])` when `q = 0`. -/
@[expose] def preprocessPackResidues (d q b ℓ : ℕ) (a : List (List ℕ))
    (kb : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let invD := BinaryGcd.modInv d q
    let zero := List.replicate d 0
    let slots := (List.range d).map fun i =>
      let rev := negacyclicRevResidues d q (a.getD i [])
      let scaled := scaleResidues q invD rev
      let tr := traceChain2KSKResidues d q b ℓ kb (scaled, zero)
      let mon := (List.range d).map fun j => if j = i then 1 % q else 0
      ctMulConstResidues d q mon tr
    ((List.range d).map fun r => (slots.map fun s => s.1.getD r 0).sum % q,
     (List.range d).map fun r => (slots.map fun s => s.2.getD r 0).sum % q)

/-- Native single-addition online InspiRING packing combining preprocessed `pre` with online LWE
body residues `bVec`. -/
@[expose] def packResidues (d q : ℕ) (pre : List ℕ × List ℕ) (bVec : List ℕ) : List ℕ × List ℕ :=
  (padResidues d q pre.1, addResidues q (padResidues d q bVec) (padResidues d q pre.2))

/-! ### 2. Exact Semantic Equivalences -/

/-- `negacyclicRevResidues` agrees with `negacyclicRev` whenever `1 < d → 0 < q` (including
`d ≤ 1, q = 0`). -/
theorem negacyclicRevResidues_eq {d q : ℕ} (hq : 1 < d → 0 < q) (a : Fin d → ZMod q) :
    negacyclicRevResidues d q (polyResidues a) = polyResidues (negacyclicRev a).coeffs := by
  apply List.ext_getElem (by simp [negacyclicRevResidues, polyResidues]) fun j hj _ => ?_
  have hjd : j < d := by simpa [negacyclicRevResidues] using hj
  simp only [negacyclicRevResidues, polyResidues, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, coeffs_negacyclicRev]
  by_cases h0 : j = 0
  · subst h0
    simp only [↓reduceIte, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjd,
      Option.getD_some]
    cases q with
    | zero => exact Nat.mod_zero _
    | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  · have hqpos : 0 < q := hq (by omega)
    have : NeZero q := ⟨hqpos.ne'⟩
    have hsub : d - j < d := by omega
    simp only [h0, ↓reduceIte, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hsub,
      Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.neg_val']

/-- `fiveChainStepsResidues` agrees with `fiveChainSteps` whenever `d ≠ 0 → steps ≠ 0 → 0 < q`. -/
theorem fiveChainStepsResidues_eq {d q ℓ : ℕ} (b : ℕ) (ksk5 : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) (steps : ℕ) (hq : d ≠ 0 → steps ≠ 0 → 0 < q) :
    fiveChainStepsResidues d q b ℓ steps (kskResidues ksk5) (ctResidues ct) =
      ctResidues (fiveChainSteps b ℓ ksk5 ct steps) := by
  by_cases hs : steps = 0
  · subst hs
    simp [fiveChainStepsResidues, fiveChainSteps]
  by_cases hd : d = 0
  · subst hd
    have hfix : ∀ l : List ℕ, l.foldl
        (fun acc _ => ctAddResidues q ([], [])
          (automorphKeySwitchResidues 0 q b ℓ 5 (kskResidues ksk5) acc)) ([], []) = ([], []) := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih =>
        rw [List.foldl_cons, show ctAddResidues q ([], []) _ = ([], []) from
          by simp [ctAddResidues, addResidues], ih]
    by_cases hq0 : q = 0 <;> simp [fiveChainStepsResidues, hs, hq0, hfix, ctResidues, polyResidues]
  have : NeZero q := ⟨(hq hd hs).ne'⟩
  rw [fiveChainStepsResidues, ite_eq_right hs, ite_eq_right (NeZero.ne q)]
  have hiter (k : ℕ) :
      (List.range (k + 1)).foldl
        (fun acc _ => ctAddResidues q (ctResidues ct)
          (automorphKeySwitchResidues d q b ℓ 5 (kskResidues ksk5) acc)) (ctResidues ct) =
      ctResidues (fiveChainSteps b ℓ ksk5 ct (k + 1)) := by
    induction k with
    | zero =>
      simp [fiveChainSteps, automorphKeySwitchResidues_eq b 5 odd_five, ctAddResidues_eq]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        automorphKeySwitchResidues_eq b 5 odd_five, ctAddResidues_eq]
      rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  exact hiter k

/-- `traceChain2KSKResidues` agrees with `traceChain2KSK` whenever `0 < q`. -/
theorem traceChain2KSKResidues_eq {m q ℓ : ℕ} (hq : 0 < q) (b : ℕ)
    (kb : KeyBundle (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    traceChain2KSKResidues (2 ^ m) q b ℓ (keyBundleResidues kb) (ctResidues ct) =
      ctResidues (traceChain2KSK b kb ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  simp only [traceChain2KSKResidues, hq.ne', ↓reduceIte, keyBundleResidues, traceChain2KSK,
    fiveChainStepsResidues_eq b kb.ksk5 ct (2 ^ m / 2 - 1) (fun _ _ => hq),
    automorphKeySwitchResidues_eq b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m),
    ctAddResidues_eq]

/-- `preprocessPackResidues` agrees with `preprocessPack` whenever `0 < q` and
`m ≠ 0 → Odd q` (including `m = 0` at even `q` and `q = 1` at any `m`). -/
theorem preprocessPackResidues_eq {m q ℓ : ℕ} (hq : 0 < q) (hodd : m ≠ 0 → Odd q) (b : ℕ)
    (a : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) (kb : KeyBundle (2 ^ m) q ℓ) :
    preprocessPackResidues (2 ^ m) q b ℓ (polyVecResidues a) (keyBundleResidues kb) =
      ctResidues (preprocessPack b a kb) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hcop : Nat.Coprime (2 ^ m) q := by
    by_cases hm : m = 0
    · simp [hm]
    exact (Nat.coprime_two_left.mpr (hodd hm)).pow_left m
  have hinv : BinaryGcd.modInv (2 ^ m) q = ((2 ^ m : ZMod q)⁻¹).val := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using BinaryGcd.modInv_eq_zmod_inv_val hq hcop
  have hmon (i : Fin (2 ^ m)) :
      ((List.range (2 ^ m)).map fun j => if j = i.val then 1 % q else 0) =
        polyResidues (negacyclicMonomial (R := ZMod q) (d := 2 ^ m) i.val).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun j _ _ => by
      simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
        coeffs_negacyclicMonomial, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt, pow_zero]
      by_cases hji : j = i.val
      · rw [ite_eq_left hji, ite_eq_left (by omega : i.val = j), ← ZMod.val_natCast, Nat.cast_one]
      · rw [ite_eq_right hji, ite_eq_right (by omega : i.val ≠ j), ZMod.val_zero]
  let slot (i : Fin (2 ^ m)) : Ciphertext (2 ^ m) q :=
    (traceChain2KSK b kb ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a i), 0⟩).mulConst
      (negacyclicMonomial i.val)
  have hsum (f : Fin (2 ^ m) → Fin (2 ^ m) → ZMod q) :
      ((List.range (2 ^ m)).map fun r =>
        ((List.ofFn fun i => polyResidues (f i)).map fun p => p.getD r 0).sum % q) =
      polyResidues (∑ i : Fin (2 ^ m), f i) :=
    List.ext_getElem (by simp [polyResidues]) fun r hr _ => by
      have hrd : r < 2 ^ m := by simpa using hr
      simp only [List.getElem_map, List.getElem_range, List.map_ofFn, Function.comp_def,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, polyResidues, hrd, ↓reduceDIte,
        Option.getD_some, List.sum_ofFn, List.getElem_ofFn, ← ZMod.val_natCast, Nat.cast_sum,
        Finset.sum_apply, ZMod.natCast_zmod_val]
  rw [preprocessPackResidues, ite_eq_right hq.ne']
  dsimp only
  have hslots :
      ((List.range (2 ^ m)).map fun i =>
        ctMulConstResidues (2 ^ m) q ((List.range (2 ^ m)).map fun j => if j = i then 1 % q else 0)
          (traceChain2KSKResidues (2 ^ m) q b ℓ (keyBundleResidues kb)
            (scaleResidues q (BinaryGcd.modInv (2 ^ m) q)
              (negacyclicRevResidues (2 ^ m) q ((polyVecResidues a).getD i [])),
              List.replicate (2 ^ m) 0))) =
      List.ofFn fun i : Fin (2 ^ m) => ctResidues (slot i) :=
    List.ext_getElem (by simp) fun i hi _ => by
      have hid : i < 2 ^ m := by simpa using hi
      have hget : (polyVecResidues a).getD i [] = polyResidues (a ⟨i, hid⟩) := by
        simp [polyVecResidues, List.getD_eq_getElem?_getD, hid]
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, slot]
      rw [hget, negacyclicRevResidues_eq (fun _ => hq), hinv, scaleResidues_polyResidues,
        ZMod.natCast_zmod_val, ← Negacyclic.coeffs_smul, ← polyResidues_zero (d := 2 ^ m) (q := q),
        ← Negacyclic.coeffs_zero, show (polyResidues ((2 ^ m : ZMod q)⁻¹ •
          negacyclicRev (a ⟨i, hid⟩)).coeffs, polyResidues (0 : Negacyclic (ZMod q) (2 ^ m)).coeffs)
          = ctResidues ⟨(2 ^ m : ZMod q)⁻¹ • negacyclicRev (a ⟨i, hid⟩), 0⟩ from rfl,
        traceChain2KSKResidues_eq hq, hmon ⟨i, hid⟩, ctMulConstResidues_eq]
  rw [hslots]
  exact Prod.ext
    (by simpa only [List.map_ofFn, Function.comp_def, ctResidues, preprocessPack, slot,
      Negacyclic.coeffs_sum, Finset.sum_apply] using hsum (fun i => (slot i).mask.coeffs))
    (by simpa only [List.map_ofFn, Function.comp_def, ctResidues, preprocessPack, slot,
      Negacyclic.coeffs_sum, Finset.sum_apply] using hsum (fun i => (slot i).body.coeffs))

/-- `packResidues` agrees with `pack` whenever `d ≠ 0 → 0 < q` (including `d = 0, q = 0`). -/
theorem packResidues_eq {d q : ℕ} (hq : d ≠ 0 → 0 < q) (pre : Ciphertext d q)
    (bVec : Fin d → ZMod q) :
    packResidues d q (ctResidues pre) (polyResidues bVec) = ctResidues (pack pre bVec) := by
  by_cases hd : d = 0
  · subst hd
    simp [packResidues, padResidues, addResidues, ctResidues, polyResidues]
  have : NeZero q := ⟨(hq hd).ne'⟩
  simp only [packResidues, ctResidues, padResidues_polyResidues, addResidues_polyResidues, pack,
    Negacyclic.coeffs_add]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `negacyclicRevResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicRevResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicRevResidues (d x) (q x) (a x))
      enc (encList encNat) := by
  unfold negacyclicRevResidues
  realize_ppt

/-- `fiveChainStepsResidues` is computable in polynomial time with unary `d`, unary `steps`, and
binary `q`, `b`, `ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_fiveChainStepsResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ steps : α → ℕ} {ksk5 : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hsteps : ComputableInPolyTime steps enc encUnary)
    (hksk5 : ComputableInPolyTime ksk5 enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => fiveChainStepsResidues (d x) (q x) (b x) (ℓ x) (steps x) (ksk5 x) (ct x))
      enc encCtResidues := by
  have hdB := by simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  have hctB := hct.polyBounded_length
  let par (x : α) := (((d x, q x), (b x, ℓ x)), (ksk5 x, ct x))
  let step (p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List ℕ × List ℕ) × (List ℕ × List ℕ)))
      (acc : List ℕ × List ℕ) (_ : ℕ) :=
    if p.1.1.2 = 0 then ([], [])
    else ctAddResidues p.1.1.2 p.2.2
      (automorphKeySwitchResidues p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 5 p.2.1 acc)
  let inv (x : α) (acc : List ℕ × List ℕ) := acc = ct x ∨
    (acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧ (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x))
  refine (ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
      (encProd encKeySwitchKeyResidues encCtResidues))
    (encA := encUnary) (encL := encList encUnary) (encB := encCtResidues)
    (par := par) (list := fun x => List.range (steps x)) (step := step)
    (by realize_ppt) (by realize_ppt) hct
    (by
      dsimp only [step]
      realize_ppt) inv
    (fun _ => Or.inl rfl)
    (fun x acc _ _ _ => by
      by_cases hqx : q x = 0
      · exact Or.inr (by simp [step, par, hqx])
      · refine Or.inr ?_
        have hadd (l₁ l₂ : List ℕ) (hl : l₂.length ≤ d x) :
            (addResidues (q x) l₁ l₂).length ≤ d x ∧ ∀ r ∈ addResidues (q x) l₁ l₂, r < q x :=
          ⟨by simpa [addResidues] using (Nat.min_le_right l₁.length l₂.length).trans hl, fun _ hr =>
            let ⟨_, _, e⟩ := List.mem_map.mp hr
            e ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hqx)⟩
        let r := automorphKeySwitchResidues (d x) (q x) (b x) (ℓ x) 5 (ksk5 x) acc
        have h1 := hadd (ct x).1 r.1 (by simp [r, automorphKeySwitchResidues, keySwitchResidues,
          keySwitchWithResidues, subResidues, negacyclicInnerResidues])
        have h2 := hadd (ct x).2 r.2 (by simp [r, automorphKeySwitchResidues, keySwitchResidues,
          keySwitchWithResidues, subResidues, negacyclicInnerResidues])
        simpa only [step, par, hqx, ↓reduceIte, ctAddResidues] using ⟨h1.1, h2.1, h1.2, h2.2⟩)
    (size := fun x =>
      (encCtResidues (ct x)).length + (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1))
    (by growth_poly) (fun x acc hinv => by
      rcases hinv with rfl | hbnd
      · omega
      · have h1 := length_encList_le_mul encNat hbnd.1 fun _ hr =>
          length_encNat_mono (hbnd.2.2.1 _ hr).le
        have h2 := length_encList_le_mul encNat hbnd.2.1 fun _ hr =>
          length_encNat_mono (hbnd.2.2.2 _ hr).le
        have hprod : (encCtResidues acc).length ≤
            2 * (encList encNat acc.1).length + 1 + (encList encNat acc.2).length := by
          dsimp only [encCtResidues]
          enc_len
        omega)).of_enc_eq fun x => congrArg encCtResidues ?_
  by_cases hs : steps x = 0
  · simp [fiveChainStepsResidues, hs]
  by_cases hqx : q x = 0
  · rw [fiveChainStepsResidues, ite_eq_right hs, ite_eq_left hqx,
      show steps x = (steps x - 1) + 1 by omega, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    simp [step, par, hqx]
  · simp only [fiveChainStepsResidues, step, par, hs, hqx, ↓reduceIte]

/-- `traceChain2KSKResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_traceChain2KSKResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {kb : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkb : ComputableInPolyTime kb enc encKeyBundleResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => traceChain2KSKResidues (d x) (q x) (b x) (ℓ x) (kb x) (ct x))
      enc encCtResidues := by
  have hsteps : ComputableInPolyTime (fun x => d x / 2 - 1) enc encUnary := by realize_ppt
  unfold traceChain2KSKResidues
  realize_ppt

/-- `preprocessPackResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`. -/
@[fun_prop]
theorem computableInPolyTime_preprocessPackResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {a : α → List (List ℕ)}
    {kb : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hkb : ComputableInPolyTime kb enc encKeyBundleResidues) :
    ComputableInPolyTime
      (fun x => preprocessPackResidues (d x) (q x) (b x) (ℓ x) (a x) (kb x))
      enc encCtResidues := by
  have _ := ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.unary_to_binary.comp hd) hq
  unfold preprocessPackResidues
  realize_ppt

/-- `packResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_packResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {pre : α → List ℕ × List ℕ} {bVec : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hpre : ComputableInPolyTime pre enc encCtResidues)
    (hbVec : ComputableInPolyTime bVec enc (encList encNat)) :
    ComputableInPolyTime (fun x => packResidues (d x) (q x) (pre x) (bVec x))
      enc encCtResidues := by
  realize_ppt [packResidues]

/-! ### 4. Concrete Nonzero and Boundary Examples -/

-- Non-degenerate active example (`m = 2, d = 4, q = 17, b = 3, ℓ = 2`, nonzero keys, masks, and
-- bodies) verifying all five `*_eq` theorems and pinning explicit computed residue outputs.
private example :
    let p (c0 c1 c2 c3 : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![c0, c1, c2, c3]
    let s : Negacyclic (ZMod 17) 4 := p 1 2 0 1
    let mkKSK (target : Negacyclic (ZMod 17) 4) (a0 a1 : Negacyclic (ZMod 17) 4)
        (err : Negacyclic (ZMod 17) 4) : KeySwitchKey 4 17 2 :=
      ⟨fun j => ⟨if j.val = 0 then a0 else a1,
        (if j.val = 0 then a0 else a1) * s + (2 ^ (j.val * 3) : ZMod 17) • target + err⟩⟩
    let kb : KeyBundle (2 ^ 2) 17 2 :=
      ⟨mkKSK (galoisAutomorph 5 odd_five s) (p 1 2 0 1) (p 2 1 1 0) (p 1 0 0 0),
       mkKSK (galoisAutomorph 7 (odd_two_mul_two_pow_sub_one 2) s)
         (p 2 0 1 1) (p 1 3 0 1) (p 0 1 0 0)⟩
    let a : Fin 4 → Fin 4 → ZMod 17 :=
      ![![1, 2, 3, 4], ![5, 0, 2, 1], ![3, 4, 1, 0], ![2, 6, 0, 3]]
    let bVec : Fin 4 → ZMod 17 := ![7, 11, 2, 15]
    let ct0 : Ciphertext 4 17 := ⟨p 3 1 4 2, p 5 0 2 1⟩
    (negacyclicRevResidues 4 17 (polyResidues (a 0)) = polyResidues (negacyclicRev (a 0)).coeffs ∧
      negacyclicRevResidues 4 17 (polyResidues (a 0)) = [1, 13, 14, 15]) ∧
    (fiveChainStepsResidues 4 17 3 2 1 (kskResidues kb.ksk5) (ctResidues ct0) =
        ctResidues (fiveChainSteps 3 2 kb.ksk5 ct0 1) ∧
      fiveChainStepsResidues 4 17 3 2 1 (kskResidues kb.ksk5) (ctResidues ct0) =
        ([15, 13, 5, 14], [2, 2, 9, 14])) ∧
    (traceChain2KSKResidues 4 17 3 2 (keyBundleResidues kb) (ctResidues ct0) =
        ctResidues (traceChain2KSK 3 kb ct0) ∧
      traceChain2KSKResidues 4 17 3 2 (keyBundleResidues kb) (ctResidues ct0) =
        ([7, 13, 10, 9], [2, 15, 7, 8])) ∧
    (preprocessPackResidues 4 17 3 2 (polyVecResidues a) (keyBundleResidues kb) =
        ctResidues (preprocessPack 3 a kb) ∧
      preprocessPackResidues 4 17 3 2 (polyVecResidues a) (keyBundleResidues kb) =
        ([5, 9, 16, 6], [10, 10, 0, 1])) ∧
    (packResidues 4 17 (ctResidues (preprocessPack 3 a kb)) (polyResidues bVec) =
        ctResidues (pack (preprocessPack 3 a kb) bVec) ∧
      packResidues 4 17 (ctResidues (preprocessPack 3 a kb)) (polyResidues bVec) =
        ([5, 9, 16, 6], [0, 4, 2, 16])) := by
  intro p s mkKSK kb a bVec ct0
  have hpre := preprocessPackResidues_eq (m := 2) (q := 17) (by decide) (fun _ => by decide) 3 a kb
  refine ⟨⟨negacyclicRevResidues_eq (fun _ => by decide) (a 0), by decide +kernel⟩,
    ⟨fiveChainStepsResidues_eq 3 kb.ksk5 ct0 1 (fun _ _ => by decide), by decide +kernel⟩,
    ⟨traceChain2KSKResidues_eq (m := 2) (q := 17) (by decide) 3 kb ct0, by decide +kernel⟩,
    ⟨hpre, by decide +kernel⟩,
    ⟨packResidues_eq (fun _ => by decide) _ bVec, by
      rw [← hpre]
      decide +kernel⟩⟩

-- Boundary agreements (`d = 0, 1` at `q = 0`, `steps = 0` and `d = 0, steps = 1` at `q = 0`,
-- `m = 0` at even `q = 2`, `q = 1`) and concrete `≠` separations for every kept guard on all five
-- `*_eq` theorems.
private example :
    (∀ (a : Fin 0 → ZMod 0),
      negacyclicRevResidues 0 0 (polyResidues a) = polyResidues (negacyclicRev a).coeffs) ∧
    (∀ (a : Fin 1 → ZMod 0),
      negacyclicRevResidues 1 0 (polyResidues a) = polyResidues (negacyclicRev a).coeffs) ∧
    (∀ (ksk : KeySwitchKey 1 0 0) (ct : Ciphertext 1 0),
      fiveChainStepsResidues 1 0 0 0 0 (kskResidues ksk) (ctResidues ct) =
        ctResidues (fiveChainSteps 0 0 ksk ct 0)) ∧
    (∀ (ksk : KeySwitchKey 0 0 0) (ct : Ciphertext 0 0),
      fiveChainStepsResidues 0 0 0 0 1 (kskResidues ksk) (ctResidues ct) =
        ctResidues (fiveChainSteps 0 0 ksk ct 1)) ∧
    (∀ (a : Fin (2 ^ 0) → Fin (2 ^ 0) → ZMod 2) (kb : KeyBundle (2 ^ 0) 2 1),
      preprocessPackResidues 1 2 1 1 (polyVecResidues a) (keyBundleResidues kb) =
        ctResidues (preprocessPack 1 a kb)) ∧
    (∀ (a : Fin (2 ^ 1) → Fin (2 ^ 1) → ZMod 1) (kb : KeyBundle (2 ^ 1) 1 1),
      preprocessPackResidues 2 1 1 1 (polyVecResidues a) (keyBundleResidues kb) =
        ctResidues (preprocessPack 1 a kb)) ∧
    (∀ (pre : Ciphertext 0 0) (bVec : Fin 0 → ZMod 0),
      packResidues 0 0 (ctResidues pre) (polyResidues bVec) = ctResidues (pack pre bVec)) ∧
    (let a : Fin 2 → ZMod 0 := ![0, 1]
     negacyclicRevResidues 2 0 (polyResidues a) ≠ polyResidues (negacyclicRev a).coeffs) ∧
    (let ksk : KeySwitchKey 1 0 0 := ⟨fun j => Fin.elim0 j⟩
     let ct : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
     fiveChainStepsResidues 1 0 0 0 1 (kskResidues ksk) (ctResidues ct) ≠
       ctResidues (fiveChainSteps 0 0 ksk ct 1)) ∧
    (let kb : KeyBundle (2 ^ 0) 0 0 := ⟨⟨fun j => Fin.elim0 j⟩, ⟨fun j => Fin.elim0 j⟩⟩
     let ct : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
     traceChain2KSKResidues 1 0 0 0 (keyBundleResidues kb) (ctResidues ct) ≠
       ctResidues (traceChain2KSK 0 kb ct)) ∧
    (let a : Fin (2 ^ 0) → Fin (2 ^ 0) → ZMod 0 := ![![0]]
     let kb : KeyBundle (2 ^ 0) 0 0 := ⟨⟨fun j => Fin.elim0 j⟩, ⟨fun j => Fin.elim0 j⟩⟩
     preprocessPackResidues 1 0 0 0 (polyVecResidues a) (keyBundleResidues kb) ≠
       ctResidues (preprocessPack 0 a kb)) ∧
    (let a : Fin (2 ^ 1) → Fin (2 ^ 1) → ZMod 2 := ![![1, 0], ![0, 0]]
     let kb : KeyBundle (2 ^ 1) 2 0 := ⟨⟨fun j => Fin.elim0 j⟩, ⟨fun j => Fin.elim0 j⟩⟩
     preprocessPackResidues 2 2 1 0 (polyVecResidues a) (keyBundleResidues kb) ≠
       ctResidues (preprocessPack 1 a kb)) ∧
    (let pre : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
     let bVec : Fin 1 → ZMod 0 := ![-1]
     packResidues 1 0 (ctResidues pre) (polyResidues bVec) ≠ ctResidues (pack pre bVec)) := by
  refine ⟨fun a => negacyclicRevResidues_eq (fun h => by omega) a,
    fun a => negacyclicRevResidues_eq (fun h => by omega) a,
    fun ksk ct => fiveChainStepsResidues_eq 0 ksk ct 0 (fun _ hs => absurd rfl hs),
    fun ksk ct => fiveChainStepsResidues_eq 0 ksk ct 1 (fun hd _ => absurd rfl hd),
    fun a kb => preprocessPackResidues_eq (m := 0) (q := 2) (by decide)
      (fun hm => absurd rfl hm) 1 a kb,
    fun a kb => preprocessPackResidues_eq (m := 1) (q := 1) (by decide) (fun _ => odd_one) 1 a kb,
    fun pre bVec => packResidues_eq (fun hd => absurd rfl hd) pre bVec,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro ksk ct h
    have h1 := congrArg (fun p => p.1.length) h
    simp [fiveChainStepsResidues, ctResidues, polyResidues] at h1
  · intro kb ct h
    have h1 := congrArg (fun p => p.1.length) h
    simp [traceChain2KSKResidues, ctResidues, polyResidues] at h1
  · intro a kb h
    have h1 := congrArg (fun p => p.1.length) h
    simp [preprocessPackResidues, ctResidues, polyResidues] at h1
  · intro a kb h
    have hmi : BinaryGcd.modInv 2 2 = 1 := by
      unfold BinaryGcd.modInv
      decide +kernel
    have h1 := congrArg Prod.fst h
    simp only [preprocessPackResidues, keyBundleResidues, traceChain2KSKResidues,
      fiveChainStepsResidues, hmi] at h1
    revert h1
    decide +kernel
  · decide +kernel

end Cslib.Crypto.RLWE.InspiRING
