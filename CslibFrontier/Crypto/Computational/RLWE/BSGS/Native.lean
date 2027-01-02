/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for RLWE BSGS Diagonal Transforms and Total Sums

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the shared
scheme-agnostic baby-step / giant-step (BSGS) linear transform and logarithmic doubling
rotate-and-sum engine in `CslibFrontier/Crypto/Computational/RLWE/BSGS.lean` over
`Ciphertext (2 ^ m) q` and `Negacyclic (ZMod q) (2 ^ m)` (background: [GentryHaleviSmart2012],
[GentryHaleviSmart2012b]):

1. **Rotation step (`rotStepResidues`)**: returns `ct` unchanged when `r = 0` and delegates to
   `automorphKeySwitchResidues` with `powMod (2 * d) 5 r` when `r ≠ 0`, agreeing with `rotStep`
   under `r ≠ 0 → 0 < q`.
2. **Baby-step / giant-step diagonal transform (`bsgsDiagResidues`)**: computes the
   `n₁ = babyKeys.length` baby steps once, scales each baby step by the modulo-`q` reduced integer
   diagonal entry, sums componentwise, applies each giant-step rotation `i * n₁`, and accumulates
   across `i < giantKeys.length`. Agrees with `bsgsDiag` under `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`.
3. **Doubling rotate-and-sum engine (`totalSumsCtResidues`)**: returns `ct` when `q = 0`, and
   otherwise folds over `rotKeys` carrying `(cur, exp)` initialized at
   `(ct, if d = 0 then 0 else 5 % (2 * d))` and updating `exp ↦ (exp * exp) % (2 * d)` so `exp`
   tracks `Nat.powMod 5 (2 ^ r) (2 * d)` using bounded values at every step (avoiding exponential
   `2 ^ r` exponent growth). Agrees with `totalSumsCt` under `k ≠ 0 → 0 < q`.

## Scope

All operations reuse `encCtResidues` and `encKeySwitchKeyResidues` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` together with `encIntPolyList`
(`encList (encList encIntBin)`), `encLiftStepsResidues`, `PackedBootstrapKeysResidues`, and
`PackedBootstrapDiagsResidues` (shared across BFV and BGV packed bootstrapping native modules).
Only the ring degree `d` uses unary `encUnary`; the
modulus `q`, gadget bit-width `b`, gadget length `ℓ`, and rotation shift `r` use binary `encNat`,
and the step counts `n₁`, `n₂`, and `k` come from the lengths of the explicit `babyKeys`,
`giantKeys`, and `rotKeys` lists. Missing entries in `diagPts` default to the zero polynomial via
`List.getD`. On the degenerate modulus `q = 0`, `rotStepResidues_eq`, `bsgsDiagResidues_eq`, and
`totalSumsCtResidues_eq` hold when `r = 0`, `n₁ = 0 ∨ n₂ = 0`, or `k = 0` respectively, and can
fail otherwise (the boundary examples below give a separating instance for each guard). At `q = 0`,
`totalSumsCtResidues` returns `ct` directly; at `d = 0`, it initializes its carried exponent to `0`
so repeated squaring stays bounded. Noise bounds, CRT slot batching, and computational security
claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.encIntPolyList`: binary encoding for a list of signed integer polynomial
  coefficient lists (`encList (encList encIntBin)`), mirroring `Cslib.encIntTable`.
* `Cslib.Crypto.RLWE.encLiftStepsResidues`: binary encoding of digit-extraction step lists
  `(T_j, coeffs (X - liftPoly j))`.
* `Cslib.Crypto.RLWE.PackedBootstrapKeysResidues`,
  `Cslib.Crypto.RLWE.encPackedBootstrapKeysResidues`,
  `Cslib.Crypto.RLWE.packedBootstrapKeysResidues`: scheme-agnostic packed bootstrapping key bundle
  (reusing `kskFamilyResidues`), binary `enc_structure` encoding, and canonical projection.
* `Cslib.Crypto.RLWE.PackedBootstrapDiagsResidues`,
  `Cslib.Crypto.RLWE.encPackedBootstrapDiagsResidues`,
  `Cslib.Crypto.RLWE.packedBootstrapDiagsResidues`: scheme-agnostic C2S/S2C diagonal table bundle,
  binary `enc_structure` encoding, and canonical projection.
* `Cslib.Crypto.RLWE.rotStepResidues`: native residue-list realization of `rotStep`.
* `Cslib.Crypto.RLWE.bsgsDiagResidues`: native residue-list realization of `bsgsDiag`, sharing
  the `babyKeys.length` baby steps across all giant steps.
* `Cslib.Crypto.RLWE.totalSumsCtResidues`: native residue-list realization of `totalSumsCt`
  using repeated squaring on the carried Galois exponent (returning `ct` when `q = 0`).

## Main results

* `Cslib.Crypto.RLWE.bsgsDiagResidues_length`:
  length-`d` preservation for `bsgsDiagResidues` (including `q = 0`).
* `Cslib.Crypto.RLWE.rotStepResidues_eq`, `Cslib.Crypto.RLWE.bsgsDiagResidues_eq`,
  `Cslib.Crypto.RLWE.totalSumsCtResidues_eq`: exact agreement with `rotStep`, `bsgsDiag`, and
  `totalSumsCt` on canonical residue projections under zero-collapse guards (`r ≠ 0 → 0 < q`,
  `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`, and `k ≠ 0 → 0 < q`).
* `Cslib.Crypto.RLWE.computableInPolyTime_rotStepResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_bsgsDiagResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_totalSumsCtResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses with unary `d` and binary `q`, `b`, `ℓ`, `r`.
* `Cslib.Crypto.RLWE.foldl_addResidues_eq`, `Cslib.Crypto.RLWE.intResidues_castPoly`,
  `Cslib.Crypto.RLWE.foldl_addResidues_ctOfFn`,
  `Cslib.Crypto.RLWE.computableInPolyTime_foldl_addResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_foldl_zipAdd`: shared coordinatewise summation and
  signed-to-residue conversion lemmas reused by hoisted BSGS and multi-party native modules.

## References

Background references only.

* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417,
  pp. 850–867, Springer, 2012.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Native BSGS and Total-Sums Operations -/

/-- Binary encoding for a list of signed integer polynomial coefficient lists, using the nested
`encList (encList encIntBin)` framing (matching `Cslib.encIntTable`). -/
abbrev encIntPolyList : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- Binary encoding of digit-extraction step lists `(T_j, coeffs (X - liftPoly j))`. -/
abbrev encLiftStepsResidues : List (ℕ × List ℤ) ↪ List Bool :=
  encList (encProd encNat (encList encIntBin))

/-- Residue-list bundle of evaluation keys for packed SIMD bootstrapping (scheme-agnostic twin of
`PackedBootstrapKeys`). -/
@[ext] structure PackedBootstrapKeysResidues where
  /-- Relinearization key at modulus `Q`. -/
  rlk : List (List ℕ × List ℕ)
  /-- Baby-step Galois rotation keys using `kskFamilyResidues`. -/
  babyKeys : List (List (List ℕ × List ℕ))
  /-- Giant-step Galois rotation keys using `kskFamilyResidues`. -/
  giantKeys : List (List (List ℕ × List ℕ))
  /-- Row-swap Galois rotation key at exponent `2 * d - 1`. -/
  swapKey : List (List ℕ × List ℕ)
  /-- Packed bootstrapping ciphertext encrypting `s_in` under `s_out`. -/
  bkS : List ℕ × List ℕ
  deriving DecidableEq

/-- Binary encoding of `PackedBootstrapKeysResidues` via `enc_structure`. -/
enc_structure encPackedBootstrapKeysResidues : PackedBootstrapKeysResidues where
  rlk : encKeySwitchKeyResidues, babyKeys : (encList encKeySwitchKeyResidues),
  giantKeys : (encList encKeySwitchKeyResidues), swapKey : encKeySwitchKeyResidues,
  bkS : encCtResidues

/-- Canonical residue projection of packed bootstrapping keys via `kskFamilyResidues`. -/
@[expose] def packedBootstrapKeysResidues {d Q ℓ n₁ n₂ : ℕ}
    (rlk : KeySwitchKey d Q ℓ)
    (babyKeys : Fin n₁ → KeySwitchKey d Q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey d Q ℓ)
    (swapKey : KeySwitchKey d Q ℓ)
    (bkS : Ciphertext d Q) : PackedBootstrapKeysResidues :=
  ⟨kskResidues rlk, kskFamilyResidues babyKeys, kskFamilyResidues giantKeys,
    kskResidues swapKey, ctResidues bkS⟩

/-- Signed integer diagonal table bundle for `CoeffToSlot` and `SlotToCoeff`. -/
@[ext] structure PackedBootstrapDiagsResidues where
  /-- Same-row diagonals for `CoeffToSlot`. -/
  dSameC2S : List (List (List ℤ))
  /-- Cross-row diagonals for `CoeffToSlot`. -/
  dCrossC2S : List (List (List ℤ))
  /-- Same-row diagonals for `SlotToCoeff`. -/
  dSameS2C : List (List (List ℤ))
  /-- Cross-row diagonals for `SlotToCoeff`. -/
  dCrossS2C : List (List (List ℤ))
  deriving DecidableEq

/-- Binary encoding of `PackedBootstrapDiagsResidues` via `enc_structure`. -/
enc_structure encPackedBootstrapDiagsResidues : PackedBootstrapDiagsResidues where
  dSameC2S : (encList encIntPolyList), dCrossC2S : (encList encIntPolyList),
  dSameS2C : (encList encIntPolyList), dCrossS2C : (encList encIntPolyList)

/-- Canonical signed integer-coefficient projection of C2S and S2C diagonal families. -/
@[expose] def packedBootstrapDiagsResidues {d n₁ n₂ : ℕ}
    (dSameC2S dCrossC2S dSameS2C dCrossS2C : Fin n₂ → Fin n₁ → Negacyclic ℤ d) :
    PackedBootstrapDiagsResidues :=
  ⟨List.ofFn fun i => List.ofFn fun j => List.ofFn (dSameC2S i j).coeffs,
   List.ofFn fun i => List.ofFn fun j => List.ofFn (dCrossC2S i j).coeffs,
   List.ofFn fun i => List.ofFn fun j => List.ofFn (dSameS2C i j).coeffs,
   List.ofFn fun i => List.ofFn fun j => List.ofFn (dCrossS2C i j).coeffs⟩

/-- Native residue-list realization of `rotStep`, returning `ct` unchanged when `r = 0` and
applying `automorphKeySwitchResidues` at exponent `powMod (2 * d) 5 r` when `r ≠ 0`. -/
@[expose] def rotStepResidues (d q b ℓ r : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if r = 0 then ct else automorphKeySwitchResidues d q b ℓ (powMod (2 * d) 5 r) ksk ct

/-- Native residue-list realization of `bsgsDiag`. Computes the `n₁ = babyKeys.length` baby steps
once, sums modulo-`q` diagonal products componentwise for each giant step `i < giantKeys.length`,
applies giant-step rotation `i * n₁`, and accumulates the results. -/
@[expose] def bsgsDiagResidues (d q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ)))
    (diagPts : List (List (List ℤ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n₁ := babyKeys.length
  let zero := List.replicate d 0
  let baby := (List.range n₁).map fun j =>
    rotStepResidues d q b ℓ j (babyKeys.getD j []) ct
  let giants := (List.range giantKeys.length).map fun i =>
    let row := diagPts.getD i []
    let terms := (List.range n₁).map fun j =>
      let c_ij := (row.getD j []).map fun c => (c % (q : ℤ)).toNat
      ctMulConstResidues d q c_ij (baby.getD j ([], []))
    let inner := ((terms.map Prod.fst).foldl (addResidues q) zero,
      (terms.map Prod.snd).foldl (addResidues q) zero)
    rotStepResidues d q b ℓ (i * n₁) (giantKeys.getD i []) inner
  ((giants.map Prod.fst).foldl (addResidues q) zero,
    (giants.map Prod.snd).foldl (addResidues q) zero)

/-- Native residue-list realization of `totalSumsCt`, returning `ct` when `q = 0` and otherwise
folding over `rotKeys` while updating the Galois exponent by repeated squaring modulo `2 * d`
(initialized at `0` when `d = 0`). -/
@[expose] def totalSumsCtResidues (d q b ℓ : ℕ) (rotKeys : List (List (List ℕ × List ℕ)))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ct
  else
    let initExp := if d = 0 then 0 else 5 % (2 * d)
    (rotKeys.foldl (fun (acc : (List ℕ × List ℕ) × ℕ) ksk =>
      let next := ctAddResidues q acc.1 (automorphKeySwitchResidues d q b ℓ acc.2 ksk acc.1)
      (next, (acc.2 * acc.2) % (2 * d))) (ct, initExp)).1

/-! ### 2. Exact Semantic Equivalences -/

/-- `rotStepResidues` agrees with `rotStep` on canonical residue projections whenever
`r ≠ 0 → 0 < q` (at `r = 0`, both sides return `ct` even when `q = 0`). -/
theorem rotStepResidues_eq {m q ℓ : ℕ} (b r : ℕ) (hq : r ≠ 0 → 0 < q)
    (ksk : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    rotStepResidues (2 ^ m) q b ℓ r (kskResidues ksk) (ctResidues ct) =
      ctResidues (rotStep b ℓ r ksk ct) := by
  by_cases hr : r = 0
  · subst hr
    simp [rotStepResidues, rotStep]
  · let : NeZero q := ⟨(hq hr).ne'⟩
    have hm : 2 * 2 ^ m ≠ 0 := by positivity
    simp only [rotStepResidues, rotStep, hr, ↓reduceIte, powMod_of_ne_zero hm, ← Nat.powMod_def]
    exact automorphKeySwitchResidues_eq b _ (odd_powMod_five m r) ksk ct

private theorem rotStepResidues_length (d q b ℓ r : ℕ) (ksk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) (h1 : ct.1.length = d) (h2 : ct.2.length = d) :
    (rotStepResidues d q b ℓ r ksk ct).1.length = d ∧
      (rotStepResidues d q b ℓ r ksk ct).2.length = d := by
  by_cases h0 : r = 0 <;> simp [rotStepResidues, h0, h1, h2, automorphKeySwitchResidues,
    keySwitchResidues, keySwitchWithResidues, negacyclicInnerResidues, subResidues, padResidues]

/-- Both output polynomial lists of `bsgsDiagResidues` have length `d` for all `d, q, b, ℓ : ℕ`
(including `q = 0` and arbitrary `ct`). -/
theorem bsgsDiagResidues_length (d q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List ℕ × List ℕ))) (diagPts : List (List (List ℤ)))
    (ct : List ℕ × List ℕ) :
    (bsgsDiagResidues d q b ℓ babyKeys giantKeys diagPts ct).1.length = d ∧
      (bsgsDiagResidues d q b ℓ babyKeys giantKeys diagPts ct).2.length = d := by
  have hm (n : ℕ) (f : ℕ → List ℕ × List ℕ) (g : List ℕ × List ℕ → List ℕ)
      (hg : ∀ i, (g (f i)).length = d) :
      ((((List.range n).map f).map g).foldl (addResidues q) (List.replicate d 0)).length = d :=
    length_foldl_addResidues q d _ (List.replicate d 0) (by simp) fun _ h => by
      rcases List.mem_map.mp h with ⟨_, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
      exact hg i
  have h (i : ℕ) := rotStepResidues_length d q b ℓ (i * babyKeys.length) (giantKeys.getD i [])
    (((List.range babyKeys.length).map (fun j => ctMulConstResidues d q
        (((diagPts.getD i []).getD j []).map fun c => (c % (q : ℤ)).toNat)
        (((List.range babyKeys.length).map fun k =>
          rotStepResidues d q b ℓ k (babyKeys.getD k []) ct).getD j ([], [])))).map Prod.fst
        |>.foldl (addResidues q) (List.replicate d 0),
     ((List.range babyKeys.length).map (fun j => ctMulConstResidues d q
        (((diagPts.getD i []).getD j []).map fun c => (c % (q : ℤ)).toNat)
        (((List.range babyKeys.length).map fun k =>
          rotStepResidues d q b ℓ k (babyKeys.getD k []) ct).getD j ([], [])))).map Prod.snd
        |>.foldl (addResidues q) (List.replicate d 0))
    (hm babyKeys.length _ Prod.fst fun _ => by simp [ctMulConstResidues, negacyclicMulResidues])
    (hm babyKeys.length _ Prod.snd fun _ => by simp [ctMulConstResidues, negacyclicMulResidues])
  exact ⟨hm giantKeys.length _ Prod.fst fun i => (h i).1,
    hm giantKeys.length _ Prod.snd fun i => (h i).2⟩

/-- Left-folding `addResidues q` over canonical residue lists computes the canonical residues of
`init + l.sum` under `d ≠ 0 → l ≠ [] → 0 < q` (holding unconditionally when `d = 0` or `l = []`,
including `q = 0`). -/
theorem foldl_addResidues_eq {d q : ℕ} (l : List (Negacyclic (ZMod q) d))
    (hq : d ≠ 0 → l ≠ [] → 0 < q) (init : Negacyclic (ZMod q) d) :
    (l.map fun p => polyResidues p.coeffs).foldl (addResidues q) (polyResidues init.coeffs) =
      polyResidues (init + l.sum).coeffs := by
  by_cases hd : d = 0
  · subst hd
    induction l generalizing init with
    | nil => simp [polyResidues]
    | cons _ l ih => simpa [polyResidues, addResidues] using ih (fun h => absurd rfl h) init
  · cases l with
    | nil => simp
    | cons a l =>
      have : NeZero q := ⟨(hq hd (List.cons_ne_nil a l)).ne'⟩
      have aux (xs : List (Negacyclic (ZMod q) d)) (x : Negacyclic (ZMod q) d) :
          (xs.map fun p => polyResidues p.coeffs).foldl (addResidues q) (polyResidues x.coeffs) =
            polyResidues (x + xs.sum).coeffs := by
        induction xs generalizing x with
        | nil => simp
        | cons b xs ih =>
          simp only [List.map_cons, List.foldl_cons, addResidues_polyResidues,
            ← Negacyclic.coeffs_add, ih, List.sum_cons, add_assoc]
      exact aux (a :: l) init

/-- Reducing a signed integer coefficient list modulo `q` yields `polyResidues (castPoly v).coeffs`
under `d ≠ 0 → 0 < q` (holding unconditionally when `d = 0`, including `q = 0`). -/
theorem intResidues_castPoly {d q : ℕ} (hq : d ≠ 0 → 0 < q) (v : Negacyclic ℤ d) :
    (List.ofFn v.coeffs).map (fun c => (c % (q : ℤ)).toNat) =
      polyResidues (castPoly (q := q) v).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [polyResidues]
  · have : NeZero q := ⟨(hq hd).ne'⟩
    apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    have hid : i < d := by simpa [polyResidues] using hi
    simp only [List.getElem_map, List.getElem_ofFn, polyResidues, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, ZMod.toNat_emod_eq_val]

/-- Componentwise `addResidues q` left-fold over canonical ciphertext residue pairs computes the
canonical residues of the coordinatewise `Fin n` ciphertext sum under `d ≠ 0 → 1 < n → 0 < q`
(holding unconditionally when `d = 0` or `n ≤ 1`, including `q = 0`). -/
theorem foldl_addResidues_ctOfFn {d q n : ℕ} (hq : d ≠ 0 → 1 < n → 0 < q)
    (f : Fin n → Ciphertext d q) :
    (((List.ofFn fun i => ctResidues (f i)).map Prod.fst).foldl (addResidues q)
        (List.replicate d 0),
      ((List.ofFn fun i => ctResidues (f i)).map Prod.snd).foldl (addResidues q)
        (List.replicate d 0)) =
      ctResidues ⟨∑ i : Fin n, (f i).mask, ∑ i : Fin n, (f i).body⟩ := by
  by_cases hd : d = 0
  · subst hd
    have hfold (xs : List (List ℕ)) : xs.foldl (addResidues q) [] = [] := by
      induction xs with
      | nil => rfl
      | cons _ xs ih => simpa [addResidues] using ih
    simp [ctResidues, polyResidues, hfold]
  by_cases hn : n ≤ 1
  · match n with
    | 0 => simp [ctResidues, ← polyResidues_zero (q := q)]
    | 1 =>
      have h1 (p : Negacyclic (ZMod q) d) :
          addResidues q (List.replicate d 0) (polyResidues p.coeffs) = polyResidues p.coeffs := by
        refine List.ext_getElem (by simp [addResidues, polyResidues]) fun i hi _ => ?_
        have hid : i < d := by simpa [addResidues, polyResidues] using hi
        by_cases hq0 : q = 0
        · subst hq0
          simp [addResidues, polyResidues]
        · have : NeZero q := ⟨hq0⟩
          simp [addResidues, polyResidues, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      simp only [Fin.isValue, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, ctResidues, Fin.sum_univ_one, h1]
  · have hq' : 0 < q := hq hd (by omega)
    have : NeZero q := ⟨hq'.ne'⟩
    have hm : (List.ofFn fun i => ctResidues (f i)).map Prod.fst =
        (List.ofFn fun i => (f i).mask).map fun p => polyResidues p.coeffs := by
      simp [ctResidues, List.map_ofFn, Function.comp_def]
    have hb : (List.ofFn fun i => ctResidues (f i)).map Prod.snd =
        (List.ofFn fun i => (f i).body).map fun p => polyResidues p.coeffs := by
      simp [ctResidues, List.map_ofFn, Function.comp_def]
    rw [hm, hb, ← polyResidues_zero (q := q), ← Negacyclic.coeffs_zero,
      foldl_addResidues_eq _ (fun _ _ => hq'), foldl_addResidues_eq _ (fun _ _ => hq'),
      zero_add, zero_add, List.sum_ofFn, List.sum_ofFn]
    rfl

/-- `bsgsDiagResidues` agrees with `bsgsDiag` on canonical residue projections whenever
`n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (when `n₁ = 0` or `n₂ = 0`, both sides equal the zero ciphertext
residue pair even at `q = 0`). -/
theorem bsgsDiagResidues_eq {m q ℓ n₁ n₂ : ℕ} (b : ℕ) (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    bsgsDiagResidues (2 ^ m) q b ℓ
        (kskFamilyResidues babyKeys)
        (kskFamilyResidues giantKeys)
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (ctResidues ct) =
      ctResidues (bsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct) := by
  have hget {α : Type} {n : ℕ} (f : Fin n → α) (dflt : α) (j : ℕ) (hj : j < n) :
      (List.ofFn f).getD j dflt = f ⟨j, hj⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
  by_cases hn₂ : n₂ = 0
  · subst hn₂
    simp [bsgsDiagResidues, kskFamilyResidues, bsgsDiag, ctResidues, ← polyResidues_zero (q := q)]
  · by_cases hn₁ : n₁ = 0
    · subst hn₁
      have h0 (f : Ciphertext (2 ^ m) q → Negacyclic (ZMod q) (2 ^ m)) (hf : f ⟨0, 0⟩ = 0) :=
        show (∑ i : Fin n₂, f (rotStep b ℓ 0 (giantKeys i)
          ⟨∑ j : Fin 0, ((rotStep b ℓ j.val (babyKeys j) ct).mulConst
            (castPoly (diagPt i j))).mask, ∑ j : Fin 0,
            ((rotStep b ℓ j.val (babyKeys j) ct).mulConst
            (castPoly (diagPt i j))).body⟩)) = 0 by simp [rotStep, hf]
      simp only [bsgsDiagResidues, kskFamilyResidues_length, List.range_zero, List.map_nil,
        List.foldl_nil, mul_zero, rotStepResidues, ↓reduceIte, List.map_const', List.length_range,
        List.map_replicate, foldl_addResidues_replicate_zero (2 ^ m) q _ fun _ hx =>
          List.eq_of_mem_replicate hx, bsgsDiag, ctResidues,
        h0 Ciphertext.mask rfl, h0 Ciphertext.body rfl]
      exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
    · let : NeZero q := ⟨(hq hn₁ hn₂).ne'⟩
      let babyFn (j : Fin n₁) := rotStep b ℓ j.val (babyKeys j) ct
      let dpL := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs
      have hbaby : ((List.range n₁).map fun j => rotStepResidues (2 ^ m) q b ℓ j
          ((kskFamilyResidues babyKeys).getD j []) (ctResidues ct)) =
          List.ofFn fun j => ctResidues (babyFn j) :=
        List.ext_getElem (by simp) fun j hj _ => by
          have hjn : j < n₁ := by simpa using hj
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
            kskFamilyResidues_getD babyKeys hjn []]
          exact rotStepResidues_eq b j (fun _ => hq hn₁ hn₂) (babyKeys ⟨j, hjn⟩) ct
      let termsOf (i : ℕ) := (List.range n₁).map fun j => ctMulConstResidues (2 ^ m) q
        (((dpL.getD i []).getD j []).map fun c => (c % (q : ℤ)).toNat)
        ((List.ofFn fun j => ctResidues (babyFn j)).getD j ([], []))
      have hterms (i : ℕ) (hin : i < n₂) : termsOf i = List.ofFn fun j =>
          ctResidues ((babyFn j).mulConst (castPoly (diagPt ⟨i, hin⟩ j))) :=
        List.ext_getElem (by simp [termsOf]) fun j hj _ => by
          have hjn : j < n₁ := by simpa [termsOf] using hj
          simp only [termsOf, List.getElem_map, List.getElem_range, List.getElem_ofFn, dpL,
            hget _ [] i hin, hget _ [] j hjn, hget _ ([], []) j hjn]
          rw [intResidues_castPoly (fun _ => hq hn₁ hn₂), ctMulConstResidues_eq]
      have hgiants : ((List.range n₂).map fun i => rotStepResidues (2 ^ m) q b ℓ (i * n₁)
          ((kskFamilyResidues giantKeys).getD i [])
          (((termsOf i).map Prod.fst).foldl (addResidues q) (List.replicate (2 ^ m) 0),
           ((termsOf i).map Prod.snd).foldl (addResidues q) (List.replicate (2 ^ m) 0))) =
          List.ofFn fun i => ctResidues (rotStep b ℓ (i.val * n₁) (giantKeys i)
            ⟨∑ j, ((babyFn j).mulConst (castPoly (diagPt i j))).mask,
             ∑ j, ((babyFn j).mulConst (castPoly (diagPt i j))).body⟩) :=
        List.ext_getElem (by simp) fun i hi _ => by
          have hin : i < n₂ := by simpa using hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hterms i hin,
            foldl_addResidues_ctOfFn (fun _ _ => hq hn₁ hn₂),
            kskFamilyResidues_getD giantKeys hin []]
          exact rotStepResidues_eq b (i * n₁) (fun _ => hq hn₁ hn₂) (giantKeys ⟨i, hin⟩) _
      simp only [bsgsDiagResidues, kskFamilyResidues_length]
      dsimp only [termsOf, dpL] at hgiants
      rw [hbaby, hgiants, foldl_addResidues_ctOfFn (fun _ _ => hq hn₁ hn₂)]
      rfl

private theorem totalSumsCtResidues_foldl_eq {m q ℓ k : ℕ} [NeZero q] (b : ℕ)
    (rotKeys : Fin k → KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    ((kskFamilyResidues rotKeys).foldl
      (fun (acc : (List ℕ × List ℕ) × ℕ) ksk =>
        (ctAddResidues q acc.1 (automorphKeySwitchResidues (2 ^ m) q b ℓ acc.2 ksk acc.1),
          (acc.2 * acc.2) % (2 * 2 ^ m)))
      (ctResidues ct, 5 % (2 * 2 ^ m))) =
      (ctResidues (totalSumsCt b ℓ rotKeys ct), Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) := by
  induction k with
  | zero =>
    simp [totalSumsCt, kskFamilyResidues, Nat.powMod_def]
  | succ k ih =>
    rw [kskFamilyResidues_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (fun r => rotKeys r.castSucc)]
    have hstep :
        ctAddResidues q (ctResidues (totalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct))
          (automorphKeySwitchResidues (2 ^ m) q b ℓ (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m))
            (kskResidues (rotKeys (Fin.last k)))
            (ctResidues (totalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct))) =
          ctResidues (totalSumsCt b ℓ rotKeys ct) := by
      rw [automorphKeySwitchResidues_eq b _ (odd_powMod_five m (2 ^ k)), ctAddResidues_eq]
      simp [totalSumsCt, rotStep, materializeCiphertext_eq]
    have hexp :
        (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m) * Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) % (2 * 2 ^ m) =
          Nat.powMod 5 (2 ^ (k + 1)) (2 * 2 ^ m) := by
      simp only [Nat.powMod_def]
      rw [← Nat.mul_mod, ← pow_add, ← mul_two, ← pow_succ]
    exact Prod.ext hstep hexp

/-- `totalSumsCtResidues` agrees with `totalSumsCt` on canonical residue projections whenever
`k ≠ 0 → 0 < q` (at `k = 0`, both sides return `ct` even when `q = 0`). -/
theorem totalSumsCtResidues_eq {m q ℓ k : ℕ} (b : ℕ) (hq : k ≠ 0 → 0 < q)
    (rotKeys : Fin k → KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    totalSumsCtResidues (2 ^ m) q b ℓ
        (kskFamilyResidues rotKeys) (ctResidues ct) =
      ctResidues (totalSumsCt b ℓ rotKeys ct) := by
  by_cases hk : k = 0
  · subst hk
    simp [totalSumsCtResidues, kskFamilyResidues, totalSumsCt]
  · let : NeZero q := ⟨(hq hk).ne'⟩
    rw [totalSumsCtResidues, ite_eq_right (hq hk).ne']
    dsimp only
    rw [ite_eq_right (Nat.two_pow_pos m).ne']
    exact congrArg Prod.fst (totalSumsCtResidues_foldl_eq b rotKeys ct)

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- Left-folding `addResidues q` over a list of residue lists starting from `List.replicate d 0`
is computable in uniform polynomial time with unary `d` and binary `q`. -/
theorem computableInPolyTime_foldl_addResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ls : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hls : ComputableInPolyTime ls enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => (ls x).foldl (addResidues (q x)) (List.replicate (d x) 0))
      enc (encList encNat) := by
  let S (x : α) := (encList (encList encNat) (ls x)).length
  have hmem (x : α) {l : List ℕ} (hl : l ∈ ls x) {w : ℕ} (hw : w ∈ l) : w < 2 ^ S x :=
    (Nat.lt_size_self w).trans_le (Nat.pow_le_pow_right (by decide)
      (length_encNat_eq_size w ▸
        (length_le_encList_of_mem encNat hw).trans (length_le_encList_of_mem (encList encNat) hl)))
  let B (x : α) := (ls x).length + S x + 1 + (encNat (q x)).length
  have hsize : PolyBounded (fun x => (enc x).length) (fun x => d x * (2 * B x + 1)) := by
    have hdB : PolyBounded (fun x => (enc x).length) d := by
      simpa [encUnary_apply] using hd.polyBounded_length
    have hlB := hls.polyBounded_length.mono fun x => length_le_length_encList _ (ls x)
    growth_poly [hdB, hlB, hls.polyBounded_length, hq.polyBounded_length, S, B]
  refine (ComputableInPolyTime.foldlWith_spec (encP := encNat) (encA := encList encNat)
    (encB := encList encNat) hq hls (by realize_ppt) (by realize_ppt [addResidues])
    (fun x pre acc => acc.length ≤ d x ∧ ∀ v ∈ acc, v ≤ max (pre.length * 2 ^ S x) (q x))
    (fun _ => ⟨by simp, fun _ hv => by simp [List.eq_of_mem_replicate hv]⟩)
    (fun x pre _ a hpre ⟨hlen, hbd⟩ =>
      ⟨by simpa [addResidues] using (Nat.min_le_left _ _).trans hlen, fun _ hv => by
        obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.mp hv
        by_cases hqz : q x = 0
        · simp only [hqz, Nat.mod_zero, Nat.max_zero, List.length_append, List.length_singleton,
            Nat.add_mul, Nat.one_mul] at hbd ⊢
          exact Nat.add_le_add (hbd u (List.of_mem_zip huw).1)
            (hmem x (hpre.subset (by simp)) (List.of_mem_zip huw).2).le
        · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hqz)).le.trans (le_max_right _ _)⟩)
    hsize
    (fun x pre _ hpre ⟨hlen, hbd⟩ =>
      length_encList_le_mul encNat (b := B x) hlen fun v hv =>
        (le_max_iff.mp (hbd v hv)).elim
          (fun h => (length_encNat_mono h).trans <|
            ((length_encNat_mul_le pre.length (2 ^ S x)).trans (Nat.add_le_add
              ((length_encNat_le_self pre.length).trans hpre.length_le)
              (length_encNat_le_of_lt_two_pow
                (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (S x)))))).trans
              (show (ls x).length + (S x + 1) ≤ B x by
                dsimp only [B]
                omega))
          (fun h => (length_encNat_mono h).trans (Nat.le_add_left _ _)))).1

private theorem encNat_step_le_max {n S q v B : ℕ} (hB : n + S + 1 + (encNat q).length ≤ B)
    (hv : v ≤ max (n * 2 ^ S) q) : (encNat v).length ≤ B :=
  (le_max_iff.mp hv).elim
    (fun h => (length_encNat_mono h).trans <|
      ((length_encNat_mul_le n (2 ^ S)).trans (Nat.add_le_add (length_encNat_le_self _)
        (length_encNat_le_of_lt_two_pow
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self S))))).trans (by omega))
    (fun h => (length_encNat_mono h).trans (by omega))

private theorem addResidues_le_max {q S m : ℕ} {r₁ r₂ : List ℕ}
    (hb : ∀ v ∈ r₁, v ≤ max (m * 2 ^ S) q) (hm : ∀ w ∈ r₂, w < 2 ^ S) :
    ∀ v ∈ addResidues q r₁ r₂, v ≤ max ((m + 1) * 2 ^ S) q := by
  intro _ hv
  obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.mp hv
  by_cases hqz : q = 0
  · simp only [hqz, Nat.mod_zero, Nat.max_zero, Nat.add_mul, Nat.one_mul] at hb ⊢
    exact Nat.add_le_add (hb u (List.of_mem_zip huw).1) (hm w (List.of_mem_zip huw).2).le
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hqz)).le.trans (le_max_right _ _)

/-- Left-folding coordinatewise `addResidues q` over a list of residue-polynomial vectors starting
from `List.replicate ℓ (List.replicate d 0)` is computable in uniform polynomial time with unary
`d`, `ℓ` and binary `q`. -/
theorem computableInPolyTime_foldl_zipAdd {α : Type} {enc : α ↪ List Bool}
    {d q ℓ : α → ℕ} {ls : α → List (List (List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hls : ComputableInPolyTime ls enc (encList encPolyVecResidues)) :
    ComputableInPolyTime
      (fun x => (ls x).foldl
        (fun acc sh => (acc.zip sh).map fun p => addResidues (q x) p.1 p.2)
        (List.replicate (ℓ x) (List.replicate (d x) 0)))
      enc encPolyVecResidues := by
  let S (x : α) := (encList encPolyVecResidues (ls x)).length
  have hmem (x : α) {sh : List (List ℕ)} (hshM : sh ∈ ls x)
      {r : List ℕ} (hrM : r ∈ sh) {w : ℕ} (hw : w ∈ r) : w < 2 ^ S x :=
    (Nat.lt_size_self w).trans_le (Nat.pow_le_pow_right (by decide)
      (length_encNat_eq_size w ▸
        (length_le_encList_of_mem encNat hw).trans
          ((length_le_encList_of_mem (encList encNat) hrM).trans
            (length_le_encList_of_mem encPolyVecResidues hshM))))
  let B (x : α) := (ls x).length + S x + 1 + (encNat (q x)).length
  let C (x : α) := d x * (2 * B x + 1)
  have hsize : PolyBounded (fun x => (enc x).length) (fun x => ℓ x * (2 * C x + 1)) := by
    have hdB : PolyBounded (fun x => (enc x).length) d := by
      simpa [encUnary_apply] using hd.polyBounded_length
    have hℓB : PolyBounded (fun x => (enc x).length) ℓ := by
      simpa [encUnary_apply] using hℓ.polyBounded_length
    have hsB := hls.polyBounded_length.mono fun x => length_le_length_encList _ (ls x)
    growth_poly [hdB, hℓB, hsB, hls.polyBounded_length, hq.polyBounded_length, S, B, C]
  refine (ComputableInPolyTime.foldlWith_spec (encP := encNat) (encA := encPolyVecResidues)
    (encB := encPolyVecResidues)
    (step := fun q acc sh => (acc.zip sh).map fun p => addResidues q p.1 p.2)
    hq hls (by realize_ppt) (by realize_ppt [addResidues])
    (fun x pre acc => acc.length ≤ ℓ x ∧ ∀ row ∈ acc, row.length ≤ d x ∧
      ∀ v ∈ row, v ≤ max (pre.length * 2 ^ S x) (q x))
    (fun _ => ⟨by simp, fun _ hr => by simp [List.eq_of_mem_replicate hr]⟩)
    (fun x pre _ a hpre ⟨hlen, hbd⟩ =>
      ⟨by simpa using (Nat.min_le_left _ _).trans hlen, fun _ hr => by
        obtain ⟨⟨row, r⟩, hrr, rfl⟩ := List.mem_map.mp hr
        have ⟨hrl, hrb⟩ := hbd row (List.of_mem_zip hrr).1
        refine ⟨by simpa [addResidues] using (Nat.min_le_left _ _).trans hrl, fun v hv => ?_⟩
        simpa [List.length_append] using addResidues_le_max hrb
          (fun w hw => hmem x (hpre.subset (by simp)) (List.of_mem_zip hrr).2 hw) v hv⟩)
    hsize
    (fun x pre _ hpre ⟨hlen, hbd⟩ =>
      length_encList_le_mul (encList encNat) (b := C x) hlen fun row hr =>
        length_encList_le_mul encNat (b := B x) (hbd row hr).1 fun v hv =>
          encNat_step_le_max
            (by
              dsimp only [B]
              have := hpre.length_le
              omega)
            ((hbd row hr).2 v hv))).1

/-- `rotStepResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`,
`r`. -/
@[fun_prop]
theorem computableInPolyTime_rotStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ r : α → ℕ} {ksk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => rotStepResidues (d x) (q x) (b x) (ℓ x) (r x) (ksk x) (ct x))
      enc encCtResidues := by
  have hpow : ComputableInPolyTime (fun x => powMod (2 * d x) 5 (r x)) enc encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) hr
  unfold rotStepResidues
  realize_ppt

/-- `bsgsDiagResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`,
deriving `n₁` and `n₂` from `babyKeys` and `giantKeys`. -/
@[fun_prop]
theorem computableInPolyTime_bsgsDiagResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {babyKeys giantKeys : α → List (List (List ℕ × List ℕ))}
    {diagPts : α → List (List (List ℤ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc (encList encKeySwitchKeyResidues))
    (hgiant : ComputableInPolyTime giantKeys enc (encList encKeySwitchKeyResidues))
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bsgsDiagResidues (d x) (q x) (b x) (ℓ x) (babyKeys x) (giantKeys x)
        (diagPts x) (ct x))
      enc encCtResidues := by
  let encT := encProd enc (encList encCtResidues)
  let encU := encProd encT encUnary
  let babyFn (x : α) := (List.range (babyKeys x).length).map fun j =>
    rotStepResidues (d x) (q x) (b x) (ℓ x) j ((babyKeys x).getD j []) (ct x)
  let termsFn (p : (α × List (List ℕ × List ℕ)) × ℕ) := (List.range (babyKeys p.1.1).length).map
    fun j => ctMulConstResidues (d p.1.1) (q p.1.1)
      ((((diagPts p.1.1).getD p.2 []).getD j []).map fun c => (c % (q p.1.1 : ℤ)).toNat)
      (p.1.2.getD j ([], []))
  let innerFn (p : (α × List (List ℕ × List ℕ)) × ℕ) :=
    (((termsFn p).map Prod.fst).foldl (addResidues (q p.1.1)) (List.replicate (d p.1.1) 0),
     ((termsFn p).map Prod.snd).foldl (addResidues (q p.1.1)) (List.replicate (d p.1.1) 0))
  let giantStep (p : (α × List (List ℕ × List ℕ)) × ℕ) :=
    rotStepResidues (d p.1.1) (q p.1.1) (b p.1.1) (ℓ p.1.1)
      (p.2 * (babyKeys p.1.1).length) ((giantKeys p.1.1).getD p.2 []) (innerFn p)
  have hdU :=
    hd.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encT encUnary))
  have hqU :=
    hq.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encT encUnary))
  have hterms : ComputableInPolyTime termsFn encU (encList encCtResidues) := by
    realize_ppt [termsFn]
  have hinner : ComputableInPolyTime innerFn encU encCtResidues :=
    (computableInPolyTime_foldl_addResidues hdU hqU
      ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hterms)).prod
    (computableInPolyTime_foldl_addResidues hdU hqU
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hterms))
  have hstep : ComputableInPolyTime giantStep encU encCtResidues :=
    computableInPolyTime_rotStepResidues hdU hqU (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) hinner
  have hgiants := (ComputableInPolyTime.mapWith hstep
    (by realize_ppt : ComputableInPolyTime (fun t => t) encT encT)
    (by realize_ppt : ComputableInPolyTime (fun t : α × List (List ℕ × List ℕ) =>
      List.range (giantKeys t.1).length) encT (encList encUnary))).comp
    ((by realize_ppt : ComputableInPolyTime (fun x => x) enc enc).prod
      (by realize_ppt [babyFn] : ComputableInPolyTime babyFn enc (encList encCtResidues)))
  exact (computableInPolyTime_foldl_addResidues hd hq
      ((ComputableInPolyTime.map (ComputableInPolyTime.fst _ _)).comp hgiants)).prod
    (computableInPolyTime_foldl_addResidues hd hq
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd _ _)).comp hgiants))

/-- `totalSumsCtResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, deriving `k` from `rotKeys` and keeping the carried exponent bounded by repeated squaring. -/
@[fun_prop]
theorem computableInPolyTime_totalSumsCtResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => totalSumsCtResidues (d x) (q x) (b x) (ℓ x) (rotKeys x) (ct x))
      enc encCtResidues := by
  let qp (x : α) := if q x = 0 then 1 else q x
  let C (x : α) := (encNat (qp x)).length + (encCtResidues (ct x)).length
  let L (x : α) := max (d x) (encCtResidues (ct x)).length
  let step (par : (ℕ × ℕ) × (ℕ × ℕ)) (acc : (List ℕ × List ℕ) × ℕ) (ksk) :=
    (ctAddResidues par.1.2 acc.1
      (automorphKeySwitchResidues par.1.1 par.1.2 par.2.1 par.2.2 acc.2 ksk acc.1),
      (acc.2 * acc.2) % (2 * par.1.1))
  have hqp : ComputableInPolyTime qp enc encNat := by realize_ppt [qp]
  have hqp_pos (x : α) : 0 < qp x := by
    dsimp only [qp]
    split_ifs <;> omega
  have hL : PolyBounded (fun x => (enc x).length) L :=
    (hd.polyBounded_length.add hct.polyBounded_length).mono fun _ =>
      max_le (by simp [encUnary_apply]) (Nat.le_add_left _ _)
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 6 * (L x * (2 * C x + 1)) + 2 * d x + 3) := by
    have hdB : PolyBounded (fun x => (enc x).length) d := by
      simpa [encUnary_apply] using hd.polyBounded_length
    growth_poly [hL, hqp.polyBounded_length, hct.polyBounded_length, hdB, C]
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encB := encProd encCtResidues encNat) (encA := encKeySwitchKeyResidues)
    (par := fun x => ((d x, qp x), (b x, ℓ x))) (list := rotKeys)
    (init := fun x => (ct x, if d x = 0 then 0 else 5 % (2 * d x))) (step := step)
    ((hd.prod hqp).prod (hb.prod hℓ)) hrot (by realize_ppt) (by realize_ppt [step])
    (fun x acc => acc.1.1.length ≤ L x ∧ acc.1.2.length ≤ L x ∧ acc.2 ≤ 2 * d x ∧
      ∀ v ∈ acc.1.1 ++ acc.1.2, (encNat v).length ≤ C x)
    (fun x => by
      have h1 : (encList encNat (ct x).1).length ≤ (encCtResidues (ct x)).length := by
        enc_len [encCtResidues]
      have h2 : (encList encNat (ct x).2).length ≤ (encCtResidues (ct x)).length := by
        enc_len [encCtResidues]
      refine ⟨((length_le_length_encList encNat _).trans h1).trans (le_max_right _ _),
        ((length_le_length_encList encNat _).trans h2).trans (le_max_right _ _),
        by split_ifs with hd0
           · exact Nat.zero_le _
           · exact (Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hd0))).le,
        fun _ hv => (List.mem_append.mp hv).elim
          (fun h => (length_le_encList_of_mem encNat h).trans (h1.trans (Nat.le_add_left _ _)))
          (fun h => (length_le_encList_of_mem encNat h).trans (h2.trans (Nat.le_add_left _ _)))⟩)
    (fun x acc _ _ ⟨hl1, hl2, hexp, _⟩ =>
      ⟨by simpa [step, ctAddResidues, addResidues] using (Nat.min_le_left _ _).trans hl1,
       by simpa [step, ctAddResidues, addResidues] using (Nat.min_le_left _ _).trans hl2,
       by by_cases hd0 : d x = 0
          · simp [step, hd0, show acc.2 = 0 by omega]
          · exact (Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hd0))).le,
       fun _ hv => by
         rcases List.mem_append.mp hv with h | h <;>
           exact (List.mem_map.mp h).elim fun _ ⟨_, he⟩ =>
             he ▸ (length_encNat_mono (Nat.mod_lt _ (hqp_pos x)).le).trans (Nat.le_add_right _ _)⟩)
    hsize
    (fun x acc ⟨hl1, hl2, hexp, hbd⟩ => by
      have h1 := length_encList_le_mul encNat hl1 fun _ hv => hbd _ (List.mem_append_left _ hv)
      have h2 := length_encList_le_mul encNat hl2 fun _ hv => hbd _ (List.mem_append_right _ hv)
      have hE := (length_encNat_le_self acc.2).trans hexp
      enc_len [encCtResidues])
  refine (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool)
    hct ((ComputableInPolyTime.fst encCtResidues encNat).comp hfold)).of_enc_eq fun x => by
    by_cases hqz : q x = 0 <;> simp [totalSumsCtResidues, hqz, qp, step]

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

private def witBSGSNatPoly (a b c e : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witBSGSInt (a b c e : ℤ) : Negacyclic ℤ (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witBSGSBaby0 : KeySwitchKey (2 ^ 2) 17 2 :=
  ⟨![⟨witBSGSNatPoly 1 2 0 3, witBSGSNatPoly 4 1 2 0⟩,
     ⟨witBSGSNatPoly 5 0 1 2, witBSGSNatPoly 3 6 0 1⟩]⟩

private def witBSGSBaby1 : KeySwitchKey (2 ^ 2) 17 2 :=
  ⟨![⟨witBSGSNatPoly 2 3 1 0, witBSGSNatPoly 6 2 0 4⟩,
     ⟨witBSGSNatPoly 1 4 2 3, witBSGSNatPoly 0 5 3 2⟩]⟩

private def witBSGSGiant0 : KeySwitchKey (2 ^ 2) 17 2 :=
  ⟨![⟨witBSGSNatPoly 3 1 4 2, witBSGSNatPoly 2 5 1 6⟩,
     ⟨witBSGSNatPoly 0 2 3 1, witBSGSNatPoly 4 0 5 3⟩]⟩

private def witBSGSGiant1 : KeySwitchKey (2 ^ 2) 17 2 :=
  ⟨![⟨witBSGSNatPoly 4 2 0 1, witBSGSNatPoly 1 3 4 2⟩,
     ⟨witBSGSNatPoly 2 1 5 0, witBSGSNatPoly 3 2 1 5⟩]⟩

private def witBSGSDiag : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2) :=
  ![![witBSGSInt 1 (-2) 3 0, witBSGSInt 2 1 (-1) 4],
    ![witBSGSInt (-3) 1 0 2, witBSGSInt 4 (-1) 2 (-3)]]

private def witBSGSCt : Ciphertext (2 ^ 2) 17 :=
  ⟨witBSGSNatPoly 3 5 7 11, witBSGSNatPoly 2 13 1 6⟩

private theorem galoisAutomorphResidues_4_17_five (p : Negacyclic (ZMod 17) (2 ^ 2)) :
    galoisAutomorphResidues 4 17 5 (polyResidues p.coeffs) =
      [(p.coeffs 0).val, (-(p.coeffs 1)).val, (p.coeffs 2).val, (-(p.coeffs 3)).val] := by
  rw [galoisAutomorphResidues_polyResidues 5 (by decide)]
  apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  have hid : i < 4 := by simpa [polyResidues] using hi
  interval_cases i <;>
    simp only [polyResidues, coeffs_galoisAutomorph_eq_sum, List.getElem_ofFn,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.sum_univ_four] <;> norm_num

private theorem galoisAutomorphResidues_4_17_one (p : Negacyclic (ZMod 17) (2 ^ 2)) :
    galoisAutomorphResidues 4 17 1 (polyResidues p.coeffs) = polyResidues p.coeffs := by
  rw [galoisAutomorphResidues_polyResidues 1 (by decide), galoisAutomorph_one]

private theorem eq_polyResidues_4_17 (l : List ℕ) (hl : l.length = 4)
    (hbd : ∀ i : Fin 4, l.getD i.val 0 < 17) :
    l = polyResidues (decodePolyResidues (2 ^ 2) 17 l).coeffs :=
  (polyResidues_decodePolyResidues_eq_self hl fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact Nat.mod_eq_of_lt (by simpa [List.getD_eq_getElem?_getD, hi] using hbd ⟨i, hl ▸ hi⟩)).symm

private theorem galoisAutomorphResidues_4_17_one_list (l : List ℕ) (hl : l.length = 4)
    (hbd : ∀ i : Fin 4, l.getD i.val 0 < 17) : galoisAutomorphResidues 4 17 1 l = l := by
  have heq := eq_polyResidues_4_17 l hl hbd
  conv_lhs => rw [heq]
  rw [galoisAutomorphResidues_4_17_one, ← heq]

private theorem galoisAutomorphResidues_4_17_five_list (l : List ℕ) (hl : l.length = 4)
    (hbd : ∀ i : Fin 4, l.getD i.val 0 < 17) :
    galoisAutomorphResidues 4 17 5 l =
      [l.getD 0 0, (17 - l.getD 1 0) % 17, l.getD 2 0, (17 - l.getD 3 0) % 17] := by
  have heq := eq_polyResidues_4_17 l hl hbd
  conv_lhs => rw [heq]
  rw [galoisAutomorphResidues_4_17_five]
  have hneg (i : Fin 4) : (-(l.getD i.val 0 : ZMod 17)).val = (17 - l.getD i.val 0) % 17 := by
    rw [ZMod.neg_val]
    split_ifs with hz
    · have h0 : l.getD i.val 0 = 0 :=
        Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff (l.getD i.val 0) 17).mp hz) (hbd i)
      rw [h0]
    · have hne : l.getD i.val 0 ≠ 0 := fun h0 => hz (by rw [h0, Nat.cast_zero])
      rw [ZMod.val_natCast_of_lt (hbd i), Nat.mod_eq_of_lt (by
        have := hbd i
        omega)]
  simp only [decodePolyResidues, Negacyclic.coeffs_ofCoeffs, ZMod.val_natCast_of_lt (hbd _), hneg]
  rfl

-- W1a: non-degenerate `bsgsDiag` (`m = 2, d = 4, q = 17, n₁ = 2, n₂ = 2, b = 3, ℓ = 2`).
private example :
    ctResidues (bsgsDiag 3 2 2 2 ![witBSGSBaby0, witBSGSBaby1] ![witBSGSGiant0, witBSGSGiant1]
        witBSGSDiag witBSGSCt) =
      ([16, 7, 13, 11], [3, 6, 5, 9]) := by
  have hb0 : kskResidues witBSGSBaby0 =
      [([1, 2, 0, 3], [4, 1, 2, 0]), ([5, 0, 1, 2], [3, 6, 0, 1])] := by decide
  have hb1 : kskResidues witBSGSBaby1 =
      [([2, 3, 1, 0], [6, 2, 0, 4]), ([1, 4, 2, 3], [0, 5, 3, 2])] := by decide
  have hg0 : kskResidues witBSGSGiant0 =
      [([3, 1, 4, 2], [2, 5, 1, 6]), ([0, 2, 3, 1], [4, 0, 5, 3])] := by decide
  have hg1 : kskResidues witBSGSGiant1 =
      [([4, 2, 0, 1], [1, 3, 4, 2]), ([2, 1, 5, 0], [3, 2, 1, 5])] := by decide
  have hdp : (List.ofFn fun i : Fin 2 => List.ofFn fun j : Fin 2 =>
      List.ofFn (witBSGSDiag i j).coeffs) =
      [[[1, -2, 3, 0], [2, 1, -1, 4]], [[-3, 1, 0, 2], [4, -1, 2, -3]]] := by decide
  have hct : ctResidues witBSGSCt = ([3, 5, 7, 11], [2, 13, 1, 6]) := by decide
  rw [← bsgsDiagResidues_eq (hq := fun _ _ => by decide)]
  rw [show kskFamilyResidues ![witBSGSBaby0, witBSGSBaby1] =
      [kskResidues witBSGSBaby0, kskResidues witBSGSBaby1] by decide,
    show kskFamilyResidues ![witBSGSGiant0, witBSGSGiant1] =
      [kskResidues witBSGSGiant0, kskResidues witBSGSGiant1] by decide,
    hb0, hb1, hg0, hg1, hdp, hct]
  rw [show (2 ^ 2 : ℕ) = 4 by decide]
  dsimp only [bsgsDiagResidues, List.length_cons, List.length_nil]
  rw [show List.range 2 = [0, 1] by decide]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, rotStepResidues,
    one_ne_zero, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_mul, one_mul,
    automorphKeySwitchResidues, show (4 : ℕ) ≠ 0 by decide,
    show powMod 8 5 1 % 8 = 5 by decide, show powMod 8 5 2 % 8 = 1 by decide]
  rw [galoisAutomorphResidues_4_17_five_list _ (by decide) (by decide),
    galoisAutomorphResidues_4_17_five_list _ (by decide) (by decide),
    galoisAutomorphResidues_4_17_one_list _ (by decide) (by decide),
    galoisAutomorphResidues_4_17_one_list _ (by decide) (by decide)]
  decide

-- W1b: non-degenerate `totalSumsCt` (`m = 2, d = 4, q = 17, k = 2, b = 3, ℓ = 2`).
private example :
    ctResidues (totalSumsCt 3 2 ![witBSGSBaby1, witBSGSGiant1] witBSGSCt) =
      ([8, 16, 2, 10], [6, 1, 10, 1]) := by
  have hb1 : kskResidues witBSGSBaby1 =
      [([2, 3, 1, 0], [6, 2, 0, 4]), ([1, 4, 2, 3], [0, 5, 3, 2])] := by decide
  have hg1 : kskResidues witBSGSGiant1 =
      [([4, 2, 0, 1], [1, 3, 4, 2]), ([2, 1, 5, 0], [3, 2, 1, 5])] := by decide
  have hct : ctResidues witBSGSCt = ([3, 5, 7, 11], [2, 13, 1, 6]) := by decide
  rw [← totalSumsCtResidues_eq (hq := fun _ => by decide)]
  rw [show kskFamilyResidues ![witBSGSBaby1, witBSGSGiant1] =
      [kskResidues witBSGSBaby1, kskResidues witBSGSGiant1] by decide, hb1, hg1, hct,
    show (2 ^ 2 : ℕ) = 4 by decide]
  dsimp only [totalSumsCtResidues]
  simp only [List.foldl_cons, List.foldl_nil, automorphKeySwitchResidues,
    show (17 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte,
    show (5 : ℕ) % 8 = 5 by decide, show (5 * 5 : ℕ) % 8 = 1 by decide]
  rw [galoisAutomorphResidues_4_17_five_list _ (by decide) (by decide),
    galoisAutomorphResidues_4_17_five_list _ (by decide) (by decide),
    galoisAutomorphResidues_4_17_one_list _ (by decide) (by decide),
    galoisAutomorphResidues_4_17_one_list _ (by decide) (by decide)]
  decide

-- W2: closed `0`-binder boundaries (`r = 0`, `n₂ = 0`, `n₁ = 0`, `k = 0` at `q = 0`, plus
-- `m = 0`, `q = 1`, `b = 0`, `ℓ = 0`, and `d = 0`, `ℓ = 0`) and concrete `≠` separations backing
-- every `0 < q` guard.
private example :
    let ct0 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let ct1 : Ciphertext (2 ^ 0) 0 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩
    let emptyKsk : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let oneKsk : Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun _ => emptyKsk
    let unitKsk : KeySwitchKey (2 ^ 0) 0 1 := ⟨![⟨Negacyclic.ofCoeffs ![1],
      Negacyclic.ofCoeffs ![0]⟩]⟩
    let unitOneKsk : Fin 1 → KeySwitchKey (2 ^ 0) 0 1 := fun _ => unitKsk
    let negDiag : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) :=
      fun _ _ => Negacyclic.ofCoeffs ![-1]
    rotStepResidues 1 0 0 0 0 [] ([1], [0]) = ctResidues (rotStep 0 0 0 emptyKsk ct0) ∧
    bsgsDiagResidues 1 0 0 0 [[]] [] [] ([1], [0]) =
      ctResidues (bsgsDiag 0 0 1 0 oneKsk Fin.elim0 Fin.elim0 ct0) ∧
    bsgsDiagResidues 1 0 0 0 [] [[]] [] ([1], [0]) =
      ctResidues (bsgsDiag 0 0 0 1 Fin.elim0 oneKsk (fun _ => Fin.elim0) ct0) ∧
    totalSumsCtResidues 1 0 0 0 [] ([1], [0]) =
      ctResidues (totalSumsCt 0 0 (Fin.elim0 : Fin 0 → KeySwitchKey 1 0 0) ct0) ∧
    rotStepResidues 1 1 0 0 1 [] ([0], [0]) = ([0], [0]) ∧
    totalSumsCtResidues 0 17 3 0 [] ([3], [5]) = ([3], [5]) ∧
    rotStepResidues 1 0 2 1 1 [([1], [0])] ([1], [0]) ≠ ctResidues (rotStep 2 1 1 unitKsk ct0) ∧
    bsgsDiagResidues 1 0 2 0 [[]] [[]] [[[-1]]] ([0], [1]) ≠
      ctResidues (bsgsDiag 2 0 1 1 oneKsk oneKsk negDiag ct1) ∧
    totalSumsCtResidues 1 0 2 1 [[([1], [0])]] ([1], [0]) ≠
      ctResidues (totalSumsCt 2 1 unitOneKsk ct0) := by
  intro ct0 ct1 emptyKsk oneKsk unitKsk unitOneKsk negDiag
  refine ⟨rotStepResidues_eq 0 0 (by simp) emptyKsk ct0,
    bsgsDiagResidues_eq 0 (by simp) oneKsk Fin.elim0 Fin.elim0 ct0,
    bsgsDiagResidues_eq 0 (by simp) Fin.elim0 oneKsk (fun _ => Fin.elim0) ct0,
    totalSumsCtResidues_eq 0 (by simp) (Fin.elim0 : Fin 0 → KeySwitchKey 1 0 0) ct0,
    ?_, by decide, ?_, ?_, ?_⟩
  · have h := rotStepResidues_eq (m := 0) (q := 1) (ℓ := 0) 0 1 (fun _ => by decide)
      ⟨Fin.elim0⟩ ⟨0, 0⟩
    have hz : ∀ z : ZMod 1, z.val = 0 := fun z => Nat.lt_one_iff.mp (ZMod.val_lt z)
    simpa [kskResidues, ctResidues, polyResidues, hz] using h
  · intro h
    have hm := congrArg Prod.fst h
    have hrhs : (ctResidues (rotStep 2 1 1 unitKsk ct0)).1 = [1] := by
      simp only [rotStep, one_ne_zero, ↓reduceIte, automorphKeySwitch, keySwitch, keySwitchWith,
        Ciphertext.mapAut, polyDecomp, castPoly, ctResidues, polyResidues, unitKsk, ct0,
        Nat.pow_zero, Fin.sum_univ_one]
      decide
    rw [hrhs] at hm
    have hsub (ys : List ℕ) (he : subResidues 0 [0] ys = [1]) : False := by
      obtain ⟨⟨a, b⟩, hz, _⟩ := by
        simpa only [subResidues, List.map_eq_singleton_iff, Int.emod_zero] using he
      have ha : a ∈ ([0] : List ℕ) := (List.of_mem_zip (hz.symm ▸ List.mem_singleton_self _)).1
      simp only [List.mem_singleton] at ha
      subst ha
      omega
    exact hsub _ hm
  · intro h
    have hb := congrArg Prod.snd h
    have hlhs : (bsgsDiagResidues 1 0 2 0 [[]] [[]] [[[-1]]] ([0], [1])).2 = [0] := by decide
    have hrhs : (ctResidues (bsgsDiag 2 0 1 1 oneKsk oneKsk negDiag ct1)).2 = [1] := by
      simp only [bsgsDiag, rotStep, Ciphertext.mulConst, ctResidues, polyResidues, negDiag, ct1,
        castPoly, Nat.pow_zero, Fin.sum_univ_one, Fin.val_zero, zero_mul, ↓reduceIte]
      decide
    rw [hlhs, hrhs] at hb
    exact absurd hb (by decide)
  · intro h
    have hm := congrArg Prod.fst h
    have hlhs : (totalSumsCtResidues 1 0 2 1 [[([1], [0])]] ([1], [0])).1 = [1] := rfl
    have hrhs : (ctResidues (totalSumsCt 2 1 unitOneKsk ct0)).1 = [0] := by
      simp only [totalSumsCt, rotStep, automorphKeySwitch, keySwitch, keySwitchWith,
        materializeCiphertext_eq, polyDecomp, Ciphertext.mapAut, castPoly, ctResidues,
        polyResidues, unitOneKsk, unitKsk, ct0, Nat.pow_zero, Fin.sum_univ_one]
      decide
    rw [hlhs, hrhs] at hm
    exact absurd hm (by decide)

-- Concrete `q = 0` separations backing the `0 < q` guards on `foldl_addResidues_eq`,
-- `intResidues_castPoly`, and `foldl_addResidues_ctOfFn` (`d = 1`).
private example :
    let pPos : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![1]
    let pNeg : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![-1]
    let f2 : Fin 2 → Ciphertext 1 0 := ![⟨pPos, 0⟩, ⟨pNeg, 0⟩]
    ([pPos].map fun p => polyResidues p.coeffs).foldl (addResidues 0)
        (polyResidues pNeg.coeffs) ≠ polyResidues (pNeg + [pPos].sum).coeffs ∧
      (List.ofFn (Negacyclic.ofCoeffs ![-1] : Negacyclic ℤ 1).coeffs).map
          (fun c => (c % (0 : ℤ)).toNat) ≠
        polyResidues (castPoly (q := 0) (Negacyclic.ofCoeffs ![-1] : Negacyclic ℤ 1)).coeffs ∧
      (((List.ofFn fun i => ctResidues (f2 i)).map Prod.fst).foldl (addResidues 0)
          (List.replicate 1 0),
        ((List.ofFn fun i => ctResidues (f2 i)).map Prod.snd).foldl (addResidues 0)
          (List.replicate 1 0)) ≠
        ctResidues ⟨∑ i : Fin 2, (f2 i).mask, ∑ i : Fin 2, (f2 i).body⟩ := by
  decide

end Cslib.Crypto.RLWE
