/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Automorphic
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Automorphic TFHE Blind Rotation and PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the two-automorphism-
key blind rotation and general-secret programmable bootstrapping pipeline in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Automorphic.lean`:

1. **Key encoding and residue projection** (`encAutBootKeyResidues`, `autBootKeyResidues`): reuses
   `encBKResidues`, `bkResidues`, `encKeySwitchKeyResidues`, and `kskResidues` for the bundle
   `(bk, ak5, akNeg)`.
2. **Odd-mask modulus switching** (`roundOddResidue`, `lweModSwitchOddResidues`): reuses
   `Cslib.Crypto.valMinAbsResidue` and `ZMod.modulusSwitchResidue` with binary `encNat` parameters,
   agreeing with `roundOdd` and `lweModSwitchOdd` unconditionally for all moduli `Q, q : ℕ`.
3. **Bucket accumulation and coset-walk blind rotation** (`mulBucketResidues`,
   `autBlindRotateResidues`): reuses `rgswExternalProductResidues`, `galoisAutomorphResidues`,
   `automorphKeySwitchResidues`, `ctMonomialMulResidues`, and `Turing.MultiTapeTM.powMod` for the
   negative and positive coset targets modulo `2 * d`, keeping `encUnary` strictly on ring degree
   `d` and failing closed at `q = 0`.
4. **End-to-end automorphic PBS** (`autPBSResidues`): composes `lweModSwitchOddResidues`,
   `autBlindRotateResidues`, `sampleExtractResidues`, and `lweKeySwitchResidues`, deriving input
   dimension `n` from `ct_in.1.length` so every scalar parameter except `d` is binary `encNat`.

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses for `roundOdd`, `lweModSwitchOdd`, `mulBucket`, `autBlindRotate`, and `autPBS`. Only
ring degree `d` uses unary `encUnary`; `Q`, `q`, `b_g`, `b_ak`, `b_ks`, `ℓ_g`, `ℓ_ak`, `ℓ_ks`, `x`,
`target`, and `b` all use binary `encNat`. Windowed automorphism keys, noise sampling, sub-Gaussian
tails, and computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encAutBootKeyResidues`: pair-framed binary residue encoding for
  `(bk, (ak5, akNeg))`.
* `Cslib.Crypto.RLWE.TFHE.autBootKeyResidues`: canonical residue projection of `AutBootKey`.
* `Cslib.Crypto.RLWE.TFHE.roundOddResidue`, `Cslib.Crypto.RLWE.TFHE.lweModSwitchOddResidues`:
  native odd-residue rounding and scalar LWE odd-mask modulus switching.
* `Cslib.Crypto.RLWE.TFHE.mulBucketResidues`: native RGSW bucket accumulation over `bk.zip a`.
* `Cslib.Crypto.RLWE.TFHE.autBlindRotateResidues`: native two-automorphism-key coset-walk blind
  rotation with `powMod` coset targets.
* `Cslib.Crypto.RLWE.TFHE.autPBSResidues`: native end-to-end automorphic programmable
  bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.roundOddResidue_eq`, `Cslib.Crypto.RLWE.TFHE.lweModSwitchOddResidues_eq`:
  unconditional agreement with `roundOdd` and `lweModSwitchOdd` for all `Q, q : ℕ`.
* `Cslib.Crypto.RLWE.TFHE.mulBucketResidues_eq`: agreement with `mulBucket` whenever
  `(∃ i : Fin n, a i = target) → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.autBlindRotateResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.autPBSResidues_eq`: agreement with `autBlindRotate` and `autPBS` under
  `[NeZero q]`.
* `Cslib.Crypto.RLWE.TFHE.mulBucketResidues_bounds`,
  `Cslib.Crypto.RLWE.TFHE.automorphKeySwitchResidues_bounds`: output length and residue range
  bounds for `mulBucketResidues` (unconditional) and `automorphKeySwitchResidues`
  (`d ≠ 0 → q ≠ 0`).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_roundOddResidue`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweModSwitchOddResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_mulBucketResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_autBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_autPBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses (unary `d` only where polynomial-degree loops occur;
  all other scalar parameters binary `encNat`).

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Key Encoding and Native Automorphic Operations -/

/-- Pair-framed binary residue encoding of an automorphic bootstrapping key `(bk, (ak5, akNeg))`,
reusing `encBKResidues` and `encKeySwitchKeyResidues`. -/
abbrev encAutBootKeyResidues :
    (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) ↪ List Bool :=
  encProd encBKResidues (encProd encKeySwitchKeyResidues encKeySwitchKeyResidues)

/-- Canonical residue projection `(bkResidues abk.bk, (kskResidues abk.ak5, kskResidues abk.akNeg))`
of an `AutBootKey`. -/
@[expose] def autBootKeyResidues {m q ℓ_g ℓ_ak n : ℕ} (abk : AutBootKey m q ℓ_g ℓ_ak n) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :=
  (bkResidues abk.bk, (kskResidues abk.ak5, kskResidues abk.akNeg))

/-- Native odd-residue rounding mapping `x % q = 0` to `0` and nonzero residues to
`(2 * ⌊(Q * valMinAbsResidue q (x % q)) / (2 * q)⌋ + 1) mod Q`. -/
@[expose] def roundOddResidue (Q q x : ℕ) : ℕ :=
  if x % q = 0 then 0
  else ((2 * (((Q : ℤ) * valMinAbsResidue q (x % q)) / (2 * (q : ℤ))) + 1) % (Q : ℤ)).toNat

/-- Native scalar LWE odd-mask modulus switching from `q` to `Q`, applying `roundOddResidue` to
each mask entry and `ZMod.modulusSwitchResidue` to the body. -/
@[expose] def lweModSwitchOddResidues (Q q : ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  (ct.1.map fun x => roundOddResidue Q q x, ZMod.modulusSwitchResidue q Q (ct.2 : ℤ))

/-- Native RGSW bucket accumulation over `bk.zip a`, multiplying in `p.1` whenever `p.2 = target`.
Returns `acc` unchanged when `q = 0` so the fold accumulator stays unconditionally bounded. -/
@[expose] def mulBucketResidues (d q b_g ℓ_g : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (target : ℕ) (acc : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if q = 0 then acc
  else
    (bk.zip a).foldl
      (fun c p => if p.2 = target then rgswExternalProductResidues d q b_g ℓ_g p.1 c else c)
      acc

/-- Native two-automorphism-key coset-walk blind rotation over degree-`d` residue lists, using
`powMod` to compute negative and positive coset targets modulo `2 * d`. Returns `([], [])` when
`q = 0` (no modular reduction at `q = 0`, so failing closed keeps the polynomial-time bound
unconditional). -/
@[expose] def autBlindRotateResidues (d q b_g b_ak ℓ_g ℓ_ak : ℕ)
    (abk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let (bk, ak5, akNeg) := abk
    let h := d / 2
    let m2 := 2 * d
    let acc₀ := (List.replicate d 0, padResidues d q (galoisAutomorphResidues d q (m2 - 1) tv))
    let acc₁ := (List.range h).foldl
      (fun acc r =>
        let target := (m2 - powMod m2 5 (h - r)) % m2
        automorphKeySwitchResidues d q b_ak ℓ_ak 5 ak5
          (mulBucketResidues d q b_g ℓ_g bk a target acc))
      acc₀
    let acc₂ := automorphKeySwitchResidues d q b_ak ℓ_ak (m2 - 1) akNeg acc₁
    let acc₃ := (List.range h).foldl
      (fun acc r =>
        let target := powMod m2 5 (h - 1 - r)
        mulBucketResidues d q b_g ℓ_g bk a target
          (automorphKeySwitchResidues d q b_ak ℓ_ak 5 ak5 acc))
      acc₂
    ctMonomialMulResidues d q (if d = 0 then 0 else m2 - b % m2) acc₃

/-- Native end-to-end automorphic TFHE programmable bootstrapping: `lweModSwitchOddResidues` to
`2 * d`, `autBlindRotateResidues` on `tv`, `sampleExtractResidues`, and `lweKeySwitchResidues` to
output dimension `ct_in.1.length`. -/
@[expose] def autPBSResidues (d q b_g b_ak b_ks ℓ_g ℓ_ak ℓ_ks : ℕ)
    (abk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct_in : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchOddResidues (2 * d) q ct_in
  let acc := autBlindRotateResidues d q b_g b_ak ℓ_g ℓ_ak abk ct_ms.1 ct_ms.2 tv
  lweKeySwitchResidues d ct_in.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 2. Exact Semantic Equivalences -/

/-- `roundOddResidue` agrees with `roundOdd` unconditionally for all moduli `Q, q : ℕ`
(including `Q = 0` and `q = 0`). -/
theorem roundOddResidue_eq {Q q : ℕ} (x : ZMod q) :
    roundOddResidue Q q x.val = (roundOdd Q x).val := by
  have hcast : (((2 * (((Q : ℤ) * x.valMinAbs) / (2 * (q : ℤ))) + 1 : ℤ) % (Q : ℤ)).toNat) =
      ((2 * (((Q : ℤ) * x.valMinAbs) / (2 * (q : ℤ))) + 1 : ℤ) : ZMod Q).val := by
    cases Q with
    | zero =>
      simp
    | succ Q =>
      exact ZMod.toNat_emod_eq_val _
  by_cases hx : x = 0
  · subst hx
    simp [roundOddResidue, roundOdd]
  · cases q with
    | zero =>
      have hv : x.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hx
      rw [roundOddResidue, Nat.mod_zero, ite_eq_right hv, roundOdd, ite_eq_right hx]
      simp only [Nat.cast_zero, mul_zero, Int.ediv_zero, zero_add]
      cases Q with
      | zero => simp
      | succ Q => exact ZMod.toNat_emod_eq_val 1
    | succ q =>
      have hv : x.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hx
      have hmod : x.val % (q + 1) = x.val := Nat.mod_eq_of_lt (ZMod.val_lt x)
      rw [roundOddResidue, hmod, ite_eq_right hv, valMinAbsResidue_val, roundOdd,
        ite_eq_right hx]
      exact hcast

/-- `lweModSwitchOddResidues` agrees with `lweModSwitchOdd` unconditionally for all `n, Q, q : ℕ`
(including `Q = 0` and `q = 0`). -/
theorem lweModSwitchOddResidues_eq {n Q q : ℕ} (ct : LWECiphertext n q) :
    lweModSwitchOddResidues Q q (lweCtResidues ct) = lweCtResidues (lweModSwitchOdd Q ct) := by
  apply Prod.ext
  · simp only [lweModSwitchOddResidues, lweCtResidues, polyResidues, List.map_ofFn,
      lweModSwitchOdd, Function.comp_def, roundOddResidue_eq]
  · rw [lweModSwitchOddResidues, lweCtResidues, lweCtResidues, lweModSwitchOdd]
    exact Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq q Q ct.body

/-- `mulBucketResidues` agrees with `mulBucket` whenever `(∃ i : Fin n, a i = target) → 0 < q`. -/
theorem mulBucketResidues_eq {m q ℓ_g n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (a : Fin n → ZMod (2 * 2 ^ m)) (target : ZMod (2 * 2 ^ m))
    (hq : (∃ i : Fin n, a i = target) → 0 < q)
    (acc : Ciphertext (2 ^ m) q) :
    mulBucketResidues (2 ^ m) q b_g ℓ_g (bkResidues bk) (polyResidues a) target.val
        (ctResidues acc) =
      ctResidues (mulBucket b_g bk a target acc) := by
  have hzip : (bkResidues bk).zip (polyResidues a) =
      List.ofFn fun i : Fin n => (rgswResidues (bk i), (a i).val) :=
    List.ext_getElem (by simp [bkResidues, polyResidues]) fun _ _ _ => by
      simp [bkResidues, polyResidues]
  by_cases hq0 : q = 0
  · subst hq0
    have hno : ∀ i : Fin n, a i ≠ target := fun i hi => (hq ⟨i, hi⟩).ne' rfl
    rw [mulBucketResidues, ite_eq_left rfl]
    clear hq hzip
    induction n with
    | zero => simp [mulBucket]
    | succ k ih =>
      rw [mulBucket, Fin.foldl_succ_last, ite_eq_right (hno (Fin.last k))]
      exact ih (Fin.init a) (Fin.init bk) (fun i => hno i.castSucc)
  · have : NeZero q := ⟨hq0⟩
    rw [mulBucketResidues, ite_eq_right hq0, hzip]
    clear hq hzip hq0
    induction n with
    | zero => simp [mulBucket]
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, mulBucket, Fin.foldl_succ_last]
      have hprev : List.foldl
          (fun c p => if p.2 = target.val then rgswExternalProductResidues (2 ^ m) q b_g ℓ_g p.1 c
            else c) (ctResidues acc)
          (List.ofFn fun i : Fin k => (rgswResidues (bk i.castSucc), (a i.castSucc).val)) =
          ctResidues (Fin.foldl k
            (fun c i => if a i.castSucc = target then rgswExternalProduct b_g ℓ_g (bk i.castSucc) c
              else c) acc) := ih (Fin.init bk) (Fin.init a)
      rw [hprev]
      by_cases hmatch : a (Fin.last k) = target
      · simp only [hmatch, ↓reduceIte, rgswExternalProductResidues_eq]
      · have hne : (a (Fin.last k)).val ≠ target.val := fun h =>
          hmatch (ZMod.val_injective (2 * 2 ^ m) h)
        simp only [hmatch, hne, ↓reduceIte]

private theorem foldl_range_fin_eq {α β : Type*} (h : ℕ)
    (stepR : β → ℕ → β) (stepS : α → Fin h → α) (proj : α → β)
    (hstep : ∀ acc r, stepR (proj acc) r.val = proj (stepS acc r)) (init : α) :
    (List.range h).foldl stepR (proj init) = proj (Fin.foldl h stepS init) := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.foldl_succ_last,
      ih (fun acc r => stepS acc r.castSucc) (fun acc r => hstep acc r.castSucc)]
    exact hstep _ (Fin.last k)

/-- `autBlindRotateResidues` agrees with `autBlindRotate` on canonical residue representations
whenever `[NeZero q]`. -/
theorem autBlindRotateResidues_eq {m q ℓ_g ℓ_ak n : ℕ} [NeZero q] (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) :
    autBlindRotateResidues (2 ^ m) q b_g b_ak ℓ_g ℓ_ak (autBootKeyResidues abk)
        (polyResidues a) b.val (polyResidues tv.coeffs) =
      ctResidues (autBlindRotate b_g b_ak abk a b tv) := by
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  have hpm (r : ℕ) : powMod (2 * 2 ^ m) 5 r = ((5 : ZMod (2 * 2 ^ m)) ^ r).val := by
    rw [powMod_of_ne_zero (by positivity), show (5 : ZMod (2 * 2 ^ m)) ^ r =
      ((5 ^ r : ℕ) : ZMod (2 * 2 ^ m)) by simp, ZMod.val_natCast]
  have hb : (if 2 ^ m = 0 then 0 else 2 * 2 ^ m - b.val % (2 * 2 ^ m)) = 2 * 2 ^ m - b.val := by
    simp [Nat.mod_eq_of_lt (ZMod.val_lt b)]
  rw [autBlindRotateResidues, ite_eq_right (NeZero.ne q), autBlindRotate_eq]
  dsimp only [autBootKeyResidues]
  rw [hb, ← polyResidues_zero (d := 2 ^ m) (q := q), ← Negacyclic.coeffs_zero,
    galoisAutomorphResidues_polyResidues (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m),
    padResidues_eq_polyResidues, decodePolyResidues_polyResidues, Negacyclic.ofCoeffs_coeffs]
  have h1 := foldl_range_fin_eq (2 ^ m / 2)
    (fun acc r => automorphKeySwitchResidues (2 ^ m) q b_ak ℓ_ak 5 (kskResidues abk.ak5)
      (mulBucketResidues (2 ^ m) q b_g ℓ_g (bkResidues abk.bk) (polyResidues a)
        ((2 * 2 ^ m - powMod (2 * 2 ^ m) 5 (2 ^ m / 2 - r)) % (2 * 2 ^ m)) acc))
    (fun acc r => automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5
      (mulBucket b_g abk.bk a (-((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - r.val))) acc))
    ctResidues (fun _ _ => by
      rw [hpm, ← ZMod.neg_val', mulBucketResidues_eq b_g abk.bk a _ (fun _ => NeZero.pos q),
        automorphKeySwitchResidues_eq b_ak 5 odd_five])
    ⟨0, galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv⟩
  have h2 := foldl_range_fin_eq (2 ^ m / 2)
    (fun acc r => mulBucketResidues (2 ^ m) q b_g ℓ_g (bkResidues abk.bk) (polyResidues a)
      (powMod (2 * 2 ^ m) 5 (2 ^ m / 2 - 1 - r))
      (automorphKeySwitchResidues (2 ^ m) q b_ak ℓ_ak 5 (kskResidues abk.ak5) acc))
    (fun acc r => mulBucket b_g abk.bk a ((5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2 - 1 - r.val))
      (automorphKeySwitch b_ak ℓ_ak 5 odd_five abk.ak5 acc))
    ctResidues (fun _ _ => by
      rw [hpm, automorphKeySwitchResidues_eq b_ak 5 odd_five,
        mulBucketResidues_eq b_g abk.bk a _ (fun _ => NeZero.pos q)])
  change ctMonomialMulResidues _ _ _ (List.foldl _ (automorphKeySwitchResidues _ _ _ _ _ _
    (List.foldl _ (ctResidues ⟨0, _⟩) _)) _) = _
  rw [h1, automorphKeySwitchResidues_eq b_ak (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m),
    h2, ctMonomialMulResidues_eq]

/-- `autPBSResidues` agrees with `autPBS` on canonical residue representations under
`[NeZero q]`. -/
theorem autPBSResidues_eq {m q ℓ_g ℓ_ak ℓ_ks n : ℕ} [NeZero q] (b_g b_ak b_ks : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (ct_in : LWECiphertext n q) :
    autPBSResidues (2 ^ m) q b_g b_ak b_ks ℓ_g ℓ_ak ℓ_ks (autBootKeyResidues abk)
        (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      lweCtResidues (autPBS b_g b_ak b_ks abk ksk f ct_in) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  have hlen : (lweCtResidues ct_in).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [autPBSResidues, autPBS_eq]
  dsimp only
  rw [lweModSwitchOddResidues_eq, hlen, lweCtResidues, autBlindRotateResidues_eq,
    sampleExtractResidues_eq, lweKeySwitchResidues_eq]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `mulBucketResidues` preserves the degree-`d` length and `< q` residue bounds unconditionally
for all `q : ℕ` (including `q = 0`). -/
theorem mulBucketResidues_bounds (d q b_g ℓ_g : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (target : ℕ) (acc : List ℕ × List ℕ)
    (hacc : acc.1.length ≤ d ∧ acc.2.length ≤ d ∧
      (∀ r ∈ acc.1, r < q) ∧ (∀ r ∈ acc.2, r < q)) :
    (mulBucketResidues d q b_g ℓ_g bk a target acc).1.length ≤ d ∧
      (mulBucketResidues d q b_g ℓ_g bk a target acc).2.length ≤ d ∧
      (∀ r ∈ (mulBucketResidues d q b_g ℓ_g bk a target acc).1, r < q) ∧
      (∀ r ∈ (mulBucketResidues d q b_g ℓ_g bk a target acc).2, r < q) := by
  by_cases hq : q = 0
  · simpa only [mulBucketResidues, hq, ↓reduceIte] using hacc
  rw [mulBucketResidues, ite_eq_right hq]
  generalize bk.zip a = l
  induction l generalizing acc with
  | nil => exact hacc
  | cons p _ ih =>
    exact ih _ (by
      by_cases h : p.2 = target
      · simpa [h] using rgswExternalProductResidues_bounds d q b_g ℓ_g (fun _ => hq) p.1 acc
      · simpa [h] using hacc)

/-- `automorphKeySwitchResidues` produces residue lists of length `≤ d` with entries `< q`
whenever `d ≠ 0 → q ≠ 0`. -/
theorem automorphKeySwitchResidues_bounds (d q b_ak ℓ_ak k : ℕ) (hq : d ≠ 0 → q ≠ 0)
    (ksk : List (List ℕ × List ℕ)) (c : List ℕ × List ℕ) :
    (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).1.length ≤ d ∧
      (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).2.length ≤ d ∧
      (∀ r ∈ (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).1, r < q) ∧
      (∀ r ∈ (automorphKeySwitchResidues d q b_ak ℓ_ak k ksk c).2, r < q) := by
  by_cases hd : d = 0
  · subst hd
    simp [automorphKeySwitchResidues, keySwitchResidues, keySwitchWithResidues,
      subResidues, padResidues]
  have hp : (0 : ℤ) < q := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (hq hd))
  have h (l₁ : List ℕ) (u v : List (List ℕ)) :
      (subResidues q l₁ (negacyclicInnerResidues d q u v)).length ≤ d ∧
      ∀ r ∈ subResidues q l₁ (negacyclicInnerResidues d q u v), r < q :=
    ⟨by simp [subResidues, negacyclicInnerResidues], fun _ hr =>
      let ⟨_, _, e⟩ := List.mem_map.mp hr
      Int.ofNat_lt.mp (e ▸ (Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')).symm ▸
        Int.emod_lt_of_pos _ hp)⟩
  dsimp only [automorphKeySwitchResidues]
  exact ⟨(h _ _ _).1, (h _ _ _).1, (h _ _ _).2, (h _ _ _).2⟩

/-- `roundOddResidue` is computable in polynomial time with all parameters binary (`encNat`). -/
@[fun_prop]
theorem computableInPolyTime_roundOddResidue {α : Type} {enc : α ↪ List Bool}
    {Q q x : α → ℕ}
    (hQ : ComputableInPolyTime Q enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => roundOddResidue (Q a) (q a) (x a)) enc encNat := by
  have _ := @ComputableInPolyTime.valMinAbsResidue
  have _ := @ComputableInPolyTime.intBin_div'
  have _ := @ComputableInPolyTime.intBin_mod'
  unfold roundOddResidue
  realize_ppt

/-- `lweModSwitchOddResidues` is computable in polynomial time with binary `Q`, `q`. -/
@[fun_prop]
theorem computableInPolyTime_lweModSwitchOddResidues {α : Type} {enc : α ↪ List Bool}
    {Q q : α → ℕ} {ct : α → List ℕ × ℕ}
    (hQ : ComputableInPolyTime Q enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun a => lweModSwitchOddResidues (Q a) (q a) (ct a))
      enc encLWECtResidues := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [lweModSwitchOddResidues]

/-- `mulBucketResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`ℓ_g`, `target`. -/
@[fun_prop]
theorem computableInPolyTime_mulBucketResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ_g target : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a : α → List ℕ} {acc : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (htarget : ComputableInPolyTime target enc encNat)
    (hacc : ComputableInPolyTime acc enc encCtResidues) :
    ComputableInPolyTime
      (fun x => mulBucketResidues (d x) (q x) (b_g x) (ℓ_g x) (bk x) (a x) (target x) (acc x))
      enc encCtResidues := by
  let par (x : α) := (((d x, q x), (b_g x, ℓ_g x)), target x)
  let step (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (c : List ℕ × List ℕ)
      (entry : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ) : List ℕ × List ℕ :=
    if p.1.1.2 = 0 then c
    else if entry.2 = p.2 then rgswExternalProductResidues p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 entry.1 c
    else c
  let inv (x : α) (c : List ℕ × List ℕ) : Prop :=
    c = acc x ∨
      (c.1.length ≤ d x ∧ c.2.length ≤ d x ∧ (∀ r ∈ c.1, r < q x) ∧ (∀ r ∈ c.2, r < q x))
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB : PolyBounded (fun x => (enc x).length) (fun x => (encNat (q x)).length) :=
    hq.polyBounded_length
  have haccB : PolyBounded (fun x => (enc x).length) (fun x => (encCtResidues (acc x)).length) :=
    hacc.polyBounded_length
  have hfold : ComputableInPolyTime (fun x => ((bk x).zip (a x)).foldl (step (par x)) (acc x))
      enc encCtResidues :=
    ComputableInPolyTime.foldlWith_inv
      (encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat)) encNat)
      (encA := encProd encRGSWResidues encNat) (encL := encList (encProd encRGSWResidues encNat))
      (encB := encCtResidues) (by realize_ppt) (by realize_ppt) hacc
      (by
        dsimp only [step]
        realize_ppt) inv
      (fun _ => Or.inl rfl)
      (fun x c entry _ hinv => by
        dsimp only [inv, step, par]
        by_cases hqx : q x = 0
        · rw [ite_eq_left hqx]
          exact hinv
        · rw [ite_eq_right hqx]
          split_ifs
          · exact Or.inr
              (rgswExternalProductResidues_bounds (d x) (q x) (b_g x) (ℓ_g x)
                (fun _ => hqx) entry.1 c)
          · exact hinv)
      (size := fun x =>
        (encCtResidues (acc x)).length + (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1))
      (by growth_poly) (fun x c hinv => by
        rcases hinv with rfl | hct
        · omega
        · have := encCtResidues_length_le_of_bounds (d x) (q x) c hct
          omega)
  refine hfold.of_enc_eq fun x => congrArg encCtResidues ?_
  by_cases hqx : q x = 0
  · simp only [mulBucketResidues, step, par, hqx, ↓reduceIte]
    induction ((bk x).zip (a x)) with
    | nil => rfl
    | cons _ _ ih => exact ih
  · simp only [mulBucketResidues, step, par, hqx, ↓reduceIte]

private abbrev CosetParam : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) ×
    ((List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) × List ℕ)

private abbrev encCosetParam : CosetParam ↪ List Bool :=
  encProd
    (encProd (encProd (encProd encUnary encNat) (encProd encNat encNat)) (encProd encNat encNat))
    (encProd encAutBootKeyResidues (encList encNat))

private def cosetStep (neg : Bool) (p : CosetParam) (acc : List ℕ × List ℕ) (r : ℕ) :
    List ℕ × List ℕ :=
  if p.1.1.1.2 = 0 then ([], []) else
    let d := p.1.1.1.1
    let q := p.1.1.1.2
    let t := if neg then (2 * d - powMod (2 * d) 5 (d / 2 - r)) % (2 * d)
      else powMod (2 * d) 5 (d / 2 - 1 - r)
    if neg then
      automorphKeySwitchResidues d q p.1.1.2.2 p.1.2.2 5 p.2.1.2.1
        (mulBucketResidues d q p.1.1.2.1 p.1.2.1 p.2.1.1 p.2.2 t acc)
    else
      mulBucketResidues d q p.1.1.2.1 p.1.2.1 p.2.1.1 p.2.2 t
        (automorphKeySwitchResidues d q p.1.1.2.2 p.1.2.2 5 p.2.1.2.1 acc)

private theorem cosetTarget_polyTime (sub : Bool) :
    ComputableInPolyTime
      (fun t : (CosetParam × (List ℕ × List ℕ)) × ℕ =>
        let d := t.1.1.1.1.1.1
        if sub then (2 * d - powMod (2 * d) 5 (d / 2 - t.2)) % (2 * d)
        else powMod (2 * d) 5 (d / 2 - 1 - t.2))
      (encProd (encProd encCosetParam encCtResidues) encNat) encNat := by
  let T := (CosetParam × (List ℕ × List ℕ)) × ℕ
  let e := encProd (encProd encCosetParam encCtResidues) encNat
  have hdN : ComputableInPolyTime (fun t : T => t.1.1.1.1.1.1) e encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hpm := computableInPolyTime_powMod
    (by realize_ppt : ComputableInPolyTime (fun t : T => 2 * t.1.1.1.1.1.1) e encNat)
    (by realize_ppt : ComputableInPolyTime (fun _ : T => 5) e encNat)
    (by realize_ppt : ComputableInPolyTime
      (fun t : T => if sub then t.1.1.1.1.1.1 / 2 - t.2 else t.1.1.1.1.1.1 / 2 - 1 - t.2) e encNat)
  cases sub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpm ⊢
  · exact hpm
  · realize_ppt

private theorem cosetFold_polyTime {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ak ℓ_g ℓ_ak : α → ℕ}
    {abk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a : α → List ℕ} {init : α → List ℕ × List ℕ} (neg : Bool)
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ak : ComputableInPolyTime b_ak enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat) (hℓ_ak : ComputableInPolyTime ℓ_ak enc encNat)
    (habk : ComputableInPolyTime abk enc encAutBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hinit : ComputableInPolyTime init enc encCtResidues)
    (hinit_inv : ∀ x, (init x).1.length ≤ d x ∧ (init x).2.length ≤ d x ∧
      (∀ r ∈ (init x).1, r < q x) ∧ (∀ r ∈ (init x).2, r < q x)) :
    ComputableInPolyTime
      (fun x => (List.range (d x / 2)).foldl
        (cosetStep neg ((((d x, q x), (b_g x, b_ak x)), (ℓ_g x, ℓ_ak x)), (abk x, a x))) (init x))
      enc encCtResidues := by
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB : PolyBounded (fun x => (enc x).length) (fun x => (encNat (q x)).length) :=
    hq.polyBounded_length
  refine ComputableInPolyTime.foldlWith_inv
    (by realize_ppt : ComputableInPolyTime _ enc encCosetParam)
    (ComputableInPolyTime.range_binary' (by realize_ppt)) hinit
    (by
      have ht := cosetTarget_polyTime neg
      cases neg <;> simp only [cosetStep, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> realize_ppt)
    (fun x acc => acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
      (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)) hinit_inv
    (fun x _ _ _ _ => by
      by_cases hqx : q x = 0 <;> cases neg <;>
        simp only [cosetStep, hqx, Bool.false_eq_true, ↓reduceIte]
      · simp
      · simp
      · exact mulBucketResidues_bounds _ _ _ _ _ _ _ _
          (automorphKeySwitchResidues_bounds _ _ _ _ _ (fun _ => hqx) _ _)
      · exact automorphKeySwitchResidues_bounds _ _ _ _ _ (fun _ => hqx) _ _)
    (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) (by growth_poly)
    (fun x acc hinv => encCtResidues_length_le_of_bounds (d x) (q x) acc hinv)

/-- `autBlindRotateResidues` is computable in polynomial time with unary `d` and binary `q`,
`b_g`, `b_ak`, `ℓ_g`, `ℓ_ak`, `b`. -/
@[fun_prop]
theorem computableInPolyTime_autBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ak ℓ_g ℓ_ak b : α → ℕ}
    {abk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ak : ComputableInPolyTime b_ak enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat) (hℓ_ak : ComputableInPolyTime ℓ_ak enc encNat)
    (habk : ComputableInPolyTime abk enc encAutBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat) (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => autBlindRotateResidues (d x) (q x) (b_g x) (b_ak x) (ℓ_g x) (ℓ_ak x)
        (abk x) (a x) (b x) (tv x))
      enc encCtResidues := by
  let acc₀ (x : α) := if q x = 0 then ([], []) else
    (List.replicate (d x) 0,
      padResidues (d x) (q x) (galoisAutomorphResidues (d x) (q x) (2 * d x - 1) (tv x)))
  have hacc₁ := cosetFold_polyTime (init := acc₀) true hd hq hb_g hb_ak hℓ_g hℓ_ak habk ha
    (by dsimp only [acc₀]
        realize_ppt)
    (fun x => by
      by_cases hqx : q x = 0
      · simp [acc₀, hqx]
      · simp only [acc₀, hqx, ↓reduceIte]
        exact ⟨by simp, by simp [padResidues], by simp [Nat.pos_of_ne_zero hqx], fun _ hr =>
          let ⟨_, _, h⟩ := List.mem_map.mp hr
          h ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hqx)⟩)
  let acc₂ (x : α) := if q x = 0 then ([], []) else
    automorphKeySwitchResidues (d x) (q x) (b_ak x) (ℓ_ak x) (2 * d x - 1) (abk x).2.2
      ((List.range (d x / 2)).foldl
        (cosetStep true ((((d x, q x), (b_g x, b_ak x)), (ℓ_g x, ℓ_ak x)), (abk x, a x))) (acc₀ x))
  have hacc₂ : ComputableInPolyTime acc₂ enc encCtResidues := by
    dsimp only [acc₂]
    realize_ppt
  have hacc₃ := cosetFold_polyTime (init := acc₂) false hd hq hb_g hb_ak hℓ_g hℓ_ak habk ha hacc₂
    (fun x => by
      by_cases hqx : q x = 0
      · simp [acc₂, hqx]
      · simp only [acc₂, hqx, ↓reduceIte]
        exact automorphKeySwitchResidues_bounds _ _ _ _ _ (fun _ => hqx) _ _)
  refine (show ComputableInPolyTime (fun x => if q x = 0 then ([], []) else
      ctMonomialMulResidues (d x) (q x) (if d x = 0 then 0 else 2 * d x - b x % (2 * d x))
        ((List.range (d x / 2)).foldl
          (cosetStep false ((((d x, q x), (b_g x, b_ak x)), (ℓ_g x, ℓ_ak x)), (abk x, a x)))
          (acc₂ x))) enc encCtResidues by realize_ppt).of_enc_eq fun x => congrArg encCtResidues ?_
  by_cases hqx : q x = 0
  · simp only [autBlindRotateResidues, hqx, ↓reduceIte]
  · simp only [autBlindRotateResidues, acc₀, acc₂, hqx, ↓reduceIte]
    unfold cosetStep
    simp only [hqx, Bool.false_eq_true, ↓reduceIte]

/-- `autPBSResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`, `b_ak`,
`b_ks`, `ℓ_g`, `ℓ_ak`, `ℓ_ks`. -/
@[fun_prop]
theorem computableInPolyTime_autPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ak b_ks ℓ_g ℓ_ak ℓ_ks : α → ℕ}
    {abk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {tv : α → List ℕ} {ct_in : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ak : ComputableInPolyTime b_ak enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat)
    (hℓ_ak : ComputableInPolyTime ℓ_ak enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (habk : ComputableInPolyTime abk enc encAutBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct : ComputableInPolyTime ct_in enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => autPBSResidues (d x) (q x) (b_g x) (b_ak x) (b_ks x) (ℓ_g x) (ℓ_ak x) (ℓ_ks x)
        (abk x) (ksk x) (tv x) (ct_in x))
      enc encLWECtResidues := by
  realize_ppt [autPBSResidues]

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

-- W1: non-degenerate `autPBS` (`m = 2, d = 4, n = 1, q = 17`, non-binary integer secret
-- `s_in = ![3]`, nonzero `abk`/`ksk`/`ct_in`/LUT), verifying `autPBSResidues_eq` and pinning the
-- concrete native output `([14], 2)`.
private example :
    let p (a b c d : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let e (a b c d : ℕ) : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let s : Negacyclic (ZMod 17) 4 := p 1 2 0 1
    let s_in : Fin 1 → ℤ := ![3]
    let mkKSK (target : Negacyclic (ZMod 17) 4) (a : Fin 2 → Negacyclic (ZMod 17) 4)
        (err : Negacyclic ℤ 4) : KeySwitchKey 4 17 2 :=
      ⟨fun j => ⟨a j, a j * s + (2 ^ (j.val * 3) : ZMod 17) • target + Negacyclic.castPoly err⟩⟩
    let mkRGSW (m : Negacyclic (ZMod 17) 4) (a₀ a₁ : Fin 2 → Negacyclic (ZMod 17) 4)
        (err : Negacyclic ℤ 4) : RGSWCiphertext 4 17 2 :=
      ⟨(mkKSK (-m * s) a₀ err).entries, (mkKSK m a₁ err).entries⟩
    let abk : AutBootKey 2 17 2 2 1 :=
      ⟨![mkRGSW (negacyclicMonomial (s_in 0 : ZMod 8).val)
          (fun j => p (j.val + 1) 2 1 0) (fun j => p 2 (j.val + 1) 0 1) (e 1 0 0 0)],
       mkKSK (galoisAutomorph 5 odd_five s) (fun j => p (j.val + 2) 1 0 1) (e 0 1 0 0),
       mkKSK (galoisAutomorph 7 (odd_two_mul_two_pow_sub_one 2) s)
         (fun j => p 1 (j.val + 3) 1 0) (e 0 0 1 0)⟩
    let ksk : LWEKeySwitchKey 4 1 17 2 :=
      ⟨fun j r => ⟨![(j.val + r.val + 2 : ZMod 17)],
        ((j.val + r.val + 2 : ZMod 17) * (s_in 0 : ZMod 17)) +
          (2 ^ (r.val * 3) : ZMod 17) * s.coeffs j + 1⟩⟩
    let f : ZMod (2 * 2 ^ 2) → ZMod 17 := fun k =>
      if k.val < 4 then ((k.val + 1 : ℕ) : ZMod 17) else -((k.val - 4 + 1 : ℕ) : ZMod 17)
    let ct_in : LWECiphertext 1 17 := ⟨![5], 11⟩
    autPBSResidues (2 ^ 2) 17 3 3 3 2 2 2 (autBootKeyResidues abk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      lweCtResidues (autPBS 3 3 3 abk ksk f ct_in) ∧
    autPBSResidues (2 ^ 2) 17 3 3 3 2 2 2 (autBootKeyResidues abk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) = ([14], 2) := by
  intro p e s s_in mkKSK mkRGSW abk ksk f ct_in
  refine ⟨autPBSResidues_eq 3 3 3 abk ksk f ct_in, ?_⟩
  rw [autPBSResidues_eq 3 3 3 abk ksk f ct_in, autPBS_eq]
  have hms : lweModSwitchOdd (2 * 2 ^ 2) ct_in = ⟨![3], 5⟩ := by
    have h1 := lweModSwitchOddResidues_eq (Q := 2 * 2 ^ 2) ct_in
    have h2 : lweModSwitchOddResidues (2 * 2 ^ 2) 17 (lweCtResidues ct_in) = ([3], 5) := by decide
    rw [h2] at h1
    ext i
    · fin_cases i
      have hm := congrArg (fun p => p.1.headD 0) h1
      have hval : ((lweModSwitchOdd 8 ct_in).mask 0).val = 3 := by
        simpa [lweCtResidues, polyResidues] using hm.symm
      exact ZMod.val_injective (2 * 2 ^ 2) (hval.trans (by decide))
    · have hb := congrArg Prod.snd h1
      have hval : (lweModSwitchOdd 8 ct_in).body.val = 5 := by
        simpa [lweCtResidues] using hb.symm
      exact ZMod.val_injective (2 * 2 ^ 2) (hval.trans (by decide))
  simp only [hms, autBlindRotate_eq, lweCtResidues, lweKeySwitch_body, lweKeySwitch_mask,
    sampleExtract_body, sampleExtract_mask, mulBucket, rgswExternalProduct_eq, automorphKeySwitch,
    keySwitch, keySwitchWith, Ciphertext.mulConst, Ciphertext.mapAut, polyResidues]
  decide +kernel

-- W2: closed `0`-binder boundaries (`m = 0`, `n = 0` at `q = 0`, no-match bucket at `q = 0`,
-- `x = 0` at `q = 0`/`Q = 0`, `q = 1`, `b_g = 0`, `ℓ_g = 0`, `b_ak = 0`, `ℓ_ak = 0`) and concrete
-- `≠` separations backing the `0 < q` / `[NeZero q]` guards.
private example :
    (∀ (abk : AutBootKey 0 17 1 1 1) (a : Fin 1 → ZMod 2) (b : ZMod 2)
        (tv : Negacyclic (ZMod 17) 1),
      autBlindRotateResidues 1 17 2 2 1 1 (autBootKeyResidues abk)
          (polyResidues a) b.val (polyResidues tv.coeffs) =
        ctResidues (autBlindRotate 2 2 abk a b tv)) ∧
    (∀ (acc : Ciphertext (2 ^ 1) 0),
      mulBucketResidues (2 ^ 1) 0 2 2 (bkResidues (Fin.elim0 : Fin 0 → RGSWCiphertext (2 ^ 1) 0 2))
          (polyResidues (Fin.elim0 : Fin 0 → ZMod (2 * 2 ^ 1))) (1 : ZMod (2 * 2 ^ 1)).val
          (ctResidues acc) =
        ctResidues (mulBucket 2 (Fin.elim0 : Fin 0 → RGSWCiphertext (2 ^ 1) 0 2)
          (Fin.elim0 : Fin 0 → ZMod (2 * 2 ^ 1)) (1 : ZMod (2 * 2 ^ 1)) acc)) ∧
    (∀ (bk : Fin 1 → RGSWCiphertext (2 ^ 1) 0 2) (acc : Ciphertext (2 ^ 1) 0),
      mulBucketResidues (2 ^ 1) 0 2 2 (bkResidues bk)
          (polyResidues (![0] : Fin 1 → ZMod (2 * 2 ^ 1))) (1 : ZMod (2 * 2 ^ 1)).val
          (ctResidues acc) =
        ctResidues (mulBucket 2 bk ![0] (1 : ZMod (2 * 2 ^ 1)) acc)) ∧
    (∀ (Q q : ℕ), roundOddResidue Q q (0 : ZMod q).val = (roundOdd Q (0 : ZMod q)).val) ∧
    (roundOddResidue 8 0 3 = 1 ∧ roundOddResidue 0 17 3 = 1 ∧
      roundOddResidue 1 17 3 = 0 ∧
      mulBucketResidues 2 1 0 0 [] [] 1 ([0, 0], [0, 0]) = ([0, 0], [0, 0])) ∧
    (autBlindRotateResidues (2 ^ 0) 1 0 0 0 0
      (autBootKeyResidues (⟨Fin.elim0, ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩ : AutBootKey 0 1 0 0 0))
      (polyResidues (Fin.elim0 : Fin 0 → ZMod (2 * 2 ^ 0))) (0 : ZMod (2 * 2 ^ 0)).val
      (polyResidues (0 : Negacyclic (ZMod 1) (2 ^ 0)).coeffs) = ([0], [0])) ∧
    (let bk : Fin 1 → RGSWCiphertext (2 ^ 1) 0 1 := ![⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩]
     let acc : Ciphertext (2 ^ 1) 0 := ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩
     mulBucketResidues (2 ^ 1) 0 2 1 (bkResidues bk)
         (polyResidues (![1] : Fin 1 → ZMod (2 * 2 ^ 1))) (1 : ZMod (2 * 2 ^ 1)).val
         (ctResidues acc) ≠
       ctResidues (mulBucket 2 bk ![1] (1 : ZMod (2 * 2 ^ 1)) acc)) ∧
    (let abk : AutBootKey 0 0 1 1 0 := ⟨Fin.elim0, ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
     let tv : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs ![1]
     autBlindRotateResidues 1 0 2 2 1 1 (autBootKeyResidues abk)
         (polyResidues (Fin.elim0 : Fin 0 → ZMod (2 * 2 ^ 0))) (0 : ZMod 2).val
         (polyResidues tv.coeffs) ≠
       ctResidues (autBlindRotate 2 2 abk Fin.elim0 0 tv)) ∧
    (let abk : AutBootKey 1 0 1 1 1 :=
       ⟨![⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩], ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
     let ksk : LWEKeySwitchKey 2 1 0 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
     let f : ZMod (2 * 2 ^ 1) → ZMod 0 := fun k => if k.val < 2 then 1 else -1
     let ct_in : LWECiphertext 1 0 := ⟨![0], 0⟩
     autPBSResidues 2 0 2 2 2 1 1 1 (autBootKeyResidues abk) (lweKSKResidues ksk)
         (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) ≠
       lweCtResidues (autPBS 2 2 2 abk ksk f ct_in)) := by
  refine ⟨fun abk a b tv => autBlindRotateResidues_eq 2 2 abk a b tv,
    fun acc => mulBucketResidues_eq 2 _ _ _ (fun ⟨i, _⟩ => Fin.elim0 i) acc,
    fun bk acc => mulBucketResidues_eq 2 _ _ _ (fun ⟨i, hi⟩ => by
      fin_cases i
      exact absurd hi (by decide)) acc,
    fun Q q => roundOddResidue_eq (0 : ZMod q),
    by decide, ?_, ?_, ?_, ?_⟩
  · rw [autBlindRotateResidues_eq]
    have h0 (p : Negacyclic (ZMod 1) (2 ^ 0)) : polyResidues p.coeffs = [0] := by
      simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]
    exact Prod.ext (h0 _) (h0 _)
  · intro bk acc h
    have h1 := congrArg Prod.fst h
    simp only [mulBucketResidues, ↓reduceIte, mulBucket, Fin.foldl_succ_last, Fin.foldl_zero,
      Fin.last, ctResidues, polyResidues, bk, acc, rgswExternalProduct_eq] at h1
    have h2 : (1 : ℕ) = 0 := by
      have := congrArg List.head? h1
      simp at this
    omega
  · intro abk tv h
    have h1 := congrArg (fun p => p.1.length) h
    simp [autBlindRotateResidues, ctResidues, polyResidues] at h1
  · intro abk ksk f ct_in h
    have h2 := congrArg Prod.snd h
    have h0 : (autPBSResidues 2 0 2 2 2 1 1 1 (autBootKeyResidues abk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in)).2 = 0 := by
      simp [autPBSResidues, autBlindRotateResidues, sampleExtractResidues, sampleExtractAtResidues,
        lweKeySwitchResidues, ksk, lweKSKResidues, lweCtResidues, List.range_succ]
    have hrhs : (lweCtResidues (autPBS 2 2 2 abk ksk f ct_in)).2 = 1 := by
      rw [autPBS_eq, lweCtResidues, lweKeySwitch_body, sampleExtract_body]
      have hms : ZMod.modulusSwitch (2 * 2 ^ 1) (0 : ZMod 0) = 0 := by simp [ZMod.modulusSwitch]
      have h0_eq : (![0] : Fin 1 → ZMod 0) (Fin.last 0) = 0 := rfl
      have h1 : ¬ ((0 : ZMod (2 * 2 ^ 1)) = -((5 : ZMod (2 * 2 ^ 1)) ^ 1)) := by decide
      have h2 : ¬ ((0 : ZMod (2 * 2 ^ 1)) = (5 : ZMod (2 * 2 ^ 1)) ^ 0) := by decide
      simp only [lweModSwitchOdd, ct_in, roundOdd, hms, autBlindRotate_eq,
        show 2 ^ 1 / 2 = 1 from rfl, h0_eq, Fin.foldl_succ_last, Fin.foldl_zero,
        Fin.val_cast, Fin.val_last, abk, ksk, mulBucket, automorphKeySwitch, keySwitch,
        keySwitchWith, Ciphertext.mulConst, Ciphertext.mapAut, f, testPoly,
        Nat.sub_zero, Nat.sub_self, h1, h2, ↓reduceIte, mul_zero, sub_zero,
        Finset.sum_const_zero, ZMod.val_zero]
      rw [galoisAutomorph_comp, galoisAutomorph_comp, galoisAutomorph_comp]
      have hmod : ((5 * (2 * 2 ^ 1 - 1) * 5 * (2 * 2 ^ 1 - 1)) % (2 * 2 ^ 1)) =
          1 % (2 * 2 ^ 1) := by decide
      rw [galoisAutomorph_congr _ odd_one hmod, galoisAutomorph_one]
      have hmul : negacyclicMonomial (R := ZMod 0) (d := 2 ^ 1) (2 * 2 ^ 1) = 1 := by
        rw [← negacyclicMonomial_mod_two_mul, Nat.mod_self, negacyclicMonomial_zero]
      rw [hmul, one_mul]
      decide
    omega

end Cslib.Crypto.RLWE.TFHE
