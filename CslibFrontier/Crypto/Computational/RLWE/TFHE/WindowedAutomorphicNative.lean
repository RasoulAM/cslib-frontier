/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.AutomorphicNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.WindowedAutomorphic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Windowed Automorphic TFHE PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the windowed `w`-key
automorphic blind rotation and empty-bucket-skipping programmable bootstrapping pipeline in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/WindowedAutomorphic.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/TFHE/AutomorphicNative.lean` and
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`:

1. **Key encoding and residue projection** (`encWindowedAutBootKeyResidues`,
   `windowedAutBootKeyResidues`): reuses `encBKResidues`, `bkResidues`,
   `encKeySwitchKeyResidues`, and `kskResidues` for the bundle `(bk, (akList, akNeg))`.
2. **Active-bucket schedule and quotient/remainder jump** (`activeIndicesResidues`,
   `applyJumpResidues`): filters `List.range (d / 2)` using `Turing.MultiTapeTM.powMod` for the
   negative and positive coset targets modulo `2 * d`, and realizes each width-`w` jump of distance
   `δ` as `δ / w` full `w`-step `automorphKeySwitchResidues` calls followed by an optional
   remainder step of width `δ % w` (short-circuiting to `ct` when `w = 0 || δ = 0` and failing
   closed to `([], [])` at `q = 0` otherwise).
3. **Windowed blind rotation and PBS** (`windowedAutBlindRotateResidues`,
   `windowedAutPBSResidues`): shares a single `List.foldl` coset walker across both cosets,
   reusing `mulBucketResidues`, `automorphKeySwitchResidues`, `ctMonomialMulResidues`,
   `lweModSwitchOddResidues`, `sampleExtractResidues`, and `lweKeySwitchResidues`, deriving
   `w := wbk.2.1.length` and `n := ct_in.1.length`, and failing closed at `q = 0`.

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses for `activeIndices`, quotient/remainder jump scheduling, `windowedAutBlindRotate`, and
`windowedAutPBS`. In `computableInPolyTime_activeIndicesResidues`,
`computableInPolyTime_windowedAutBlindRotateResidues`, and
`computableInPolyTime_windowedAutPBSResidues`, only ring degree `d` uses unary `encUnary`; `q`,
`b_g`, `b_ak`, `b_ks`, `ℓ_g`, `ℓ_ak`, `ℓ_ks`, `b`, keys, lookup tables, and ciphertexts all use
binary `encNat` (with `w` and `n` derived from input list lengths). Standalone
`computableInPolyTime_applyJumpResidues` additionally encodes its loop distance `δ` in unary
`encUnary`; inside `windowedAutBlindRotateResidues`, every jump satisfies `δ ≤ d / 2 ≤ d`, so no
extra unary parameter is needed. Noise bounds, sub-Gaussian tails, and computational security
reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encWindowedAutBootKeyResidues`: pair-framed binary residue encoding for
  `(bk, (akList, akNeg))`.
* `Cslib.Crypto.RLWE.TFHE.windowedAutBootKeyResidues`: canonical residue projection of
  `WindowedAutBootKey`.
* `Cslib.Crypto.RLWE.TFHE.activeIndicesResidues`: native active-bucket index filter over
  `List.range (d / 2)` using `powMod`.
* `Cslib.Crypto.RLWE.TFHE.applyJumpResidues`: native quotient/remainder `w`-key automorphism jump.
* `Cslib.Crypto.RLWE.TFHE.walkActiveResidues`: native `List.foldl` active-bucket coset walker.
* `Cslib.Crypto.RLWE.TFHE.windowedAutBlindRotateResidues`: native windowed automorphic blind
  rotation with empty leading-bucket and empty-coset skipping.
* `Cslib.Crypto.RLWE.TFHE.windowedAutPBSResidues`: native end-to-end windowed automorphic
  programmable bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.activeIndicesResidues_eq`: unconditional agreement with `activeIndices`
  for all `m, n : ℕ` and both coset flags.
* `Cslib.Crypto.RLWE.TFHE.applyJumpResidues_eq`: agreement with `applyJump` under
  `w ≠ 0 → δ ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.walkActiveResidues_eq`: agreement with `walkActive` under `0 < q`.
* `Cslib.Crypto.RLWE.TFHE.windowedAutBlindRotateResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.windowedAutPBSResidues_eq`: agreement with `windowedAutBlindRotate` and
  `windowedAutPBS` under `0 < q` (for all `w, m, n, b_g, b_ak, b_ks, ℓ_g, ℓ_ak, ℓ_ks`).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_activeIndicesResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_applyJumpResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_walkActiveResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_windowedAutBlindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_windowedAutPBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  Advances in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], Advances in Cryptology – EUROCRYPT 2010, LNCS 6110,
  pp. 1–23, Springer, 2010.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Key Encoding and Native Windowed Automorphic Operations -/

/-- Pair-framed binary residue encoding of a windowed automorphic bootstrapping key
`(bk, (akList, akNeg))`, reusing `encBKResidues` and `encKeySwitchKeyResidues`. -/
abbrev encWindowedAutBootKeyResidues :
    (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))) ↪ List Bool :=
  encProd encBKResidues (encProd (encList encKeySwitchKeyResidues) encKeySwitchKeyResidues)

/-- Canonical residue projection `(bkResidues wbk.bk, (List.ofFn fun r => kskResidues (wbk.ak r),
kskResidues wbk.akNeg))` of a `WindowedAutBootKey`. -/
@[expose] def windowedAutBootKeyResidues {w m q ℓ_g ℓ_ak n : ℕ}
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) :=
  (bkResidues wbk.bk, (List.ofFn fun r => kskResidues (wbk.ak r), kskResidues wbk.akNeg))

/-- Native strictly ascending active-bucket filter over `List.range (d / 2)`. When `neg = true`,
targets `-5^(d / 2 - r) mod (2 * d)`; when `neg = false`, targets `5^(d / 2 - 1 - r) mod (2 * d)`.
-/
@[expose] def activeIndicesResidues (d : ℕ) (a : List ℕ) (neg : Bool) : List ℕ :=
  let h := d / 2
  let m2 := 2 * d
  (List.range h).filter fun r =>
    let t := if neg then (m2 - powMod m2 5 (h - r)) % m2 else powMod m2 5 (h - 1 - r)
    a.any (· == t)

/-- Native quotient/remainder `w`-key automorphism jump of distance `δ` (`w := ak.length`),
applying `δ / w` full width-`w` key-switches followed by an optional width-`δ % w` step. Returns
`ct` unchanged when `w = 0 || δ = 0`, and fails closed to `([], [])` at `q = 0` otherwise. -/
@[expose] def applyJumpResidues (d q b_ak ℓ_ak : ℕ)
    (ak : List (List (List ℕ × List ℕ))) (δ : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let w := ak.length
  if w = 0 || δ = 0 then ct
  else if q = 0 then ([], [])
  else
    let gFull := if d = 0 then 0 else powMod (2 * d) 5 w
    let full := (List.range (δ / w)).foldl
      (fun c _ => automorphKeySwitchResidues d q b_ak ℓ_ak gFull (ak.getD (w - 1) []) c) ct
    let rem := δ % w
    if rem = 0 then full
    else
      let gRem := if d = 0 then 0 else powMod (2 * d) 5 rem
      automorphKeySwitchResidues d q b_ak ℓ_ak gRem (ak.getD (rem - 1) []) full

/-- Native `List.foldl` coset walker over active bucket indices, failing closed to `([], [])` at
`q = 0`. When `neg = true`, targets `-5^(d / 2 - r) mod (2 * d)`; when `neg = false`, targets
`5^(d / 2 - 1 - r) mod (2 * d)`. -/
@[expose] def walkActiveResidues (neg : Bool) (d q b_g b_ak ℓ_g ℓ_ak : ℕ)
    (wbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (a : List ℕ) (endPos r₀ : ℕ) (rs : List ℕ) (init : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let (bk, akList, _) := wbk
    let target (r : ℕ) :=
      if neg then (2 * d - powMod (2 * d) 5 (d / 2 - r)) % (2 * d)
      else powMod (2 * d) 5 (d / 2 - 1 - r)
    let st := rs.foldl (fun st r =>
      let c := applyJumpResidues d q b_ak ℓ_ak akList (r - st.1) st.2
      (r, mulBucketResidues d q b_g ℓ_g bk a (target r) c)) (r₀, init)
    applyJumpResidues d q b_ak ℓ_ak akList (endPos - st.1) st.2

/-- Native windowed `w`-key automorphic blind rotation over degree-`d` residue lists with empty
leading-bucket and empty-coset skipping. Returns `([], [])` at `q = 0`. -/
@[expose] def windowedAutBlindRotateResidues (d q b_g b_ak ℓ_g ℓ_ak : ℕ)
    (wbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let (bk, akList, akNeg) := wbk
    let h := d / 2
    let m2 := 2 * d
    let negTarget (r : ℕ) := (m2 - powMod m2 5 (h - r)) % m2
    let posTarget (r : ℕ) := powMod m2 5 (h - 1 - r)
    let negs := activeIndicesResidues d a true
    let poss := activeIndicesResidues d a false
    let accNeg := match negs with
      | [] => (List.replicate d 0, padResidues d q tv)
      | r₀ :: rs =>
        let gInit := if d = 0 then 0 else powMod m2 5 r₀
        let initTv := galoisAutomorphResidues d q gInit
          (galoisAutomorphResidues d q (m2 - 1) tv)
        let acc₀ := mulBucketResidues d q b_g ℓ_g bk a (negTarget r₀)
          (List.replicate d 0, padResidues d q initTv)
        let c := walkActiveResidues true d q b_g b_ak ℓ_g ℓ_ak wbk a h r₀ rs acc₀
        automorphKeySwitchResidues d q b_ak ℓ_ak (m2 - 1) akNeg c
    let accPos := match poss with
      | [] => accNeg
      | p₀ :: ps =>
        let pre :=
          if negs.isEmpty then
            let gP := if d = 0 then 0 else powMod m2 5 (p₀ + 1)
            (List.replicate d 0, padResidues d q (galoisAutomorphResidues d q gP tv))
          else applyJumpResidues d q b_ak ℓ_ak akList (p₀ + 1) accNeg
        let acc₀ := mulBucketResidues d q b_g ℓ_g bk a (posTarget p₀) pre
        walkActiveResidues false d q b_g b_ak ℓ_g ℓ_ak wbk a (h - 1) p₀ ps acc₀
    ctMonomialMulResidues d q (if d = 0 then 0 else m2 - b % m2) accPos

/-- Native end-to-end windowed automorphic TFHE programmable bootstrapping:
`lweModSwitchOddResidues` to `2 * d`, `windowedAutBlindRotateResidues` on `tv`,
`sampleExtractResidues`, and `lweKeySwitchResidues` to output dimension `ct_in.1.length`. -/
@[expose] def windowedAutPBSResidues (d q b_g b_ak b_ks ℓ_g ℓ_ak ℓ_ks : ℕ)
    (wbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (tv : List ℕ) (ct_in : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchOddResidues (2 * d) q ct_in
  let acc := windowedAutBlindRotateResidues d q b_g b_ak ℓ_g ℓ_ak wbk ct_ms.1 ct_ms.2 tv
  lweKeySwitchResidues d ct_in.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 2. Exact Semantic Equivalences -/

private theorem powMod_five_eq_zmod_val (m e : ℕ) :
    powMod (2 * 2 ^ m) 5 e = ((5 : ZMod (2 * 2 ^ m)) ^ e).val := by
  rw [powMod_of_ne_zero (by positivity), show (5 : ZMod (2 * 2 ^ m)) ^ e =
    ((5 ^ e : ℕ) : ZMod (2 * 2 ^ m)) by simp, ZMod.val_natCast]

/-- `activeIndicesResidues` agrees with `activeIndices` unconditionally for all `m, n : ℕ` and
both coset flags (`true` for `negCosetTarget m`, `false` for `posCosetTarget m`). -/
theorem activeIndicesResidues_eq {m n : ℕ} (a : Fin n → ZMod (2 * 2 ^ m)) (neg : Bool) :
    activeIndicesResidues (2 ^ m) (polyResidues a) neg =
      activeIndices a (if neg then negCosetTarget m else posCosetTarget m) := by
  have hmem (t : ZMod (2 * 2 ^ m)) :
      (polyResidues a).any (· == t.val) = decide (∃ i : Fin n, a i = t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq, polyResidues, List.mem_ofFn]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, ZMod.val_injective (2 * 2 ^ m) h⟩,
      fun ⟨i, hi⟩ => ⟨(a i).val, ⟨i, rfl⟩, congrArg ZMod.val hi⟩⟩
  simp only [activeIndicesResidues, activeIndices]
  refine List.filter_congr fun r _ => ?_
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, posCosetTarget]
    rw [powMod_five_eq_zmod_val, hmem]
  · simp only [↓reduceIte, negCosetTarget]
    rw [powMod_five_eq_zmod_val, ← ZMod.neg_val', hmem]

/-- `applyJumpResidues` agrees with `applyJump` under `w ≠ 0 → δ ≠ 0 → 0 < q`. -/
theorem applyJumpResidues_eq {w m q ℓ_ak : ℕ} (b_ak δ : ℕ)
    (hq : w ≠ 0 → δ ≠ 0 → 0 < q)
    (ak : Fin w → KeySwitchKey (2 ^ m) q ℓ_ak) (ct : Ciphertext (2 ^ m) q) :
    applyJumpResidues (2 ^ m) q b_ak ℓ_ak (List.ofFn fun r => kskResidues (ak r)) δ
        (ctResidues ct) =
      ctResidues (applyJump w b_ak ak δ ct) := by
  rw [applyJump_eq_div_mod]
  by_cases h0 : w = 0 ∨ δ = 0
  · rcases h0 with rfl | rfl <;> simp [applyJumpResidues]
  obtain ⟨hw0, hδ0⟩ := not_or.mp h0
  have hw : 0 < w := Nat.pos_of_ne_zero hw0
  have : NeZero q := ⟨(hq hw0 hδ0).ne'⟩
  have hstep (s : ℕ) (hs : s - 1 < w) (c : Ciphertext (2 ^ m) q) :
      automorphKeySwitchResidues (2 ^ m) q b_ak ℓ_ak
        (if 2 ^ m = 0 then 0 else powMod (2 * 2 ^ m) 5 s)
        ((List.ofFn fun r => kskResidues (ak r)).getD (s - 1) []) (ctResidues c) =
      ctResidues (automorphKeySwitch b_ak ℓ_ak (5 ^ s) odd_five.pow (ak ⟨s - 1, hs⟩) c) := by
    rw [ite_eq_right (Nat.two_pow_pos m).ne', powMod_of_ne_zero (by positivity), ← Nat.powMod_def,
      List.getD_ofFn_of_lt _ hs [], automorphKeySwitchResidues_eq b_ak _ (odd_powMod_five m s)]
    simp only [automorphKeySwitch, Ciphertext.mapAut, galoisAutomorph_powMod_five]
  have hfull (k : ℕ) : (List.range k).foldl
      (fun c _ => automorphKeySwitchResidues (2 ^ m) q b_ak ℓ_ak
        (if 2 ^ m = 0 then 0 else powMod (2 * 2 ^ m) 5 w)
        ((List.ofFn fun r => kskResidues (ak r)).getD (w - 1) []) c) (ctResidues ct) =
      ctResidues (Fin.foldl k (fun x _ =>
        automorphKeySwitch b_ak ℓ_ak (5 ^ w) odd_five.pow (ak ⟨w - 1, by omega⟩) x) ct) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Fin.foldl_succ_last, ih, hstep w (by omega)]
  rw [applyJumpResidues, List.length_ofFn, ite_eq_right (by simp [hw0, hδ0]),
    ite_eq_right (NeZero.ne q), dite_eq_left hw]
  dsimp only
  rw [hfull]
  by_cases hrem : δ % w = 0
  · simp [hrem]
  · rw [ite_eq_right hrem, dite_eq_left (Nat.pos_of_ne_zero hrem)]
    exact hstep (δ % w) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt δ hw)) _

/-- `walkActiveResidues` agrees with `walkActive` on canonical residue representations whenever
`0 < q` (for both coset flags). -/
theorem walkActiveResidues_eq {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ) (hq : 0 < q) (neg : Bool)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (a : Fin n → ZMod (2 * 2 ^ m)) (endPos r₀ : ℕ) (rs : List ℕ)
    (acc : Ciphertext (2 ^ m) q) :
    walkActiveResidues neg (2 ^ m) q b_g b_ak ℓ_g ℓ_ak (windowedAutBootKeyResidues wbk)
        (polyResidues a) endPos r₀ rs (ctResidues acc) =
      ctResidues (walkActive b_g b_ak wbk.bk wbk.ak a
        (if neg then negCosetTarget m else posCosetTarget m) endPos r₀ rs acc) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  have ht (r : ℕ) : (if neg then (2 * 2 ^ m - powMod (2 * 2 ^ m) 5 (2 ^ m / 2 - r)) % (2 * 2 ^ m)
      else powMod (2 * 2 ^ m) 5 (2 ^ m / 2 - 1 - r)) =
      ((if neg then negCosetTarget m else posCosetTarget m) r).val := by
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, negCosetTarget, posCosetTarget]
    · rw [powMod_five_eq_zmod_val]
    · rw [powMod_five_eq_zmod_val, ← ZMod.neg_val']
  rw [walkActiveResidues, ite_eq_right hq.ne', walkActive_eq_foldl]
  dsimp only [windowedAutBootKeyResidues]
  suffices hfold : ∀ (l : List ℕ) (p : ℕ) (c : Ciphertext (2 ^ m) q),
      l.foldl (fun st r =>
        (r, mulBucketResidues (2 ^ m) q b_g ℓ_g (bkResidues wbk.bk) (polyResidues a)
          (if neg then (2 * 2 ^ m - powMod (2 * 2 ^ m) 5 (2 ^ m / 2 - r)) % (2 * 2 ^ m)
           else powMod (2 * 2 ^ m) 5 (2 ^ m / 2 - 1 - r))
          (applyJumpResidues (2 ^ m) q b_ak ℓ_ak (List.ofFn fun j => kskResidues (wbk.ak j))
            (r - st.1) st.2))) (p, ctResidues c) =
      let st := l.foldl (fun st r =>
        (r, mulBucket b_g wbk.bk a
          ((if neg then negCosetTarget m else posCosetTarget m) r)
          (applyJump w b_ak wbk.ak (r - st.1) st.2))) (p, c)
      (st.1, ctResidues st.2) by
    rw [hfold rs r₀ acc]
    exact applyJumpResidues_eq b_ak _ (fun _ _ => hq) wbk.ak _
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons r rs ih =>
    intro p c
    simp only [List.foldl_cons, applyJumpResidues_eq b_ak _ (fun _ _ => hq) wbk.ak c,
      ht r, mulBucketResidues_eq b_g wbk.bk a _ (fun _ => hq)]
    exact ih r _

/-- `windowedAutBlindRotateResidues` agrees with `windowedAutBlindRotate` on canonical residue
representations whenever `0 < q` (for all `w, m, n, b_g, b_ak, ℓ_g, ℓ_ak`). -/
theorem windowedAutBlindRotateResidues_eq {w m q ℓ_g ℓ_ak n : ℕ} (b_g b_ak : ℕ) (hq : 0 < q)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (a : Fin n → ZMod (2 * 2 ^ m)) (b : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) :
    windowedAutBlindRotateResidues (2 ^ m) q b_g b_ak ℓ_g ℓ_ak (windowedAutBootKeyResidues wbk)
        (polyResidues a) b.val (polyResidues tv.coeffs) =
      ctResidues (windowedAutBlindRotate b_g b_ak wbk a b tv) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  have hzero : List.replicate (2 ^ m) 0 =
      polyResidues (0 : Negacyclic (ZMod q) (2 ^ m)).coeffs := by
    rw [Negacyclic.coeffs_zero, polyResidues_zero]
  have hrot (e : ℕ) (p : Negacyclic (ZMod q) (2 ^ m)) :
      padResidues (2 ^ m) q (galoisAutomorphResidues (2 ^ m) q
        (if 2 ^ m = 0 then 0 else powMod (2 * 2 ^ m) 5 e) (polyResidues p.coeffs)) =
      polyResidues (galoisAutomorph (5 ^ e) odd_five.pow p).coeffs := by
    rw [ite_eq_right (Nat.two_pow_pos m).ne', powMod_of_ne_zero (by positivity), ← Nat.powMod_def,
      galoisAutomorphResidues_polyResidues _ (odd_powMod_five m e), padResidues_eq_polyResidues,
      decodePolyResidues_polyResidues, Negacyclic.ofCoeffs_coeffs, galoisAutomorph_powMod_five]
  have hct0 (p : Negacyclic (ZMod q) (2 ^ m)) :
      (List.replicate (2 ^ m) 0, polyResidues p.coeffs) = ctResidues ⟨0, p⟩ := Prod.ext hzero rfl
  have hb : (if 2 ^ m = 0 then 0 else 2 * 2 ^ m - b.val % (2 * 2 ^ m)) = 2 * 2 ^ m - b.val := by
    simp [Nat.mod_eq_of_lt (ZMod.val_lt b)]
  have hwalk (neg : Bool) := walkActiveResidues_eq b_g b_ak hq neg wbk a
  dsimp only [windowedAutBootKeyResidues] at hwalk
  rw [windowedAutBlindRotateResidues, ite_eq_right hq.ne', windowedAutBlindRotate_eq]
  dsimp only [windowedAutBootKeyResidues]
  simp only [← walkActive_eq_foldl]
  rw [hb, activeIndicesResidues_eq a true, activeIndicesResidues_eq a false]
  simp only [↓reduceIte, Bool.false_eq_true]
  refine (congrArg (ctMonomialMulResidues (2 ^ m) q (2 * 2 ^ m - b.val)) ?_).trans
    (ctMonomialMulResidues_eq _ _)
  cases hne : activeIndices a (negCosetTarget m) <;>
    cases activeIndices a (posCosetTarget m) <;> dsimp only
  · rw [hzero, padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
      Negacyclic.ofCoeffs_coeffs]
    rfl
  · rename_i p₀ ps
    simp only [List.isEmpty_nil, ↓reduceIte]
    rw [hrot (p₀ + 1), hct0, powMod_five_eq_zmod_val,
      mulBucketResidues_eq b_g wbk.bk a _ (fun _ => hq)]
    exact hwalk false _ p₀ ps _
  · rename_i r₀ rs
    rw [galoisAutomorphResidues_polyResidues _ (odd_two_mul_two_pow_sub_one m), hrot r₀, hct0,
      powMod_five_eq_zmod_val, ← ZMod.neg_val', mulBucketResidues_eq b_g wbk.bk a _ (fun _ => hq),
      hwalk true, automorphKeySwitchResidues_eq b_ak _ (odd_two_mul_two_pow_sub_one m)]
    rfl
  · rename_i r₀ rs p₀ ps
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [galoisAutomorphResidues_polyResidues _ (odd_two_mul_two_pow_sub_one m), hrot r₀, hct0,
      powMod_five_eq_zmod_val m (2 ^ m / 2 - r₀), ← ZMod.neg_val',
      mulBucketResidues_eq b_g wbk.bk a _ (fun _ => hq),
      hwalk true, automorphKeySwitchResidues_eq b_ak _ (odd_two_mul_two_pow_sub_one m),
      applyJumpResidues_eq b_ak _ (fun _ _ => hq) wbk.ak _,
      powMod_five_eq_zmod_val m (2 ^ m / 2 - 1 - p₀),
      mulBucketResidues_eq b_g wbk.bk a _ (fun _ => hq)]
    exact hwalk false _ p₀ ps _

/-- `windowedAutPBSResidues` agrees with `windowedAutPBS` on canonical residue representations
whenever `0 < q`. -/
theorem windowedAutPBSResidues_eq {w m q ℓ_g ℓ_ak ℓ_ks n : ℕ} (b_g b_ak b_ks : ℕ) (hq : 0 < q)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n) (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (ct_in : LWECiphertext n q) :
    windowedAutPBSResidues (2 ^ m) q b_g b_ak b_ks ℓ_g ℓ_ak ℓ_ks (windowedAutBootKeyResidues wbk)
        (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      lweCtResidues (windowedAutPBS b_g b_ak b_ks wbk ksk f ct_in) := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  have hlen : (lweCtResidues ct_in).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [windowedAutPBSResidues, windowedAutPBS_eq]
  dsimp only
  rw [lweModSwitchOddResidues_eq, hlen, lweCtResidues, windowedAutBlindRotateResidues_eq _ _ hq,
    sampleExtractResidues_eq, lweKeySwitchResidues_eq]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

private theorem applyJumpResidues_bounds (d q b_ak ℓ_ak : ℕ)
    (ak : List (List (List ℕ × List ℕ))) (δ : ℕ) (ct : List ℕ × List ℕ)
    (hct : ct.1.length ≤ d ∧ ct.2.length ≤ d ∧ (∀ r ∈ ct.1, r < q) ∧ (∀ r ∈ ct.2, r < q)) :
    (applyJumpResidues d q b_ak ℓ_ak ak δ ct).1.length ≤ d ∧
      (applyJumpResidues d q b_ak ℓ_ak ak δ ct).2.length ≤ d ∧
      (∀ r ∈ (applyJumpResidues d q b_ak ℓ_ak ak δ ct).1, r < q) ∧
      (∀ r ∈ (applyJumpResidues d q b_ak ℓ_ak ak δ ct).2, r < q) := by
  unfold applyJumpResidues
  dsimp only
  by_cases h0 : ak.length = 0 ∨ δ = 0
  · rcases h0 with h | h <;> simpa [h] using hct
  rcases not_or.mp h0 with ⟨h1, h2⟩
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hq : q = 0
  · simp [hq]
  simp only [hq, ↓reduceIte]
  by_cases hrem : δ % ak.length = 0
  · rw [ite_eq_left hrem]
    induction δ / ak.length with
    | zero => exact hct
    | succ _ _ =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact automorphKeySwitchResidues_bounds d q b_ak ℓ_ak _ (fun _ => hq) _ _
  · rw [ite_eq_right hrem]
    exact automorphKeySwitchResidues_bounds d q b_ak ℓ_ak _ (fun _ => hq) _ _

private theorem powMod_five_polyTime {α : Type} {enc : α ↪ List Bool} {M e : α → ℕ}
    (hM : ComputableInPolyTime M enc encNat) (he : ComputableInPolyTime e enc encNat) :
    ComputableInPolyTime (fun x => powMod (M x) 5 (e x)) enc encNat :=
  computableInPolyTime_powMod hM (ComputableInPolyTime.const 5) he

private theorem powMod_five_unary_polyTime {α : Type} {enc : α ↪ List Bool} {d e : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (he : ComputableInPolyTime e enc encNat) :
    ComputableInPolyTime (fun x => if d x = 0 then 0 else powMod (2 * d x) 5 (e x))
      enc encUnary := by
  have _ := ComputableInPolyTime.unary_to_binary.comp hd
  have _ := powMod_five_polyTime (by realize_ppt : ComputableInPolyTime (fun x => 2 * d x) _ _) he
  refine ComputableInPolyTime.binary_to_unary_bounded (by realize_ppt)
    (by realize_ppt : ComputableInPolyTime (fun x => 2 * d x) enc encUnary) fun x =>
    if h : d x = 0 then by simp [h]
    else by simpa [h, powMod_of_ne_zero (by omega : 2 * d x ≠ 0)] using
      (Nat.mod_lt _ (by omega : 0 < 2 * d x)).le

/-- `activeIndicesResidues` is computable in polynomial time with unary `d` and binary `a`,
`neg`. -/
@[fun_prop]
theorem computableInPolyTime_activeIndicesResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {a : α → List ℕ} {neg : α → Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hneg : ComputableInPolyTime neg enc encBool) :
    ComputableInPolyTime (fun x => activeIndicesResidues (d x) (a x) (neg x))
      enc (encList encNat) := by
  have hdN := ComputableInPolyTime.unary_to_binary.comp hd
  have hhalf : ComputableInPolyTime (fun x => d x / 2) enc encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded (by realize_ppt) hd (fun _ => Nat.div_le_self _ _)
  have hrange : ComputableInPolyTime (fun x => List.range (d x / 2)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary' hhalf
  have htest : ComputableInPolyTime
      (fun t : α × ℕ =>
        let target := if neg t.1 then
          (2 * d t.1 - powMod (2 * d t.1) 5 (d t.1 / 2 - t.2)) % (2 * d t.1)
        else powMod (2 * d t.1) 5 (d t.1 / 2 - 1 - t.2)
        (a t.1).any (· == target))
      (encProd enc encNat) encBool := by
    have h1 : ComputableInPolyTime
        (fun t : α × ℕ => powMod (2 * d t.1) 5 (d t.1 / 2 - t.2))
        (encProd enc encNat) encNat :=
      powMod_five_polyTime (by realize_ppt) (by realize_ppt)
    have h2 : ComputableInPolyTime
        (fun t : α × ℕ => powMod (2 * d t.1) 5 (d t.1 / 2 - 1 - t.2))
        (encProd enc encNat) encNat :=
      powMod_five_polyTime (by realize_ppt) (by realize_ppt)
    have ht : ComputableInPolyTime
        (fun t : α × ℕ =>
          if neg t.1 then
            (2 * d t.1 - powMod (2 * d t.1) 5 (d t.1 / 2 - t.2)) % (2 * d t.1)
          else powMod (2 * d t.1) 5 (d t.1 / 2 - 1 - t.2))
        (encProd enc encNat) encNat := by
      realize_ppt
    exact ComputableInPolyTime.anyWithInput
      (ha.comp (ComputableInPolyTime.fst enc encNat))
      (by realize_ppt : ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ => p.2 ==
          if neg p.1.1 then
            (2 * d p.1.1 - powMod (2 * d p.1.1) 5 (d p.1.1 / 2 - p.1.2)) % (2 * d p.1.1)
          else powMod (2 * d p.1.1) 5 (d p.1.1 / 2 - 1 - p.1.2))
        (encProd (encProd enc encNat) encNat) encBool)
  exact ComputableInPolyTime.filterWithInput hrange htest

/-- `applyJumpResidues` is computable in polynomial time with unary `d` and unary jump distance
`δ`, and binary `q`, `b_ak`, `ℓ_ak`, `ak`, `ct`. -/
@[fun_prop]
theorem computableInPolyTime_applyJumpResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_ak ℓ_ak δ : α → ℕ}
    {ak : α → List (List (List ℕ × List ℕ))} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_ak : ComputableInPolyTime b_ak enc encNat)
    (hℓ_ak : ComputableInPolyTime ℓ_ak enc encNat)
    (hak : ComputableInPolyTime ak enc (encList encKeySwitchKeyResidues))
    (hδ : ComputableInPolyTime δ enc encUnary)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => applyJumpResidues (d x) (q x) (b_ak x) (ℓ_ak x) (ak x) (δ x) (ct x))
      enc encCtResidues := by
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encList encKeySwitchKeyResidues)
  let par (x : α) := ((((d x, q x), (b_ak x, ℓ_ak x)), ak x))
  let step (p : ((ℕ × ℕ) × (ℕ × ℕ)) × List (List (List ℕ × List ℕ)))
      (c : List ℕ × List ℕ) (_ : ℕ) : List ℕ × List ℕ :=
    if p.1.1.2 = 0 then ([], []) else automorphKeySwitchResidues p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
      (if p.1.1.1 = 0 then 0 else powMod (2 * p.1.1.1) 5 p.2.length)
      (p.2.getD (p.2.length - 1) []) c
  let inv (x : α) (c : List ℕ × List ℕ) : Prop :=
    c = ct x ∨ (c.1.length ≤ d x ∧ c.2.length ≤ d x ∧ (∀ r ∈ c.1, r < q x) ∧ (∀ r ∈ c.2, r < q x))
  have _ : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have _ := hq.polyBounded_length
  have _ := hct.polyBounded_length
  have _ := ComputableInPolyTime.unary_to_binary.comp hd
  have _ := ComputableInPolyTime.unary_to_binary.comp hδ
  have _ : ComputableInPolyTime (fun x => (List.range (δ x / (ak x).length)).foldl (step (par x))
      (ct x)) enc encCtResidues := ComputableInPolyTime.foldlWith_inv (encP := encP)
    (encA := encNat) (encB := encCtResidues) (par := par) (step := step) (by realize_ppt)
    (ComputableInPolyTime.range_binary' (ComputableInPolyTime.binary_to_unary_bounded
      (by realize_ppt) hδ (fun _ => Nat.div_le_self _ _))) hct (by
      let eT := encProd (encProd encP encCtResidues) encNat
      have hdU : ComputableInPolyTime (fun t : _ => t.1.1.1.1.1) eT encUnary := by realize_ppt
      have _ := ComputableInPolyTime.unary_to_binary.comp hdU
      have _ := powMod_five_polyTime (enc := eT) (by realize_ppt : ComputableInPolyTime
        (fun t => 2 * t.1.1.1.1.1) eT encNat) (by realize_ppt : ComputableInPolyTime
        (fun t => t.1.1.2.length) eT encNat)
      dsimp only [step]
      realize_ppt)
    inv (fun _ => Or.inl rfl) (fun x c _ _ _ => by
      dsimp only [inv, step, par]
      by_cases hqx : q x = 0
      · simp [hqx]
      · simp only [hqx, ↓reduceIte]
        exact Or.inr (automorphKeySwitchResidues_bounds _ _ _ _ _ (fun _ => hqx) _ _))
    (size := fun x => (encCtResidues (ct x)).length + (3 * (d x * (2 * (encNat (q x)).length +
      1)) + 1)) (by growth_poly) fun x c hinv => hinv.elim (fun e => e ▸ Nat.le_add_right _ _)
        fun hbd => (encCtResidues_length_le_of_bounds (d x) (q x) c hbd).trans (Nat.le_add_left _ _)
  have _ := powMod_five_polyTime (enc := enc)
    (by realize_ppt : ComputableInPolyTime (fun x => 2 * d x) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => δ x % (ak x).length) enc encNat)
  refine (show ComputableInPolyTime (fun x =>
    if (ak x).length = 0 || δ x = 0 then ct x else if q x = 0 then ([], []) else
      let full := (List.range (δ x / (ak x).length)).foldl (step (par x)) (ct x)
      let rem := δ x % (ak x).length
      if rem = 0 then full else automorphKeySwitchResidues (d x) (q x) (b_ak x) (ℓ_ak x)
        (if d x = 0 then 0 else powMod (2 * d x) 5 rem) ((ak x).getD (rem - 1) []) full)
    enc encCtResidues by realize_ppt).of_enc_eq fun x => congrArg encCtResidues <| by
    rw [applyJumpResidues]
    dsimp only
    by_cases h0 : (ak x).length = 0 ∨ δ x = 0
    · rcases h0 with h | h <;> simp [h]
    · rcases not_or.mp h0 with ⟨h1, h2⟩
      simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hqx : q x = 0 <;> simp [step, par, hqx]

private abbrev WinParam : Type :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) ×
    ((List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))) × List ℕ)

private abbrev encWinParam : WinParam ↪ List Bool :=
  encProd
    (encProd (encProd (encProd encUnary encNat) (encProd encNat encNat)) (encProd encNat encNat))
    (encProd encWindowedAutBootKeyResidues (encList encNat))

private def negCosetResidues (d q b_g b_ak ℓ_g ℓ_ak : ℕ)
    (wbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (a tv : List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else match activeIndicesResidues d a true with
    | [] => (List.replicate d 0, padResidues d q tv)
    | r₀ :: rs =>
      let initTv := galoisAutomorphResidues d q (if d = 0 then 0 else powMod (2 * d) 5 r₀)
        (galoisAutomorphResidues d q (2 * d - 1) tv)
      let t0 := (2 * d - powMod (2 * d) 5 (d / 2 - r₀)) % (2 * d)
      let acc₀ := mulBucketResidues d q b_g ℓ_g wbk.1 a t0
        (List.replicate d 0, padResidues d q initTv)
      automorphKeySwitchResidues d q b_ak ℓ_ak (2 * d - 1) wbk.2.2
        (walkActiveResidues true d q b_g b_ak ℓ_g ℓ_ak wbk a (d / 2) r₀ rs acc₀)

/-- `walkActiveResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`b_ak`, `ℓ_g`, `ℓ_ak`, `endPos`, `r₀`, `wbk`, `a`, `rs`, `init`, assuming `endPos ≤ d`, every
entry of `rs` is `≤ d`, and `init` satisfies the `(d, q)` residue bounds. -/
@[fun_prop]
theorem computableInPolyTime_walkActiveResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ak ℓ_g ℓ_ak endPos r₀ : α → ℕ}
    {wbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {a rs : α → List ℕ} {init : α → List ℕ × List ℕ} (neg : Bool)
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ak : ComputableInPolyTime b_ak enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat) (hℓ_ak : ComputableInPolyTime ℓ_ak enc encNat)
    (hwbk : ComputableInPolyTime wbk enc encWindowedAutBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hend : ComputableInPolyTime endPos enc encNat) (hend_le : ∀ x, endPos x ≤ d x)
    (hr₀ : ComputableInPolyTime r₀ enc encNat)
    (hrs : ComputableInPolyTime rs enc (encList encNat)) (hrs_le : ∀ x r, r ∈ rs x → r ≤ d x)
    (hinit : ComputableInPolyTime init enc encCtResidues)
    (hinit_inv : ∀ x, (init x).1.length ≤ d x ∧ (init x).2.length ≤ d x ∧
      (∀ v ∈ (init x).1, v < q x) ∧ (∀ v ∈ (init x).2, v < q x)) :
    ComputableInPolyTime
      (fun x => walkActiveResidues neg (d x) (q x) (b_g x) (b_ak x) (ℓ_g x) (ℓ_ak x)
        (wbk x) (a x) (endPos x) (r₀ x) (rs x) (init x)) enc encCtResidues := by
  let par (x : α) := ((((d x, q x), (b_g x, b_ak x)), (ℓ_g x, ℓ_ak x)), (wbk x, a x))
  let step (p : WinParam) (st : ℕ × (List ℕ × List ℕ)) (r : ℕ) : ℕ × (List ℕ × List ℕ) :=
    let d₀ := p.1.1.1.1
    (min d₀ r, mulBucketResidues d₀ p.1.1.1.2 p.1.1.2.1 p.1.2.1 p.2.1.1 p.2.2
      (if neg then (2 * d₀ - powMod (2 * d₀) 5 (d₀ / 2 - r)) % (2 * d₀)
       else powMod (2 * d₀) 5 (d₀ / 2 - 1 - r))
      (applyJumpResidues d₀ p.1.1.1.2 p.1.1.2.2 p.1.2.2 p.2.1.2.1 (min d₀ (r - st.1)) st.2))
  have _ : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have _ := hq.polyBounded_length
  have _ := (ComputableInPolyTime.unary_to_binary.comp hd).polyBounded_length
  have _ := hr₀.polyBounded_length
  have _ := ComputableInPolyTime.foldlWith_inv (encP := encWinParam) (encA := encNat)
    (encB := encProd encNat encCtResidues) (par := par) (step := step)
    (by realize_ppt) hrs (hr₀.prod hinit) (by
      let e := encProd (encProd encWinParam (encProd encNat encCtResidues)) encNat
      have hdU : ComputableInPolyTime (fun t : _ => t.1.1.1.1.1.1) e encUnary := by realize_ppt
      have _ := ComputableInPolyTime.unary_to_binary.comp hdU
      have _ := ComputableInPolyTime.binary_min_unary' hdU (by realize_ppt :
        ComputableInPolyTime (fun t => t.2 - t.1.2.1) e encNat)
      have _ := powMod_five_polyTime (enc := e) (by realize_ppt : ComputableInPolyTime
        (fun t => 2 * t.1.1.1.1.1.1) e encNat) (by realize_ppt : ComputableInPolyTime
        (fun t => if neg then t.1.1.1.1.1.1 / 2 - t.2 else t.1.1.1.1.1.1 / 2 - 1 - t.2) e encNat)
      have _ := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.binary_min_unary'
        hdU (by realize_ppt : ComputableInPolyTime (fun t => t.2) e encNat))
      cases neg <;> simp only [step, Bool.false_eq_true, ↓reduceIte] at * <;> realize_ppt)
    (fun x st => (st.1 = r₀ x ∨ st.1 ≤ d x) ∧ st.2.1.length ≤ d x ∧ st.2.2.length ≤ d x ∧
      (∀ v ∈ st.2.1, v < q x) ∧ (∀ v ∈ st.2.2, v < q x)) (fun x => ⟨Or.inl rfl, hinit_inv x⟩)
    (fun _ _ r _ hinv => ⟨Or.inr (Nat.min_le_left _ r),
      mulBucketResidues_bounds _ _ _ _ _ _ _ _ (applyJumpResidues_bounds _ _ _ _ _ _ _ hinv.2)⟩)
    (size := fun x => 2 * ((encNat (r₀ x)).length + (encNat (d x)).length) + 1 +
      (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)) (by growth_poly) fun x st hinv => by
      have h1 : (encNat st.1).length ≤ (encNat (r₀ x)).length + (encNat (d x)).length :=
        hinv.1.elim (fun e => e.symm ▸ Nat.le_add_right _ _)
          fun hle => (length_encNat_mono hle).trans (Nat.le_add_left _ _)
      have h2 := encCtResidues_length_le_of_bounds (d x) (q x) st.2 hinv.2
      have hp := length_encProd encNat encCtResidues st
      omega
  have _ := ComputableInPolyTime.binary_min_unary' hd (by realize_ppt : ComputableInPolyTime
    (fun x => endPos x - ((rs x).foldl (step (par x)) (r₀ x, init x)).1) enc encNat)
  refine (show ComputableInPolyTime (fun x => if q x = 0 then ([], []) else
    let st := (rs x).foldl (step (par x)) (r₀ x, init x)
    applyJumpResidues (d x) (q x) (b_ak x) (ℓ_ak x) (wbk x).2.1 (min (d x) (endPos x - st.1)) st.2)
    enc encCtResidues by realize_ppt).of_enc_eq fun x => congrArg encCtResidues <| by
    have hgo (l : List ℕ) (hl : ∀ r ∈ l, r ≤ d x) (p : ℕ) (c : List ℕ × List ℕ) :
        l.foldl (step (par x)) (p, c) = l.foldl (fun st r =>
          (r, mulBucketResidues (d x) (q x) (b_g x) (ℓ_g x) (wbk x).1 (a x)
            (if neg then (2 * d x - powMod (2 * d x) 5 (d x / 2 - r)) % (2 * d x)
             else powMod (2 * d x) 5 (d x / 2 - 1 - r))
            (applyJumpResidues (d x) (q x) (b_ak x) (ℓ_ak x) (wbk x).2.1 (r - st.1) st.2)))
          (p, c) := by induction l generalizing p c with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.foldl_cons, step, par, Nat.min_eq_right (hl r (by simp)),
          Nat.min_eq_right ((Nat.sub_le r p).trans (hl r (by simp)))]
        exact ih (fun y hy => hl y (by simp [hy])) r _
    by_cases hqx : q x = 0 <;> simp only [walkActiveResidues, hqx, ↓reduceIte,
      hgo (rs x) (hrs_le x), Nat.min_eq_right ((Nat.sub_le _ _).trans (hend_le x))]

private theorem padResidues_inv (d q : ℕ) (l : List ℕ) (hq : q ≠ 0) :
    (List.replicate d 0, padResidues d q l).1.length ≤ d ∧
    (List.replicate d 0, padResidues d q l).2.length ≤ d ∧
    (∀ v ∈ (List.replicate d 0, padResidues d q l).1, v < q) ∧
    (∀ v ∈ (List.replicate d 0, padResidues d q l).2, v < q) :=
  ⟨by simp, by simp [padResidues], by simp [Nat.pos_of_ne_zero hq], fun _ hv =>
    let ⟨_, _, h⟩ := List.mem_map.mp hv
    h ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hq)⟩

private theorem negCoset_polyTime {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ak ℓ_g ℓ_ak : α → ℕ}
    {wbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ak : ComputableInPolyTime b_ak enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat) (hℓ_ak : ComputableInPolyTime ℓ_ak enc encNat)
    (hwbk : ComputableInPolyTime wbk enc encWindowedAutBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime (fun x => negCosetResidues (d x) (q x) (b_g x) (b_ak x) (ℓ_g x) (ℓ_ak x)
      (wbk x) (a x) (tv x)) enc encCtResidues := by
  let negs (x : α) := activeIndicesResidues (d x) (a x) true
  have _ := ComputableInPolyTime.unary_to_binary.comp hd
  have _ : ComputableInPolyTime negs enc (encList encNat) := by realize_ppt
  let negInit (x : α) := if q x = 0 then ([], []) else
    mulBucketResidues (d x) (q x) (b_g x) (ℓ_g x) (wbk x).1 (a x)
      ((2 * d x - powMod (2 * d x) 5 (d x / 2 - (negs x).headD 0)) % (2 * d x))
      (List.replicate (d x) 0, padResidues (d x) (q x) (galoisAutomorphResidues (d x) (q x)
        (if d x = 0 then 0 else powMod (2 * d x) 5 ((negs x).headD 0))
        (galoisAutomorphResidues (d x) (q x) (2 * d x - 1) (tv x))))
  have hnegInit : ComputableInPolyTime negInit enc encCtResidues := by
    have _ := powMod_five_unary_polyTime (e := fun x => (negs x).headD 0) hd (by realize_ppt)
    have _ := powMod_five_polyTime (M := fun x => 2 * d x) (by realize_ppt)
      (e := fun x => d x / 2 - (negs x).headD 0) (by realize_ppt)
    realize_ppt [negInit]
  have _ := computableInPolyTime_walkActiveResidues true hd hq hb_g hb_ak hℓ_g hℓ_ak hwbk ha
    (endPos := fun x => d x / 2) (by realize_ppt) (fun _ => Nat.div_le_self _ _)
    (r₀ := fun x => (negs x).headD 0) (by realize_ppt) (rs := fun x => (negs x).tail)
    (by realize_ppt) (fun _ _ hr => (List.mem_range.mp (List.mem_of_mem_filter
      (List.mem_of_mem_tail hr))).le.trans (Nat.div_le_self _ _)) hnegInit (fun x =>
      if hqx : q x = 0 then by simp [negInit, hqx] else by
        simpa only [negInit, hqx, ↓reduceIte] using
          mulBucketResidues_bounds _ _ _ _ _ _ _ _ (padResidues_inv _ _ _ hqx))
  refine (show ComputableInPolyTime (fun x => if q x = 0 then ([], [])
    else if (negs x).isEmpty then (List.replicate (d x) 0, padResidues (d x) (q x) (tv x))
    else automorphKeySwitchResidues (d x) (q x) (b_ak x) (ℓ_ak x) (2 * d x - 1) (wbk x).2.2
      (walkActiveResidues true (d x) (q x) (b_g x) (b_ak x) (ℓ_g x) (ℓ_ak x) (wbk x) (a x)
        (d x / 2) ((negs x).headD 0) (negs x).tail (negInit x))) enc encCtResidues
    by realize_ppt).of_enc_eq fun x => congrArg encCtResidues <| by
    by_cases hqx : q x = 0 <;> cases hne : negs x <;>
      simp [negCosetResidues, negInit, hqx, hne, negs]

/-- `windowedAutBlindRotateResidues` is computable in polynomial time with unary `d` and binary
`q`, `b_g`, `b_ak`, `ℓ_g`, `ℓ_ak`, `b`, `wbk`, `a`, `tv`. -/
@[fun_prop]
theorem computableInPolyTime_windowedAutBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ak ℓ_g ℓ_ak b : α → ℕ}
    {wbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat) (hb_ak : ComputableInPolyTime b_ak enc encNat)
    (hℓ_g : ComputableInPolyTime ℓ_g enc encNat) (hℓ_ak : ComputableInPolyTime ℓ_ak enc encNat)
    (hwbk : ComputableInPolyTime wbk enc encWindowedAutBootKeyResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat) (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => windowedAutBlindRotateResidues (d x) (q x) (b_g x) (b_ak x) (ℓ_g x) (ℓ_ak x)
        (wbk x) (a x) (b x) (tv x))
      enc encCtResidues := by
  let negs (x : α) := activeIndicesResidues (d x) (a x) true
  let poss (x : α) := activeIndicesResidues (d x) (a x) false
  have hdN := ComputableInPolyTime.unary_to_binary.comp hd
  have _ : ComputableInPolyTime negs enc (encList encNat) := by realize_ppt
  have _ : ComputableInPolyTime poss enc (encList encNat) := by realize_ppt
  have _ := negCoset_polyTime hd hq hb_g hb_ak hℓ_g hℓ_ak hwbk ha htv
  let posInit (x : α) := if q x = 0 then ([], []) else
    mulBucketResidues (d x) (q x) (b_g x) (ℓ_g x) (wbk x).1 (a x)
      (powMod (2 * d x) 5 (d x / 2 - 1 - (poss x).headD 0))
      (if (negs x).isEmpty then (List.replicate (d x) 0, padResidues (d x) (q x)
          (galoisAutomorphResidues (d x) (q x) (if d x = 0 then 0 else powMod (2 * d x) 5
            ((poss x).headD 0 + 1)) (tv x)))
       else applyJumpResidues (d x) (q x) (b_ak x) (ℓ_ak x) (wbk x).2.1
          (min (d x) ((poss x).headD 0 + 1)) (negCosetResidues (d x) (q x) (b_g x) (b_ak x)
            (ℓ_g x) (ℓ_ak x) (wbk x) (a x) (tv x)))
  have hposInit : ComputableInPolyTime posInit enc encCtResidues := by
    have _ := ComputableInPolyTime.binary_min_unary' (right := fun x => (poss x).headD 0 + 1)
      hd (by realize_ppt)
    have _ := powMod_five_unary_polyTime (e := fun x => (poss x).headD 0 + 1) hd (by realize_ppt)
    have _ := powMod_five_polyTime (M := fun x => 2 * d x) (by realize_ppt)
      (e := fun x => d x / 2 - 1 - (poss x).headD 0) (by realize_ppt)
    realize_ppt [posInit]
  have _ := computableInPolyTime_walkActiveResidues false hd hq hb_g hb_ak hℓ_g hℓ_ak hwbk ha
    (endPos := fun x => d x / 2 - 1) (by realize_ppt) (fun _ => by omega)
    (r₀ := fun x => (poss x).headD 0) (by realize_ppt) (rs := fun x => (poss x).tail)
    (by realize_ppt) (fun _ _ hr => (List.mem_range.mp (List.mem_of_mem_filter
      (List.mem_of_mem_tail hr))).le.trans (Nat.div_le_self _ _)) hposInit (fun x =>
      if hqx : q x = 0 then by simp [posInit, hqx] else by
        simpa only [posInit, hqx, ↓reduceIte] using mulBucketResidues_bounds _ _ _ _ _ _ _ _
          (by cases hne : negs x with
            | nil => simpa [hne] using padResidues_inv _ _ _ hqx
            | cons _ _ => exact applyJumpResidues_bounds _ _ _ _ _ _ _ (by
              simpa [negCosetResidues, negs, hqx, hne] using automorphKeySwitchResidues_bounds
                (d x) (q x) (b_ak x) (ℓ_ak x) (2 * d x - 1) (fun _ => hqx) (wbk x).2.2 _)))
  refine (show ComputableInPolyTime (fun x => if q x = 0 then ([], [])
    else ctMonomialMulResidues (d x) (q x) (if d x = 0 then 0 else 2 * d x - b x % (2 * d x))
      (if (poss x).isEmpty then negCosetResidues (d x) (q x) (b_g x) (b_ak x) (ℓ_g x) (ℓ_ak x)
        (wbk x) (a x) (tv x) else walkActiveResidues false (d x) (q x) (b_g x) (b_ak x) (ℓ_g x)
        (ℓ_ak x) (wbk x) (a x) (d x / 2 - 1) ((poss x).headD 0) (poss x).tail (posInit x)))
    enc encCtResidues by realize_ppt).of_enc_eq fun x => congrArg encCtResidues <| by
    by_cases hqx : q x = 0
    · simp [windowedAutBlindRotateResidues, hqx]
    · cases hpe : poss x with
      | nil => simp [windowedAutBlindRotateResidues, negCosetResidues, hqx, hpe, poss]
      | cons p₀ ps =>
        have hp0 := List.mem_range.mp (List.mem_of_mem_filter (hpe ▸ List.mem_cons_self))
        simp only [windowedAutBlindRotateResidues, posInit, negCosetResidues, hqx, hpe,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
          Nat.min_eq_right (by omega : p₀ + 1 ≤ d x), negs, poss]

/-- `windowedAutPBSResidues` is computable in polynomial time with unary `d` and binary `q`,
`b_g`, `b_ak`, `b_ks`, `ℓ_g`, `ℓ_ak`, `ℓ_ks`, `wbk`, `ksk`, `tv`, `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_windowedAutPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ak b_ks ℓ_g ℓ_ak ℓ_ks : α → ℕ}
    {wbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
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
    (hwbk : ComputableInPolyTime wbk enc encWindowedAutBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct : ComputableInPolyTime ct_in enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => windowedAutPBSResidues (d x) (q x) (b_g x) (b_ak x) (b_ks x)
        (ℓ_g x) (ℓ_ak x) (ℓ_ks x) (wbk x) (ksk x) (tv x) (ct_in x))
      enc encLWECtResidues := by
  realize_ppt [windowedAutPBSResidues]

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

-- Active `w = 2, m = 2 (d = 4), n = 3, q = 17` witness with non-binary integer secret
-- `s_in = ![3, -1, 2]` and `ct_in.mask = ![16, 11, 1]` (mapping to `[7, 5, 1]`, activating both
-- cosets: `negs = [0]`, `poss = [0, 1]`), plus multi-step `applyJumpResidues` (`w = 2, δ = 3`).
private example :
    let p (a b c d : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let e (a b c d : ℕ) : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let s : Negacyclic (ZMod 17) 4 := p 1 2 0 1
    let s_in : Fin 3 → ℤ := ![3, -1, 2]
    let mkKSK (target : Negacyclic (ZMod 17) 4) (a : Fin 2 → Negacyclic (ZMod 17) 4)
        (err : Negacyclic ℤ 4) : KeySwitchKey 4 17 2 :=
      ⟨fun j => ⟨a j, a j * s + (2 ^ (j.val * 3) : ZMod 17) • target + Negacyclic.castPoly err⟩⟩
    let mkRGSW (m : Negacyclic (ZMod 17) 4) (a₀ a₁ : Fin 2 → Negacyclic (ZMod 17) 4)
        (err : Negacyclic ℤ 4) : RGSWCiphertext 4 17 2 :=
      ⟨(mkKSK (-m * s) a₀ err).entries, (mkKSK m a₁ err).entries⟩
    let wbk : WindowedAutBootKey 2 2 17 2 2 3 :=
      ⟨fun i => mkRGSW (negacyclicMonomial (s_in i : ZMod 8).val)
          (fun j => p (i.val + j.val + 1) 2 1 0) (fun j => p 2 (j.val + 1) i.val 1) (e 1 0 0 0),
       fun r => mkKSK (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow s)
          (fun j => p (r.val + j.val + 2) 1 0 1) (e 0 1 0 0),
       mkKSK (galoisAutomorph 7 (odd_two_mul_two_pow_sub_one 2) s)
         (fun j => p 1 (j.val + 3) 1 0) (e 0 0 1 0)⟩
    let ksk : LWEKeySwitchKey 4 3 17 2 :=
      ⟨fun j r => ⟨fun i => (i.val + j.val + r.val + 2 : ZMod 17),
        (∑ i : Fin 3, (i.val + j.val + r.val + 2 : ZMod 17) * (s_in i : ZMod 17)) +
          (2 ^ (r.val * 3) : ZMod 17) * s.coeffs j + 1⟩⟩
    let f : ZMod (2 * 2 ^ 2) → ZMod 17 := fun k =>
      if k.val < 4 then ((k.val + 1 : ℕ) : ZMod 17) else -((k.val - 4 + 1 : ℕ) : ZMod 17)
    let ct_in : LWECiphertext 3 17 := ⟨![16, 11, 1], 11⟩
    activeIndicesResidues 4 [7, 5, 1] true = [0] ∧
    activeIndicesResidues 4 [7, 5, 1] false = [0, 1] ∧
    lweModSwitchOddResidues 8 17 (lweCtResidues ct_in) = ([7, 5, 1], 5) ∧
    applyJumpResidues 4 17 3 2 (List.ofFn fun r => kskResidues (wbk.ak r)) 3
      (ctResidues ⟨p 1 0 2 3, p 4 1 0 2⟩) = ([7, 1, 5, 16], [8, 10, 7, 0]) ∧
    windowedAutPBSResidues (2 ^ 2) 17 3 3 3 2 2 2 (windowedAutBootKeyResidues wbk)
        (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      ([9, 1, 10], 7) ∧
    windowedAutPBSResidues (2 ^ 2) 17 3 3 3 2 2 2 (windowedAutBootKeyResidues wbk)
        (lweKSKResidues ksk) (polyResidues (testPoly f).coeffs) (lweCtResidues ct_in) =
      lweCtResidues (windowedAutPBS 3 3 3 wbk ksk f ct_in) := by
  intro p e s s_in mkKSK mkRGSW wbk ksk f ct_in
  exact ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    windowedAutPBSResidues_eq 3 3 3 (by decide) wbk ksk f ct_in⟩

-- Closed `0`-binder boundaries (`m = 0`, `n = 0`, `w = 0`, `δ = 0`, `q = 1`, empty `negs`/`poss`)
-- and concrete `≠` separations for every kept `0 < q` guard.
private example :
    activeIndicesResidues 1 (polyResidues (Fin.elim0 : Fin 0 → ZMod 2)) true =
      activeIndices (Fin.elim0 : Fin 0 → ZMod 2) (negCosetTarget 0) ∧
    (let ct0 : Ciphertext (2 ^ 0) 0 := ⟨0, 0⟩
     applyJumpResidues (2 ^ 0) 0 2 1 (List.ofFn (Fin.elim0 : Fin 0 → _)) 3 (ctResidues ct0) =
       ctResidues ct0 ∧
     applyJumpResidues (2 ^ 0) 0 2 1 [kskResidues (⟨fun _ => ⟨0, 0⟩⟩ : KeySwitchKey 1 0 1)] 0
       (ctResidues ct0) = ctResidues ct0) ∧
    (let wbk1 : WindowedAutBootKey 0 0 1 0 0 0 := ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩
     let ksk1 : LWEKeySwitchKey 1 0 1 0 := ⟨fun _ j => j.elim0⟩
     let f1 : ZMod (2 * 2 ^ 0) → ZMod 1 := fun _ => 0
     let ct1 : LWECiphertext 0 1 := ⟨Fin.elim0, 0⟩
     windowedAutBlindRotateResidues 1 1 0 0 0 0 (windowedAutBootKeyResidues wbk1) [] 0 [0] =
       ([0], [0]) ∧
     windowedAutPBSResidues 1 1 0 0 0 0 0 0 (windowedAutBootKeyResidues wbk1)
       (lweKSKResidues ksk1) (polyResidues (testPoly f1).coeffs) (lweCtResidues ct1) =
       lweCtResidues (windowedAutPBS 0 0 0 wbk1 ksk1 f1 ct1)) ∧
    (let wbk0 : WindowedAutBootKey 0 2 17 0 0 0 := ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩
     let tv : Negacyclic (ZMod 17) (2 ^ 2) := 1
     windowedAutBlindRotateResidues (2 ^ 2) 17 0 0 0 0 (windowedAutBootKeyResidues wbk0)
       [] 0 (polyResidues tv.coeffs) =
       ctResidues (windowedAutBlindRotate 0 0 wbk0 Fin.elim0 0 tv)) ∧
    (let ct0 : Ciphertext (2 ^ 0) 0 := ⟨0, 0⟩
     let ak1 : Fin 1 → KeySwitchKey (2 ^ 0) 0 1 := fun _ => ⟨fun _ => ⟨0, 0⟩⟩
     applyJumpResidues (2 ^ 0) 0 2 1 (List.ofFn fun r => kskResidues (ak1 r)) 1 (ctResidues ct0) ≠
       ctResidues (automorphKeySwitch 2 1 (5 ^ 1) odd_five.pow (ak1 0) ct0)) ∧
    (let wbk0 : WindowedAutBootKey 0 0 0 0 0 0 := ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩
     let tv : Negacyclic (ZMod 0) (2 ^ 0) := 1
     windowedAutBlindRotateResidues 1 0 0 0 0 0 (windowedAutBootKeyResidues wbk0)
       [] 0 (polyResidues tv.coeffs) ≠
       ctResidues (windowedAutBlindRotate 0 0 wbk0 Fin.elim0 0 tv)) ∧
    (let wbk0 : WindowedAutBootKey 0 0 0 0 0 0 := ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩
     let ksk0 : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ j => j.elim0⟩
     let f0 : ZMod (2 * 2 ^ 0) → ZMod 0 := fun k => if k.val = 0 then 1 else -1
     let ct0 : LWECiphertext 0 0 := ⟨Fin.elim0, 0⟩
     windowedAutPBSResidues 1 0 0 0 0 0 0 0 (windowedAutBootKeyResidues wbk0)
       (lweKSKResidues ksk0) (polyResidues (testPoly f0).coeffs) (lweCtResidues ct0) ≠
       lweCtResidues (windowedAutPBS 0 0 0 wbk0 ksk0 f0 ct0)) := by
  refine ⟨by simpa using activeIndicesResidues_eq (m := 0) (n := 0) Fin.elim0 true,
    ⟨by decide, by decide⟩,
    ⟨by decide, windowedAutPBSResidues_eq (w := 0) (m := 0) (q := 1) (ℓ_g := 0) (ℓ_ak := 0)
      (ℓ_ks := 0) (n := 0) 0 0 0 (by decide)
      ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩ ⟨fun _ j => j.elim0⟩ (fun _ => 0) ⟨Fin.elim0, 0⟩⟩,
    by
      intro wbk0 tv
      exact windowedAutBlindRotateResidues_eq 0 0 (by decide) wbk0 Fin.elim0 0 tv,
    ?_, ?_, ?_⟩
  · intro ct0 ak1 h
    have := congrArg (fun p => p.1.length) h
    simp [applyJumpResidues, ctResidues, polyResidues] at this
  · intro wbk0 tv h
    have := congrArg (fun p => p.1.length) h
    simp [windowedAutBlindRotateResidues, ctResidues, polyResidues] at this
  · intro wbk0 ksk0 f0 ct0 h
    have h2 := congrArg Prod.snd h
    have hl : (windowedAutPBSResidues 1 0 0 0 0 0 0 0 (windowedAutBootKeyResidues wbk0)
        (lweKSKResidues ksk0) (polyResidues (testPoly f0).coeffs) (lweCtResidues ct0)).2 = 0 := by
      simp [windowedAutPBSResidues, windowedAutBlindRotateResidues, sampleExtractResidues,
        sampleExtractAtResidues, lweKeySwitchResidues, ksk0, lweKSKResidues, lweCtResidues]
    have hr : (lweCtResidues (windowedAutPBS 0 0 0 wbk0 ksk0 f0 ct0)).2 = 1 := by
      rw [windowedAutPBS_eq, windowedAutBlindRotate_eq]
      have hms : lweModSwitchOdd (2 * 2 ^ 0) ct0 = ⟨Fin.elim0, 0⟩ := by
        simp only [lweModSwitchOdd, ct0, ZMod.modulusSwitch]
        congr 1
        · funext i
          exact i.elim0
        · simp
      dsimp only
      rw [hms]
      simp only [lweCtResidues, lweKeySwitch_body, sampleExtract_body, ksk0, Fin.sum_univ_zero,
        activeIndices, Ciphertext.mulConst]
      rfl
    omega

end Cslib.Crypto.RLWE.TFHE
