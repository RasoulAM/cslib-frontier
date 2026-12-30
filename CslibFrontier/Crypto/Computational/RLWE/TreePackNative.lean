/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitRevPerm
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Crypto.Computational.RLWE.TreePack

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for CDKS21 Online LWE-to-RLWE Tree Packing

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the CDKS21 online
tree-packing pipeline in `CslibFrontier/Crypto/Computational/RLWE/TreePack.lean`, reusing
`InspiRING.negacyclicRevResidues`, `ctMonomialMulResidues`, `automorphKeySwitchResidues`,
`ctAddResidues`, `ctSubResidues`, `scaleResidues`, `BinaryGcd.modInv`,
`Turing.MultiTapeTM.bitRevPerm`, and `Turing.MultiTapeTM.pairAdjacent` (background:
[ChenDaiKimSong2021]):

1. **Zero-cost embedding (`lweToRLWEResidues`)**: embeds `(mask, body)` via
   `InspiRING.negacyclicRevResidues` and a single constant-term body entry, agreeing with
   `lweToRLWE` under `1 < d → 0 < q`.
2. **Butterfly and trace steps (`packStepResidues`, `traceStepResidues`)**: realizes levels
   `r : Fin m` using `r' := min r (d.size - 1)` so `2 ^ r' ≤ d` remains polynomial in unary `d`,
   returning `([], [])` when `d = 0` or `q = 0`, and agreeing under `0 < q`.
3. **Tree-packing and trace-down phases (`packTreeResidues`, `traceDownResidues`)**: permutes
   embedded ciphertexts into bit-reversed leaf order via `Turing.MultiTapeTM.bitRevPerm`
   (reusing `PolyTime.BitRevPerm`), runs `k := cts.length.size - 1`
   `Turing.MultiTapeTM.pairAdjacent` butterfly layers (reusing `StreamPasses.pairAdjacent_ofFn` and
   `ComputableInPolyTime.pairAdjacentWith`), and applies `s` half-trace cleanup steps.
4. **Sparse and pre-scaled tree packing (`packLWEsSparseResidues`, `packLWEsScaledResidues`)**:
   composes `traceDownResidues` (`s := d.size - 1 - (cts.length.size - 1)`) with `packTreeResidues`
   (matching `TreePack.packLWEsSparse_eq_traceDown_packTree` and omitting a trivial 1-line
   `packLWEsResidues` alias), and scales inputs by `BinaryGcd.modInv d q` when `1 < d` (since
   `BinaryGcd.modInv 1 0 = 0`).

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses reusing `encLWECtResidues`, `encCtResidues`, and `encKeySwitchKeyResidues`. Only the
ring degree `d` and the trace step count `s` in `traceDownResidues` use unary `encUnary`; `q`, `b`,
`ℓ`, `r`, `ksk`, and `cts` all use binary encodings (with `m` and `k` derived from `d.size - 1` and
`cts.length.size - 1`). Noise bounds, BFV decryption proofs, and computational security reductions
belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TreePack.lweToRLWEResidues`: native embedding of `LWECiphertext` into RLWE.
* `Cslib.Crypto.RLWE.TreePack.packStepResidues`: native single-level packing butterfly step.
* `Cslib.Crypto.RLWE.TreePack.traceStepResidues`: native single-level half-trace cleanup step.
* `Cslib.Crypto.RLWE.TreePack.packTreeResidues`: native bit-reversed `pairAdjacent` tree phase.
* `Cslib.Crypto.RLWE.TreePack.traceDownResidues`: native `s`-step half-trace cleanup phase.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparseResidues`: native iterative sparse/full tree packing.
* `Cslib.Crypto.RLWE.TreePack.packLWEsScaledResidues`: native pre-scaled unit-gain tree packing.

## Main results

* `Cslib.Crypto.RLWE.TreePack.lweToRLWEResidues_eq`: agreement under `1 < d → 0 < q`.
* `Cslib.Crypto.RLWE.TreePack.packStepResidues_eq`,
  `Cslib.Crypto.RLWE.TreePack.traceStepResidues_eq`: agreement under `0 < q`.
* `Cslib.Crypto.RLWE.TreePack.packTreeResidues_eq`: agreement with `TreePack.packTree` under
  `m ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TreePack.traceDownResidues_eq`: agreement with `TreePack.traceDown` under
  `s ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TreePack.packLWEsSparseResidues_eq`: agreement under `m ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TreePack.packLWEsScaledResidues_eq`: agreement under `m ≠ 0 → Odd q`.
* `Cslib.Crypto.RLWE.TreePack.computableInPolyTime_lweToRLWEResidues`,
  `Cslib.Crypto.RLWE.TreePack.computableInPolyTime_packStepResidues`,
  `Cslib.Crypto.RLWE.TreePack.computableInPolyTime_traceStepResidues`,
  `Cslib.Crypto.RLWE.TreePack.computableInPolyTime_packTreeResidues`,
  `Cslib.Crypto.RLWE.TreePack.computableInPolyTime_traceDownResidues`,
  `Cslib.Crypto.RLWE.TreePack.computableInPolyTime_packLWEsSparseResidues`,
  `Cslib.Crypto.RLWE.TreePack.computableInPolyTime_packLWEsScaledResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021, LNCS 12726, pp. 460–479, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TreePack

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Cslib.Crypto.RLWE.InspiRING Cslib.Crypto.RLWE.TFHE Cslib.Radix Turing.MultiTapeTM

/-! ### 1. Native Online Tree-Packing Operations -/

/-- Native residue-list realization of `lweToRLWE`, reusing `InspiRING.negacyclicRevResidues` for
the mask and placing `ct.2 % q` at constant term `0`. -/
@[expose] def lweToRLWEResidues (d q : ℕ) (ct : List ℕ × ℕ) : List ℕ × List ℕ :=
  (negacyclicRevResidues d q ct.1, (List.range d).map fun i => if i = 0 then ct.2 % q else 0)

/-- Native single-level tree-packing butterfly step at level `r`, clamping `r' := min r (d.size -
1)` so `2 ^ r' ≤ d`. Returns `([], [])` when `d = 0` or `q = 0`. -/
@[expose] def packStepResidues (d q b ℓ r : ℕ) (ksk_r : List (List ℕ × List ℕ))
    (ctE ctO : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if d = 0 || q = 0 then ([], [])
  else
    let p2 := 2 ^ min r (d.size - 1)
    let k_r := d / p2 + 1
    let shifted := ctMonomialMulResidues d q p2 ctO
    let diff := ctSubResidues q ctE shifted
    ctAddResidues q (ctAddResidues q ctE shifted)
      (automorphKeySwitchResidues d q b ℓ k_r ksk_r diff)

/-- Native single-level half-trace cleanup step at level `r`, clamping `r' := min r (d.size - 1)`.
Returns `([], [])` when `d = 0` or `q = 0`. -/
@[expose] def traceStepResidues (d q b ℓ r : ℕ) (ksk_r : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if d = 0 || q = 0 then ([], [])
  else
    let k_r := d / 2 ^ min r (d.size - 1) + 1
    ctAddResidues q ct (automorphKeySwitchResidues d q b ℓ k_r ksk_r ct)

/-- Native iterative tree-packing phase deriving `m := d.size - 1` and `k := cts.length.size - 1`:
permutes embedded ciphertexts via `Turing.MultiTapeTM.bitRevPerm`, runs `k` `pairAdjacent`
butterfly layers with `packStepResidues`, and returns the head ciphertext. Returns `([], [])`
when `1 < d` and `q = 0` (handling `d ≤ 1` directly, including `q = 0`). -/
@[expose] def packTreeResidues (d q b ℓ : ℕ)
    (ksk : List (List (List ℕ × List ℕ))) (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  if 1 < d && q = 0 then ([], [])
  else
    let m := d.size - 1
    let k := cts.length.size - 1
    let leaves := bitRevPerm (cts.map (lweToRLWEResidues d q))
    let packed := (List.range k).foldl (fun xs t =>
      pairAdjacent (packStepResidues d q b ℓ (m - 1 - t) (ksk.getD (m - 1 - t) [])) xs) leaves
    packed.headD ([], [])

/-- Native `s`-step half-trace cleanup phase applying `traceStepResidues` at levels
`s - 1, …, 0`. Returns `ct` directly when `s = 0`. -/
@[expose] def traceDownResidues (d q b ℓ s : ℕ)
    (ksk : List (List (List ℕ × List ℕ))) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (List.range s).foldl (fun acc t =>
    traceStepResidues d q b ℓ (s - 1 - t) (ksk.getD (s - 1 - t) []) acc) ct

/-- Native iterative sparse/full CDKS21 tree packing composing `traceDownResidues` (`s := d.size -
1 - (cts.length.size - 1)`) with `packTreeResidues`. -/
@[expose] def packLWEsSparseResidues (d q b ℓ : ℕ)
    (ksk : List (List (List ℕ × List ℕ))) (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  traceDownResidues d q b ℓ (d.size - 1 - (cts.length.size - 1)) ksk
    (packTreeResidues d q b ℓ ksk cts)

/-- Native pre-scaled unit-gain full tree packing: delegates to `packLWEsSparseResidues` directly
when `d ≤ 1` (avoiding scaling at `d = 1, q = 0`, where `BinaryGcd.modInv 1 0 = 0`) and otherwise
scales every input LWE ciphertext by `BinaryGcd.modInv d q`. -/
@[expose] def packLWEsScaledResidues (d q b ℓ : ℕ)
    (ksk : List (List (List ℕ × List ℕ))) (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  if d ≤ 1 then packLWEsSparseResidues d q b ℓ ksk cts
  else
    let inv := BinaryGcd.modInv d q
    let scaled := cts.map fun ct => (scaleResidues q inv ct.1, inv * (ct.2 % q) % q)
    packLWEsSparseResidues d q b ℓ ksk scaled

/-! ### 2. Exact Semantic Equivalences -/

/-- `lweToRLWEResidues` agrees with `lweToRLWE` on canonical residue representations whenever
`1 < d → 0 < q` (holding for `d ≤ 1` even at `q = 0`). -/
theorem lweToRLWEResidues_eq {d q : ℕ} (hq : 1 < d → 0 < q) (ct : LWECiphertext d q) :
    lweToRLWEResidues d q (lweCtResidues ct) = ctResidues (lweToRLWE ct) := by
  apply Prod.ext
  · simpa [lweToRLWEResidues, lweCtResidues, ctResidues, lweToRLWE, materializeCiphertext_eq]
      using negacyclicRevResidues_eq hq ct.mask
  · refine List.ext_getElem
      (by simp [lweToRLWEResidues, ctResidues, lweToRLWE, materializeCiphertext_eq, polyResidues])
      fun i _ _ => ?_
    simp only [lweToRLWEResidues, lweCtResidues, ctResidues, lweToRLWE, materializeCiphertext_eq,
      polyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Negacyclic.coeffs_ofCoeffs]
    split_ifs
    · cases q with
      | zero => exact Nat.mod_zero _
      | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
    · exact ZMod.val_zero.symm

private theorem stepGuard_eq {m q : ℕ} (hq : 0 < q) (r : Fin m) :
    (2 ^ m = 0 || q = 0) = false ∧ min r.val ((2 ^ m).size - 1) = r.val :=
  ⟨by simp [hq.ne'], by
    rw [Nat.size_pow]
    omega⟩

/-- `packStepResidues` agrees with `packStep` on canonical residue pairs whenever `0 < q`. -/
theorem packStepResidues_eq {m q ℓ : ℕ} (hq : 0 < q) (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m) q ℓ) (ctE ctO : Ciphertext (2 ^ m) q) :
    packStepResidues (2 ^ m) q b ℓ r.val (kskResidues ksk_r) (ctResidues ctE) (ctResidues ctO) =
      ctResidues (packStep b r ksk_r ctE ctO) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨hb, hmin⟩ := stepGuard_eq hq r
  rw [packStepResidues, hb, ite_eq_right Bool.false_ne_true]
  dsimp only
  rw [hmin, ctMonomialMulResidues_eq, ctSubResidues_eq, ctAddResidues_eq,
    automorphKeySwitchResidues_eq b _ (odd_two_pow_div_add_one r.isLt),
    ctAddResidues_eq, packStep, materializeCiphertext_eq, materializeCiphertext_eq,
    materializeCiphertext_eq]

/-- `traceStepResidues` agrees with `traceStep` on canonical residue pairs whenever `0 < q`. -/
theorem traceStepResidues_eq {m q ℓ : ℕ} (hq : 0 < q) (b : ℕ) (r : Fin m)
    (ksk_r : KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    traceStepResidues (2 ^ m) q b ℓ r.val (kskResidues ksk_r) (ctResidues ct) =
      ctResidues (traceStep b r ksk_r ct) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨hb, hmin⟩ := stepGuard_eq hq r
  rw [traceStepResidues, hb, ite_eq_right Bool.false_ne_true]
  dsimp only
  rw [hmin, automorphKeySwitchResidues_eq b _ (odd_two_pow_div_add_one r.isLt),
    ctAddResidues_eq, traceStep, materializeCiphertext_eq]

private theorem packFold_pairAdjacent_eq {m q ℓ : ℕ} (hq : 0 < q) (b k : ℕ) (hk : k ≤ m + 1)
    (ksk : ExpandKey (m + 1) (m + 1) q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ (m + 1)) q)
    (t : ℕ) (htk : t ≤ k) :
    (List.range t).foldl (fun xs s =>
      pairAdjacent (packStepResidues (2 ^ (m + 1)) q b ℓ (m - s)
        ((List.ofFn fun r : Fin (m + 1) => kskResidues (ksk.keys r)).getD (m - s) [])) xs)
      (List.ofFn fun i : Fin (2 ^ k) =>
        ctResidues (lweToRLWE (cts ⟨bitRev k i.val, bitRev_lt k i.val⟩))) =
    List.ofFn fun i : Fin (2 ^ (k - t)) =>
      ctResidues (packTree b t (by omega) ksk fun j =>
        cts ⟨bitRev (k - t) i.val + j.val * 2 ^ (k - t), by
          have hp : 2 ^ t * 2 ^ (k - t) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le htk]
          nlinarith [bitRev_lt (k - t) i.val, j.isLt]⟩) := by
  induction t with
  | zero =>
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp [packTree_zero]
  | succ t ih =>
    have htm : t < m + 1 := by omega
    have hpow : 2 ^ (k - t) = 2 * 2 ^ (k - (t + 1)) := by
      rw [show k - t = k - (t + 1) + 1 by omega, pow_succ']
    have hpt : 2 ^ t * 2 ^ (k - t) = 2 ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_succ_le htk)]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (Nat.le_of_succ_le htk), pairAdjacent_ofFn _ hpow,
      List.getD_ofFn_of_lt _ (show m - t < m + 1 by omega)]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    have hksub : k - t = k - (t + 1) + 1 := by omega
    have hlo : bitRev (k - t) (2 * i) = bitRev (k - (t + 1)) i := by simp [hksub, bitRev_succ]
    have hhi : bitRev (k - t) (2 * i + 1) = 2 ^ (k - (t + 1)) + bitRev (k - (t + 1)) i := by
      simp [hksub, bitRev_succ, show (2 * i + 1) / 2 = i by omega]
    simp only [List.getElem_ofFn, hlo, hhi]
    rw [packStepResidues_eq hq b ⟨m - t, by omega⟩, packTree_succ]
    have hidx : (⟨m - t, by omega⟩ : Fin (m + 1)) = ⟨m + 1 - (t + 1), by omega⟩ := Fin.ext (by
      dsimp only
      omega)
    have hps_eq : ∀ (r₁ r₂ : Fin (m + 1)), r₁ = r₂ →
        packStep b r₁ (ksk.keys r₁) = packStep b r₂ (ksk.keys r₂) := by
      rintro _ _ rfl
      rfl
    rw [hps_eq _ _ hidx]
    refine congrArg ctResidues (congrArg₂ _ ?_ ?_) <;>
      refine congrArg (packTree b t (by omega) ksk) (funext fun j => congrArg cts (Fin.ext ?_)) <;>
      (dsimp only
       rw [hpow]
       ring)

/-- `packTreeResidues` agrees with `TreePack.packTree` whenever `m ≠ 0 → 0 < q` (at `m = 0`, it
embeds `cts 0` directly for every `q`, including `q = 0`). -/
theorem packTreeResidues_eq {m q ℓ : ℕ} (hq : m ≠ 0 → 0 < q) (b k : ℕ) (hk : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    packTreeResidues (2 ^ m) q b ℓ (List.ofFn fun r => kskResidues (ksk.keys r))
        (List.ofFn fun j => lweCtResidues (cts j)) =
      ctResidues (packTree b k hk ksk cts) := by
  cases m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [packTreeResidues, bitRevPerm, packTree_zero,
      lweToRLWEResidues_eq (d := 1) (fun h => absurd h (by decide))]
  | succ m =>
    have hqpos : 0 < q := hq (Nat.succ_ne_zero m)
    have hgt1 : 1 < 2 ^ (m + 1) := by
      have := Nat.two_pow_pos m
      rw [pow_succ']
      omega
    have hguard : (1 < 2 ^ (m + 1) && q = 0) = false := by simp [hgt1, hqpos.ne']
    rw [packTreeResidues, hguard, ite_eq_right Bool.false_ne_true]
    dsimp only
    have hinit : (List.ofFn fun j => lweCtResidues (cts j)).map
          (lweToRLWEResidues (2 ^ (m + 1)) q) =
        List.ofFn fun j => ctResidues (lweToRLWE (cts j)) := by
      simp [List.map_ofFn, Function.comp_def, lweToRLWEResidues_eq (fun _ => hqpos)]
    rw [hinit, bitRevPerm_ofFn, Nat.size_pow, List.length_ofFn, Nat.size_pow,
      Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel,
      packFold_pairAdjacent_eq hqpos b k hk ksk cts k le_rfl]
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, bitRev]

/-- `traceDownResidues` agrees with `TreePack.traceDown` whenever `s ≠ 0 → 0 < q` (at `s = 0`,
both sides return the input ciphertext unchanged for every `q`, including `q = 0`). -/
theorem traceDownResidues_eq {m q ℓ : ℕ} (b s : ℕ) (hs : s ≤ m) (hq : s ≠ 0 → 0 < q)
    (ksk : ExpandKey m m q ℓ) (ct : Ciphertext (2 ^ m) q) :
    traceDownResidues (2 ^ m) q b ℓ s (List.ofFn fun r => kskResidues (ksk.keys r))
        (ctResidues ct) =
      ctResidues (traceDown b s hs ksk ct) := by
  induction s generalizing ct with
  | zero => simp [traceDownResidues, traceDown_zero]
  | succ s ih =>
    have hqpos : 0 < q := hq (Nat.succ_ne_zero s)
    rw [traceDownResidues, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
      Nat.add_sub_cancel, Nat.sub_zero, List.getD_ofFn_of_lt _ (by omega),
      traceStepResidues_eq hqpos b ⟨s, by omega⟩, traceDown_succ]
    have hstep : ∀ y : ℕ, s - (y + 1) = s - 1 - y := fun _ => by omega
    have hfold_eq : (List.range s).foldl
        (fun x y => traceStepResidues (2 ^ m) q b ℓ (s - (y + 1))
          ((List.ofFn fun r => kskResidues (ksk.keys r)).getD (s - (y + 1)) []) x)
        (ctResidues (traceStep b ⟨s, by omega⟩ (ksk.keys ⟨s, by omega⟩) ct)) =
      traceDownResidues (2 ^ m) q b ℓ s (List.ofFn fun r => kskResidues (ksk.keys r))
        (ctResidues (traceStep b ⟨s, by omega⟩ (ksk.keys ⟨s, by omega⟩) ct)) := by
      unfold traceDownResidues
      congr 1
      funext x y
      rw [hstep y]
    rw [hfold_eq]
    exact ih (by omega) (fun _ => hqpos) _

/-- `packLWEsSparseResidues` agrees with `packLWEsSparse` on canonical residue representations
whenever `m ≠ 0 → 0 < q` (at `m = 0`, `packLWEsSparse` performs zero key switches and agrees for
every `q`, including `q = 0`). -/
theorem packLWEsSparseResidues_eq {m q ℓ : ℕ} (hq : m ≠ 0 → 0 < q) (b k : ℕ) (hk : k ≤ m)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ k) → LWECiphertext (2 ^ m) q) :
    packLWEsSparseResidues (2 ^ m) q b ℓ (List.ofFn fun r => kskResidues (ksk.keys r))
        (List.ofFn fun j => lweCtResidues (cts j)) =
      ctResidues (packLWEsSparse b k hk ksk cts) := by
  rw [packLWEsSparseResidues, Nat.size_pow, List.length_ofFn, Nat.size_pow, Nat.add_sub_cancel,
    Nat.add_sub_cancel, packTreeResidues_eq hq b k hk ksk cts,
    traceDownResidues_eq b (m - k) (Nat.sub_le m k) (fun hs => hq (by omega)),
    packLWEsSparse_eq_traceDown_packTree]

/-- `packLWEsScaledResidues` agrees with `packLWEsScaled` on canonical residue representations
whenever `m ≠ 0 → Odd q` (at `m = 0`, `(2 ^ 0 : ZMod q)⁻¹ = 1` holds for every `q`, including
`q = 0` and even `q`). -/
theorem packLWEsScaledResidues_eq {m q ℓ : ℕ} (hodd : m ≠ 0 → Odd q) (b : ℕ)
    (ksk : ExpandKey m m q ℓ) (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) :
    packLWEsScaledResidues (2 ^ m) q b ℓ (List.ofFn fun r => kskResidues (ksk.keys r))
        (List.ofFn fun j => lweCtResidues (cts j)) =
      ctResidues (packLWEsScaled b ksk cts) := by
  cases m with
  | zero =>
    rw [packLWEsScaledResidues, ite_eq_left (by decide), packLWEsScaled, packLWEs]
    have hsc : (fun j : Fin (2 ^ 0) => materializeLWECt
        ⟨(2 ^ 0 : ZMod q)⁻¹ • (cts j).mask, (2 ^ 0 : ZMod q)⁻¹ * (cts j).body⟩) = cts := by
      funext j
      rw [materializeLWECt_eq]
      cases cts j
      simp
    rw [hsc]
    exact packLWEsSparseResidues_eq (fun h => absurd rfl h) b 0 le_rfl ksk cts
  | succ m =>
    have hq_odd : Odd q := hodd (Nat.succ_ne_zero m)
    have : NeZero q := ⟨hq_odd.pos.ne'⟩
    have hd1 : ¬ 2 ^ (m + 1) ≤ 1 := by
      have := Nat.two_pow_pos m
      rw [pow_succ']
      omega
    have hcop : Nat.Coprime (2 ^ (m + 1)) q :=
      ((Nat.coprime_two_right.mpr hq_odd).pow_right (m + 1)).symm
    have hinv_eq : BinaryGcd.modInv (2 ^ (m + 1)) q = ((2 ^ (m + 1) : ZMod q)⁻¹).val := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        BinaryGcd.modInv_eq_zmod_inv_val hq_odd.pos hcop
    let inv := BinaryGcd.modInv (2 ^ (m + 1)) q
    have hsc_list : (List.ofFn fun j => lweCtResidues (cts j)).map
          (fun ct => (scaleResidues q inv ct.1, inv * (ct.2 % q) % q)) =
        List.ofFn fun j : Fin (2 ^ (m + 1)) =>
          lweCtResidues (materializeLWECt
            ⟨(2 ^ (m + 1) : ZMod q)⁻¹ • (cts j).mask,
             (2 ^ (m + 1) : ZMod q)⁻¹ * (cts j).body⟩) := by
      refine List.ext_getElem (by simp) fun j _ _ => ?_
      simp only [List.getElem_map, List.getElem_ofFn, lweCtResidues, materializeLWECt_eq,
        scaleResidues_polyResidues, inv, hinv_eq]
      apply Prod.ext
      · rw [ZMod.natCast_zmod_val]
      · rw [Nat.mod_eq_of_lt (ZMod.val_lt _),
          ← ZMod.val_natCast_of_lt (Nat.mod_lt _ hq_odd.pos),
          ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [packLWEsScaledResidues, ite_eq_right hd1, packLWEsScaled, packLWEs]
    dsimp only
    rw [hsc_list]
    exact packLWEsSparseResidues_eq (fun _ => hq_odd.pos) b (m + 1) le_rfl ksk _

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

private theorem ct_bounds_add (d q : ℕ) (hq : 0 < q) (a b : List ℕ × List ℕ)
    (ha : a.1.length ≤ d ∧ a.2.length ≤ d) :
    (ctAddResidues q a b).1.length ≤ d ∧ (ctAddResidues q a b).2.length ≤ d ∧
      (∀ r ∈ (ctAddResidues q a b).1, r < q) ∧ (∀ r ∈ (ctAddResidues q a b).2, r < q) := by
  have hadd (l₁ l₂ : List ℕ) (h₁ : l₁.length ≤ d) :
      (addResidues q l₁ l₂).length ≤ d ∧ ∀ r ∈ addResidues q l₁ l₂, r < q :=
    ⟨by simp only [addResidues, List.length_map, List.length_zip]
        exact (Nat.min_le_left _ _).trans h₁,
     fun _ hr => by
       rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
       exact Nat.mod_lt _ hq⟩
  exact ⟨(hadd _ _ ha.1).1, (hadd _ _ ha.2).1, (hadd _ _ ha.1).2, (hadd _ _ ha.2).2⟩

/-- `lweToRLWEResidues` is computable in polynomial time with unary `d` and binary `q` and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_lweToRLWEResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun x => lweToRLWEResidues (d x) (q x) (ct x)) enc encCtResidues := by
  realize_ppt [lweToRLWEResidues]

private theorem computableInPolyTime_sizeSubOne {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => (n x).size - 1) enc encUnary := by
  have hs : ComputableInPolyTime (fun x => (n x).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  realize_ppt

private theorem computableInPolyTime_powMinSize {α : Type} {enc : α ↪ List Bool}
    {d r : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => 2 ^ min (r x) ((d x).size - 1)) enc encNat := by
  have hr' : ComputableInPolyTime (fun x => min (r x) ((d x).size - 1)) enc encUnary := by
    simpa only [Nat.min_comm] using
      ComputableInPolyTime.binary_min_unary' (computableInPolyTime_sizeSubOne hd) hr
  exact ComputableInPolyTime.binary_two_pow.comp hr'

/-- `packStepResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`,
`r`, `ksk_r`, `ctE`, and `ctO`. -/
@[fun_prop]
theorem computableInPolyTime_packStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ r : α → ℕ} {ksk_r : α → List (List ℕ × List ℕ)}
    {ctE ctO : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hksk : ComputableInPolyTime ksk_r enc encKeySwitchKeyResidues)
    (hE : ComputableInPolyTime ctE enc encCtResidues)
    (hO : ComputableInPolyTime ctO enc encCtResidues) :
    ComputableInPolyTime
      (fun x => packStepResidues (d x) (q x) (b x) (ℓ x) (r x) (ksk_r x) (ctE x) (ctO x))
      enc encCtResidues := by
  have hp2 := computableInPolyTime_powMinSize hd hr
  realize_ppt [packStepResidues]

/-- `traceStepResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`,
`r`, `ksk_r`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_traceStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ r : α → ℕ} {ksk_r : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hksk : ComputableInPolyTime ksk_r enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => traceStepResidues (d x) (q x) (b x) (ℓ x) (r x) (ksk_r x) (ct x))
      enc encCtResidues := by
  have hp2 := computableInPolyTime_powMinSize hd hr
  realize_ppt [traceStepResidues]

private theorem ct_bounds_packStep (d q b ℓ r : ℕ) (ksk_r : List (List ℕ × List ℕ))
    (ctE ctO : List ℕ × List ℕ) (hE : ctE.1.length ≤ d ∧ ctE.2.length ≤ d) :
    let res := packStepResidues d q b ℓ r ksk_r ctE ctO
    res.1.length ≤ d ∧ res.2.length ≤ d ∧ (∀ x ∈ res.1, x < q) ∧ (∀ x ∈ res.2, x < q) := by
  by_cases h0 : d = 0 ∨ q = 0
  · rcases h0 with rfl | rfl <;> simp [packStepResidues]
  push Not at h0
  have hq : 0 < q := Nat.pos_of_ne_zero h0.2
  have hsum := ct_bounds_add d q hq ctE (ctMonomialMulResidues d q (2 ^ min r (d.size - 1)) ctO) hE
  simpa [packStepResidues, h0.1, h0.2] using
    ct_bounds_add d q hq (ctAddResidues q ctE _) _ ⟨hsum.1, hsum.2.1⟩

/-- `packTreeResidues` is computable in polynomial time with unary `d` and binary `q`, `b`, `ℓ`,
`ksk`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_packTreeResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {ksk : α → List (List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksk : ComputableInPolyTime ksk enc (encList encKeySwitchKeyResidues))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x => packTreeResidues (d x) (q x) (b x) (ℓ x) (ksk x) (cts x))
      enc encCtResidues := by
  have hitemB : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) := by
    growth_poly [show PolyBounded (fun x => (enc x).length) d by
      simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length,
      hq.polyBounded_length]
  have hctsB := hcts.polyBounded_length.mono fun _ => length_le_length_encList encLWECtResidues _
  let leaves (x : α) := bitRevPerm ((cts x).map (lweToRLWEResidues (d x) (q x)))
  have hleaves : ComputableInPolyTime leaves enc (encList encCtResidues) :=
    ComputableInPolyTime.bitRevPerm encCtResidues (by realize_ppt)
  let encP := encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat) (encList encKeySwitchKeyResidues))
  have hstep := (ComputableInPolyTime.pairAdjacentWith (encP := encProd encP encUnary)
    (encA := encCtResidues) (encB := encCtResidues)
    (f := fun pt c₀ c₁ => packStepResidues pt.1.1.1 pt.1.1.2 pt.1.2.1.1 pt.1.2.1.2
      (pt.1.1.1.size - 1 - 1 - pt.2) (pt.1.2.2.getD (pt.1.1.1.size - 1 - 1 - pt.2) []) c₀ c₁)
    (by realize_ppt)).comp (by realize_ppt : ComputableInPolyTime (fun w => ((w.1.1, w.2), w.1.2))
      (encProd (encProd encP (encList encCtResidues)) encUnary)
      (encStreamInput (encProd encP encUnary) encCtResidues))
  have hpack := ComputableInPolyTime.foldlWith_inv (encP := encP) (encB := encList encCtResidues)
    (encA := encUnary) (step := fun p xs t => pairAdjacent (packStepResidues p.1.1 p.1.2 p.2.1.1
      p.2.1.2 (p.1.1.size - 1 - 1 - t) (p.2.2.getD (p.1.1.size - 1 - 1 - t) [])) xs)
    ((hd.prod hq).prod ((hb.prod hℓ).prod hksk))
    (ComputableInPolyTime.range.comp (computableInPolyTime_sizeSubOne
      ((ComputableInPolyTime.length encLWECtResidues).comp hcts))) hleaves hstep
    (fun x xs => xs.length ≤ (cts x).length ∧ (∀ c ∈ xs, c.1.length ≤ d x ∧ c.2.length ≤ d x) ∧
      (xs = leaves x ∨ ∀ c ∈ xs, (∀ r ∈ c.1, r < q x) ∧ (∀ r ∈ c.2, r < q x)))
    (fun x => ⟨by simp [leaves, bitRevPerm_length], fun c hc => by
      obtain ⟨ct, _, rfl⟩ := List.mem_map.mp (bitRevPerm_mem hc)
      simp [lweToRLWEResidues, negacyclicRevResidues], Or.inl rfl⟩)
    (fun x xs t _ ⟨hl, hlen, _⟩ =>
      let ⟨hl', hma⟩ := ComputableInOWithOutput.pairAdjacent_mem_args xs
      ⟨hl'.trans hl,
        fun c hc => let ⟨a₀, ha, _, _, hr⟩ := hma c hc
          let b := ct_bounds_packStep (d x) (q x) (b x) (ℓ x) _ _ _ _ (hlen a₀ ha)
          hr ▸ ⟨b.1, b.2.1⟩,
        Or.inr fun c hc => let ⟨a₀, ha, _, _, hr⟩ := hma c hc
          let b := ct_bounds_packStep (d x) (q x) (b x) (ℓ x) _ _ _ _ (hlen a₀ ha)
          hr ▸ ⟨b.2.2.1, b.2.2.2⟩⟩)
    (size := fun x => (encList encCtResidues (leaves x)).length +
      (cts x).length * (2 * (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1) + 1))
    (by growth_poly [hleaves.polyBounded_length, hctsB, hitemB])
    (fun x xs ⟨hl, hlen, hor⟩ => hor.elim (fun heq => by
      rw [heq]
      omega) fun hlt =>
      (length_encList_le_mul encCtResidues hl fun c hc =>
        encCtResidues_length_le_of_bounds _ _ c
          ⟨(hlen c hc).1, (hlen c hc).2, (hlt c hc).1, (hlt c hc).2⟩).trans (by omega))
  realize_ppt [packTreeResidues]

/-- `traceDownResidues` is computable in polynomial time with unary `d` and `s` and binary `q`,
`b`, `ℓ`, `ksk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_traceDownResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ s : α → ℕ} {ksk : α → List (List (List ℕ × List ℕ))}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hs : ComputableInPolyTime s enc encUnary)
    (hksk : ComputableInPolyTime ksk enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => traceDownResidues (d x) (q x) (b x) (ℓ x) (s x) (ksk x) (ct x))
      enc encCtResidues := by
  let step (p : ((ℕ × ℕ) × ((ℕ × ℕ) × List (List (List ℕ × List ℕ)))) × ℕ)
      (acc : List ℕ × List ℕ) (t : ℕ) :=
    traceStepResidues p.1.1.1 p.1.1.2 p.1.2.1.1 p.1.2.1.2 (p.2 - 1 - t)
      (p.1.2.2.getD (p.2 - 1 - t) []) acc
  have hctB : PolyBounded (fun x => (enc x).length)
      (fun x => max (ct x).1.length (ct x).2.length) :=
    hct.polyBounded_length.mono fun x => by
      have hlen : (encCtResidues (ct x)).length =
          2 * (encList encNat (ct x).1).length + 1 + (encList encNat (ct x).2).length := by
        simp [encCtResidues, encProd_apply, List.length_append, length_delimit]
      exact max_le
        ((length_le_length_encList encNat _).trans (by omega))
        ((length_le_length_encList encNat _).trans (by omega))
  exact ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd (encProd encUnary encNat)
      (encProd (encProd encNat encNat) (encList encKeySwitchKeyResidues))) encUnary)
    (encB := encCtResidues) (encA := encUnary) (step := step)
    (((hd.prod hq).prod ((hb.prod hℓ).prod hksk)).prod hs)
    (ComputableInPolyTime.range.comp hs) hct (by realize_ppt [step])
    (fun x acc => acc = ct x ∨
      acc.1.length ≤ max (ct x).1.length (ct x).2.length ∧
      acc.2.length ≤ max (ct x).1.length (ct x).2.length ∧
      (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x))
    (fun _ => Or.inl rfl)
    (fun x acc _ _ hacc => Or.inr <| by
      by_cases h0 : d x = 0 ∨ q x = 0
      · rcases h0 with hd0 | hq0
        · simp [step, traceStepResidues, hd0]
        · simp [step, traceStepResidues, hq0]
      · push Not at h0
        have hl : acc.1.length ≤ max (ct x).1.length (ct x).2.length ∧
            acc.2.length ≤ max (ct x).1.length (ct x).2.length :=
          hacc.elim (fun heq => by
            subst heq
            exact ⟨le_max_left _ _, le_max_right _ _⟩)
            fun h => ⟨h.1, h.2.1⟩
        simpa [step, traceStepResidues, h0.1, h0.2] using
          ct_bounds_add (max (ct x).1.length (ct x).2.length) (q x) (Nat.pos_of_ne_zero h0.2)
            acc _ hl)
    (size := fun x => (encCtResidues (ct x)).length +
      (3 * (max (ct x).1.length (ct x).2.length * (2 * (encNat (q x)).length + 1)) + 1))
    (by growth_poly [hct.polyBounded_length, hctB, hq.polyBounded_length])
    (fun x acc h => h.elim (fun heq => by
      subst heq
      exact Nat.le_add_right _ _)
      fun hb => (encCtResidues_length_le_of_bounds _ _ acc hb).trans (Nat.le_add_left _ _))

/-- `packLWEsSparseResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, `ksk`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_packLWEsSparseResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {ksk : α → List (List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksk : ComputableInPolyTime ksk enc (encList encKeySwitchKeyResidues))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => packLWEsSparseResidues (d x) (q x) (b x) (ℓ x) (ksk x) (cts x))
      enc encCtResidues := by
  have hs := ComputableInPolyTime.unary_sub' (computableInPolyTime_sizeSubOne hd)
    (computableInPolyTime_sizeSubOne ((ComputableInPolyTime.length encLWECtResidues).comp hcts))
  exact computableInPolyTime_traceDownResidues hd hq hb hℓ hs hksk
    (computableInPolyTime_packTreeResidues hd hq hb hℓ hksk hcts)

/-- `packLWEsScaledResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, `ksk`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_packLWEsScaledResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {ksk : α → List (List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksk : ComputableInPolyTime ksk enc (encList encKeySwitchKeyResidues))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => packLWEsScaledResidues (d x) (q x) (b x) (ℓ x) (ksk x) (cts x))
      enc encCtResidues := by
  realize_ppt [packLWEsScaledResidues]

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

-- Active `m = 2` (`d = 4, q = 17, b = 3, ℓ = 2`) witness pinning computed outputs and agreement
-- for all eight native tree-packing operations on nonzero keys and LWE ciphertexts.
private example :
    let p (a b c e : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![a, b, c, e]
    let k0 : KeySwitchKey (2 ^ 2) 17 2 := ⟨![⟨p 1 2 0 3, p 4 1 2 0⟩, ⟨p 5 0 1 2, p 3 6 0 1⟩]⟩
    let k1 : KeySwitchKey (2 ^ 2) 17 2 := ⟨![⟨p 2 3 1 0, p 6 2 0 4⟩, ⟨p 1 4 2 3, p 0 5 3 2⟩]⟩
    let ek : ExpandKey 2 2 17 2 := ⟨![k0, k1]⟩
    let c0 : LWECiphertext (2 ^ 2) 17 := ⟨![3, 5, 7, 11], 2⟩
    let c1 : LWECiphertext (2 ^ 2) 17 := ⟨![1, 4, 6, 2], 9⟩
    let c2 : LWECiphertext (2 ^ 2) 17 := ⟨![8, 3, 5, 1], 7⟩
    let c3 : LWECiphertext (2 ^ 2) 17 := ⟨![2, 6, 4, 10], 13⟩
    let k0L := [([1, 2, 0, 3], [4, 1, 2, 0]), ([5, 0, 1, 2], [3, 6, 0, 1])]
    let k1L := [([2, 3, 1, 0], [6, 2, 0, 4]), ([1, 4, 2, 3], [0, 5, 3, 2])]
    let c0L := ([3, 5, 7, 11], 2)
    let c1L := ([1, 4, 6, 2], 9)
    let c2L := ([8, 3, 5, 1], 7)
    let c3L := ([2, 6, 4, 10], 13)
    let r0L := ([3, 6, 10, 12], [2, 0, 0, 0])
    let psL := ([7, 14, 14, 8], [1, 0, 6, 5])
    let tsL := ([12, 1, 2, 3], [10, 1, 3, 9])
    lweToRLWEResidues 4 17 c0L = r0L ∧
    bitRevPerm [([0], [0]), ([1], [0]), ([2], [0]), ([3], [0])] =
      [([0], [0]), ([2], [0]), ([1], [0]), ([3], [0])] ∧
    packStepResidues 4 17 3 2 1 k1L r0L (lweToRLWEResidues 4 17 c1L) = psL ∧
    traceStepResidues 4 17 3 2 0 k0L psL = tsL ∧
    packTreeResidues 4 17 3 2 [k0L, k1L] [c0L, c1L] = psL ∧
    traceDownResidues 4 17 3 2 1 [k0L, k1L] psL = tsL ∧
    packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L] = tsL ∧
    packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
      ([13, 11, 5, 5], [1, 0, 4, 4]) ∧
    packLWEsScaledResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
      ([9, 16, 13, 13], [2, 8, 13, 6]) ∧
    lweToRLWEResidues 4 17 c0L = ctResidues (lweToRLWE c0) ∧
    packStepResidues 4 17 3 2 1 k1L r0L (lweToRLWEResidues 4 17 c1L) =
      ctResidues (packStep 3 ⟨1, by decide⟩ k1 (lweToRLWE c0) (lweToRLWE c1)) ∧
    traceStepResidues 4 17 3 2 0 k0L psL =
      ctResidues (traceStep 3 ⟨0, by decide⟩ k0
        (packStep 3 ⟨1, by decide⟩ k1 (lweToRLWE c0) (lweToRLWE c1))) ∧
    packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L] =
      ctResidues (packLWEsSparse 3 1 (by decide) ek ![c0, c1]) ∧
    packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
      ctResidues (packLWEs 3 ek ![c0, c1, c2, c3]) ∧
    packLWEsScaledResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
      ctResidues (packLWEsScaled 3 ek ![c0, c1, c2, c3]) := by
  intro p k0 k1 ek c0 c1 c2 c3 k0L k1L c0L c1L c2L c3L r0L psL tsL
  have hc0 : lweCtResidues c0 = c0L := by decide
  have hc1 : lweCtResidues c1 = c1L := by decide
  have hk0 : kskResidues k0 = k0L := by decide
  have hk1 : kskResidues k1 = k1L := by decide
  have hr0 := lweToRLWEResidues_eq (d := 2 ^ 2) (q := 17) (fun _ => by decide) c0
  have hr1 := lweToRLWEResidues_eq (d := 2 ^ 2) (q := 17) (fun _ => by decide) c1
  rw [hc0] at hr0
  rw [hc1] at hr1
  change lweToRLWEResidues 4 17 c0L = ctResidues (lweToRLWE c0) at hr0
  change lweToRLWEResidues 4 17 c1L = ctResidues (lweToRLWE c1) at hr1
  have hr0_pin : lweToRLWEResidues 4 17 c0L = r0L := by decide
  have hbr_pin : bitRevPerm [([0], [0]), ([1], [0]), ([2], [0]), ([3], [0])] =
      [([0], [0]), ([2], [0]), ([1], [0]), ([3], [0])] := by decide
  have hps_pin : packStepResidues 4 17 3 2 1 k1L r0L (lweToRLWEResidues 4 17 c1L) = psL := by
    decide +kernel
  have hts_pin : traceStepResidues 4 17 3 2 0 k0L psL = tsL := by decide +kernel
  have hpt_pin : packTreeResidues 4 17 3 2 [k0L, k1L] [c0L, c1L] = psL := by decide +kernel
  have htd_pin : traceDownResidues 4 17 3 2 1 [k0L, k1L] psL = tsL := by decide +kernel
  have hsp_pin : packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L] = tsL := by decide +kernel
  have hfl_pin : packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
      ([13, 11, 5, 5], [1, 0, 4, 4]) := by decide +kernel
  have hsc_pin : packLWEsScaledResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
      ([9, 16, 13, 13], [2, 8, 13, 6]) := by decide +kernel
  have hps := packStepResidues_eq (m := 2) (q := 17) (by decide) 3 ⟨1, by decide⟩ k1
    (lweToRLWE c0) (lweToRLWE c1)
  rw [hk1, ← hr0, hr0_pin, ← hr1] at hps
  change packStepResidues 4 17 3 2 1 k1L r0L (lweToRLWEResidues 4 17 c1L) =
    ctResidues (packStep 3 ⟨1, by decide⟩ k1 (lweToRLWE c0) (lweToRLWE c1)) at hps
  have hts := traceStepResidues_eq (m := 2) (q := 17) (by decide) 3 ⟨0, by decide⟩ k0
    (packStep 3 ⟨1, by decide⟩ k1 (lweToRLWE c0) (lweToRLWE c1))
  rw [hk0, ← hps, hps_pin] at hts
  change traceStepResidues 4 17 3 2 0 k0L psL =
    ctResidues (traceStep 3 ⟨0, by decide⟩ k0
      (packStep 3 ⟨1, by decide⟩ k1 (lweToRLWE c0) (lweToRLWE c1))) at hts
  have hsp := packLWEsSparseResidues_eq (m := 2) (q := 17) (fun _ => by decide) 3 1 (by decide)
    ek ![c0, c1]
  have hfl := packLWEsSparseResidues_eq (m := 2) (q := 17) (fun _ => by decide) 3 2 le_rfl
    ek ![c0, c1, c2, c3]
  have hsc := packLWEsScaledResidues_eq (m := 2) (q := 17) (fun _ => ⟨8, rfl⟩) 3
    ek ![c0, c1, c2, c3]
  have hekL : (List.ofFn fun r => kskResidues (ek.keys r)) = [k0L, k1L] := by decide
  have hc2L : (List.ofFn fun j : Fin (2 ^ 1) => lweCtResidues (![c0, c1] j)) = [c0L, c1L] := by
    decide
  have hc4L : (List.ofFn fun j : Fin (2 ^ 2) => lweCtResidues (![c0, c1, c2, c3] j)) =
      [c0L, c1L, c2L, c3L] := by decide
  rw [hekL, hc2L] at hsp
  rw [hekL, hc4L] at hfl hsc
  change packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L] =
    ctResidues (packLWEsSparse 3 1 (by decide) ek ![c0, c1]) at hsp
  change packLWEsSparseResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
    ctResidues (packLWEs 3 ek ![c0, c1, c2, c3]) at hfl
  change packLWEsScaledResidues 4 17 3 2 [k0L, k1L] [c0L, c1L, c2L, c3L] =
    ctResidues (packLWEsScaled 3 ek ![c0, c1, c2, c3]) at hsc
  exact ⟨hr0_pin, hbr_pin, hps_pin, hts_pin, hpt_pin, htd_pin, hsp_pin, hfl_pin, hsc_pin,
    hr0, hps, hts, hsp, hfl, hsc⟩

-- Closed `0`-binder boundaries (`d = 0, 1` at `q = 0`; `m = 0` and `s = 0` at `q = 0, 2`).
private example :
    let ct00 : LWECiphertext 0 0 := ⟨Fin.elim0, 0⟩
    let ct10 : LWECiphertext 1 0 := ⟨![3], 5⟩
    let ct12 : LWECiphertext 1 2 := ⟨![1], 1⟩
    let ek00 : ExpandKey 0 0 0 0 := ⟨Fin.elim0⟩
    let ek02 : ExpandKey 0 0 2 0 := ⟨Fin.elim0⟩
    let k10 : KeySwitchKey 2 0 1 := ⟨![⟨0, 0⟩]⟩
    lweToRLWEResidues 0 0 (lweCtResidues ct00) = ctResidues (lweToRLWE ct00) ∧
    lweToRLWEResidues 1 0 (lweCtResidues ct10) = ctResidues (lweToRLWE ct10) ∧
    packTreeResidues 1 0 0 0 [] (List.ofFn fun j => lweCtResidues (![ct10] j)) =
      ctResidues (packTree 0 0 le_rfl ek00 ![ct10]) ∧
    traceDownResidues 2 0 1 1 0 [kskResidues k10] (ctResidues (⟨0, 0⟩ : Ciphertext 2 0)) =
      ctResidues (traceDown 1 0 (Nat.zero_le 1) (⟨![k10]⟩ : ExpandKey 1 1 0 1) ⟨0, 0⟩) ∧
    packLWEsSparseResidues 1 0 0 0 [] (List.ofFn fun j => lweCtResidues (![ct10] j)) =
      ctResidues (packLWEsSparse 0 0 le_rfl ek00 ![ct10]) ∧
    packLWEsScaledResidues 1 0 0 0 [] (List.ofFn fun j => lweCtResidues (![ct10] j)) =
      ctResidues (packLWEsScaled 0 ek00 ![ct10]) ∧
    packLWEsScaledResidues 1 2 0 0 [] (List.ofFn fun j => lweCtResidues (![ct12] j)) =
      ctResidues (packLWEsScaled 0 ek02 ![ct12]) := by
  intro ct00 ct10 ct12 ek00 ek02 k10
  exact ⟨lweToRLWEResidues_eq (fun h => absurd h (by decide)) ct00,
    lweToRLWEResidues_eq (fun h => absurd h (by decide)) ct10,
    (by simpa using packTreeResidues_eq (m := 0) (q := 0) (fun h => absurd rfl h) 0 0 le_rfl
          ek00 ![ct10]),
    (by simpa using traceDownResidues_eq (m := 1) (q := 0) 1 0 (Nat.zero_le 1)
          (fun h => absurd rfl h) (⟨![k10]⟩ : ExpandKey 1 1 0 1) ⟨0, 0⟩),
    packLWEsSparseResidues_eq (fun h => absurd rfl h) 0 0 le_rfl ek00 ![ct10],
    packLWEsScaledResidues_eq (fun h => absurd rfl h) 0 ek00 ![ct10],
    packLWEsScaledResidues_eq (fun h => absurd rfl h) 0 ek02 ![ct12]⟩

-- Concrete `≠` separations for every kept `0 < q` guard (`q = 0`).
private example :
    let k10 : KeySwitchKey 2 0 1 := ⟨![⟨0, 0⟩]⟩
    let ek10 : ExpandKey 1 1 0 1 := ⟨![k10]⟩
    let c20 : LWECiphertext 2 0 := ⟨![0, 1], 0⟩
    lweToRLWEResidues 2 0 (lweCtResidues c20) ≠ ctResidues (lweToRLWE c20) ∧
    packStepResidues 2 0 1 1 0 (kskResidues k10)
        (ctResidues (⟨0, 0⟩ : Ciphertext 2 0)) (ctResidues (⟨0, 0⟩ : Ciphertext 2 0)) ≠
      ctResidues (packStep 1 ⟨0, Nat.zero_lt_one⟩ k10 ⟨0, 0⟩ ⟨0, 0⟩) ∧
    traceStepResidues 2 0 1 1 0 (kskResidues k10) (ctResidues (⟨0, 0⟩ : Ciphertext 2 0)) ≠
      ctResidues (traceStep 1 ⟨0, Nat.zero_lt_one⟩ k10 ⟨0, 0⟩) ∧
    packTreeResidues 2 0 1 1 [kskResidues k10] [lweCtResidues c20] ≠
      ctResidues (packTree 1 0 (by decide) ek10 ![c20]) ∧
    traceDownResidues 2 0 1 1 1 [kskResidues k10] (ctResidues (⟨0, 0⟩ : Ciphertext 2 0)) ≠
      ctResidues (traceDown 1 1 le_rfl ek10 ⟨0, 0⟩) ∧
    packLWEsSparseResidues 2 0 1 1 [kskResidues k10] [lweCtResidues c20] ≠
      ctResidues (packLWEsSparse 1 0 (by decide) ek10 ![c20]) ∧
    packLWEsScaledResidues 2 0 1 1 [kskResidues k10] [lweCtResidues c20, lweCtResidues c20] ≠
      ctResidues (packLWEsScaled 1 ek10 ![c20, c20]) := by
  intro k10 ek10 c20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => p.1.getD 1 0) h
    have hl : (lweToRLWEResidues 2 0 (lweCtResidues c20)).1.getD 1 0 = 0 := by decide
    have hr : (ctResidues (lweToRLWE c20)).1.getD 1 0 = 1 := by decide +kernel
    rw [hl, hr] at this
    exact absurd this (by decide)
  · intro h
    have := congrArg (fun p => p.1.length) h
    simp [packStepResidues, ctResidues, polyResidues] at this
  · intro h
    have := congrArg (fun p => p.1.length) h
    simp [traceStepResidues, ctResidues, polyResidues] at this
  · intro h
    have := congrArg (fun p => p.1.length) h
    simp [packTreeResidues, packTree_zero, ctResidues, polyResidues] at this
  · intro h
    have := congrArg (fun p => p.1.length) h
    simp [traceDownResidues, traceStepResidues, traceDown_succ, traceDown_zero,
      ctResidues, polyResidues] at this
  · intro h
    have := congrArg (fun p => p.1.length) h
    have hs2 : Nat.size 2 - 1 = 1 := by decide
    simp [packLWEsSparseResidues, packTreeResidues, traceDownResidues, traceStepResidues, hs2,
      ctResidues, polyResidues] at this
  · intro h
    have := congrArg (fun p => p.1.length) h
    simp [packLWEsScaledResidues, packLWEsSparseResidues, packTreeResidues, traceDownResidues,
      traceStepResidues, ctResidues, polyResidues] at this

-- Concrete `≠` separation for the `Odd q` guard on `packLWEsScaledResidues` (`q = 2`).
private example :
    let k12 : KeySwitchKey 2 2 1 := ⟨![⟨0, Negacyclic.ofCoeffs ![1, 0]⟩]⟩
    let ek12 : ExpandKey 1 1 2 1 := ⟨![k12]⟩
    let c2a : LWECiphertext 2 2 := ⟨![1, 0], 1⟩
    let c2b : LWECiphertext 2 2 := ⟨![0, 0], 0⟩
    packLWEsScaledResidues 2 2 1 1 [kskResidues k12] [lweCtResidues c2a, lweCtResidues c2b] ≠
      ctResidues (packLWEsScaled 1 ek12 ![c2a, c2b]) := by
  intro k12 ek12 c2a c2b h
  have := congrArg (fun p => p.2.getD 0 0) h
  have hkL : kskResidues k12 = [([0, 0], [1, 0])] := by decide
  have haL : lweCtResidues c2a = ([1, 0], 1) := by decide
  have hbL : lweCtResidues c2b = ([0, 0], 0) := by decide
  have hl : (packLWEsScaledResidues 2 2 1 1 [kskResidues k12]
      [lweCtResidues c2a, lweCtResidues c2b]).2.getD 0 0 = 1 := by
    rw [hkL, haL, hbL, packLWEsScaledResidues, ite_eq_right (by decide)]
    dsimp only
    rw [show BinaryGcd.modInv 2 2 = 1 by decide +kernel]
    decide +kernel
  have hr : (ctResidues (packLWEsScaled 1 ek12 ![c2a, c2b])).2.getD 0 0 = 0 := by
    have hinv : (2 ^ 1 : ZMod 2)⁻¹ = 0 := by decide +kernel
    have hsc : (fun j : Fin (2 ^ 1) => materializeLWECt
        ⟨(2 ^ 1 : ZMod 2)⁻¹ • (![c2a, c2b] j).mask, (2 ^ 1 : ZMod 2)⁻¹ * (![c2a, c2b] j).body⟩) =
        fun _ => ⟨0, 0⟩ := by
      funext j
      rw [materializeLWECt_eq, hinv]
      cases ![c2a, c2b] j
      simp
    have hz : lweToRLWE (⟨0, 0⟩ : LWECiphertext (2 ^ 1) 2) = 0 := by
      ext i <;> simp [lweToRLWE, materializeCiphertext_eq, negacyclicRev, negacyclicRevInv]
    have hps0 : packStep (m := 1) 1 0 k12 0 0 = 0 := by
      ext <;> simp [packStep, materializeCiphertext_eq, automorphKeySwitch, keySwitch,
        keySwitchWith, Ciphertext.mulConst, Ciphertext.mapAut, polyDecomp, castPoly,
        mapPoly, -rotMatrix_mulVec, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]
    dsimp only [packLWEsScaled]
    rw [hsc, packLWEs, packLWEsSparse_eq_traceDown_packTree, packTree_succ, packTree_zero,
      traceDown_zero]
    simp [hz, hps0, ek12, ctResidues, polyResidues]
  rw [hl, hr] at this
  exact absurd this (by decide)

end Cslib.Crypto.RLWE.TreePack
