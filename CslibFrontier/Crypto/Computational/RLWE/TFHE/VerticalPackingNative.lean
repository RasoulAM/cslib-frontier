/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.VerticalPacking

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Vertical Packing and Vertically Packed WoP-PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for TFHE vertical packing
and vertically packed without-padding programmable bootstrapping
(`CslibFrontier/Crypto/Computational/RLWE/TFHE/VerticalPacking.lean`) over `Negacyclic (ZMod q) d`
and `LWECiphertext n q`:

1. **Packed LUT polynomials** (`packLUTPolyResidues`): extracts the `idxHi`-th block of
   `2 ^ k_lo` entries from `table` into a length-`d` coefficient list modulo `q`, using
   `s := table.length.size` so `stride := 2 ^ min s k_lo` stays bounded while keeping `q`, `k_lo`,
   and `idxHi` binary (`encNat`) and only `d` unary (`encUnary`).
2. **Vertical packing** (`verticalPackResidues`): derives `k_lo := selsLo.length` and
   `k_hi := selsHi.length`, guards `k_hi < table.length.size` so `2 ^ k_hi ≤ table.length`, builds
   the `2 ^ k_hi` packed trivial leaves via `packLUTPolyResidues`, evaluates `cmuxTreeResidues`,
   computes rotation masks via `Turing.MultiTapeTM.powMod`, runs `blindRotateAccResidues`, and
   applies `sampleExtractResidues`. Fails closed to `([], 0)` when `d = 0`, when `q = 0` with
   active parameters, or when `table.length.size ≤ selsHi.length`, and short-circuits to
   `(List.replicate d 0, table.getD 0 0 % q)` when `(selsHi.isEmpty && selsLo.isEmpty) || b = 0 ||
   ℓ = 0`.
3. **Vertically packed WoP-PBS** (`wopPBSVerticalResidues`): caps `k_hi' := min k_hi table.length`
   and `k_lo' := min k_lo table.length` (matching `(k_hi, k_lo)` on canonical length-`2 ^ (k_hi +
   k_lo)` tables while keeping both binary), runs `extractBitsResidues`, maps
   `circuitBootstrapResidues`, splits selectors via `take k_lo'` and `drop k_lo'`, evaluates
   `verticalPackResidues`, and applies `lweKeySwitchResidues`. Short-circuits when `k_hi' + k_lo' =
   0`, `ℓ_out = 0`, `b_out = 0`, `ℓ_pf = 0`, or `b_pf = 0`.

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.packLUTPoly`, `TFHE.verticalPack`, and `TFHE.wopPBSVertical`, reusing
`cmuxTreeResidues`, `blindRotateAccResidues`, `sampleExtractResidues`, `lweKeySwitchResidues`,
`extractBitsResidues`, `circuitBootstrapResidues`, `Turing.MultiTapeTM.powMod`, and all residue
encodings from `TFHE.LargePrecisionNative`, `TFHE.FullDomainNative`, `TFHE.Native`, and
`CMuxTree.Native`.

* In `packLUTPolyResidues`, only `d` uses unary `encUnary`; `q`, `k_lo`, `idxHi`, and `table` use
  binary `encNat`.
* In `verticalPackResidues`, only `d` uses unary `encUnary`; `q`, `b`, `ℓ`, selector lists, and
  `table` use binary `encNat`.
* In `wopPBSVerticalResidues`, only `d` and `ℓ_out` use unary `encUnary` (`ℓ_out` is the
  intermediate RGSW gadget length produced by `circuitBootstrapResidues`, matching
  `TFHE.FullDomainNative` and `TFHE.LargePrecisionNative`); `q`, `k_hi`, `k_lo`, `b_br`, `b_pf`,
  `b_out`, `ℓ_br`, `ℓ_pf`, `b_ks`, `ℓ_ks`, keys, `table`, and `ct` use binary `encNat`.

Noise sampling, sub-Gaussian analysis, and computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.packLUTPolyResidues`: native packed LUT polynomial slice realizing
  `TFHE.packLUTPoly`.
* `Cslib.Crypto.RLWE.TFHE.verticalPackResidues`: native vertical packing realizing
  `TFHE.verticalPack`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSVerticalResidues`: native vertically packed without-padding PBS
  realizing `TFHE.wopPBSVertical`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.packLUTPolyResidues_eq`: unconditional agreement with `TFHE.packLUTPoly`
  for all `d`, `q`, `k_hi`, `k_lo`, including `q = 0`.
* `Cslib.Crypto.RLWE.TFHE.verticalPackResidues_eq`: exact agreement with `TFHE.verticalPack`
  under `[NeZero d]` and `k_hi + k_lo ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSVerticalResidues_eq`: exact agreement with `TFHE.wopPBSVertical`
  on canonical length-`2 ^ (k_hi + k_lo)` tables under `[NeZero d]` and
  `k_hi + k_lo ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_packLUTPolyResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_verticalPackResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_wopPBSVerticalResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [L. Bergerat, A. Boudi, Q. Bourgerie, I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap,
  *Parameter Optimization & Larger Precision for
  (T)FHE*][BergeratBoudiBourgerieChillottiLigierOrfilaTap2023], Journal of Cryptology 36,
  Article 28, 2023 (Cryptology ePrint Archive, Report 2022/704).
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances in
  Cryptology – ASIACRYPT 2017, Lecture Notes in Computer Science, vol. 10624, pp. 377–408, Springer,
  2017 (Cryptology ePrint Archive, Report 2017/430).
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013 (Cryptology ePrint Archive, Report 2013/340).
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Vertical Packing Operations -/

/-- Native residue realization of `TFHE.packLUTPoly`: packs the `idxHi`-th block of `2 ^ k_lo`
entries of `table` into a length-`d` coefficient list reduced modulo `q`, using
`s := table.length.size` and `stride := 2 ^ min s k_lo` so `q`, `k_lo`, and `idxHi` remain binary
(`encNat`) while only `d` is unary (`encUnary`). -/
@[expose] def packLUTPolyResidues (d q k_lo : ℕ) (table : List ℕ) (idxHi : ℕ) : List ℕ :=
  let s := table.length.size
  if s ≤ k_lo then
    if idxHi = 0 then (List.range d).map fun j => table.getD j 0 % q
    else List.replicate d 0
  else
    let stride := 2 ^ min s k_lo
    (List.range d).map fun j =>
      if j < stride then table.getD (idxHi * stride + j) 0 % q else 0

/-- Native residue realization of `TFHE.verticalPack`. Derives `k_lo := selsLo.length` and
`k_hi := selsHi.length`, returns `([], 0)` when `d = 0`, when `q = 0` with active parameters, or
when `table.length.size ≤ selsHi.length`, and short-circuits to
`(List.replicate d 0, table.getD 0 0 % q)` when `(selsHi.isEmpty && selsLo.isEmpty) || b = 0 ||
ℓ = 0`. In the active branch it builds the `2 ^ k_hi` packed trivial leaves, evaluates
`cmuxTreeResidues`, computes rotation masks via `powMod`, runs `blindRotateAccResidues`, and
applies `sampleExtractResidues`. -/
@[expose] def verticalPackResidues (d q b ℓ : ℕ)
    (selsLo selsHi : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (table : List ℕ) : List ℕ × ℕ :=
  if d = 0 then ([], 0)
  else if (selsHi.isEmpty && selsLo.isEmpty) || b = 0 || ℓ = 0 then
    (List.replicate d 0, table.getD 0 0 % q)
  else if q = 0 then ([], 0)
  else if table.length.size ≤ selsHi.length then ([], 0)
  else
    let k_lo := selsLo.length
    let k_hi := selsHi.length
    let leaves := (List.range (2 ^ k_hi)).map fun i =>
      (List.replicate d 0, packLUTPolyResidues d q k_lo table i)
    let ctTree := cmuxTreeResidues d q b ℓ selsHi leaves
    let aRot := (List.range k_lo).map fun r => (2 * d - powMod (2 * d) 2 r) % (2 * d)
    let ctRot := blindRotateAccResidues d q b ℓ selsLo aRot 0 ctTree
    sampleExtractResidues d q ctRot

/-- Native residue realization of `TFHE.wopPBSVertical`. Caps `k_hi' := min k_hi table.length` and
`k_lo' := min k_lo table.length` so both parameters remain binary (`encNat`) while agreeing with
`(k_hi, k_lo)` on canonical length-`2 ^ (k_hi + k_lo)` tables. Returns `([], 0)` when `d = 0` or
when `q = 0` with active parameters, and short-circuits to
`(List.replicate ct.1.length 0, table.getD 0 0 % q)` when `k_hi' + k_lo' = 0`, `ℓ_out = 0`,
`b_out = 0`, `ℓ_pf = 0`, or `b_pf = 0`. -/
@[expose] def wopPBSVerticalResidues (d q k_hi k_lo b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (table : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let k_hi' := min k_hi table.length
  let k_lo' := min k_lo table.length
  let p' := k_hi' + k_lo'
  if d = 0 then ([], 0)
  else if p' = 0 || ℓ_out = 0 || b_out = 0 || ℓ_pf = 0 || b_pf = 0 then
    (List.replicate ct.1.length 0, table.getD 0 0 % q)
  else if q = 0 then ([], 0)
  else
    let sels := extractBitsResidues d q p' b_br b_ks ℓ_br ℓ_ks cbk.1 ksk ct
    let rgsw := sels.map fun s =>
      circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out cbk s
    let vp := verticalPackResidues d q b_out ℓ_out (rgsw.take k_lo') (rgsw.drop k_lo') table
    lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk vp

/-! ### 2. Exact Semantic Equivalences -/

/-- `packLUTPolyResidues` agrees unconditionally with `packLUTPoly` on canonical residue lists
for all `d`, `q`, `k_hi`, and `k_lo` (including `q = 0`). -/
theorem packLUTPolyResidues_eq (d q k_hi k_lo : ℕ)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (idxHi : Fin (2 ^ k_hi)) :
    packLUTPolyResidues d q k_lo (List.ofFn fun idx => (table idx).val) idxHi.val =
      polyResidues (packLUTPoly d q k_hi k_lo table idxHi).coeffs := by
  have hs : (List.ofFn fun idx : Fin (2 ^ (k_hi + k_lo)) => (table idx).val).length.size =
      k_hi + k_lo + 1 := by
    rw [List.length_ofFn, Nat.size_pow]
  have hnotle : ¬ k_hi + k_lo + 1 ≤ k_lo := by omega
  have hmin : min (k_hi + k_lo + 1) k_lo = k_lo := Nat.min_eq_right (by omega)
  rw [packLUTPolyResidues]
  dsimp only
  rw [hs, ite_eq_right hnotle, hmin]
  apply List.ext_getElem (by simp [polyResidues]) fun j _ _ => ?_
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn, packLUTPoly,
    Negacyclic.coeffs_ofCoeffs]
  by_cases hlt : j < 2 ^ k_lo
  · have hidx : idxHi.val * 2 ^ k_lo + j < 2 ^ (k_hi + k_lo) := by
      rw [pow_add]
      have h1 : idxHi.val + 1 ≤ 2 ^ k_hi := idxHi.isLt
      calc idxHi.val * 2 ^ k_lo + j
          < idxHi.val * 2 ^ k_lo + 2 ^ k_lo := Nat.add_lt_add_left hlt _
        _ = (idxHi.val + 1) * 2 ^ k_lo := by rw [Nat.succ_mul]
        _ ≤ 2 ^ k_hi * 2 ^ k_lo := Nat.mul_le_mul_right _ h1
    rw [ite_eq_left hlt, dite_eq_left hlt, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left hidx, Option.getD_some]
    have hval : (table ⟨idxHi.val * 2 ^ k_lo + j, hidx⟩).val % q =
        (table ⟨idxHi.val * 2 ^ k_lo + j, hidx⟩).val := by
      cases q with
      | zero => exact Nat.mod_zero _
      | succ q' => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
    rw [hval]
    exact congrArg (fun idx => (table idx).val)
      (Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]))
  · simp [hlt]

private theorem verticalPack_eq_zero_of {d q b ℓ k_hi k_lo : ℕ} [NeZero d]
    (selsLo : Fin k_lo → RGSWCiphertext d q ℓ) (selsHi : Fin k_hi → RGSWCiphertext d q ℓ)
    (h : (k_hi = 0 ∧ k_lo = 0) ∨ b = 0 ∨ ℓ = 0 ∨
      ((∀ r, selsLo r = ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) ∧
        (∀ r, selsHi r = ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩)))
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) :
    verticalPack b ℓ k_hi k_lo selsLo selsHi table = ⟨0, table 0⟩ := by
  have hrot : ∀ (m : ℕ) (s : Fin m → RGSWCiphertext d q ℓ) (a : Fin m → ZMod (2 * d))
      (init : Ciphertext d q),
      (m = 0 ∨ b = 0 ∨ ℓ = 0 ∨ ∀ r, s r = ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) →
      Fin.foldl m (fun acc i => rgswCMux b ℓ (s i) acc
        (acc.mulConst (Negacyclic.negacyclicMonomial (a i).val))) init = init := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ => rfl
    | succ m ih =>
      intro s a init hm
      rw [Fin.foldl_succ_last]
      rcases hm with h0 | hb | hℓ | hz
      · exact absurd h0 (Nat.succ_ne_zero m)
      · rw [ih _ _ _ (Or.inr (Or.inl hb))]
        exact rgswCMux_eq_left_of_zero _ (Or.inl hb) _ _
      · rw [ih _ _ _ (Or.inr (Or.inr (Or.inl hℓ)))]
        exact rgswCMux_eq_left_of_zero _ (Or.inr (Or.inl hℓ)) _ _
      · rw [ih _ _ _ (Or.inr (Or.inr (Or.inr fun r => hz r.castSucc)))]
        exact rgswCMux_eq_left_of_zero _ (Or.inr (Or.inr (hz (Fin.last m)))) _ _
  have htree : cmuxTree b ℓ k_hi selsHi
      (fun idxHi => ⟨0, packLUTPoly d q k_hi k_lo table idxHi⟩) =
      ⟨0, packLUTPoly d q k_hi k_lo table 0⟩ := by
    rcases h with ⟨rfl, _⟩ | hb | hℓ | ⟨_, hh⟩
    · rfl
    · exact cmuxTree_eq_zero_of_zero k_hi selsHi (Or.inl hb) _
    · exact cmuxTree_eq_zero_of_zero k_hi selsHi (Or.inr (Or.inl hℓ)) _
    · exact cmuxTree_eq_zero_of_zero k_hi selsHi (Or.inr (Or.inr hh)) _
  have hmon : (Negacyclic.negacyclicMonomial (R := ZMod q) (d := d) (2 * d)) = 1 := by
    rw [Negacyclic.negacyclicMonomial_eq_pow, Negacyclic.negacyclicX_pow_two_mul_d]
  have hval0 : table ((finProdFinEquiv ((0 : Fin (2 ^ k_hi)),
      (0 : Fin (2 ^ k_lo)))).cast (pow_add 2 k_hi k_lo).symm) = table 0 := rfl
  rw [verticalPack]
  dsimp only
  rw [htree, blindRotateAcc_eq, ZMod.val_zero, Nat.sub_zero,
    hrot k_lo selsLo _ _ (by rcases h with ⟨_, rfl⟩ | hb | hℓ | ⟨hl, _⟩ <;> tauto)]
  ext i <;> simp [Ciphertext.mulConst, hmon, sampleExtract_mask, sampleExtract_body,
    packLUTPoly, hval0]

private theorem lweZero_residues_eq {n q k : ℕ} (hk : 0 < k) (table : Fin k → ZMod q) :
    (List.replicate n 0, (List.ofFn fun idx => (table idx).val).getD 0 0 % q) =
      lweCtResidues (⟨0, table ⟨0, hk⟩⟩ : LWECiphertext n q) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hk, Option.getD_some]
  refine Prod.ext (List.ext_getElem (by simp [lweCtResidues, polyResidues]) fun _ _ _ => by
    simp [lweCtResidues, polyResidues]) ?_
  cases q with
  | zero => exact Nat.mod_zero _
  | succ _ => exact Nat.mod_eq_of_lt (ZMod.val_lt _)

/-- `verticalPackResidues` agrees with `TFHE.verticalPack` on canonical residue representations
whenever `[NeZero d]` and `k_hi + k_lo ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q` (holding unconditionally
at `q = 0` when `k_hi + k_lo = 0`, `b = 0`, or `ℓ = 0`). -/
theorem verticalPackResidues_eq {d q b ℓ k_hi k_lo : ℕ} [NeZero d]
    (hq : k_hi + k_lo ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q)
    (selsLo : Fin k_lo → RGSWCiphertext d q ℓ) (selsHi : Fin k_hi → RGSWCiphertext d q ℓ)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) :
    verticalPackResidues d q b ℓ
        (List.ofFn fun r => rgswResidues (selsLo r))
        (List.ofFn fun r => rgswResidues (selsHi r))
        (List.ofFn fun idx => (table idx).val) =
      lweCtResidues (verticalPack b ℓ k_hi k_lo selsLo selsHi table) := by
  by_cases hskip : (k_hi = 0 ∧ k_lo = 0) ∨ b = 0 ∨ ℓ = 0
  · have hcond : (((List.ofFn fun r => rgswResidues (selsHi r)).isEmpty &&
        (List.ofFn fun r => rgswResidues (selsLo r)).isEmpty) ||
        decide (b = 0) || decide (ℓ = 0)) = true := by
      rcases hskip with ⟨rfl, rfl⟩ | rfl | rfl <;> simp
    rw [verticalPackResidues, ite_eq_right (NeZero.ne d), ite_eq_left hcond,
      verticalPack_eq_zero_of selsLo selsHi (by tauto) table]
    exact lweZero_residues_eq (Nat.pow_pos two_pos) table
  · push Not at hskip
    obtain ⟨hne, hb, hℓ⟩ := hskip
    have hpos : 0 < q := hq (by omega) hb hℓ
    have : NeZero q := ⟨hpos.ne'⟩
    have : NeZero (2 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
    have hcond : (((List.ofFn fun r => rgswResidues (selsHi r)).isEmpty &&
        (List.ofFn fun r => rgswResidues (selsLo r)).isEmpty) ||
        decide (b = 0) || decide (ℓ = 0)) = false := by
      simp only [hb, hℓ, decide_false, Bool.or_false, Bool.and_eq_false_iff]
      rcases (by omega : k_hi ≠ 0 ∨ k_lo ≠ 0) with hk | hk
      · cases k_hi with
        | zero => exact absurd rfl hk
        | succ _ => exact Or.inl (by simp [List.ofFn_succ])
      · cases k_lo with
        | zero => exact absurd rfl hk
        | succ _ => exact Or.inr (by simp [List.ofFn_succ])
    have hsize : ¬ (List.ofFn fun idx : Fin (2 ^ (k_hi + k_lo)) => (table idx).val).length.size ≤
        (List.ofFn fun r => rgswResidues (selsHi r)).length := by
      rw [List.length_ofFn, List.length_ofFn, Nat.size_pow]
      simp
    have hleaves : ((List.range (2 ^ k_hi)).map fun i =>
        (List.replicate d 0, packLUTPolyResidues d q k_lo
          (List.ofFn fun idx => (table idx).val) i)) =
        List.ofFn fun idxHi : Fin (2 ^ k_hi) =>
          ctResidues (⟨0, packLUTPoly d q k_hi k_lo table idxHi⟩ : Ciphertext d q) :=
      List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, ctResidues]
        exact Prod.ext (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
          simp [polyResidues]) (packLUTPolyResidues_eq d q k_hi k_lo table ⟨i, by simpa using hi⟩)
    have haRot : ((List.range k_lo).map fun r => (2 * d - powMod (2 * d) 2 r) % (2 * d)) =
        polyResidues (fun r : Fin k_lo =>
          -((Nat.powMod 2 r.val (2 * d) : ℕ) : ZMod (2 * d))) :=
      List.ext_getElem (by simp [polyResidues]) fun r _ _ => by
        simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
          powMod_of_ne_zero (NeZero.ne (2 * d)), Nat.powMod_def]
        rw [ZMod.neg_val', ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos (2 * d)))]
    rw [verticalPackResidues, ite_eq_right (NeZero.ne d), ite_eq_right (by simp [hcond]),
      ite_eq_right hpos.ne', ite_eq_right hsize, List.length_ofFn, List.length_ofFn]
    dsimp only
    rw [hleaves, cmuxTreeResidues_eq (fun _ _ _ _ => hpos), haRot,
      show (0 : ℕ) = (0 : ZMod (2 * d)).val from ZMod.val_zero.symm,
      show (List.ofFn fun r => rgswResidues (selsLo r)) = bkResidues selsLo from rfl,
      blindRotateAccResidues_eq, sampleExtractResidues_eq]
    rfl

private theorem lweKeySwitch_zero_mask {d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (y : ZMod q) :
    lweKeySwitch b_ks ksk ⟨0, y⟩ = ⟨0, y⟩ := by
  ext i <;> simp [lweKeySwitch_mask, lweKeySwitch_body, Radix.digit_eq_div_pow_mod]

private theorem wopPBSVertical_eq_zero_of_skip {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k_hi k_lo b_br b_pf b_out ℓ_out b_ks : ℕ)
    (hskip : k_hi + k_lo = 0 ∨ ℓ_out = 0 ∨ b_out = 0 ∨ ℓ_pf = 0 ∨ b_pf = 0)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (ct : LWECiphertext n q) :
    wopPBSVertical k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table ct = ⟨0, table 0⟩ := by
  rw [wopPBSVertical]
  dsimp only
  rw [verticalPack_eq_zero_of _ _ (by
    rcases hskip with h0 | rfl | rfl | hpf | hpf
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr
        ⟨fun _ => circuitBootstrap_eq_zero b_br b_pf b_out ℓ_out (Or.inl hpf) cbk _,
         fun _ => circuitBootstrap_eq_zero b_br b_pf b_out ℓ_out (Or.inl hpf) cbk _⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨fun _ => circuitBootstrap_eq_zero b_br b_pf b_out ℓ_out (Or.inr hpf) cbk _,
         fun _ => circuitBootstrap_eq_zero b_br b_pf b_out ℓ_out (Or.inr hpf) cbk _⟩)))
    table]
  exact lweKeySwitch_zero_mask b_ks ksk (table 0)

/-- `wopPBSVerticalResidues` agrees with `TFHE.wopPBSVertical` on canonical length-`2 ^ (k_hi +
k_lo)` tables whenever `[NeZero d]` and
`k_hi + k_lo ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q` (holding unconditionally
for all `q`, including `q = 0` and even `q`, when `k_hi + k_lo = 0`, `ℓ_out = 0`, `b_out = 0`,
`ℓ_pf = 0`, or `b_pf = 0`). -/
theorem wopPBSVerticalResidues_eq {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (k_hi k_lo b_br b_pf b_out ℓ_out b_ks : ℕ)
    (hodd : k_hi + k_lo ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (ct : LWECiphertext n q) :
    wopPBSVerticalResidues d q k_hi k_lo b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun idx => (table idx).val) (lweCtResidues ct) =
      lweCtResidues (wopPBSVertical k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table ct) := by
  have hk_min (a b : ℕ) : min a (2 ^ (a + b)) = a :=
    Nat.min_eq_left
      ((Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hk_hi : min k_hi (List.ofFn fun idx : Fin (2 ^ (k_hi + k_lo)) => (table idx).val).length =
      k_hi := by
    rw [List.length_ofFn]
    exact hk_min k_hi k_lo
  have hk_lo : min k_lo (List.ofFn fun idx : Fin (2 ^ (k_hi + k_lo)) => (table idx).val).length =
      k_lo := by
    rw [List.length_ofFn, Nat.add_comm]
    exact hk_min k_lo k_hi
  rw [wopPBSVerticalResidues]
  dsimp only
  rw [hk_hi, hk_lo, ite_eq_right (NeZero.ne d)]
  by_cases hskip : k_hi + k_lo = 0 ∨ ℓ_out = 0 ∨ b_out = 0 ∨ ℓ_pf = 0 ∨ b_pf = 0
  · have hcond : (decide (k_hi + k_lo = 0) || decide (ℓ_out = 0) || decide (b_out = 0) ||
        decide (ℓ_pf = 0) || decide (b_pf = 0)) = true := by
      rcases hskip with h | h | h | h | h <;> simp [h]
    rw [ite_eq_left hcond, wopPBSVertical_eq_zero_of_skip _ _ _ _ _ _ _ hskip,
      show (lweCtResidues ct).1.length = n by simp [lweCtResidues, polyResidues]]
    exact lweZero_residues_eq (Nat.pow_pos two_pos) table
  · push Not at hskip
    obtain ⟨hp, hℓo, hbo, hℓp, hbp⟩ := hskip
    have hq_odd : Odd q := hodd hp hℓo hbo hℓp hbp
    have : NeZero q := ⟨hq_odd.pos.ne'⟩
    have hcond : (decide (k_hi + k_lo = 0) || decide (ℓ_out = 0) || decide (b_out = 0) ||
        decide (ℓ_pf = 0) || decide (b_pf = 0)) = false := by
      simp only [hp, hℓo, hbo, hℓp, hbp, decide_false, Bool.or_false]
    rw [ite_eq_right (by
      rw [hcond]
      exact Bool.false_ne_true), ite_eq_right hq_odd.pos.ne']
    let rgsw := fun i : Fin (k_hi + k_lo) => circuitBootstrap b_br b_pf b_out ℓ_out cbk
      (extractBits (k_hi + k_lo) b_br b_ks cbk.bk ksk ct i)
    have hrgsw : ((extractBitsResidues d q (k_hi + k_lo) b_br b_ks ℓ_br ℓ_ks
        (circuitBootKeyResidues cbk).1 (lweKSKResidues ksk) (lweCtResidues ct)).map fun s =>
          circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out
            (circuitBootKeyResidues cbk) s) =
        List.ofFn fun i : Fin (k_hi + k_lo) => rgswResidues (rgsw i) := by
      dsimp only [circuitBootKeyResidues]
      rw [extractBitsResidues_eq (k_hi + k_lo) b_br b_ks (fun _ => hq_odd.pos)
        (fun _ _ => hq_odd) cbk.bk ksk ct, List.map_ofFn]
      exact List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.getElem_ofFn, Function.comp_apply]
        exact circuitBootstrapResidues_eq b_br b_pf b_out ℓ_out (fun _ _ _ => hq_odd) cbk _
    have htake : (List.ofFn fun i : Fin (k_hi + k_lo) => rgswResidues (rgsw i)).take k_lo =
        List.ofFn fun r : Fin k_lo => rgswResidues (rgsw ⟨r.val, by omega⟩) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp [List.getElem_take]
    have hdrop : (List.ofFn fun i : Fin (k_hi + k_lo) => rgswResidues (rgsw i)).drop k_lo =
        List.ofFn fun r : Fin k_hi => rgswResidues (rgsw ⟨k_lo + r.val, by omega⟩) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp [List.getElem_drop]
    rw [hrgsw, htake, hdrop, verticalPackResidues_eq (fun _ _ _ => hq_odd.pos),
      show (lweCtResidues ct).1.length = n by simp [lweCtResidues, polyResidues],
      lweKeySwitchResidues_eq]
    rfl

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `packLUTPolyResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`k_lo`, `table`, and `idxHi`. -/
@[fun_prop]
theorem computableInPolyTime_packLUTPolyResidues {α : Type} {enc : α ↪ List Bool}
    {d q k_lo idxHi : α → ℕ} {table : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk_lo : ComputableInPolyTime k_lo enc encNat)
    (htable : ComputableInPolyTime table enc (encList encNat))
    (hidxHi : ComputableInPolyTime idxHi enc encNat) :
    ComputableInPolyTime
      (fun x => packLUTPolyResidues (d x) (q x) (k_lo x) (table x) (idxHi x))
      enc (encList encNat) := by
  have htlen : ComputableInPolyTime (fun x => (table x).length) enc encUnary := by realize_ppt
  have hs : ComputableInPolyTime (fun x => (table x).length.size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp htlen)
  have hstride : ComputableInPolyTime
      (fun x => 2 ^ min (table x).length.size (k_lo x)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.binary_min_unary' hs hk_lo)
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hsnd := ComputableInPolyTime.snd enc encUnary
  have hbranch1 : ComputableInPolyTime
      (fun x => if idxHi x = 0 then (List.range (d x)).map fun j => (table x).getD j 0 % q x
        else List.replicate (d x) 0) enc (encList encNat) := by realize_ppt
  have hidx : ComputableInPolyTime
      (fun p : α × ℕ => idxHi p.1 * 2 ^ min (table p.1).length.size (k_lo p.1) + p.2)
      (encProd enc encUnary) encNat := by realize_ppt
  have hbody2 : ComputableInPolyTime (fun p : α × ℕ =>
      if p.2 < 2 ^ min (table p.1).length.size (k_lo p.1) then
        (table p.1).getD (idxHi p.1 * 2 ^ min (table p.1).length.size (k_lo p.1) + p.2) 0 % q p.1
      else 0) (encProd enc encUnary) encNat :=
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hsnd)
        (hstride.comp hfst))
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0 (htable.comp hfst) hidx)
        (hq.comp hfst))
      (ComputableInPolyTime.const 0)).of_enc_eq fun p =>
        congrArg encNat (by simp only [decide_eq_true_eq, Function.comp_def])
  have hbranch2 := ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hd)
    (f := fun x j =>
      if j < 2 ^ min (table x).length.size (k_lo x) then
        (table x).getD (idxHi x * 2 ^ min (table x).length.size (k_lo x) + j) 0 % q x
      else 0) hbody2
  have hcond : ComputableInPolyTime (fun x => decide ((table x).length.size ≤ k_lo x))
      enc encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt' hk_lo (ComputableInPolyTime.unary_to_binary.comp hs))
      ).of_enc_eq fun x => congrArg encBool (by
        simp only [Function.comp_def]
        by_cases h : (table x).length.size ≤ k_lo x <;> simp [h, Nat.lt_of_not_ge])
  exact (ComputableInPolyTime.ite hcond hbranch1 hbranch2).of_enc_eq fun x =>
    congrArg (encList encNat) (by
      unfold packLUTPolyResidues
      simp only [decide_eq_true_eq, Function.comp_def])

/-- `verticalPackResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, selector lists, and lookup table. -/
@[fun_prop]
theorem computableInPolyTime_verticalPackResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {selsLo selsHi : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {table : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hselsLo : ComputableInPolyTime selsLo enc (encList encRGSWResidues))
    (hselsHi : ComputableInPolyTime selsHi enc (encList encRGSWResidues))
    (htable : ComputableInPolyTime table enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => verticalPackResidues (d x) (q x) (b x) (ℓ x) (selsLo x) (selsHi x) (table x))
      enc encLWECtResidues := by
  have hk_lo : ComputableInPolyTime (fun x => (selsLo x).length) enc encUnary := by realize_ppt
  have hk_hi : ComputableInPolyTime (fun x => (selsHi x).length) enc encUnary := by realize_ppt
  have htlen : ComputableInPolyTime (fun x => (table x).length) enc encUnary := by realize_ppt
  have hnumLeaves : ComputableInPolyTime
      (fun x => min (table x).length (2 ^ (selsHi x).length)) enc encUnary :=
    ComputableInPolyTime.binary_min_unary' htlen (ComputableInPolyTime.binary_two_pow.comp hk_hi)
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hsnd := ComputableInPolyTime.snd enc encUnary
  have hleaves : ComputableInPolyTime
      (fun x => (List.range (min (table x).length (2 ^ (selsHi x).length))).map fun i =>
        (List.replicate (d x) 0,
          packLUTPolyResidues (d x) (q x) (selsLo x).length (table x) i))
      enc (encList encCtResidues) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hnumLeaves)
      ((by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => List.replicate (d p.1) 0)
          (encProd enc encUnary) (encList encNat)).prod
        (computableInPolyTime_packLUTPolyResidues (hd.comp hfst) (hq.comp hfst)
          (ComputableInPolyTime.unary_to_binary.comp (hk_lo.comp hfst)) (htable.comp hfst)
          (ComputableInPolyTime.unary_to_binary.comp hsnd)))
  have htree := computableInPolyTime_cmuxTreeResidues hd hq hb hℓ hselsHi hleaves
  have haRot : ComputableInPolyTime
      (fun x => (List.range (selsLo x).length).map fun r =>
        (2 * d x - powMod (2 * d x) 2 r) % (2 * d x))
      enc (encList encNat) := by
    have h2d : ComputableInPolyTime (fun p : α × ℕ => 2 * d p.1) (encProd enc encNat) encNat := by
      realize_ppt
    have hpm := computableInPolyTime_powMod h2d (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.snd enc encNat)
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range_binary' hk_lo)
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sub' h2d hpm) h2d)
  have hrot := computableInPolyTime_blindRotateAccResidues hd hq hb hℓ hselsLo haRot
    (ComputableInPolyTime.const 0) htree
  have hmain := computableInPolyTime_sampleExtractResidues hd hq hrot
  have hskip : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0, (table x).getD 0 0 % q x)) enc encLWECtResidues := by
    realize_ppt
  have hc0 : ComputableInPolyTime (fun x => decide (d x = 0)) enc encBool := by realize_ppt
  have hc1 : ComputableInPolyTime
      (fun x => ((selsHi x).isEmpty && (selsLo x).isEmpty) || b x = 0 || ℓ x = 0)
      enc encBool := by realize_ppt
  have hc2 : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool := by realize_ppt
  have hc3 : ComputableInPolyTime
      (fun x => decide ((table x).length.size ≤ (selsHi x).length)) enc encBool := by realize_ppt
  exact (ComputableInPolyTime.ite hc0 (ComputableInPolyTime.const ([], 0))
    (ComputableInPolyTime.ite hc1 hskip
      (ComputableInPolyTime.ite hc2 (ComputableInPolyTime.const ([], 0))
        (ComputableInPolyTime.ite hc3 (ComputableInPolyTime.const ([], 0)) hmain)))).of_enc_eq
    fun x => congrArg encLWECtResidues (by
      unfold verticalPackResidues
      simp only [decide_eq_true_eq]
      split_ifs with h0 h1 h2 h3
      · rfl
      · rfl
      · rfl
      · rfl
      · rw [Nat.min_eq_right (Nat.lt_size.mp (Nat.lt_of_not_ge h3))])

/-- `wopPBSVerticalResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`
and binary `q`, `k_hi`, `k_lo`, `b_br`, `b_pf`, `b_out`, `ℓ_br`, `ℓ_pf`, `b_ks`, `ℓ_ks`, keys,
lookup table, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_wopPBSVerticalResidues {α : Type} {enc : α ↪ List Bool}
    {d q k_hi k_lo b_br b_pf b_out ℓ_br ℓ_pf ℓ_out b_ks ℓ_ks : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {table : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk_hi : ComputableInPolyTime k_hi enc encNat)
    (hk_lo : ComputableInPolyTime k_lo enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (htable : ComputableInPolyTime table enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => wopPBSVerticalResidues (d x) (q x) (k_hi x) (k_lo x) (b_br x) (b_pf x)
        (b_out x) (ℓ_br x) (ℓ_pf x) (ℓ_out x) (b_ks x) (ℓ_ks x)
        (cbk x) (ksk x) (table x) (ct x))
      enc encLWECtResidues := by
  have hdn : ComputableInPolyTime d enc encNat := by realize_ppt
  have hℓ_nat : ComputableInPolyTime ℓ_out enc encNat := by realize_ppt
  have hctlen : ComputableInPolyTime (fun x => (ct x).1.length) enc encUnary := by realize_ppt
  have htlen : ComputableInPolyTime (fun x => (table x).length) enc encUnary := by realize_ppt
  have hk_hi' : ComputableInPolyTime (fun x => min (k_hi x) (table x).length) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' htlen hk_hi).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_comm _ _)
  have hk_lo' : ComputableInPolyTime (fun x => min (k_lo x) (table x).length) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' htlen hk_lo).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_comm _ _)
  have hp' := ComputableInPolyTime.unary_add.comp (hk_hi'.prod hk_lo')
  have hsels := computableInPolyTime_extractBitsResidues hd hq hp' hb_br hb_ks hℓ_br hℓ_ks
    ((ComputableInPolyTime.fst _ _).comp hcbk) hksk hct
  have hfst := ComputableInPolyTime.fst enc encLWECtResidues
  have hsnd := ComputableInPolyTime.snd enc encLWECtResidues
  have hrgsw := ComputableInPolyTime.mapWith
    (computableInPolyTime_circuitBootstrapResidues (hd.comp hfst) (hq.comp hfst)
      (hb_br.comp hfst) (hb_pf.comp hfst) (hb_out.comp hfst) (hℓ_br.comp hfst)
      (hℓ_pf.comp hfst) (hℓ_out.comp hfst) (hcbk.comp hfst) hsnd)
    ComputableInPolyTime.id' hsels
  have hvp := computableInPolyTime_verticalPackResidues hd hq hb_out hℓ_nat
    (ComputableInPolyTime.listTakeWithInput hrgsw hk_lo')
    (ComputableInPolyTime.listDropWithInput hrgsw hk_lo') htable
  have hmain := computableInPolyTime_lweKeySwitchResidues hdn hctlen hq hb_ks hℓ_ks hksk hvp
  have hskip : ComputableInPolyTime
      (fun x => (List.replicate (ct x).1.length 0, (table x).getD 0 0 % q x))
      enc encLWECtResidues := by realize_ppt
  have hc0 : ComputableInPolyTime (fun x => decide (d x = 0)) enc encBool := by realize_ppt
  have hc1 : ComputableInPolyTime
      (fun x => min (k_hi x) (table x).length + min (k_lo x) (table x).length = 0 ||
        ℓ_out x = 0 || b_out x = 0 || ℓ_pf x = 0 || b_pf x = 0)
      enc encBool := by realize_ppt
  have hc2 : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool := by realize_ppt
  exact (ComputableInPolyTime.ite hc0 (ComputableInPolyTime.const ([], 0))
    (ComputableInPolyTime.ite hc1 hskip
      (ComputableInPolyTime.ite hc2 (ComputableInPolyTime.const ([], 0)) hmain))).of_enc_eq
    fun x => congrArg encLWECtResidues (by
      unfold wopPBSVerticalResidues
      simp only [decide_eq_true_eq, Function.comp_def])

/-! ### 4. Closed Non-Degenerate and Boundary Witnesses -/

-- Active non-degenerate `packLUTPolyResidues` and `verticalPackResidues` witness at
-- `k_hi = 1, k_lo = 1, d = 2, q = 5, b = 2, ℓ = 2` with two distinct nonzero RGSW selectors over
-- non-negacyclic `![1, 2, 3, 4]` (shared `q = 17` `wopPBS`/`wopPBSVertical` and even-`q = 6`
-- separation fixtures are consolidated in `CslibFrontierTests/Crypto/TFHE.lean`).
private example :
    let q := 5
    let r1R := ([([1, 2], [2, 2]), ([2, 2], [0, 3])], [([1, 2], [4, 4]), ([1, 3], [0, 0])])
    let r0R := ([([1, 2], [3, 4]), ([2, 2], [4, 1])], [([1, 2], [3, 4]), ([1, 3], [1, 0])])
    let S : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let mkR (mu : Negacyclic (ZMod q) 2) := rgswEncrypt 2 (castPoly (q := q) S) mu
      (fun j => Negacyclic.ofCoeffs ![j.val + 1, 2])
      (fun j => Negacyclic.ofCoeffs ![1, j.val + 2]) (fun _ => e) (fun _ => e)
    let table : Fin (2 ^ (1 + 1)) → ZMod q := ![1, 2, 3, 4]
    let tbl := [1, 2, 3, 4]
    table 0 ≠ -table 2 ∧ rgswResidues (mkR 1) = r1R ∧ rgswResidues (mkR 0) = r0R ∧
      packLUTPolyResidues 2 q 1 tbl 0 = [1, 2] ∧
      packLUTPolyResidues 2 q 1 tbl 1 = [3, 4] ∧
      verticalPackResidues 2 q 2 2 [r1R] [r0R] tbl = ([1, 3], 1) ∧
      verticalPackResidues 2 q 2 2 [r0R] [r1R] tbl = ([4, 2], 3) ∧
      verticalPackResidues 2 q 2 2 [rgswResidues (mkR 1)] [rgswResidues (mkR 0)]
          (List.ofFn fun i => (table i).val) =
        lweCtResidues (verticalPack 2 2 1 1 (fun _ => mkR 1) (fun _ => mkR 0) table) := by
  intro q r1R r0R S e mkR table tbl
  have hmul (a b : Fin 2 → ZMod q) :
      negacyclicMul a b = ![a 0 * b 0 - a 1 * b 1, a 0 * b 1 + a 1 * b 0] :=
    funext fun i => by
      fin_cases i <;> (
        simp [negacyclicMul, -rotMatrix_mulVec, rotMatrix, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
        ring)
  have hmapS : (castPoly (q := q) S).coeffs = ![1, 2] :=
    funext fun i => by fin_cases i <;> simp [castPoly, S, coeffs_mapPoly]
  have hmapE : (castPoly (q := q) e).coeffs = ![1, 0] :=
    funext fun i => by fin_cases i <;> simp [castPoly, e, coeffs_mapPoly]
  have hone : (1 : Negacyclic (ZMod q) 2).coeffs = ![1, 0] :=
    funext fun i => by fin_cases i <;> simp [Negacyclic.coeffs_one]
  have hr1 : rgswResidues (mkR 1) = r1R := by
    simp only [mkR, rgswResidues, ctResidues, polyResidues, rgswEncrypt_maskPart,
      rgswEncrypt_bodyPart, neg_mul, one_mul, smul_neg, Negacyclic.coeffs_ofCoeffs,
      List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      Negacyclic.coeffs_add, Negacyclic.coeffs_mul, hmapS, Nat.succ_eq_add_one, Nat.reduceAdd,
      hmul, mul_one, Matrix.cons_val_one, Negacyclic.coeffs_neg, Negacyclic.coeffs_smul,
      Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_cons, Matrix.neg_empty,
      Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_add_empty, hmapE,
      Pi.add_apply, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add,
      zero_mul, pow_zero, neg_add_cancel_right, add_neg_cancel_right, Fin.val_succ,
      Nat.cast_one, Fin.val_eq_zero, hone, mul_zero, q, r1R]
    decide
  have hr0 : rgswResidues (mkR 0) = r0R := by
    simp only [mkR, rgswResidues, ctResidues, polyResidues, rgswEncrypt_maskPart,
      rgswEncrypt_bodyPart, zero_mul, neg_zero, zero_add, add_zero, Negacyclic.coeffs_ofCoeffs,
      List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      Negacyclic.coeffs_add, Negacyclic.coeffs_mul, hmapS, Nat.succ_eq_add_one, Nat.reduceAdd,
      hmul, hmapE, Pi.add_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero,
      Fin.val_succ, Nat.cast_one, Fin.val_eq_zero, List.cons.injEq, Prod.mk.injEq,
      and_true, ZMod.val_eq_zero, q, r0R]
    repeat' (first | refine ⟨?_, ?_⟩ | decide)
  exact ⟨by decide, hr1, hr0, by decide, by decide, by decide, by decide,
    verticalPackResidues_eq (fun _ _ _ => by decide) (fun _ => mkR 1) (fun _ => mkR 0) table⟩

-- Degenerate/zero-collapse boundaries and `q = 0` separation counterexamples backing `0 < q` in
-- `verticalPackResidues_eq` and `wopPBSVerticalResidues_eq`.
private example :
    let zBK (n d q ℓ : ℕ) : Fin n → RGSWCiphertext d q ℓ :=
      fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zKSK (d n q ℓ : ℕ) : LWEKeySwitchKey d n q ℓ := ⟨fun _ _ => ⟨0, 0⟩⟩
    let zCBK (n d q ℓ_br ℓ_pf : ℕ) : CircuitBootKey n d q ℓ_br ℓ_pf :=
      ⟨zBK n d q ℓ_br, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    verticalPackResidues 1 0 0 1 [] [rgswResidues (zBK 1 1 0 1 0)] [3, 5] =
      lweCtResidues (verticalPack 0 1 1 0 (zBK 0 1 0 1) (zBK 1 1 0 1) ![3, 5]) ∧
    verticalPackResidues 1 0 1 0 [rgswResidues (zBK 1 1 0 0 0)] [] [3, 5] =
      lweCtResidues (verticalPack 1 0 0 1 (zBK 1 1 0 0) (zBK 0 1 0 0) ![3, 5]) ∧
    verticalPackResidues 1 0 1 1 [] [] [7] =
      lweCtResidues (verticalPack 1 1 0 0 (zBK 0 1 0 1) (zBK 0 1 0 1) ![7]) ∧
    wopPBSVerticalResidues 1 0 1 0 1 1 1 0 0 1 0 0 (circuitBootKeyResidues (zCBK 0 1 0 0 0))
        (lweKSKResidues (zKSK 1 0 0 0)) [3, 5] ([], 0) =
      lweCtResidues (wopPBSVertical 1 0 1 1 1 1 0 (zCBK 0 1 0 0 0) (zKSK 1 0 0 0)
        ![3, 5] ⟨Fin.elim0, 0⟩) ∧
    verticalPackResidues 1 0 1 1 [] [rgswResidues (zBK 1 1 0 1 0)] [3, 5] ≠
      lweCtResidues (verticalPack 1 1 1 0 Fin.elim0 (zBK 1 1 0 1) ![3, 5]) ∧
    verticalPackResidues 1 0 1 1 [rgswResidues (zBK 1 1 0 1 0)] [] [3, 5] ≠
      lweCtResidues (verticalPack 1 1 0 1 (zBK 1 1 0 1) Fin.elim0 ![3, 5]) ∧
    wopPBSVerticalResidues 1 0 1 0 1 1 1 0 1 1 0 0 (circuitBootKeyResidues (zCBK 1 1 0 0 1))
        (lweKSKResidues (zKSK 1 1 0 0)) [0, 5] ([1], 0) ≠
      lweCtResidues (wopPBSVertical 1 0 1 1 1 1 0 (zCBK 1 1 0 0 1) (zKSK 1 1 0 0)
        ![0, 5] ⟨![1], 0⟩) := by
  intro zBK zKSK zCBK
  refine ⟨verticalPackResidues_eq (fun _ hb _ => absurd rfl hb)
      (zBK 0 1 0 1) (zBK 1 1 0 1) ![3, 5],
    verticalPackResidues_eq (fun _ _ hℓ => absurd rfl hℓ)
      (zBK 1 1 0 0) (zBK 0 1 0 0) ![3, 5],
    verticalPackResidues_eq (fun h => by simp at h)
      (zBK 0 1 0 1) (zBK 0 1 0 1) ![7],
    wopPBSVerticalResidues_eq 1 0 1 1 1 1 0 (fun _ _ _ h _ => absurd rfl h)
      (zCBK 0 1 0 0 0) (zKSK 1 0 0 0) ![3, 5] ⟨Fin.elim0, 0⟩,
    fun h => by
      have := congrArg (fun x => x.1.length) h
      simp [verticalPackResidues, lweCtResidues, polyResidues] at this,
    fun h => by
      have := congrArg (fun x => x.1.length) h
      simp [verticalPackResidues, lweCtResidues, polyResidues] at this,
    fun h => by
      have := congrArg (fun x => x.1.length) h
      simp [wopPBSVerticalResidues, lweCtResidues, polyResidues] at this⟩

end Cslib.Crypto.RLWE.TFHE
