/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.PublicFuncKS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Public Functional Key-Switching and LWE Packing

Provides full-input polynomial-time native `List ℕ` and `List ℤ` realizations, exact semantic
equivalences, and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for
deterministic TFHE public functional key-switching (`PubFuncKS`), horizontal `LWE → RLWE`
coefficient packing, centered-lifted CRT-slot basis polynomials, and direct `LWE → CRT-slot`
packing (background: [ChillottiGamaGeorgievaIzabachene2016],
[ChillottiGamaGeorgievaIzabachene2017], [GentrySahaiWaters2013]):

1. **Framed binary encodings and projections** (`encPubFuncKSKResidues`, `pubFuncKSKResidues`,
   `slotLWECtsResidues`): reuses `encKeySwitchKeyResidues`, `kskResidues`, and `lweCtResidues`
   from `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`, using row-major order for `2 × d/2`
   LWE ciphertext matrices.
2. **Public functional key-switching** (`pubFuncKeySwitchResidues`): pre-aggregates `b̃` and each
   coordinate mask `ã_i` once over `fs.zip cts`, maps `keySwitchResidues` over
   `List.range (min n pksk.length)` without unfolding `keySwitchResidues`, and reduces the summed
   outputs modulo `q` (short-circuiting `d = 0` and empty `fs.zip cts`). Keeps `n`, `q`, `b`, and
   `ℓ` binary (`encNat`) and only `d` unary (`encUnary`).
3. **Horizontal coefficient packing** (`lwePackPubFuncKSResidues`): constructs the `cts.length`
   monomial residue lists `1 % q • X^k` natively and delegates to `pubFuncKeySwitchResidues`.
   Keeps `n`, `q`, `b`, and `ℓ` binary (`encNat`) and only `d` unary (`encUnary`).
4. **CRT-slot basis polynomials and direct `LWE → CRT-slot` packing** (`slotBasisPolyResidues`,
   `lwePackSlotsPubFuncKSResidues`): reuses `SlotBatching.slotEncodeResidues` and
   `Cslib.Crypto.valMinAbsResidue` to realize `TFHE.slotBasisPoly`, reduces each basis polynomial
   modulo `q` in row-major order, and delegates to `pubFuncKeySwitchResidues`. Keeps `t`, `ζ`,
   `row`, `col`, `n`, `q`, `b`, and `ℓ` binary (`encNat`) and only `d` unary (`encUnary`).

## Scope

This module provides native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.pubFuncKeySwitch`, `TFHE.lwePackPubFuncKS`, `TFHE.slotBasisPoly`, and
`TFHE.lwePackSlotsPubFuncKS`. Only the ring degree `d` uses unary `encUnary`; `n`, `q`, `b`, `ℓ`,
`t`, `ζ`, `row`, `col`, and all ciphertext, key, and polynomial residues use binary `encNat` (or
`encIntBin` for signed `slotBasisPolyResidues` outputs). The semantic equivalence
`pubFuncKeySwitchResidues_eq` holds under `d ≠ 0 → p ≠ 0 → 0 < q` (including `q = 0` when `d = 0` or
`p = 0`, and all `n, b, ℓ : ℕ`); `lwePackPubFuncKSResidues_eq` holds under `p ≤ d` and
`p ≠ 0 → n ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q` (including `q = 0` whenever `p = 0`, `n = 0`, `ℓ = 0`, or
`b = 0`); `slotBasisPolyResidues_eq` and `lwePackSlotsPubFuncKSResidues_eq` assume `[Fact t.Prime]`,
`1 ≤ m`, and `IsPrimitiveRoot ζ (2 * 2^m)` (with `[NeZero q]` additionally on
`lwePackSlotsPubFuncKSResidues_eq`). Sampling, noise bounds, and security or hardness claims remain
in separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encPubFuncKSKResidues`: framed binary encoding of a `PubFuncKSKey`
  residue table (`encList encKeySwitchKeyResidues`).
* `Cslib.Crypto.RLWE.TFHE.pubFuncKSKResidues`, `Cslib.Crypto.RLWE.TFHE.slotLWECtsResidues`:
  canonical residue projections of `PubFuncKSKey` and row-major `2 × (2 ^ m / 2)` LWE ciphertext
  matrices.
* `Cslib.Crypto.RLWE.TFHE.pubFuncKeySwitchResidues`: native multi-input public functional
  key-switching via `keySwitchResidues`.
* `Cslib.Crypto.RLWE.TFHE.lwePackPubFuncKSResidues`: native horizontal `LWE → RLWE` coefficient
  packing.
* `Cslib.Crypto.RLWE.TFHE.slotBasisPolyResidues`: native signed residue list realizing
  `TFHE.slotBasisPoly` via `SlotBatching.slotEncodeResidues` and `valMinAbsResidue`.
* `Cslib.Crypto.RLWE.TFHE.lwePackSlotsPubFuncKSResidues`: native direct `LWE → CRT-slot` packing
  in row-major slot order.

## Main results

* `Cslib.Crypto.RLWE.TFHE.pubFuncKeySwitchResidues_eq` (`d ≠ 0 → p ≠ 0 → 0 < q`),
  `Cslib.Crypto.RLWE.TFHE.lwePackPubFuncKSResidues_eq` (`p ≠ 0 → n ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q`),
  `Cslib.Crypto.RLWE.TFHE.slotBasisPolyResidues_eq`, and
  `Cslib.Crypto.RLWE.TFHE.lwePackSlotsPubFuncKSResidues_eq` (`[NeZero q]`): exact semantic agreement
  with `TFHE.pubFuncKeySwitch`, `TFHE.lwePackPubFuncKS`, `TFHE.slotBasisPoly`, and
  `TFHE.lwePackSlotsPubFuncKS`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_pubFuncKeySwitchResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lwePackPubFuncKSResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_slotBasisPolyResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lwePackSlotsPubFuncKSResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016],
  ASIACRYPT 2016, LNCS 10031, pp. 3–33.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017],
  ASIACRYPT 2017, LNCS 10624, pp. 377–408.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, pp. 75–92.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Framed Binary Residue Encodings and Canonical Projections -/

/-- Encoding of a `PubFuncKSKey` residue table: `encList` framing `n` entries of
`encKeySwitchKeyResidues`, each storing `ℓ` framed RLWE ciphertext pairs of binary (`encNat`)
residue lists. -/
abbrev encPubFuncKSKResidues : List (List (List ℕ × List ℕ)) ↪ List Bool :=
  encList encKeySwitchKeyResidues

/-- Canonical residue table of a `PubFuncKSKey`, indexed by input LWE coordinate `i : Fin n` and
gadget digit `j : Fin ℓ` via `Cslib.Crypto.RLWE.kskResidues`. -/
@[expose] def pubFuncKSKResidues {n d q ℓ : ℕ} (pksk : PubFuncKSKey n d q ℓ) :
    List (List (List ℕ × List ℕ)) :=
  List.ofFn fun i => kskResidues (pksk.keys i)

/-- Canonical row-major residue list of a `2 × (2 ^ m / 2)` matrix of scalar LWE ciphertexts
(row `0` in column order `0, …, 2^m/2 - 1`, followed by row `1` in column order). -/
@[expose] def slotLWECtsResidues {m n q : ℕ}
    (cts : Fin 2 → Fin (2 ^ m / 2) → LWECiphertext n q) : List (List ℕ × ℕ) :=
  (List.ofFn fun col => lweCtResidues (cts 0 col)) ++
    (List.ofFn fun col => lweCtResidues (cts 1 col))

/-! ### 2. Native Public Functional Key-Switching and LWE Packing -/

/-- Native multi-input public functional key-switching realizing `TFHE.pubFuncKeySwitch`.
Pre-aggregates `b̃` and each coordinate mask `ã_i` once over `fs.zip cts`, maps
`keySwitchResidues` over `List.range (min n pksk.length)` without iterative fold blowup, and sums
the resulting ciphertext residues modulo `q`. Short-circuits `d = 0` and empty `fs.zip cts` to zero
lists so `n`, `q`, `b`, and `ℓ` stay binary (`encNat`) and only `d` is unary (`encUnary`). -/
@[expose] def pubFuncKeySwitchResidues (n d q b ℓ : ℕ)
    (pksk : List (List (List ℕ × List ℕ))) (fs : List (List ℕ))
    (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let z := List.replicate d 0
  let pairs := fs.zip cts
  if d = 0 || pairs.isEmpty then (z, z)
  else
    let bAgg := (List.range d).map fun c =>
      (pairs.map fun (f, ct) => (ct.2 % q) * (f.getD c 0 % q) % q).sum % q
    let ksTerms := (List.range (min pksk.length n)).map fun i =>
      let aAgg := (List.range d).map fun c =>
        (pairs.map fun (f, ct) => (ct.1.getD i 0 % q) * (f.getD c 0 % q) % q).sum % q
      keySwitchResidues d q b ℓ (pksk.getD i []) (aAgg, z)
    let mask := (List.range d).map fun c =>
      (ksTerms.map fun ks => ks.1.getD c 0 % q).sum % q
    let body := (List.range d).map fun c =>
      (bAgg.getD c 0 + (ksTerms.map fun ks => ks.2.getD c 0 % q).sum) % q
    (mask, body)

/-- Native horizontal `LWE → RLWE` coefficient packing realizing `TFHE.lwePackPubFuncKS`: builds
the monomial coefficient lists `1 % q • X^k` for `k < cts.length` and delegates to
`pubFuncKeySwitchResidues`. Keeps `n`, `q`, `b`, and `ℓ` binary (`encNat`) and only `d` unary
(`encUnary`). -/
@[expose] def lwePackPubFuncKSResidues (n d q b ℓ : ℕ)
    (pksk : List (List (List ℕ × List ℕ))) (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let fs := (List.range cts.length).map fun k =>
    (List.range d).map fun r => if r = k then 1 % q else 0
  pubFuncKeySwitchResidues n d q b ℓ pksk fs cts

/-- Native signed coefficient list realizing `TFHE.slotBasisPoly`: encodes the `(row, col)`
indicator slot matrix via `SlotBatching.slotEncodeResidues` and applies `valMinAbsResidue t`
coefficientwise. Keeps `t`, `ζ`, `row`, and `col` binary (`encNat`) and only `d` unary
(`encUnary`). -/
@[expose] def slotBasisPolyResidues (d t ζ row col : ℕ) : List ℤ :=
  let half := d / 2
  let row₀ := (List.range half).map fun c => if row = 0 ∧ c = col then 1 % t else 0
  let row₁ := (List.range half).map fun c => if row = 1 ∧ c = col then 1 % t else 0
  (slotEncodeResidues t ζ (row₀, row₁)).map (valMinAbsResidue t)

/-- Native direct `LWE → CRT-slot` packing realizing `TFHE.lwePackSlotsPubFuncKS` on a row-major
`2 × (d / 2)` list of LWE ciphertext residues: reduces `slotBasisPolyResidues` modulo `q` in
row-major order and delegates to `pubFuncKeySwitchResidues`. Keeps `t`, `ζ`, `n`, `q`, `b`, and `ℓ`
binary (`encNat`) and only `d` unary (`encUnary`). -/
@[expose] def lwePackSlotsPubFuncKSResidues (d t ζ n q b ℓ : ℕ)
    (pksk : List (List (List ℕ × List ℕ))) (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let half := d / 2
  let toModQ (p : List ℤ) : List ℕ := p.map fun z => (z % (q : ℤ)).toNat
  let fs :=
    ((List.range half).map fun col => toModQ (slotBasisPolyResidues d t ζ 0 col)) ++
      ((List.range half).map fun col => toModQ (slotBasisPolyResidues d t ζ 1 col))
  pubFuncKeySwitchResidues n d q b ℓ pksk fs cts

/-! ### 3. Exact Semantic Equivalences -/

private theorem foldl_pubFuncKS_eq {n d q ℓ : ℕ} (b : ℕ) (pksk : PubFuncKSKey n d q ℓ)
    (a : Fin n → Negacyclic (ZMod q) d) (bAgg : Negacyclic (ZMod q) d) (t : ℕ) (ht : t ≤ n) :
    Fin.foldl t
      (fun acc (i : Fin t) =>
        let idx : Fin n := ⟨i.val, i.isLt.trans_le ht⟩
        materializeCiphertext (acc + keySwitch b ℓ (pksk.keys idx) ⟨materializePoly (a idx), 0⟩))
      ⟨0, materializePoly bAgg⟩ =
      ⟨∑ i : Fin t, (keySwitch b ℓ (pksk.keys ⟨i.val, i.isLt.trans_le ht⟩)
          ⟨a ⟨i.val, i.isLt.trans_le ht⟩, 0⟩).mask,
       bAgg + ∑ i : Fin t, (keySwitch b ℓ (pksk.keys ⟨i.val, i.isLt.trans_le ht⟩)
          ⟨a ⟨i.val, i.isLt.trans_le ht⟩, 0⟩).body⟩ := by
  induction t with
  | zero =>
    ext <;> simp [materializePoly_eq]
  | succ t ih =>
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le ht), materializeCiphertext_eq, materializePoly_eq]
    ext <;> simp [Fin.sum_univ_castSucc, add_assoc]

private theorem pubFuncKeySwitch_eq_sum {n d q ℓ p : ℕ} (b : ℕ) (pksk : PubFuncKSKey n d q ℓ)
    (cts : Fin p → LWECiphertext n q) (f : Fin p → Negacyclic (ZMod q) d) :
    pubFuncKeySwitch b pksk cts f =
      ⟨∑ i : Fin n, (keySwitch b ℓ (pksk.keys i) ⟨∑ k : Fin p, (cts k).mask i • f k, 0⟩).mask,
       (∑ k : Fin p, (cts k).body • f k) +
         ∑ i : Fin n,
           (keySwitch b ℓ (pksk.keys i) ⟨∑ k : Fin p, (cts k).mask i • f k, 0⟩).body⟩ := by
  have hcts : (Vector.ofFn fun k => materializeLWECt (cts k)).get = cts :=
    funext fun k => (Vector.getElem_ofFn k.isLt).trans (materializeLWECt_eq (cts k))
  have hf : (Vector.ofFn fun k => materializePoly (f k)).get = f :=
    funext fun k => (Vector.getElem_ofFn k.isLt).trans (materializePoly_eq (f k))
  unfold pubFuncKeySwitch
  simp only [hcts, hf]
  exact foldl_pubFuncKS_eq b pksk (fun i => ∑ k : Fin p, (cts k).mask i • f k)
    (∑ k : Fin p, (cts k).body • f k) n le_rfl

private theorem pubFuncKeySwitch_comp_equiv {n d q ℓ p : ℕ} (b : ℕ) (pksk : PubFuncKSKey n d q ℓ)
    (e : Fin p ≃ Fin p) (cts : Fin p → LWECiphertext n q) (f : Fin p → Negacyclic (ZMod q) d) :
    pubFuncKeySwitch b pksk (cts ∘ e) (f ∘ e) = pubFuncKeySwitch b pksk cts f := by
  rw [pubFuncKeySwitch_eq_sum, pubFuncKeySwitch_eq_sum]
  have hb : (∑ k : Fin p, (cts (e k)).body • f (e k)) = ∑ k : Fin p, (cts k).body • f k :=
    Equiv.sum_comp e fun k => (cts k).body • f k
  have ha (i : Fin n) :
      (∑ k : Fin p, (cts (e k)).mask i • f (e k)) = ∑ k : Fin p, (cts k).mask i • f k :=
    Equiv.sum_comp e fun k => (cts k).mask i • f k
  simp only [Function.comp_apply, hb, ha]

private theorem aggPoly_list_eq {d q p : ℕ} [NeZero q] (w : Fin p → ZMod q)
    (f : Fin p → Negacyclic (ZMod q) d) :
    ((List.range d).map fun c =>
      (List.ofFn fun k =>
        ((w k).val % q) * ((polyResidues (f k).coeffs).getD c 0 % q) % q).sum % q) =
      polyResidues (∑ k : Fin p, w k • f k).coeffs := by
  apply List.ext_getElem (by simp [polyResidues]) fun c hc _ => ?_
  have hcd : c < d := by simpa using hc
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
    Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    List.sum_ofFn]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [List.getD_eq_getElem?_getD, hcd]

private theorem sum_ksTerms_eq {n d q : ℕ} [NeZero q]
    (ks : Fin n → Ciphertext d q) (isMask : Bool) :
    ((List.range d).map fun c =>
      ((List.ofFn fun i => ctResidues (ks i)).map fun r =>
        (if isMask then r.1 else r.2).getD c 0 % q).sum % q) =
      polyResidues (∑ i : Fin n, if isMask then (ks i).mask else (ks i).body).coeffs := by
  apply List.ext_getElem (by simp [polyResidues]) fun c hc _ => ?_
  have hcd : c < d := by simpa using hc
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
    Negacyclic.coeffs_sum, Finset.sum_apply, List.map_ofFn, List.sum_ofFn]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases isMask <;>
    simp [Function.comp_apply, ctResidues, polyResidues, List.getD_eq_getElem?_getD, hcd]

/-- `pubFuncKeySwitchResidues` agrees with `TFHE.pubFuncKeySwitch` whenever
`d ≠ 0 → p ≠ 0 → 0 < q` (holding unconditionally at `d = 0` or `p = 0` for all `q : ℕ`,
including `q = 0`). -/
theorem pubFuncKeySwitchResidues_eq {n d q ℓ p : ℕ} (b : ℕ)
    (hq : d ≠ 0 → p ≠ 0 → 0 < q) (pksk : PubFuncKSKey n d q ℓ)
    (cts : Fin p → LWECiphertext n q) (f : Fin p → Negacyclic (ZMod q) d) :
    pubFuncKeySwitchResidues n d q b ℓ (pubFuncKSKResidues pksk)
        (List.ofFn fun k => polyResidues (f k).coeffs)
        (List.ofFn fun k => lweCtResidues (cts k)) =
      ctResidues (pubFuncKeySwitch b pksk cts f) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [pubFuncKeySwitchResidues, ctResidues, polyResidues]
  by_cases hp0 : p = 0
  · subst hp0
    have hzero : pubFuncKeySwitch b pksk cts f = ⟨0, 0⟩ := by
      rw [pubFuncKeySwitch_eq_sum]
      ext i <;> simp [keySwitch, keySwitchWith]
    simp [pubFuncKeySwitchResidues, hzero, ctResidues, polyResidues, List.ofFn_const]
  have : NeZero q := ⟨(hq hd0 hp0).ne'⟩
  have hnonempty : (List.ofFn fun k => (polyResidues (f k).coeffs, lweCtResidues (cts k))).isEmpty =
      false := by cases p with | zero => exact absurd rfl hp0 | succ _ => simp
  have hrep : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  let aAgg (i : Fin n) := ∑ k : Fin p, (cts k).mask i • f k
  let ks (i : Fin n) := keySwitch b ℓ (pksk.keys i) ⟨aAgg i, 0⟩
  have hksTerms : ((List.range (min (pubFuncKSKResidues pksk).length n)).map fun i =>
      let ai := (List.range d).map fun c =>
        ((List.ofFn fun k => (polyResidues (f k).coeffs, lweCtResidues (cts k))).map
          fun (fk, ct) => (ct.1.getD i 0 % q) * (fk.getD c 0 % q) % q).sum % q
      keySwitchResidues d q b ℓ ((pubFuncKSKResidues pksk).getD i []) (ai, List.replicate d 0)) =
      List.ofFn fun i : Fin n => ctResidues (ks i) := by
    rw [show (pubFuncKSKResidues pksk).length = n by simp [pubFuncKSKResidues], Nat.min_self,
      List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    rw [show ((List.range d).map fun c =>
          ((List.ofFn fun k => (polyResidues (f k).coeffs, lweCtResidues (cts k))).map
            fun (fk, ct) => (ct.1.getD i.val 0 % q) * (fk.getD c 0 % q) % q).sum % q) =
          polyResidues (aAgg i).coeffs by
        simpa only [List.map_ofFn, Function.comp_def, lweCtResidues, polyResidues,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some] using
          aggPoly_list_eq (fun k => (cts k).mask i) f,
      show (pubFuncKSKResidues pksk).getD i.val [] = kskResidues (pksk.keys i) by
        simp [pubFuncKSKResidues, List.getD_eq_getElem?_getD, i.isLt], hrep]
    exact keySwitchResidues_eq b (pksk.keys i) ⟨aAgg i, 0⟩
  rw [pubFuncKeySwitchResidues]
  dsimp only
  rw [Cslib.ForMathlib.List.zip_ofFn, ite_eq_right (by simp [hd0, hnonempty]),
    show ((List.range d).map fun c =>
        ((List.ofFn fun k => (polyResidues (f k).coeffs, lweCtResidues (cts k))).map
          fun (fk, ct) => (ct.2 % q) * (fk.getD c 0 % q) % q).sum % q) =
        polyResidues (∑ k : Fin p, (cts k).body • f k).coeffs by
      simpa only [List.map_ofFn, Function.comp_def, lweCtResidues] using
        aggPoly_list_eq (fun k => (cts k).body) f,
    hksTerms, pubFuncKeySwitch_eq_sum]
  refine Prod.ext (sum_ksTerms_eq ks true)
    (List.ext_getElem (by simp [ctResidues, polyResidues]) ?_)
  intro c hc _
  have hcd : c < d := by simpa using hc
  have hsum : ((List.ofFn fun i => ctResidues (ks i)).map fun r => r.2.getD c 0 % q).sum % q =
      ((∑ i : Fin n, (ks i).body).coeffs ⟨c, hcd⟩).val := by
    simpa [polyResidues, hcd] using congrArg (fun l => l.getD c 0) (sum_ksTerms_eq ks false)
  dsimp only [ctResidues, polyResidues] at hsum
  simp only [List.getD_eq_getElem?_getD] at hsum
  simp only [List.getElem_map, List.getElem_range, ctResidues, polyResidues, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hcd, dite_true, Option.getD_some,
    Negacyclic.coeffs_add, Pi.add_apply, ZMod.val_add]
  rw [← Nat.add_mod_mod, hsum]

private theorem keySwitchResidues_zero_mod (d b ℓ : ℕ)
    (ksk : List (List ℕ × List ℕ)) (a : List ℕ) :
    keySwitchResidues d 0 b ℓ ksk (a, List.replicate d 0) =
      (List.replicate d 0, List.replicate d 0) := by
  have hsub (l : List ℕ) (hl : l.length = d) :
      subResidues 0 (List.replicate d 0) l = List.replicate d 0 :=
    List.ext_getElem (by simp [subResidues, hl]) fun _ _ _ => by simp [subResidues]
  have hpad : padResidues d 0 (List.replicate d 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [padResidues]) fun _ _ _ => by
      simp only [padResidues, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, List.getElem_replicate, Nat.mod_zero]
      split_ifs <;> rfl
  change (subResidues 0 (List.replicate d 0)
      (negacyclicInnerResidues d 0 (polyDecompResidues d 0 b (min ksk.length ℓ) a)
        (ksk.map Prod.fst)),
    subResidues 0 (padResidues d 0 (List.replicate d 0))
      (negacyclicInnerResidues d 0 (polyDecompResidues d 0 b (min ksk.length ℓ) a)
        (ksk.map Prod.snd))) = _
  rw [hpad, hsub _ (by simp [negacyclicInnerResidues]), hsub _ (by simp [negacyclicInnerResidues])]

private theorem lwePackPubFuncKSResidues_eq_zero_mod {n d ℓ p : ℕ} (hp : p ≤ d) (b : ℕ)
    (hp0 : p ≠ 0) (hz : n = 0 ∨ ℓ = 0 ∨ b = 0)
    (pksk : PubFuncKSKey n d 0 ℓ) (cts : Fin p → LWECiphertext n 0) :
    lwePackPubFuncKSResidues n d 0 b ℓ (pubFuncKSKResidues pksk)
        (List.ofFn fun k => lweCtResidues (cts k)) =
      ctResidues (lwePackPubFuncKS hp b pksk cts) := by
  have hd0 : d ≠ 0 := by omega
  have hks_zero (l : List (List ℕ × List ℕ)) (a : List ℕ) :
      keySwitchResidues d 0 b ℓ l (a, List.replicate d 0) =
        (List.replicate d 0, List.replicate d 0) := keySwitchResidues_zero_mod d b ℓ l a
  have hbAgg (c : Fin d) :
      ((List.ofFn fun k : Fin p =>
          (cts k).body.val * (List.ofFn fun r : Fin d =>
            if r.val = k.val then 1 else 0)[c.val]?.getD 0).sum) =
        if h : c.val < p then (cts ⟨c.val, h⟩).body.val else 0 := by
    simp only [List.getElem?_ofFn, c.isLt, dite_true, Option.getD_some,
      List.sum_ofFn, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨c.val, h⟩
        (fun k _ hk => ite_eq_right (by intro he; exact hk (Fin.ext he.symm)))
        (fun hm => absurd (Finset.mem_univ _) hm)]
      simp
    · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)
  have hks_zero_alg (isMask : Bool) :
      (∑ i : Fin n,
        let ks := keySwitch b ℓ (pksk.keys i)
          ⟨∑ k : Fin p, (cts k).mask i • Negacyclic.ofCoeffs fun r : Fin d =>
            if r = k.castLE hp then (1 : ZMod 0) else 0, 0⟩
        if isMask then ks.mask else ks.body) = 0 := by
    rcases hz with rfl | rfl | rfl
    · simp
    · exact Finset.sum_eq_zero fun i _ => by cases isMask <;> simp [keySwitch, keySwitchWith]
    · have hpd : ∀ (a : Negacyclic (ZMod 0) d), polyDecomp 0 ℓ a = 0 := fun a =>
        funext fun _ => Negacyclic.ext (funext fun _ => by simp)
      exact Finset.sum_eq_zero fun i _ => by cases isMask <;> simp [keySwitch, keySwitchWith, hpd]
  have hbody_alg (c : Fin d) :
      ((∑ k : Fin p, (cts k).body • Negacyclic.ofCoeffs fun r : Fin d =>
          if r = k.castLE hp then (1 : ZMod 0) else 0).coeffs c).val =
        if h : c.val < p then (cts ⟨c.val, h⟩).body.val else 0 := by
    simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨c.val, h⟩
        (fun k _ hk => ite_eq_right (by intro he; exact hk (Fin.ext (congrArg Fin.val he).symm)))
        (fun hm => absurd (Finset.mem_univ _) hm)]
      simp
    · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (fun he => h (by
        have := congrArg Fin.val he
        simp only [Fin.val_castLE] at this
        omega))]
      rfl
  rw [lwePackPubFuncKSResidues, pubFuncKeySwitchResidues]
  dsimp only
  simp only [List.length_ofFn, Nat.mod_zero, hd0, decide_false, Bool.false_or]
  rw [show ((List.range p).map fun k => (List.range d).map fun r => if r = k then 1 else 0).zip
      (List.ofFn fun k => lweCtResidues (cts k)) =
      List.ofFn fun k : Fin p =>
        (List.ofFn fun r : Fin d => if r.val = k.val then 1 else 0, lweCtResidues (cts k)) by
    simp [List.map_range_eq_ofFn, Cslib.ForMathlib.List.zip_ofFn]]
  rw [ite_eq_right (by simp [hp0])]
  simp only [hks_zero, List.map_const', List.length_range, List.map_range_eq_ofFn, List.map_ofFn,
    Function.comp_def, lweCtResidues, List.getD_eq_getElem?_getD, lwePackPubFuncKS,
    pubFuncKeySwitch_eq_sum]
  have hmask_alg := hks_zero_alg true
  have hbody_ks := hks_zero_alg false
  simp only [↓reduceIte, Bool.false_eq_true] at hmask_alg hbody_ks
  refine Prod.ext (List.ext_getElem (by simp [ctResidues, polyResidues]) fun _ _ _ => by
      simp [ctResidues, polyResidues, hmask_alg])
    (List.ext_getElem (by simp [ctResidues, polyResidues]) fun c hc _ => ?_)
  have hcd : c < d := by simpa using hc
  simp only [List.getElem_ofFn, ctResidues, polyResidues, hbody_ks, add_zero, hbody_alg ⟨c, hcd⟩]
  have hks0 : (List.map (fun ks : List ℕ × List ℕ => ks.2[c]?.getD 0)
      (List.replicate (min (pubFuncKSKResidues pksk).length n)
        (List.replicate d 0, List.replicate d 0))).sum = 0 := by
    simp [hcd]
  rw [hks0, add_zero]
  simpa [List.getElem?_ofFn, hcd] using hbAgg ⟨c, hcd⟩

/-- `lwePackPubFuncKSResidues` agrees with `TFHE.lwePackPubFuncKS` whenever `p ≤ d` and
`p ≠ 0 → n ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q` (holding unconditionally at `q = 0` whenever `p = 0`,
`n = 0`, `ℓ = 0`, or `b = 0`). -/
theorem lwePackPubFuncKSResidues_eq {n d q ℓ p : ℕ} (hp : p ≤ d) (b : ℕ)
    (hq : p ≠ 0 → n ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q) (pksk : PubFuncKSKey n d q ℓ)
    (cts : Fin p → LWECiphertext n q) :
    lwePackPubFuncKSResidues n d q b ℓ (pubFuncKSKResidues pksk)
        (List.ofFn fun k => lweCtResidues (cts k)) =
      ctResidues (lwePackPubFuncKS hp b pksk cts) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hp0 : p = 0
    · subst hp0
      have h0 := pubFuncKeySwitchResidues_eq b (fun _ h => absurd rfl h) pksk cts
        (fun k => Negacyclic.ofCoeffs fun r : Fin d =>
          if r = k.castLE hp then (1 : ZMod 0) else 0)
      simpa [lwePackPubFuncKSResidues, lwePackPubFuncKS] using h0
    · have hz : n = 0 ∨ ℓ = 0 ∨ b = 0 := by
        by_contra h
        push Not at h
        exact Nat.lt_irrefl 0 (hq hp0 h.1 h.2.1 h.2.2)
      exact lwePackPubFuncKSResidues_eq_zero_mod hp b hp0 hz pksk cts
  have hfs : ((List.range (List.ofFn fun k => lweCtResidues (cts k)).length).map fun k =>
      (List.range d).map fun r => if r = k then 1 % q else 0) =
      List.ofFn fun k : Fin p =>
        polyResidues
          (Negacyclic.ofCoeffs fun r : Fin d =>
            if r = k.castLE hp then (1 : ZMod q) else 0).coeffs := by
    rw [List.length_ofFn, List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun k => ?_
    rw [polyResidues, List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun r => ?_
    simp only [Fin.ext_iff, Fin.val_castLE]
    split_ifs
    · cases q with
      | zero => exact absurd rfl hq0
      | succ q =>
        cases q with
        | zero => simp [Subsingleton.elim (1 : ZMod 1) 0]
        | succ q =>
          let : Fact (1 < q + 2) := ⟨by omega⟩
          simp [ZMod.val_one]
    · simp
  rw [lwePackPubFuncKSResidues]
  dsimp only
  rw [hfs, lwePackPubFuncKS]
  exact pubFuncKeySwitchResidues_eq b (fun _ _ => Nat.pos_of_ne_zero hq0) pksk cts _

/-- `slotBasisPolyResidues` agrees with `List.ofFn (slotBasisPoly hm ζ hprim row col).coeffs` for
all `1 ≤ m`, prime `t`, and primitive `2 * 2 ^ m`-th root `ζ : ZMod t`. -/
theorem slotBasisPolyResidues_eq {m t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (row : Fin 2) (col : Fin (2 ^ m / 2)) :
    slotBasisPolyResidues (2 ^ m) t ζ.val row.val col.val =
      List.ofFn (slotBasisPoly hm ζ hprim row col).coeffs := by
  have ht1 : 1 % t = (1 : ZMod t).val := by
    let : Fact (1 < t) := ⟨(Fact.out : t.Prime).one_lt⟩
    rw [Nat.mod_eq_of_lt (Fact.out : t.Prime).one_lt, ZMod.val_one]
  have hrow (r0 : Fin 2) :
      ((List.range (2 ^ m / 2)).map fun c => if row.val = r0.val ∧ c = col.val then 1 % t else 0) =
        List.ofFn fun c : Fin (2 ^ m / 2) =>
          (if r0 = row ∧ c = col then (1 : ZMod t) else 0).val := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun c => ?_
    by_cases h : r0 = row ∧ c = col
    · simp [h, ht1]
    · have h' : ¬ (row.val = r0.val ∧ c.val = col.val) := fun ⟨hr, hc⟩ =>
        h ⟨Fin.ext hr.symm, Fin.ext hc⟩
      simp [h, h']
  dsimp only [slotBasisPolyResidues]
  change ((slotEncodeResidues t ζ.val
    ((List.range (2 ^ m / 2)).map fun c =>
        if row.val = (0 : Fin 2).val ∧ c = col.val then 1 % t else 0,
     (List.range (2 ^ m / 2)).map fun c =>
        if row.val = (1 : Fin 2).val ∧ c = col.val then 1 % t else 0)).map
      (valMinAbsResidue t)) = _
  rw [hrow 0, hrow 1]
  change (slotEncodeResidues t ζ.val
    (slotMatrixResidues fun r c => if r = row ∧ c = col then (1 : ZMod t) else 0)).map
      (valMinAbsResidue t) = _
  rw [slotEncodeResidues_eq hm ζ hprim]
  simp [polyResidues, List.map_ofFn, Function.comp_def, slotBasisPoly, materializePoly_eq,
    valMinAbsResidue_val, centerLiftPoly]

private def rowMajorEquiv {m : ℕ} (hm : 1 ≤ m) : Fin 2 × Fin (2 ^ m / 2) ≃ Fin (2 ^ m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))))

private theorem ofFn_append_ofFn_rowMajor {m : ℕ} {α : Type} (hm : 1 ≤ m)
    (g : Fin 2 → Fin (2 ^ m / 2) → α) :
    (List.ofFn fun col => g 0 col) ++ (List.ofFn fun col => g 1 col) =
      List.ofFn fun idx : Fin (2 ^ m) =>
        let rc := (rowMajorEquiv hm).symm idx
        g rc.1 rc.2 := by
  have hd : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  symm
  have hcast := List.ofFn_congr hd.symm (fun idx : Fin (2 ^ m) =>
    g ((rowMajorEquiv hm).symm idx).1 ((rowMajorEquiv hm).symm idx).2)
  dsimp only
  rw [hcast, List.ofFn_mul]
  have hrc (i : Fin 2) (j : Fin (2 ^ m / 2)) :
      (rowMajorEquiv hm).symm (Fin.cast hd ⟨i.val * (2 ^ m / 2) + j.val, by
        have := (finProdFinEquiv (i, j)).isLt
        simp only [finProdFinEquiv_apply_val] at this
        nlinarith⟩) = (i, j) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [rowMajorEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finProdFinEquiv_apply_val]
    ring
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    hrc]
  rfl

/-- `lwePackSlotsPubFuncKSResidues` agrees with `TFHE.lwePackSlotsPubFuncKS` on row-major
`slotLWECtsResidues` for all `1 ≤ m`, prime `t`, primitive `2 * 2 ^ m`-th root `ζ : ZMod t`, and
nonzero `q`. -/
theorem lwePackSlotsPubFuncKSResidues_eq {m n t q ℓ : ℕ} [Fact t.Prime] [NeZero q]
    (hm : 1 ≤ m) (ζ : ZMod t) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (b : ℕ)
    (pksk : PubFuncKSKey n (2 ^ m) q ℓ)
    (cts : Fin 2 → Fin (2 ^ m / 2) → LWECiphertext n q) :
    lwePackSlotsPubFuncKSResidues (2 ^ m) t ζ.val n q b ℓ (pubFuncKSKResidues pksk)
        (slotLWECtsResidues cts) =
      ctResidues (lwePackSlotsPubFuncKS hm ζ hprim b pksk cts) := by
  have hfs_row (row : Fin 2) :
      ((List.range (2 ^ m / 2)).map fun col =>
        (slotBasisPolyResidues (2 ^ m) t ζ.val row.val col).map fun z => (z % (q : ℤ)).toNat) =
        List.ofFn fun col : Fin (2 ^ m / 2) =>
          polyResidues (castPoly (q := q) (slotBasisPoly hm ζ hprim row col)).coeffs := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun col => ?_
    rw [slotBasisPolyResidues_eq hm ζ hprim row col]
    simp [polyResidues, List.map_ofFn, Function.comp_def, castPoly, coeffs_mapPoly,
      ZMod.toNat_emod_eq_val]
  have hcts_eq := ofFn_append_ofFn_rowMajor hm fun r c => lweCtResidues (cts r c)
  have h0 := hfs_row 0
  have h1 := hfs_row 1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  rw [lwePackSlotsPubFuncKSResidues]
  dsimp only
  rw [slotLWECtsResidues, hcts_eq, h0, h1,
    ofFn_append_ofFn_rowMajor hm fun r c =>
      polyResidues (castPoly (q := q) (slotBasisPoly hm ζ hprim r c)).coeffs,
    pubFuncKeySwitchResidues_eq b (fun _ _ => NeZero.pos q) pksk
      (fun idx => cts ((rowMajorEquiv hm).symm idx).1 ((rowMajorEquiv hm).symm idx).2)
      (fun idx => castPoly (slotBasisPoly hm ζ hprim
        ((rowMajorEquiv hm).symm idx).1 ((rowMajorEquiv hm).symm idx).2))]
  congr 1
  have hcomp := pubFuncKeySwitch_comp_equiv b pksk
    ((rowMajorEquiv hm).symm.trans (slotIndexEquiv hm))
    (fun idx => cts ((slotIndexEquiv hm).symm idx).1 ((slotIndexEquiv hm).symm idx).2)
    (fun idx => castPoly (slotBasisPoly hm ζ hprim
      ((slotIndexEquiv hm).symm idx).1 ((slotIndexEquiv hm).symm idx).2))
  simpa only [lwePackSlotsPubFuncKS, Function.comp_def, Equiv.trans_apply,
    Equiv.symm_apply_apply] using hcomp

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

private theorem computableInPolyTime_aggPoly {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {pairs : α → List (List ℕ × (List ℕ × ℕ))}
    {wt : (List ℕ × (List ℕ × ℕ)) → α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hpairs : ComputableInPolyTime pairs enc (encList (encProd (encList encNat) encLWECtResidues)))
    (hwt : ComputableInPolyTime (fun p : (α × ℕ) × (List ℕ × (List ℕ × ℕ)) => wt p.2 p.1.1)
      (encProd (encProd enc encNat) (encProd (encList encNat) encLWECtResidues)) encNat) :
    ComputableInPolyTime
      (fun x => (List.range (d x)).map fun c =>
        ((pairs x).map fun (f, ct) => (wt (f, ct) x % q x) * (f.getD c 0 % q x) % q x).sum % q x)
      enc (encList encNat) := by
  have hfst := ComputableInPolyTime.fst enc encNat
  have hq1 := hq.comp hfst
  have hq2 := hq1.comp (ComputableInPolyTime.fst _ (encProd (encList encNat) encLWECtResidues))
  have hfGet := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
    ((ComputableInPolyTime.fst _ encLWECtResidues).comp
      (ComputableInPolyTime.snd _ (encProd (encList encNat) encLWECtResidues)))
    ((ComputableInPolyTime.snd enc encNat).comp
      (ComputableInPolyTime.fst _ (encProd (encList encNat) encLWECtResidues)))
  have hterm : ComputableInPolyTime
      (fun p : (α × ℕ) × (List ℕ × (List ℕ × ℕ)) =>
        (wt p.2 p.1.1 % q p.1.1) * (p.2.1.getD p.1.2 0 % q p.1.1) % q p.1.1)
      (encProd (encProd enc encNat) (encProd (encList encNat) encLWECtResidues)) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod' hwt hq2)
        (ComputableInPolyTime.binary_mod' hfGet hq2)) hq2
  have hcoef : ComputableInPolyTime
      (fun p : α × ℕ =>
        ((pairs p.1).map fun (f, ct) =>
          (wt (f, ct) p.1 % q p.1) * (f.getD p.2 0 % q p.1) % q p.1).sum % q p.1)
      (encProd enc encNat) encNat :=
    ComputableInPolyTime.binary_mod'
      ((by realize_ppt :
          ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encNat) encNat).comp
        (ComputableInPolyTime.mapWith hterm ComputableInPolyTime.id' (hpairs.comp hfst))) hq1
  exact ComputableInPolyTime.mapWith hcoef ComputableInPolyTime.id'
    (ComputableInPolyTime.range_binary' hd)

/-- `pubFuncKeySwitchResidues` is computable in uniform polynomial time with unary `d` and binary
`n`, `q`, `b`, `ℓ`, key, polynomial, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_pubFuncKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {n d q b ℓ : α → ℕ}
    {pksk : α → List (List (List ℕ × List ℕ))}
    {fs : α → List (List ℕ)} {cts : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hpksk : ComputableInPolyTime pksk enc encPubFuncKSKResidues)
    (hfs : ComputableInPolyTime fs enc encPolyVecResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => pubFuncKeySwitchResidues (n x) (d x) (q x) (b x) (ℓ x) (pksk x) (fs x) (cts x))
      enc encCtResidues := by
  have hfst := ComputableInPolyTime.fst enc encNat
  have hz : ComputableInPolyTime (fun x => List.replicate (d x) 0) enc (encList encNat) := by
    realize_ppt
  have hpairs : ComputableInPolyTime (fun x => (fs x).zip (cts x))
      enc (encList (encProd (encList encNat) encLWECtResidues)) := by
    realize_ppt
  have hcond : ComputableInPolyTime (fun x => decide (d x = 0) || ((fs x).zip (cts x)).isEmpty)
      enc encBool := by
    realize_ppt
  have hrangeN := ComputableInPolyTime.range_binary'
    (ComputableInPolyTime.binary_min_unary' (by realize_ppt : ComputableInPolyTime
      (fun x => (pksk x).length) enc encUnary) hn)
  have hbAgg := computableInPolyTime_aggPoly hd hq hpairs
    (wt := fun p _ => p.2.2) (by realize_ppt)
  have haAgg := computableInPolyTime_aggPoly (hd.comp hfst) (hq.comp hfst) (hpairs.comp hfst)
    (wt := fun p xi => p.2.1.getD xi.2 0)
    (ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0
      ((ComputableInPolyTime.fst _ encNat).comp
        ((ComputableInPolyTime.snd _ encLWECtResidues).comp
          (ComputableInPolyTime.snd _ (encProd (encList encNat) encLWECtResidues))))
      ((ComputableInPolyTime.snd enc encNat).comp
        ((ComputableInPolyTime.fst _ encNat).comp
          (ComputableInPolyTime.fst _ (encProd (encList encNat) encLWECtResidues)))))
  have hpksk_i := ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues)
    (encL := encPubFuncKSKResidues) [] (hpksk.comp hfst) (ComputableInPolyTime.snd enc encNat)
  have hks := computableInPolyTime_keySwitchResidues (hd.comp hfst) (hq.comp hfst) (hb.comp hfst)
    (hℓ.comp hfst) hpksk_i (haAgg.prod (hz.comp hfst))
  have hksTerms := ComputableInPolyTime.mapWith hks ComputableInPolyTime.id' hrangeN
  have hrangeD := ComputableInPolyTime.range_binary' hd
  have hsumList : ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encNat) encNat := by
    realize_ppt
  have hsumTerm (sel : List ℕ × List ℕ → List ℕ)
      (hsel : ComputableInPolyTime sel encCtResidues (encList encNat)) :=
    hsumList.comp (ComputableInPolyTime.mapWith
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0
          (hsel.comp (ComputableInPolyTime.snd _ encCtResidues))
          ((ComputableInPolyTime.snd enc encNat).comp
            (ComputableInPolyTime.fst _ encCtResidues)))
        ((hq.comp hfst).comp (ComputableInPolyTime.fst _ encCtResidues)))
      ComputableInPolyTime.id' (hksTerms.comp hfst))
  have hq1 := hq.comp hfst
  have hmask := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.binary_mod' (hsumTerm Prod.fst (ComputableInPolyTime.fst _ _)) hq1)
    ComputableInPolyTime.id' hrangeD
  have hbGet := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
    (hbAgg.comp hfst) (ComputableInPolyTime.snd enc encNat)
  have hbody := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' hbGet
        (hsumTerm Prod.snd (ComputableInPolyTime.snd _ _))) hq1)
    ComputableInPolyTime.id' hrangeD
  exact (ComputableInPolyTime.ite' hcond (hz.prod hz) (hmask.prod hbody)).of_enc_eq fun _ => by
    simp [pubFuncKeySwitchResidues]

/-- `lwePackPubFuncKSResidues` is computable in uniform polynomial time with unary `d` and binary
`n`, `q`, `b`, `ℓ`, key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_lwePackPubFuncKSResidues {α : Type} {enc : α ↪ List Bool}
    {n d q b ℓ : α → ℕ}
    {pksk : α → List (List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hpksk : ComputableInPolyTime pksk enc encPubFuncKSKResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lwePackPubFuncKSResidues (n x) (d x) (q x) (b x) (ℓ x) (pksk x) (cts x))
      enc encCtResidues := by
  have _ := ComputableInPolyTime.range_binary
  have hfs : ComputableInPolyTime
      (fun x => (List.range (cts x).length).map fun k =>
        (List.range (d x)).map fun r => if r = k then 1 % q x else 0)
      enc (encList (encList encNat)) := by
    realize_ppt
  unfold lwePackPubFuncKSResidues
  realize_ppt

/-- `slotBasisPolyResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`ζ`, `row`, and `col`. -/
@[fun_prop]
theorem computableInPolyTime_slotBasisPolyResidues {α : Type} {enc : α ↪ List Bool}
    {d t ζ row col : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hrow : ComputableInPolyTime row enc encNat)
    (hcol : ComputableInPolyTime col enc encNat) :
    ComputableInPolyTime
      (fun x => slotBasisPolyResidues (d x) (t x) (ζ x) (row x) (col x))
      enc (encList encIntBin) := by
  have hfst := ComputableInPolyTime.fst enc encNat
  have hz : ComputableInPolyTime (fun p : α × ℕ => valMinAbsResidue (t p.1) p.2)
      (encProd enc encNat) encIntBin :=
    ComputableInPolyTime.valMinAbsResidue (ht.comp hfst) (ComputableInPolyTime.snd enc encNat)
  have henc : ComputableInPolyTime
      (fun x => slotEncodeResidues (t x) (ζ x)
        ((List.range (d x / 2)).map fun c => if row x = 0 ∧ c = col x then 1 % t x else 0,
         (List.range (d x / 2)).map fun c => if row x = 1 ∧ c = col x then 1 % t x else 0))
      enc (encList encNat) := by
    have _ := ComputableInPolyTime.range_binary
    realize_ppt
  exact ComputableInPolyTime.mapWith hz ComputableInPolyTime.id' henc

/-- `lwePackSlotsPubFuncKSResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `ζ`, `n`, `q`, `b`, `ℓ`, key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_lwePackSlotsPubFuncKSResidues {α : Type} {enc : α ↪ List Bool}
    {d t ζ n q b ℓ : α → ℕ}
    {pksk : α → List (List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hn : ComputableInPolyTime n enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hpksk : ComputableInPolyTime pksk enc encPubFuncKSKResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lwePackSlotsPubFuncKSResidues (d x) (t x) (ζ x) (n x) (q x) (b x) (ℓ x)
        (pksk x) (cts x))
      enc encCtResidues := by
  have hfst := ComputableInPolyTime.fst enc encNat
  have hmod : ComputableInPolyTime
      (fun w : (α × ℕ) × ℤ => (w.2 % (q w.1.1 : ℤ)).toNat)
      (encProd (encProd enc encNat) encIntBin) encNat :=
    ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd _ encIntBin)
      (hq.comp (hfst.comp (ComputableInPolyTime.fst _ encIntBin)))
  have hhalf : ComputableInPolyTime (fun x => List.range (d x / 2)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary' ((ComputableInPolyTime.unary_div_const 2).comp hd)
  have hrow (r : ℕ) : ComputableInPolyTime
      (fun x => (List.range (d x / 2)).map fun col =>
        (slotBasisPolyResidues (d x) (t x) (ζ x) r col).map fun z => (z % (q x : ℤ)).toNat)
      enc (encList (encList encNat)) := by
    have hpoly : ComputableInPolyTime
        (fun p : α × ℕ => (slotBasisPolyResidues (d p.1) (t p.1) (ζ p.1) r p.2).map
          fun z => (z % (q p.1 : ℤ)).toNat)
        (encProd enc encNat) (encList encNat) :=
      ComputableInPolyTime.mapWith hmod ComputableInPolyTime.id'
        (computableInPolyTime_slotBasisPolyResidues (hd.comp hfst) (ht.comp hfst) (hζ.comp hfst)
          (by realize_ppt) (ComputableInPolyTime.snd enc encNat))
    exact ComputableInPolyTime.mapWith hpoly ComputableInPolyTime.id' hhalf
  have hfs := ComputableInPolyTime.listAppend' (hrow 0) (hrow 1)
  unfold lwePackSlotsPubFuncKSResidues
  realize_ppt

/-! ### 5. Closed Non-Degenerate and Boundary Witnesses -/

-- W1: non-degenerate `n = 2, m = 2, d = 4, t = 17, ζ = 2, q = 257, b = 2, ℓ = 5`, nonzero
-- distinct `s_in`, `pksk`, and `cts`, verifying all four native operations against their
-- algebraic counterparts, evaluating `slotBasisPolyResidues 4 17 2 1 1` directly, and checking a
-- concrete `pubFuncKeySwitchResidues` call with nonzero key-switch contribution in both digits.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    let s_in : Fin 2 → ZMod 257 := ![3, -2]
    let S : Negacyclic (ZMod 257) (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 2, 0]
    let a : Fin 2 → Fin 5 → Negacyclic (ZMod 257) (2 ^ 2) :=
      fun i j => Negacyclic.ofCoeffs fun r => ((i.val + 3 * j.val + r.val + 1 : ℕ) : ZMod 257)
    let e : Fin 2 → Fin 5 → Negacyclic ℤ (2 ^ 2) :=
      fun i j => Negacyclic.ofCoeffs fun r => if (i.val + j.val + r.val) % 2 = 0 then 2 else -1
    let pksk := pubFuncKSKeyEncrypt 2 S s_in a e
    let cts : Fin 2 → Fin (2 ^ 2 / 2) → LWECiphertext 2 257 :=
      fun row col =>
        ⟨![((row.val + col.val + 1 : ℕ) : ZMod 257), ((2 * row.val + 3 : ℕ) : ZMod 257)],
          ((row.val * 5 + col.val * 7 + 11 : ℕ) : ZMod 257)⟩
    let ctsLin : Fin 4 → LWECiphertext 2 257 := fun k =>
      let rc := (slotIndexEquiv (m := 2) (by decide)).symm k
      cts rc.1 rc.2
    let fs : Fin 4 → Negacyclic (ZMod 257) (2 ^ 2) :=
      fun k => Negacyclic.ofCoeffs fun r => ((k.val + r.val + 1 : ℕ) : ZMod 257)
    pubFuncKeySwitchResidues 2 4 257 2 5 (pubFuncKSKResidues pksk)
        (List.ofFn fun k => polyResidues (fs k).coeffs)
        (List.ofFn fun k => lweCtResidues (ctsLin k)) =
      ctResidues (pubFuncKeySwitch 2 pksk ctsLin fs) ∧
    lwePackPubFuncKSResidues 2 4 257 2 5 (pubFuncKSKResidues pksk)
        (List.ofFn fun k => lweCtResidues (ctsLin k)) =
      ctResidues (lwePackPubFuncKS le_rfl 2 pksk ctsLin) ∧
    slotBasisPolyResidues 4 17 2 1 1 =
      List.ofFn (slotBasisPoly (m := 2) (by decide) (2 : ZMod 17) hprim 1 ⟨1, by decide⟩).coeffs ∧
    lwePackSlotsPubFuncKSResidues 4 17 2 2 257 2 5 (pubFuncKSKResidues pksk)
        (slotLWECtsResidues cts) =
      ctResidues (lwePackSlotsPubFuncKS (by decide) (2 : ZMod 17) hprim 2 pksk cts) ∧
    slotBasisPolyResidues 4 17 2 1 1 = [-4, 8, 1, -2] ∧
    pubFuncKeySwitchResidues 1 2 17 2 2 [[([1, 2], [3, 4]), ([5, 6], [7, 8])]]
        [[1, 3]] [([5], 6)] = ([1, 8], [15, 10]) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
  have hsb := slotBasisPolyResidues_eq (m := 2) (by decide) (2 : ZMod 17) hprim 1 ⟨1, by decide⟩
  have hval : slotBasisPolyResidues 4 17 2 1 1 = [-4, 8, 1, -2] := by
    let p : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![13, 8, 1, 15]
    have hp : (batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim).symm
        (fun r c => if r = 1 ∧ c = ⟨1, by decide⟩ then 1 else 0) = p := by
      rw [RingEquiv.symm_apply_eq]
      funext r c
      simp only [batchEquiv_apply, negacyclicCRTEquiv_apply, slotIndex_val, p]
      fin_cases r <;> fin_cases c <;> decide
    change slotBasisPolyResidues (2 ^ 2) 17 (2 : ZMod 17).val (1 : Fin 2).val
      (⟨1, by decide⟩ : Fin (2 ^ 2 / 2)).val = _
    rw [hsb, slotBasisPoly, materializePoly_eq, hp]
    simp only [centerLiftPoly, p]
    decide
  exact ⟨pubFuncKeySwitchResidues_eq 2 (fun _ _ => by decide) _ _ _,
    lwePackPubFuncKSResidues_eq le_rfl 2 (fun _ _ => by decide) _ _,
    hsb,
    lwePackSlotsPubFuncKSResidues_eq (by decide) (2 : ZMod 17) hprim 2 _ _,
    hval, by decide⟩

-- W2: degenerate and boundary checks (`n = 0`, `p = 0`, `d = 0`, `q = 0`, `b = 0`, `ℓ = 0`,
-- `t = 0` and `t = 1` at `d = 0`, empty/mismatched lists), `q = 0` checks for
-- `lwePackPubFuncKSResidues` at `n = 0`, `ℓ = 0`, `b = 0` (including `[-1, 2]`), plus `q = 0`
-- counterexamples showing the guards on `pubFuncKeySwitchResidues_eq` and
-- `lwePackPubFuncKSResidues_eq` are needed.
private example :
    pubFuncKeySwitchResidues 0 0 0 0 0 [] [] [] = ([], []) ∧
    pubFuncKeySwitchResidues 1 2 0 1 1 [[]] [] [([3], 5)] = ([0, 0], [0, 0]) ∧
    pubFuncKeySwitchResidues 1 2 17 1 1 [[]] [[1, 2]] [] = ([0, 0], [0, 0]) ∧
    pubFuncKeySwitchResidues 0 2 17 2 2 [] [[1, 3], [2, 1]] [([], 4), ([], 5)] = ([0, 0], [14, 0]) ∧
    pubFuncKeySwitchResidues 1 2 17 0 2 [[([1, 2], [3, 4]), ([5, 6], [7, 8])]]
        [[1, 0]] [([5], 6)] = ([0, 0], [6, 0]) ∧
    pubFuncKeySwitchResidues 1 2 17 2 0 [[]] [[1, 0]] [([5], 6)] = ([0, 0], [6, 0]) ∧
    lwePackPubFuncKSResidues 0 2 0 0 0 [] [] = ([0, 0], [0, 0]) ∧
    lwePackPubFuncKSResidues 0 2 17 2 2 [] [([], 4), ([], 5)] = ([0, 0], [4, 5]) ∧
    lwePackPubFuncKSResidues 0 2 0 1 1 [] [([3], 5), ([4], 6)] = ([0, 0], [5, 6]) ∧
    lwePackPubFuncKSResidues 1 2 0 1 0 [[]] [([3], 5), ([4], 6)] = ([0, 0], [5, 6]) ∧
    lwePackPubFuncKSResidues 1 2 0 0 1 [[([1, 2], [3, 4])]] [([3], 5), ([4], 6)] =
      ([0, 0], [5, 6]) ∧
    lwePackPubFuncKSResidues 0 2 0 1 1 []
        (List.ofFn fun k : Fin 2 =>
          lweCtResidues ((![⟨Fin.elim0, (-1 : ZMod 0)⟩, ⟨Fin.elim0, 2⟩] :
            Fin 2 → LWECiphertext 0 0) k)) =
      ([0, 0], [1, 2]) ∧
    slotBasisPolyResidues 0 17 2 0 0 = [] ∧
    slotBasisPolyResidues 0 0 2 0 0 = [] ∧
    slotBasisPolyResidues 0 1 0 0 0 = [] ∧
    pubFuncKeySwitchResidues 0 1 0 0 0 [] [[1], [1]] [([], 1), ([], 2)] ≠
      ctResidues (pubFuncKeySwitch (n := 0) (d := 1) (q := 0) (ℓ := 0) (p := 2) 0 ⟨Fin.elim0⟩
        ![⟨Fin.elim0, (-1 : ZMod 0)⟩, ⟨Fin.elim0, (2 : ZMod 0)⟩] fun _ => 1) ∧
    lwePackPubFuncKSResidues 1 1 0 1 1 [[([1], [1])]] [([1], 0)] ≠
      ctResidues (lwePackPubFuncKS (n := 1) (d := 1) (q := 0) (ℓ := 1) (p := 1) le_rfl 1
        ⟨fun _ => ⟨fun _ => ⟨1, 1⟩⟩⟩ ![⟨![1], 0⟩]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun x => x.2.getD 0 0) h
    rw [pubFuncKeySwitch_eq_sum] at h1
    simp only [ctResidues, polyResidues, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Fin.sum_univ_two, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_one,
      dite_true, Option.getD_some, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [← add_smul, show (-1 + 2 : ZMod 0) = 1 by ring, one_smul, Negacyclic.coeffs_one] at h1
    revert h1
    decide
  · intro h
    have h1 := congrArg (fun x => x.1.getD 0 0) h
    rw [lwePackPubFuncKS, pubFuncKeySwitch_eq_sum] at h1
    simp only [ctResidues, polyResidues, Fin.sum_univ_one, keySwitch, keySwitchWith,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_one, dite_true,
      Option.getD_some] at h1
    have h0 : (lwePackPubFuncKSResidues 1 1 0 1 1 [[([1], [1])]] [([1], 0)]).1[0]?.getD 0 = 0 := by
      decide
    rw [h0] at h1
    revert h1
    decide

end Cslib.Crypto.RLWE.TFHE
