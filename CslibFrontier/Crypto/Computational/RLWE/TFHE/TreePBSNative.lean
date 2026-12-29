/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomainNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.TreePBS
public import Mathlib.Data.List.SplitLengths

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Tree-Based Programmable Bootstrapping (`Tree-PBS`)

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for deterministic
bottom-up tree-based large-precision TFHE programmable bootstrapping (`Tree-PBS`) over
`Negacyclic (ZMod q) d` and scalar `LWECiphertext n q` (background:
[GuimaraesBorinAranha2021][GuimaraesBorinAranha2021],
[ChillottiGamaGeorgievaIzabachene2016][ChillottiGamaGeorgievaIzabachene2016],
[ChillottiGamaGeorgievaIzabachene2017][ChillottiGamaGeorgievaIzabachene2017],
[GentrySahaiWaters2013][GentrySahaiWaters2013]):

1. **Canonical projections and encoding** (`encTreePFKSKeyResidues`, `treePFKSKeyResidues`,
   `treeTableResidues`, `treeTableResiduesImpl`): names `encList encPrivFuncKSKResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/FullDomainNative.lean` and projects
   `(Fin k → Fin B) → ZMod q` tables to flat row-major length-`B ^ k` residue lists (with a
   materialized `Vector`-prefix compiler backend installed via `@[csimp]`).
2. **Disjoint-support leaf LUT, `B`-way LWE packing, and blind-rotation selection**
   (`treeLeafLUTResidues`, `treePackLWEsResidues`, `treeSelectLWEResidues`): reuses
   `privFuncKeySwitchResidues`, `lweModSwitchResidues`, `blindRotateAccResidues`,
   `sampleExtractResidues`, and `lweKeySwitchResidues` directly, keeping `B`, `q`, `b_g`, `b_ks`,
   `b_pf`, `ℓ_br`, `ℓ_ks`, and `ℓ_pf` binary (`encNat`) and only `d` unary (`encUnary`).
3. **Bottom-up layer-by-layer `Tree-PBS`** (`treePBSWithCountResidues`, `treePBSResidues`):
   derives `n := bk.length` and evaluates `table` from the least-significant selector digit upward
   by chunking the current layer into blocks of size `B := pfks.length`, keeping the exact PBS
   invocation count alongside the output ciphertext, and bounding intermediate layer states in
   `bk.length`, `q`, `digits.length`, and `table.length` for
   `Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec`.

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.treeLeafLUT`, `TFHE.treePackLWEs`, `TFHE.treeSelectLWE`,
`TFHE.treePBSWithCount`, and `TFHE.treePBS`. Only ring degree `d` uses unary `encUnary` across all
five operations; LWE dimension `n` is derived from `bk.length` (in `treePBSWithCountResidues` and
`treePBSResidues`) and `ct_sel.1.length` (in `treeSelectLWEResidues`), while radix `B`, modulus `q`,
decomposition bases, gadget lengths, and residues use binary `encNat`. On non-canonical inputs with
`digits ≠ []`, `treePBSWithCountResidues` fails closed to `(([], 0), 0)` when `B = 0 || d = 0 ||
q = 0` and trims each layer ciphertext to `(ct.1.take bk.length, ct.2 % q)` so the fold accumulator
stays polynomially bounded across all inputs. No noise bounds, security claims, or asymptotic
runtime claims are proved.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encTreePFKSKeyResidues`: framed binary encoding for `TreePFKSKey` lists.
* `Cslib.Crypto.RLWE.TFHE.treePFKSKeyResidues`, `Cslib.Crypto.RLWE.TFHE.treeTableResidues`,
  `Cslib.Crypto.RLWE.TFHE.treeTableResiduesImpl`: canonical residue projections of `TreePFKSKey`
  and `(Fin k → Fin B) → ZMod q` lookup tables, plus the materialized `Vector`-prefix compiler
  backend for `treeTableResidues`.
* `Cslib.Crypto.RLWE.TFHE.treeLeafLUTResidues`: native residue list for `treeLeafLUT`.
* `Cslib.Crypto.RLWE.TFHE.treePackLWEsResidues`: native `B`-way LWE-to-RLWE packing reusing
  `privFuncKeySwitchResidues`.
* `Cslib.Crypto.RLWE.TFHE.treeSelectLWEResidues`: native encrypted-accumulator blind-rotation
  selection composing `treePackLWEsResidues`, `lweModSwitchResidues`, `blindRotateAccResidues`,
  `sampleExtractResidues`, and `lweKeySwitchResidues`.
* `Cslib.Crypto.RLWE.TFHE.treePBSWithCountResidues`, `Cslib.Crypto.RLWE.TFHE.treePBSResidues`:
  bottom-up native `Tree-PBS` evaluator with paired PBS call count and ciphertext-only projection.

## Main results

* `Cslib.Crypto.RLWE.TFHE.treeTableResidues_eq_treeTableResiduesImpl`: `@[csimp]` replacement of
  `treeTableResidues` by `treeTableResiduesImpl` in compiled code.
* `Cslib.Crypto.RLWE.TFHE.treeLeafLUTResidues_eq`: exact semantic agreement with
  `TFHE.treeLeafLUT` under `[NeZero d]` and `B ∣ d` for all `q : ℕ` (including `q = 0`).
* `Cslib.Crypto.RLWE.TFHE.treePackLWEsResidues_eq`: exact semantic agreement with
  `TFHE.treePackLWEs` under `d ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → (n ≠ 0 ∨ 1 < B ∨ 1 < ℓ_pf) → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.treeSelectLWEResidues_eq`: exact semantic agreement with
  `TFHE.treeSelectLWE` under `[NeZero d]` and `ℓ_pf ≠ 0 → b_pf ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.treePBSWithCountResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.treePBSResidues_eq`: exact semantic agreement with
  `TFHE.treePBSWithCount` and `TFHE.treePBS` under `[NeZero d]` and `k ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_treeLeafLUTResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_treePackLWEsResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_treeSelectLWEResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_treePBSWithCountResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_treePBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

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
* [A. Guimarães, E. Borin, and D. F. Aranha, *Revisiting the functional bootstrap in
  TFHE*][GuimaraesBorinAranha2021], IACR Transactions on Cryptographic Hardware and Embedded
  Systems 2021(2), pp. 229–253, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Canonical Residue Projections and Native Operations -/

/-- Framed binary residue encoding for `TreePFKSKey` lists, mirroring `encBKResidues`. -/
abbrev encTreePFKSKeyResidues :
    List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ↪ List Bool :=
  encList encPrivFuncKSKResidues

/-- Canonical residue list of a `TreePFKSKey`, reusing `encTreePFKSKeyResidues`. -/
@[expose] def treePFKSKeyResidues {n d q ℓ_pf B : ℕ} (pfks : TreePFKSKey n d q ℓ_pf B) :
    List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) :=
  List.ofFn fun j : Fin B => privFuncKSKResidues (pfks.keys j)

/-- Flat row-major length-`B ^ k` residue list of a `k`-digit radix-`B` lookup table
`table : (Fin k → Fin B) → ZMod q`. Replaced in compiled code by `treeTableResiduesImpl` via
`@[csimp]` `treeTableResidues_eq_treeTableResiduesImpl`. -/
@[expose] def treeTableResidues {B q : ℕ} : ∀ {k : ℕ}, ((Fin k → Fin B) → ZMod q) → List ℕ
  | 0, table => [(table Fin.elim0).val]
  | _ + 1, table =>
      (List.ofFn fun j : Fin B =>
        treeTableResidues (fun rest => table (Fin.cons j rest))).flatten

private def treeTableResiduesGo {B q kTot : ℕ} (table : (Fin kTot → Fin B) → ZMod q) :
    ∀ (depth rem : ℕ), depth + rem = kTot → Vector (Fin B) depth → List ℕ
  | depth, 0, hsum, pref => [(table fun i => pref[i.val]'(by omega)).val]
  | depth, rem + 1, hsum, pref =>
      (List.ofFn fun j : Fin B =>
        treeTableResiduesGo table (depth + 1) rem (by omega) (pref.push j)).flatten

/-- Materialized `Vector`-prefix compiler backend for `treeTableResidues`, extending
`pref : Vector (Fin B) depth` with `pref.push j` (zero `Fin.cons` closure stacking). -/
def treeTableResiduesImpl {B q k : ℕ} (table : (Fin k → Fin B) → ZMod q) : List ℕ :=
  treeTableResiduesGo table 0 k (Nat.zero_add k) #v[]

/-- Native residue list realizing `testPoly (treeLeafLUT B d hBd leaf)` modulo `q`, outputting
zeros when `B = 0` or `¬ B ∣ d`. -/
@[expose] def treeLeafLUTResidues (B d q : ℕ) (leaf : List ℕ) : List ℕ :=
  (List.range d).map fun i =>
    if 0 < B && d % B = 0 then leaf.getD (i / (d / B)) 0 % q else 0

/-- Native `B`-way LWE-to-RLWE packing realizing `TFHE.treePackLWEs` by mapping
`privFuncKeySwitchResidues` over `pfks.zip cts` and summing coordinatewise modulo `q`. -/
@[expose] def treePackLWEsResidues (d q b_pf ℓ_pf : ℕ)
    (pfks : List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (cts : List (List ℕ × ℕ)) : List ℕ × List ℕ :=
  let packed := (pfks.zip cts).map fun (ksk, ct) =>
    privFuncKeySwitchResidues d q b_pf ℓ_pf ksk ct
  ((List.range d).map fun c => (packed.map fun p => p.1.getD c 0).sum % q,
   (List.range d).map fun c => (packed.map fun p => p.2.getD c 0).sum % q)

/-- Native encrypted-accumulator blind-rotation selector realizing `TFHE.treeSelectLWE`, deriving
the output LWE dimension `n := ct_sel.1.length`. -/
@[expose] def treeSelectLWEResidues (d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (pfks : List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (cts : List (List ℕ × ℕ)) (ct_sel : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_pack := treePackLWEsResidues d q b_pf ℓ_pf pfks cts
  let ct_ms := lweModSwitchResidues q (2 * d) ct_sel
  let acc := blindRotateAccResidues d q b_g ℓ_br bk ct_ms.1 ct_ms.2 ct_pack
  lweKeySwitchResidues d ct_sel.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-- Bottom-up native `Tree-PBS` evaluator returning `(ct, pbsCalls)`, deriving `n := bk.length`
and `B := pfks.length`. When `digits = []`, returns `((List.replicate n 0, table.getD 0 0 % q), 0)`.
When `digits ≠ []`, fails closed to `(([], 0), 0)` if `B = 0 || d = 0 || q = 0`, evaluates the leaf
layer via `pbsResidues` on blocks of size `B`, folds the upper selector digits via
`treeSelectLWEResidues`, and trims each layer ciphertext to `(ct.1.take n, ct.2 % q)` so the fold
state remains polynomially bounded across all inputs. -/
@[expose] def treePBSWithCountResidues (d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (pfks : List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (digits : List (List ℕ × ℕ)) (table : List ℕ) : (List ℕ × ℕ) × ℕ :=
  let n := bk.length
  match digits.reverse with
  | [] => ((List.replicate n 0, table.getD 0 0 % q), 0)
  | lastDig :: upperDigs =>
      let B := pfks.length
      if B = 0 || d = 0 || q = 0 then (([], 0), 0)
      else
        let nLeaf := table.length / B
        let leafLayer := ((List.replicate nLeaf B).splitLengths table).map fun block =>
          let lut := treeLeafLUTResidues B d q block
          let ct := pbsResidues d q b_g b_ks ℓ_br ℓ_ks bk ksk lut lastDig
          (ct.1.take n, ct.2 % q)
        let final := upperDigs.foldl
          (fun (cur, cnt) dig =>
            let nBlocks := cur.length / B
            let next := ((List.replicate nBlocks B).splitLengths cur).map fun block =>
              let ct := treeSelectLWEResidues d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf
                bk ksk pfks block dig
              (ct.1.take n, ct.2 % q)
            (next, cnt + nBlocks))
          (leafLayer, nLeaf)
        (final.1.headD ([], 0), final.2)

/-- Ciphertext-only projection of `treePBSWithCountResidues`, realizing `TFHE.treePBS`. -/
@[expose] def treePBSResidues (d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (pfks : List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (digits : List (List ℕ × ℕ)) (table : List ℕ) : List ℕ × ℕ :=
  (treePBSWithCountResidues d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf bk ksk pfks digits table).1

/-! ### 2. Exact Semantic Equivalences -/

private theorem treeTableResiduesGo_eq {B q kTot : ℕ} (table : (Fin kTot → Fin B) → ZMod q) :
    ∀ (depth rem : ℕ) (hsum : depth + rem = kTot) (pref : Vector (Fin B) depth),
      treeTableResiduesGo table depth rem hsum pref =
        treeTableResidues fun rest : Fin rem → Fin B =>
          table fun i =>
            if h : i.val < depth then pref[i.val]'h
            else rest ⟨i.val - depth, by omega⟩
  | depth, 0, hsum, _ => by
      simp only [treeTableResiduesGo, treeTableResidues]
      exact congrArg (fun f => [(table f).val])
        (funext fun i => by simp [show i.val < depth by omega])
  | depth, rem + 1, hsum, pref => by
      simp only [treeTableResiduesGo, treeTableResidues]
      refine congrArg (fun g => (List.ofFn g).flatten) (funext fun j => ?_)
      rw [treeTableResiduesGo_eq table (depth + 1) rem (by omega) (pref.push j)]
      refine congrArg treeTableResidues (funext fun rest => congrArg table (funext fun i => ?_))
      by_cases hlt : i.val < depth
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · by_cases heq : i.val = depth
        · subst heq
          simp
        · rw [dite_eq_right (by omega), dite_eq_right hlt,
            show (⟨i.val - depth, by omega⟩ : Fin (rem + 1)) =
              (⟨i.val - (depth + 1), by omega⟩ : Fin rem).succ from Fin.ext (by
                rw [Fin.val_succ]
                dsimp only
                omega), Fin.cons_succ]

/-- Compiled code replaces `treeTableResidues` with `treeTableResiduesImpl`, eliminating
exponential `Fin.cons` closure stacking across table dimensions. -/
@[csimp] theorem treeTableResidues_eq_treeTableResiduesImpl :
    @treeTableResidues = @treeTableResiduesImpl := by
  funext B q k table
  simp only [treeTableResiduesImpl, treeTableResiduesGo_eq, Nat.not_lt_zero, ↓reduceDIte,
    Nat.sub_zero, Fin.eta]

private theorem length_treeTableResidues {B q : ℕ} :
    ∀ {k : ℕ} (t : (Fin k → Fin B) → ZMod q), (treeTableResidues t).length = B ^ k
  | 0, _ => rfl
  | _ + 1, _ => by simp [treeTableResidues, List.length_flatten, List.map_ofFn,
      Function.comp_def, length_treeTableResidues, pow_succ']

/-- `treeLeafLUTResidues` agrees with `polyResidues (testPoly (treeLeafLUT B d hBd leaf)).coeffs`
under `[NeZero d]` and `hBd : B ∣ d` for every `q : ℕ` (including `q = 0`). -/
theorem treeLeafLUTResidues_eq {B d q : ℕ} [NeZero d] (hBd : B ∣ d) (leaf : Fin B → ZMod q) :
    treeLeafLUTResidues B d q (List.ofFn fun j => (leaf j).val) =
      polyResidues (testPoly (treeLeafLUT B d hBd leaf)).coeffs := by
  have hB : 0 < B := Nat.pos_of_dvd_of_pos hBd (NeZero.pos d)
  have hw : 0 < d / B := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hBd) hB
  apply List.ext_getElem (by simp [treeLeafLUTResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [treeLeafLUTResidues] using hi
  have hdiv : i / (d / B) < B :=
    (Nat.div_lt_iff_lt_mul hw).mpr ((Nat.mul_div_cancel' hBd).symm ▸ hid)
  have hcast : (i : ZMod (2 * d)).val = i := by
    let : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i < 2 * d)]
  have hmod : (leaf ⟨i / (d / B), hdiv⟩).val % q = (leaf ⟨i / (d / B), hdiv⟩).val := by
    cases q with
    | zero => exact Nat.mod_zero _
    | succ _ => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  simp only [treeLeafLUTResidues, List.getElem_map, List.getElem_range, hB,
    decide_true, Nat.mod_eq_zero_of_dvd hBd, Bool.and_self, ↓reduceIte, polyResidues,
    List.getElem_ofFn, coeffs_testPoly, treeLeafLUT, hcast, hid, ↓reduceDIte,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hdiv, Option.getD_some, hmod]

private theorem treePackLWEs_eq_coords {n d q ℓ_pf B : ℕ} (b_pf : ℕ)
    (pfks : TreePFKSKey n d q ℓ_pf B) (cts : Fin B → LWECiphertext n q) :
    (treePackLWEs b_pf pfks cts).mask =
        (∑ j : Fin B, (privFuncKeySwitch b_pf (pfks.keys j) (cts j)).mask) ∧
      (treePackLWEs b_pf pfks cts).body =
        (∑ j : Fin B, (privFuncKeySwitch b_pf (pfks.keys j) (cts j)).body) := by
  have hfold (m : ℕ) (hm : m ≤ B) :
      let acc := Fin.foldl m (fun acc (j : Fin m) =>
        materializeCiphertext (acc + materializeCiphertext
          (privFuncKeySwitch b_pf (pfks.keys ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
            (cts ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)))) ⟨0, 0⟩
      acc.mask = (∑ j : Fin m, (privFuncKeySwitch b_pf (pfks.keys ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
          (cts ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)).mask) ∧
      acc.body = (∑ j : Fin m, (privFuncKeySwitch b_pf (pfks.keys ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
          (cts ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)).body) := by
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have h := ih (Nat.le_of_succ_le hm)
      rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        materializeCiphertext_eq, materializeCiphertext_eq]
      exact ⟨congrArg (· + _) h.1, congrArg (· + _) h.2⟩
  simpa [treePackLWEs] using hfold B le_rfl

private theorem treePackLWEs_eq_zero_of {n d q ℓ_pf B : ℕ} (b_pf : ℕ)
    (hskip : d = 0 ∨ ℓ_pf = 0 ∨ b_pf = 0)
    (pfks : TreePFKSKey n d q ℓ_pf B) (cts : Fin B → LWECiphertext n q) :
    treePackLWEs b_pf pfks cts = ⟨0, 0⟩ := by
  have ⟨hM, hBd⟩ := treePackLWEs_eq_coords b_pf pfks cts
  exact Ciphertext.ext (by simp [hM, privFuncKeySwitch_eq_zero hskip])
    (by simp [hBd, privFuncKeySwitch_eq_zero hskip])

private theorem treePackLWEsResidues_eq_q0 {d b_pf : ℕ}
    (pfks : TreePFKSKey 0 d 0 1 1) (cts : Fin 1 → LWECiphertext 0 0) :
    treePackLWEsResidues d 0 b_pf 1 (treePFKSKeyResidues pfks)
        (List.ofFn fun j => lweCtResidues (cts j)) =
      ctResidues (treePackLWEs b_pf pfks cts) := by
  have hm (v : ℕ) : v % 2 ^ min v.size b_pf = v % 2 ^ b_pf := by
    by_cases h : v.size ≤ b_pf
    · rw [Nat.min_eq_left h, Nat.mod_eq_of_lt (Nat.size_le.mp le_rfl),
        Nat.mod_eq_of_lt (Nat.size_le.mp h)]
    · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
  apply Prod.ext <;>
    exact List.ext_getElem
      (by simp [treePackLWEsResidues, ctResidues, polyResidues]) fun c hc _ => by
        have hcd : c < d := by simpa [treePackLWEsResidues, subResidues] using hc
        simp [treePackLWEsResidues, privFuncKeySwitchResidues, treePFKSKeyResidues,
          privFuncKSKResidues, kskResidues, treePackLWEs, privFuncKeySwitch, lweCtResidues,
          ctResidues, polyResidues, subResidues, Radix.digit_eq_div_pow_mod, hm,
          materializeCiphertext_eq, Fin.foldl_succ_last, Fin.foldl_zero, hcd]

/-- `treePackLWEsResidues` agrees with `TFHE.treePackLWEs` on canonical residue representations
whenever `d ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → (n ≠ 0 ∨ 1 < B ∨ 1 < ℓ_pf) → 0 < q`. -/
theorem treePackLWEsResidues_eq {n d q ℓ_pf B : ℕ} (b_pf : ℕ)
    (hq : d ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → (n ≠ 0 ∨ 1 < B ∨ 1 < ℓ_pf) → 0 < q)
    (pfks : TreePFKSKey n d q ℓ_pf B) (cts : Fin B → LWECiphertext n q) :
    treePackLWEsResidues d q b_pf ℓ_pf (treePFKSKeyResidues pfks)
        (List.ofFn fun j => lweCtResidues (cts j)) =
      ctResidues (treePackLWEs b_pf pfks cts) := by
  by_cases hskip : d = 0 ∨ ℓ_pf = 0 ∨ b_pf = 0
  · rw [treePackLWEs_eq_zero_of b_pf hskip pfks cts]
    have hpack : ((treePFKSKeyResidues pfks).zip (List.ofFn fun j => lweCtResidues (cts j))).map
        (fun (ksk, ct) => privFuncKeySwitchResidues d q b_pf ℓ_pf ksk ct) =
        List.replicate B (List.replicate d 0, List.replicate d 0) := by
      rw [treePFKSKeyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      have hjB : j < B := by simpa using hj
      have hterm : privFuncKeySwitchResidues d q b_pf ℓ_pf
          (privFuncKSKResidues (pfks.keys ⟨j, hjB⟩)) (lweCtResidues (cts ⟨j, hjB⟩)) =
          (List.replicate d 0, List.replicate d 0) := by
        rw [privFuncKeySwitchResidues_eq b_pf
            (fun hd' hℓ' hb' => False.elim (hskip.elim hd' (·.elim hℓ' hb'))),
          privFuncKeySwitch_eq_zero hskip]
        simp [ctResidues, polyResidues, List.ofFn_const]
      simpa [List.getElem_ofFn, List.getElem_replicate] using hterm
    have hrep : ∀ c, (List.replicate d 0)[c]?.getD 0 = 0 := fun c => by
      rw [List.getElem?_replicate]
      split_ifs <;> rfl
    simp [treePackLWEsResidues, hpack, ctResidues, polyResidues, List.ofFn_const, hrep]
  · push Not at hskip
    obtain ⟨hd, hℓ, hb⟩ := hskip
    have hB : 0 < B := Nat.pos_of_dvd_of_pos pfks.dvd (Nat.pos_of_ne_zero hd)
    by_cases hq0 : q = 0
    · have hn0 : n = 0 := Decidable.byContradiction fun h => (hq hd hℓ hb (Or.inl h)).ne' hq0
      have hB1 : B = 1 := le_antisymm
        (not_lt.mp fun h => (hq hd hℓ hb (Or.inr (Or.inl h))).ne' hq0) hB
      have hℓ1 : ℓ_pf = 1 := le_antisymm
        (not_lt.mp fun h => (hq hd hℓ hb (Or.inr (Or.inr h))).ne' hq0) (Nat.pos_of_ne_zero hℓ)
      subst hn0 hB1 hℓ1 hq0
      exact treePackLWEsResidues_eq_q0 pfks cts
    · have : NeZero q := ⟨hq0⟩
      have ⟨hM, hBd⟩ := treePackLWEs_eq_coords b_pf pfks cts
      have hpack : ((treePFKSKeyResidues pfks).zip (List.ofFn fun j => lweCtResidues (cts j))).map
          (fun (ksk, ct) => privFuncKeySwitchResidues d q b_pf ℓ_pf ksk ct) =
          List.ofFn fun j : Fin B => ctResidues (privFuncKeySwitch b_pf (pfks.keys j) (cts j)) := by
        rw [treePFKSKeyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
        simp [Function.comp_def, privFuncKeySwitchResidues_eq b_pf (fun _ _ _ => NeZero.pos q)]
      have hcoord (isMask : Bool) :
          ((List.range d).map fun c =>
            ((List.ofFn fun j : Fin B =>
                ctResidues (privFuncKeySwitch b_pf (pfks.keys j) (cts j))).map
              fun p => (if isMask then p.1 else p.2).getD c 0).sum % q) =
          polyResidues (∑ j : Fin B,
            if isMask then (privFuncKeySwitch b_pf (pfks.keys j) (cts j)).mask
            else (privFuncKeySwitch b_pf (pfks.keys j) (cts j)).body).coeffs := by
        apply List.ext_getElem (by simp [polyResidues]) fun c hc _ => ?_
        have hcd : c < d := by simpa using hc
        simp only [List.getElem_map, List.getElem_range, List.map_ofFn, List.sum_ofFn,
          Function.comp_def, polyResidues, List.getElem_ofFn, Negacyclic.coeffs_sum,
          Finset.sum_apply]
        rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_sum]
        refine congrArg (ZMod.val (n := q)) (Finset.sum_congr rfl fun j _ => ?_)
        cases isMask <;> simp [ctResidues, polyResidues, List.getD_eq_getElem?_getD, hcd]
      rw [treePackLWEsResidues, hpack]
      exact Prod.ext (by simpa [ctResidues, hM] using hcoord true)
        (by simpa [ctResidues, hBd] using hcoord false)

private theorem blindRotateAcc_zero {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) :
    blindRotateAcc b_g bk a b ⟨0, 0⟩ = ⟨0, 0⟩ := by
  have hfold : ∀ (m : ℕ) (bk' : Fin m → RGSWCiphertext d q ℓ) (a' : Fin m → ZMod (2 * d)),
      Fin.foldl m (fun acc i => rgswCMux b_g ℓ (bk' i) acc
        (acc.mulConst (Negacyclic.negacyclicMonomial (a' i).val))) ⟨0, 0⟩ = ⟨0, 0⟩ := by
    intro m
    induction m with
    | zero => exact fun _ _ => rfl
    | succ m ih =>
        intro bk' a'
        rw [Fin.foldl_succ_last, ih]
        ext i <;> simp [Ciphertext.mulConst, rgswCMux_eq, rgswExternalProduct_eq]
  rw [blindRotateAcc_eq]
  have hinit : (⟨0, 0⟩ : Ciphertext d q).mulConst (Negacyclic.negacyclicMonomial (2 * d - b.val)) =
      ⟨0, 0⟩ := by simp [Ciphertext.mulConst]
  rw [hinit]
  exact hfold n bk a

/-- `treeSelectLWEResidues` agrees with `TFHE.treeSelectLWE` on canonical residue representations
whenever `[NeZero d]` and `ℓ_pf ≠ 0 → b_pf ≠ 0 → 0 < q`. -/
theorem treeSelectLWEResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (hq : ℓ_pf ≠ 0 → b_pf ≠ 0 → 0 < q)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) (cts : Fin B → LWECiphertext n q)
    (ct_sel : LWECiphertext n q) :
    treeSelectLWEResidues d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf
        (bkResidues bk) (lweKSKResidues ksk) (treePFKSKeyResidues pfks)
        (List.ofFn fun j => lweCtResidues (cts j)) (lweCtResidues ct_sel) =
      lweCtResidues (treeSelectLWE b_g b_ks b_pf bk ksk pfks cts ct_sel) := by
  by_cases hskip : ℓ_pf = 0 ∨ b_pf = 0
  · have hpack0 : treePackLWEs b_pf pfks cts = ⟨0, 0⟩ :=
      treePackLWEs_eq_zero_of b_pf (Or.inr hskip) pfks cts
    have hse0 : sampleExtract (⟨0, 0⟩ : Ciphertext d q) = ⟨0, 0⟩ := by
      ext i <;> simp [sampleExtract_mask, sampleExtract_body]
    have hsel0 : treeSelectLWE b_g b_ks b_pf bk ksk pfks cts ct_sel = ⟨0, 0⟩ := by
      rw [treeSelectLWE]
      dsimp only
      rw [materializeCiphertext_eq, hpack0, blindRotateAcc_zero, materializeLWECt_eq, hse0]
      ext i <;> simp [lweKeySwitch_mask, lweKeySwitch_body, Radix.digit_eq_div_pow_mod]
    rw [hsel0]
    by_cases hq0 : q = 0
    · subst hq0
      rw [treeSelectLWEResidues]
      have hrep : ∀ j, (List.replicate d 0)[j]?.getD 0 = 0 := fun j => by
        rw [List.getElem?_replicate]
        split_ifs <;> rfl
      simp [blindRotateAccResidues, blindRotateAccWithResidues, sampleExtractResidues,
        sampleExtractAtResidues, lweKeySwitchResidues, lweCtResidues, polyResidues, Nat.mod_zero,
        hrep, List.ofFn_const, Function.comp_def, List.map_const', List.sum_replicate]
    · have : NeZero q := ⟨hq0⟩
      rw [treeSelectLWEResidues]
      dsimp only
      rw [treePackLWEsResidues_eq b_pf (fun _ _ _ _ => NeZero.pos q), hpack0,
        show (lweCtResidues ct_sel).1.length = n by simp [lweCtResidues, polyResidues],
        lweModSwitchResidues_eq, lweCtResidues, blindRotateAccResidues_eq, blindRotateAcc_zero,
        sampleExtractResidues_eq, lweKeySwitchResidues_eq, hse0]
      simp [lweCtResidues, polyResidues, lweKeySwitch_mask, lweKeySwitch_body,
        Radix.digit_eq_div_pow_mod]
  · push Not at hskip
    obtain ⟨hℓ, hb⟩ := hskip
    have : NeZero q := ⟨(hq hℓ hb).ne'⟩
    rw [treeSelectLWEResidues]
    dsimp only
    rw [treePackLWEsResidues_eq b_pf (fun _ _ _ _ => NeZero.pos q),
      show (lweCtResidues ct_sel).1.length = n by simp [lweCtResidues, polyResidues],
      lweModSwitchResidues_eq, lweCtResidues, blindRotateAccResidues_eq,
      sampleExtractResidues_eq, lweKeySwitchResidues_eq, treeSelectLWE,
      materializeCiphertext_eq, materializeLWECt_eq]

private theorem trim_lweCtResidues {n q : ℕ} [NeZero q] (ct : LWECiphertext n q) :
    ((lweCtResidues ct).1.take n, (lweCtResidues ct).2 % q) = lweCtResidues ct :=
  Prod.ext (List.take_of_length_le (by simp [lweCtResidues, polyResidues]))
    (Nat.mod_eq_of_lt (ZMod.val_lt _))

private abbrev treeLayerMap {β : Type*} (n q B : ℕ) (l : List β)
    (f : List β → List ℕ × ℕ) : List (List ℕ × ℕ) :=
  ((List.replicate (l.length / B) B).splitLengths l).map fun blk =>
    let ct := f blk
    (ct.1.take n, ct.2 % q)

private abbrev treeStepFn {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} (b_g b_ks b_pf : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) (st : List (List ℕ × ℕ) × ℕ) (dig : List ℕ × ℕ) :=
  (treeLayerMap n q B st.1 (treeSelectLWEResidues d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf
    (bkResidues bk) (lweKSKResidues ksk) (treePFKSKeyResidues pfks) · dig),
    st.2 + st.1.length / B)

private abbrev treeLeafFn {n d q ℓ_br ℓ_ks : ℕ} (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (B : ℕ) (digL : List ℕ × ℕ) (l : List ℕ) :=
  (treeLayerMap n q B l fun blk => pbsResidues d q b_g b_ks ℓ_br ℓ_ks
    (bkResidues bk) (lweKSKResidues ksk) (treeLeafLUTResidues B d q blk) digL, l.length / B)

private abbrev treePBSEncSt := encProd (encList encLWECtResidues) encNat

private theorem treeLayerMap_append {β : Type*} {n q B : ℕ} (hB : 0 < B) :
    ∀ {r : ℕ} (l₁ l₂ : List β), l₁.length = r * B → (f : List β → List ℕ × ℕ) →
      treeLayerMap n q B (l₁ ++ l₂) f = treeLayerMap n q B l₁ f ++ treeLayerMap n q B l₂ f
  | 0, l₁, _, hl₁, _ => by simp_all [treeLayerMap]
  | r + 1, l₁, l₂, hl₁, f => by
      have hle : B ≤ l₁.length := hl₁ ▸ Nat.succ_mul r B ▸ Nat.le_add_left B (r * B)
      have hd := treeLayerMap_append hB (r := r) (l₁.drop B) l₂
        (by rw [List.length_drop, hl₁, Nat.succ_mul, Nat.add_sub_cancel]) f (n := n) (q := q)
      simpa [treeLayerMap, List.length_append, hl₁, Nat.succ_mul, Nat.add_right_comm _ B,
        Nat.add_div_right _ hB, List.replicate_succ, List.splitLengths_cons,
        List.take_append_of_le_length hle, List.drop_append_of_le_length hle, List.length_drop]
        using congrArg ((let ct := f (l₁.take B)
                         (ct.1.take n, ct.2 % q)) :: ·) hd

private theorem treePBSFold_eq {n d q ℓ_br ℓ_ks ℓ_pf B : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks b_pf : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) :
    ∀ (k : ℕ) (digits : Fin (k + 1) → LWECiphertext n q) (table : (Fin (k + 1) → Fin B) → ZMod q),
      (List.ofFn fun i : Fin k => lweCtResidues (digits i.castSucc)).reverse.foldl
        (treeStepFn b_g b_ks b_pf bk ksk pfks)
        (treeLeafFn b_g b_ks bk ksk B (lweCtResidues (digits (Fin.last k)))
          (treeTableResidues table)) =
        ([lweCtResidues (treePBS b_g b_ks b_pf bk ksk pfks digits table)],
          ∑ i : Fin (k + 1), B ^ i.val) := by
  have hB : 0 < B := Nat.pos_of_dvd_of_pos pfks.dvd (NeZero.pos d)
  let step := treeStepFn b_g b_ks b_pf bk ksk pfks
  have hstep_app : ∀ (ds l₁ l₂ : List (List ℕ × ℕ)) (c₁ c₂ : ℕ), l₁.length = B ^ ds.length →
      ds.foldl step (l₁ ++ l₂, c₁ + c₂) = ((ds.foldl step (l₁, c₁)).1 ++ (ds.foldl step (l₂, c₂)).1,
        (ds.foldl step (l₁, c₁)).2 + (ds.foldl step (l₂, c₂)).2) := fun ds => by
    induction ds with
    | nil => exact fun _ _ _ _ _ => rfl
    | cons _ rest ih =>
        intro l₁ l₂ c₁ c₂ hl₁
        have hlen := hl₁.trans (pow_succ B rest.length)
        simp only [List.foldl_cons, step, treeStepFn, treeLayerMap_append hB l₁ l₂ hlen,
          List.length_append, hlen, Nat.mul_comm _ B, Nat.mul_add_div hB, Nat.mul_div_right _ hB]
        exact Nat.add_add_add_comm c₁ c₂ _ _ ▸
          ih _ _ _ _ (by simp [treeLayerMap, hlen, Nat.mul_div_cancel _ hB])
  have hflat : ∀ (ds : List (List ℕ × ℕ)) (digL : List ℕ × ℕ) (ls : List (Fin B))
      (t : Fin B → List ℕ) (g : Fin B → List ℕ × ℕ) (s : ℕ), (∀ j ∈ ls, (t j).length =
        B ^ ds.length * B ∧ ds.foldl step (treeLeafFn b_g b_ks bk ksk B digL (t j)) = ([g j], s)) →
      ds.foldl step (treeLeafFn b_g b_ks bk ksk B digL (ls.map t).flatten) =
        (ls.map g, ls.length * s) := fun ds digL ls t g s => by
    induction ls with
    | nil =>
        exact fun _ => by induction ds <;> simp_all [treeLeafFn, step, treeStepFn, treeLayerMap]
    | cons hd tl ih =>
        intro h
        obtain ⟨hhd, h2⟩ := h hd (by simp)
        simp only [treeLeafFn, hhd, Nat.mul_div_cancel _ hB] at h2
        simp only [List.map_cons, List.flatten_cons, List.length_cons, Nat.succ_mul, treeLeafFn,
          treeLayerMap_append hB _ _ hhd, List.length_append, hhd, Nat.mul_comm _ B,
          Nat.mul_add_div hB]
        rw [hstep_app ds _ _ _ _ (by simp [treeLayerMap, hhd, Nat.mul_div_cancel _ hB]),
          h2, ih fun a ha => h a (by simp [ha]), Nat.add_comm s]
        rfl
  intro k
  induction k with
  | zero =>
      intro digits table
      have htab : treeTableResidues table = List.ofFn fun j : Fin B => (table ![j]).val := by
        simp only [treeTableResidues, List.ofFn_eq_map, show ∀ j : Fin B, (Fin.cons j Fin.elim0 :
          Fin 1 → Fin B) = ![j] from fun _ => funext (Fin.cases rfl (·.elim0))]
        induction List.finRange B <;> simp [*]
      simp [treeLeafFn, treeLayerMap, htab, Nat.div_self hB, List.splitLengths_cons,
        List.take_of_length_le (Nat.le_of_eq List.length_ofFn), treeLeafLUTResidues_eq pfks.dvd,
        pbsResidues_eq, trim_lweCtResidues, treePBS, materializeLWECt_eq]
  | succ k ih =>
      intro digits table
      simp only [List.ofFn_succ, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Fin.castSucc_zero]
      rw [show treeTableResidues table = ((List.finRange B).map fun j => treeTableResidues fun r =>
            table (Fin.cons j r)).flatten from congrArg _ List.ofFn_eq_map,
        hflat _ _ _ _ _ (∑ i : Fin (k + 1), B ^ i.val) fun _ _ =>
          ⟨by simp [length_treeTableResidues, pow_succ], by
            simpa only [Fin.succ_last, Fin.castSucc_succ] using ih (fun i => digits i.succ) _⟩,
        ← List.ofFn_eq_map, List.length_finRange]
      simp only [treeStepFn, treeLayerMap, List.length_ofFn, Nat.div_self hB,
        List.replicate_one, List.splitLengths_cons, List.splitLengths_nil, List.map_cons,
        List.take_of_length_le (Nat.le_of_eq List.length_ofFn), List.map_nil, trim_lweCtResidues,
        treeSelectLWEResidues_eq b_g b_ks b_pf (fun _ _ => NeZero.pos q), treePBS]
      exact Prod.ext rfl (by
        simp [Fin.sum_univ_succ (n := k + 1), Finset.mul_sum, pow_succ', Nat.add_comm])

/-- `treePBSWithCountResidues` agrees with `TFHE.treePBSWithCount` on canonical residue
representations whenever `[NeZero d]` and `k ≠ 0 → 0 < q` (holding unconditionally at `k = 0`,
including `q = 0`). -/
theorem treePBSWithCountResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (hq : k ≠ 0 → 0 < q)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) (digits : Fin k → LWECiphertext n q)
    (table : (Fin k → Fin B) → ZMod q) :
    treePBSWithCountResidues d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf
        (bkResidues bk) (lweKSKResidues ksk) (treePFKSKeyResidues pfks)
        (List.ofFn fun i => lweCtResidues (digits i)) (treeTableResidues table) =
      let res := treePBSWithCount b_g b_ks b_pf bk ksk pfks digits table
      (lweCtResidues res.1, res.2) := by
  have hlenBK : (bkResidues bk).length = n := by simp [bkResidues]
  cases k with
  | zero =>
      simp [treePBSWithCountResidues, hlenBK, treePBSWithCount, treeTableResidues, lweCtResidues,
        polyResidues, List.ofFn_const, show ∀ (m : ℕ) (x : ZMod m), x.val % m = x.val from
          fun | 0, _ => Nat.mod_zero _ | _ + 1, _ => Nat.mod_eq_of_lt (ZMod.val_lt _)]
  | succ k' =>
      have : NeZero q := ⟨(hq (Nat.succ_ne_zero k')).ne'⟩
      have hB : 0 < B := Nat.pos_of_dvd_of_pos pfks.dvd (NeZero.pos d)
      have hlenP : (treePFKSKeyResidues pfks).length = B := by simp [treePFKSKeyResidues]
      rw [treePBSWithCountResidues, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      simp only [hlenBK, hlenP, hB.ne', NeZero.ne d, NeZero.ne q, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, treePBSFold_eq b_g b_ks b_pf bk ksk pfks k' digits table,
        treePBSWithCount_fst, treePBSWithCount_snd, List.headD_cons]

/-- `treePBSResidues` agrees with `TFHE.treePBS` on canonical residue representations whenever
`[NeZero d]` and `k ≠ 0 → 0 < q`. -/
theorem treePBSResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf B k : ℕ} [NeZero d]
    (b_g b_ks b_pf : ℕ) (hq : k ≠ 0 → 0 < q)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (pfks : TreePFKSKey n d q ℓ_pf B) (digits : Fin k → LWECiphertext n q)
    (table : (Fin k → Fin B) → ZMod q) :
    treePBSResidues d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf
        (bkResidues bk) (lweKSKResidues ksk) (treePFKSKeyResidues pfks)
        (List.ofFn fun i => lweCtResidues (digits i)) (treeTableResidues table) =
      lweCtResidues (treePBS b_g b_ks b_pf bk ksk pfks digits table) := by
  rw [treePBSResidues, treePBSWithCountResidues_eq b_g b_ks b_pf hq bk ksk pfks digits table]
  dsimp only
  rw [treePBSWithCount_fst]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `treeLeafLUTResidues` is computable in uniform polynomial time with unary `d` and binary `B`,
`q`, and `leaf`. -/
@[fun_prop]
theorem computableInPolyTime_treeLeafLUTResidues {α : Type} {enc : α ↪ List Bool}
    {B d q : α → ℕ} {leaf : α → List ℕ}
    (hB : ComputableInPolyTime B enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hleaf : ComputableInPolyTime leaf enc (encList encNat)) :
    ComputableInPolyTime (fun x => treeLeafLUTResidues (B x) (d x) (q x) (leaf x))
      enc (encList encNat) := by
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hsnd := ComputableInPolyTime.snd enc encUnary
  have hdbin : ComputableInPolyTime d enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hd
  have hidx : ComputableInPolyTime (fun p : α × ℕ => p.2 / (d p.1 / B p.1))
      (encProd enc encUnary) encNat :=
    ComputableInPolyTime.binary_div' (ComputableInPolyTime.unary_to_binary.comp hsnd)
      (ComputableInPolyTime.binary_div' (hdbin.comp hfst) (hB.comp hfst))
  have hval : ComputableInPolyTime (fun p : α × ℕ => (leaf p.1).getD (p.2 / (d p.1 / B p.1)) 0)
      (encProd enc encUnary) encNat :=
    ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0 (hleaf.comp hfst) hidx
  have hcond : ComputableInPolyTime (fun p : α × ℕ => 0 < B p.1 && d p.1 % B p.1 = 0)
      (encProd enc encUnary) encBool := by realize_ppt
  have hbody : ComputableInPolyTime
      (fun p : α × ℕ =>
        if 0 < B p.1 && d p.1 % B p.1 = 0 then
          (leaf p.1).getD (p.2 / (d p.1 / B p.1)) 0 % q p.1
        else 0)
      (encProd enc encUnary) encNat :=
    (ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.binary_mod' hval (hq.comp hfst))
      (ComputableInPolyTime.const 0)).of_enc_eq fun p =>
        congrArg encNat (by simp only [Function.comp_def])
  exact (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hd) hbody).of_enc_eq
    fun _ => rfl

/-- `treePackLWEsResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_pf`, `ℓ_pf`, key list, and ciphertext list. -/
@[fun_prop]
theorem computableInPolyTime_treePackLWEsResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_pf ℓ_pf : α → ℕ}
    {pfks : α → List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hpfks : ComputableInPolyTime pfks enc encTreePFKSKeyResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => treePackLWEsResidues (d x) (q x) (b_pf x) (ℓ_pf x) (pfks x) (cts x))
      enc encCtResidues := by
  unfold treePackLWEsResidues
  realize_ppt

/-- `treeSelectLWEResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `b_pf`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, ciphertext list, and selector ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_treeSelectLWEResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {pfks : α → List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × ℕ)} {ct_sel : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hpfks : ComputableInPolyTime pfks enc encTreePFKSKeyResidues)
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues))
    (hct_sel : ComputableInPolyTime ct_sel enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => treeSelectLWEResidues (d x) (q x) (b_g x) (b_ks x) (b_pf x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (bk x) (ksk x) (pfks x) (cts x) (ct_sel x))
      enc encLWECtResidues := by
  unfold treeSelectLWEResidues
  realize_ppt

private theorem treeLayerMap_inv_of {β : Type*} (B d q n maxL cnt : ℕ)
    (pre : List (List ℕ × ℕ)) (l : List β) (f : List β → List ℕ × ℕ) (hl : l.length ≤ maxL)
    (hcnt : cnt + maxL ≤ (pre.length + 1) * maxL)
    (hf : 0 < q → ∀ blk, ∀ v ∈ (f blk).1, v < q) :
    let st := if B = 0 || d = 0 || q = 0 then ([], 0)
      else (treeLayerMap n q B l f, cnt + l.length / B)
    st.1.length ≤ maxL ∧
      (∀ c ∈ st.1, c.1.length ≤ n ∧ (∀ v ∈ c.1, v < q) ∧ c.2 < q) ∧
      st.2 ≤ (pre.length + 1) * maxL := by
  by_cases hc : (B = 0 || d = 0 || q = 0) = true
  · simp [hc]
  · have hpos : 0 < q := Nat.pos_of_ne_zero fun h => hc (by simp [h])
    dsimp only
    rw [ite_eq_right hc]
    refine ⟨by simpa [treeLayerMap, List.length_splitLengths] using
        (Nat.div_le_self l.length B).trans hl, fun _ hm => ?_,
      (Nat.add_le_add_left ((Nat.div_le_self l.length B).trans hl) cnt).trans hcnt⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨List.length_take_le _ _, fun v hv => hf hpos _ v (List.mem_of_mem_take hv),
      Nat.mod_lt _ hpos⟩

private theorem treePBSSt_enc_le {n q maxL maxD : ℕ} {pre : List (List ℕ × ℕ)}
    {st : List (List ℕ × ℕ) × ℕ} (hpre : pre.length ≤ maxD)
    (hinv : st.1.length ≤ maxL ∧
      (∀ c ∈ st.1, c.1.length ≤ n ∧ (∀ v ∈ c.1, v < q) ∧ c.2 < q) ∧
      st.2 ≤ (pre.length + 1) * maxL) :
    (treePBSEncSt st).length ≤ 2 * (maxL *
      (2 * (2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length) + 1)) +
      1 + (encNat ((maxD + 1) * maxL)).length := by
  have hl := length_encList_le_mul encLWECtResidues hinv.1 fun c hc => by
    obtain ⟨hmL, hm, hb⟩ := hinv.2.1 c hc
    have h1 := length_encList_le_mul encNat hmL fun _ hv => length_encNat_mono (hm _ hv).le
    rw [encLWECtResidues, length_encProd]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1)
      (length_encNat_mono hb.le)
  have hc := length_encNat_mono
    (hinv.2.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hpre 1)))
  enc_len

private abbrev treePBSEncPar :=
  encProd (encProd encUnary (encProd encNat encNat))
    (encProd (encProd (encProd encNat encNat) (encProd encNat encNat))
      (encProd (encProd encNat encBKResidues)
        (encProd encLWEKSKResidues encTreePFKSKeyResidues)))

private abbrev treePBSParTy :=
  (ℕ × (ℕ × ℕ)) ×
    (((ℕ × ℕ) × (ℕ × ℕ)) ×
      ((ℕ × List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) ×
        (List (List (List ℕ × ℕ)) ×
          List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))))

private abbrev treePBSStep (p : treePBSParTy) (st : List (List ℕ × ℕ) × ℕ) (dig : List ℕ × ℕ) :
    List (List ℕ × ℕ) × ℕ :=
  let B := p.2.2.2.2.length
  let n := p.2.2.1.2.length
  if B = 0 || p.1.1 = 0 || p.1.2.1 = 0 then ([], 0)
  else (treeLayerMap n p.1.2.1 B st.1 (treeSelectLWEResidues p.1.1 p.1.2.1 p.1.2.2
    p.2.1.1.1 p.2.1.1.2 p.2.1.2.1 p.2.1.2.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2 · dig),
    st.2 + st.1.length / B)

private abbrev treePBSInit (d q b_g b_ks ℓ_br ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (pfks : List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (digits : List (List ℕ × ℕ)) (table : List ℕ) : List (List ℕ × ℕ) × ℕ :=
  if pfks.length = 0 || d = 0 || q = 0 then ([], 0)
  else (treeLayerMap bk.length q pfks.length table fun blk =>
    pbsResidues d q b_g b_ks ℓ_br ℓ_ks bk ksk
      (treeLeafLUTResidues pfks.length d q blk) (digits.reverse.headD ([], 0)),
    table.length / pfks.length)

/-- `treePBSWithCountResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b_g`, `b_ks`, `b_pf`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, selector digits, and table. -/
@[fun_prop]
theorem computableInPolyTime_treePBSWithCountResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {pfks : α → List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {digits : α → List (List ℕ × ℕ)} {table : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hpfks : ComputableInPolyTime pfks enc encTreePFKSKeyResidues)
    (hdigits : ComputableInPolyTime digits enc (encList encLWECtResidues))
    (htable : ComputableInPolyTime table enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => treePBSWithCountResidues (d x) (q x) (b_g x) (b_ks x) (b_pf x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (bk x) (ksk x) (pfks x) (digits x) (table x))
      enc (encProd encLWECtResidues encNat) := by
  have _ : PolyBounded (fun x => (enc x).length) (fun x => (bk x).length) := by
    simpa using (by realize_ppt : ComputableInPolyTime _ enc encUnary).polyBounded_length
  have _ := hq.polyBounded_length
  have _ : PolyBounded (fun x => (enc x).length) (fun x => (table x).length) := by
    simpa using (by realize_ppt : ComputableInPolyTime _ enc encUnary).polyBounded_length
  have _ := (by realize_ppt : ComputableInPolyTime
    (fun x => ((digits x).length + 1) * (table x).length) enc encNat).polyBounded_length
  let par (x : α) := ((d x, (q x, b_g x)),
    (((b_ks x, b_pf x), (ℓ_br x, ℓ_ks x)), ((ℓ_pf x, bk x), (ksk x, pfks x))))
  let init (x : α) := treePBSInit (d x) (q x) (b_g x) (b_ks x) (ℓ_br x) (ℓ_ks x)
    (bk x) (ksk x) (pfks x) (digits x) (table x)
  have _ := (ComputableInPolyTime.foldlWith_spec
    (by realize_ppt : ComputableInPolyTime par enc treePBSEncPar)
    (by realize_ppt : ComputableInPolyTime (fun x => (digits x).reverse.tail) enc _)
    (by dsimp only [init, treePBSInit, treeLayerMap]
        realize_ppt : ComputableInPolyTime init enc treePBSEncSt)
    (by dsimp only [treePBSStep, treeLayerMap]
        realize_ppt : ComputableInPolyTime (fun x : _ => treePBSStep x.1.1 x.1.2 x.2)
          (encProd (encProd treePBSEncPar treePBSEncSt) encLWECtResidues) treePBSEncSt)
    (fun x pre st => st.1.length ≤ (table x).length ∧ (∀ c ∈ st.1, c.1.length ≤ (bk x).length ∧
      (∀ v ∈ c.1, v < q x) ∧ c.2 < q x) ∧ st.2 ≤ (pre.length + 1) * (table x).length)
    (fun x => by
      simpa only [init, treePBSInit, Nat.zero_add, List.length_nil] using treeLayerMap_inv_of
        (pfks x).length (d x) (q x) (bk x).length (table x).length 0 [] (table x) _ le_rfl (by simp)
        fun h _ _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, e⟩ => e ▸ Nat.mod_lt _ h)
    (fun x pre st dig _ hinv => treeLayerMap_inv_of (pfks x).length (d x) (q x) (bk x).length
      (table x).length st.2 (pre ++ [dig]) st.1 _ hinv.1
      (by simpa [Nat.succ_mul] using Nat.add_le_add_right hinv.2.2 (table x).length)
      fun h _ _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, e⟩ => e ▸ Nat.mod_lt _ h)
    (size := fun x => 2 * ((table x).length *
      (2 * (2 * ((bk x).length * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length) +
        1)) + 1 + (encNat (((digits x).length + 1) * (table x).length)).length)
    (by growth_poly)
    (fun _ _ _ hpre hinv => treePBSSt_enc_le (hpre.length_le.trans (by simp)) hinv)).1
  refine (by realize_ppt : ComputableInPolyTime (fun x =>
    if (digits x).reverse.isEmpty then ((List.replicate (bk x).length 0, (table x).getD 0 0 % q x),
      0)
    else if (pfks x).length = 0 || d x = 0 || q x = 0 then (([], 0), 0)
    else let r := (digits x).reverse.tail.foldl (treePBSStep (par x)) (init x)
         (r.1.headD ([], 0), r.2)) enc (encProd encLWECtResidues encNat)).of_enc_eq fun x => ?_
  refine congrArg (encProd encLWECtResidues encNat) ?_
  unfold treePBSWithCountResidues
  cases hr : (digits x).reverse with
  | nil => simp
  | cons _ _ =>
      by_cases hc : ((pfks x).length = 0 || d x = 0 || q x = 0) = true
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc]
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc, init, treePBSInit, hr,
          List.tail_cons, List.headD_cons, treeLayerMap]
        exact congrArg (fun r : List (List ℕ × ℕ) × ℕ => (r.1.headD ([], 0), r.2)) (congrArg
          (List.foldl · _ _) (funext fun _ => funext fun _ => by
            simp only [treePBSStep, par, hc, Bool.false_eq_true, ↓reduceIte]))

/-- `treePBSResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `b_pf`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, selector digits, and table. -/
@[fun_prop]
theorem computableInPolyTime_treePBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks b_pf ℓ_br ℓ_ks ℓ_pf : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {pfks : α → List (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {digits : α → List (List ℕ × ℕ)} {table : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hpfks : ComputableInPolyTime pfks enc encTreePFKSKeyResidues)
    (hdigits : ComputableInPolyTime digits enc (encList encLWECtResidues))
    (htable : ComputableInPolyTime table enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => treePBSResidues (d x) (q x) (b_g x) (b_ks x) (b_pf x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (bk x) (ksk x) (pfks x) (digits x) (table x))
      enc encLWECtResidues :=
  (ComputableInPolyTime.fst encLWECtResidues encNat).comp
    (computableInPolyTime_treePBSWithCountResidues hd hq hb_g hb_ks hb_pf hℓ_br hℓ_ks hℓ_pf
      hbk hksk hpfks hdigits htable)

/-! ### 4. Concrete Active, Boundary, and Separation Witnesses -/

private def wit17BK : Fin 1 → RGSWCiphertext 4 17 2 :=
  ![⟨![⟨Negacyclic.ofCoeffs ![1, 2, 0, 1], Negacyclic.ofCoeffs ![3, 1, 2, 0]⟩,
       ⟨Negacyclic.ofCoeffs ![2, 0, 1, 1], Negacyclic.ofCoeffs ![1, 4, 0, 2]⟩],
     ![⟨Negacyclic.ofCoeffs ![0, 1, 2, 1], Negacyclic.ofCoeffs ![2, 3, 1, 0]⟩,
       ⟨Negacyclic.ofCoeffs ![1, 1, 0, 2], Negacyclic.ofCoeffs ![0, 2, 3, 1]⟩]⟩]

private def wit17TreeKSK : LWEKeySwitchKey 4 1 17 2 :=
  ⟨fun j r => ⟨![(j.val + r.val + 1 : ZMod 17)], ((2 * j.val + 3 * r.val + 5) % 17 : ℕ)⟩⟩

private def wit17PFKS : TreePFKSKey 1 4 17 2 2 :=
  ⟨by decide, fun j =>
    { maskKeys := fun _ => ⟨fun r =>
        ⟨Negacyclic.ofCoeffs ![1, j.val, r.val, 2],
         Negacyclic.ofCoeffs ![2, 1, j.val + r.val, 3]⟩⟩
      bodyKey := ⟨fun r =>
        ⟨Negacyclic.ofCoeffs ![j.val + 1, 2, 0, 1],
         Negacyclic.ofCoeffs ![3, j.val, 1, 2]⟩⟩ }⟩

private def wit17Table : (Fin 2 → Fin 2) → ZMod 17 := fun x =>
  if x 0 = 0 ∧ x 1 = 0 then 3
  else if x 0 = 0 ∧ x 1 = 1 then 11
  else if x 0 = 1 ∧ x 1 = 0 then 5
  else 14

private def wit17DigitsVec : Vector (LWECiphertext 1 17) 2 := #v[⟨![5], 9⟩, ⟨![3], 7⟩]

-- Active non-degenerate `k = 2, B = 2, d = 4, n = 1, q = 17` witness over non-negacyclic table
-- `[3, 11, 5, 14]`, pinning exact output `(([14], 15), 3)` and agreement with `treePBSWithCount`.
private example :
    let bkR := [([([1, 2, 0, 1], [3, 1, 2, 0]), ([2, 0, 1, 1], [1, 4, 0, 2])],
      [([0, 1, 2, 1], [2, 3, 1, 0]), ([1, 1, 0, 2], [0, 2, 3, 1])])]
    let kskR := [[([1], 5), ([2], 8)], [([2], 7), ([3], 10)],
      [([3], 9), ([4], 12)], [([4], 11), ([5], 14)]]
    let pfksR := [
      ([[([1, 0, 0, 2], [2, 1, 0, 3]), ([1, 0, 1, 2], [2, 1, 1, 3])]],
       [([1, 2, 0, 1], [3, 0, 1, 2]), ([1, 2, 0, 1], [3, 0, 1, 2])]),
      ([[([1, 1, 0, 2], [2, 1, 1, 3]), ([1, 1, 1, 2], [2, 1, 2, 3])]],
       [([2, 2, 0, 1], [3, 1, 1, 2]), ([2, 2, 0, 1], [3, 1, 1, 2])])]
    wit17Table ![0, 0] ≠ -wit17Table ![1, 0] ∧
      bkResidues wit17BK = bkR ∧ lweKSKResidues wit17TreeKSK = kskR ∧
      treePFKSKeyResidues wit17PFKS = pfksR ∧
      (List.ofFn fun i => lweCtResidues (wit17DigitsVec.get i)) = [([5], 9), ([3], 7)] ∧
      treeTableResidues wit17Table = [3, 11, 5, 14] ∧
      treeTableResiduesImpl wit17Table = [3, 11, 5, 14] ∧
      treePBSWithCountResidues 4 17 2 2 2 2 2 2 bkR kskR pfksR
        [([5], 9), ([3], 7)] [3, 11, 5, 14] = (([14], 15), 3) ∧
      treePBSWithCountResidues 4 17 2 2 2 2 2 2
          (bkResidues wit17BK) (lweKSKResidues wit17TreeKSK) (treePFKSKeyResidues wit17PFKS)
          (List.ofFn fun i => lweCtResidues (wit17DigitsVec.get i)) (treeTableResidues wit17Table) =
        (let res := treePBSWithCount 2 2 2 wit17BK wit17TreeKSK wit17PFKS wit17DigitsVec.get
            wit17Table
         (lweCtResidues res.1, res.2)) := by
  intro bkR kskR pfksR
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by
      rw [← treeTableResidues_eq_treeTableResiduesImpl]
      decide,
    by decide +kernel,
    treePBSWithCountResidues_eq 2 2 2 (fun _ => by decide) wit17BK wit17TreeKSK wit17PFKS
      wit17DigitsVec.get wit17Table⟩

-- Boundary cases (`k = 0` at `q = 0`, `k = 1`, `B = 1`, `q = 1`, `treeLeafLUTResidues_eq` at
-- `q = 0`, and zero-parameter `treePackLWEsResidues_eq` / `treeSelectLWEResidues_eq` at `q = 0`).
private example :
    let zBK (n d q ℓ : ℕ) : Fin n → RGSWCiphertext d q ℓ :=
      fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zKSK (d n q ℓ : ℕ) : LWEKeySwitchKey d n q ℓ := ⟨fun _ _ => ⟨0, 0⟩⟩
    let zPFKS (n d q ℓ B : ℕ) (h : B ∣ d) : TreePFKSKey n d q ℓ B :=
      ⟨h, fun _ => ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    treePBSWithCountResidues 4 0 0 0 0 0 0 0 (bkResidues (zBK 1 4 0 0))
        (lweKSKResidues (zKSK 4 1 0 0)) (treePFKSKeyResidues (zPFKS 1 4 0 0 2 (by decide)))
        [] [7] =
      (let r := treePBSWithCount 0 0 0 (zBK 1 4 0 0) (zKSK 4 1 0 0)
         (zPFKS 1 4 0 0 2 (by decide)) (k := 0) Fin.elim0 (fun _ => 7)
       (lweCtResidues r.1, r.2)) ∧
    treePBSWithCountResidues 4 17 2 2 2 2 2 2 (bkResidues wit17BK) (lweKSKResidues wit17TreeKSK)
        (treePFKSKeyResidues wit17PFKS) [lweCtResidues (wit17DigitsVec.get 0)] [3, 11] =
      (let r := treePBSWithCount 2 2 2 wit17BK wit17TreeKSK wit17PFKS ![wit17DigitsVec.get 0]
          (fun x => if x 0 = 0 then 3 else 11)
       (lweCtResidues r.1, r.2)) ∧
    treePBSWithCountResidues 4 17 2 2 2 2 2 2 (bkResidues wit17BK) (lweKSKResidues wit17TreeKSK)
        (treePFKSKeyResidues (zPFKS 1 4 17 2 1 (by decide)))
        (List.ofFn fun i => lweCtResidues (wit17DigitsVec.get i)) [9] =
      (let r := treePBSWithCount 2 2 2 wit17BK wit17TreeKSK (zPFKS 1 4 17 2 1 (by decide))
         wit17DigitsVec.get (fun _ => 9)
       (lweCtResidues r.1, r.2)) ∧
    treePBSWithCountResidues 2 1 1 1 1 1 1 1 (bkResidues (zBK 1 2 1 1))
        (lweKSKResidues (zKSK 2 1 1 1)) (treePFKSKeyResidues (zPFKS 1 2 1 1 2 (by decide)))
        (List.ofFn fun _ : Fin 2 => ([0], 0)) [0, 0, 0, 0] =
      (let r := treePBSWithCount 1 1 1 (zBK 1 2 1 1) (zKSK 2 1 1 1)
         (zPFKS 1 2 1 1 2 (by decide)) (fun _ : Fin 2 => ⟨![0], 0⟩) (fun _ => 0)
       (lweCtResidues r.1, r.2)) ∧
    treeLeafLUTResidues 2 2 0 [3, 5] =
      polyResidues (testPoly (treeLeafLUT 2 2 (by decide) (![3, 5] : Fin 2 → ZMod 0))).coeffs ∧
    treePackLWEsResidues 0 0 1 1 [] [] =
      ctResidues (treePackLWEs 1 (zPFKS 0 0 0 1 0 (by decide)) Fin.elim0) ∧
    treeSelectLWEResidues 1 0 1 1 0 1 1 1 (bkResidues (zBK 1 1 0 1))
        (lweKSKResidues (zKSK 1 1 0 1)) (treePFKSKeyResidues (zPFKS 1 1 0 1 1 (by decide)))
        [([0], 0)] ([0], 0) =
      lweCtResidues (treeSelectLWE 1 1 0 (zBK 1 1 0 1) (zKSK 1 1 0 1)
        (zPFKS 1 1 0 1 1 (by decide)) ![⟨![0], 0⟩] ⟨![0], 0⟩) := by
  intro zBK zKSK zPFKS
  refine ⟨(by
      have h0 := treePBSWithCountResidues_eq (k := 0) 0 0 0 (fun h => (h rfl).elim)
        (zBK 1 4 0 0) (zKSK 4 1 0 0) (zPFKS 1 4 0 0 2 (by decide)) Fin.elim0 (fun _ => 7)
      simpa [treeTableResidues, show ZMod.val (7 : ZMod 0) = 7 by rfl] using h0),
    by simpa [treeTableResidues, show (3 : ZMod 17).val = 3 by decide,
        show (11 : ZMod 17).val = 11 by decide] using
      treePBSWithCountResidues_eq 2 2 2 (fun _ => by decide) wit17BK wit17TreeKSK wit17PFKS
        ![wit17DigitsVec.get 0] (fun x => if x 0 = 0 then 3 else 11),
    by simpa [treeTableResidues, show (9 : ZMod 17).val = 9 by decide] using
      treePBSWithCountResidues_eq 2 2 2 (fun _ => by decide) wit17BK wit17TreeKSK
        (zPFKS 1 4 17 2 1 (by decide)) wit17DigitsVec.get (fun _ => 9),
    by simpa [treeTableResidues, lweCtResidues, polyResidues] using
      treePBSWithCountResidues_eq 1 1 1 (fun _ => by decide) (zBK 1 2 1 1) (zKSK 2 1 1 1)
        (zPFKS 1 2 1 1 2 (by decide)) (fun _ : Fin 2 => ⟨![0], 0⟩) (fun _ => 0),
    by simpa [show ZMod.val (3 : ZMod 0) = 3 by rfl, show ZMod.val (5 : ZMod 0) = 5 by rfl] using
      treeLeafLUTResidues_eq (q := 0) (by decide : 2 ∣ 2) ![3, 5],
    by simpa [treePFKSKeyResidues] using
      treePackLWEsResidues_eq 1 (fun h => (h rfl).elim) (zPFKS 0 0 0 1 0 (by decide)) Fin.elim0,
    by simpa [treePFKSKeyResidues, privFuncKSKResidues, kskResidues, ctResidues, lweCtResidues,
        polyResidues] using
      treeSelectLWEResidues_eq 1 1 0 (fun _ h => (h rfl).elim) (zBK 1 1 0 1) (zKSK 1 1 0 1)
        (zPFKS 1 1 0 1 1 (by decide)) ![⟨![0], 0⟩] ⟨![0], 0⟩⟩

-- Concrete `q = 0` separation counterexamples backing every kept `0 < q` guard.
private example :
    let pfksPack : TreePFKSKey 1 1 0 1 1 :=
      ⟨by decide, fun _ => ⟨fun _ => ⟨fun _ => ⟨0, 1⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let pfksPackL : TreePFKSKey 0 1 0 2 1 :=
      ⟨by decide, fun _ => ⟨Fin.elim0, ⟨![⟨0, 1⟩, ⟨0, -1⟩]⟩⟩⟩
    let pfksPackB : TreePFKSKey 0 2 0 1 2 :=
      ⟨by decide, fun j => ⟨Fin.elim0, ⟨fun _ => ⟨0, if j = 0 then 1 else -1⟩⟩⟩⟩
    let pfksSel : TreePFKSKey 0 1 0 1 1 :=
      ⟨by decide, fun _ => ⟨Fin.elim0, ⟨fun _ => ⟨0, 1⟩⟩⟩⟩
    let zBK : Fin 0 → RGSWCiphertext 1 0 1 := Fin.elim0
    let zKSK : LWEKeySwitchKey 1 0 0 1 := ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
    treePackLWEsResidues 1 0 1 1 (treePFKSKeyResidues pfksPack) [([1], 0)] ≠
      ctResidues (treePackLWEs 1 pfksPack ![⟨![1], 0⟩]) ∧
    treePackLWEsResidues 1 0 1 2 (treePFKSKeyResidues pfksPackL) [([], 3)] ≠
      ctResidues (treePackLWEs 1 pfksPackL ![⟨Fin.elim0, 3⟩]) ∧
    treePackLWEsResidues 2 0 1 1 (treePFKSKeyResidues pfksPackB) [([], 1), ([], 1)] ≠
      ctResidues (treePackLWEs 1 pfksPackB ![⟨Fin.elim0, 1⟩, ⟨Fin.elim0, 1⟩]) ∧
    treeSelectLWEResidues 1 0 1 1 1 1 1 1 (bkResidues zBK) (lweKSKResidues zKSK)
        (treePFKSKeyResidues pfksSel) [([], 1)] ([], 0) ≠
      lweCtResidues (treeSelectLWE 1 1 1 zBK zKSK pfksSel ![⟨Fin.elim0, 1⟩] ⟨Fin.elim0, 0⟩) ∧
    treePBSWithCountResidues 1 0 0 0 0 0 0 0 (bkResidues zBK) (lweKSKResidues zKSK)
        (treePFKSKeyResidues pfksSel) [([], 0)] [1] ≠
      (let r := treePBSWithCount 0 0 0 zBK zKSK pfksSel ![⟨Fin.elim0, 0⟩] (fun _ => 1)
       (lweCtResidues r.1, r.2)) ∧
    treePBSResidues 1 0 0 0 0 0 0 0 (bkResidues zBK) (lweKSKResidues zKSK)
        (treePFKSKeyResidues pfksSel) [([], 0)] [1] ≠
      lweCtResidues (treePBS 0 0 0 zBK zKSK pfksSel ![⟨Fin.elim0, 0⟩] (fun _ => 1)) := by
  intro pfksPack pfksPackL pfksPackB pfksSel zBK zKSK
  have hms0 : (lweModSwitch 2 (⟨Fin.elim0, 0⟩ : LWECiphertext 0 0)).body = 0 := by
    rw [lweModSwitch_body]
    simp [ZMod.modulusSwitch]
  have hX2 : (Negacyclic.negacyclicX (R := ZMod 0) (d := 1)) ^ 2 = 1 :=
    Negacyclic.negacyclicX_pow_two_mul_d
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun p => p.2.getD 0 0) h
    have hr : (ctResidues (treePackLWEs 1 pfksPack ![⟨![1], 0⟩])).2.getD 0 0 = 1 := by
      simp [treePackLWEs, privFuncKeySwitch, pfksPack, ctResidues, polyResidues,
        Radix.digit_eq_div_pow_mod, materializeCiphertext_eq, Fin.foldl_succ_last, Fin.foldl_zero]
    rw [hr] at this
    simp [treePackLWEsResidues, privFuncKeySwitchResidues, treePFKSKeyResidues,
      privFuncKSKResidues, kskResidues, ctResidues, polyResidues, subResidues, pfksPack] at this
  · have := congrArg (fun p => p.2.getD 0 0) h
    have hr : (ctResidues (treePackLWEs 1 pfksPackL ![⟨Fin.elim0, 3⟩])).2.getD 0 0 = 0 := by
      simp [treePackLWEs, privFuncKeySwitch, pfksPackL, ctResidues, polyResidues,
        Radix.digit_eq_div_pow_mod, materializeCiphertext_eq, Fin.foldl_succ_last, Fin.foldl_zero,
        show (3 : ZMod 0).val = 3 from rfl]
    rw [hr] at this
    simp [treePackLWEsResidues, privFuncKeySwitchResidues, treePFKSKeyResidues,
      privFuncKSKResidues, kskResidues, ctResidues, polyResidues, subResidues, pfksPackL,
      List.range_succ, show Nat.size 3 = 2 by decide] at this
  · have := congrArg (fun p => p.2.getD 0 0) h
    have hr : (ctResidues (treePackLWEs 1 pfksPackB
        ![⟨Fin.elim0, 1⟩, ⟨Fin.elim0, 1⟩])).2.getD 0 0 = 0 := by
      simp [treePackLWEs, privFuncKeySwitch, pfksPackB, ctResidues, polyResidues,
        Radix.digit_eq_div_pow_mod, materializeCiphertext_eq, Fin.foldl_succ_last, Fin.foldl_zero]
    rw [hr] at this
    simp [treePackLWEsResidues, privFuncKeySwitchResidues, treePFKSKeyResidues,
      privFuncKSKResidues, kskResidues, ctResidues, polyResidues, subResidues, pfksPackB] at this
  · have := congrArg Prod.snd h
    have hr : (lweCtResidues (treeSelectLWE 1 1 1 zBK zKSK pfksSel ![⟨Fin.elim0, 1⟩]
        ⟨Fin.elim0, 0⟩)).2 = 1 := by
      simp [treeSelectLWE, treePackLWEs, privFuncKeySwitch, pfksSel, blindRotateAcc_eq, hms0,
        sampleExtract_body, lweKeySwitch_body, zBK, zKSK, lweCtResidues,
        Radix.digit_eq_div_pow_mod, materializeCiphertext_eq, materializeLWECt_eq,
        Ciphertext.mulConst, Negacyclic.negacyclicMonomial_eq_pow, hX2,
        Fin.foldl_succ_last, Fin.foldl_zero]
    rw [hr] at this
    simp [treeSelectLWEResidues, blindRotateAccResidues, blindRotateAccWithResidues,
      sampleExtractResidues, sampleExtractAtResidues, lweKeySwitchResidues, lweKSKResidues,
      zKSK] at this
  · have := congrArg Prod.snd h
    simp [treePBSWithCountResidues, treePBSWithCount, treePFKSKeyResidues] at this
  · have := congrArg Prod.snd h
    have hr : (lweCtResidues (treePBS 0 0 0 zBK zKSK pfksSel ![⟨Fin.elim0, 0⟩] (fun _ => 1))).2 =
        1 := by
      simp [treePBS, pbs_eq, blindRotate_eq, hms0, sampleExtract_body, lweKeySwitch_body, zBK,
        zKSK, lweCtResidues, materializeLWECt_eq, treeLeafLUT,
        Negacyclic.negacyclicMonomial_eq_pow, hX2]
    rw [hr] at this
    simp [treePBSResidues, treePBSWithCountResidues, treePFKSKeyResidues] at this

end Cslib.Crypto.RLWE.TFHE
