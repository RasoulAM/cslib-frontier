/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.HybridNative
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSDigitHybrid
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for `dnum`-Partitioned RNS-CRT Hybrid Key-Switching

Provides full-input polynomial-time native residue realizations, exact algebraic agreement theorems,
and uniform `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the `dnum`-block
RNS-CRT hybrid key-switching layer in
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybrid.lean`:

1. **Block-partition encoding and coarsened moduli** (`rnsBlockAssignResidues`,
   `rnsBlockModsResidues`): represents an `RNSBlockPartition k dnum` as the flat list of limb
   block indices `List.ofFn fun i => (π.assign i).val`, derives `dnum` with the polynomial-time
   cap `if assign.isEmpty then 0 else min assign.length (assign.foldl max 0 + 1)`, and multiplies
   each block's limb moduli to produce `List.ofFn (π.toBlockBasis B).q`.
2. **Per-block pure-RNS digit decomposition** (`rnsBlockDecompOfLimbsResidues`): reconstructs each
   block residue directly from the limbs belonging to that block via `rnsDecodeScalar` (no
   separate full-basis CRT decode; each block is decoded modulo its own block product, which may
   equal `B.Q` when `dnum = 1`, while `Q = blockQs.prod` is formed only for block cofactors
   `Q / bq`) and outputs the exact centered integer digits via `BinaryGcd.modInv` and
   `valMinAbsResidue`, reusing `Cslib.encIntTable` for the output encoding.
3. **`dnum`-entry hybrid key-switching, relinearization, and rotation**
   (`rnsBlockHybridKeySwitchResidues`, `rnsBlockHybridRelinResidues`,
   `rnsBlockHybridAutomorphKeySwitchResidues`): compute the coarsened block moduli via
   `rnsBlockModsResidues` and delegate directly to `rnsHybridKeySwitchResidues`,
   `rnsHybridRelinResidues`, and `rnsHybridAutomorphKeySwitchResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/HybridNative.lean`, inheriting their
   `Nat.gcd t blockQs.prod ≠ 1` fail-closed zero guard.

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing
machine certificates for `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybrid.lean`.
All limb moduli `qs`, block assignments `assign`, plaintext modulus `t`, special modulus `P`,
Galois exponent `g`, keys, ciphertexts, and residues use binary `encNat` (with output integer
digits in `Cslib.encIntTable`); only the ring degree `d` uses unary `encUnary`. Noise bounds,
sampling laws, and security claims live in the companion algebraic and noise modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsBlockAssignResidues`: canonical flat `List ℕ` projection of
  `RNSBlockPartition.assign`.
* `Cslib.Crypto.RLWE.rnsBlockSubModsResidues`, `Cslib.Crypto.RLWE.rnsBlockModsResidues`: native
  extraction of one block's limb moduli and the coarsened block moduli `π.blockMod B j` from `qs`
  and `assign`.
* `Cslib.Crypto.RLWE.rnsBlockDecompOfLimbsResidues`: native per-block CRT centered digit
  decomposition computed directly from the `k` RNS residue limbs.
* `Cslib.Crypto.RLWE.rnsBlockHybridKeySwitchResidues`,
  `Cslib.Crypto.RLWE.rnsBlockHybridRelinResidues`,
  `Cslib.Crypto.RLWE.rnsBlockHybridAutomorphKeySwitchResidues`: native `dnum`-entry hybrid
  key-switching, quadratic relinearization, and odd Galois substitution delegating to
  `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/HybridNative.lean`.

## Main results

* `Cslib.Crypto.RLWE.filter_blockSubPairs_ofFn_eq`,
  `Cslib.Crypto.RLWE.rnsBlockSubModsResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockModsResidues_eq`: unconditional zip-filter, per-block sub-moduli,
  and coarsened block-moduli agreements.
* `Cslib.Crypto.RLWE.rnsBlockDecompOfLimbsResidues_eq`: unconditional agreement between
  `rnsBlockDecompOfLimbsResidues` and `rnsBlockDecompOfLimbs`.
* `Cslib.Crypto.RLWE.rnsBlockHybridKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockHybridRelinResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockHybridAutomorphKeySwitchResidues_eq`: exact equivalences including
  the `¬ Nat.Coprime t B.Q` fail-closed zero branch, guarding `Nat.Coprime t P` on
  `d ≠ 0 → dnum ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`.
* `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockSubModsResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockModsResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockDecompOfLimbsResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridKeySwitchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridRelinResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridAutomorphKeySwitchResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine certificates with unary `d` only.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, Lecture Notes in Computer Science, pp. 423–442, Springer, 2017.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, Lecture Notes in
  Computer Science 7237, pp. 465–482, Springer, 2012.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology – CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83–105, Springer, 2019.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Block-Partition Encoding, Coarsened Moduli, and Per-Block Decomposition -/

/-- Canonical flat `List ℕ` representation of the block assignment of `π`. -/
@[expose] def rnsBlockAssignResidues {k dnum : ℕ} (π : RNSBlockPartition k dnum) : List ℕ :=
  List.ofFn fun i => (π.assign i).val

/-- Native extraction of the RNS limb moduli assigned to digit block `j`. -/
@[expose] def rnsBlockSubModsResidues (qs assign : List ℕ) (j : ℕ) : List ℕ :=
  ((qs.zip assign).filter fun pair => pair.2 == j).map Prod.fst

/-- Native computation of coarsened digit-block moduli from limb moduli `qs` and block assignment
list `assign`, deriving `dnum` with the polynomial-time cap `assign.length`. -/
@[expose] def rnsBlockModsResidues (qs assign : List ℕ) : List ℕ :=
  let dnum := if assign.isEmpty then 0 else min assign.length (assign.foldl max 0 + 1)
  (List.range dnum).map fun j => (rnsBlockSubModsResidues qs assign j).prod

/-- Native pure-RNS per-block centered digit decomposition computed directly from the `k` residue
limbs via `rnsDecodeScalar` on each block's sub-basis (no separate full-basis CRT decode; each
block is decoded modulo its own block product, which may equal `B.Q` when `dnum = 1`, while
`Q = blockQs.prod` is formed only for block cofactors `Q / bq`). -/
@[expose] def rnsBlockDecompOfLimbsResidues (d : ℕ) (qs assign : List ℕ)
    (limbs : List (List ℕ)) : List (List ℤ) :=
  let blockQs := rnsBlockModsResidues qs assign
  let Q := blockQs.prod
  (List.range blockQs.length).map fun j =>
    let subPairs := (qs.zip (limbs.zip assign)).filter fun (_, _, blk) => blk == j
    let subQs := subPairs.map Prod.fst
    let subLimbs := subPairs.map fun (_, limb, _) => limb
    let bq := blockQs.getD j 0
    let inv := BinaryGcd.modInv (Q / bq) bq
    (List.range d).map fun r =>
      let res := rnsDecodeScalar subQs (subLimbs.map fun limb => limb.getD r 0)
      valMinAbsResidue bq (res * inv % bq)

/-- Native `dnum`-entry RNS-CRT hybrid key-switching delegating directly to
`rnsHybridKeySwitchResidues` on `rnsBlockModsResidues qs assign`, inheriting its
`Nat.gcd t blockQs.prod ≠ 1` fail-closed zero guard. -/
@[expose] def rnsBlockHybridKeySwitchResidues (d t P : ℕ) (qs assign : List ℕ)
    (ksk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  rnsHybridKeySwitchResidues d t P (rnsBlockModsResidues qs assign) ksk ct

/-- Native `dnum`-entry RNS-CRT hybrid relinearization delegating directly to
`rnsHybridRelinResidues` on `rnsBlockModsResidues qs assign`, inheriting its
`Nat.gcd t blockQs.prod ≠ 1` fail-closed zero guard. -/
@[expose] def rnsBlockHybridRelinResidues (d t P : ℕ) (qs assign : List ℕ)
    (rlk : List (List ℕ × List ℕ)) (qct : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ :=
  rnsHybridRelinResidues d t P (rnsBlockModsResidues qs assign) rlk qct

/-- Native `dnum`-entry RNS-CRT hybrid odd Galois substitution key-switching delegating directly to
`rnsHybridAutomorphKeySwitchResidues` on `rnsBlockModsResidues qs assign`, inheriting its
`Nat.gcd t blockQs.prod ≠ 1` fail-closed zero guard. -/
@[expose] def rnsBlockHybridAutomorphKeySwitchResidues (d t P g : ℕ) (qs assign : List ℕ)
    (autk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  rnsHybridAutomorphKeySwitchResidues d t P g (rnsBlockModsResidues qs assign) autk ct

/-! ### 2. Semantic Equivalences -/

private theorem blockAssign_dnum {k dnum : ℕ} (π : RNSBlockPartition k dnum) :
    (if (rnsBlockAssignResidues π).isEmpty then 0
      else min (rnsBlockAssignResidues π).length
        ((rnsBlockAssignResidues π).foldl max 0 + 1)) = dnum := by
  cases k with
  | zero =>
    have hd0 : dnum = 0 := by
      by_contra h
      exact (π.hsurj ⟨0, Nat.pos_of_ne_zero h⟩).elim fun i _ => i.elim0
    subst hd0
    simp [rnsBlockAssignResidues]
  | succ k =>
    have hpos : 0 < dnum := (π.assign ⟨0, Nat.succ_pos k⟩).pos
    have hle_all : ∀ l : List ℕ, (∀ x ∈ l, x < dnum) → ∀ acc < dnum, l.foldl max acc < dnum := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons a tl ih =>
        exact fun hl acc hacc => ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
          (max_lt hacc (hl a (List.mem_cons_self ..)))
    have hge_mem : ∀ l : List ℕ, ∀ m acc, (m ≤ acc ∨ m ∈ l) → m ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h.elim id (fun h2 => absurd h2 List.not_mem_nil)
      | cons a tl ih =>
        exact fun m acc h => ih m _ <| h.elim (fun h1 => Or.inl (h1.trans (le_max_left _ _)))
          fun h2 => (List.mem_cons.mp h2).elim (fun e => Or.inl (e ▸ le_max_right _ _)) Or.inr
    have hlt : (rnsBlockAssignResidues π).foldl max 0 < dnum :=
      hle_all _ (fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (π.assign i).isLt) 0 hpos
    have hge : dnum - 1 ≤ (rnsBlockAssignResidues π).foldl max 0 := by
      obtain ⟨i, hi⟩ := π.hsurj ⟨dnum - 1, by omega⟩
      exact hge_mem _ _ 0 (Or.inr (List.mem_ofFn.mpr ⟨i, congrArg Fin.val hi⟩))
    have hcard : dnum ≤ k + 1 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective π.assign π.hsurj
    rw [show (rnsBlockAssignResidues π).isEmpty = false by simp [rnsBlockAssignResidues]]
    simp only [Bool.false_eq_true, ↓reduceIte, rnsBlockAssignResidues, List.length_ofFn]
    rw [show (List.ofFn fun i => (π.assign i).val).foldl max 0 + 1 = dnum by
      dsimp only [rnsBlockAssignResidues] at hlt hge
      omega]
    exact Nat.min_eq_right hcard

private theorem filter_finRange_blockList {k dnum : ℕ} {α : Type*}
    (π : RNSBlockPartition k dnum) (f : Fin k → α) (j : Fin dnum) :
    ((List.ofFn fun i => (f i, (π.assign i).val)).filter fun p => p.2 == j.val) =
      (π.blockList j).map fun i => (f i, (π.assign i).val) := by
  have heq : (List.ofFn fun i => (f i, (π.assign i).val)) =
      (List.finRange k).map fun i => (f i, (π.assign i).val) := List.ofFn_eq_map
  rw [heq, List.filter_map, RNSBlockPartition.blockList]
  congr 1

/-- Zipping `List.ofFn B.q`, `List.ofFn xs`, and `rnsBlockAssignResidues π` and filtering by
block `j.val` matches mapping over `π.blockList j`. -/
theorem filter_blockSubPairs_ofFn_eq {k dnum : ℕ} {α : Type*}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (xs : Fin k → α) (j : Fin dnum) :
    ((List.ofFn B.q).zip ((List.ofFn xs).zip (rnsBlockAssignResidues π))).filter
        (fun (_, _, blk) => blk == j.val) =
      (π.blockList j).map fun i => (B.q i, xs i, (π.assign i).val) := by
  rw [rnsBlockAssignResidues, Cslib.ForMathlib.List.zip_ofFn, Cslib.ForMathlib.List.zip_ofFn,
    List.ofFn_eq_map, List.filter_map, RNSBlockPartition.blockList]
  congr 1

/-- `rnsBlockSubModsResidues` extracts `List.ofFn (π.blockSubBasis B j).q` unconditionally. -/
theorem rnsBlockSubModsResidues_eq {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (j : Fin dnum) :
    rnsBlockSubModsResidues (List.ofFn B.q) (rnsBlockAssignResidues π) j.val =
      List.ofFn (π.blockSubBasis B j).q := by
  rw [rnsBlockSubModsResidues, rnsBlockAssignResidues, Cslib.ForMathlib.List.zip_ofFn,
    filter_finRange_blockList π B.q j, List.map_map]
  exact List.ext_getElem (by simp) fun l _ _ => by
    simp [RNSBlockPartition.blockSubBasis, Function.comp_def]

/-- `rnsBlockModsResidues` computes the canonical list of coarsened block moduli
`List.ofFn (π.toBlockBasis B).q` unconditionally. -/
theorem rnsBlockModsResidues_eq {k dnum : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k) :
    rnsBlockModsResidues (List.ofFn B.q) (rnsBlockAssignResidues π) =
      List.ofFn (π.toBlockBasis B).q := by
  rw [rnsBlockModsResidues]
  dsimp only
  rw [blockAssign_dnum π, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  rw [rnsBlockSubModsResidues_eq π B j, List.prod_ofFn]
  exact π.blockSubBasis_Q B j

/-- `rnsBlockDecompOfLimbsResidues` computes the exact integer coefficients of
`rnsBlockDecompOfLimbs π B limbs` unconditionally (including `d = 0`, `k = 0`, and `dnum = 0`). -/
theorem rnsBlockDecompOfLimbsResidues_eq {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsBlockDecompOfLimbsResidues d (List.ofFn B.q) (rnsBlockAssignResidues π)
        (List.ofFn fun i => polyResidues (limbs i).coeffs) =
      List.ofFn fun j => List.ofFn fun r => (rnsBlockDecompOfLimbs π B limbs j).coeffs r := by
  let B' := π.toBlockBasis B
  rw [rnsBlockDecompOfLimbsResidues]
  dsimp only
  rw [rnsBlockModsResidues_eq π B, List.length_ofFn, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have : NeZero (B'.q j) := ⟨B'.q_ne_zero j⟩
  have hQprod : (List.ofFn B'.q).prod = B'.Q := (List.prod_ofFn (f := B'.q)).trans rfl
  have hcof : B'.Q / B'.q j = B'.cofactorNat j := B'.Q_div_q j
  have hinv : BinaryGcd.modInv (B'.cofactorNat j) (B'.q j) = (B'.invZMod j).val := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (B'.q_pos j) (B'.coprime_cofactorNat j)]
    rfl
  have hsubPairs := filter_blockSubPairs_ofFn_eq π B (fun i => polyResidues (limbs i).coeffs) j
  rw [hQprod, List.getD_ofFn_of_lt B'.q j.isLt 0, hcof, hinv, hsubPairs, List.map_map,
    List.map_map, List.map_range_eq_ofFn]
  have hsubQs :
      ((π.blockList j).map (Prod.fst ∘ fun i =>
          (B.q i, polyResidues (limbs i).coeffs, (π.assign i).val))) =
        List.ofFn (π.blockSubBasis B j).q :=
    List.ext_getElem (by simp) fun l _ _ => by
      simp [RNSBlockPartition.blockSubBasis, Function.comp_def]
  have hsubLimbs :
      ((π.blockList j).map ((fun (_, limb, _) => limb) ∘ fun i =>
          (B.q i, polyResidues (limbs i).coeffs, (π.assign i).val))) =
        List.ofFn fun l : Fin (π.blockList j).length =>
          polyResidues (limbs (π.blockList j)[l]).coeffs :=
    List.ext_getElem (by simp) fun l _ _ => by simp [Function.comp_def]
  rw [hsubQs, hsubLimbs]
  refine congrArg List.ofFn <| funext fun r => ?_
  have hcol :
      ((List.ofFn fun l : Fin (π.blockList j).length =>
          polyResidues (limbs (π.blockList j)[l]).coeffs).map fun limb => limb.getD r.val 0) =
        List.ofFn fun l : Fin (π.blockList j).length =>
          ((limbs (π.blockList j)[l]).coeffs r).val := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn <| funext fun l =>
      List.getD_ofFn_of_lt (fun s : Fin d => ((limbs (π.blockList j)[l]).coeffs s).val) r.isLt 0
  have hdec :
      rnsDecodeScalar (List.ofFn (π.blockSubBasis B j).q)
          (List.ofFn fun l : Fin (π.blockList j).length =>
            ((limbs (π.blockList j)[l]).coeffs r).val) =
        ((rnsRingEquiv (π.blockSubBasis B j)).symm
          fun l => (limbs (π.blockList j)[l]).coeffs r).val := by
    simpa only [RNSBlockPartition.blockSubBasis] using
      rnsDecodeScalar_eq (π.blockSubBasis B j) (fun l => (limbs (π.blockList j)[l]).coeffs r)
  have hval : ∀ {m : ℕ} (hm : (π.blockSubBasis B j).Q = m) (x : ZMod (π.blockSubBasis B j).Q),
      x.val = (ZMod.castHom hm.symm.dvd (ZMod m) x).val := by
    rintro _ rfl x
    simp
  rw [hcol, hdec, hval (m := B'.q j) (π.blockSubBasis_Q B j), ← ZMod.val_mul, valMinAbsResidue_val]
  rfl

private theorem ctResidues_cast {d q₁ q₂ : ℕ} (h : q₁ = q₂) (ct : Ciphertext d q₁) :
    ctResidues (h ▸ ct) = ctResidues ct := by
  subst h
  rfl

private theorem kskResidues_cast {d q₁ q₂ P ℓ : ℕ} (h : q₁ = q₂)
    (ksk : KeySwitchKey d (q₁ * P) ℓ) :
    kskResidues (congrArg (· * P) h ▸ ksk) = kskResidues ksk := by
  subst h
  rfl

private theorem quadCtResidues_cast {d q₁ q₂ : ℕ} (h : q₁ = q₂)
    (qct : QuadCiphertext (ZMod q₁) d) :
    quadCtResidues (h ▸ qct) = quadCtResidues qct := by
  subst h
  rfl

private theorem rnsBlockHybridCast_eq {k dnum d t : ℕ} {α : Type*}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (gNat : List ℕ → List (List ℕ × List ℕ) → α → List ℕ × List ℕ)
    (ksk : List (List ℕ × List ℕ)) (inp : α) (res : Ciphertext d (π.toBlockBasis B).Q)
    (hres : gNat (List.ofFn (π.toBlockBasis B).q) ksk inp = ctResidues res)
    (hzero : ¬ Nat.Coprime t (π.toBlockBasis B).Q → res = 0) :
    gNat (rnsBlockModsResidues (List.ofFn B.q) (rnsBlockAssignResidues π)) ksk inp =
      ctResidues (if Nat.Coprime t B.Q then π.toBlockBasis_Q B ▸ res else 0) := by
  rw [rnsBlockModsResidues_eq π B, hres]
  by_cases hcopQ : Nat.Coprime t B.Q
  · rw [ite_eq_left hcopQ, ctResidues_cast (π.toBlockBasis_Q B)]
  · rw [ite_eq_right hcopQ, hzero fun h => hcopQ (π.toBlockBasis_Q B ▸ h)]
    simp only [ctResidues, Ciphertext.mask_zero, Ciphertext.body_zero, Negacyclic.coeffs_zero,
      polyResidues_zero]

/-- `rnsBlockHybridKeySwitchResidues` agrees with `rnsBlockHybridKeySwitch` on canonical residue
lists, including the `¬ Nat.Coprime t B.Q` fail-closed zero branch, and guarding `Nat.Coprime t P`
on `d ≠ 0 → dnum ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`. -/
theorem rnsBlockHybridKeySwitchResidues_eq {k dnum d t P : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (hcop_t : d ≠ 0 → dnum ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t P)
    (ksk : KeySwitchKey d (B.Q * P) dnum) (ct : Ciphertext d B.Q) :
    rnsBlockHybridKeySwitchResidues d t P (List.ofFn B.q) (rnsBlockAssignResidues π)
        (kskResidues ksk) (ctResidues ct) =
      ctResidues (rnsBlockHybridKeySwitch π B t P ksk ct) := by
  refine rnsBlockHybridCast_eq π B _ _ _ _ ?_ (fun h => ite_eq_right h)
  rw [← kskResidues_cast (π.toBlockBasis_Q B).symm ksk,
    ← ctResidues_cast (π.toBlockBasis_Q B).symm ct]
  exact rnsHybridKeySwitchResidues_eq (π.toBlockBasis B)
    (fun hd hdnum hP hc => hcop_t hd hdnum hP (π.toBlockBasis_Q B ▸ hc)) _ _

/-- `rnsBlockHybridRelinResidues` agrees with `rnsBlockHybridRelin` on canonical residue lists,
including the `¬ Nat.Coprime t B.Q` fail-closed zero branch, and guarding `Nat.Coprime t P` on
`d ≠ 0 → dnum ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`. -/
theorem rnsBlockHybridRelinResidues_eq {k dnum d t P : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (hcop_t : d ≠ 0 → dnum ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t P)
    (rlk : KeySwitchKey d (B.Q * P) dnum) (qct : QuadCiphertext (ZMod B.Q) d) :
    rnsBlockHybridRelinResidues d t P (List.ofFn B.q) (rnsBlockAssignResidues π)
        (kskResidues rlk) (quadCtResidues qct) =
      ctResidues (rnsBlockHybridRelin π B t P rlk qct) := by
  refine rnsBlockHybridCast_eq π B _ _ _ _ ?_ (fun h => ite_eq_right h)
  rw [← kskResidues_cast (π.toBlockBasis_Q B).symm rlk,
    ← quadCtResidues_cast (π.toBlockBasis_Q B).symm qct]
  exact rnsHybridRelinResidues_eq (π.toBlockBasis B)
    (fun hd hdnum hP hc => hcop_t hd hdnum hP (π.toBlockBasis_Q B ▸ hc)) _ _

/-- `rnsBlockHybridAutomorphKeySwitchResidues` agrees with `rnsBlockHybridAutomorphKeySwitch` on
canonical residue lists, including the `¬ Nat.Coprime t B.Q` fail-closed zero branch, and guarding
`Nat.Coprime t P` on `d ≠ 0 → dnum ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q →`. -/
theorem rnsBlockHybridAutomorphKeySwitchResidues_eq {k dnum d t P : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (g : ℕ) (hg : Odd g)
    (hcop_t : d ≠ 0 → dnum ≠ 0 → P ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t P)
    (autk : KeySwitchKey d (B.Q * P) dnum) (ct : Ciphertext d B.Q) :
    rnsBlockHybridAutomorphKeySwitchResidues d t P g (List.ofFn B.q) (rnsBlockAssignResidues π)
        (kskResidues autk) (ctResidues ct) =
      ctResidues (rnsBlockHybridAutomorphKeySwitch π B t P g hg autk ct) := by
  refine rnsBlockHybridCast_eq π B _ _ _ _ ?_ (fun h => ite_eq_right h)
  rw [← kskResidues_cast (π.toBlockBasis_Q B).symm autk,
    ← ctResidues_cast (π.toBlockBasis_Q B).symm ct]
  exact rnsHybridAutomorphKeySwitchResidues_eq (π.toBlockBasis B) g hg
    (fun hd hdnum hP hc => hcop_t hd hdnum hP (π.toBlockBasis_Q B ▸ hc)) _ _

/-! ### 3. Uniform Polynomial-Time Turing Machine Certificates -/

/-- `rnsBlockSubModsResidues` is computable in polynomial time with binary `qs`, `assign`, and
`j`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockSubModsResidues {α : Type} {enc : α ↪ List Bool}
    {qs assign : α → List ℕ} {j : α → ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun x => rnsBlockSubModsResidues (qs x) (assign x) (j x))
      enc (encList encNat) := by
  have _ : ComputableInPolyTime
      (fun x => ((qs x).zip (assign x)).filter fun pair => pair.2 == j x)
      enc (encList (encProd encNat encNat)) :=
    ComputableInPolyTime.filterWithInput (by realize_ppt) (by realize_ppt)
  unfold rnsBlockSubModsResidues
  realize_ppt

/-- `rnsBlockModsResidues` is computable in polynomial time with binary `qs` and `assign`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockModsResidues {α : Type} {enc : α ↪ List Bool}
    {qs assign : α → List ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat)) :
    ComputableInPolyTime (fun x => rnsBlockModsResidues (qs x) (assign x))
      enc (encList encNat) := by
  have hmax1 : ComputableInPolyTime (fun x => (assign x).foldl max 0 + 1) enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_foldl_max 0 hassign) (ComputableInPolyTime.const 1)
  have hlen : ComputableInPolyTime (fun x => (assign x).length) enc encUnary := by fun_prop
  have hdnum : ComputableInPolyTime
      (fun x => if (assign x).isEmpty then 0
        else min (assign x).length ((assign x).foldl max 0 + 1)) enc encUnary := by
    have hmin : ComputableInPolyTime
        (fun x => min (assign x).length ((assign x).foldl max 0 + 1)) enc encUnary :=
      ComputableInPolyTime.binary_min_unary' hlen hmax1
    have hempty : ComputableInPolyTime (fun x => (assign x).isEmpty) enc encBool := by realize_ppt
    exact ComputableInPolyTime.ite hempty (ComputableInPolyTime.const 0) hmin
  have hrange : ComputableInPolyTime
      (fun x => List.range (if (assign x).isEmpty then 0
        else min (assign x).length ((assign x).foldl max 0 + 1))) enc (encList encNat) :=
    ComputableInPolyTime.range_binary' hdnum
  unfold rnsBlockModsResidues
  dsimp only
  refine ComputableInPolyTime.mapWithInput hrange ?_
  realize_ppt

/-- `rnsBlockDecompOfLimbsResidues` is computable in polynomial time with unary `d` and binary
`qs`, `assign`, and `limbs`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockDecompOfLimbsResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs assign : α → List ℕ} {limbs : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hlimbs : ComputableInPolyTime limbs enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockDecompOfLimbsResidues (d x) (qs x) (assign x) (limbs x))
      enc encIntTable := by
  have hbqs : ComputableInPolyTime (fun x => rnsBlockModsResidues (qs x) (assign x))
      enc (encList encNat) := by fun_prop
  have _ : ComputableInPolyTime (fun x => (rnsBlockModsResidues (qs x) (assign x)).prod)
      enc encNat := ComputableInPolyTime.binary_prod.comp hbqs
  have hrange : ComputableInPolyTime
      (fun x => List.range (rnsBlockModsResidues (qs x) (assign x)).length)
      enc (encList encUnary) := by fun_prop
  unfold rnsBlockDecompOfLimbsResidues
  dsimp only
  refine ComputableInPolyTime.mapWithInput hrange ?_
  have _ : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
  have _ : ComputableInPolyTime
      (fun p : α × ℕ =>
        ((qs p.1).zip ((limbs p.1).zip (assign p.1))).filter fun (_, _, blk) => blk == p.2)
      (encProd enc encUnary)
      (encList (encProd encNat (encProd (encList encNat) encNat))) :=
    ComputableInPolyTime.filterWithInput (by realize_ppt) (by realize_ppt)
  realize_ppt

/-- `rnsBlockHybridKeySwitchResidues` is computable in polynomial time with unary `d` and binary
`t`, `P`, `qs`, `assign`, `ksk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d t P : α → ℕ} {qs assign : α → List ℕ} {ksk : α → List (List ℕ × List ℕ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hksk : ComputableInPolyTime ksk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridKeySwitchResidues (d x) (t x) (P x) (qs x) (assign x) (ksk x) (ct x))
      enc encCtResidues := by
  realize_ppt [rnsBlockHybridKeySwitchResidues]

/-- `rnsBlockHybridRelinResidues` is computable in polynomial time with unary `d` and binary `t`,
`P`, `qs`, `assign`, `rlk`, and `qct`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridRelinResidues {α : Type} {enc : α ↪ List Bool}
    {d t P : α → ℕ} {qs assign : α → List ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {qct : α → List ℕ × List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hqct : ComputableInPolyTime qct enc encQuadCtResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridRelinResidues (d x) (t x) (P x) (qs x) (assign x) (rlk x) (qct x))
      enc encCtResidues := by
  realize_ppt [rnsBlockHybridRelinResidues]

/-- `rnsBlockHybridAutomorphKeySwitchResidues` is computable in polynomial time with unary `d` and
binary `t`, `P`, `g`, `qs`, `assign`, `autk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridAutomorphKeySwitchResidues {α : Type}
    {enc : α ↪ List Bool} {d t P g : α → ℕ} {qs assign : α → List ℕ}
    {autk : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hP : ComputableInPolyTime P enc encNat)
    (hg : ComputableInPolyTime g enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hautk : ComputableInPolyTime autk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridAutomorphKeySwitchResidues (d x) (t x) (P x) (g x) (qs x)
        (assign x) (autk x) (ct x)) enc encCtResidues := by
  realize_ppt [rnsBlockHybridAutomorphKeySwitchResidues]

/-! ### 4. Concrete Non-Degenerate, Boundary, and Separation Witnesses -/

private def witBlockBasis4 : RNSBasis 4 where
  q := ![3, 5, 7, 11]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witBlockPart4to2 : RNSBlockPartition 4 2 where
  assign := ![0, 0, 1, 1]
  hsurj j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

-- Active multi-block witness: `k = 4`, `dnum = 2` (`[3, 5, 7, 11] → [15, 77]`, `Q = 1155`),
-- `d = 2`, `P = 13`, `t = 2` (and `t = 1`), odd Galois exponent `g = 3`.
private example :
    let B := witBlockBasis4
    let π := witBlockPart4to2
    let hg : Odd 3 := by decide
    let qs := List.ofFn B.q
    let assign := rnsBlockAssignResidues π
    let limbs : ∀ i : Fin 4, Negacyclic (ZMod (B.q i)) 2 := fun i =>
      match i with
      | 0 => Negacyclic.ofCoeffs ![1, 2]
      | 1 => Negacyclic.ofCoeffs ![3, 4]
      | 2 => Negacyclic.ofCoeffs ![2, 5]
      | 3 => Negacyclic.ofCoeffs ![7, 3]
    let ct : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![13, 59], Negacyclic.ofCoeffs ![7, 41]⟩
    let qct : QuadCiphertext (ZMod B.Q) 2 :=
      ⟨Negacyclic.ofCoeffs ![3, 19], Negacyclic.ofCoeffs ![5, 29], Negacyclic.ofCoeffs ![11, 43]⟩
    let ksk : KeySwitchKey 2 (B.Q * 13) 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![5, 11]⟩,
         ⟨Negacyclic.ofCoeffs ![7, 13], Negacyclic.ofCoeffs ![17, 19]⟩]⟩
    rnsBlockModsResidues qs assign = [15, 77] ∧
      rnsBlockModsResidues qs assign = List.ofFn (π.toBlockBasis B).q ∧
      rnsBlockDecompOfLimbsResidues 2 [3, 5, 7, 11] [0, 0, 1, 1]
          [[1, 2], [3, 4], [2, 5], [7, 3]] = [[-1, 7], [-12, -2]] ∧
      rnsBlockDecompOfLimbsResidues 2 qs assign
          (List.ofFn fun i => polyResidues (limbs i).coeffs) =
        (List.ofFn fun j => List.ofFn fun r => (rnsBlockDecompOfLimbs π B limbs j).coeffs r) ∧
      rnsBlockHybridKeySwitchResidues 2 2 13 [3, 5, 7, 11] [0, 0, 1, 1]
          [([2, 3], [5, 11]), ([7, 13], [17, 19])] ([13, 59], [7, 41]) =
        ([1122, 11], [1114, 73]) ∧
      rnsBlockHybridKeySwitchResidues 2 2 13 qs assign (kskResidues ksk) (ctResidues ct) =
        ctResidues (rnsBlockHybridKeySwitch π B 2 13 ksk ct) ∧
      rnsBlockHybridKeySwitchResidues 2 1 13 qs assign (kskResidues ksk) (ctResidues ct) =
        ctResidues (rnsBlockHybridKeySwitch π B 1 13 ksk ct) ∧
      rnsBlockHybridRelinResidues 2 2 13 [3, 5, 7, 11] [0, 0, 1, 1]
          [([2, 3], [5, 11]), ([7, 13], [17, 19])] ([3, 19], [5, 29], [11, 43]) =
        ([1148, 1141], [5, 43]) ∧
      rnsBlockHybridRelinResidues 2 2 13 qs assign (kskResidues ksk) (quadCtResidues qct) =
        ctResidues (rnsBlockHybridRelin π B 2 13 ksk qct) ∧
      rnsBlockHybridAutomorphKeySwitchResidues 2 2 13 3 [3, 5, 7, 11] [0, 0, 1, 1]
          [([2, 3], [5, 11]), ([7, 13], [17, 19])] ([13, 59], [7, 41]) =
        ([27, 1134], [41, 1066]) ∧
      rnsBlockHybridAutomorphKeySwitchResidues 2 2 13 3 qs assign (kskResidues ksk)
          (ctResidues ct) =
        ctResidues (rnsBlockHybridAutomorphKeySwitch π B 2 13 3 hg ksk ct) := by
  intro B π hg qs assign limbs ct qct ksk
  have hqs : qs = [3, 5, 7, 11] := by decide
  have hass : assign = [0, 0, 1, 1] := by decide
  have hbm : rnsBlockModsResidues [3, 5, 7, 11] [0, 0, 1, 1] = [15, 77] := by decide
  refine ⟨by
      rw [hqs, hass]
      exact hbm,
    rnsBlockModsResidues_eq π B,
    by decide +kernel,
    rnsBlockDecompOfLimbsResidues_eq π B limbs,
    by
      rw [rnsBlockHybridKeySwitchResidues, hbm]
      decide +kernel,
    rnsBlockHybridKeySwitchResidues_eq π B (fun _ _ _ _ => by decide) ksk ct,
    rnsBlockHybridKeySwitchResidues_eq π B (fun _ _ _ _ => Nat.coprime_one_left 13) ksk ct,
    by
      rw [rnsBlockHybridRelinResidues, hbm]
      decide +kernel,
    rnsBlockHybridRelinResidues_eq π B (fun _ _ _ _ => by decide) ksk qct,
    by
      rw [rnsBlockHybridAutomorphKeySwitchResidues, hbm]
      decide +kernel,
    rnsBlockHybridAutomorphKeySwitchResidues_eq π B 3 hg (fun _ _ _ _ => by decide) ksk ct⟩

-- Boundary agreements (`d = 0`, `k = 0`/`dnum = 0`, `P = 0`, `¬ Coprime t B.Q`) and concrete
-- separations where `d ≠ 0`, `dnum ≠ 0`, `P ≠ 0`, `Coprime t B.Q`, and `¬ Coprime t P`.
private example :
    let B := witBlockBasis4
    let π := witBlockPart4to2
    let B0 : RNSBasis 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let π0 : RNSBlockPartition 0 0 := RNSBlockPartition.fine 0
    let hg : Odd 3 := by decide
    let ct0 : Ciphertext 0 B.Q := ⟨Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩
    let qct0 : QuadCiphertext (ZMod B.Q) 0 :=
      ⟨Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0, Negacyclic.ofCoeffs Fin.elim0⟩
    let ksk0 : KeySwitchKey 0 (B.Q * 2) 2 := ⟨fun _ => 0⟩
    let ctK0 : Ciphertext 2 B0.Q := ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 0]⟩
    let qctK0 : QuadCiphertext (ZMod B0.Q) 2 :=
      ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 0]⟩
    let kskP0 : KeySwitchKey 2 (B.Q * 0) 2 := ⟨fun _ => 0⟩
    let ctB : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![13, 59], Negacyclic.ofCoeffs ![7, 41]⟩
    let qctB : QuadCiphertext (ZMod B.Q) 2 :=
      ⟨Negacyclic.ofCoeffs ![3, 19], Negacyclic.ofCoeffs ![5, 29], Negacyclic.ofCoeffs ![11, 43]⟩
    let kskNC : KeySwitchKey 2 (B.Q * 3) 2 := ⟨fun _ => 0⟩
    rnsBlockModsResidues [] [] = [] ∧
      rnsBlockDecompOfLimbsResidues 0 [] [] [] = [] ∧
      rnsBlockHybridKeySwitchResidues 0 2 2 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues ksk0) (ctResidues ct0) =
        ctResidues (rnsBlockHybridKeySwitch π B 2 2 ksk0 ct0) ∧
      rnsBlockHybridRelinResidues 0 2 2 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues ksk0) (quadCtResidues qct0) =
        ctResidues (rnsBlockHybridRelin π B 2 2 ksk0 qct0) ∧
      rnsBlockHybridAutomorphKeySwitchResidues 0 2 2 3 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues ksk0) (ctResidues ct0) =
        ctResidues (rnsBlockHybridAutomorphKeySwitch π B 2 2 3 hg ksk0 ct0) ∧
      rnsBlockHybridKeySwitchResidues 2 2 2 (List.ofFn B0.q) (rnsBlockAssignResidues π0)
          (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 2 (B0.Q * 2) 0)) (ctResidues ctK0) =
        ctResidues (rnsBlockHybridKeySwitch π0 B0 2 2 ⟨Fin.elim0⟩ ctK0) ∧
      rnsBlockHybridRelinResidues 2 2 2 (List.ofFn B0.q) (rnsBlockAssignResidues π0)
          (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 2 (B0.Q * 2) 0)) (quadCtResidues qctK0) =
        ctResidues (rnsBlockHybridRelin π0 B0 2 2 ⟨Fin.elim0⟩ qctK0) ∧
      rnsBlockHybridAutomorphKeySwitchResidues 2 2 2 3 (List.ofFn B0.q) (rnsBlockAssignResidues π0)
          (kskResidues (⟨Fin.elim0⟩ : KeySwitchKey 2 (B0.Q * 2) 0)) (ctResidues ctK0) =
        ctResidues (rnsBlockHybridAutomorphKeySwitch π0 B0 2 2 3 hg ⟨Fin.elim0⟩ ctK0) ∧
      rnsBlockHybridKeySwitchResidues 2 2 0 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues kskP0) (ctResidues ctB) =
        ctResidues (rnsBlockHybridKeySwitch π B 2 0 kskP0 ctB) ∧
      rnsBlockHybridRelinResidues 2 2 0 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues kskP0) (quadCtResidues qctB) =
        ctResidues (rnsBlockHybridRelin π B 2 0 kskP0 qctB) ∧
      rnsBlockHybridAutomorphKeySwitchResidues 2 2 0 3 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues kskP0) (ctResidues ctB) =
        ctResidues (rnsBlockHybridAutomorphKeySwitch π B 2 0 3 hg kskP0 ctB) ∧
      rnsBlockHybridKeySwitchResidues 2 3 3 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues kskNC) (ctResidues ctB) =
        ctResidues (rnsBlockHybridKeySwitch π B 3 3 kskNC ctB) ∧
      rnsBlockHybridRelinResidues 2 3 3 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues kskNC) (quadCtResidues qctB) =
        ctResidues (rnsBlockHybridRelin π B 3 3 kskNC qctB) ∧
      rnsBlockHybridAutomorphKeySwitchResidues 2 3 3 3 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues kskNC) (ctResidues ctB) =
        ctResidues (rnsBlockHybridAutomorphKeySwitch π B 3 3 3 hg kskNC ctB) := by
  intro B π B0 π0 hg ct0 qct0 ksk0 ctK0 qctK0 kskP0 ctB qctB kskNC
  exact ⟨by decide, by decide,
    rnsBlockHybridKeySwitchResidues_eq π B (fun hd => absurd rfl hd) ksk0 ct0,
    rnsBlockHybridRelinResidues_eq π B (fun hd => absurd rfl hd) ksk0 qct0,
    rnsBlockHybridAutomorphKeySwitchResidues_eq π B 3 hg (fun hd => absurd rfl hd) ksk0 ct0,
    rnsBlockHybridKeySwitchResidues_eq π0 B0 (fun _ hd => absurd rfl hd) ⟨Fin.elim0⟩ ctK0,
    rnsBlockHybridRelinResidues_eq π0 B0 (fun _ hd => absurd rfl hd) ⟨Fin.elim0⟩ qctK0,
    rnsBlockHybridAutomorphKeySwitchResidues_eq π0 B0 3 hg (fun _ hd => absurd rfl hd)
      ⟨Fin.elim0⟩ ctK0,
    rnsBlockHybridKeySwitchResidues_eq π B (fun _ _ hP => absurd rfl hP) kskP0 ctB,
    rnsBlockHybridRelinResidues_eq π B (fun _ _ hP => absurd rfl hP) kskP0 qctB,
    rnsBlockHybridAutomorphKeySwitchResidues_eq π B 3 hg (fun _ _ hP => absurd rfl hP) kskP0 ctB,
    rnsBlockHybridKeySwitchResidues_eq π B (fun _ _ _ hc => absurd hc (by decide)) kskNC ctB,
    rnsBlockHybridRelinResidues_eq π B (fun _ _ _ hc => absurd hc (by decide)) kskNC qctB,
    rnsBlockHybridAutomorphKeySwitchResidues_eq π B 3 hg
      (fun _ _ _ hc => absurd hc (by decide)) kskNC ctB⟩

private theorem mask_val_cast_eq {d q₁ q₂ : ℕ} (h : q₁ = q₂) (ct : Ciphertext d q₁) (i : Fin d) :
    ((h ▸ ct : Ciphertext d q₂).mask.coeffs i).val = (ct.mask.coeffs i).val := by
  subst h
  rfl

private theorem ksk_entry_mask_cast_eq {d q₁ q₂ P ℓ : ℕ} [NeZero (q₁ * P)] (h : q₁ = q₂)
    (ksk : KeySwitchKey d (q₁ * P) ℓ) (j : Fin ℓ) (i : Fin d) :
    ((congrArg (· * P) h ▸ ksk).entries j).mask.coeffs i =
      (((ksk.entries j).mask.coeffs i).val : ZMod (q₂ * P)) := by
  subst h
  exact (ZMod.natCast_zmod_val _).symm

private theorem ksk_entry_mask_zero_cast {d q₁ q₂ P ℓ : ℕ} (h : q₁ = q₂)
    (ksk : KeySwitchKey d (q₁ * P) ℓ) (j : Fin ℓ) (hz : (ksk.entries j).mask = 0) :
    ((congrArg (· * P) h ▸ ksk).entries j).mask = 0 := by
  subst h
  exact hz

private theorem keySwitchWith_mask0_two {q : ℕ} (ksk : KeySwitchKey 2 q 2)
    (u : Fin 2 → Negacyclic ℤ 2) (h00 : (u 0).coeffs 0 = -7) (h01 : (u 0).coeffs 1 = 0)
    (hk0 : (ksk.entries 0).mask.coeffs 0 = 1) (hk1 : (ksk.entries 1).mask = 0) :
    (keySwitchWith ksk u 0).mask.coeffs 0 = 7 := by
  have hm : (castPoly (q := q) (u 0) * (ksk.entries 0).mask).coeffs 0 = -7 := by
    rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [rotMatrix, castPoly, coeffs_mapPoly, h00, h01, hk0]
  rw [keySwitchWith]
  dsimp only
  rw [Fin.sum_univ_two, hk1, mul_zero, add_zero, Negacyclic.coeffs_neg, Pi.neg_apply, hm]
  simp

private theorem negacyclic_cast_coeff {q₁ q₂ : ℕ} (h : q₁ = q₂) (m : Negacyclic (ZMod q₁) 2)
    (i : Fin 2) (c : ℕ) (hm : m.coeffs i = (c : ZMod q₁)) :
    (h ▸ m : Negacyclic (ZMod q₂) 2).coeffs i = (c : ZMod q₂) := by
  subst h
  exact hm

private theorem rnsBasis_invZMod_eq_eight {B : RNSBasis 2} (hQ : B.Q = 1155) (hc0 : B.q 0 = 15) :
    B.invZMod 0 = (8 : ZMod (B.q 0)) := by
  have hcof0 : B.cofactorNat 0 = 77 := by
    have hm := B.q_mul_cofactorNat 0
    rw [hc0, hQ] at hm
    omega
  have hm := B.cofactorNat_mul_invZMod 0
  rw [hcof0, Nat.cast_ofNat] at hm
  have hmul : (8 : ZMod (B.q 0)) * (77 : ZMod (B.q 0)) = 1 := by
    rw [hc0]
    decide
  calc B.invZMod 0
      = 1 * B.invZMod 0 := (one_mul _).symm
    _ = 8 * (77 * B.invZMod 0) := by rw [← hmul, mul_assoc]
    _ = 8 := by rw [hm, mul_one]

private theorem sep_t4_P4_mask_val_of {B : RNSBasis 4} {π : RNSBlockPartition 4 2}
    (hQ : B.Q = 1155) (hc0 : (π.toBlockBasis B).q 0 = 15)
    (kskS : KeySwitchKey 2 (B.Q * 4) 2) (ctS : Ciphertext 2 B.Q)
    (hct0 : ctS.mask.coeffs 0 = 1) (hct1 : ctS.mask.coeffs 1 = 0)
    (hk0 : (kskS.entries 0).mask.coeffs 0 = 1) (hk1 : (kskS.entries 1).mask = 0) :
    ((rnsBlockHybridKeySwitch π B 4 4 kskS ctS).mask.coeffs 0).val = 1 := by
  have : NeZero (B.Q * 4) := ⟨by simp [hQ]⟩
  have hcop4 : Nat.Coprime 4 B.Q := hQ.symm ▸ (by decide : Nat.Coprime 4 1155)
  have hinv44 : ((4 : ℕ) : ZMod 4)⁻¹ = 0 := by rw [ZMod.natCast_self, ZMod.inv_zero]
  have hcQ : (π.toBlockBasis B).Q = 1155 := (π.toBlockBasis_Q B).trans hQ
  have hi0 := rnsBasis_invZMod_eq_eight hcQ hc0
  have hct0' : ((π.toBlockBasis_Q B).symm ▸ ctS.mask : Negacyclic _ 2).coeffs 0 = 1 := by
    simpa using negacyclic_cast_coeff (π.toBlockBasis_Q B).symm ctS.mask 0 1 (by simpa using hct0)
  have hct1' : ((π.toBlockBasis_Q B).symm ▸ ctS.mask : Negacyclic _ 2).coeffs 1 = 0 := by
    simpa using negacyclic_cast_coeff (π.toBlockBasis_Q B).symm ctS.mask 1 0 (by simpa using hct1)
  have hk0' :
      ((congrArg (· * 4) (π.toBlockBasis_Q B).symm ▸ kskS).entries 0).mask.coeffs 0 = 1 := by
    have h1val : (1 : ZMod (B.Q * 4)).val = 1 :=
      (congrArg (fun q => (1 : ZMod (q * 4)).val) hQ).trans (by decide)
    rw [ksk_entry_mask_cast_eq (π.toBlockBasis_Q B).symm kskS 0 0, hk0, h1val, Nat.cast_one]
  have hmod0 :
      (rnsDigitDecomp (π.toBlockBasis B) ((π.toBlockBasis_Q B).symm ▸ ctS.mask) 0).coeffs 0 = -7 :=
    by
      simp only [coeffs_rnsDigitDecomp, rnsCoeffCentered, rnsRingEquiv_apply, hct0', map_one,
        one_mul, hi0]
      exact hc0.symm ▸ (by decide : (8 : ZMod 15).valMinAbs = -7)
  have hmod1 :
      (rnsDigitDecomp (π.toBlockBasis B) ((π.toBlockBasis_Q B).symm ▸ ctS.mask) 0).coeffs 1 = 0 :=
    by simp [coeffs_rnsDigitDecomp, rnsCoeffCentered, rnsRingEquiv_apply, hct1']
  have hsw0 := keySwitchWith_mask0_two (q := (π.toBlockBasis B).Q * 4)
    (congrArg (· * 4) (π.toBlockBasis_Q B).symm ▸ kskS)
    (rnsDigitDecomp (π.toBlockBasis B) ((π.toBlockBasis_Q B).symm ▸ ctS.mask)) hmod0 hmod1 hk0'
    (ksk_entry_mask_zero_cast (π.toBlockBasis_Q B).symm kskS 1 hk1)
  have hcopQ' : Nat.Coprime 4 (π.toBlockBasis B).Q := hcQ.symm ▸ (by decide : Nat.Coprime 4 1155)
  have hmask_cast : ((π.toBlockBasis_Q B).symm ▸ ctS : Ciphertext 2 _).mask =
      (π.toBlockBasis_Q B).symm ▸ ctS.mask :=
    (π.toBlockBasis_Q B).symm.rec (motive := fun q h =>
      (h ▸ ctS : Ciphertext 2 q).mask = h ▸ ctS.mask) rfl
  rw [rnsBlockHybridKeySwitch, ite_eq_left hcop4, mask_val_cast_eq (π.toBlockBasis_Q B),
    rnsHybridKeySwitch, ite_eq_left hcopQ', hybridKeySwitchWith]
  dsimp only
  rw [hmask_cast, coeffs_modDownPoly, coeffs_centerLiftPoly, hsw0, bgvRNSModDownInt,
    bgvRNSModDownDelta, hinv44, mul_zero, ZMod.valMinAbs_zero, mul_zero, add_zero, hcQ]
  decide

private theorem sep_t4_P4_mask_val :
    let B := witBlockBasis4
    let π := witBlockPart4to2
    let kskS : KeySwitchKey 2 (B.Q * 4) 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 0]⟩, 0]⟩
    let ctS : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![1, 0], 0⟩
    ((rnsBlockHybridKeySwitch π B 4 4 kskS ctS).mask.coeffs 0).val = 1 :=
  sep_t4_P4_mask_val_of (by decide) (by decide) _ _ rfl rfl rfl rfl

private theorem rnsBlockHybridRelin_eq_ks {k dnum d t P : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (hcop : Nat.Coprime t B.Q)
    (ksk : KeySwitchKey d (B.Q * P) dnum) (qct : QuadCiphertext (ZMod B.Q) d)
    (ct : Ciphertext d B.Q) (h1 : qct.c1 = 0) (h2 : -qct.c2 = ct.mask) (h0 : qct.c0 = ct.body) :
    rnsBlockHybridRelin π B t P ksk qct = rnsBlockHybridKeySwitch π B t P ksk ct := by
  have hcop' : Nat.Coprime t (π.toBlockBasis B).Q := (π.toBlockBasis_Q B).symm ▸ hcop
  rw [rnsBlockHybridRelin, rnsBlockHybridKeySwitch, ite_eq_left hcop, ite_eq_left hcop]
  congr 1
  rw [rnsHybridRelin, ite_eq_left hcop']
  have hcast : ∀ (q : ℕ) (h : q = (π.toBlockBasis B).Q)
      (qct' : QuadCiphertext (ZMod q) d) (ct' : Ciphertext d q),
      qct'.c1 = 0 → -qct'.c2 = ct'.mask → qct'.c0 = ct'.body →
      (⟨-(h ▸ qct').c1, 0⟩ : Ciphertext d (π.toBlockBasis B).Q) = 0 ∧
        (⟨-(h ▸ qct').c2, (h ▸ qct').c0⟩ : Ciphertext d (π.toBlockBasis B).Q) = h ▸ ct' := by
    intro q h qct' ct' hc1 hc2 hc0
    subst h
    exact ⟨by ext i <;> simp [hc1], by ext i <;> simp [hc2, hc0]⟩
  obtain ⟨hz, hct⟩ := hcast B.Q (π.toBlockBasis_Q B).symm qct ct h1 h2 h0
  rw [hz, hct]
  ext i <;> simp [Ciphertext.mask_add, Ciphertext.body_add]

private theorem rnsBlockHybridAutomorph_eq_ks {k dnum d t P g : ℕ} (hg : Odd g)
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (hcop : Nat.Coprime t B.Q)
    (ksk : KeySwitchKey d (B.Q * P) dnum) (ct : Ciphertext d B.Q)
    (hmap : ct.mapAut g hg = ct) :
    rnsBlockHybridAutomorphKeySwitch π B t P g hg ksk ct =
      rnsBlockHybridKeySwitch π B t P ksk ct := by
  have hcop' : Nat.Coprime t (π.toBlockBasis B).Q := (π.toBlockBasis_Q B).symm ▸ hcop
  rw [rnsBlockHybridAutomorphKeySwitch, rnsBlockHybridKeySwitch, ite_eq_left hcop,
    ite_eq_left hcop]
  congr 1
  rw [rnsHybridAutomorphKeySwitch, ite_eq_left hcop']
  have hcast : ∀ (q : ℕ) (h : q = (π.toBlockBasis B).Q) (ct' : Ciphertext d q),
      ct'.mapAut g hg = ct' → (h ▸ ct' : Ciphertext d (π.toBlockBasis B).Q).mapAut g hg =
        h ▸ ct' := by
    intro q h ct' hm
    subst h
    exact hm
  rw [hcast B.Q (π.toBlockBasis_Q B).symm ct hmap]

-- Concrete separations at `d = 2`, `dnum = 2`, `P = 4`, `t = 4`: `Nat.Coprime 4 B.Q` holds while
-- `Nat.Coprime 4 4` fails (`BinaryGcd.modInv 4 4 = 1` vs `(4 : ZMod 4)⁻¹ = 0`).
private example :
    let B := witBlockBasis4
    let π := witBlockPart4to2
    let kskS : KeySwitchKey 2 (B.Q * 4) 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 0]⟩, 0]⟩
    let ctS : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![1, 0], 0⟩
    Nat.Coprime 4 B.Q ∧ ¬ Nat.Coprime 4 4 ∧
      rnsBlockHybridKeySwitchResidues 2 4 4 (List.ofFn B.q) (rnsBlockAssignResidues π)
          (kskResidues kskS) (ctResidues ctS) ≠
        ctResidues (rnsBlockHybridKeySwitch π B 4 4 kskS ctS) := by
  intro B π kskS ctS
  have hbm : rnsBlockModsResidues [3, 5, 7, 11] [0, 0, 1, 1] = [15, 77] := by decide
  have hl : (rnsBlockHybridKeySwitchResidues 2 4 4 (List.ofFn B.q) (rnsBlockAssignResidues π)
      (kskResidues kskS) (ctResidues ctS)).1.getD 0 0 = 2 := by
    rw [show List.ofFn B.q = [3, 5, 7, 11] by decide,
      show rnsBlockAssignResidues π = [0, 0, 1, 1] by decide,
      show kskResidues kskS = [([1, 0], [1, 0]), ([0, 0], [0, 0])] by decide,
      show ctResidues ctS = ([1, 0], [0, 0]) by decide, rnsBlockHybridKeySwitchResidues, hbm]
    decide +kernel
  have hr : (ctResidues (rnsBlockHybridKeySwitch π B 4 4 kskS ctS)).1.getD 0 0 = 1 := by
    simpa [ctResidues, polyResidues] using sep_t4_P4_mask_val
  refine ⟨by decide, by decide, fun h => ?_⟩
  have h1 := congrArg (fun p => p.1.getD 0 0) h
  rw [hl, hr] at h1
  omega

private example :
    let B := witBlockBasis4
    let π := witBlockPart4to2
    let kskS : KeySwitchKey 2 (B.Q * 4) 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 0]⟩, 0]⟩
    let qctS : QuadCiphertext (ZMod B.Q) 2 := ⟨0, 0, Negacyclic.ofCoeffs ![-1, 0]⟩
    rnsBlockHybridRelinResidues 2 4 4 (List.ofFn B.q) (rnsBlockAssignResidues π)
        (kskResidues kskS) (quadCtResidues qctS) ≠
      ctResidues (rnsBlockHybridRelin π B 4 4 kskS qctS) := by
  intro B π kskS qctS
  let ctS : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![1, 0], 0⟩
  have hbm : rnsBlockModsResidues [3, 5, 7, 11] [0, 0, 1, 1] = [15, 77] := by decide
  have hl : (rnsBlockHybridRelinResidues 2 4 4 (List.ofFn B.q) (rnsBlockAssignResidues π)
      (kskResidues kskS) (quadCtResidues qctS)).1.getD 0 0 = 2 := by
    rw [show List.ofFn B.q = [3, 5, 7, 11] by decide,
      show rnsBlockAssignResidues π = [0, 0, 1, 1] by decide,
      show kskResidues kskS = [([1, 0], [1, 0]), ([0, 0], [0, 0])] by decide,
      show quadCtResidues qctS = ([0, 0], [0, 0], [1154, 0]) by decide,
      rnsBlockHybridRelinResidues, hbm]
    decide +kernel
  have hrel_r : rnsBlockHybridRelin π B 4 4 kskS qctS =
      rnsBlockHybridKeySwitch π B 4 4 kskS ctS :=
    rnsBlockHybridRelin_eq_ks π B (by decide) kskS qctS ctS rfl
      (by
        ext i
        fin_cases i <;> simp [qctS, ctS]) rfl
  have hr : (ctResidues (rnsBlockHybridRelin π B 4 4 kskS qctS)).1.getD 0 0 = 1 := by
    rw [hrel_r]
    simpa [ctResidues, polyResidues] using sep_t4_P4_mask_val
  intro h
  have h1 := congrArg (fun p => p.1.getD 0 0) h
  rw [hl, hr] at h1
  omega

private example :
    let B := witBlockBasis4
    let π := witBlockPart4to2
    let hg : Odd 3 := by decide
    let kskS : KeySwitchKey 2 (B.Q * 4) 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 0]⟩, 0]⟩
    let ctS : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![1, 0], 0⟩
    rnsBlockHybridAutomorphKeySwitchResidues 2 4 4 3 (List.ofFn B.q) (rnsBlockAssignResidues π)
        (kskResidues kskS) (ctResidues ctS) ≠
      ctResidues (rnsBlockHybridAutomorphKeySwitch π B 4 4 3 hg kskS ctS) := by
  intro B π hg kskS ctS
  have hbm : rnsBlockModsResidues [3, 5, 7, 11] [0, 0, 1, 1] = [15, 77] := by decide
  have hl : (rnsBlockHybridAutomorphKeySwitchResidues 2 4 4 3 (List.ofFn B.q)
      (rnsBlockAssignResidues π) (kskResidues kskS) (ctResidues ctS)).1.getD 0 0 = 2 := by
    rw [show List.ofFn B.q = [3, 5, 7, 11] by decide,
      show rnsBlockAssignResidues π = [0, 0, 1, 1] by decide,
      show kskResidues kskS = [([1, 0], [1, 0]), ([0, 0], [0, 0])] by decide,
      show ctResidues ctS = ([1, 0], [0, 0]) by decide,
      rnsBlockHybridAutomorphKeySwitchResidues, hbm]
    decide +kernel
  have haut_r : rnsBlockHybridAutomorphKeySwitch π B 4 4 3 hg kskS ctS =
      rnsBlockHybridKeySwitch π B 4 4 kskS ctS :=
    rnsBlockHybridAutomorph_eq_ks hg π B (by decide) kskS ctS
      (by
        ext i
        · fin_cases i <;> simp [Ciphertext.mapAut, galoisAutomorph, ctS]
        · simp [Ciphertext.mapAut, galoisAutomorph, ctS])
  have hr : (ctResidues (rnsBlockHybridAutomorphKeySwitch π B 4 4 3 hg kskS ctS)).1.getD 0 0 = 1 :=
    by
      rw [haut_r]
      simpa [ctResidues, polyResidues] using sep_t4_P4_mask_val
  intro h
  have h1 := congrArg (fun p => p.1.getD 0 0) h
  rw [hl, hr] at h1
  omega

end Cslib.Crypto.RLWE
