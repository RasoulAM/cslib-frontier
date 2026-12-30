/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.LPN.FieldLPN
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Buckets
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Defs
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.EvalPoly
public import CslibFrontier.Crypto.Primitives.PRG.NC0
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import Mathlib.Data.Fintype.EquivFin
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# JLS21 Section 4 structured-seed PRG (`sPRG`) construction, sparse polynomial, and stretch

Implements the runtime-parameterized `(κ, n)` Section 4 `(arith-NC⁰, deg 2)` structured-seed PRG
of [JainLinSahai2021] (`arXiv:2008.09317v1`, Section 4, pp. 10-19) from any constant-locality
`NC⁰` PRG family `G : PRG.NC0PRGFamily` and prime-field sparse LPN parameters (`JLS21SPRGParams`):

1. **Computable `privEquiv` and explicit `SparseTerm` generator (`evalG3Terms`, `evalG3`):**
   packs `(s̄^{⊗h}, {U_i, V_i})` using Mathlib's `finFunctionFinEquiv` and `finProdFinEquiv`,
   emits explicit bidegree-`(G.zDegree + 1, 2)` sparse terms (`evalG3Terms_valid`), and proves
   exact honest evaluation (`evalG3_honest_eq`).
2. **Runtime-`(κ, n)` parameter bundle (`JLS21SPRGParams`), `HasLinearSeedLen`, and Claim 4.1
   `HasPolyStretch`:** derives `secDim κ n`, `sampleLen κ n = secDim ^ h`, and truncated
   `outLen κ n = Nat.nthRoot v (sampleLen ^ (v + 1))` so combined seed length satisfies
   `HasLinearSeedLen` and output length satisfies uniform `HasPolyStretch`, while
   `add_two_le_sampleLen` and `eventually_outLen_le_prgOutLen` keep dimensions growing with `κ`
   even at `n = 0` (bounded-error `SPRGScheme.IsSubExpPseudorandomWithError` is proved in the
   downstream security module).

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.halfDeg`, `sBar`, `tensorPow`, `privLenOf`, `privEquiv`,
  `privPack`, `RawLinTerm`, `encRawLinTerm`, `linFormRawTermsAux`, `matrixToNatRows`,
  `finVecToNatList`, `bucketFiberCountNat`, `underCapacityNat`, `bucketRankNat`,
  `canonicalSlotNat`, `evalG3TermsCoord`, `evalG3Terms`, `evalG3`.
* `Cslib.Crypto.Obfuscation.SPRG.lpnNoiseNum`, `encFinNatVec`, `JLS21SPRGParams`,
  `JLS21SPRGParams.secDim`, `sampleLen`, `outLen`, `bucketParams`, `Index`, `encIndex`, `pubLen`,
  `privLen`, `idSamp`, `assembleSeeds`, `sdSamp`, `genPoly`, `eval`.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.evalG3Terms_valid`, `evalG3_honest_eq`,
  `lpnNoiseNum_eq_floor`, `exists_jls21SPRGParams`, `JLS21SPRGParams.hroot_ge`,
  `JLS21SPRGParams.add_two_le_sampleLen`, `JLS21SPRGParams.seedLen_bound`,
  `JLS21SPRGParams.stretch`, `JLS21SPRGParams.eventually_outLen_le_prgOutLen`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Definitions 3.1-3.3
  (p. 7) and Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `84cdd93364589aee75231ce618c04f24e4182372`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`
  (Christian Reitwiessner, Samuel Schlesinger) and
  `CslibFrontier/Foundations/Data/List/OfFn.lean` (OpenAI, Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Crypto Cslib.Crypto.FieldLPN Cslib.Probability Cslib.ProbComp
open Turing.MultiTapeTM Filter Finset
open scoped BigOperators NNReal _root_.Matrix

/-! ### 1. Computable `privEquiv`, sparse `(arith-NC⁰, deg 2)` terms, and `evalG3_honest_eq` -/

/-- Half-degree exponent `h = max 1 ((d + 1) / 2)` satisfying `d ≤ 2 * h` and `1 ≤ h`. -/
@[expose] def halfDeg (d : ℕ) : ℕ := max 1 ((d + 1) / 2)

/-- `d ≤ 2 * halfDeg d`. -/
theorem le_two_mul_halfDeg (d : ℕ) : d ≤ 2 * halfDeg d := by
  dsimp only [halfDeg]
  omega

/-- Augmented LPN secret vector `s̄ = (s, 1) ∈ (ZMod p)^{ℓ + 1}`. -/
@[expose] def sBar {ℓ p : ℕ} (s : Fin ℓ → ZMod p) : Fin (ℓ + 1) → ZMod p := Fin.snoc s 1

/-- `h`-fold tensor power of a vector `v : Fin k → R`. -/
@[expose] def tensorPow {R : Type*} [CommSemiring R] {k : ℕ} (h : ℕ) (v : Fin k → R) :
    (Fin h → Fin k) → R :=
  fun t => ∏ r : Fin h, v (t r)

/-- Length of the packed private seed `S = (s̄^{⊗h}, {U_i, V_i}_{i < B})`. -/
@[expose] def privLenOf (h ℓ : ℕ) (P : BucketParams) : ℕ :=
  (ℓ + 1) ^ h + P.numBuckets * P.matDim * P.rankCap + P.numBuckets * P.rankCap * P.matDim

/-- Explicit computable equivalence indexing `(s̄^{⊗h}, {U_i}, {V_i})` inside
`Fin (privLenOf h ℓ P)`. -/
@[expose] def privEquiv (h ℓ : ℕ) (P : BucketParams) :
    ((Fin h → Fin (ℓ + 1)) ⊕ (Fin P.numBuckets × Fin P.matDim × Fin P.rankCap) ⊕
      (Fin P.numBuckets × Fin P.rankCap × Fin P.matDim)) ≃ Fin (privLenOf h ℓ P) :=
  ((Equiv.sumAssoc _ _ _).symm.trans
    ((finFunctionFinEquiv.sumCongr
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv))).sumCongr
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)))).trans
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)

/-- Pack `(sHat, U, V)` into a flat private seed vector over `ZMod p`. -/
@[expose] def privPack {h ℓ p : ℕ} {P : BucketParams}
    (sHat : (Fin h → Fin (ℓ + 1)) → ZMod p)
    (U : Fin P.numBuckets → Matrix (Fin P.matDim) (Fin P.rankCap) (ZMod p))
    (V : Fin P.numBuckets → Matrix (Fin P.rankCap) (Fin P.matDim) (ZMod p)) :
    Fin (privLenOf h ℓ P) → ZMod p :=
  Sum.elim sHat (Sum.elim (fun ⟨i, r, c⟩ => U i r c) (fun ⟨i, r, c⟩ => V i r c)) ∘
    (privEquiv h ℓ P).symm

/-- `privPack` read at a tensor index returns `sHat`. -/
theorem privPack_tensor {h ℓ p : ℕ} {P : BucketParams}
    (sHat : (Fin h → Fin (ℓ + 1)) → ZMod p)
    (U : Fin P.numBuckets → Matrix (Fin P.matDim) (Fin P.rankCap) (ZMod p))
    (V : Fin P.numBuckets → Matrix (Fin P.rankCap) (Fin P.matDim) (ZMod p))
    (idx : Fin ((ℓ + 1) ^ h)) :
    privPack sHat U V ⟨idx.val, by
      dsimp only [privLenOf]
      omega⟩ =
      sHat (finFunctionFinEquiv.symm idx) := by
  have heq : (⟨idx.val, by
        dsimp only [privLenOf]
        omega⟩ : Fin (privLenOf h ℓ P)) =
      privEquiv h ℓ P (Sum.inl (finFunctionFinEquiv.symm idx)) := Fin.ext <| by
    simp only [privEquiv, Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inl,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply]
    rfl
  rw [heq, privPack, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

/-- `privPack` read at a `U`-block index returns `U i k a`. -/
theorem privPack_u {h ℓ p : ℕ} {P : BucketParams}
    (sHat : (Fin h → Fin (ℓ + 1)) → ZMod p)
    (U : Fin P.numBuckets → Matrix (Fin P.matDim) (Fin P.rankCap) (ZMod p))
    (V : Fin P.numBuckets → Matrix (Fin P.rankCap) (Fin P.matDim) (ZMod p))
    (i : Fin P.numBuckets) (k : Fin P.matDim) (a : Fin P.rankCap) :
    privPack sHat U V
      ⟨(ℓ + 1) ^ h + (finProdFinEquiv (finProdFinEquiv (i, k), a)).val, by
        have := (finProdFinEquiv (finProdFinEquiv (i, k), a)).isLt
        dsimp only [privLenOf]
        omega⟩ = U i k a := by
  have heq : (⟨(ℓ + 1) ^ h + (finProdFinEquiv (finProdFinEquiv (i, k), a)).val, by
        have := (finProdFinEquiv (finProdFinEquiv (i, k), a)).isLt
        dsimp only [privLenOf]
        omega⟩ : Fin (privLenOf h ℓ P)) =
      privEquiv h ℓ P (Sum.inr (Sum.inl (i, k, a))) := Fin.ext rfl
  rw [heq, privPack, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]

/-- `privPack` read at a `V`-block index returns `V i a l`. -/
theorem privPack_v {h ℓ p : ℕ} {P : BucketParams}
    (sHat : (Fin h → Fin (ℓ + 1)) → ZMod p)
    (U : Fin P.numBuckets → Matrix (Fin P.matDim) (Fin P.rankCap) (ZMod p))
    (V : Fin P.numBuckets → Matrix (Fin P.rankCap) (Fin P.matDim) (ZMod p))
    (i : Fin P.numBuckets) (a : Fin P.rankCap) (l : Fin P.matDim) :
    privPack sHat U V
      ⟨(ℓ + 1) ^ h + P.numBuckets * P.matDim * P.rankCap +
        (finProdFinEquiv (finProdFinEquiv (i, a), l)).val, by
        have := (finProdFinEquiv (finProdFinEquiv (i, a), l)).isLt
        dsimp only [privLenOf]
        omega⟩ = V i a l := by
  have heq : (⟨(ℓ + 1) ^ h + P.numBuckets * P.matDim * P.rankCap +
        (finProdFinEquiv (finProdFinEquiv (i, a), l)).val, by
        have := (finProdFinEquiv (finProdFinEquiv (i, a), l)).isLt
        dsimp only [privLenOf]
        omega⟩ : Fin (privLenOf h ℓ P)) =
      privEquiv h ℓ P (Sum.inr (Sum.inr (i, a, l))) := Fin.ext rfl
  rw [heq, privPack, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inr]

/-- One raw sparse linear-form term `coeff * (∏ i ∈ pubVars, X_i) * Y_{privIdx}` modulo `p`. -/
structure RawLinTerm where
  /-- Residue coefficient in `[0, p)`. -/
  coeff : ℕ
  /-- Public variable indices `< n`. -/
  pubVars : List ℕ
  /-- Private tensor variable index `< (ℓ + 1) ^ h`. -/
  privIdx : ℕ

/-- Framed encoding of `RawLinTerm` (all fields binary: `encNat` and `encList encNat`). -/
enc_structure encRawLinTerm : RawLinTerm where
  coeff : encNat, pubVars : (encList encNat), privIdx : encNat

/-- Computable `h`-step expansion of the degree-1 linear form over `s̄^{⊗h}` for variable list
`L`. -/
@[expose] def linFormRawTermsAux (p ℓ : ℕ) (aRows : List (List ℕ)) :
    ℕ → List ℕ → List RawLinTerm
  | 0, _ => [⟨1 % p, [], 0⟩]
  | h + 1, L =>
    let tail := linFormRawTermsAux p ℓ aRows h L.tail
    match L with
    | [] => tail.map fun t => ⟨t.coeff, t.pubVars, ℓ + (ℓ + 1) * t.privIdx⟩
    | i :: _ =>
      tail.flatMap fun t =>
        ((List.range ℓ).map fun c =>
          let negA := (p - ((aRows.getD i []).getD c 0 % p)) % p
          ⟨(negA * t.coeff) % p, t.pubVars, c + (ℓ + 1) * t.privIdx⟩) ++
        [⟨t.coeff, i :: t.pubVars, ℓ + (ℓ + 1) * t.privIdx⟩]

private theorem linFormRawTermsAux_spec {p ℓ n : ℕ} (aRows : List (List ℕ)) :
    ∀ (h : ℕ) (L : List ℕ), (∀ i ∈ L, i < n) →
      ∀ t ∈ linFormRawTermsAux p ℓ aRows h L,
        (∀ i ∈ t.pubVars, i < n) ∧ t.pubVars.length ≤ L.length ∧
          t.privIdx < (ℓ + 1) ^ h
  | 0, _, _, t, ht => by
    simp only [linFormRawTermsAux, List.mem_singleton] at ht
    subst ht
    exact ⟨by simp, by simp, by simp⟩
  | h + 1, [], _, t, ht => by
    simp only [linFormRawTermsAux, List.tail_nil, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    obtain ⟨hv, hl, hi⟩ := linFormRawTermsAux_spec aRows h [] (by simp) u hu
    exact ⟨hv, hl, by
      rw [pow_succ']
      nlinarith⟩
  | h + 1, i :: rest, hL, t, ht => by
    have hiLt : i < n := hL i List.mem_cons_self
    have hrest : ∀ a ∈ rest, a < n := fun a ha => hL a (List.mem_cons_of_mem i ha)
    simp only [linFormRawTermsAux, List.tail_cons, List.mem_flatMap, List.mem_append, List.mem_map,
      List.mem_range, List.mem_singleton] at ht
    obtain ⟨u, hu, hcase⟩ := ht
    obtain ⟨hv, hl, hi⟩ := linFormRawTermsAux_spec aRows h rest hrest u hu
    rcases hcase with ⟨c, hcLt, rfl⟩ | rfl
    · exact ⟨hv, hl.trans (Nat.le_succ _), by
        rw [pow_succ']
        nlinarith⟩
    · exact ⟨fun a ha => (List.mem_cons.mp ha).elim (· ▸ hiLt) (hv a),
        Nat.succ_le_succ hl, by
          rw [pow_succ']
          nlinarith⟩

/-- Convert a matrix `A : Matrix (Fin n) (Fin ℓ) (ZMod p)` to nested residue rows. -/
@[expose] def matrixToNatRows {n ℓ p : ℕ} (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) :
    List (List ℕ) :=
  List.ofFn fun i => List.ofFn fun c => (A i c).val

/-- Convert a bucket map `φ : Fin m → Fin B` to a flat `List ℕ`. -/
@[expose] def finVecToNatList {m B : ℕ} (φ : Fin m → Fin B) : List ℕ :=
  List.ofFn fun j => (φ j).val

private noncomputable def evalLinFormTerm {n ℓ p : ℕ} (b : Fin n → ZMod p) (s : Fin ℓ → ZMod p)
    (h : ℕ) (t : RawLinTerm) : ZMod p :=
  (t.coeff : ZMod p) * (t.pubVars.map fun a => if ha : a < n then b ⟨a, ha⟩ else 1).prod *
    if hidx : t.privIdx < (ℓ + 1) ^ h then
      tensorPow h (sBar s) (finFunctionFinEquiv.symm ⟨t.privIdx, hidx⟩)
    else 0

private noncomputable def evalSparseTermAt {p nPub nPriv : ℕ} (pub : Fin nPub → ZMod p)
    (priv : Fin nPriv → ZMod p) (t : SparseTerm p) : ZMod p :=
  t.coeff * (t.pubVars.map fun i => if hi : i < nPub then pub ⟨i, hi⟩ else 1).prod *
    (t.privVars.map fun k => if hk : k < nPriv then priv ⟨k, hk⟩ else 1).prod

private theorem tensorPow_finFunctionFinEquiv_step {ℓ p : ℕ} (s : Fin ℓ → ZMod p) (h c idx : ℕ)
    (hc : c < ℓ + 1) (hidx : idx < (ℓ + 1) ^ h)
    (hstep : c + (ℓ + 1) * idx < (ℓ + 1) ^ (h + 1)) :
    tensorPow (h + 1) (sBar s) (finFunctionFinEquiv.symm ⟨c + (ℓ + 1) * idx, hstep⟩) =
      sBar s ⟨c, hc⟩ * tensorPow h (sBar s) (finFunctionFinEquiv.symm ⟨idx, hidx⟩) := by
  have h0 : finFunctionFinEquiv.symm (⟨c + (ℓ + 1) * idx, hstep⟩ : Fin ((ℓ + 1) ^ (h + 1))) 0 =
      ⟨c, hc⟩ := Fin.ext <| by
    simp [finFunctionFinEquiv_symm_apply_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hsucc (r : Fin h) :
      finFunctionFinEquiv.symm (⟨c + (ℓ + 1) * idx, hstep⟩ : Fin ((ℓ + 1) ^ (h + 1))) r.succ =
        finFunctionFinEquiv.symm (⟨idx, hidx⟩ : Fin ((ℓ + 1) ^ h)) r := Fin.ext <| by
    simp [finFunctionFinEquiv_symm_apply_val, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.succ_pos ℓ), Nat.div_eq_of_lt hc]
  simp [tensorPow, Fin.prod_univ_succ, h0, hsucc]

private theorem eval_linFormRawTermsAux_step {n ℓ p : ℕ} [NeZero p]
    (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) (b : Fin n → ZMod p) (s : Fin ℓ → ZMod p)
    (h i : ℕ) (hiLt : i < n) (u : RawLinTerm) (huLt : u.privIdx < (ℓ + 1) ^ h) :
    ((((List.range ℓ).map fun c =>
        RawLinTerm.mk (((p - ((matrixToNatRows A).getD i []).getD c 0 % p) % p * u.coeff) % p)
          u.pubVars (c + (ℓ + 1) * u.privIdx)) ++
        [RawLinTerm.mk u.coeff (i :: u.pubVars) (ℓ + (ℓ + 1) * u.privIdx)]).map
      (evalLinFormTerm b s (h + 1))).sum =
    (b - A *ᵥ s) ⟨i, hiLt⟩ * evalLinFormTerm b s h u := by
  have hrow (c : Fin ℓ) :
      (((p - ((matrixToNatRows A).getD i []).getD c.val 0 % p) % p : ℕ) : ZMod p) =
        -A ⟨i, hiLt⟩ c := by
    have hv : ((matrixToNatRows A).getD i []).getD c.val 0 = (A ⟨i, hiLt⟩ c).val := by
      simp [matrixToNatRows, List.getD_eq_getElem?_getD, hiLt, c.isLt]
    have hltp : (A ⟨i, hiLt⟩ c).val < p := ZMod.val_lt _
    rw [hv, Nat.mod_eq_of_lt hltp, ZMod.natCast_mod, Nat.cast_sub hltp.le, ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_sub]
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.map_map,
    Function.comp_def, List.sum_map_range]
  have hlastIdx : ℓ + (ℓ + 1) * u.privIdx < (ℓ + 1) ^ (h + 1) := by
    rw [pow_succ']
    nlinarith
  have hlast : evalLinFormTerm b s (h + 1) ⟨u.coeff, i :: u.pubVars, ℓ + (ℓ + 1) * u.privIdx⟩ =
      b ⟨i, hiLt⟩ * evalLinFormTerm b s h u := by
    simp only [evalLinFormTerm, dite_eq_left hlastIdx, dite_eq_left huLt, List.map_cons,
      List.prod_cons, dite_eq_left hiLt]
    rw [tensorPow_finFunctionFinEquiv_step s h ℓ u.privIdx (Nat.lt_succ_self ℓ) huLt hlastIdx]
    simp only [sBar, show (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) = Fin.last ℓ from rfl,
      Fin.snoc_last, one_mul]
    ring
  have hhead : ∑ c : Fin ℓ, evalLinFormTerm b s (h + 1)
        ⟨((p - ((matrixToNatRows A).getD i []).getD c.val 0 % p) % p * u.coeff) % p,
          u.pubVars, c.val + (ℓ + 1) * u.privIdx⟩ =
      (-(A *ᵥ s) ⟨i, hiLt⟩) * evalLinFormTerm b s h u := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hidx : c.val + (ℓ + 1) * u.privIdx < (ℓ + 1) ^ (h + 1) := by
      have := c.isLt
      rw [pow_succ']
      nlinarith
    simp only [evalLinFormTerm, dite_eq_left hidx, dite_eq_left huLt, ZMod.natCast_mod,
      Nat.cast_mul, hrow c]
    rw [tensorPow_finFunctionFinEquiv_step s h c.val u.privIdx
      (c.isLt.trans (Nat.lt_succ_self ℓ)) huLt hidx]
    simp only [sBar, show (⟨c.val, c.isLt.trans (Nat.lt_succ_self ℓ)⟩ : Fin (ℓ + 1)) =
      c.castSucc from rfl, Fin.snoc_castSucc]
    ring
  rw [hlast, hhead, Pi.sub_apply]
  ring

private theorem eval_linFormRawTermsAux {n ℓ p : ℕ} [NeZero p]
    (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) (b : Fin n → ZMod p) (s : Fin ℓ → ZMod p) :
    ∀ (h : ℕ) (L : List ℕ), L.length ≤ h → (∀ i ∈ L, i < n) →
      ((linFormRawTermsAux p ℓ (matrixToNatRows A) h L).map (evalLinFormTerm b s h)).sum =
        (L.map fun i => if hi : i < n then (b - A *ᵥ s) ⟨i, hi⟩ else 1).prod
  | 0, [], _, _ => by simp [linFormRawTermsAux, evalLinFormTerm, tensorPow]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | h + 1, [], _, _ => by
    have ih := eval_linFormRawTermsAux A b s h [] (Nat.zero_le h) (by simp)
    simp only [linFormRawTermsAux, List.tail_nil, List.map_map, Function.comp_def, List.map_nil,
      List.prod_nil] at ih ⊢
    refine (congrArg List.sum (List.map_congr_left fun u hu => ?_)).trans ih
    obtain ⟨-, -, huLt⟩ := linFormRawTermsAux_spec (n := n) (matrixToNatRows A) h [] (by simp) u hu
    have hidxLt : ℓ + (ℓ + 1) * u.privIdx < (ℓ + 1) ^ (h + 1) := by
      rw [pow_succ']
      nlinarith
    simp only [evalLinFormTerm, dite_eq_left huLt, dite_eq_left hidxLt]
    rw [tensorPow_finFunctionFinEquiv_step s h ℓ u.privIdx (Nat.lt_succ_self ℓ) huLt hidxLt]
    simp only [sBar, show (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) = Fin.last ℓ from rfl,
      Fin.snoc_last, one_mul]
  | h + 1, i :: rest, hlen, hL => by
    have hiLt : i < n := hL i List.mem_cons_self
    have hrest : ∀ a ∈ rest, a < n := fun a ha => hL a (List.mem_cons_of_mem i ha)
    have ih := eval_linFormRawTermsAux A b s h rest (by simpa using hlen) hrest
    simp only [linFormRawTermsAux, List.tail_cons, List.map_cons, List.prod_cons, dite_eq_left hiLt]
    rw [List.sum_map_flatMap, ← ih, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    obtain ⟨-, -, huLt⟩ := linFormRawTermsAux_spec (matrixToNatRows A) h rest hrest u hu
    exact eval_linFormRawTermsAux_step A b s h i hiLt u huLt

/-- Computable bucket load count `|{j < m | φList[j] % B = i}|`. -/
@[expose] def bucketFiberCountNat (m B : ℕ) (φList : List ℕ) (i : ℕ) : ℕ :=
  ((List.range m).filter fun j => φList.getD j 0 % B == i).length

/-- Computable capacity predicate matching `UnderCapacity φ P.capacity`. -/
@[expose] def underCapacityNat (P : BucketParams) (φList : List ℕ) : Bool :=
  (List.range P.numBuckets).all fun i =>
    decide (bucketFiberCountNat P.outLen P.numBuckets φList i ≤ P.capacity)

/-- Computable in-bucket rank matching `bucketRank φ j`. -/
@[expose] def bucketRankNat (B : ℕ) (φList : List ℕ) (j : ℕ) : ℕ :=
  let bkt := φList.getD j 0 % B
  ((List.range j).filter fun j' => φList.getD j' 0 % B == bkt).length

/-- Computable canonical slot `(row, col)` matching `canonicalSlot (s := P.matDim) φ j`. -/
@[expose] def canonicalSlotNat (P : BucketParams) (φList : List ℕ) (j : ℕ) : ℕ × ℕ :=
  if underCapacityNat P φList then
    let r := bucketRankNat P.numBuckets φList j
    (r / P.matDim, r % P.matDim)
  else (0, 0)

private theorem bucketFiberCountNat_eq {m B : ℕ} (φ : Fin m → Fin B) (i : Fin B) :
    bucketFiberCountNat m B (finVecToNatList φ) i.val = (bucketFiber φ i).card := by
  dsimp only [bucketFiberCountNat, finVecToNatList, bucketFiber]
  rw [← List.countP_eq_length_filter, List.countP_range_eq_card_filter]
  congr 1
  ext j
  simp [List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt (φ j).isLt, Fin.ext_iff]

/-- `underCapacityNat P (finVecToNatList φ)` agrees with `decide (UnderCapacity φ P.capacity)`. -/
theorem underCapacityNat_eq (P : BucketParams) (φ : Fin P.outLen → Fin P.numBuckets) :
    underCapacityNat P (finVecToNatList φ) = decide (UnderCapacity φ P.capacity) := by
  rw [underCapacityNat, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall i
    have hi := hall i.val (List.mem_range.mpr i.isLt)
    simpa only [bucketFiberCountNat_eq, decide_eq_true_eq] using hi
  · intro hcap i hi
    have hiLt := List.mem_range.mp hi
    simpa only [bucketFiberCountNat_eq φ ⟨i, hiLt⟩, decide_eq_true_eq] using hcap ⟨i, hiLt⟩

/-- `bucketRankNat P.numBuckets (finVecToNatList φ) j.val` equals `bucketRank φ j`. -/
theorem bucketRankNat_eq {m B : ℕ} (φ : Fin m → Fin B) (j : Fin m) :
    bucketRankNat B (finVecToNatList φ) j.val = bucketRank φ j := by
  dsimp only [bucketRankNat, finVecToNatList, bucketRank]
  have hmodj : (List.ofFn fun k => (φ k).val).getD j.val 0 % B = (φ j).val := by
    simp [List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  rw [hmodj, ← List.countP_eq_length_filter, List.countP_range_eq_card_filter]
  refine Finset.card_bij (fun a _ => ⟨a.val, a.isLt.trans j.isLt⟩)
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, a.isLt.trans j.isLt, ↓reduceDIte, Option.getD_some,
        Nat.mod_eq_of_lt (φ ⟨a.val, a.isLt.trans j.isLt⟩).isLt, beq_iff_eq] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt, Fin.ext ha⟩)
    (fun _ _ _ _ eq => Fin.ext (Fin.mk.inj eq))
    (fun j' hj' => by
      obtain ⟨-, hlt, hφ⟩ := Finset.mem_filter.mp hj'
      exact ⟨⟨j'.val, hlt⟩, by
        simp [List.getD_eq_getElem?_getD, j'.isLt, hφ, Nat.mod_eq_of_lt (φ j).isLt], rfl⟩)

/-- `canonicalSlotNat P (finVecToNatList φ) j.val` agrees identically with `canonicalSlot`. -/
theorem canonicalSlotNat_eq (P : BucketParams) [NeZero P.matDim]
    (φ : Fin P.outLen → Fin P.numBuckets) (j : Fin P.outLen) :
    canonicalSlotNat P (finVecToNatList φ) j.val =
      ((canonicalSlot (s := P.matDim) φ j).1.val, (canonicalSlot (s := P.matDim) φ j).2.val) := by
  dsimp only [canonicalSlotNat, canonicalSlot]
  rw [underCapacityNat_eq, BucketParams.capacity, bucketRankNat_eq]
  by_cases h : UnderCapacity φ (P.matDim * P.matDim) <;> simp [h]

private theorem canonicalSlotNat_lt (P : BucketParams) [NeZero P.numBuckets] [NeZero P.matDim]
    (φList : List ℕ) {j : ℕ} (hj : j < P.outLen) :
    (canonicalSlotNat P φList j).1 < P.matDim ∧ (canonicalSlotNat P φList j).2 < P.matDim := by
  have hbkt : φList.getD j 0 % P.numBuckets < P.numBuckets :=
    Nat.mod_lt _ (NeZero.pos P.numBuckets)
  dsimp only [canonicalSlotNat]
  split_ifs with hcap
  · have hbc : bucketRankNat P.numBuckets φList j < P.capacity := by
      have hall := List.all_eq_true.mp hcap (φList.getD j 0 % P.numBuckets)
        (List.mem_range.mpr hbkt)
      rw [decide_eq_true_eq] at hall
      have hsub : ((List.range j).filter fun j' =>
          φList.getD j' 0 % P.numBuckets == φList.getD j 0 % P.numBuckets).length <
          bucketFiberCountNat P.outLen P.numBuckets φList (φList.getD j 0 % P.numBuckets) := by
        dsimp only [bucketFiberCountNat]
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
          ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
        · have hf := List.mem_filter.mp (List.mem_toFinset.mp hx)
          exact List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_range.mpr ((List.mem_range.mp hf.1).trans hj), hf.2⟩)
        · have hj2 : j ∈ ((List.range P.outLen).filter fun j' =>
              φList.getD j' 0 % P.numBuckets == φList.getD j 0 % P.numBuckets).toFinset :=
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp⟩)
          exact (lt_irrefl j) (List.mem_range.mp
            (List.mem_filter.mp (List.mem_toFinset.mp (hsub hj2))).1)
      exact hsub.trans_le hall
    exact ⟨Nat.div_lt_of_lt_mul (by
        rw [mul_comm]
        exact hbc),
      Nat.mod_lt _ (NeZero.pos P.matDim)⟩
  · exact ⟨NeZero.pos P.matDim, NeZero.pos P.matDim⟩

/-- Explicit bidegree-`(G.zDegree + 1, 2)` sparse term list for output coordinate `j` of `G^(3)`. -/
@[expose] def evalG3TermsCoord (G : PRG.NC0PRGFamily) (p n ℓ : ℕ) (P : BucketParams)
    (aRows : List (List ℕ)) (φList : List ℕ) (j : ℕ) : List (SparseTerm p) :=
  let h := halfDeg G.zDegree
  let g1Terms := (activeMonomials G n j).flatMap fun m =>
    let cMod := modDiff p m.posCount m.negCount
    let L1 := linFormRawTermsAux p ℓ aRows h (m.vars.take h)
    let L2 := linFormRawTermsAux p ℓ aRows h (m.vars.drop h)
    L1.flatMap fun t1 => L2.map fun t2 =>
      ⟨(((cMod * t1.coeff) % p * t2.coeff) % p : ZMod p),
        n :: (t1.pubVars ++ t2.pubVars), [t1.privIdx, t2.privIdx]⟩
  let slot := canonicalSlotNat P φList j
  let bkt := φList.getD j 0 % P.numBuckets
  let tLen := (ℓ + 1) ^ h
  let uLen := P.numBuckets * P.matDim * P.rankCap
  let g2Terms := (List.range P.rankCap).map fun a =>
    ⟨(1 : ZMod p), [n],
      [tLen + (bkt * P.matDim + slot.1) * P.rankCap + a,
       tLen + uLen + (bkt * P.rankCap + a) * P.matDim + slot.2]⟩
  g1Terms ++ g2Terms

/-- Full list of sparse polynomials `Q_I` emitted by `HasArithNC0Deg2.genPoly` for all
`P.outLen` coordinates. -/
@[expose] def evalG3Terms (G : PRG.NC0PRGFamily) (p n ℓ : ℕ) (P : BucketParams)
    (aRows : List (List ℕ)) (φList : List ℕ) : List (List (SparseTerm p)) :=
  (List.range P.outLen).map (evalG3TermsCoord G p n ℓ P aRows φList)

/-- `evalG3Terms` emits exactly `P.outLen` coordinate polynomials. -/
@[simp, scoped grind =]
theorem length_evalG3Terms (G : PRG.NC0PRGFamily) (p n ℓ : ℕ) (P : BucketParams)
    (aRows : List (List ℕ)) (φList : List ℕ) :
    (evalG3Terms G p n ℓ P aRows φList).length = P.outLen := by
  simp [evalG3Terms]

/-- Every term emitted by `evalG3Terms` uses in-range variable indices and has bidegree at most
`(G.zDegree + 1, 2)`. -/
theorem evalG3Terms_valid (G : PRG.NC0PRGFamily) {p n ℓ : ℕ} (P : BucketParams)
    [NeZero P.numBuckets] [NeZero P.matDim] (aRows : List (List ℕ)) (φList : List ℕ)
    {q : List (SparseTerm p)} (hq : q ∈ evalG3Terms G p n ℓ P aRows φList)
    {t : SparseTerm p} (ht : t ∈ q) :
    (∀ i ∈ t.pubVars, i < n + 1) ∧ (∀ k ∈ t.privVars, k < privLenOf (halfDeg G.zDegree) ℓ P) ∧
      t.pubVars.length ≤ G.zDegree + 1 ∧ t.privVars.length ≤ 2 := by
  simp only [evalG3Terms, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  simp only [evalG3TermsCoord, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range] at ht
  rcases ht with ⟨m, hm, t1, ht1, t2, ht2, rfl⟩ | ⟨a, ha, rfl⟩
  · obtain ⟨hmlen, -, hmLt, -⟩ := activeMonomials_mem_spec G n j hm
    obtain ⟨hv1, hl1, hi1⟩ := linFormRawTermsAux_spec aRows (halfDeg G.zDegree)
      (m.vars.take (halfDeg G.zDegree)) (fun i hi => hmLt i (List.mem_of_mem_take hi)) t1 ht1
    obtain ⟨hv2, hl2, hi2⟩ := linFormRawTermsAux_spec aRows (halfDeg G.zDegree)
      (m.vars.drop (halfDeg G.zDegree)) (fun i hi => hmLt i (List.mem_of_mem_drop hi)) t2 ht2
    have hsumLen : (m.vars.take (halfDeg G.zDegree)).length +
        (m.vars.drop (halfDeg G.zDegree)).length = m.vars.length := by
      rw [← List.length_append, List.take_append_drop]
    refine ⟨fun i hi => ?_, fun k hk => ?_, ?_, by simp⟩
    · rcases List.mem_cons.mp hi with rfl | hmem
      · exact Nat.lt_succ_self _
      · rcases List.mem_append.mp hmem with h1 | h2
        · exact (hv1 i h1).trans (Nat.lt_succ_self n)
        · exact (hv2 i h2).trans (Nat.lt_succ_self n)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> dsimp only [privLenOf] <;> omega
    · simp only [List.length_cons, List.length_append]
      omega
  · have hbkt : φList.getD j 0 % P.numBuckets < P.numBuckets :=
      Nat.mod_lt _ (NeZero.pos P.numBuckets)
    have hslot := canonicalSlotNat_lt P φList hj
    have huLt : (φList.getD j 0 % P.numBuckets * P.matDim + (canonicalSlotNat P φList j).1) *
        P.rankCap + a < P.numBuckets * P.matDim * P.rankCap := by
      have hlt := (finProdFinEquiv
        (finProdFinEquiv ((⟨_, hbkt⟩ : Fin P.numBuckets), (⟨_, hslot.1⟩ : Fin P.matDim)),
          (⟨a, ha⟩ : Fin P.rankCap))).isLt
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using hlt
    have hvLt : (φList.getD j 0 % P.numBuckets * P.rankCap + a) * P.matDim +
        (canonicalSlotNat P φList j).2 < P.numBuckets * P.rankCap * P.matDim := by
      have hlt := (finProdFinEquiv
        (finProdFinEquiv ((⟨_, hbkt⟩ : Fin P.numBuckets), (⟨a, ha⟩ : Fin P.rankCap)),
          (⟨_, hslot.2⟩ : Fin P.matDim))).isLt
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using hlt
    refine ⟨by simp, fun k hk => ?_, by simp, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> dsimp only [privLenOf] <;> omega

/-- Deterministic JLS21 `sPRG` evaluator `Eval'(I, P, S)` defined directly via `evalG3Terms`. -/
@[expose] noncomputable def evalG3 (G : PRG.NC0PRGFamily) {n ℓ p : ℕ} (P : BucketParams)
    (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) (φ : Fin P.outLen → Fin P.numBuckets)
    (pub : Fin (n + 1) → ZMod p)
    (priv : Fin (privLenOf (halfDeg G.zDegree) ℓ P) → ZMod p) : Fin P.outLen → ZMod p :=
  fun j =>
    MvPolynomial.eval (Sum.elim pub priv)
      (sparsePolyToMvPoly (n + 1) (privLenOf (halfDeg G.zDegree) ℓ P)
        ((evalG3Terms G p n ℓ P (matrixToNatRows A) (finVecToNatList φ)).getD j.val []))

private theorem eval_g1Monomial_honest (G : PRG.NC0PRGFamily) {n ℓ p : ℕ} [NeZero p]
    (P : BucketParams) (A : Matrix (Fin n) (Fin ℓ) (ZMod p)) (b : Fin n → ZMod p)
    (flag : ZMod p) (s : Fin ℓ → ZMod p)
    (U : Fin P.numBuckets → Matrix (Fin P.matDim) (Fin P.rankCap) (ZMod p))
    (V : Fin P.numBuckets → Matrix (Fin P.rankCap) (Fin P.matDim) (ZMod p))
    {m : MobiusTerm} (hmlen : m.vars.length ≤ G.zDegree) (hmLt : ∀ i ∈ m.vars, i < n) :
    let h := halfDeg G.zDegree
    let priv := privPack (tensorPow h (sBar s)) U V
    let pub : Fin (n + 1) → ZMod p := Fin.snoc b flag
    ((((linFormRawTermsAux p ℓ (matrixToNatRows A) h (m.vars.take h)).flatMap fun t1 =>
        (linFormRawTermsAux p ℓ (matrixToNatRows A) h (m.vars.drop h)).map fun t2 =>
          (⟨(((modDiff p m.posCount m.negCount * t1.coeff) % p * t2.coeff) % p : ZMod p),
            n :: (t1.pubVars ++ t2.pubVars), [t1.privIdx, t2.privIdx]⟩ : SparseTerm p)).map
        (evalSparseTermAt pub priv)).sum) =
      flag * (((m.posCount : ZMod p) - (m.negCount : ZMod p)) *
        (m.vars.map fun i => if hi : i < n then (b - A *ᵥ s) ⟨i, hi⟩ else 1).prod) := by
  intro h priv pub
  have htakeLt : ∀ i ∈ m.vars.take h, i < n := fun i hi => hmLt i (List.mem_of_mem_take hi)
  have hdropLt : ∀ i ∈ m.vars.drop h, i < n := fun i hi => hmLt i (List.mem_of_mem_drop hi)
  have hdropLen : (m.vars.drop h).length ≤ h := by
    have := le_two_mul_halfDeg G.zDegree
    rw [List.length_drop]
    omega
  have htermProd (t : RawLinTerm) (hv : ∀ i ∈ t.pubVars, i < n) :
      (t.pubVars.map fun i => if hi : i < n + 1 then pub ⟨i, hi⟩ else 1).prod =
        (t.pubVars.map fun i => if hi : i < n then b ⟨i, hi⟩ else 1).prod :=
    congrArg List.prod (List.map_congr_left fun i hi => by
      have hlt := hv i hi
      rw [dite_eq_left (hlt.trans (Nat.lt_succ_self n)), dite_eq_left hlt]
      exact Fin.snoc_castSucc (α := fun _ => ZMod p) flag b ⟨i, hlt⟩)
  have hprivTerm (t : RawLinTerm) (ht : t.privIdx < (ℓ + 1) ^ h) :
      (if hk : t.privIdx < privLenOf h ℓ P then priv ⟨t.privIdx, hk⟩ else 1) =
        tensorPow h (sBar s) (finFunctionFinEquiv.symm ⟨t.privIdx, ht⟩) := by
    rw [dite_eq_left (by
      dsimp only [privLenOf]
      omega)]
    exact privPack_tensor (tensorPow h (sBar s)) U V ⟨t.privIdx, ht⟩
  conv_rhs => rw [← List.take_append_drop h m.vars, List.map_append, List.prod_append]
  rw [← eval_linFormRawTermsAux A b s h _ (List.length_take_le h _) htakeLt,
    ← eval_linFormRawTermsAux A b s h _ hdropLen hdropLt, List.sum_map_flatMap,
    ← List.sum_map_mul_right, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t1 ht1 => ?_)
  obtain ⟨hv1, -, hi1⟩ := linFormRawTermsAux_spec (matrixToNatRows A) h _ htakeLt t1 ht1
  rw [List.map_map, Function.comp_def, ← mul_assoc, ← mul_assoc, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t2 ht2 => ?_)
  obtain ⟨hv2, -, hi2⟩ := linFormRawTermsAux_spec (matrixToNatRows A) h _ hdropLt t2 ht2
  simp only [evalSparseTermAt, evalLinFormTerm, List.map_cons, List.prod_cons, List.map_append,
    List.prod_append, List.map_nil, List.prod_nil, mul_one, dite_eq_left (Nat.lt_succ_self n),
    show pub ⟨n, Nat.lt_succ_self n⟩ = flag from Fin.snoc_last (α := fun _ => ZMod p) flag b,
    htermProd t1 hv1, htermProd t2 hv2, hprivTerm t1 hi1, hprivTerm t2 hi2, dite_eq_left hi1,
    dite_eq_left hi2, ZMod.natCast_mod, Nat.cast_mul, natCast_modDiff (NeZero.pos p)]
  ring

private theorem eval_g2Terms_honest (G : PRG.NC0PRGFamily) {n ℓ p : ℕ}
    (P : BucketParams) [NeZero P.matDim] (φ : Fin P.outLen → Fin P.numBuckets)
    (b : Fin n → ZMod p) (flag : ZMod p) (s : Fin ℓ → ZMod p)
    (U : Fin P.numBuckets → Matrix (Fin P.matDim) (Fin P.rankCap) (ZMod p))
    (V : Fin P.numBuckets → Matrix (Fin P.rankCap) (Fin P.matDim) (ZMod p)) (j : Fin P.outLen) :
    let h := halfDeg G.zDegree
    let pub : Fin (n + 1) → ZMod p := Fin.snoc b flag
    (((List.range P.rankCap).map fun a =>
        (⟨(1 : ZMod p), [n],
          [(ℓ + 1) ^ h + ((finVecToNatList φ).getD j.val 0 % P.numBuckets * P.matDim +
              (canonicalSlotNat P (finVecToNatList φ) j.val).1) * P.rankCap + a,
           (ℓ + 1) ^ h + P.numBuckets * P.matDim * P.rankCap +
              ((finVecToNatList φ).getD j.val 0 % P.numBuckets * P.rankCap + a) * P.matDim +
              (canonicalSlotNat P (finVecToNatList φ) j.val).2]⟩ : SparseTerm p)).map
      (evalSparseTermAt pub (privPack (tensorPow h (sBar s)) U V))).sum =
      flag * (U (φ j) * V (φ j)) (canonicalSlot (s := P.matDim) φ j).1
        (canonicalSlot (s := P.matDim) φ j).2 := by
  intro h pub
  have hbkt : (finVecToNatList φ).getD j.val 0 % P.numBuckets = (φ j).val := by
    simp [finVecToNatList, List.getD_eq_getElem?_getD, j.isLt, Nat.mod_eq_of_lt (φ j).isLt]
  rw [List.map_map, Function.comp_def, Matrix.mul_apply, Finset.mul_sum, List.sum_map_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hbkt, canonicalSlotNat_eq P φ j]
  let uIdx := finProdFinEquiv (finProdFinEquiv (φ j, (canonicalSlot (s := P.matDim) φ j).1), a)
  let vIdx := finProdFinEquiv (finProdFinEquiv (φ j, a), (canonicalSlot (s := P.matDim) φ j).2)
  have huLt : (ℓ + 1) ^ h + uIdx.val < privLenOf h ℓ P :=
    (Nat.add_lt_add_left uIdx.isLt _).trans_le (Nat.le_add_right _ _)
  have hvLt : (ℓ + 1) ^ h + P.numBuckets * P.matDim * P.rankCap + vIdx.val < privLenOf h ℓ P :=
    Nat.add_lt_add_left vIdx.isLt _
  simp only [evalSparseTermAt, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, one_mul,
    mul_one, dite_eq_left (Nat.lt_succ_self n),
    show pub ⟨n, Nat.lt_succ_self n⟩ = flag from Fin.snoc_last _ _,
    show (ℓ + 1) ^ h + ((φ j).val * P.matDim + (canonicalSlot (s := P.matDim) φ j).1.val) *
        P.rankCap + a.val = (ℓ + 1) ^ h + uIdx.val by
      simp only [uIdx, finProdFinEquiv_apply_val]
      ring,
    show (ℓ + 1) ^ h + P.numBuckets * P.matDim * P.rankCap +
        ((φ j).val * P.rankCap + a.val) * P.matDim + (canonicalSlot (s := P.matDim) φ j).2.val =
      (ℓ + 1) ^ h + P.numBuckets * P.matDim * P.rankCap + vIdx.val by
      simp only [vIdx, finProdFinEquiv_apply_val]
      ring,
    dite_eq_left huLt, dite_eq_left hvLt]
  rw [privPack_u (tensorPow h (sBar s)) U V, privPack_v (tensorPow h (sBar s)) U V]

/-- **Exact honest evaluation correctness**: when `b = A *ᵥ s + e + σ`, `flag = bucketFlag`,
`sHat = s̄^{⊗h}`, and `(U, V)` are the sparse rank-1 bucket factors on `flag = true` (else `0`),
`evalG3` outputs `flag * boolToZMod p (truncEval G n P.outLen σ j)` identically. -/
theorem evalG3_honest_eq (G : PRG.NC0PRGFamily) {n ℓ p : ℕ} [NeZero p] (P : BucketParams)
    [NeZero P.matDim] (A : Matrix (Fin n) (Fin ℓ) (ZMod p))
    (φ : Fin P.outLen → Fin P.numBuckets) (σ : BitString n) (s : Fin ℓ → ZMod p)
    (e : Fin n → ZMod p) (j : Fin P.outLen) :
    let h := halfDeg G.zDegree
    let b : Fin n → ZMod p := A *ᵥ s + e + fun i => boolToZMod p (σ i)
    let bad := badOutputs (fun k : Fin P.outLen => depVars G n k.val) e
    let flag := bucketFlag P φ bad
    let act : Fin P.outLen → Bool := fun k => decide (k ∈ bad)
    let corr : Fin P.outLen → ZMod p := fun k =>
      boolToZMod p (truncEval G n P.outLen σ k) - prgPolyEval G p n k.val (b - A *ᵥ s)
    let U := if flag then factorU (R := ZMod p) P.rankCap φ (canonicalSlot (s := P.matDim) φ) act
      else fun _ => 0
    let V := if flag then factorV P.rankCap φ (canonicalSlot (s := P.matDim) φ) act corr
      else fun _ => 0
    evalG3 G P A φ (Fin.snoc b (boolToZMod p flag))
      (privPack (tensorPow h (sBar s)) U V) j =
      if flag then boolToZMod p (truncEval G n P.outLen σ j) else 0 := by
  intro h b bad flag act corr U V
  have hget : (evalG3Terms G p n ℓ P (matrixToNatRows A) (finVecToNatList φ)).getD j.val [] =
      evalG3TermsCoord G p n ℓ P (matrixToNatRows A) (finVecToNatList φ) j.val := by
    simp [evalG3Terms, List.getD_eq_getElem?_getD, j.isLt]
  rw [evalG3, hget, eval_sparsePolyToMvPoly, evalG3TermsCoord, List.map_append, List.sum_append]
  have hg1 : (((activeMonomials G n j.val).flatMap fun m =>
        (linFormRawTermsAux p ℓ (matrixToNatRows A) h (m.vars.take h)).flatMap fun t1 =>
          (linFormRawTermsAux p ℓ (matrixToNatRows A) h (m.vars.drop h)).map fun t2 =>
            (⟨(((modDiff p m.posCount m.negCount * t1.coeff) % p * t2.coeff) % p : ZMod p),
              n :: (t1.pubVars ++ t2.pubVars), [t1.privIdx, t2.privIdx]⟩ : SparseTerm p)).map
        (evalSparseTermAt (Fin.snoc b (boolToZMod p flag))
          (privPack (tensorPow h (sBar s)) U V))).sum =
      boolToZMod p flag * prgPolyEval G p n j.val (b - A *ᵥ s) := by
    rw [prgPolyEval, ← List.sum_map_mul_left, List.sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    obtain ⟨hmlen, -, hmLt, -⟩ := activeMonomials_mem_spec G n j.val hm
    exact eval_g1Monomial_honest G P A b (boolToZMod p flag) s U V hmlen hmLt
  refine (congrArg₂ (· + ·) hg1 (eval_g2Terms_honest G P φ b (boolToZMod p flag) s U V j)).trans ?_
  cases hfl : flag with
  | false => simp [boolToZMod]
  | true =>
    obtain ⟨-, hcap, hrank⟩ := (bucketFlag_eq_true_iff P φ bad).mp hfl
    have hzero : ∀ k ∈ bucketFiber φ (φ j), act k = false → corr k = 0 := fun k _ hk => by
      have hnot : k ∉ bad := by simpa [act] using hk
      have heq : ∀ i ∈ depVars G n k.val, (b - A *ᵥ s) i = boolToZMod p (σ i) := fun i hi => by
        have hei : e i = 0 := by_contra fun hne => hnot ((mem_badOutputs _ e k).mpr ⟨i, hi, hne⟩)
        simp [b, hei]
      simp [corr, prgPolyEval_eq_of_eq_on_depVars G p n k.val heq, prgPolyEval_bool]
    have hcard : ((bucketFiber φ (φ j)).filter fun k => act k = true).card ≤ P.rankCap :=
      (Finset.ext fun _ => by simp [act] :
        (bucketFiber φ (φ j)).filter (fun k => act k = true) =
          bucketFiber φ (φ j) ∩ bad) ▸ hrank (φ j)
    simp only [boolToZMod_true, one_mul, U, V, hfl, ↓reduceIte,
      factorU_mul_factorV_entry_eq φ act corr j hcap hzero hcard, corr]
    ring

/-! ### 2. Dyadic LPN rounding, runtime-`(κ, n)` `JLS21SPRGParams`, and Claim 4.1 bounds -/

/-- Exact dyadic numerator `⌊(ℓ : ℝ) ^ (-δNum / δDen) * 2 ^ κ⌋₊` via `Nat.nthRoot`. -/
@[expose] def lpnNoiseNum (δNum δDen ℓ κ : ℕ) : ℕ :=
  if ℓ = 0 then 0 else Nat.nthRoot δDen (2 ^ (κ * δDen) / ℓ ^ δNum)

/-- `lpnNoiseNum` equals `⌊(lpnRate ℓ (δNum / δDen) : ℝ) * 2 ^ κ⌋₊` for `0 < δNum, δDen`. -/
theorem lpnNoiseNum_eq_floor {δNum δDen ℓ κ : ℕ} (hNum : 0 < δNum) (hDen : 0 < δDen) :
    lpnNoiseNum δNum δDen ℓ κ = ⌊(lpnRate ℓ ((δNum : ℝ) / δDen) : ℝ) * (2 : ℝ) ^ κ⌋₊ := by
  dsimp only [lpnNoiseNum]
  split_ifs with hℓ
  · subst hℓ
    simp [lpnRate_zero (div_pos (Nat.cast_pos.mpr hNum) (Nat.cast_pos.mpr hDen))]
  · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    set target := 2 ^ (κ * δDen) / ℓ ^ δNum
    have hlo : (Nat.nthRoot δDen target) ^ δDen ≤ target := Nat.pow_nthRoot_le (Or.inl hDen.ne')
    have hhi : target < (Nat.nthRoot δDen target + 1) ^ δDen :=
      Nat.lt_pow_nthRoot_add_one hDen.ne' target
    have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
    have hDenR : (0 : ℝ) < δDen := by exact_mod_cast hDen
    have hcast (x : ℝ) (hx : 0 ≤ x) :
        (x * (ℓ : ℝ) ^ ((δNum : ℝ) / δDen)) ^ (δDen : ℝ) = x ^ δDen * (ℓ : ℝ) ^ δNum := by
      rw [Real.mul_rpow hx (by positivity), ← Real.rpow_mul hℓR.le,
        div_mul_cancel₀ _ hDenR.ne', Real.rpow_natCast, Real.rpow_natCast]
    have h2 : ((2 : ℝ) ^ κ) ^ (δDen : ℝ) = (2 : ℝ) ^ (κ * δDen) := by
      rw [Real.rpow_natCast, ← pow_mul]
    rw [lpnRate, Real.coe_toNNReal _ (by positivity)]
    symm
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [Real.rpow_neg hℓR.le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      refine (Real.rpow_le_rpow_iff (by positivity) (by positivity) hDenR).mp ?_
      rw [hcast _ (by positivity), h2]
      exact_mod_cast (Nat.mul_le_mul_right _ hlo).trans (Nat.div_mul_le_self _ _)
    · rw [Real.rpow_neg hℓR.le, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      refine (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hDenR).mp ?_
      rw [hcast _ (by positivity), h2]
      exact_mod_cast Nat.lt_mul_of_div_lt hhi (Nat.pow_pos hℓpos)

/-- Framed encoding of `Fin m → Fin B` as a list of binary natural coordinates. -/
@[expose] def encFinNatVec (m B : ℕ) : (Fin m → Fin B) ↪ List Bool :=
  ⟨fun φ => encList encNat (List.ofFn fun j => (φ j).val), by
    intro φ₁ φ₂ h
    have hl := (encList encNat).injective h
    funext j
    have hj := congrArg (fun l : List ℕ => l.getD j.val 0) hl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some] at hj
    exact Fin.ext hj⟩

/-- Runtime-`(κ, n)` parameter bundle for the JLS21 Section 4 structured-seed PRG over
`ZMod (prime κ)`. -/
structure JLS21SPRGParams where
  /-- Prime modulus schedule `p(κ)`. -/
  prime : ℕ → ℕ
  /-- Primality of `prime κ`. -/
  [prime_fact : ∀ κ, Fact (Nat.Prime (prime κ))]
  /-- Uniform polynomial-time computation of binary `p(κ)`. -/
  prime_poly : ComputableInPolyTime prime encUnary encNat
  /-- Underlying `NC⁰` Boolean PRG family `G`. -/
  prg : PRG.NC0PRGFamily
  /-- Rational LPN sparsity numerator `δNum > 0`. -/
  δNum : ℕ
  /-- Rational LPN sparsity denominator `δDen > δNum`. -/
  δDen : ℕ
  /-- Positivity of `δNum`. -/
  hδNum : 0 < δNum
  /-- Strict upper bound `δ = δNum / δDen < 1`. -/
  hδLt : δNum < δDen
  /-- Integer-root exponent `q` for bucket scale `L = max 1 (Nat.nthRoot q ℓ)` (`3 ≤ q` follows
  from `hδLt` and `hroot_rate`). -/
  rootExp : ℕ
  /-- `2 / q ≤ δ`, ensuring `L ^ 2 * ℓ ^ (-δ) ≤ 1` for Claim 4.4 (and `3 ≤ q`). -/
  hroot_rate : 2 * δDen ≤ rootExp * δNum
  /-- Rational stretch denominator `v` for truncated output
  `m = Nat.nthRoot v (n_prg ^ (v + 1))`. -/
  stretchDen : ℕ
  /-- `v ≥ halfDeg prg.zDegree * rootExp + 1` ensures `m / L = O(n_prg)` (`HasLinearSeedLen`). -/
  hstretchDen_ge : halfDeg prg.zDegree * rootExp + 1 ≤ stretchDen
  /-- `1 + 1 / v < prg.stretchExp` ensures `Nat.nthRoot v (x ^ (v + 1)) ≤ prg.outLen x`
  eventually. -/
  hstretchDen_lt : (1 : ℝ) + 1 / (stretchDen : ℝ) < prg.stretchExp

attribute [instance] JLS21SPRGParams.prime_fact

/-- Valid bucket-root and stretch-denominator exponents `(rootExp, stretchDen)` always exist for
any prime schedule, `NC⁰` PRG family, and rational LPN sparsity `δ = δNum / δDen ∈ (0, 1)`. -/
theorem exists_jls21SPRGParams (prime : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (prime κ))]
    (prime_poly : ComputableInPolyTime prime encUnary encNat) (prg : PRG.NC0PRGFamily)
    {δNum δDen : ℕ} (hδNum : 0 < δNum) (hδLt : δNum < δDen) :
    Nonempty { P : JLS21SPRGParams // P.prime = prime ∧ P.prg = prg ∧
      P.δNum = δNum ∧ P.δDen = δDen } := by
  let q := 2 * δDen
  have hqRate : 2 * δDen ≤ q * δNum := Nat.le_mul_of_pos_right q hδNum
  obtain ⟨v₀, hv₀⟩ := exists_nat_gt (1 / (prg.stretchExp - 1))
  let v := max (halfDeg prg.zDegree * q + 1) v₀
  have hvPos : (0 : ℝ) < v := by
    have : 0 < v := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
    exact_mod_cast this
  have hsub : 0 < prg.stretchExp - 1 := sub_pos.mpr prg.stretch_gt_one
  have hvLt : (1 : ℝ) + 1 / (v : ℝ) < prg.stretchExp := by
    have hvGt : 1 / (prg.stretchExp - 1) < (v : ℝ) :=
      hv₀.trans_le (by exact_mod_cast le_max_right _ v₀)
    have h1 : 1 / (v : ℝ) < prg.stretchExp - 1 :=
      (div_lt_iff₀ hvPos).mpr (by linarith [(div_lt_iff₀ hsub).mp hvGt])
    linarith
  exact ⟨⟨⟨prime, prime_poly, prg, δNum, δDen, hδNum, hδLt, q, hqRate, v,
    le_max_left _ _, hvLt⟩, rfl, rfl, rfl, rfl⟩⟩

namespace JLS21SPRGParams
variable (P : JLS21SPRGParams)

/-- Real LPN sparsity exponent `δ = δNum / δDen ∈ (0, 1)`. -/
@[expose] noncomputable def delta : ℝ := (P.δNum : ℝ) / P.δDen

/-- `0 < P.delta`. -/
theorem delta_pos : 0 < P.delta :=
  div_pos (by exact_mod_cast P.hδNum) (by exact_mod_cast P.hδNum.trans P.hδLt)

/-- `P.delta < 1`. -/
theorem delta_lt_one : P.delta < 1 :=
  (div_lt_one (by exact_mod_cast P.hδNum.trans P.hδLt)).mpr (by exact_mod_cast P.hδLt)

/-- Runtime LPN secret dimension `ℓ(κ, n) = Nat.nthRoot h n + (κ + 2) ^ (7 * q)`. -/
@[expose] def secDim (κ n : ℕ) : ℕ :=
  Nat.nthRoot (halfDeg P.prg.zDegree) n + (κ + 2) ^ (7 * P.rootExp)

/-- Runtime LPN sample count / `NC⁰` PRG seed length `n_prg(κ, n) = secDim(κ, n) ^ h`. -/
@[expose] def sampleLen (κ n : ℕ) : ℕ :=
  (P.secDim κ n) ^ halfDeg P.prg.zDegree

/-- Runtime truncated `sPRG` output length `m(κ, n) = Nat.nthRoot v (n_prg(κ, n) ^ (v + 1))`. -/
@[expose] def outLen (κ n : ℕ) : ℕ :=
  Nat.nthRoot P.stretchDen ((P.sampleLen κ n) ^ (P.stretchDen + 1))

/-- Bucket parameters at runtime `(κ, n)`. -/
@[expose] def bucketParams (κ n : ℕ) : BucketParams :=
  jlsBucketParams P.rootExp (P.outLen κ n) (P.secDim κ n) κ

instance instNeZeroBucketParamsNumBuckets (κ n : ℕ) : NeZero (P.bucketParams κ n).numBuckets :=
  instNeZeroJlsBucketParamsNumBuckets P.rootExp (P.outLen κ n) (P.secDim κ n) κ

instance instNeZeroBucketParamsMatDim (κ n : ℕ) : NeZero (P.bucketParams κ n).matDim :=
  instNeZeroJlsBucketParamsMatDim P.rootExp (P.outLen κ n) (P.secDim κ n) κ

/-- Function index `I = (A, φ)` at runtime `(κ, n)`. -/
structure Index (P : JLS21SPRGParams) (κ n : ℕ) where
  /-- Public LPN matrix `A ∈ (ZMod (P.prime κ))^{n_prg × ℓ}`. -/
  matrix : Matrix (Fin (P.sampleLen κ n)) (Fin (P.secDim κ n)) (ZMod (P.prime κ))
  /-- Bucket hash assignment `φ : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets`. -/
  bucketMap : Fin (P.outLen κ n) → Fin (P.bucketParams κ n).numBuckets

/-- Framed binary encoding of `JLS21SPRGParams.Index` (`PrimeLWE.encMatrix` and `encFinNatVec`). -/
enc_structure encIndex (P : JLS21SPRGParams) (κ : ℕ) (n : ℕ) : Index P κ n where
  matrix : (PrimeLWE.encMatrix (P.sampleLen κ n) (P.secDim κ n) (P.prime κ)),
  bucketMap : (encFinNatVec (P.outLen κ n) (P.bucketParams κ n).numBuckets)

/-- Public seed length `|P| = sampleLen κ n + 1`. -/
@[expose] def pubLen (κ n : ℕ) : ℕ := P.sampleLen κ n + 1

/-- Private seed length `|S| = (ℓ + 1) ^ h + 2 * B * s * t`. -/
@[expose] def privLen (κ n : ℕ) : ℕ :=
  privLenOf (halfDeg P.prg.zDegree) (P.secDim κ n) (P.bucketParams κ n)

/-- Helper converting a flat `List ℕ` into a matrix over `ZMod p`. -/
@[expose] def flatToMatrix (rows cols p : ℕ) (xs : List ℕ) :
    Matrix (Fin rows) (Fin cols) (ZMod p) :=
  Matrix.of fun i c => ((xs.getD (i.val * cols + c.val) 0 : ℕ) : ZMod p)

/-- Helper converting a `List ℕ` into a `Fin m → Fin B` bucket map. -/
@[expose] def listToFinVec (m B : ℕ) [NeZero B] (xs : List ℕ) : Fin m → Fin B :=
  fun j => ⟨xs.getD j.val 0 % B, Nat.mod_lt _ (NeZero.pos B)⟩

/-- Helper converting a `List ℕ` into a `Fin k → ZMod p` vector. -/
@[expose] def listToZModVec (k p : ℕ) (xs : List ℕ) : Fin k → ZMod p :=
  fun i => ((xs.getD i.val 0 : ℕ) : ZMod p)

/-- `ProbComp` index sampler `IdSamp'(1^κ, 1^n)` drawing approximate uniform `(A, φ)`; its
`IsPPTOn` certificate is proved in the downstream sampling module. -/
@[expose] noncomputable def idSamp (κ n : ℕ) : ProbComp (P.Index κ n) := do
  let flatA ← OracleComp.replicate (P.sampleLen κ n * P.secDim κ n)
    (sampleModNat ((P.prime κ).size + κ) (P.prime κ))
  let flatPhi ← OracleComp.replicate (P.outLen κ n)
    (sampleModNat ((P.bucketParams κ n).numBuckets.size + κ) (P.bucketParams κ n).numBuckets)
  return ⟨flatToMatrix (P.sampleLen κ n) (P.secDim κ n) (P.prime κ) flatA,
    listToFinVec (P.outLen κ n) (P.bucketParams κ n).numBuckets flatPhi⟩

/-- Deterministic seed-assembly helper mapping `(I, σ, s, e)` to `SeedPair`. -/
@[expose] noncomputable def assembleSeeds (κ n : ℕ) (idx : P.Index κ n)
    (σ : BitString (P.sampleLen κ n)) (s : Fin (P.secDim κ n) → ZMod (P.prime κ))
    (e : Fin (P.sampleLen κ n) → ZMod (P.prime κ)) :
    SeedPair (P.pubLen κ n) (P.privLen κ n) (P.prime κ) :=
  let h := halfDeg P.prg.zDegree
  let bp := P.bucketParams κ n
  let b : Fin (P.sampleLen κ n) → ZMod (P.prime κ) :=
    idx.matrix *ᵥ s + e + fun i => boolToZMod (P.prime κ) (σ i)
  let bad := badOutputs (fun j : Fin bp.outLen => depVars P.prg (P.sampleLen κ n) j.val) e
  let flag := bucketFlag bp idx.bucketMap bad
  let act : Fin bp.outLen → Bool := fun j => decide (j ∈ bad)
  let corr : Fin bp.outLen → ZMod (P.prime κ) := fun j =>
    boolToZMod (P.prime κ) (truncEval P.prg (P.sampleLen κ n) bp.outLen σ j) -
      prgPolyEval P.prg (P.prime κ) (P.sampleLen κ n) j.val (b - idx.matrix *ᵥ s)
  let U := if flag then factorU (R := ZMod (P.prime κ)) bp.rankCap idx.bucketMap
      (canonicalSlot (s := bp.matDim) idx.bucketMap) act else fun _ => 0
  let V := if flag then factorV bp.rankCap idx.bucketMap
      (canonicalSlot (s := bp.matDim) idx.bucketMap) act corr else fun _ => 0
  ⟨Fin.snoc b (boolToZMod (P.prime κ) flag), privPack (tensorPow h (sBar s)) U V⟩

/-- `ProbComp` joint seed sampler `SdSamp'(1^κ, 1^n, I)` drawing `(σ, s, e)` and assembling
`(P, S)`; its `IsPPTOn` certificate is proved in the downstream sampling module. -/
@[expose] noncomputable def sdSamp (κ n : ℕ) (idx : P.Index κ n) :
    ProbComp (SeedPair (P.pubLen κ n) (P.privLen κ n) (P.prime κ)) := do
  let σList ← BitString.sampleList (P.sampleLen κ n)
  let sList ← OracleComp.replicate (P.secDim κ n) (sampleModNat ((P.prime κ).size + κ) (P.prime κ))
  let eList ← OracleComp.replicate (P.sampleLen κ n)
    (sampleBernoulliFieldNoiseNat κ (lpnNoiseNum P.δNum P.δDen (P.secDim κ n) κ)
      ((P.prime κ).size + κ) (P.prime κ))
  return P.assembleSeeds κ n idx (BitString.ofList (P.sampleLen κ n) σList)
    (listToZModVec (P.secDim κ n) (P.prime κ) sList)
    (listToZModVec (P.sampleLen κ n) (P.prime κ) eList)

/-- Deterministic sparse polynomial generator `genPoly` emitting `Q_I` for `HasArithNC0Deg2`. -/
@[expose] def genPoly (p : SPRGParam) (idx : P.Index p.secParam p.seedParam) :
    List (List (SparseTerm (P.prime p.secParam))) :=
  evalG3Terms P.prg (P.prime p.secParam) (P.sampleLen p.secParam p.seedParam)
    (P.secDim p.secParam p.seedParam) (P.bucketParams p.secParam p.seedParam)
    (matrixToNatRows idx.matrix) (finVecToNatList idx.bucketMap)

/-- Deterministic JLS21 `sPRG` evaluator `Eval'(1^κ, 1^n, I, P, S)`. -/
@[expose] noncomputable def eval (κ n : ℕ) (idx : P.Index κ n)
    (pub : Fin (P.pubLen κ n) → ZMod (P.prime κ))
    (priv : Fin (P.privLen κ n) → ZMod (P.prime κ)) : Fin (P.outLen κ n) → ZMod (P.prime κ) :=
  evalG3 P.prg (P.bucketParams κ n) idx.matrix idx.bucketMap pub priv

/-- `3 ≤ P.rootExp`, derived from `P.hδLt` (`δ < 1`) and `P.hroot_rate` (`2 / rootExp ≤ δ`). -/
theorem hroot_ge : 3 ≤ P.rootExp := by
  by_contra h
  have hle : P.rootExp ≤ 2 := by omega
  nlinarith [P.hδLt, P.hroot_rate]

/-- Positivity of `P.rootExp`. -/
theorem rootExp_pos : 0 < P.rootExp := lt_of_lt_of_le (by omega) P.hroot_ge

/-- Positivity of `halfDeg P.prg.zDegree`. -/
theorem halfDeg_pos : 0 < halfDeg P.prg.zDegree := by
  dsimp only [halfDeg]
  omega

/-- Positivity of `P.stretchDen`. -/
theorem stretchDen_pos : 0 < P.stretchDen := by
  have := P.hstretchDen_ge
  omega

/-- `P.secDim κ n` is at least `(κ + 2) ^ (7 * P.rootExp)`. -/
theorem pow_le_secDim (κ n : ℕ) : (κ + 2) ^ (7 * P.rootExp) ≤ P.secDim κ n :=
  Nat.le_add_left _ _

/-- `n < P.sampleLen κ n` holds unconditionally for all `(κ, n)`. -/
theorem lt_sampleLen (κ n : ℕ) : n < P.sampleLen κ n := by
  have h1 : Nat.nthRoot (halfDeg P.prg.zDegree) n + 1 ≤ P.secDim κ n := by
    have h2 : 1 ≤ (κ + 2) ^ (7 * P.rootExp) := Nat.one_le_pow _ _ (by omega)
    dsimp only [secDim]
    omega
  exact (Nat.lt_pow_nthRoot_add_one P.halfDeg_pos.ne' n).trans_le (Nat.pow_le_pow_left h1 _)

/-- `κ + 2 ≤ P.sampleLen κ n` holds unconditionally for all `(κ, n)`. -/
theorem add_two_le_sampleLen (κ n : ℕ) : κ + 2 ≤ P.sampleLen κ n := by
  have hq : 7 * P.rootExp ≠ 0 := by
    have := P.rootExp_pos
    omega
  have h1 : κ + 2 ≤ P.secDim κ n :=
    (Nat.le_self_pow hq (κ + 2)).trans (P.pow_le_secDim κ n)
  exact h1.trans (Nat.le_self_pow P.halfDeg_pos.ne' _)

private theorem sampleLen_le_poly_mul (κ n : ℕ) :
    P.sampleLen κ n ≤ 2 ^ halfDeg P.prg.zDegree *
      (κ + 2) ^ (7 * P.rootExp * halfDeg P.prg.zDegree) * (n + 1) := by
  set h := halfDeg P.prg.zDegree
  set B := (κ + 2) ^ (7 * P.rootExp)
  have hsum : (Nat.nthRoot h n + B) ^ h ≤ 2 ^ h * ((Nat.nthRoot h n) ^ h + B ^ h) :=
    (Nat.pow_le_pow_left (show Nat.nthRoot h n + B ≤ 2 * max (Nat.nthRoot h n) B by omega) h).trans
      ((mul_pow 2 _ h).trans_le (Nat.mul_le_mul_left _ (by
        rcases le_total (Nat.nthRoot h n) B with hle | hle
        · rw [max_eq_right hle]
          exact Nat.le_add_left _ _
        · rw [max_eq_left hle]
          exact Nat.le_add_right _ _)))
  have hroot : (Nat.nthRoot h n) ^ h ≤ n := Nat.pow_nthRoot_le (Or.inl P.halfDeg_pos.ne')
  have hpow1 : 1 ≤ B ^ h := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  have hadd : n + B ^ h ≤ B ^ h * (n + 1) := by nlinarith
  have hBh : B ^ h = (κ + 2) ^ (7 * P.rootExp * h) := (pow_mul _ _ _).symm
  calc P.sampleLen κ n ≤ 2 ^ h * (n + B ^ h) :=
        hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hroot _))
    _ ≤ 2 ^ h * (B ^ h * (n + 1)) := Nat.mul_le_mul_left _ hadd
    _ = 2 ^ h * (κ + 2) ^ (7 * P.rootExp * h) * (n + 1) := by
      rw [hBh]
      ring

private theorem outLen_le_scale_mul_sampleLen (κ n : ℕ) :
    P.outLen κ n ≤
      2 ^ (halfDeg P.prg.zDegree * P.rootExp) *
        max 1 (Nat.nthRoot P.rootExp (P.secDim κ n)) * P.sampleLen κ n := by
  set h := halfDeg P.prg.zDegree
  set q := P.rootExp
  set v := P.stretchDen
  set ℓ := P.secDim κ n
  set L := max 1 (Nat.nthRoot q ℓ)
  have hqPos : 0 < q := P.rootExp_pos
  have hL1 : 1 ≤ Nat.nthRoot q ℓ := (Nat.one_le_pow 7 (κ + 2) (by omega)).trans
    ((Nat.le_nthRoot_iff hqPos.ne').2 (by
      rw [← pow_mul]
      exact P.pow_le_secDim κ n))
  have hℓle : ℓ ≤ (2 * L) ^ q := by
    rw [show L = Nat.nthRoot q ℓ from max_eq_right hL1]
    exact (Nat.lt_pow_nthRoot_add_one hqPos.ne' ℓ).le.trans (Nat.pow_le_pow_left (by omega) q)
  have hnle : P.sampleLen κ n ≤ (2 ^ (h * q) * L) ^ v := by
    have h1 : P.sampleLen κ n ≤ 2 ^ (h * q) * L ^ (h * q) :=
      (Nat.pow_le_pow_left hℓle h).trans_eq (by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm q h])
    have h2 : 2 ^ (h * q) ≤ (2 ^ (h * q)) ^ v := Nat.le_self_pow P.stretchDen_pos.ne' _
    have h3 : L ^ (h * q) ≤ L ^ v :=
      Nat.pow_le_pow_right (le_max_left 1 _) (Nat.le_of_succ_le P.hstretchDen_ge)
    exact h1.trans ((Nat.mul_le_mul h2 h3).trans_eq (mul_pow _ _ v).symm)
  have hpow : (P.outLen κ n) ^ v ≤ (2 ^ (h * q) * L * P.sampleLen κ n) ^ v :=
    (Nat.pow_nthRoot_le (Or.inl P.stretchDen_pos.ne')).trans ((pow_succ' _ v).trans_le
      ((Nat.mul_le_mul_right _ hnle).trans_eq (mul_pow _ _ v).symm))
  exact (Nat.pow_le_pow_iff_left P.stretchDen_pos.ne').mp hpow

private theorem bucketFactorSeed_le (κ n : ℕ) :
    let h := halfDeg P.prg.zDegree
    let q := P.rootExp
    2 * ((P.bucketParams κ n).numBuckets * (P.bucketParams κ n).matDim *
      (P.bucketParams κ n).rankCap) ≤
      8 * (κ + 1) ^ 2 * (2 ^ (h * q) * κ + 2) * P.sampleLen κ n := by
  intro h q
  set L := max 1 (Nat.nthRoot q (P.secDim κ n))
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hout : P.outLen κ n ≤ 2 ^ (h * q) * L * P.sampleLen κ n :=
    P.outLen_le_scale_mul_sampleLen κ n
  have hqB : ((P.outLen κ n * κ) / (L * L)) * L ≤ 2 ^ (h * q) * κ * P.sampleLen κ n :=
    Nat.le_of_mul_le_mul_right (by
      have hmul : ((P.outLen κ n * κ) / (L * L)) * (L * L) ≤ P.outLen κ n * κ :=
        Nat.div_mul_le_self _ _
      nlinarith [show (((P.outLen κ n * κ) / (L * L)) * L) * L =
        ((P.outLen κ n * κ) / (L * L)) * (L * L) by ring]) hL1
  have hLn : L ≤ P.sampleLen κ n :=
    (max_le ((Nat.one_le_pow _ _ (by omega)).trans (P.pow_le_secDim κ n))
      ((Nat.le_self_pow P.rootExp_pos.ne' _).trans
        (Nat.pow_nthRoot_le (Or.inl P.rootExp_pos.ne')))).trans
      (Nat.le_self_pow P.halfDeg_pos.ne' _)
  dsimp only [bucketParams, jlsBucketParams]
  change 2 * (((P.outLen κ n * κ) / (L * L) + 2) * (2 * κ * L + 2) * κ) ≤ _
  have hs : 2 * κ * L + 2 ≤ 4 * (κ + 1) * L := by nlinarith
  have hprod : ((P.outLen κ n * κ) / (L * L) + 2) * (2 * κ * L + 2) * κ ≤
      ((P.outLen κ n * κ) / (L * L) + 2) * (4 * (κ + 1) * L) * (κ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (Nat.le_succ κ)
  nlinarith

/-- **Linear combined seed length (`HasLinearSeedLen`)**: `pubLen κ n + privLen κ n ≤ p κ * (n + 1)`
for a polynomially bounded `p` depending only on `κ`. -/
theorem seedLen_bound : HasLinearSeedLen P.pubLen P.privLen := by
  set h := halfDeg P.prg.zDegree
  set q := P.rootExp
  let coeff (κ : ℕ) : ℕ :=
    (2 + 2 ^ h + 8 * (κ + 1) ^ 2 * (2 ^ (h * q) * κ + 2)) *
      (2 ^ h * (κ + 2) ^ (7 * q * h))
  refine ⟨coeff, by
    dsimp only [coeff]
    fun_prop, fun κ n => ?_⟩
  have hBst := P.bucketFactorSeed_le κ n
  have hten : (P.secDim κ n + 1) ^ h ≤ 2 ^ h * P.sampleLen κ n := by
    have h1 : 1 ≤ P.secDim κ n := (Nat.one_le_pow _ _ (by omega)).trans (P.pow_le_secDim κ n)
    exact (Nat.pow_le_pow_left (by omega) h).trans_eq (mul_pow 2 (P.secDim κ n) h)
  have hpub : P.pubLen κ n ≤ 2 * P.sampleLen κ n := by
    have := P.add_two_le_sampleLen κ n
    dsimp only [pubLen]
    omega
  have hcomb : P.pubLen κ n + P.privLen κ n ≤
      (2 + 2 ^ h + 8 * (κ + 1) ^ 2 * (2 ^ (h * q) * κ + 2)) * P.sampleLen κ n := by
    dsimp only [privLen, privLenOf]
    nlinarith [show (P.bucketParams κ n).numBuckets * (P.bucketParams κ n).rankCap *
      (P.bucketParams κ n).matDim = (P.bucketParams κ n).numBuckets *
      (P.bucketParams κ n).matDim * (P.bucketParams κ n).rankCap by ring]
  exact hcomb.trans ((Nat.mul_le_mul_left _ (P.sampleLen_le_poly_mul κ n)).trans_eq (by
    dsimp only [coeff]
    ring))

/-- **Claim 4.1 genuine uniform polynomial stretch (`HasPolyStretch`)**: for all `κ` and all
`n ≥ 2 ^ (2 * v)`, `n ^ (2 * v + 1) ≤ (P.outLen κ n) ^ (2 * v)`. -/
theorem stretch : HasPolyStretch P.outLen := by
  set v := P.stretchDen
  have hvPos : 0 < v := P.stretchDen_pos
  refine ⟨2 * v + 1, 2 * v, 2 ^ (2 * v), by omega, by omega, fun κ n hn => ?_⟩
  have hm1 : 1 ≤ P.outLen κ n :=
    (Nat.le_nthRoot_iff hvPos.ne').2 (by
      rw [one_pow]
      exact Nat.one_le_pow _ _ (by
        have := P.add_two_le_sampleLen κ n
        omega))
  have hstep1 : n ^ (v + 1) ≤ 2 ^ v * (P.outLen κ n) ^ v :=
    ((Nat.pow_le_pow_left (P.lt_sampleLen κ n).le (v + 1)).trans
      (Nat.lt_pow_nthRoot_add_one hvPos.ne' _).le).trans
      ((Nat.pow_le_pow_left (by omega : P.outLen κ n + 1 ≤ 2 * P.outLen κ n) v).trans_eq
        (mul_pow 2 _ v))
  have hsq : n ^ (2 * v + 2) ≤ 2 ^ (2 * v) * (P.outLen κ n) ^ (2 * v) := by
    have h2 := Nat.pow_le_pow_left hstep1 2
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
    simpa only [show (v + 1) * 2 = 2 * v + 2 by ring, show v * 2 = 2 * v by ring] using h2
  have hmul : 2 ^ (2 * v) * n ^ (2 * v + 1) ≤ 2 ^ (2 * v) * (P.outLen κ n) ^ (2 * v) :=
    (Nat.mul_le_mul_right _ hn).trans ((pow_succ' n (2 * v + 1)).symm.trans_le hsq)
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < 2))

/-- Eventually in `κ` (uniformly in `n`), the truncated output length `P.outLen κ n` fits inside
`P.prg.outLen (P.sampleLen κ n)`. -/
theorem eventually_outLen_le_prgOutLen :
    ∀ᶠ κ in atTop, ∀ n, P.outLen κ n ≤ P.prg.outLen (P.sampleLen κ n) := by
  set v := P.stretchDen
  have hvPos : 0 < v := P.stretchDen_pos
  have hvR : (0 : ℝ) < v := by exact_mod_cast hvPos
  have hgap : 0 < P.prg.stretchExp - ((v + 1 : ℕ) : ℝ) / v := by
    have h1 : ((v + 1 : ℕ) : ℝ) / v = 1 + 1 / (v : ℝ) := by
      push_cast
      rw [add_div, div_self hvR.ne']
    linarith [P.hstretchDen_lt]
  have hbig : ∀ᶠ x in atTop, Nat.nthRoot v (x ^ (v + 1)) ≤ P.prg.outLen x := by
    filter_upwards [P.prg.stretch_bound, eventually_ge_atTop 1] with x hstr hx1
    have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    have h1 : (Nat.nthRoot v (x ^ (v + 1)) : ℝ) ^ (v : ℝ) ≤ (x : ℝ) ^ ((v + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast Nat.pow_nthRoot_le (n := v) (a := x ^ (v + 1)) (Or.inl hvPos.ne')
    have h2 : (Nat.nthRoot v (x ^ (v + 1)) : ℝ) ≤ (x : ℝ) ^ (((v + 1 : ℕ) : ℝ) / v) := by
      refine (Real.rpow_le_rpow_iff (by positivity) (by positivity) hvR).mp ?_
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hvR.ne']
      exact h1
    have h3 : (x : ℝ) ^ (((v + 1 : ℕ) : ℝ) / v) ≤ (x : ℝ) ^ P.prg.stretchExp :=
      Real.rpow_le_rpow_of_exponent_le hxR (by linarith)
    exact (Nat.le_floor (h2.trans h3)).trans hstr
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbig
  filter_upwards [eventually_ge_atTop N] with κ hκ n
  exact hN (P.sampleLen κ n) (hκ.trans ((Nat.le_add_right κ 2).trans (P.add_two_le_sampleLen κ n)))

end JLS21SPRGParams

end Cslib.Crypto.Obfuscation.SPRG
