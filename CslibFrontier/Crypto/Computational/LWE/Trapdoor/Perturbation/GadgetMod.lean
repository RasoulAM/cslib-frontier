/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import CslibFrontier.Foundations.Data.Nat.Radix.Digit

/-!
# General-Modulus Binary Gadget and Short Kernel Basis

This module generalizes the power-of-two binary gadget and short kernel basis definitions from
`CslibFrontier.Crypto.Computational.LWE.Trapdoor.Gadget` (`q = 2 ^ w`) to arbitrary moduli
`1 <= q <= 2 ^ w` ([MicciancioPeikert2012]; numbering below follows the customary IACR ePrint
2011/501 Section 4.2, whose full text was not inspected locally per `manual/sources.md`),
covering both prime moduli `q = p` and power-of-two moduli `q = 2 ^ w`:

* `gadgetVectorMod q w` and `gadgetMatrixMod q w`: `g = (1, 2, ..., 2 ^ (w - 1))` and
  `G = I_ι ⊗ gᵀ` over `ZMod q`.
* `scalarDecompMod q w`, `gadgetDecompMod q w`, `gadgetDecompMatrixMod q w`: binary `{0, 1}`
  right inverses over `ZMod q`.
* `scalarBasisMod q w` and `scalarBasisModCols q w`: explicit integer basis `S_{q, w}` of
  `Λ_q^⊥(gᵀ)` whose first `w - 1` columns are `2 e_j - e_{j + 1}` and whose final column is the
  binary representation of `q` (or `2 e_{w - 1}` when `q = 2 ^ w`), coinciding with
  `scalarBasis w` at `q = 2 ^ w`.
* `linearIndependent_scalarBasisModCols` and `norm_gramSchmidt_scalarBasisMod_le`: real linear
  independence (for `1 <= q <= 2 ^ w`) and the unconditional uniform Gram-Schmidt norm bound
  `‖b*_j‖ <= √5` for all `q, w`.
* `taggedRightBlockMod`, `taggedMatrixMod`, `IsHTagTrapdoorMod`, `flattenTrapdoor`, and
  `mpToModMatrix`: general-modulus Micciancio-Peikert tagged matrices `[Abar | H G - Abar R]`,
  `H`-tag `G`-trapdoor relation, and flat-index matrix adapters.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.gadgetVectorMod`, `Cslib.Crypto.LWE.Trapdoor.gadgetMatrixMod`:
  arbitrary-modulus binary gadget vector and block-diagonal gadget matrix.
* `Cslib.Crypto.LWE.Trapdoor.scalarDecompMod`, `Cslib.Crypto.LWE.Trapdoor.gadgetDecompMod`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetDecompMatrixMod`: binary `{0, 1}` decomposition right inverses.
* `Cslib.Crypto.LWE.Trapdoor.scalarBasisMod`, `Cslib.Crypto.LWE.Trapdoor.scalarBasisModCols`:
  short kernel basis for `Λ_q^⊥(gᵀ)` and its Euclidean column family.
* `Cslib.Crypto.LWE.Trapdoor.taggedRightBlockMod`, `Cslib.Crypto.LWE.Trapdoor.taggedMatrixMod`,
  `Cslib.Crypto.LWE.Trapdoor.IsHTagTrapdoorMod`, `Cslib.Crypto.LWE.Trapdoor.flattenTrapdoor`,
  `Cslib.Crypto.LWE.Trapdoor.mpToModMatrix`: general-modulus tagged matrices and trapdoor relation.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.gadgetVectorMod_dotProduct_scalarDecompMod`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetMatrixMod_mulVec_gadgetDecompMod`: exact right inversion.
* `Cslib.Crypto.LWE.Trapdoor.scalarBasisMod_col_inKernel`,
  `Cslib.Crypto.LWE.Trapdoor.scalarBasisMod_generates`: exact kernel generation for `q <= 2 ^ w`.
* `Cslib.Crypto.LWE.Trapdoor.linearIndependent_scalarBasisModCols`,
  `Cslib.Crypto.LWE.Trapdoor.norm_gramSchmidt_scalarBasisMod_le`: linear independence and uniform
  `<= √5` Gram-Schmidt norm bound.
* `Cslib.Crypto.LWE.Trapdoor.taggedMatrixMod_mul_trapdoorTransform`,
  `Cslib.Crypto.LWE.Trapdoor.isHTagTrapdoorMod_taggedMatrixMod`,
  `Cslib.Crypto.LWE.Trapdoor.taggedMatrixMod_two_pow`: trapdoor identity and `q = 2 ^ w` bridge.

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customarily Section 4.2, Theorem 4.1, and Definition 5.2,
  EUROCRYPT 2012 / IACR ePrint 2011/501).
* Builds natively on `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Basic.lean`,
  `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Gadget.lean`, and
  `CslibFrontier/Foundations/Data/Nat/Radix/Digit.lean` (authored by Karn Seth).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace _root_.Matrix

variable {ι κ : Type*}

/-! ### 1. General-modulus binary gadget and `{0, 1}` decomposition -/

/-- Binary gadget vector `g = (1, 2, ..., 2 ^ (w - 1))` over `ZMod q`
([MicciancioPeikert2012], customarily Section 4.2). -/
@[expose] def gadgetVectorMod (q w : ℕ) : Fin w → ZMod q :=
  fun j => (2 : ZMod q) ^ j.val

@[simp, scoped grind =]
theorem gadgetVectorMod_apply (q w : ℕ) (j : Fin w) :
    gadgetVectorMod q w j = (2 : ZMod q) ^ j.val := rfl

@[simp, scoped grind =]
theorem gadgetVectorMod_two_pow (w : ℕ) :
    gadgetVectorMod (2 ^ w) w = gadgetVector w := rfl

/-- Block-diagonal gadget matrix `G = I_ι ⊗ gᵀ` over `ZMod q`
([MicciancioPeikert2012], customarily Section 4.2). -/
@[expose] def gadgetMatrixMod (q w : ℕ) [DecidableEq ι] :
    _root_.Matrix ι (ι × Fin w) (ZMod q) :=
  fun i p => if i = p.1 then gadgetVectorMod q w p.2 else 0

@[simp, scoped grind =]
theorem gadgetMatrixMod_apply (q w : ℕ) [DecidableEq ι] (i : ι) (p : ι × Fin w) :
    gadgetMatrixMod q w i p = if i = p.1 then (2 : ZMod q) ^ p.2.val else 0 := rfl

@[simp, scoped grind =]
theorem gadgetMatrixMod_two_pow (w : ℕ) [DecidableEq ι] :
    gadgetMatrixMod (ι := ι) (2 ^ w) w = gadgetMatrix w := rfl

/-- Binary `{0, 1}` decomposition of a residue `u : ZMod q` into `w` integer digits. -/
@[expose] def scalarDecompMod (q w : ℕ) (u : ZMod q) : Fin w → ℤ :=
  fun j => (u.val.testBit j.val).toNat

/-- Blockwise binary `{0, 1}` decomposition of a syndrome vector `u : ι → ZMod q`. -/
@[expose] def gadgetDecompMod (q w : ℕ) (u : ι → ZMod q) : ι × Fin w → ℤ :=
  fun p => scalarDecompMod q w (u p.1) p.2

/-- Columnwise binary `{0, 1}` decomposition of a matrix `U : Matrix ι κ (ZMod q)`. -/
@[expose] def gadgetDecompMatrixMod (q w : ℕ) (U : _root_.Matrix ι κ (ZMod q)) :
    _root_.Matrix (ι × Fin w) κ ℤ :=
  fun p k => gadgetDecompMod q w (fun i => U i k) p

/-- Every coordinate of `scalarDecompMod q w u` lies in `{0, 1}`. -/
theorem natAbs_scalarDecompMod_le_one (q w : ℕ) (u : ZMod q) (j : Fin w) :
    (scalarDecompMod q w u j).natAbs ≤ 1 :=
  Bool.toNat_le _

/-- Every coordinate of `gadgetDecompMod q w u` lies in `{0, 1}`. -/
theorem natAbs_gadgetDecompMod_le_one (q w : ℕ) (u : ι → ZMod q) (p : ι × Fin w) :
    (gadgetDecompMod q w u p).natAbs ≤ 1 :=
  Bool.toNat_le _

/-- `scalarDecompMod q w` is a right inverse of `gᵀ` over `ZMod q` whenever `1 <= q <= 2 ^ w`. -/
@[simp] theorem gadgetVectorMod_dotProduct_scalarDecompMod {q w : ℕ}
    (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w) (u : ZMod q) :
    gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ scalarDecompMod q w u) = u := by
  have : NeZero q := ⟨by omega⟩
  have hnat : ∑ j : Fin w, 2 ^ j.val * (u.val.testBit j.val).toNat = u.val :=
    Nat.sum_two_pow_mul_testBit (lt_of_lt_of_le u.val_lt hqw)
  have hcast := congrArg (Nat.cast (R := ZMod q)) hnat
  rw [ZMod.natCast_zmod_val, Nat.cast_sum] at hcast
  simpa only [dotProduct, gadgetVectorMod_apply, Function.comp_apply, scalarDecompMod,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast

/-- `gadgetDecompMod q w` is a right inverse of `gadgetMatrixMod q w` whenever `1 <= q <= 2 ^ w`. -/
@[simp] theorem gadgetMatrixMod_mulVec_gadgetDecompMod [Fintype ι] [DecidableEq ι]
    {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w) (u : ι → ZMod q) :
    gadgetMatrixMod q w *ᵥ (Int.cast ∘ gadgetDecompMod q w u) = u := by
  funext i
  have h := gadgetVectorMod_dotProduct_scalarDecompMod hq hqw (u i)
  simp only [_root_.Matrix.mulVec, dotProduct, gadgetMatrixMod_apply, Function.comp_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, gadgetDecompMod]
  rw [Finset.sum_eq_single i (fun r _ hri => Finset.sum_eq_zero fun _ _ => by simp [hri.symm])
    (fun hm => (hm (Finset.mem_univ i)).elim)]
  simpa only [dotProduct, gadgetVectorMod_apply, Function.comp_apply, ↓reduceIte] using h

/-- Matrix form of general-modulus gadget right inversion. -/
@[simp] theorem gadgetMatrixMod_mul_gadgetDecompMatrixMod [Fintype ι] [DecidableEq ι]
    {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w) (U : _root_.Matrix ι κ (ZMod q)) :
    gadgetMatrixMod q w * (gadgetDecompMatrixMod q w U).map Int.cast = U := by
  ext i k
  exact congrFun (gadgetMatrixMod_mulVec_gadgetDecompMod hq hqw (fun r => U r k)) i

/-! ### 2. Short kernel basis `S_{q, w}` and MP12 Gram-Schmidt bound -/

/-- Explicit short basis `S_{q, w} ∈ ℤ^{w × w}` of `Λ_q^⊥(gᵀ)` for arbitrary `q <= 2 ^ w`
([MicciancioPeikert2012], customarily Section 4.2, Equation 4.2): columns `0 .. w - 2` are
`2 e_j - e_{j+1}` and column `w - 1` is the binary expansion of `q` (or `2 e_{w - 1}` when
`q = 2 ^ w`). -/
@[expose] def scalarBasisMod (q w : ℕ) : _root_.Matrix (Fin w) (Fin w) ℤ :=
  fun i j =>
    if j.val + 1 < w then
      if i.val = j.val then 2 else if i.val = j.val + 1 then -1 else 0
    else if q = 2 ^ w then
      if i.val = j.val then 2 else 0
    else
      ((q.testBit i.val).toNat : ℤ)

@[simp, scoped grind =]
theorem scalarBasisMod_two_pow (w : ℕ) :
    scalarBasisMod (2 ^ w) w = scalarBasis w := by
  ext i j
  simp only [scalarBasisMod, scalarBasis, ↓reduceIte]
  split_ifs <;> first | rfl | omega

/-- Every entry of `scalarBasisMod q w` has magnitude at most `2`. -/
theorem natAbs_scalarBasisMod_le_two (q w : ℕ) (i j : Fin w) :
    (scalarBasisMod q w i j).natAbs ≤ 2 := by
  simp only [scalarBasisMod]
  split_ifs
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (Bool.toNat_le _).trans (by decide)

private theorem scalarBasisMod_col_dot_int {q w : ℕ} (hqw : q ≤ 2 ^ w) (j : Fin w) :
    ∑ i : Fin w, (2 : ℤ) ^ i.val * scalarBasisMod q w i j =
      if j.val + 1 < w then 0 else (q : ℤ) := by
  by_cases hj : j.val + 1 < w
  · rw [ite_eq_left hj]
    let j' : Fin w := ⟨j.val + 1, hj⟩
    rw [Finset.sum_eq_add j j' (Fin.ne_of_val_ne (by simp [j']))
      (fun i _ ⟨h1, h2⟩ => by
        have hv1 : i.val ≠ j.val := fun h => h1 (Fin.ext h)
        have hv2 : i.val ≠ j.val + 1 := fun h => h2 (Fin.ext h)
        simp [scalarBasisMod, hj, hv1, hv2])
      (fun hm => (hm (Finset.mem_univ j)).elim) (fun hm => (hm (Finset.mem_univ j')).elim)]
    simp only [scalarBasisMod, hj, ↓reduceIte, j', Nat.ne_of_gt (Nat.lt_succ_self _), pow_succ]
    ring
  · rw [ite_eq_right hj]
    by_cases hqeq : q = 2 ^ w
    · rw [Finset.sum_eq_single j
        (fun i _ hi => by simp [scalarBasisMod, hj, hqeq, Fin.val_ne_of_ne hi])
        (fun hm => (hm (Finset.mem_univ j)).elim)]
      simp only [scalarBasisMod, hj, hqeq, ↓reduceIte]
      rw [← pow_succ, show j.val + 1 = w by omega]
      push_cast
      rfl
    · have hnat : ∑ i : Fin w, 2 ^ i.val * (q.testBit i.val).toNat = q :=
        Nat.sum_two_pow_mul_testBit (lt_of_le_of_ne hqw hqeq)
      have hcast := congrArg (Nat.cast (R := ℤ)) hnat
      push_cast at hcast
      simpa only [scalarBasisMod, hj, hqeq, ↓reduceIte] using hcast

/-- Every column of `scalarBasisMod q w` lies in `Λ_q^⊥(gᵀ)` whenever `q <= 2 ^ w`. -/
theorem scalarBasisMod_col_inKernel {q w : ℕ} (hqw : q ≤ 2 ^ w) (j : Fin w) :
    gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ fun i => scalarBasisMod q w i j) = 0 := by
  have h := congrArg (Int.cast (R := ZMod q)) (scalarBasisMod_col_dot_int hqw j)
  push_cast at h
  simp only [dotProduct, gadgetVectorMod_apply, Function.comp_apply]
  rw [h]
  split_ifs
  · simp
  · exact CharP.cast_eq_zero (ZMod q) q

private theorem scalarBasisMod_recur {w : ℕ} {z' : Fin w → ℤ}
    (hz' : ∑ i : Fin w, (2 : ℤ) ^ i.val * z' i = 0) (i : Fin w) :
    let c : Fin w → ℤ := fun j =>
      -∑ r : Fin w, if j < r then (2 : ℤ) ^ (r.val - j.val - 1) * z' r else 0
    2 * c i - (if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ else 0) = z' i := by
  intro c
  by_cases hi : 0 < i.val
  · rw [dite_eq_left hi]
    have hterm (r : Fin w) :
        (if (⟨i.val - 1, by omega⟩ : Fin w) < r then
          (2 : ℤ) ^ (r.val - (i.val - 1) - 1) * z' r else 0) =
        (if r = i then z' i else 0) +
          2 * (if i < r then (2 : ℤ) ^ (r.val - i.val - 1) * z' r else 0) := by
      simp only [Fin.lt_def, Fin.ext_iff]
      split_ifs <;> first
        | omega
        | exact (by
            rw [show r = i from Fin.ext (by omega), show i.val - (i.val - 1) - 1 = 0 by omega]
            simp)
        | exact (by
            rw [show r.val - (i.val - 1) - 1 = (r.val - i.val - 1) + 1 by omega, pow_succ']
            ring)
    simp only [c, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  · rw [dite_eq_right hi, sub_zero]
    have hw : 0 < w := Nat.zero_lt_of_lt i.isLt
    have hi0 : i = ⟨0, hw⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
    rw [hi0]
    have h0 : 2 * ∑ r : Fin w,
        (if (⟨0, hw⟩ : Fin w) < r then (2 : ℤ) ^ (r.val - 0 - 1) * z' r else 0) =
        ∑ r : Fin w, (2 : ℤ) ^ r.val * z' r - z' ⟨0, hw⟩ := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hw⟩ : Fin w)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hw⟩ : Fin w))]
      simp only [lt_irrefl, ↓reduceIte, mul_zero, zero_add, pow_zero, one_mul, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : 0 < r.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      rw [ite_eq_left (Fin.lt_def.mpr hr0), ← mul_assoc, ← pow_succ',
        show r.val - 0 - 1 + 1 = r.val by omega]
    simp only [c, mul_neg, h0, hz', zero_sub, neg_neg]

/-- `scalarBasisMod q w` generates the entire `q`-ary kernel lattice `Λ_q^⊥(gᵀ)` whenever
`q <= 2 ^ w` ([MicciancioPeikert2012], customarily Section 4.2, Theorem 4.1). -/
theorem scalarBasisMod_generates {q w : ℕ} (hqw : q ≤ 2 ^ w)
    {z : Fin w → ℤ} (hz : gadgetVectorMod q w ⬝ᵥ (Int.cast ∘ z) = 0) :
    ∃ x : Fin w → ℤ, scalarBasisMod q w *ᵥ x = z := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact ⟨Fin.elim0, funext fun i => i.elim0⟩
  have hdvd : (q : ℤ) ∣ ∑ i : Fin w, (2 : ℤ) ^ i.val * z i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [dotProduct, gadgetVectorMod_apply, Function.comp_apply, Int.cast_sum,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hz
  obtain ⟨k, hk⟩ := hdvd
  let last : Fin w := ⟨w - 1, by omega⟩
  let z' : Fin w → ℤ := fun i => z i - k * scalarBasisMod q w i last
  have hz' : ∑ i : Fin w, (2 : ℤ) ^ i.val * z' i = 0 := by
    simp only [z', mul_sub, Finset.sum_sub_distrib, mul_left_comm _ k, ← Finset.mul_sum,
      scalarBasisMod_col_dot_int hqw last, show ¬ last.val + 1 < w by dsimp [last]; omega,
      ↓reduceIte, hk]
    ring
  let c : Fin w → ℤ := fun j =>
    -∑ r : Fin w, if j < r then (2 : ℤ) ^ (r.val - j.val - 1) * z' r else 0
  have hclast : c last = 0 := by
    simp only [c, neg_eq_zero]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right fun h => by
      have := Fin.lt_def.mp h
      dsimp [last] at this
      omega
  refine ⟨fun j => if j = last then k else c j, funext fun i => ?_⟩
  simp only [_root_.Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), ite_eq_left rfl]
  have hterm (j : Fin w) (hj : j ∈ Finset.univ.erase last) :
      scalarBasisMod q w i j * (if j = last then k else c j) =
      (if j = i then 2 * c j else 0) - (if j.val + 1 = i.val then c j else 0) := by
    have hne : j ≠ last := (Finset.mem_erase.mp hj).1
    have hlt : j.val + 1 < w := by
      have := Fin.val_ne_of_ne hne
      dsimp [last] at this
      omega
    simp only [hne, ↓reduceIte, scalarBasisMod, hlt, Fin.ext_iff]
    split_ifs <;> omega
  have hfull : (∑ j ∈ Finset.univ.erase last,
        ((if j = i then 2 * c j else 0) - (if j.val + 1 = i.val then c j else 0))) =
      ∑ j : Fin w, ((if j = i then 2 * c j else 0) - (if j.val + 1 = i.val then c j else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    simp [hclast]
  rw [Finset.sum_congr rfl hterm, hfull, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  have hsum2 : (∑ j : Fin w, if j.val + 1 = i.val then c j else 0) =
      if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ else 0 := by
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin w)
        (fun j _ hne => ite_eq_right fun h => hne (Fin.ext (by dsimp; omega)))
        (fun hm => (hm (Finset.mem_univ _)).elim), ite_eq_left (by dsimp; omega)]
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [hsum2, scalarBasisMod_recur hz' i]
  dsimp only [z']
  ring

/-- Euclidean columns of `scalarBasisMod q w`. -/
@[expose] noncomputable def scalarBasisModCols (q w : ℕ) (j : Fin w) :
    EuclideanSpace ℝ (Fin w) :=
  WithLp.toLp 2 fun i => (scalarBasisMod q w i j : ℝ)

private theorem linearIndependent_scalarBasisModCols_last {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    (hw : 0 < w) {g : Fin w → ℝ}
    (hg : ∑ j : Fin w, g j • scalarBasisModCols q w j = 0) :
    g ⟨w - 1, by omega⟩ = 0 := by
  let last : Fin w := ⟨w - 1, by omega⟩
  have hsum :
      ∑ i : Fin w, (2 : ℝ) ^ i.val * (∑ j : Fin w, g j * (scalarBasisMod q w i j : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin w) => WithLp.ofLp x i) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      WithLp.ofLp_zero, Pi.zero_apply, scalarBasisModCols] at hi
    rw [hi, mul_zero]
  have hswap :
      ∑ j : Fin w, g j * ∑ i : Fin w, (2 : ℝ) ^ i.val * (scalarBasisMod q w i j : ℝ) = 0 := by
    rw [← hsum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdot (j : Fin w) : ∑ i : Fin w, (2 : ℝ) ^ i.val * (scalarBasisMod q w i j : ℝ) =
      if j.val + 1 < w then 0 else (q : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) (scalarBasisMod_col_dot_int hqw j)
    push_cast at this
    simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_zero, Int.cast_natCast] using this
  simp_rw [hdot] at hswap
  rw [Finset.sum_eq_single last
    (fun j _ hne => by
      have : j.val ≠ w - 1 := fun h => hne (Fin.ext h)
      simp [show j.val + 1 < w by omega])
    (fun hm => (hm (Finset.mem_univ last)).elim),
    ite_eq_right (by dsimp [last]; omega)] at hswap
  exact (mul_eq_zero.mp hswap).resolve_right (by positivity)

private theorem linearIndependent_scalarBasisModCols_init {q w : ℕ} (hw : 0 < w)
    {g : Fin w → ℝ} (hg : ∑ j : Fin w, g j • scalarBasisModCols q w j = 0)
    (hglast : g ⟨w - 1, by omega⟩ = 0) :
    ∀ k (hk : k < w), k < w - 1 → g ⟨k, hk⟩ = 0 := by
  let last : Fin w := ⟨w - 1, by omega⟩
  intro k
  induction k with
  | zero =>
    intro hk hlt
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin w) => WithLp.ofLp x ⟨0, hk⟩) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      WithLp.ofLp_zero, Pi.zero_apply, scalarBasisModCols] at h0
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin w) (fun l _ hl => by
        by_cases hll : l = last
        · rw [hll, hglast, zero_mul]
        · have : l.val ≠ w - 1 := fun h => hll (Fin.ext h)
          have : l.val ≠ 0 := fun h => hl (Fin.ext h)
          simp [scalarBasisMod, show l.val + 1 < w by omega, Ne.symm this])
      (fun hm => (hm (Finset.mem_univ _)).elim)] at h0
    have h2 : (scalarBasisMod q w ⟨0, hk⟩ ⟨0, hk⟩ : ℝ) = 2 := by
      simp [scalarBasisMod, show 0 + 1 < w by omega]
    rw [h2] at h0
    linarith
  | succ k ih =>
    intro hk hlt
    have hprev : g ⟨k, by omega⟩ = 0 := ih (by omega) (by omega)
    have hk1 := congrArg (fun x : EuclideanSpace ℝ (Fin w) => WithLp.ofLp x ⟨k + 1, hk⟩) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      WithLp.ofLp_zero, Pi.zero_apply, scalarBasisModCols] at hk1
    rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin w) (fun l _ hl => by
        by_cases hll : l = last
        · rw [hll, hglast, zero_mul]
        · by_cases hlk : l = ⟨k, by omega⟩
          · rw [hlk, hprev, zero_mul]
          · have : l.val ≠ w - 1 := fun h => hll (Fin.ext h)
            have hv1 : k + 1 ≠ l.val := fun h => hl (Fin.ext h.symm)
            have hv2 : k ≠ l.val := fun h => hlk (Fin.ext h.symm)
            simp [scalarBasisMod, show l.val + 1 < w by omega, hv1, hv2])
      (fun hm => (hm (Finset.mem_univ _)).elim)] at hk1
    have h2 : (scalarBasisMod q w ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ : ℝ) = 2 := by
      simp [scalarBasisMod, show k + 1 + 1 < w by omega]
    rw [h2] at hk1
    linarith

/-- Real linear independence of the columns of `scalarBasisMod q w` whenever `1 <= q <= 2 ^ w`. -/
theorem linearIndependent_scalarBasisModCols {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w) :
    LinearIndependent ℝ (scalarBasisModCols q w) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hglast := linearIndependent_scalarBasisModCols_last hq hqw hw hg
  by_cases hjl : j = ⟨w - 1, by omega⟩
  · exact hjl ▸ hglast
  · have : j.val ≠ w - 1 := fun h => hjl (Fin.ext h)
    exact linearIndependent_scalarBasisModCols_init hw hg hglast j.val j.isLt (by omega)

private theorem sum_pow_four_eq (w : ℕ) :
    3 * (∑ i : Fin w, (4 : ℝ) ^ i.val) = (4 : ℝ) ^ w - 1 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih, pow_succ]
    ring

private theorem gadgetVecReal_norm_sq {w : ℕ} (hw : 1 ≤ w) :
    let gVec : EuclideanSpace ℝ (Fin w) := WithLp.toLp 2 fun i => (2 : ℝ) ^ i.val
    3 * ‖gVec‖ ^ 2 = (4 : ℝ) ^ w - 1 ∧ 0 < ‖gVec‖ ^ 2 := by
  intro gVec
  have hsq : ‖gVec‖ ^ 2 = ∑ i : Fin w, (4 : ℝ) ^ i.val := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change |((2 : ℝ) ^ i.val)| ^ 2 = (4 : ℝ) ^ i.val
    rw [sq_abs, ← pow_mul, mul_comm i.val 2, pow_mul]
    norm_num
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ w :=
    (pow_one (4 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hw)
  exact ⟨by rw [hsq]; exact sum_pow_four_eq w, by linarith [sum_pow_four_eq w]⟩

private theorem gramSchmidt_scalarBasisMod_last {q w : ℕ} (hq : 1 ≤ q) (hqw : q ≤ 2 ^ w)
    {j : Fin w} (hj : ¬ j.val + 1 < w) :
    let gVec : EuclideanSpace ℝ (Fin w) := WithLp.toLp 2 fun i => (2 : ℝ) ^ i.val
    gramSchmidt ℝ (scalarBasisModCols q w) j = ((q : ℝ) / ‖gVec‖ ^ 2) • gVec := by
  intro gVec
  have hg_pos : 0 < ‖gVec‖ ^ 2 :=
    (gadgetVecReal_norm_sq (Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt))).2
  have hinner (l : Fin w) : ⟪gVec, scalarBasisModCols q w l⟫ =
      if l.val + 1 < w then 0 else (q : ℝ) := by
    rw [PiLp.inner_apply]
    have h := congrArg (Int.cast (R := ℝ)) (scalarBasisMod_col_dot_int hqw l)
    push_cast at h
    simpa only [gVec, scalarBasisModCols, RCLike.inner_apply, conj_trivial,
      mul_comm _ ((2 : ℝ) ^ _), apply_ite (Int.cast (R := ℝ)), Int.cast_zero, Int.cast_natCast]
      using h
  have hker : ∀ u ∈ Submodule.span ℝ (scalarBasisModCols q w '' Set.Iio j), ⟪gVec, u⟫ = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_right _)
      (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨l, hlj, rfl⟩
    rw [hinner l, ite_eq_left (by have := Fin.lt_def.mp hlj; have := j.isLt; omega)]
  symm
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ (by
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [real_inner_smul_left, hker u hu, mul_zero])
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ (scalarBasisModCols q w '' Set.Iio j)) =
      w - 1 := by
    have hli_sub : LinearIndependent ℝ (fun l : Set.Iio j => scalarBasisModCols q w l.val) :=
      (linearIndependent_scalarBasisModCols hq hqw).comp Subtype.val Subtype.val_injective
    rw [Set.image_eq_range, finrank_span_eq_card hli_sub,
      Fintype.card_ofFinset (Finset.Iio j) (by simp), Fin.card_Iio]
    omega
  have hdim_orth : Module.finrank ℝ (Submodule.span ℝ {gVec})ᗮ = w - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {gVec})
    rw [finrank_euclideanSpace_fin, finrank_span_singleton fun h0 => by simp [h0] at hg_pos] at hadd
    omega
  have heq_sub := Submodule.eq_of_le_of_finrank_eq
    (fun u hu => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hker u hu))
    (hdim_span.trans hdim_orth.symm)
  rw [heq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hg_pos.ne',
    hinner j, ite_eq_right hj, sub_self]

/-- **MP12 Gram-Schmidt norm bound for `scalarBasisMod q w` (customarily Theorem 4.1):**
every Gram-Schmidt vector of `scalarBasisModCols q w` has Euclidean norm at most `√5`. -/
theorem norm_gramSchmidt_scalarBasisMod_le (q w : ℕ) (j : Fin w) :
    ‖gramSchmidt ℝ (scalarBasisModCols q w) j‖ ≤ Real.sqrt 5 := by
  by_cases hj : j.val + 1 < w
  · refine (norm_gramSchmidt_le ℝ (scalarBasisModCols q w) j).trans ?_
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    let j' : Fin w := ⟨j.val + 1, hj⟩
    rw [Finset.sum_eq_add j j' (Fin.ne_of_val_ne (by simp [j']))
      (fun i _ ⟨h1, h2⟩ => by
        simp [scalarBasisModCols, scalarBasisMod, hj, Fin.val_ne_of_ne h1,
          show i.val ≠ j.val + 1 from fun h => h2 (Fin.ext h)])
      (by simp) (by simp)]
    simp only [scalarBasisModCols, scalarBasisMod, hj, ↓reduceIte, j',
      Nat.ne_of_gt (Nat.lt_succ_self _), Real.norm_eq_abs]
    norm_num
  · have hw : 1 ≤ w := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
    by_cases hqeq : q = 2 ^ w
    · refine (norm_gramSchmidt_le ℝ (scalarBasisModCols q w) j).trans ?_
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Finset.sum_eq_single j
        (fun i _ hi => by simp [scalarBasisModCols, scalarBasisMod, hj, hqeq, Fin.val_ne_of_ne hi])
        (by simp)]
      simp only [scalarBasisModCols, scalarBasisMod, hj, hqeq, ↓reduceIte, Real.norm_eq_abs]
      norm_num
    · set q' := q % 2 ^ w
      have hq'lt : q' < 2 ^ w := Nat.mod_lt q (Nat.two_pow_pos w)
      have hcols : scalarBasisModCols q w = scalarBasisModCols q' w := by
        funext l
        ext i
        by_cases hl : l.val + 1 < w
        · simp [scalarBasisModCols, scalarBasisMod, hl]
        · simp [scalarBasisModCols, scalarBasisMod, hl, hqeq, hq'lt.ne, q',
            Nat.testBit_mod_two_pow]
      rw [hcols]
      rcases Nat.eq_zero_or_pos q' with hq0 | hq'pos
      · refine (norm_gramSchmidt_le ℝ (scalarBasisModCols q' w) j).trans ?_
        have hzero : scalarBasisModCols q' w j = 0 := by
          ext i
          simp [scalarBasisModCols, scalarBasisMod, hj, hq0, Nat.ne_of_lt (Nat.two_pow_pos w)]
        rw [hzero, norm_zero]
        positivity
      · let gVec : EuclideanSpace ℝ (Fin w) := WithLp.toLp 2 fun i => (2 : ℝ) ^ i.val
        obtain ⟨h3, hg_pos⟩ := gadgetVecReal_norm_sq hw
        rw [gramSchmidt_scalarBasisMod_last hq'pos hq'lt.le hj]
        refine (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr ?_
        have hnv : ‖((q' : ℝ) / ‖gVec‖ ^ 2) • gVec‖ ^ 2 = (q' : ℝ) ^ 2 / ‖gVec‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
          field_simp [hg_pos.ne']
        rw [hnv, div_le_iff₀ hg_pos]
        have hqR : (q' : ℝ) ^ 2 ≤ (4 : ℝ) ^ w :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast hq'lt.le : (q' : ℝ) ≤ (2 : ℝ) ^ w) 2).trans_eq
            (by rw [← pow_mul, mul_comm w 2, pow_mul]; norm_num)
        have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ w :=
          (pow_one (4 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hw)
        nlinarith

/-! ### 3. General-modulus tagged trapdoor matrices and flat-index adapters -/

/-- Right block `H * G - Abar * R` modulo `q` for general modulus `q`. -/
@[expose] def taggedRightBlockMod {n mbar : ℕ} (q w : ℕ)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod q)) :
    _root_.Matrix (Fin n) (Fin n × Fin w) (ZMod q) :=
  H * gadgetMatrixMod q w - Abar * R.map (Int.cast : ℤ → ZMod q)

/-- Tagged Micciancio-Peikert matrix `[Abar | H * G - Abar * R]` modulo `q`. -/
@[expose] def taggedMatrixMod {n mbar : ℕ} (q w : ℕ)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod q)) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q) :=
  _root_.Matrix.fromCols Abar (taggedRightBlockMod q w Abar R H)

/-- General-modulus `H`-tag `G`-trapdoor relation ([MicciancioPeikert2012], customarily
Definition 5.2): `A * [R; I] = H * G` over `ZMod q` with invertible tag `IsUnit H`. -/
@[expose] def IsHTagTrapdoorMod {n mbar : ℕ} (q w : ℕ)
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod q)) : Prop :=
  A * _root_.Matrix.fromRows (R.map (Int.cast : ℤ → ZMod q))
      (1 : _root_.Matrix _ _ (ZMod q)) = H * gadgetMatrixMod q w ∧ IsUnit H

/-- Unrestricted general-modulus tag equation `[Abar | H * G - Abar * R] * [R; I] = H * G`. -/
@[simp] theorem taggedMatrixMod_mul_trapdoorTransform {n mbar : ℕ} (q w : ℕ)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod q)) :
    taggedMatrixMod q w Abar R H *
        _root_.Matrix.fromRows (R.map (Int.cast : ℤ → ZMod q))
          (1 : _root_.Matrix _ _ (ZMod q)) = H * gadgetMatrixMod q w := by
  simp [taggedMatrixMod, taggedRightBlockMod, _root_.Matrix.fromCols_mul_fromRows]

/-- When `H` is invertible (`IsUnit H`), `taggedMatrixMod q w Abar R H` admits `R` as an
`H`-tag `G`-trapdoor over `ZMod q`. -/
theorem isHTagTrapdoorMod_taggedMatrixMod {n mbar : ℕ} (q w : ℕ)
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H : _root_.Matrix (Fin n) (Fin n) (ZMod q)} (hH : IsUnit H) :
    IsHTagTrapdoorMod q w (taggedMatrixMod q w Abar R H) R H :=
  ⟨taggedMatrixMod_mul_trapdoorTransform q w Abar R H, hH⟩

/-- Exact equality between `taggedMatrixMod (2 ^ w) w` and `Basic.taggedMatrix w`. -/
@[simp, scoped grind =]
theorem taggedMatrixMod_two_pow {n mbar w : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    taggedMatrixMod (2 ^ w) w Abar R H = taggedMatrix w Abar R H := by
  simp only [taggedMatrixMod, taggedMatrix, taggedRightBlockMod, taggedRightBlock,
    gadgetMatrixMod_two_pow]

/-- Flatten the `(Fin n × Fin w)` columns of a trapdoor matrix `R` into `Fin (n * w)`. -/
@[expose] def flattenTrapdoor {mbar n w : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    _root_.Matrix (Fin mbar) (Fin (n * w)) ℤ :=
  fun j k => R j (finProdFinEquiv.symm k)

/-- Convert a block-indexed `n × (mbar + n * w)` matrix into flat column indexing
`Matrix (Fin n) (Fin (mbar + n * w)) (ZMod q)`. -/
@[expose] def mpToModMatrix {n mbar w q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod q)) :
    _root_.Matrix (Fin n) (Fin (mbar + n * w)) (ZMod q) :=
  fun i c =>
    A i ((finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)) c)

end Cslib.Crypto.LWE.Trapdoor
