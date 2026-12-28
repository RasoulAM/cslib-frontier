/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.ApproxSum.DetRandomization
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Data.BitString.Sign.CharTwo
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GrenetPermanent
import CslibFrontier.Tactic.UniformRelabel

/-!
# Subdiagonal-1 Upper-Hessenberg Matrices, IK00/02 Randomization, and Branching-Program Matrices

Formalizes the matrix-level core of the Ishai-Kushilevitz (`IK00`/`IK02`) and
Applebaum-Ishai-Kushilevitz (`AIK04`/`AIK06`) randomized encoding construction over `ZMod 2`,
reusing `Cslib.Circuits.Boolean.IsHessenberg`, `randActMat`, and `randAct_bijective_fiber` from
`DetRandomization.lean` and `eq_det_submatrix_sub_one_of_eq_single_add_vecMul` from
`GrenetPermanent.lean`:

1. **Hessenberg elimination determinant decoder (`hessenbergCoeffs`, `hessenbergDet`,
   `hessenbergDet_eq_det`)** via an `O(m^2)`-operation elimination recurrence for any
   `Cslib.Circuits.Boolean.IsHessenberg` matrix over `ZMod 2`.
2. **Ishai-Kushilevitz matrix randomization (`ikRandPair`, `ikEncodeMatrix`,
   `ikMatrixDist_eq_sim`)**: bridges full `(l, r)` grids directly to `DetRandomization.lean`'s
   `randActMat` and derives exact zero-distance matrix simulation from `randAct_bijective_fiber`.
3. **Layered permutation branching-program matrices (`bpDim`, `bpMatrix`, `bpMatrix_det`)**: maps
   any nonempty `MonoidProgram` over `Equiv.Perm (Fin w)` to a subdiagonal-1 upper-Hessenberg
   matrix over `ZMod 2` whose determinant equals `1` iff `(P.eval x) s₀ = t₀`.

## Main definitions

* `Cslib.Crypto.RandomizedEncoding.AIK.hessenbergCoeffs`, `hessenbergDet`: `O(m^2)`-operation
  elimination recurrence and determinant decoder for subdiagonal-1 upper-Hessenberg Boolean
  matrices over `ZMod 2`.
* `Cslib.Crypto.RandomizedEncoding.AIK.canonHessenbergMatrix`, `ikRandPair`, `ikEncodeMatrix`:
  canonical Hessenberg matrix and Ishai-Kushilevitz randomization via `randActMat`.
* `Cslib.Crypto.RandomizedEncoding.AIK.bpDim`, `bpVertexLayer`, `bpVertexState`, `bpAdjBit`,
  `bpMatrix`: layered branching-program matrix of a permutation `MonoidProgram`.

## Main results

* `Cslib.Crypto.RandomizedEncoding.AIK.hessenbergDet_eq_det`: exactness of `hessenbergDet`.
* `Cslib.Crypto.RandomizedEncoding.AIK.ikMatrixDist_eq_sim`: exact zero-distance privacy of
  `ikEncodeMatrix` over uniform fair random bits.
* `Cslib.Crypto.RandomizedEncoding.AIK.bpMatrix_det`: `(bpMatrix P s₀ t₀ x).det = 1` iff
  `(P.eval x) s₀ = t₀`.

## References

* [Y. Ishai, E. Kushilevitz, *Perfect constant-round secure computation via perfect randomizing
  polynomials*][IshaiKushilevitz2002].
* B. Applebaum, Y. Ishai, E. Kushilevitz, *Cryptography in NC^0*, FOCS 2004 / SIAM J. Comput.,
  2006.
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `1f3b8cd2505f40b405200935a2c6ad4ab6119073`), authored by Samuel Schlesinger:
  - [DetRandomization.lean](https://github.com/cslib-community/cslib-frontier/blob/1f3b8cd2505f40b405200935a2c6ad4ab6119073/CslibFrontier/Computability/Circuit/Boolean/HardnessAmplification/ApproxSum/DetRandomization.lean)
    (`IsHessenberg`, `unitUpperMat`, `colShiftMat`, `randActMat`, `randAct`, `det_randActMat`,
    `isHessenberg_randActMat`, `randAct_bijective_fiber`).
  - `CslibFrontier/Foundations/LinearAlgebra/Matrix/GrenetPermanent.lean`
    (`eq_det_submatrix_sub_one_of_eq_single_add_vecMul`).
  - `CslibFrontier/Foundations/Data/BitString/ZModTwo.lean` and
    `CslibFrontier/Foundations/Data/BitString/Sign/CharTwo.lean`.
-/

public section

namespace Cslib.Crypto.RandomizedEncoding.AIK

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Probability
open scoped Matrix

/-! ### 1. Hessenberg Elimination Determinant Decoder over `ZMod 2` -/

/-- Elimination coefficients `[c_{m-1}, ..., c₀]` (head-first, in reverse index order) for an
`m × m` subdiagonal-1 upper-Hessenberg Boolean matrix `H`, satisfying
`c_j = H 0 j ⊕ ⨁_{k < j} (c_k ∧ H (k + 1) j)`. Accumulates `cj :: acc` and walks `acc` directly
with `List.foldl` (an `O(m^2)`-operation elimination recurrence with no `List.getD` or snoc). -/
@[expose] def hessenbergCoeffs (H : ℕ → ℕ → Bool) (m : ℕ) : List Bool :=
  (List.range m).foldl (fun acc j =>
    let cj := (acc.foldl (fun (s, r) ck => (xor s (ck && H r j), r - 1)) (H 0 j, j)).1
    cj :: acc) []

/-- Determinant decoder for an `m × m` subdiagonal-1 upper-Hessenberg Boolean matrix over `ZMod 2`,
returning the head elimination coefficient `c_{m-1}` (and `true`, representing `1`, when `m = 0`)
via the `O(m^2)`-operation elimination recurrence `hessenbergCoeffs`. -/
@[expose] def hessenbergDet (H : ℕ → ℕ → Bool) (m : ℕ) : Bool :=
  (hessenbergCoeffs H m).headD true

private theorem hessenbergCoeffs_succ (H : ℕ → ℕ → Bool) (m : ℕ) :
    hessenbergCoeffs H (m + 1) =
      ((hessenbergCoeffs H m).foldl (fun (s, r) ck => (xor s (ck && H r m), r - 1))
        (H 0 m, m)).1 :: hessenbergCoeffs H m := by
  simp [hessenbergCoeffs, List.range_succ]

/-- Length of `hessenbergCoeffs H m`. -/
@[simp, scoped grind =]
theorem length_hessenbergCoeffs (H : ℕ → ℕ → Bool) (m : ℕ) :
    (hessenbergCoeffs H m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [hessenbergCoeffs_succ, ih]

private theorem foldl_hessenbergStep_fst (g : ℕ → Bool) :
    ∀ (l : List Bool) (s : Bool) (r : ℕ), l.length ≤ r →
      bitVal (ZMod 2)
        (l.foldl (fun (acc, k) ck => (xor acc (ck && g k), k - 1)) (s, r)).1 =
        bitVal (ZMod 2) s +
          ∑ t : Fin l.length, bitVal (ZMod 2) l[t] * bitVal (ZMod 2) (g (r - t.val))
  | [], s, r, _ => by simp
  | a :: l, s, r, hr => by
    simp only [List.foldl_cons, List.length_cons] at hr ⊢
    rw [foldl_hessenbergStep_fst g l (xor s (a && g r)) (r - 1) (by omega),
      bitVal_xor_of_char_two, Fin.sum_univ_succ, add_assoc]
    congr 1
    refine congrArg₂ (· + ·) ?_
      (Finset.sum_congr rfl fun t _ => by simp [Nat.sub_sub, Nat.add_comm])
    by_cases ha : a <;> by_cases hgr : g r <;> simp [ha, hgr, bitVal]

/-- Triangular elimination recurrence specification of `hessenbergCoeffs`: index `m - 1 - j` holds
coefficient `c_j = H 0 j + ∑_{k < j} c_k * H (k + 1) j` over `ZMod 2`. -/
theorem hessenbergCoeffs_spec (H : ℕ → ℕ → Bool) (m : ℕ) (j : ℕ) (hj : j < m) :
    bitVal (ZMod 2)
      ((hessenbergCoeffs H m)[m - 1 - j]'(by rw [length_hessenbergCoeffs]; omega)) =
      bitVal (ZMod 2) (H 0 j) +
        ∑ k : Fin j,
          bitVal (ZMod 2)
            ((hessenbergCoeffs H m)[m - 1 - k.val]'(by rw [length_hessenbergCoeffs]; omega)) *
            bitVal (ZMod 2) (H (k.val + 1) j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hidx : ∀ (i : ℕ) (hi : i < m),
        (hessenbergCoeffs H (m + 1))[m - i]'(by rw [length_hessenbergCoeffs]; omega) =
          (hessenbergCoeffs H m)[m - 1 - i]'(by rw [length_hessenbergCoeffs]; omega) :=
      fun i hi => by
        simp only [hessenbergCoeffs_succ, show m - i = (m - 1 - i) + 1 by omega,
          List.getElem_cons_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | hjeq
    · simpa only [Nat.add_sub_cancel, hidx j hlt] using (ih hlt).trans <| congrArg _ <|
        Finset.sum_congr rfl fun k _ => by
          simp only [hidx k.val (k.isLt.trans hlt)]
    · subst j
      simp only [Nat.add_sub_cancel, Nat.sub_self, hessenbergCoeffs_succ, List.getElem_cons_zero]
      rw [foldl_hessenbergStep_fst (fun r => H r m) (hessenbergCoeffs H m) (H 0 m) m
        (by rw [length_hessenbergCoeffs])]
      congr 1
      have hlen : (hessenbergCoeffs H m).length = m := length_hessenbergCoeffs H m
      refine Finset.sum_nbij (fun t : Fin (hessenbergCoeffs H m).length =>
          (⟨m - 1 - t.val, by have := t.isLt; omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ _ t₂ _ h => Fin.ext <| by
          have h1 := t₁.isLt; have h2 := t₂.isLt
          have hv := congrArg Fin.val h; dsimp at hv; omega)
        (fun k _ => ⟨⟨m - 1 - k.val, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩)
        (fun t _ => ?_)
      have ht : t.val < m := by have := t.isLt; omega
      have hsucc : (m - 1 - t.val) + 1 = m - t.val := by omega
      simp only [show m - (m - 1 - t.val) = t.val + 1 by omega, List.getElem_cons_succ, hsucc]
      rfl

/-- **Exactness of `hessenbergDet`**: for any `m` and `IsHessenberg` matrix `H` over `ZMod 2`,
`hessenbergDet` computes `H.det`. -/
theorem hessenbergDet_eq_det {m : ℕ} (H : Matrix (Fin m) (Fin m) (ZMod 2))
    (hH : IsHessenberg H) :
    bitVal (ZMod 2)
      (hessenbergDet
        (fun i j => if hi : i < m then if hj : j < m then
          bitEquiv (H ⟨i, hi⟩ ⟨j, hj⟩) else false else false) m) = H.det := by
  cases m with
  | zero => simp [hessenbergDet, hessenbergCoeffs, Matrix.det_isEmpty]
  | succ k =>
    let Hf : ℕ → ℕ → Bool := fun i j =>
      if hi : i < k + 1 then if hj : j < k + 1 then bitEquiv (H ⟨i, hi⟩ ⟨j, hj⟩) else false
      else false
    let c : Fin (k + 1) → ZMod 2 := fun j =>
      bitVal (ZMod 2) ((hessenbergCoeffs Hf (k + 1))[k - j.val]'(by
        rw [length_hessenbergCoeffs]; omega))
    have hHf : ∀ (i j : ℕ) (hi : i < k + 1) (hj : j < k + 1),
        bitVal (ZMod 2) (Hf i j) = H ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj => by
      simp only [Hf, hi, hj, ↓reduceDIte, ← bitEquiv_symm_apply, bitEquiv.symm_apply_apply]
    let v : Fin (k + 1) → ZMod 2 := Fin.cons 1 fun i : Fin k => c i.castSucc
    have hvH : v ᵥ* H = Pi.single (Fin.last k) (c (Fin.last k)) := funext fun j => by
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
      simp only [v, Fin.cons_zero, one_mul, Fin.cons_succ]
      have hcj : c j = H 0 j + ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val),
          c i.castSucc * H i.succ j := by
        refine (hessenbergCoeffs_spec Hf (k + 1) j.val j.isLt).trans ?_
        rw [hHf 0 j.val (Nat.zero_lt_succ k) j.isLt]
        congr 1
        refine Finset.sum_nbij (fun t : Fin j.val => (⟨t.val, by omega⟩ : Fin k))
          (fun _ _ => by simp) (fun _ _ _ _ h => Fin.ext (by simpa using h))
          (fun i hi => ⟨⟨i.val, by simpa using hi⟩, Finset.mem_univ _, rfl⟩) fun t _ => ?_
        rw [hHf (t.val + 1) j.val (by omega) j.isLt]
        rfl
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < j.val),
        ← add_assoc, ← hcj]
      by_cases hj : j = Fin.last k
      · subst hj
        rw [Pi.single_eq_same, Finset.sum_eq_zero (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hi
          omega), add_zero]
      · have hlt : j.val < k := by
          have := j.isLt
          have : j.val ≠ k := fun h => hj (Fin.ext h)
          omega
        rw [Pi.single_eq_of_ne hj, Finset.sum_eq_single (⟨j.val, hlt⟩ : Fin k) (fun i hi hne => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
          simp [hH.1 i.succ j (Nat.succ_lt_succ (by omega))]) (by simp),
          hH.2 ((⟨j.val, hlt⟩ : Fin k).succ) j rfl, mul_one,
          show (⟨j.val, hlt⟩ : Fin k).castSucc = j from Fin.ext rfl, CharTwo.add_self_eq_zero]
    have hsub_det : (H.submatrix Fin.succ Fin.castSucc).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular fun i j hij => hH.1 i.succ j.castSucc (by grind),
        Finset.prod_eq_one fun i _ => hH.2 i.succ i.castSucc rfl]
    have hadj := congrFun (congrArg (· ᵥ* H.adjugate) hvH) 0
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Pi.smul_apply, smul_eq_mul, show v 0 = 1 from rfl, mul_one, Matrix.single_vecMul,
      Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.adjugate_fin_succ_eq_det_submatrix,
      Fin.succAbove_zero, Fin.succAbove_last, CharTwo.neg_one_eq_one, one_pow, one_mul,
      hsub_det, mul_one] at hadj
    have hhead : hessenbergDet Hf (k + 1) =
        (hessenbergCoeffs Hf (k + 1))[0]'(by rw [length_hessenbergCoeffs]; omega) := by
      simp [hessenbergDet, hessenbergCoeffs_succ]
    simpa only [c, Fin.val_last, Nat.sub_self, ← hhead] using hadj.symm

/-! ### 2. Ishai-Kushilevitz (`IK00`/`IK02`) Matrix Randomization via `DetRandomization.lean` -/

/-- Canonical subdiagonal-1 upper-Hessenberg matrix of size `m × m` with determinant `bitVal b`
(for `1 ≤ m`): `1`s on the subdiagonal, `bitVal b` at `(0, m - 1)`, and `0` elsewhere. -/
@[expose] def canonHessenbergMatrix (m : ℕ) (b : Bool) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val = j.val + 1 then 1
    else if i.val = 0 ∧ j.val + 1 = m then bitVal (ZMod 2) b
    else 0

/-- `canonHessenbergMatrix m b` is subdiagonal-1 upper-Hessenberg (`IsHessenberg`). -/
theorem isHessenberg_canonHessenbergMatrix (m : ℕ) (b : Bool) :
    IsHessenberg (canonHessenbergMatrix m b) := by
  refine ⟨fun i j hij => ?_, fun i j hij => by simp [canonHessenbergMatrix, hij]⟩
  simp [canonHessenbergMatrix, show i.val ≠ j.val + 1 by omega, show i.val ≠ 0 by omega]

/-- For `1 ≤ m`, `(canonHessenbergMatrix m b).det = bitVal (ZMod 2) b`. -/
theorem det_canonHessenbergMatrix {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    (canonHessenbergMatrix m b).det = bitVal (ZMod 2) b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last k)
    (fun j _ hj => by simp [canonHessenbergMatrix, show j.val ≠ k from fun h => hj (Fin.ext h)])
    (by simp), CharTwo.neg_one_eq_one, one_pow, one_mul, Fin.succAbove_last,
    Matrix.det_of_isUpperTriangular fun i j hij =>
      (isHessenberg_canonHessenbergMatrix (k + 1) b).1 i.succ j.castSucc (by grind),
    Finset.prod_eq_one fun i _ =>
      (isHessenberg_canonHessenbergMatrix (k + 1) b).2 i.succ i.castSucc rfl, mul_one]
  simp [canonHessenbergMatrix]

/-- Extract the active `DetRandomization.RandPair m` from full `(l, r)` bit grids. -/
@[expose] def ikRandPair {m : ℕ} (l : Fin m → Fin m → Bool) (r : Fin m → Bool) :
    RandPair m :=
  (fun p => l p.val.1 p.val.2, fun k => r ⟨k.val, by omega⟩)

/-- Ishai-Kushilevitz matrix randomization `L * M * R` over `ZMod 2`, directly delegating to
`Cslib.Circuits.Boolean.randActMat`. -/
@[expose] def ikEncodeMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (l : Fin m → Fin m → Bool) (r : Fin m → Bool) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  randActMat (ikRandPair l r) M

/-- `ikEncodeMatrix` preserves determinants. -/
@[simp, scoped grind =]
theorem det_ikEncodeMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (l : Fin m → Fin m → Bool) (r : Fin m → Bool) :
    (ikEncodeMatrix M l r).det = M.det :=
  det_randActMat (ikRandPair l r) M

/-- `ikEncodeMatrix` preserves `IsHessenberg`. -/
theorem isHessenberg_ikEncodeMatrix {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hM : IsHessenberg M) (l : Fin m → Fin m → Bool) (r : Fin m → Bool) :
    IsHessenberg (ikEncodeMatrix M l r) :=
  isHessenberg_randActMat (ikRandPair l r) hM

private def splitIKGrid (m : ℕ) :
    ((Fin m → Fin m → Bool) × (Fin m → Bool)) ≃
      RandPair m × (({p : Fin m × Fin m // ¬p.1.val < p.2.val} → Bool) ×
        ({i : Fin m // ¬i.val < m - 1} → Bool)) :=
  (Equiv.prodCongr
    ({ toFun := fun l => (fun p => l p.val.1 p.val.2, fun p => l p.val.1 p.val.2)
       invFun := fun pq i j => if h : i.val < j.val then pq.1 ⟨(i, j), h⟩ else pq.2 ⟨(i, j), h⟩
       left_inv := fun l => funext fun i => funext fun j => by dsimp; split_ifs <;> rfl
       right_inv := fun pq => Prod.ext (funext fun ⟨⟨i, j⟩, h⟩ => by simp [h])
         (funext fun ⟨⟨i, j⟩, h⟩ => by simp [h]) } :
      (Fin m → Fin m → Bool) ≃
        (StrictUpperIdx m → Bool) × ({p : Fin m × Fin m // ¬p.1.val < p.2.val} → Bool))
    ({ toFun := fun r => (fun k => r ⟨k.val, by omega⟩, fun i => r i.val)
       invFun := fun pq i => if h : i.val < m - 1 then pq.1 ⟨i.val, h⟩ else pq.2 ⟨i, h⟩
       left_inv := fun r => funext fun i => by dsimp; split_ifs <;> rfl
       right_inv := fun pq => Prod.ext (funext fun k => by simp [k.isLt])
         (funext fun ⟨i, h⟩ => by simp [h]) } :
      (Fin m → Bool) ≃
        (Fin (m - 1) → Bool) × ({i : Fin m // ¬i.val < m - 1} → Bool))).trans
    (Equiv.prodProdProdComm _ _ _ _)

private theorem ikEncodeMatrix_dist_active {m : ℕ} (N : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (PMF.uniformOfFintype ((Fin m → Fin m → Bool) × (Fin m → Bool))).map
      (fun lr => ikEncodeMatrix N lr.1 lr.2) =
    (PMF.uniformOfFintype (RandPair m)).map (fun p => randActMat p N) := by
  have heq : (PMF.uniformOfFintype ((Fin m → Fin m → Bool) × (Fin m → Bool))).map
      (fun lr => ikEncodeMatrix N lr.1 lr.2) =
      (PMF.uniformOfFintype
        (RandPair m × (({p : Fin m × Fin m // ¬p.1.val < p.2.val} → Bool) ×
          ({i : Fin m // ¬i.val < m - 1} → Bool)))).map
        (fun q => randActMat q.1 N) := by
    relabel_uniform (splitIKGrid m) with lr
  rw [heq, ← PMF.uniformOfFintype_prod]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const]

/-- **Exact zero-distance privacy of `ikEncodeMatrix`**: over uniform full grids `(l, r)`, the
distribution of `L * M * R` depends only on `M.det`, matching `L * canonHessenbergMatrix m b * R`
whenever `M.det = bitVal (ZMod 2) b`. Proved directly via `randAct_bijective_fiber` from
`DetRandomization.lean`. -/
theorem ikMatrixDist_eq_sim {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hM : IsHessenberg M) (b : Bool) (hdet : M.det = bitVal (ZMod 2) b) :
    (PMF.uniformOfFintype ((Fin m → Fin m → Bool) × (Fin m → Bool))).map
      (fun lr => ikEncodeMatrix M lr.1 lr.2) =
    (PMF.uniformOfFintype ((Fin m → Fin m → Bool) × (Fin m → Bool))).map
      (fun lr => ikEncodeMatrix (canonHessenbergMatrix m b) lr.1 lr.2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim M (canonHessenbergMatrix 0 b)]
  · rw [ikEncodeMatrix_dist_active M, ikEncodeMatrix_dist_active (canonHessenbergMatrix m b)]
    have hC := isHessenberg_canonHessenbergMatrix m b
    have hdetU : detHessenberg (upperOfMatrix (canonHessenbergMatrix m b)) =
        detHessenberg (upperOfMatrix M) := by
      simp only [detHessenberg, hessenbergOfUpper_upperOfMatrix hC,
        hessenbergOfUpper_upperOfMatrix hM, det_canonHessenbergMatrix hm b, hdet]
    let eM := Equiv.ofBijective _ (randAct_bijective_fiber hm (upperOfMatrix M))
    let eC := Equiv.ofBijective _
      (randAct_bijective_fiber hm (upperOfMatrix (canonHessenbergMatrix m b)))
    let e : RandPair m ≃ RandPair m :=
      eM.trans ((Equiv.subtypeEquivRight fun _ => by rw [hdetU]).trans eC.symm)
    relabel_uniform e with p
    have hact : randAct (e p) (upperOfMatrix (canonHessenbergMatrix m b)) =
        randAct p (upperOfMatrix M) :=
      congrArg Subtype.val (eC.apply_symm_apply ⟨randAct p (upperOfMatrix M),
        (detHessenberg_randAct p _).trans hdetU.symm⟩)
    have h1 := hessenbergOfUpper_upperOfMatrix (isHessenberg_randActMat p hM)
    have h2 := hessenbergOfUpper_upperOfMatrix (isHessenberg_randActMat (e p) hC)
    rw [← h1, ← h2]
    exact congrArg hessenbergOfUpper (by
      simpa only [randAct, hessenbergOfUpper_upperOfMatrix hM, hessenbergOfUpper_upperOfMatrix hC]
        using hact.symm)

/-! ### 3. Layered Branching-Program Matrix of a Permutation `MonoidProgram` -/

/-- Matrix dimension `1 + w * (L - 1)` for a layered branching program of width `w`
and length `L`. -/
@[expose] def bpDim (w L : ℕ) : ℕ :=
  1 + w * (L - 1)

/-- `bpDim w L` is always at least `1`. -/
@[simp]
theorem one_le_bpDim (w L : ℕ) : 1 ≤ bpDim w L := by
  simp [bpDim]

/-- Layer index (`0 .. L`) of a vertex `v < bpDim w L + 1` in the layered DAG. -/
@[expose] def bpVertexLayer (w L v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v = bpDim w L then L
  else (v - 1) / w + 1

/-- State in `Fin w` of a vertex `v` in the layered DAG (with start `s₀` at `0` and target `t₀`
at `bpDim w L`). -/
@[expose] def bpVertexState {w : ℕ} (L : ℕ) (s₀ t₀ : Fin w) (v : ℕ) : Fin w :=
  if v = 0 then s₀
  else if v = bpDim w L then t₀
  else ⟨(v - 1) % w, Nat.mod_lt _ s₀.pos⟩

/-- Evaluate the single directed-edge indicator `(u → v)` in the layered branching program of
`P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))` (executing `P.toList` right-to-left, so
layer `ℓ` executes instruction `P.toList[L - 1 - ℓ]`). -/
@[expose] def bpAdjBit {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w)
    (x : BitString n) (u v : Fin (bpDim w P.toList.length + 1)) : Bool :=
  let L := P.toList.length
  let lu := bpVertexLayer w L u.val
  let lv := bpVertexLayer w L v.val
  if h : lu + 1 = lv ∧ lu < L then
    let instr := P.toList[L - 1 - lu]'(by omega)
    let su := bpVertexState L s₀ t₀ u.val
    let sv := bpVertexState L s₀ t₀ v.val
    decide (instr.eval x su = sv)
  else false

/-- The `bpDim w L × bpDim w L` Ishai-Kushilevitz matrix `M(x)` over `ZMod 2` of a permutation
branching program `P`, obtained by deleting column `0` and row `bpDim w L` from `A(x) - 1`. -/
@[expose] def bpMatrix {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w)
    (x : BitString n) :
    Matrix (Fin (bpDim w P.toList.length)) (Fin (bpDim w P.toList.length)) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val = j.val + 1 then 1
    else bitVal (ZMod 2) (bpAdjBit P s₀ t₀ x i.castSucc j.succ)

private theorem bpAdjBit_eq_false_of_ge {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w)))
    (s₀ t₀ : Fin w) (x : BitString n)
    (u v : Fin (bpDim w P.toList.length + 1)) (hge : v.val ≤ u.val) :
    bpAdjBit P s₀ t₀ x u v = false := by
  dsimp only [bpAdjBit]
  split_ifs with h
  · exfalso
    rcases h with ⟨hstep, hlt⟩
    dsimp only [bpVertexLayer] at hstep hlt
    have hu_le : u.val ≤ bpDim w P.toList.length := Nat.le_of_lt_succ u.isLt
    have hv_le : v.val ≤ bpDim w P.toList.length := Nat.le_of_lt_succ v.isLt
    split_ifs at hstep hlt <;> simp_all [bpDim]
    · omega
    · have := Nat.div_le_div_right (c := w) (show v.val - 1 ≤ u.val - 1 by omega)
      omega
  · rfl

/-- `bpMatrix` is subdiagonal-1 upper-Hessenberg (`IsHessenberg`) for any permutation branching
program `P`. -/
theorem isHessenberg_bpMatrix {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w)))
    (s₀ t₀ : Fin w) (x : BitString n) :
    IsHessenberg (bpMatrix P s₀ t₀ x) := by
  refine ⟨fun i j hij => ?_, fun i j hij => by simp [bpMatrix, hij]⟩
  simp [bpMatrix, show i.val ≠ j.val + 1 by omega,
    bpAdjBit_eq_false_of_ge P s₀ t₀ x i.castSucc j.succ (by simp; omega)]

private def bpTraceState {n w : ℕ} (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w)))
    (s₀ : Fin w) (x : BitString n) : ℕ → Fin w
  | 0 => s₀
  | ℓ + 1 =>
    if h : ℓ < P.toList.length then
      (P.toList[P.toList.length - 1 - ℓ]'(by omega)).eval x (bpTraceState P s₀ x ℓ)
    else bpTraceState P s₀ x ℓ

private theorem bpTraceState_length {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ : Fin w) (x : BitString n) :
    bpTraceState P s₀ x P.toList.length = (P.eval x) s₀ := by
  suffices ∀ ℓ ≤ P.toList.length,
      bpTraceState P s₀ x ℓ = ((P.toList.drop (P.toList.length - ℓ)).map (·.eval x)).prod s₀ by
    simpa [MonoidProgram.eval_eq_prod] using this P.toList.length le_rfl
  intro ℓ
  induction ℓ with
  | zero => intro _; simp [bpTraceState]
  | succ ℓ ih =>
    intro hℓ
    have hdrop := (List.cons_getElem_drop_succ (l := P.toList)
      (n := P.toList.length - 1 - ℓ) (h := by omega)).symm
    rw [show P.toList.length - 1 - ℓ + 1 = P.toList.length - ℓ by omega] at hdrop
    simp [bpTraceState, Nat.lt_of_succ_le hℓ, ih (Nat.le_of_succ_le hℓ),
      show P.toList.length - (ℓ + 1) = P.toList.length - 1 - ℓ by omega, hdrop]

private def bpReachVec {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w) (x : BitString n) :
    Fin (bpDim w P.toList.length + 1) → ZMod 2 := fun u =>
  bitVal (ZMod 2) (decide (bpTraceState P s₀ x (bpVertexLayer w P.toList.length u.val) =
    bpVertexState P.toList.length s₀ t₀ u.val))

private theorem bpReachVec_eq_single_add_vecMul {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (hL : 1 ≤ P.toList.length)
    (s₀ t₀ : Fin w) (x : BitString n) :
    bpReachVec P s₀ t₀ x = Pi.single 0 1 +
      bpReachVec P s₀ t₀ x ᵥ* Matrix.of (fun u v => bitVal (ZMod 2) (bpAdjBit P s₀ t₀ x u v)) := by
  set L := P.toList.length
  funext v
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
  by_cases hv0 : v = 0
  · simp [hv0, bpReachVec, bpVertexLayer, bpVertexState, bpTraceState,
      fun u => bpAdjBit_eq_false_of_ge P s₀ t₀ x u 0 (Nat.zero_le _)]
  · rw [Pi.single_eq_of_ne hv0, zero_add]
    have hlv : 1 ≤ bpVertexLayer w L v.val ∧ bpVertexLayer w L v.val ≤ L := by
      dsimp only [bpVertexLayer]
      split_ifs with h1 h2
      · exact absurd (Fin.ext h1) hv0
      · exact ⟨hL, le_rfl⟩
      · have hv : v.val < bpDim w L + 1 := v.isLt
        simp only [bpDim, Nat.mul_comm w (L - 1)] at hv h2
        exact ⟨Nat.succ_le_succ (Nat.zero_le _),
          (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul s₀.pos).2 (by omega))).trans (Nat.sub_le L 1)⟩
    set ℓ := bpVertexLayer w L v.val - 1
    set s := bpTraceState P s₀ x ℓ
    have hmid (hℓ1 : 1 ≤ ℓ) : 1 + (ℓ - 1) * w + s.val < bpDim w L := by
      rw [bpDim]
      nlinarith [s.isLt, show ℓ - 1 + 1 ≤ L - 1 by omega]
    let uPrev : Fin _ := if h0 : ℓ = 0 then 0
      else ⟨1 + (ℓ - 1) * w + s.val, (hmid (by omega)).trans (Nat.lt_succ_self _)⟩
    have huPrev : bpVertexLayer w L uPrev.val = ℓ ∧ bpVertexState L s₀ t₀ uPrev.val = s := by
      dsimp only [uPrev]
      split_ifs with h0
      · simp [bpVertexLayer, bpVertexState, s, h0, bpTraceState]
      · simp [bpVertexLayer, bpVertexState, ne_of_lt (hmid (by omega)),
          show 1 + (ℓ - 1) * w + s.val - 1 = s.val + (ℓ - 1) * w by omega,
          Nat.add_mul_div_right _ _ s₀.pos, Nat.div_eq_of_lt s.isLt, Nat.mod_eq_of_lt s.isLt]
        omega
    rw [Finset.sum_eq_single uPrev (fun u _ huP => by
      by_cases hstep : bpVertexLayer w L u.val + 1 = bpVertexLayer w L v.val ∧
          bpVertexLayer w L u.val < L
      · have hlu : bpVertexLayer w L u.val = ℓ := by omega
        have hst : s ≠ bpVertexState L s₀ t₀ u.val := fun heq => huP <| Fin.ext <| by
          dsimp only [uPrev, bpVertexLayer, bpVertexState] at hlu heq ⊢
          have hq : 0 ≤ (u.val - 1) / w := Nat.zero_le _
          split_ifs at hlu heq ⊢ <;> simp only [Fin.val_zero] <;> try omega
          have hdm := (show (u.val - 1) / w = ℓ - 1 by omega) ▸ Nat.div_add_mod' (u.val - 1) w
          simp only [heq]
          omega
        simp [bpReachVec, L, hlu, s, hst]
      · simp [bpAdjBit, L, hstep]) (by simp)]
    simp [bpReachVec, bpAdjBit, L, huPrev.1, huPrev.2,
      show bpVertexLayer w L v.val = ℓ + 1 by omega, show ℓ < L by omega, bpTraceState, s]

/-- **Branching-program determinant theorem**: for `1 ≤ P.toList.length`, the determinant of
`bpMatrix P s₀ t₀ x` over `ZMod 2` equals `1` iff `(P.eval x) s₀ = t₀`. Proved via
`Cslib.ForMathlib.Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul` from
`GrenetPermanent.lean`. -/
theorem bpMatrix_det {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (hL : 1 ≤ P.toList.length)
    (s₀ t₀ : Fin w) (x : BitString n) :
    (bpMatrix P s₀ t₀ x).det = bitVal (ZMod 2) (decide ((P.eval x) s₀ = t₀)) := by
  let N := Matrix.of fun u v => bitVal (ZMod 2) (bpAdjBit P s₀ t₀ x u v)
  have hdet := Cslib.ForMathlib.Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul N
    (fun u v hvu => by simp [N, bpAdjBit_eq_false_of_ge P s₀ t₀ x u v hvu])
    (bpReachVec_eq_single_add_vecMul P hL s₀ t₀ x)
  have hsub : (N - 1).submatrix Fin.castSucc Fin.succ = bpMatrix P s₀ t₀ x := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, N, bpMatrix,
      Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs with h
    · simp [bpAdjBit_eq_false_of_ge P s₀ t₀ x i.castSucc j.succ (by simp [h]),
        CharTwo.neg_one_eq_one]
    · simp
  rw [← hsub]
  simpa [bpReachVec, bpVertexLayer, bpVertexState, bpDim, bpTraceState_length] using hdet.symm

end Cslib.Crypto.RandomizedEncoding.AIK
