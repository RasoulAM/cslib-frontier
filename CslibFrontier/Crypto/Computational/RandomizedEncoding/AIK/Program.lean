/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Basic
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Hessenberg
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Foundations.BooleanAnalysis.DegreeProperties
import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UniformRelabel

/-!
# AIK04/06 `NC^0_4` Randomized Encoding of Permutation Branching Programs

Combines the Ishai-Kushilevitz (`IK00`/`IK02`) subdiagonal-1 upper-Hessenberg matrix randomization
from `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Hessenberg.lean` with the
Applebaum-Ishai-Kushilevitz (`AIK04`/`AIK06`) XOR-splitting locality-reduction gadget from
`CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Basic.lean` (built on `PSM.lean`'s
`kilianStep` and `kilianFiberEquiv`) to construct `aikEncodingOfProgram` for any permutation
branching program `P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))`.

## Main definitions

* `Cslib.Crypto.RandomizedEncoding.AIK.aikRandLen`, `aikOutLen`, `aikRandL`, `aikRandR`,
  `aikRandW`, `aikRandZ`, `aikMatrixTerm`, `aikOutIndexEquiv`: flat randomness and output layouts
  for the AIK matrix encoding.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikEncodeOfMatrix`, `aikDecodeOfDim`: matrix-level AIK
  encoder and `O(m^2)`-operation Hessenberg elimination decoder.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikEncodingOfProgram`: full `BitRandomizedEncoding n` of a
  permutation branching program.

## Main results

* `Cslib.Crypto.RandomizedEncoding.AIK.aikEncodingOfProgram_correct`,
  `aikEncodingOfProgram_private`, `aikEncodingOfProgram_splitLocality`,
  `aikEncodingOfProgram_locality`, `aikEncodingOfProgram_f2Degree`,
  `aikEncodingOfProgram_zDegree`, `aikEncodingOfProgram_comp_prg_zDegree`: exact correctness,
  perfect zero-distance privacy, split locality `(1, 3)`, total locality `≤ 4` (`NC^0_4`),
  `𝔽₂`-degree `≤ 3`, `ℤ`-degree `≤ 4`, and PRG-substituted `ℤ`-degree `≤ 3 * d + 1`.

## References

* B. Applebaum, Y. Ishai, E. Kushilevitz, *Cryptography in NC^0*, FOCS 2004 / SIAM J. Comput.,
  2006.
* [Y. Ishai, E. Kushilevitz, *Private simultaneous messages protocols with
  applications*][IshaiKushilevitz1997].
* [Y. Ishai, E. Kushilevitz, *Perfect constant-round secure computation via perfect randomizing
  polynomials*][IshaiKushilevitz2002].
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `1f3b8cd2505f40b405200935a2c6ad4ab6119073`):
  - Abdulrahman Diaa (`CslibFrontier/Crypto/Protocols/MPC/PSM.lean`),
    Vincent Liew (`CslibFrontier/Foundations/BooleanAnalysis/DegreeProperties.lean`),
    Vincent Liew and Jiahao Zhang (`CslibFrontier/Foundations/BooleanAnalysis/ZModTwoDegree.lean`),
    and Samuel Schlesinger (`CslibFrontier/Foundations/BooleanAnalysis/Degree.lean`,
    `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Hessenberg.lean`,
    `CslibFrontier/Foundations/LinearAlgebra/Matrix/GrenetPermanent.lean`).
-/

public section

namespace Cslib.Crypto.RandomizedEncoding.AIK

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Probability

/-! ### 1. Flat Randomness / Output Indexing and Matrix-Level AIK Encoding -/

/-- Randomness length of the AIK `NC^0_4` randomized encoding for an `m × m` matrix:
`m^2` bits for `L`, `m` bits for `R`, and `2 * (m * m)` bits (`w, z`) per `(i, j)` entry. -/
@[expose] def aikRandLen (m : ℕ) : ℕ :=
  m * m + m + m * m * (2 * (m * m))

/-- Output bit length of the AIK `NC^0_4` randomized encoding for an `m × m` matrix:
`2 * (m * m)` bits (`u, v`) per `(i, j)` matrix entry. -/
@[expose] def aikOutLen (m : ℕ) : ℕ :=
  m * m * (2 * (m * m))

/-- Index decomposition for an output bit `idx : Fin (aikOutLen m)` into block `(i, j)`, half
(`false` = `u`, `true` = `v`), and term index `t : Fin (m * m)`. -/
@[expose] def aikOutIndexEquiv (m : ℕ) :
    Fin (aikOutLen m) ≃ (Fin m × Fin m) × (Bool × Fin (m * m)) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr finProdFinEquiv.symm
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _))))

/-- Read the `L` bit grid from the flat randomness bit string `rand`. -/
@[expose] def aikRandL {m : ℕ} (rand : BitString (aikRandLen m)) (i j : Fin m) : Bool :=
  rand (finSumFinEquiv (.inl (finSumFinEquiv (.inl (finProdFinEquiv (i, j))))))

/-- Read the `R` bit vector from the flat randomness bit string `rand`. -/
@[expose] def aikRandR {m : ℕ} (rand : BitString (aikRandLen m)) (b : Fin m) : Bool :=
  rand (finSumFinEquiv (.inl (finSumFinEquiv (.inr b))))

/-- Read the `w` mask bit for entry `(i, j)` and term `(a, b)` from `rand`. -/
@[expose] def aikRandW {m : ℕ} (rand : BitString (aikRandLen m)) (i j a b : Fin m) : Bool :=
  rand (finSumFinEquiv (.inr (finProdFinEquiv
    (finProdFinEquiv (i, j),
      (finCongr (Nat.two_mul (m * m)).symm) (Fin.castAdd (m * m) (finProdFinEquiv (a, b)))))))

/-- Read the `z` chain bit for entry `(i, j)` and index `t < m * m - 1` from `rand`. -/
@[expose] def aikRandZ {m : ℕ} (rand : BitString (aikRandLen m)) (i j : Fin m)
    (t : Fin (m * m - 1)) : Bool :=
  rand (finSumFinEquiv (.inr (finProdFinEquiv
    (finProdFinEquiv (i, j),
      (finCongr (Nat.two_mul (m * m)).symm)
        (Fin.natAdd (m * m) ⟨t.val, by have := t.isLt; omega⟩)))))

/-- Single product term `L_{i, a} * M_{a, b} * R_{b, j}` in `(L * M * R)_{i, j}` as a `Bool`. -/
@[expose] def aikMatrixTerm {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (l : Fin m → Fin m → Bool) (r : Fin m → Bool) (i j a b : Fin m) : Bool :=
  (bitEquiv (unitUpperMat (ikRandPair l r).1 i a) && bitEquiv (M a b)) &&
    bitEquiv (colShiftMat (ikRandPair l r).2 b j)

private theorem parity_aikMatrixTerm {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (l : Fin m → Fin m → Bool) (r : Fin m → Bool) (i j : Fin m) :
    parity (m * m) (fun s : Fin (m * m) =>
      let ab := finProdFinEquiv.symm s
      aikMatrixTerm M l r i j ab.1 ab.2) =
      bitEquiv (ikEncodeMatrix M l r i j) := by
  apply bitEquiv.symm.injective
  rw [bitEquiv.symm_apply_apply, parity, parityOn_eq_sum, map_sum,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, aikMatrixTerm, ← Bool.mul_eq_and, map_mul,
    bitEquiv.symm_apply_apply, ikEncodeMatrix, randActMat, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Encode an `m × m` `ZMod 2` matrix `M` into `aikOutLen m` bits using `aikRandLen m` random
bits: applies `L * M * R` and splits every `(i, j)` entry via `xorSplitEncode`. -/
@[expose] def aikEncodeOfMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (rand : BitString (aikRandLen m)) : BitString (aikOutLen m) :=
  fun idx =>
    let ((i, j), (isV, t)) := aikOutIndexEquiv m idx
    let T : BitString (m * m) := fun s =>
      let ab := finProdFinEquiv.symm s
      aikMatrixTerm M (aikRandL rand) (aikRandR rand) i j ab.1 ab.2
    let w : BitString (m * m) := fun s =>
      let ab := finProdFinEquiv.symm s
      aikRandW rand i j ab.1 ab.2
    let uv := xorSplitEncode T w (aikRandZ rand i j)
    if isV then uv.2 t else uv.1 t

/-- Decode an `aikOutLen m`-bit AIK encoding by XORing each `(i, j)` block to recover the `m × m`
Hessenberg matrix `H` and computing `hessenbergDet H m`. -/
@[expose] def aikDecodeOfDim (m : ℕ) (enc : BitString (aikOutLen m)) : Bool :=
  let H : ℕ → ℕ → Bool := fun i j =>
    if hi : i < m then
      if hj : j < m then
        xorSplitDecode
          (fun t => enc ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (false, t))),
           fun t => enc ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (true, t))))
      else false
    else false
  hessenbergDet H m

private theorem aikDecodeOfDim_encode {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hM : IsHessenberg M) (rand : BitString (aikRandLen m)) :
    bitVal (ZMod 2) (aikDecodeOfDim m (aikEncodeOfMatrix M rand)) = M.det := by
  let H := ikEncodeMatrix M (aikRandL rand) (aikRandR rand)
  have hHfun : (fun i j =>
      if hi : i < m then if hj : j < m then
        xorSplitDecode
          (fun t => aikEncodeOfMatrix M rand
            ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (false, t))),
           fun t => aikEncodeOfMatrix M rand
            ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (true, t))))
      else false else false) =
      (fun i j => if hi : i < m then if hj : j < m then bitEquiv (H ⟨i, hi⟩ ⟨j, hj⟩)
        else false else false) := funext fun i => funext fun j => by
    split_ifs with hi hj
    · have heq : (fun t => aikEncodeOfMatrix M rand
            ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (false, t))),
          fun t => aikEncodeOfMatrix M rand
            ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (true, t)))) =
          xorSplitEncode
            (fun s => let ab := finProdFinEquiv.symm s
              aikMatrixTerm M (aikRandL rand) (aikRandR rand) ⟨i, hi⟩ ⟨j, hj⟩ ab.1 ab.2)
            (fun s => let ab := finProdFinEquiv.symm s
              aikRandW rand ⟨i, hi⟩ ⟨j, hj⟩ ab.1 ab.2)
            (aikRandZ rand ⟨i, hi⟩ ⟨j, hj⟩) :=
        Prod.ext (funext fun t => by simp [aikEncodeOfMatrix])
          (funext fun t => by simp [aikEncodeOfMatrix])
      rw [heq, xorSplitDecode_encode, parity_aikMatrixTerm]
    · rfl
    · rfl
  rw [aikDecodeOfDim, hHfun, hessenbergDet_eq_det H (isHessenberg_ikEncodeMatrix hM _ _),
    det_ikEncodeMatrix]

/-! ### 2. Perfect Zero-Distance Matrix-Level Simulation -/

private def aikRandIndexEquiv (m : ℕ) (hm : 1 ≤ m) :
    Fin (aikRandLen m) ≃
      ((Fin m × Fin m) ⊕ Fin m) ⊕
      ((Fin m × Fin m) × ((Fin (m * m) ⊕ Fin (m * m - 1)) ⊕ Fin 1)) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))
      (finProdFinEquiv.symm.trans
        (Equiv.prodCongr finProdFinEquiv.symm
          ((finCongr (show 2 * (m * m) = (m * m + (m * m - 1)) + 1 by
              have : 1 ≤ m * m := Nat.mul_pos hm hm; omega)).trans
            (finSumFinEquiv.symm.trans
              (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))))))

private def aikRandEquiv (m : ℕ) (hm : 1 ≤ m) :
    BitString (aikRandLen m) ≃
      (((Fin m → Fin m → Bool) × (Fin m → Bool)) ×
       ((Fin m × Fin m → BitString (m * m) × BitString (m * m - 1)) ×
        (Fin m × Fin m → Bool))) :=
  (Equiv.arrowCongr (aikRandIndexEquiv m hm) (Equiv.refl Bool)).trans <|
  (Equiv.sumArrowEquivProdArrow _ _ Bool).trans <|
  Equiv.prodCongr
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))
    ((Equiv.curry _ _ _).trans <|
      (Equiv.piCongrRight fun _ =>
        (Equiv.sumArrowEquivProdArrow _ _ Bool).trans
          (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ Bool)
            (Equiv.funUnique (Fin 1) Bool))).trans
      (Equiv.arrowProdEquivProdArrow _ _ _))

private def aikAssembleBlocks {m : ℕ}
    (blocks : Fin m × Fin m → BitString (m * m) × BitString (m * m)) : BitString (aikOutLen m) :=
  fun idx =>
    let ((i, j), (isV, t)) := aikOutIndexEquiv m idx
    if isV then (blocks (i, j)).2 t else (blocks (i, j)).1 t

private theorem aikEncodeOfMatrix_dist_factor {m : ℕ} (hm : 1 ≤ m)
    (N : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (PMF.uniformOfFintype (BitString (aikRandLen m))).map (aikEncodeOfMatrix N) =
      ((PMF.uniformOfFintype ((Fin m → Fin m → Bool) × (Fin m → Bool))).map
        (fun lr => ikEncodeMatrix N lr.1 lr.2)).bind fun H =>
          (PMF.uniformOfFintype (Fin m × Fin m → BitString (m * m) × BitString (m * m - 1))).map
            fun wz => aikAssembleBlocks fun ij =>
              xorSplitEncode (canonTerms (m * m) (bitEquiv (H ij.1 ij.2)))
                (wz ij).1 (wz ij).2 := by
  have hmm_pos : 1 ≤ m * m := Nat.mul_pos hm hm
  let terms (l : Fin m → Fin m → Bool) (r : Fin m → Bool) (ij : Fin m × Fin m) :
      BitString (m * m) := fun s =>
    let ab := finProdFinEquiv.symm s
    aikMatrixTerm N l r ij.1 ij.2 ab.1 ab.2
  have hsplit : (PMF.uniformOfFintype (BitString (aikRandLen m))).map (aikEncodeOfMatrix N) =
      (PMF.uniformOfFintype ((Fin m → Fin m → Bool) × (Fin m → Bool))).bind fun lr =>
        (PMF.uniformOfFintype (Fin m × Fin m → BitString (m * m) × BitString (m * m - 1))).map
          fun wz => aikAssembleBlocks fun ij =>
            xorSplitEncode (terms lr.1 lr.2 ij) (wz ij).1 (wz ij).2 := by
    have h1 : (PMF.uniformOfFintype (BitString (aikRandLen m))).map (aikEncodeOfMatrix N) =
        (PMF.uniformOfFintype
          (((Fin m → Fin m → Bool) × (Fin m → Bool)) ×
           ((Fin m × Fin m → BitString (m * m) × BitString (m * m - 1)) ×
            (Fin m × Fin m → Bool)))).map
          fun q => aikAssembleBlocks fun ij =>
            xorSplitEncode (terms q.1.1 q.1.2 ij) (q.2.1 ij).1 (q.2.1 ij).2 := by
      relabel_uniform (aikRandEquiv m hm) with rand
      have hLR : (aikRandEquiv m hm rand).1 = (aikRandL rand, aikRandR rand) :=
        Prod.ext (funext fun i => funext fun j => rfl) (funext fun b => rfl)
      have hWZ : ∀ ij : Fin m × Fin m, (aikRandEquiv m hm rand).2.1 ij =
          (fun s => let ab := finProdFinEquiv.symm s; aikRandW rand ij.1 ij.2 ab.1 ab.2,
           aikRandZ rand ij.1 ij.2) := fun ⟨i, j⟩ =>
        Prod.ext
          (funext fun s => by
            dsimp only [aikRandW]
            rw [Prod.mk.eta, Equiv.apply_symm_apply]
            rfl)
          (funext fun t => by
            dsimp only [aikRandEquiv, aikRandIndexEquiv, aikRandZ]
            congr 1)
      funext idx
      simp only [aikEncodeOfMatrix, aikAssembleBlocks, hLR, hWZ, terms]
    rw [h1, ← PMF.uniformOfFintype_prod]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      ← PMF.uniformOfFintype_prod, PMF.bind_const]
  rw [hsplit, PMF.bind_map]
  congr 1; funext lr
  let eBlocks : (Fin m × Fin m → BitString (m * m) × BitString (m * m - 1)) ≃
      (Fin m × Fin m → BitString (m * m) × BitString (m * m - 1)) :=
    Equiv.piCongrRight fun ij =>
      (xorSplitFiberEquiv (terms lr.1 lr.2 ij)).trans
        ((Equiv.subtypeEquivRight fun _ => by
          rw [parity_canonTerms hmm_pos, parity_aikMatrixTerm]).trans
          (xorSplitFiberEquiv
            (canonTerms (m * m) (bitEquiv (ikEncodeMatrix N lr.1 lr.2 ij.1 ij.2)))).symm)
  relabel_uniform eBlocks with wz
  congr 1; funext ij
  rw [← xorSplitFiberEquiv_val _ (eBlocks wz ij)]
  simp only [eBlocks, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply, Equiv.apply_symm_apply, xorSplitFiberEquiv_val]

/-! ### 3. AIK Randomized Encoding of a Permutation Branching Program -/

/-- **AIK `NC^0_4` Randomized Encoding of a Permutation Branching Program**: given a
`MonoidProgram` `P` over `Equiv.Perm (Fin w)`, start state `s₀`, and target `t₀`, produces a
`BitRandomizedEncoding n` using `aikRandLen (bpDim w L)` fair random bits and
`aikOutLen (bpDim w L)` output bits. -/
@[expose] noncomputable def aikEncodingOfProgram {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w) :
    BitRandomizedEncoding n where
  randLen := aikRandLen (bpDim w P.toList.length)
  outLen := aikOutLen (bpDim w P.toList.length)
  encode x rand := aikEncodeOfMatrix (bpMatrix P s₀ t₀ x) rand
  decode enc := aikDecodeOfDim (bpDim w P.toList.length) enc
  sim b := aikEncodeOfMatrix (canonHessenbergMatrix (bpDim w P.toList.length) b) <$>
    ProbComp.uniform (BitString (aikRandLen (bpDim w P.toList.length)))

private theorem det_bpMatrix_eq_bitVal {n w : ℕ}
    {P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))}
    {σ : Equiv.Perm (Fin w)} {s₀ t₀ : Fin w} (hσs : σ s₀ = t₀) (hne : t₀ ≠ s₀)
    {f : BitString n → Bool} (hcomp : P.Computes σ f) (x : BitString n) :
    (bpMatrix P s₀ t₀ x).det = bitVal (ZMod 2) (f x) := by
  rcases Nat.eq_zero_or_pos P.toList.length with hL | hL
  · have heval : P.eval x = 1 := by
      rw [MonoidProgram.eval_eq_prod, List.eq_nil_of_length_eq_zero hL]; rfl
    have hfx : f x = false := by
      cases h : f x with
      | false => rfl
      | true =>
        have h1 : σ = 1 := by simpa [h, heval] using (hcomp x).symm
        exact absurd (by simpa [h1] using hσs.symm) hne
    have hM0 : bpMatrix P s₀ t₀ x = 0 := by
      ext i j
      have hi : i.val = 0 := by have := i.isLt; simp [bpDim, hL] at this; omega
      simp [bpMatrix, bpAdjBit, hi, hL]
    have : Nonempty (Fin (bpDim w P.toList.length)) := ⟨⟨0, one_le_bpDim w _⟩⟩
    rw [hfx, hM0, Matrix.det_zero]
    rfl
  · rw [bpMatrix_det P hL s₀ t₀ x, hcomp x]
    cases f x <;> simp [hσs, hne.symm]

/-- Exact correctness of `aikEncodingOfProgram` for any program `σ`-computing `f` with `σ s₀ = t₀`
and `t₀ ≠ s₀`. -/
theorem aikEncodingOfProgram_correct {n w : ℕ}
    {P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))}
    {σ : Equiv.Perm (Fin w)} {s₀ t₀ : Fin w} (hσs : σ s₀ = t₀) (hne : t₀ ≠ s₀)
    {f : BitString n → Bool} (hcomp : P.Computes σ f) :
    (aikEncodingOfProgram P s₀ t₀).IsCorrect f := fun x rand => by
  dsimp only [aikEncodingOfProgram] at rand ⊢
  apply bitEquiv.symm.injective
  rw [bitEquiv_symm_apply,
    aikDecodeOfDim_encode (isHessenberg_bpMatrix P s₀ t₀ x),
    det_bpMatrix_eq_bitVal hσs hne hcomp x, bitEquiv_symm_apply]

/-- Perfect zero-distance simulation privacy of `aikEncodingOfProgram`. -/
theorem aikEncodingOfProgram_private {n w : ℕ}
    {P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))}
    {σ : Equiv.Perm (Fin w)} {s₀ t₀ : Fin w} (hσs : σ s₀ = t₀) (hne : t₀ ≠ s₀)
    {f : BitString n → Bool} (hcomp : P.Computes σ f) :
    (aikEncodingOfProgram P s₀ t₀).IsPerfectlyPrivate f := fun x => by
  rw [BitRandomizedEncoding.encDist, BitRandomizedEncoding.simDist]
  dsimp only [aikEncodingOfProgram]
  rw [ProbComp.eval_map, ProbComp.eval_uniform]
  change (PMF.uniformOfFintype (BitString (aikRandLen (bpDim w P.toList.length)))).map
      (aikEncodeOfMatrix (bpMatrix P s₀ t₀ x)) =
    (PMF.uniformOfFintype (BitString (aikRandLen (bpDim w P.toList.length)))).map
      (aikEncodeOfMatrix (canonHessenbergMatrix (bpDim w P.toList.length) (f x)))
  rw [aikEncodeOfMatrix_dist_factor (one_le_bpDim w _) (bpMatrix P s₀ t₀ x),
    aikEncodeOfMatrix_dist_factor (one_le_bpDim w _) (canonHessenbergMatrix _ (f x)),
    ikMatrixDist_eq_sim (isHessenberg_bpMatrix P s₀ t₀ x) (f x)
      (det_bpMatrix_eq_bitVal hσs hne hcomp x)]

private theorem bpMatrix_entry_dependsOn_one {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w)
    (a b : Fin (bpDim w P.toList.length)) :
    ∃ SX : Finset (Fin n), SX.card ≤ 1 ∧
      ∀ x x' : BitString n, (∀ i ∈ SX, x i = x' i) →
        bpMatrix P s₀ t₀ x a b = bpMatrix P s₀ t₀ x' a b := by
  by_cases hsd : a.val = b.val + 1
  · exact ⟨∅, by simp, fun x x' _ => by simp [bpMatrix, hsd]⟩
  · by_cases h : bpVertexLayer w P.toList.length a.castSucc.val + 1 =
        bpVertexLayer w P.toList.length b.succ.val ∧
        bpVertexLayer w P.toList.length a.castSucc.val < P.toList.length
    · let instr := P.toList[P.toList.length - 1 -
        bpVertexLayer w P.toList.length a.castSucc.val]'(by omega)
      refine ⟨{instr.var}, by simp, fun x x' hxx' => ?_⟩
      simp only [bpMatrix, Matrix.of_apply, hsd, ↓reduceIte, bpAdjBit, h, and_self, ↓reduceDIte,
        Instruction.eval]
      exact congrArg (fun b' => bitVal (ZMod 2) (decide ((instr.select b')
        (bpVertexState P.toList.length s₀ t₀ a.castSucc.val) =
        bpVertexState P.toList.length s₀ t₀ b.succ.val)))
        (hxx' instr.var (Finset.mem_singleton_self _))
    · exact ⟨∅, by simp, fun x x' _ => by
        simp only [bpMatrix, Matrix.of_apply, hsd, ↓reduceIte, bpAdjBit, h, ↓reduceDIte]⟩

private theorem unitUpperMat_aikRand_congr {m : ℕ} {r r' : BitString (aikRandLen m)}
    {i a : Fin m} (hL : aikRandL r i a = aikRandL r' i a) :
    unitUpperMat (ikRandPair (aikRandL r) (aikRandR r)).1 i a =
    unitUpperMat (ikRandPair (aikRandL r') (aikRandR r')).1 i a := by
  dsimp only [unitUpperMat, ikRandPair, Matrix.of_apply]
  simp only [hL]

private theorem colShiftMat_aikRand_congr {m : ℕ} {r r' : BitString (aikRandLen m)}
    {b j : Fin m} (hR : aikRandR r b = aikRandR r' b) :
    colShiftMat (ikRandPair (aikRandL r) (aikRandR r)).2 b j =
    colShiftMat (ikRandPair (aikRandL r') (aikRandR r')).2 b j := by
  dsimp only [colShiftMat, ikRandPair, Matrix.of_apply]
  simp only [Fin.eta, hR]

/-- **Explicit split locality `(1, 3)`**: every output bit of `aikEncodingOfProgram` depends on at
most `1` input bit and at most `3` randomness bits. -/
theorem aikEncodingOfProgram_splitLocality {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w) :
    (aikEncodingOfProgram P s₀ t₀).HasSplitLocality 1 3 := by
  have hgo : ∀ {m : ℕ} (M : BitString n → Matrix (Fin m) (Fin m) (ZMod 2)),
      (∀ a b, ∃ SX : Finset (Fin n), SX.card ≤ 1 ∧
        ∀ x x', (∀ i ∈ SX, x i = x' i) → M x a b = M x' a b) →
      ∀ idx : Fin (aikOutLen m), ∃ (SX : Finset (Fin n)) (SR : Finset (Fin (aikRandLen m))),
        SX.card ≤ 1 ∧ SR.card ≤ 3 ∧ ∀ x x' r r', (∀ i ∈ SX, x i = x' i) →
          (∀ k ∈ SR, r k = r' k) →
          aikEncodeOfMatrix (M x) r idx = aikEncodeOfMatrix (M x') r' idx := by
    intro m M hdep idx
    rcases hidx : aikOutIndexEquiv m idx with ⟨⟨i, j⟩, ⟨isV, t⟩⟩
    rcases hab : finProdFinEquiv.symm t with ⟨a, b⟩
    let idxW : Fin (aikRandLen m) := finSumFinEquiv (.inr (finProdFinEquiv
      (finProdFinEquiv (i, j),
        (finCongr (Nat.two_mul (m * m)).symm) (Fin.castAdd (m * m) (finProdFinEquiv (a, b))))))
    cases isV
    · let idxL : Fin (aikRandLen m) :=
        finSumFinEquiv (.inl (finSumFinEquiv (.inl (finProdFinEquiv (i, a)))))
      let idxR : Fin (aikRandLen m) := finSumFinEquiv (.inl (finSumFinEquiv (.inr b)))
      obtain ⟨SX, hSX, hdepM⟩ := hdep a b
      refine ⟨SX, {idxL, idxR, idxW}, hSX, by finset_card, fun x x' r r' hxx' hrr' => ?_⟩
      simp only [aikEncodeOfMatrix, hidx, Bool.false_eq_true, ↓reduceIte, xorSplitEncode,
        aikMatrixTerm, hab,
        unitUpperMat_aikRand_congr (hrr' idxL (by simp)),
        colShiftMat_aikRand_congr (hrr' idxR (by simp)),
        hdepM x x' hxx', show aikRandW r i j a b = aikRandW r' i j a b from hrr' idxW (by simp)]
    · let zIdx (k : Fin (m * m - 1)) : Fin (aikRandLen m) := finSumFinEquiv (.inr (finProdFinEquiv
        (finProdFinEquiv (i, j),
          (finCongr (Nat.two_mul (m * m)).symm)
            (Fin.natAdd (m * m) ⟨k.val, k.isLt.trans_le (Nat.sub_le _ _)⟩))))
      let zL : Finset (Fin (aikRandLen m)) :=
        if h : 0 < t.val ∧ t.val < m * m then {zIdx ⟨t.val - 1, by omega⟩} else ∅
      let zR : Finset (Fin (aikRandLen m)) :=
        if h : 0 < t.val + 1 ∧ t.val + 1 < m * m then {zIdx ⟨t.val, by omega⟩} else ∅
      have hzCard : ∀ {p : Prop} [Decidable p] (f : p → Fin (aikRandLen m)),
          (if h : p then ({f h} : Finset _) else ∅).card ≤ 1 := fun _ => by split_ifs <;> simp
      have hzMem : ∀ {p : Prop} [Decidable p] {f : p → Fin (aikRandLen m)} (hp : p),
          f hp ∈ (if h : p then ({f h} : Finset _) else ∅) := fun hp => by simp [hp]
      refine ⟨∅, insert idxW (zL ∪ zR), by simp, ?_, fun x x' r r' _ hrr' => ?_⟩
      · have hzL : zL.card ≤ 1 := hzCard _
        have hzR : zR.card ≤ 1 := hzCard _
        finset_card [zL, zR, Finset.card_insert_le idxW (zL ∪ zR)]
      · simp only [aikEncodeOfMatrix, hidx, ↓reduceIte, xorSplitEncode_snd_eq, hab]
        congr 1
        · congr 1
          · split_ifs with h
            · exact hrr' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hzMem h)))
            · rfl
          · exact hrr' idxW (Finset.mem_insert_self _ _)
        · split_ifs with h
          · exact hrr' _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (hzMem h)))
          · rfl
  exact hgo (bpMatrix P s₀ t₀) (bpMatrix_entry_dependsOn_one P s₀ t₀)

/-- **Constant locality `≤ 4` (`NC^0_4`)** of `aikEncodingOfProgram`. -/
theorem aikEncodingOfProgram_locality {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w) :
    (aikEncodingOfProgram P s₀ t₀).HasLocality 4 :=
  (aikEncodingOfProgram_splitLocality P s₀ t₀).hasLocality

/-- **Algebraic `𝔽₂`-degree `≤ 3`** of `aikEncodingOfProgram`. -/
theorem aikEncodingOfProgram_f2Degree {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w) :
    (aikEncodingOfProgram P s₀ t₀).HasF2Degree 3 := by
  have hgo : ∀ {m : ℕ} (M : BitString n → Matrix (Fin m) (Fin m) (ZMod 2)),
      (∀ a b, ∃ SX : Finset (Fin n), SX.card ≤ 1 ∧
        ∀ x x', (∀ i ∈ SX, x i = x' i) → M x a b = M x' a b) →
      ∀ idx : Fin (aikOutLen m),
        totalDegree (fun xr : Fin n ⊕ Fin (aikRandLen m) → Bool =>
          bitVal (ZMod 2) (aikEncodeOfMatrix (M (xr ∘ Sum.inl)) (xr ∘ Sum.inr) idx)) ≤ 3 := by
    intro m M hdep idx
    have hdep1 : ∀ {g : (Fin n ⊕ Fin (aikRandLen m) → Bool) → Bool}
        (S : Finset (Fin n ⊕ Fin (aikRandLen m))),
        S.card ≤ 1 → (∀ u v, (∀ k ∈ S, u k = v k) → g u = g v) →
        totalDegree (fun xr => bitVal (ZMod 2) (g xr)) ≤ 1 := fun S hS hdep =>
      (totalDegree_le_iff_mem_span_dependsOn _ 1).2 <|
        Submodule.subset_span ⟨S, hS, fun u v huv => congrArg (bitVal (ZMod 2)) (hdep u v huv)⟩
    rcases hidx : aikOutIndexEquiv m idx with ⟨⟨i, j⟩, ⟨isV, t⟩⟩
    rcases hab : finProdFinEquiv.symm t with ⟨a, b⟩
    cases isV
    · obtain ⟨SX, hSX, hdepM⟩ := hdep a b
      simp only [aikEncodeOfMatrix, hidx, Bool.false_eq_true, ↓reduceIte, xorSplitEncode,
        aikMatrixTerm, hab]
      refine le_trans (b := max (1 + 1 + 1) 1) ?_ (by decide)
      refine totalDegree_bitVal_xor_le
        (totalDegree_bitVal_and_le (totalDegree_bitVal_and_le ?_ ?_) ?_) ?_
      · exact hdep1
          {Sum.inr (finSumFinEquiv (.inl (finSumFinEquiv (.inl (finProdFinEquiv (i, a))))))}
          (Finset.card_singleton _).le fun u v huv =>
            congrArg bitEquiv (unitUpperMat_aikRand_congr (huv _ (Finset.mem_singleton_self _)))
      · exact hdep1 (SX.map ⟨Sum.inl, Sum.inl_injective⟩) (by simpa using hSX) fun u v huv =>
          congrArg bitEquiv (hdepM _ _ fun k hk => huv _ (Finset.mem_map.2 ⟨k, hk, rfl⟩))
      · exact hdep1 {Sum.inr (finSumFinEquiv (.inl (finSumFinEquiv (.inr b))))}
          (Finset.card_singleton _).le fun u v huv =>
            congrArg bitEquiv (colShiftMat_aikRand_congr (huv _ (Finset.mem_singleton_self _)))
      · exact totalDegree_le_iff_mem_lowDegree.2 (bitVal_mem_lowDegree (Sum.inr _))
    · simp only [aikEncodeOfMatrix, hidx, ↓reduceIte, xorSplitEncode_snd_eq, hab]
      have hcoord (k : Fin (aikRandLen m)) :
          totalDegree (fun xr : Fin n ⊕ Fin (aikRandLen m) → Bool =>
            bitVal (ZMod 2) (xr (Sum.inr k))) ≤ 1 :=
        totalDegree_le_iff_mem_lowDegree.2 (bitVal_mem_lowDegree (Sum.inr k))
      have hconst : totalDegree (fun _ : Fin n ⊕ Fin (aikRandLen m) → Bool =>
          bitVal (ZMod 2) false) ≤ 1 :=
        totalDegree_le_iff_mem_lowDegree.2 (const_mem_lowDegree 1 _)
      have hcond : ∀ {p : Prop} [Decidable p] (f : p → Fin (aikRandLen m)),
          totalDegree (fun xr : Fin n ⊕ Fin (aikRandLen m) → Bool =>
            bitVal (ZMod 2) (if h : p then xr (Sum.inr (f h)) else false)) ≤ 1 := fun f => by
        split_ifs with h
        · exact hcoord (f h)
        · exact hconst
      exact (totalDegree_bitVal_xor_le
        (totalDegree_bitVal_xor_le (hcond _) (hcoord _)) (hcond _)).trans (by omega)
  exact hgo (bpMatrix P s₀ t₀) (bpMatrix_entry_dependsOn_one P s₀ t₀)

/-- **Integer multilinear degree `≤ 4`** of `aikEncodingOfProgram`. -/
theorem aikEncodingOfProgram_zDegree {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w) :
    (aikEncodingOfProgram P s₀ t₀).HasZDegree 4 :=
  (aikEncodingOfProgram_splitLocality P s₀ t₀).hasZDegree

/-- **PRG-substituted `ℤ`-degree bound**: substituting any degree-`d` `ℤ`-polynomial map `G`
(e.g., an `NC^0` PRG) for the randomness of `aikEncodingOfProgram` gives integer multilinear degree
at most `3 * d + 1` (hence `≤ 3 * d + 2`). -/
theorem aikEncodingOfProgram_comp_prg_zDegree {n w s d : ℕ}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin w))) (s₀ t₀ : Fin w)
    {G : BitString s → BitString (aikRandLen (bpDim w P.toList.length))}
    (hG : ∀ k, totalDegree (fun u => bitVal ℤ (G u k)) ≤ d)
    (j : Fin (aikOutLen (bpDim w P.toList.length))) :
    totalDegree (fun xu : Fin n ⊕ Fin s → Bool =>
      bitVal ℤ ((aikEncodingOfProgram P s₀ t₀).encode (xu ∘ Sum.inl) (G (xu ∘ Sum.inr)) j)) ≤
      3 * d + 1 := by
  have h := (aikEncodingOfProgram_splitLocality P s₀ t₀).totalDegree_comp_rand_le (R := ℤ) hG j
  omega

end Cslib.Crypto.RandomizedEncoding.AIK
