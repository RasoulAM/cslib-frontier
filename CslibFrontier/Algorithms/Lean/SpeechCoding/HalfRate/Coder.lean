/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteCosine

/-!
# The spectral amplitude coder of the half-rate vocoder

The half-rate vocoder of Project 25 digital radio codes the prediction residuals of the logarithms
of the spectral amplitudes in four blocks. Each block has a discrete cosine transform. The first two
coefficients of the blocks give a vector with eight elements, the block averages, which is
transformed again. Its first element is not transmitted. The other seven and the higher order
coefficients of the blocks are vector quantized.

This file proves facts about these transforms that the standard does not state. Without quantization
the decoder recovers the residuals. With quantization, the squared error is a sum over the blocks
of the errors of the two parts, weighted by the lengths of the blocks. With the factor `√2` in the
block averages, the formula has no mixed terms. The first element of the transformed block
averages only adds a constant to the residuals, and `Cslib.HalfRate.decodeLog_add_const` says that
the decoder removes it.

## Main definitions

* `Cslib.HalfRate.blockLength`: the lengths of the blocks, Annex C.
* `Cslib.HalfRate.blockCoeff`, `Cslib.HalfRate.averageCoeff`: the coefficients that the encoder
  quantizes.
* `Cslib.HalfRate.reconstruct`: the residuals of the decoder.

## Main results

* `Cslib.HalfRate.blockLength_spec`: the table of the block lengths is consistent.
* `Cslib.HalfRate.reconstruct_averageCoeff`: the decoder undoes the transforms of the encoder.
* `Cslib.HalfRate.averageCoeff_reconstruct`: the encoder finds the coefficients of the decoder.
* `Cslib.HalfRate.sum_sq_reconstruct_sub`: the error of the decoded residuals.
* `Cslib.HalfRate.sum_sq_reconstruct_sub_le`: a bound with the length of the longest block.
* `Cslib.HalfRate.reconstruct_add_single`: the effect of the element that is not transmitted.

## Implementation notes

The transforms are for any four block lengths of at least two, and the residuals are indexed by the
block and the place in it. The quantized values are arbitrary real numbers. The codebooks of Annexes
D to G are in `CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Quantizer`. Equation (37) uses
the elements `k - 2` of the quantized higher order vector from `k = 2`, but these vectors are made
from the coefficients from `k = 3` in Section 4.3.2, and the second coefficient already comes from
the block averages. Here the decoder takes the coefficients from the third as the higher order ones,
as in the encoder. Equation (37) also stops at `k = 4`, while the encoder uses up to four elements
of each vector, the coefficients 3 to 6. This does not matter here, because the quantized values are
arbitrary.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Sections 4.3 and 4.4, pp. 6-12;
  Annex C, p. 27
-/

public section

open Finset Real
open Cslib.DiscreteTime

namespace Cslib.HalfRate

/-- The block lengths of Annex C, for `9` to `56` amplitudes. -/
@[expose] def blockLengths : List (List ℕ) :=
  [[2, 2, 2, 3], [2, 2, 3, 3], [2, 3, 3, 3], [2, 3, 3, 4], [3, 3, 3, 4], [3, 3, 4, 4],
  [3, 3, 4, 5], [3, 4, 4, 5], [3, 4, 5, 5], [4, 4, 5, 5], [4, 4, 5, 6], [4, 4, 6, 6],
  [4, 5, 6, 6], [4, 5, 6, 7], [5, 5, 6, 7], [5, 5, 7, 7], [5, 6, 7, 7], [5, 6, 7, 8],
  [5, 6, 8, 8], [6, 6, 8, 8], [6, 6, 8, 9], [6, 7, 8, 9], [6, 7, 9, 9], [6, 7, 9, 10],
  [7, 7, 9, 10], [7, 8, 9, 10], [7, 8, 10, 10], [7, 8, 10, 11], [8, 8, 10, 11], [8, 9, 10, 11],
  [8, 9, 11, 11], [8, 9, 11, 12], [8, 9, 11, 13], [8, 9, 12, 13], [8, 10, 12, 13],
  [9, 10, 12, 13], [9, 10, 12, 14], [9, 10, 13, 14], [9, 11, 13, 14], [10, 11, 13, 14],
  [10, 11, 13, 15], [10, 11, 14, 15], [10, 12, 14, 15], [10, 12, 14, 16], [11, 12, 14, 16],
  [11, 12, 15, 16], [11, 12, 15, 17], [11, 13, 15, 17]]

/-- The length of the block `i` for a frame with `L` amplitudes, Annex C, for `L` from `9` to `56`.
For a smaller `L` it is the length for `9`, and for a larger one it is zero. -/
@[expose] def blockLength (L : ℕ) (i : Fin 4) : ℕ :=
  (blockLengths.getD (L - 9) []).getD i 0

/-- For `9` to `56` amplitudes, the lengths of the four blocks add up to `L`, and each is at least
two and at most `(L + 13) / 4`. -/
theorem blockLength_spec {L : ℕ} (hL : L ∈ Icc 9 56) :
    ∑ i, blockLength L i = L ∧ ∀ i, 2 ≤ blockLength L i ∧ blockLength L i ≤ (L + 13) / 4 := by
  revert L
  decide +kernel

variable {J : Fin 4 → ℕ}

/-- The two values of the block `i` in a vector with eight elements. -/
@[expose] def pair (R : Fin 8 → ℝ) (i : Fin 4) (b : Fin 2) : ℝ := R (finProdFinEquiv (i, b))

/-- The vector of the block averages, equations (17) to (24), from the coefficients of the
blocks. -/
@[expose] noncomputable def blockAverages (hJ : ∀ i, 2 ≤ J i) (C : (i : Fin 4) → Fin (J i) → ℝ)
    (m : Fin 8) : ℝ :=
  let p := (finProdFinEquiv (m := 4) (n := 2)).symm m
  C p.1 ⟨0, by have := hJ p.1; omega⟩ +
    (if p.2 = 0 then 1 else -1) * √2 * C p.1 ⟨1, hJ p.1⟩

/-- The coefficients of the blocks, equation (16). -/
@[expose] noncomputable def blockCoeff (T : (i : Fin 4) → Fin (J i) → ℝ) (i : Fin 4) :
    Fin (J i) → ℝ :=
  dct (T i)

/-- The transformed vector of the block averages, equation (25). -/
@[expose] noncomputable def averageCoeff (hJ : ∀ i, 2 ≤ J i) (T : (i : Fin 4) → Fin (J i) → ℝ) :
    Fin 8 → ℝ :=
  dct (blockAverages hJ (blockCoeff T))

/-- The coefficients of a block in the decoder, equations (29) to (37): the first two from the block
averages `R`, and the others from `H`. -/
@[expose] noncomputable def decodeCoeff (R : Fin 8 → ℝ) (H : (i : Fin 4) → Fin (J i) → ℝ)
    (i : Fin 4) (k : Fin (J i)) : ℝ :=
  if (k : ℕ) = 0 then (pair R i 0 + pair R i 1) / 2
  else if (k : ℕ) = 1 then (pair R i 0 - pair R i 1) / (2 * √2)
  else H i k

/-- The prediction residuals of the decoder, equations (27) and (38). -/
@[expose] noncomputable def reconstruct (G : Fin 8 → ℝ) (H : (i : Fin 4) → Fin (J i) → ℝ)
    (i : Fin 4) : Fin (J i) → ℝ :=
  idct (decodeCoeff (idct G) H i)

private theorem pair_blockAverages (hJ : ∀ i, 2 ≤ J i) (C : (i : Fin 4) → Fin (J i) → ℝ)
    (i : Fin 4) (b : Fin 2) : pair (blockAverages hJ C) i b =
      C i ⟨0, by have := hJ i; omega⟩ + (if b = 0 then 1 else -1) * √2 * C i ⟨1, hJ i⟩ := by
  have h (p : Fin 4 × Fin 2) (hp : p = (i, b)) :
      C p.1 ⟨0, by have := hJ p.1; omega⟩ + (if p.2 = 0 then 1 else -1) * √2 * C p.1 ⟨1, hJ p.1⟩ =
        C i ⟨0, by have := hJ i; omega⟩ + (if b = 0 then 1 else -1) * √2 * C i ⟨1, hJ i⟩ := by
    subst hp
    rfl
  exact h _ (finProdFinEquiv.symm_apply_apply (i, b))

/-- The decoder finds the coefficients from the block averages. -/
private theorem decodeCoeff_blockAverages (hJ : ∀ i, 2 ≤ J i) (C : (i : Fin 4) → Fin (J i) → ℝ) :
    decodeCoeff (blockAverages hJ C) C = C := by
  funext i k
  have h2 : √2 ≠ 0 := by positivity
  simp only [decodeCoeff, pair_blockAverages, ite_true, one_ne_zero, ite_false]
  split_ifs with h0 h1
  · rw [show k = ⟨0, by have := hJ i; omega⟩ from Fin.ext h0]
    ring
  · rw [show k = ⟨1, hJ i⟩ from Fin.ext h1]
    field_simp
    ring
  · rfl

/-- **Without quantization the decoder recovers the residuals.** -/
theorem reconstruct_averageCoeff (hJ : ∀ i, 2 ≤ J i) (T : (i : Fin 4) → Fin (J i) → ℝ) :
    reconstruct (averageCoeff hJ T) (blockCoeff T) = T := by
  funext i
  rw [reconstruct, averageCoeff, idct_dct, decodeCoeff_blockAverages, blockCoeff, idct_dct]

/-- The coefficients of the decoded residuals are those that the decoder used. -/
theorem blockCoeff_reconstruct (G : Fin 8 → ℝ) (H : (i : Fin 4) → Fin (J i) → ℝ) :
    blockCoeff (reconstruct G H) = decodeCoeff (idct G) H := by
  funext i
  rw [blockCoeff, reconstruct, dct_idct]

/-- The encoder finds the transformed block averages of the decoder. -/
theorem averageCoeff_reconstruct (hJ : ∀ i, 2 ≤ J i) (G : Fin 8 → ℝ)
    (H : (i : Fin 4) → Fin (J i) → ℝ) : averageCoeff hJ (reconstruct G H) = G := by
  have h2 : √2 ≠ 0 := by positivity
  suffices h : blockAverages hJ (decodeCoeff (idct G) H) = idct G by
    rw [averageCoeff, blockCoeff_reconstruct, h, dct_idct]
  funext m
  obtain ⟨⟨i, b⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective m
  simp only [blockAverages, Equiv.symm_apply_apply, decodeCoeff, pair]
  fin_cases b <;> simp <;> field_simp <;> ring

private theorem idct_add_single {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (r : ℝ) (j : Fin n) :
    idct (c + Pi.single ⟨0, hn⟩ r) j = idct c j + r := by
  rw [idct_add, Pi.add_apply, idct_single_zero]

/-- The first element of the transformed block averages, which is not transmitted, only adds a
constant to the residuals. -/
theorem reconstruct_add_single (G : Fin 8 → ℝ) (H : (i : Fin 4) → Fin (J i) → ℝ) (r : ℝ)
    (i : Fin 4) (j : Fin (J i)) :
    reconstruct (G + Pi.single 0 r) H i j = reconstruct G H i j + r := by
  rw [reconstruct, reconstruct, ← idct_add_single j.pos]
  congr 1
  funext k
  have hp (b : Fin 2) : pair (idct (G + Pi.single 0 r)) i b = pair (idct G) i b + r :=
    idct_add_single (by norm_num) G r _
  simp only [decodeCoeff, hp, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs with h0 h1
  · ring
  · rw [add_sub_add_right_eq_sub, add_zero]
  · rw [add_zero]

/-- The indices of the higher order coefficients of a block with `n` amplitudes. -/
@[expose] def higherIndices (n : ℕ) : Finset (Fin n) := {k | 2 ≤ (k : ℕ)}

/-- **The error of the decoded residuals**, from the errors of the two quantized parts. -/
theorem sum_sq_reconstruct_sub (hJ : ∀ i, 2 ≤ J i) (T : (i : Fin 4) → Fin (J i) → ℝ)
    (G : Fin 8 → ℝ) (H : (i : Fin 4) → Fin (J i) → ℝ) :
    ∑ i, ∑ j, (reconstruct G H i j - T i j) ^ 2 =
      ∑ i, J i * ((∑ b, pair (idct (G - averageCoeff hJ T)) i b ^ 2) / 2 +
        2 * ∑ k ∈ higherIndices (J i), (H i k - blockCoeff T i k) ^ 2) := by
  refine sum_congr rfl fun i _ => ?_
  have hT := congrFun (reconstruct_averageCoeff hJ T) i
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have hs : (fun j => reconstruct G H i j - T i j) =
      idct (decodeCoeff (idct G) H i -
        decodeCoeff (idct (averageCoeff hJ T)) (blockCoeff T) i) := by
    rw [idct_sub]
    funext j
    conv_lhs => rw [← hT]
    rfl
  rw [show ∑ j, (reconstruct G H i j - T i j) ^ 2 = _ from
    (congrArg (fun f : Fin (J i) → ℝ => ∑ j, f j ^ 2) hs).trans (sum_sq_idct _), idct_sub]
  congr 1
  have h1 : (univ : Finset (Fin (J i))) = insert ⟨0, by have := hJ i; omega⟩
      (insert ⟨1, hJ i⟩ (higherIndices (J i))) := by
    ext k; simp [higherIndices, Fin.ext_iff]; omega
  rw [h1, sum_insert (by simp [higherIndices, Fin.ext_iff]),
    sum_insert (by simp [higherIndices])]
  have h3 : ∑ k ∈ higherIndices (J i), dctWeight k * (decodeCoeff (idct G) H i -
      decodeCoeff (idct (averageCoeff hJ T)) (blockCoeff T) i) k ^ 2 =
      2 * ∑ k ∈ higherIndices (J i), (H i k - blockCoeff T i k) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := (mem_filter.1 hk).2
    simp [decodeCoeff, dctWeight, show (k : ℕ) ≠ 0 by omega, show (k : ℕ) ≠ 1 by omega]
  rw [h3, ← add_assoc]
  congr 1
  simp only [dctWeight, decodeCoeff, pair, Pi.sub_apply, Fin.sum_univ_two]
  simp only [one_ne_zero, ite_true, ite_false]
  field_simp
  rw [h2]
  ring

/-- **The error bound.** If no block has more than `N` amplitudes, the squared error is at most
`4 N` times the weighted squared error of the transformed block averages, plus the part of the
higher order coefficients. -/
theorem sum_sq_reconstruct_sub_le (hJ : ∀ i, 2 ≤ J i) {N : ℕ} (hN : ∀ i, J i ≤ N)
    (T : (i : Fin 4) → Fin (J i) → ℝ) (G : Fin 8 → ℝ) (H : (i : Fin 4) → Fin (J i) → ℝ) :
    ∑ i, ∑ j, (reconstruct G H i j - T i j) ^ 2 ≤
      4 * N * ∑ m, dctWeight m * (G m - averageCoeff hJ T m) ^ 2 +
        2 * ∑ i, J i * ∑ k ∈ higherIndices (J i), (H i k - blockCoeff T i k) ^ 2 := by
  rw [sum_sq_reconstruct_sub hJ]
  simp_rw [mul_add, sum_add_distrib]
  refine add_le_add ?_ (by rw [mul_sum]; exact (sum_congr rfl fun i _ => by ring).le)
  have e := sum_sq_idct (G - averageCoeff hJ T)
  replace e := ((Fintype.sum_prod_type' fun (i : Fin 4) b =>
    pair (idct (G - averageCoeff hJ T)) i b ^ 2).symm.trans (Equiv.sum_comp
      (finProdFinEquiv (m := 4) (n := 2)) fun j => idct (G - averageCoeff hJ T) j ^ 2)).trans e
  calc _ ≤ ∑ i : Fin 4, (N : ℝ) * ((∑ b, pair (idct (G - averageCoeff hJ T)) i b ^ 2) / 2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hN i)
          (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    _ = N / 2 * ∑ i : Fin 4, ∑ b, pair (idct (G - averageCoeff hJ T)) i b ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [e]
        simp only [Pi.sub_apply]
        push_cast
        ring

end Cslib.HalfRate
