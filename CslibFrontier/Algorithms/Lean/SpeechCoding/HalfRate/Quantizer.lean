/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Codebooks
public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Coder
public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Prediction
public import CslibFrontier.Algorithms.Lean.SpeechCoding.TableQuantizer

import Mathlib.Algebra.BigOperators.Field

/-!
# The quantizers of the half-rate vocoder

The half-rate vocoder of Project 25 digital radio codes the spectral amplitudes of a frame in seven
numbers. One is for the differential gain. The other six are for the transformed prediction
residuals: two for the block averages, and one for the higher order coefficients of each of the four
blocks. Each number is the place of the nearest entry in a table.

This file proves two facts that the standard does not state. If the decoded values are encoded
again, the codes are the same. And no codes, also wrong ones after a transmission error, can make
the decoder diverge: after frame zero, the logarithm of each decoded amplitude plus half the
logarithm of the number of harmonics stays in a fixed range, and the effect of the first state dies
out.

## Main definitions

* `Cslib.HalfRate.Code`: the codes of a frame.
* `Cslib.HalfRate.Code.decode`, `Cslib.HalfRate.encode`: the decoder and the encoder.
* `Cslib.HalfRate.Code.residual`: the decoded residuals in the order of the harmonics.

## Main results

* `Cslib.HalfRate.encode_decode`: encoding the decoded values gives the same codes.
* `Cslib.HalfRate.abs_decode_le`: the decoded residuals are at most `11` in absolute value.
* `Cslib.HalfRate.abs_logAmplitudes_code_le`: the decoder is bounded for all codes.

## Implementation notes

The standard does not say which entry to take if several are as near, and `Cslib.nearestCode` does
not either. No result here depends on it. The indices start at zero, so the elements 2 to 4 of the
transformed block averages are those with the indices 1 to 3. The encoder uses the coefficients 3
to 6 of a block, and the decoder puts the vector back there. The range of equation (37) does not
agree with this, as explained in `CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Coder`.

The standard has two slips here. Section 4.3.2 once names Annex F for the higher order coefficients,
whose tables are in Annex G, and Section 4.3.1 calls the elements 5 to 8 a vector of three elements.

The bounds are not sharp. They add up the largest entries of the tables, which no single frame has.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Sections 4.3 and 4.4, pp. 7-12
-/

@[expose] public section

open Finset Real
open Cslib.DiscreteTime

namespace Cslib.HalfRate

/-! ### The coder -/

/-- The codes of the spectral amplitudes of a frame: the quantizer values `b 2` to `b 8`. -/
@[ext] structure Code where
  /-- The quantizer value `b 2`. -/
  gain : Fin 32
  /-- The quantizer value `b 3`. -/
  low : Fin 512
  /-- The quantizer value `b 4`. -/
  high : Fin 128
  /-- The quantizer values `b 5` to `b 8`. -/
  higher : (i : Fin 4) → Fin (higherSize i)

/-- The transformed block averages in the decoder, Section 4.4.2. The first element is zero. -/
noncomputable def Code.averages (c : Code) (m : Fin 8) : ℝ :=
  if (m : ℕ) = 0 then 0 else if (m : ℕ) < 4 then tableValue lowTable c.low (m - 1)
  else tableValue highTable c.high (m - 4)

variable {J : Fin 4 → ℕ}

/-- The higher order coefficients in the decoder, Section 4.4.3. The four elements of the vector are
at the indices 2 to 5, and the coefficients after them are zero. The values at the indices 0 and 1
have no meaning, and the decoder does not use them. -/
noncomputable def Code.coeffs (c : Code) (i : Fin 4) (k : Fin (J i)) : ℝ :=
  if (k : ℕ) < 6 then tableValue (higherTable i) (c.higher i) (k - 2) else 0

/-- The residuals of the decoder. -/
noncomputable def Code.decode (c : Code) : (i : Fin 4) → Fin (J i) → ℝ :=
  reconstruct c.averages c.coeffs

/-- The encoder of the differential gain `Δ` and the residuals `T`, Sections 4.3.1 and 4.3.2. A
block with two amplitudes has the quantizer value zero. -/
noncomputable def encode (hJ : ∀ i, 2 ≤ J i) (Δ : ℝ) (T : (i : Fin 4) → Fin (J i) → ℝ) :
    Code where
  gain := nearestCode {()} (fun b _ => gainLevel b) fun _ => Δ
  low := nearestCode {m : Fin 8 | (m : ℕ) ∈ Icc 1 3}
    (fun b m => tableValue lowTable b (m - 1)) (averageCoeff hJ T)
  high := nearestCode {m : Fin 8 | 4 ≤ (m : ℕ)}
    (fun b m => tableValue highTable b (m - 4)) (averageCoeff hJ T)
  higher i := if J i = 2 then 0 else
    nearestCode {k : Fin (J i) | (k : ℕ) ∈ Icc 2 5}
      (fun b k => tableValue (higherTable i) b (k - 2)) (blockCoeff T i)

/-- If the first elements of the vectors in a table are different, they give the vector. -/
private theorem tableValue_injective {l : List (List ℤ)} (h : (l.map (·.getD 0 0)).Nodup) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (e : tableValue l a 0 = tableValue l b 0) : a = b := by
  have e' : (l.getD a []).getD 0 0 = (l.getD b []).getD 0 0 := by
    have := (div_left_inj₀ (by positivity : (10 ^ 6 : ℝ) ≠ 0)).1 e
    exact_mod_cast this
  refine (List.Nodup.getElem_inj_iff h (hi := by simpa) (hj := by simpa)).1 ?_
  simpa [ha, hb] using e'

/-- The levels of the differential gain are different. -/
private theorem gainLevel_injective : Function.Injective gainLevel := fun a b h => by
  have h' : gainTable.getD a 0 = gainTable.getD b 0 := by
    have := (div_left_inj₀ (by positivity : (10 ^ 6 : ℝ) ≠ 0)).1 h
    exact_mod_cast this
  clear h
  revert a b
  decide +kernel

/-- **Encoding the decoded values gives the same codes.** A block with two amplitudes has no higher
order coefficients, so its code must be zero, as in the encoder. -/
theorem encode_decode (hJ : ∀ i, 2 ≤ J i) (c : Code) (hc : ∀ i, J i = 2 → c.higher i = 0) :
    encode hJ (gainLevel c.gain) (c.decode (J := J)) = c := by
  obtain ⟨h1, h2, h3⟩ := nodup_head
  obtain ⟨l1, l2, l3⟩ := length_tables
  ext1
  · exact nearestCode_eq (fun _ _ => rfl) fun _ h => gainLevel_injective (h () (by simp))
  · refine nearestCode_eq (fun m hm => ?_) fun a h => Fin.ext <| tableValue_injective h1
      (a.isLt.trans_eq l1.symm) (c.low.isLt.trans_eq l1.symm) (h 1 (by simp))
    simp only [mem_filter, mem_univ, true_and, mem_Icc] at hm
    rw [Code.decode, averageCoeff_reconstruct, Code.averages, ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · refine nearestCode_eq (fun m hm => ?_) fun a h => Fin.ext <| tableValue_injective h2
      (a.isLt.trans_eq l2.symm) (c.high.isLt.trans_eq l2.symm)
      (h 4 (mem_filter.2 ⟨mem_univ _, by decide⟩))
    simp only [mem_filter, mem_univ, true_and] at hm
    rw [Code.decode, averageCoeff_reconstruct, Code.averages, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · funext i
    by_cases h : J i = 2
    · simp [encode, h, hc i h]
    have := hJ i
    simp only [encode, h, ite_false]
    refine nearestCode_eq (fun k hk => ?_) fun a h' => Fin.ext <| tableValue_injective (h3 i)
      (a.isLt.trans_eq (l3 i).symm) ((c.higher i).isLt.trans_eq (l3 i).symm)
      (h' ⟨2, by omega⟩ (by simp))
    simp only [mem_filter, mem_univ, true_and, mem_Icc] at hk
    rw [Code.decode, blockCoeff_reconstruct, decodeCoeff, ite_eq_right (by omega),
      ite_eq_right (by omega), Code.coeffs, ite_eq_left (by omega)]

/-! ### The decoder is bounded -/

private theorem sum_abs_tableValue_le {l : List (List ℤ)} {n B : ℕ}
    (h : ∀ v ∈ l, ∑ k ∈ range n, (v.getD k 0).natAbs ≤ B) (b : ℕ) :
    ∑ k ∈ range n, |tableValue l b k| ≤ B / 10 ^ 6 := by
  have h' : ∑ k ∈ range n, ((l.getD b []).getD k 0).natAbs ≤ B := by
    by_cases hb : b < l.length
    · simpa [hb] using h _ (l.getElem_mem hb)
    · simp [not_lt.1 hb]
  simp only [tableValue, abs_div, ← sum_div]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 6)]
  gcongr
  calc _ = ((∑ k ∈ range n, ((l.getD b []).getD k 0).natAbs : ℕ) : ℝ) := by
        push_cast [Nat.cast_natAbs]; rfl
    _ ≤ B := by exact_mod_cast h'

private theorem abs_idct_averages_le (c : Code) (m : Fin 8) : |idct c.averages m| ≤ 6.137 := by
  have h1 := sum_abs_tableValue_le (l := lowTable) (n := 3) (B := 2416773)
    (by decide +kernel) c.low
  have h2 := sum_abs_tableValue_le (l := highTable) (n := 4) (B := 651610)
    (by decide +kernel) c.high
  refine (abs_idct_le _ _).trans ?_
  simp only [sum_range_succ, range_zero, sum_empty] at h1 h2
  norm_num [Fin.sum_univ_eight, Code.averages, dctWeight] at h1 h2 ⊢
  linarith

/-- The decoded residuals are at most `11` in absolute value, for all codes. -/
theorem abs_decode_le (c : Code) (i : Fin 4) (j : Fin (J i)) : |c.decode i j| ≤ 11 := by
  have hB : ∀ i, ∀ v ∈ higherTable i, ∑ k ∈ range 4, (v.getD k 0).natAbs ≤ 1109983 := by
    decide +kernel
  have h3 := sum_abs_tableValue_le (hB i) (c.higher i)
  let a := pair (idct c.averages) i 0
  let b := pair (idct c.averages) i 1
  have ha : |a| ≤ 6.137 := abs_idct_averages_le c _
  have hb : |b| ≤ 6.137 := abs_idct_averages_le c _
  let g (k : ℕ) : ℝ := if k = 0 then |(a + b) / 2| else if k = 1 then 2 * |(a - b) / (2 * √2)| else
    if k < 6 then 2 * |tableValue (higherTable i) (c.higher i) (k - 2)| else 0
  have hg (k : ℕ) : 0 ≤ g k := by dsimp only [g]; split_ifs <;> positivity
  calc |c.decode i j| ≤ ∑ k : Fin (J i), g k := by
        refine (abs_idct_le _ _).trans (sum_le_sum fun k _ => le_of_eq ?_)
        simp only [g, dctWeight, decodeCoeff, Code.coeffs, a, b]
        split_ifs <;> simp_all
    _ ≤ ∑ k ∈ range 6, g k := by
        rw [Fin.sum_univ_eq_sum_range g, ← sum_filter_of_ne (p := (· < 6)) fun k _ hk =>
          not_le.1 fun h => hk (by simp only [g]; split_ifs <;> first | omega | rfl)]
        exact sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (mem_filter.1 hk).2)
          fun k _ _ => hg k
    _ ≤ 11 := by
        have hs : |(a - b) / (2 * √2)| ≤ 0.7072 / 2 * |a - b| := by
          have : (1.4142 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √2), div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (a - b)]
        simp only [sum_range_succ, range_zero, sum_empty] at h3
        simp only [sum_range_succ, range_zero, sum_empty, g]
        norm_num at h3 hs ⊢
        rw [abs_le] at ha hb
        rcases abs_cases (a + b) with ⟨e, _⟩ | ⟨e, _⟩ <;>
          rcases abs_cases (a - b) with ⟨e', _⟩ | ⟨e', _⟩ <;>
          rw [abs_div, abs_two, e] <;> rw [e'] at hs <;> linarith

/-- The largest level of the differential gain. -/
private theorem abs_gainLevel_le (b : Fin 32) : |gainLevel b| ≤ 6.874496 := by
  have h : ∀ b : Fin 32, |gainTable.getD b 0| ≤ 6874496 := by decide +kernel
  have h' : |((gainTable.getD b 0 : ℤ) : ℝ)| ≤ 6874496 := by exact_mod_cast h b
  rw [gainLevel, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 6)]
  linarith

/-- The residuals of a frame with `L` harmonics, numbered from one. The four blocks follow each
other. The value is zero at zero and after the last block. For `L` from `9` to `56` the blocks end
at the harmonic `L`. For other `L` the block lengths are those of a convention in `blockLength`, and
the blocks can end at another place. -/
noncomputable def Code.residual (c : Code) (L : ℕ) : ℕ → ℝ :=
  extendByZero fun l : Fin (∑ i, blockLength L i) =>
    c.decode (J := blockLength L) (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2

/-- **The decoder is bounded for all codes.** Let the logarithms for the harmonics of frame zero lie
in an interval of length `b - a`, and let every frame have at least one harmonic. For any codes, the
logarithms for the harmonics of frame `t ≥ 1`, plus half the logarithm of the number of harmonics,
are at most `77 + 0.65 ^ t * (b - a) + 0.5 ^ t * |γ₀|` in absolute value. -/
theorem abs_logAmplitudes_code_le {L : ℕ → ℕ} (hL : ∀ t, 1 ≤ L t) (c : ℕ → Code) {x₀ : ℕ → ℝ}
    {γ₀ a b : ℝ} (h : ∀ l ∈ Icc 1 (L 0), x₀ l ∈ Set.Icc a b) {t : ℕ} (ht : t ≠ 0) {l : ℕ}
    (hl : l ∈ Icc 1 (L t)) :
    |logAmplitudes L (fun t => (c t).residual (L t)) (fun t => gainLevel (c t).gain) x₀ γ₀ t l +
        0.5 * Real.logb 2 (L t)| ≤
      77 + 0.65 ^ t * (b - a) + 0.5 ^ t * |γ₀| := by
  have h1 := abs_logAmplitudes_sub_gain_le hL (fun t => (c t).residual (L t))
    (fun t => gainLevel (c t).gain) (γ₀ := γ₀) (A := 11) (fun t l _ => by
      rw [Code.residual, extendByZero]
      split_ifs
      · exact abs_decode_le _ _ _
      · norm_num) h ht hl
  have h2 := abs_gain_le (γ₀ := γ₀) (fun t => gainLevel (c t).gain)
    (fun t => abs_gainLevel_le (c (t + 1)).gain) t
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Cslib.HalfRate
