/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield

/-!
# Refinements of the AGHP powering small-bias construction

Two refinements of the Alon–Goldreich–Håstad–Peralta powering sample space
(`Cslib.BitString.powering` in `CslibFrontier/Probability/SmallBias/Powering.lean`), following
[O'Donnell, Exercise 6.23][ODonnell2014]:

1. **Degree `n - 1` sharpens the bias to `2⁻ᵗ - 2⁻ˡ`**
   (`Cslib.BitString.isSmallBias_poweringBits_sub_two_zpow`,
   `Cslib.BitString.exists_isSmallBias_sub_two_zpow`, Exercise 6.23(a)): because `powering` indexes
   powers `r ^ 0, …, r ^ (n - 1)` of degree at most `n - 1`, its bias `(n - 1) / 2 ^ ℓ` is at most
   `2 ^ (-t) - 2 ^ (-ℓ)` whenever `n ≤ 2 ^ (ℓ - t)` with `t ≤ ℓ` (including `n = 0`).
2. **Basis-block powering expands the output length to `n * ℓ` without losing bias**
   (Exercise 6.23(b)): given an additive encoding `bits : F ≃+ BitString ℓ` and any
   `𝔽₂`-linearly independent family `v : Fin ℓ → F` (such as a basis of `F` over `𝔽₂`), replacing
   each scalar power by the `ℓ`-bit block `⟨bits (v j * r ^ i), bits s⟩` expands the output to
   `n * ℓ` bits using the same `2 * ℓ`-bit seed:
   - **Combined 6.23(a)+(b) variant (`0..n-1` powers)** (`Cslib.BitString.blockPowering`,
     `Cslib.BitString.blockPoweringBits`, `Cslib.BitString.isSmallBias_blockPowering`,
     `Cslib.BitString.isSmallBias_blockPoweringBits`,
     `Cslib.BitString.exists_isSmallBias_blockPowering`,
     `Cslib.BitString.exists_isSmallBias_blockPowering_sub_two_zpow`): uses `r ^ 0, …, r ^ (n - 1)`
     and achieves bias at most `(n - 1) / 2 ^ ℓ ≤ 2 ^ (-t) - 2 ^ (-ℓ)` when `n ≤ 2 ^ (ℓ - t)`.
   - **Literal Exercise 6.23(b) variant (`1..n` powers, matching Theorem 6.30)**
     (`Cslib.BitString.blockPoweringPos`, `Cslib.BitString.blockPoweringPosBits`,
     `Cslib.BitString.isSmallBias_blockPoweringPos`,
     `Cslib.BitString.isSmallBias_blockPoweringPosBits`,
     `Cslib.BitString.isSmallBias_blockPoweringPosBits_two_zpow`): uses `r ^ 1, …, r ^ n`
     (returning all-zero blocks when `r = 0`), obtained as a coordinate projection of
     `blockPowering` at `n + 1`, and achieves bias at most `n / 2 ^ ℓ ≤ 2 ^ (-t)` when
     `n ≤ 2 ^ (ℓ - t)`.

## Main definitions

* `Cslib.BitString.blockPowering`: the combined `0..n-1` basis-block powering map
  `F × F → Fin n × Fin ℓ → Bool`.
* `Cslib.BitString.blockPoweringBits`: the `2 * ℓ`-bit-seed, `n * ℓ`-bit-output combined variant.
* `Cslib.BitString.blockPoweringPos`: the literal Exercise 6.23(b) `1..n` basis-block powering map
  `F × F → Fin n × Fin ℓ → Bool`.
* `Cslib.BitString.blockPoweringPosBits`: the `2 * ℓ`-bit-seed, `n * ℓ`-bit-output literal variant.

## Main results

* `Cslib.BitString.isSmallBias_poweringBits_sub_two_zpow`,
  `Cslib.BitString.exists_isSmallBias_sub_two_zpow`: Exercise 6.23(a).
* `Cslib.BitString.bias_blockPowering`, `Cslib.BitString.isSmallBias_blockPowering`,
  `Cslib.BitString.isSmallBias_blockPoweringBits`,
  `Cslib.BitString.isSmallBias_blockPoweringBits_sub_two_zpow`,
  `Cslib.BitString.exists_isSmallBias_blockPowering`,
  `Cslib.BitString.exists_isSmallBias_blockPowering_sub_two_zpow`: combined 6.23(a)+(b) (`0..n-1`).
* `Cslib.BitString.isSmallBias_blockPoweringPos`,
  `Cslib.BitString.isSmallBias_blockPoweringPosBits`,
  `Cslib.BitString.isSmallBias_blockPoweringPosBits_two_zpow`: literal Exercise 6.23(b) (`1..n`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 6.23][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

section SharpBias

private theorem nat_div_two_pow_le {n t ℓ : ℕ} (ht : t ≤ ℓ) (hle : n ≤ 2 ^ (ℓ - t)) :
    (n : ℝ) / (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
  have hn_real : (n : ℝ) ≤ (2 : ℝ) ^ (ℓ - t) := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hpow : (2 : ℝ) ^ (ℓ - t) / (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (-(t : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_eq_iff hpos.ne', eq_comm,
      inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_add, Nat.add_sub_of_le ht]
  rw [← hpow]
  exact div_le_div_of_nonneg_right hn_real hpos.le

private theorem nat_sub_one_div_two_pow_le {n t ℓ : ℕ} (ht : t ≤ ℓ) (hle : n ≤ 2 ^ (ℓ - t)) :
    ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rcases n with _ | n
  · simp only [Nat.zero_sub, Nat.cast_zero, zero_div, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · have hcast : ((n + 1 - 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by simp
    rw [hcast, sub_div, zpow_neg (2 : ℝ) (ℓ : ℤ), zpow_natCast, ← one_div]
    exact sub_le_sub_right (nat_div_two_pow_le ht hle) _

/-- **Sharpened `(2⁻ᵗ - 2⁻ˡ)`-bias of degree-`(n - 1)` powering**
[O'Donnell, Exercise 6.23(a)][ODonnell2014]: if `n ≤ 2 ^ (ℓ - t)` with `t ≤ ℓ`, then
`poweringBits bits n` is `(2 ^ (-t) - 2 ^ (-ℓ))`-biased. -/
theorem isSmallBias_poweringBits_sub_two_zpow {F : Type*} [Field F] {n t ℓ : ℕ}
    (bits : F ≃+ BitString ℓ) (ht : t ≤ ℓ) (hle : n ≤ 2 ^ (ℓ - t)) :
    IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map (poweringBits bits n)) :=
  (isSmallBias_poweringBits bits n).mono (nat_sub_one_div_two_pow_le ht hle)

/-- **Existence of a `(2⁻ᵗ - 2⁻ˡ)`-biased powering space**
[O'Donnell, Exercise 6.23(a)][ODonnell2014]: for `ℓ ≠ 0`, `t ≤ ℓ`, and `n ≤ 2 ^ (ℓ - t)`,
there is a map `BitString (2 * ℓ) → BitString n` whose image of uniform is
`(2 ^ (-t) - 2 ^ (-ℓ))`-biased. -/
theorem exists_isSmallBias_sub_two_zpow {n t ℓ : ℕ} (hℓ : ℓ ≠ 0) (ht : t ≤ ℓ)
    (hle : n ≤ 2 ^ (ℓ - t)) :
    ∃ g : BitString (2 * ℓ) → BitString n,
      IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))
        ((PMF.uniformOfFintype _).map g) :=
  let ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map n hℓ
  ⟨g, hg.mono (nat_sub_one_div_two_pow_le ht hle)⟩

end SharpBias

section BlockPowering

variable {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}

/-- The **combined `0..n-1` basis-block powering sample space**
[O'Donnell, Exercise 6.23(a)–(b)][ODonnell2014]: combining the `0..n-1` exponent shift from
Exercise 6.23(a) with the basis-block expansion of Exercise 6.23(b), from a seed `(r, s) ∈ F × F`
and a family `v : Fin ℓ → F`, output the `n × ℓ` bits `y_{i, j} = ⟨bits (v j * r ^ i), bits s⟩`.
For the literal `1..n` powers of Theorem 6.30 and Exercise 6.23(b), see `blockPoweringPos`. -/
def blockPowering (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) (n : ℕ) (s : F × F) :
    Fin n × Fin ℓ → Bool :=
  fun p => bits (v p.snd * s.fst ^ (p.fst : ℕ)) ⬝ᵥ bits s.snd

/-- The bit-string version of `blockPowering`, decoding `2 * ℓ` uniform bits via
`poweringSeedEquiv bits` and indexing the `n * ℓ` output bits via `finProdFinEquiv.symm`. -/
def blockPoweringBits (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) (n : ℕ)
    (s : BitString (2 * ℓ)) : BitString (n * ℓ) :=
  fun k => blockPowering bits v n (poweringSeedEquiv bits s) (finProdFinEquiv.symm k)

/-- The **literal Exercise 6.23(b) basis-block powering sample space** (`1..n` powers, matching
Theorem 6.30) [O'Donnell, Exercise 6.23(b)][ODonnell2014]: from a seed `(r, s) ∈ F × F` and a
family `v : Fin ℓ → F`, output `y_{i, j} = ⟨bits (v j * r ^ (i + 1)), bits s⟩`. -/
def blockPoweringPos (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) (n : ℕ) (s : F × F) :
    Fin n × Fin ℓ → Bool :=
  fun p => bits (v p.snd * s.fst ^ ((p.fst : ℕ) + 1)) ⬝ᵥ bits s.snd

/-- The bit-string version of `blockPoweringPos`, decoding `2 * ℓ` uniform bits via
`poweringSeedEquiv bits` and indexing the `n * ℓ` output bits via `finProdFinEquiv.symm`. -/
def blockPoweringPosBits (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) (n : ℕ)
    (s : BitString (2 * ℓ)) : BitString (n * ℓ) :=
  fun k => blockPoweringPos bits v n (poweringSeedEquiv bits s) (finProdFinEquiv.symm k)

/-- The bias of `blockPowering bits v n` at `S ⊆ Fin n × Fin ℓ` is the fraction of roots of
`∑ i, (∑_{(i, j) ∈ S} v j) * X ^ i` in `F`. -/
theorem bias_blockPowering [DecidableEq F] (bits : F ≃+ BitString ℓ) (v : Fin ℓ → F) {n : ℕ}
    (S : Finset (Fin n × Fin ℓ)) :
    bias ((PMF.uniformOfFintype (F × F)).map (blockPowering bits v n)) S =
      dens {r : F | ∑ i : Fin n, (∑ j : Fin ℓ with (i, j) ∈ S, v j) * r ^ (i : ℕ) = 0} := by
  rw [show blockPowering bits v n =
      fun s (p : Fin n × Fin ℓ) => bits (v p.snd * s.fst ^ (p.fst : ℕ)) ⬝ᵥ bits s.snd from rfl,
    bias_dotProduct_bits bits (fun r (p : Fin n × Fin ℓ) => v p.snd * r ^ (p.fst : ℕ)) S]
  congr 2
  ext r
  have hsum : ∑ p ∈ S, v p.snd * r ^ (p.fst : ℕ) =
      ∑ i : Fin n, (∑ j : Fin ℓ with (i, j) ∈ S, v j) * r ^ (i : ℕ) := by
    calc ∑ p ∈ S, v p.snd * r ^ (p.fst : ℕ)
        = ∑ p : Fin n × Fin ℓ, if p ∈ S then v p.snd * r ^ (p.fst : ℕ) else 0 := by
            rw [sum_ite_mem, univ_inter]
      _ = ∑ i : Fin n, ∑ j : Fin ℓ, if (i, j) ∈ S then v j * r ^ (i : ℕ) else 0 :=
            Fintype.sum_prod_type _
      _ = ∑ i : Fin n, (∑ j : Fin ℓ with (i, j) ∈ S, v j) * r ^ (i : ℕ) := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_mul, sum_filter]
  simp only [mem_filter, mem_univ, true_and, hsum]

/-- **Combined `0..n-1` basis-block powering has bias at most `(n - 1) / |F|`**
[O'Donnell, Exercise 6.23(a)–(b)][ODonnell2014]: if every nonempty subset sum of `v : Fin ℓ → F` is
nonzero (e.g., `v` is an `𝔽₂`-basis of `F`), then `blockPowering bits v n` is
`((n - 1) / |F|)`-biased. -/
theorem isSmallBias_blockPowering (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) {n : ℕ} :
    IsSmallBias ((n - 1 : ℕ) / Fintype.card F : ℝ)
      ((PMF.uniformOfFintype (F × F)).map (blockPowering bits v n)) := fun S hS => by
  classical
  rw [bias_blockPowering, abs_of_nonneg (by positivity), dens, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_natCast]
  gcongr
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hS
  have hα : (fun i : Fin n => ∑ j : Fin ℓ with (i, j) ∈ S, v j) ≠ 0 := by
    intro hzero
    have hi₀ := congrFun hzero i₀
    exact hv _ ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, hij₀⟩⟩ hi₀
  exact_mod_cast card_filter_sum_mul_pow_eq_zero_le (F := F) hα

/-- **Literal Exercise 6.23(b) basis-block powering (`1..n` powers) has bias at most `n / |F|`**
[O'Donnell, Exercise 6.23(b)][ODonnell2014]: obtained by projecting `blockPowering bits v (n + 1)`
onto the positive-exponent blocks `i.succ`. -/
theorem isSmallBias_blockPoweringPos (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) {n : ℕ} :
    IsSmallBias ((n : ℝ) / Fintype.card F)
      ((PMF.uniformOfFintype (F × F)).map (blockPoweringPos bits v n)) := by
  let emb : Fin n × Fin ℓ ↪ Fin (n + 1) × Fin ℓ :=
    Function.Embedding.prodMap (Fin.succEmb n) (Function.Embedding.refl (Fin ℓ))
  have h := (isSmallBias_blockPowering bits hv (n := n + 1)).map_comp_embedding emb
  rw [Nat.add_sub_cancel, PMF.map_comp] at h
  exact h

omit [Fintype F] in
/-- Transport a `(c / |F|)`-bias bound on a sample map `g : F × F → Fin n × Fin ℓ → Bool` to its
`2 * ℓ`-bit-seed, `n * ℓ`-bit-output encoding via `poweringSeedEquiv` and `finProdFinEquiv.symm`. -/
private theorem isSmallBias_blockPoweringBits_of_map (bits : F ≃+ BitString ℓ) {n : ℕ}
    (g : F × F → Fin n × Fin ℓ → Bool) {c : ℝ}
    (hg : ∀ [Fintype F], IsSmallBias (c / Fintype.card F) ((PMF.uniformOfFintype (F × F)).map g)) :
    IsSmallBias (c / 2 ^ ℓ)
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map
        fun s k => g (poweringSeedEquiv bits s) (finProdFinEquiv.symm k)) := by
  obtain ⟨hF, hcard, hlaw⟩ := uniformOfFintype_map_comp_poweringSeedEquiv bits
    ((fun x => x ∘ finProdFinEquiv.symm.toEmbedding) ∘ g)
  have h := (@hg hF).map_comp_embedding finProdFinEquiv.symm.toEmbedding
  rw [PMF.map_comp] at h
  rw [show (fun s k => g (poweringSeedEquiv bits s) (finProdFinEquiv.symm k)) =
      ((fun x => x ∘ finProdFinEquiv.symm.toEmbedding) ∘ g) ∘ poweringSeedEquiv bits from rfl, hlaw]
  simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using h

omit [Fintype F] in
/-- **Bit-string combined `0..n-1` basis-block powering has bias at most `(n - 1) / 2 ^ ℓ`**
[O'Donnell, Exercise 6.23(a)–(b)][ODonnell2014]: mapping uniform `2 * ℓ`-bit seeds through
`blockPoweringBits bits v n` stretches `2 * ℓ` bits to `n * ℓ` bits with bias at most
`(n - 1) / 2 ^ ℓ`. -/
theorem isSmallBias_blockPoweringBits (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) (n : ℕ) :
    IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ ℓ)
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map (blockPoweringBits bits v n)) :=
  isSmallBias_blockPoweringBits_of_map bits (blockPowering bits v n)
    (isSmallBias_blockPowering bits hv)

omit [Fintype F] in
/-- **Bit-string combined `0..n-1` basis-block powering has bias at most `2⁻ᵗ - 2⁻ˡ`**
[O'Donnell, Exercise 6.23(a)–(b)][ODonnell2014]: for `t ≤ ℓ` and `n ≤ 2 ^ (ℓ - t)`,
`blockPoweringBits bits v n` produces a `(2 ^ (-t) - 2 ^ (-ℓ))`-biased distribution on `n * ℓ`
bits from a `2 * ℓ`-bit seed. -/
theorem isSmallBias_blockPoweringBits_sub_two_zpow (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) {n t : ℕ} (ht : t ≤ ℓ)
    (hle : n ≤ 2 ^ (ℓ - t)) :
    IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map (blockPoweringBits bits v n)) :=
  (isSmallBias_blockPoweringBits bits hv n).mono (nat_sub_one_div_two_pow_le ht hle)

omit [Fintype F] in
/-- **Bit-string literal Exercise 6.23(b) basis-block powering (`1..n` powers) has bias at most
`n / 2 ^ ℓ`** [O'Donnell, Exercise 6.23(b)][ODonnell2014]: mapping uniform `2 * ℓ`-bit seeds through
`blockPoweringPosBits bits v n` stretches `2 * ℓ` bits to `n * ℓ` bits with bias at most
`n / 2 ^ ℓ`. -/
theorem isSmallBias_blockPoweringPosBits (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) (n : ℕ) :
    IsSmallBias ((n : ℝ) / 2 ^ ℓ)
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map (blockPoweringPosBits bits v n)) :=
  isSmallBias_blockPoweringBits_of_map bits (blockPoweringPos bits v n)
    (isSmallBias_blockPoweringPos bits hv)

omit [Fintype F] in
/-- **Bit-string literal Exercise 6.23(b) basis-block powering (`1..n` powers) has bias at most
`2⁻ᵗ`** [O'Donnell, Exercise 6.23(b)][ODonnell2014]: for `t ≤ ℓ` and `n ≤ 2 ^ (ℓ - t)`,
`blockPoweringPosBits bits v n` produces a `2 ^ (-t)`-biased distribution on `n * ℓ` bits from a
`2 * ℓ`-bit seed. -/
theorem isSmallBias_blockPoweringPosBits_two_zpow (bits : F ≃+ BitString ℓ) {v : Fin ℓ → F}
    (hv : ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, v j ≠ 0) {n t : ℕ} (ht : t ≤ ℓ)
    (hle : n ≤ 2 ^ (ℓ - t)) :
    IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)))
      ((PMF.uniformOfFintype (BitString (2 * ℓ))).map (blockPoweringPosBits bits v n)) :=
  (isSmallBias_blockPoweringPosBits bits hv n).mono (nat_div_two_pow_le ht hle)

omit [Fintype F] in
private theorem standardBasis_sum_ne_zero {ℓ : ℕ} (bits : F ≃+ BitString ℓ) :
    ∀ T : Finset (Fin ℓ), T.Nonempty → ∑ j ∈ T, bits.symm (fun r => decide (r = j)) ≠ 0 := by
  intro T hT hzero
  obtain ⟨j₀, hj₀⟩ := hT
  have hbits : bits (∑ j ∈ T, bits.symm (fun r => decide (r = j))) = 0 := by rw [hzero, map_zero]
  have hj := congrFun hbits j₀
  rw [map_sum, Finset.sum_apply, Pi.zero_apply] at hj
  have hval : ∑ j ∈ T, bits (bits.symm (fun r => decide (r = j))) j₀ = true := by
    rw [sum_eq_single j₀]
    · simp
    · intro j _ hne
      simp [hne.symm, Bool.zero_eq_false]
    · intro h
      exact absurd hj₀ h
  rw [hval] at hj
  exact Bool.noConfusion hj

/-- **Existence of an `n * ℓ`-bit combined `0..n-1` block-powering small-bias space**
[O'Donnell, Exercise 6.23(a)–(b)][ODonnell2014]: for every `n` and `ℓ`, there is a map
`BitString (2 * ℓ) → BitString (n * ℓ)` whose image of uniform is `((n - 1) / 2 ^ ℓ)`-biased. -/
theorem exists_isSmallBias_blockPowering (n ℓ : ℕ) :
    ∃ g : BitString (2 * ℓ) → BitString (n * ℓ),
      IsSmallBias (((n - 1 : ℕ) : ℝ) / 2 ^ ℓ) ((PMF.uniformOfFintype _).map g) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    exact ⟨fun _ _ => false, fun S ⟨k, _⟩ => Fin.elim0 (by simpa using k)⟩
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hℓ
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  exact ⟨blockPoweringBits bits (fun j => bits.symm (fun r => decide (r = j))) n,
    isSmallBias_blockPoweringBits bits (standardBasis_sum_ne_zero bits) n⟩

/-- **Existence of an `n * ℓ`-bit `(2⁻ᵗ - 2⁻ˡ)`-biased space from `2 * ℓ` random bits**
[O'Donnell, Exercise 6.23(a)–(b)][ODonnell2014]: for `t ≤ ℓ` and `n ≤ 2 ^ (ℓ - t)`, the combined
`0..n-1` basis-block powering map produces a `(2 ^ (-t) - 2 ^ (-ℓ))`-biased (hence
`2 ^ (-t)`-biased) sample space over `n * ℓ` bits from a `2 * ℓ`-bit seed. -/
theorem exists_isSmallBias_blockPowering_sub_two_zpow {n t ℓ : ℕ} (ht : t ≤ ℓ)
    (hle : n ≤ 2 ^ (ℓ - t)) :
    ∃ g : BitString (2 * ℓ) → BitString (n * ℓ),
      IsSmallBias ((2 : ℝ) ^ (-(t : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)))
        ((PMF.uniformOfFintype _).map g) :=
  let ⟨g, hg⟩ := exists_isSmallBias_blockPowering n ℓ
  ⟨g, hg.mono (nat_sub_one_div_two_pow_le ht hle)⟩

end BlockPowering

end Cslib.BitString
