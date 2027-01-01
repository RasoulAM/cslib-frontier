/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.KoetterVardyRadius
public import CslibFrontier.Foundations.Data.Code.ListDecoding.JohnsonBound
public import CslibFrontier.Foundations.Data.Code.RefinedJohnson
public import CslibFrontier.Init
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Koetter–Vardy radius and the refined Johnson bound

The largest Koetter–Vardy radius `kvRadiusMax l q R` for lists of size `l` is the inverse of the
refined Johnson function `refinedJohnsonBound (l + 1) q` at `1 - R`. Both are envelopes of the same
affine functions `johnsonAffine`: the Johnson function is their minimum, and its inverse is the
maximum of their inverses. The inverses with indices `l + 1 - r` and `s + 1` are the radii
`kvRadius l r s q`.

## Main definitions

* `Cslib.Code.johnsonAffineInv`: the inverses of the affine functions.

## Main results

* `Cslib.Code.isLeast_refinedJohnsonBound`, `Cslib.Code.isGreatest_johnsonAffineInv`: the two
  envelopes.
* `Cslib.Code.johnsonAffineInv_eq_kvRadius`: the inverses are the Koetter–Vardy radii.
* `Cslib.Code.kvRadiusMax_one_sub_refinedJohnsonBound`,
  `Cslib.Code.refinedJohnsonBound_kvRadiusMax`: the largest radius is the inverse function.
* `Cslib.Code.le_kvRadiusMax_of_lt_one`: a lower bound in closed form.
* `Cslib.Code.tendsto_kvRadiusMax`, `Cslib.Code.eventually_kvRadiusMax_eq`: the limits for large
  lists and for large alphabets.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problems 9.9 and 9.10, pp. 293–295.
-/

public section

namespace Cslib.Code

/-- [Roth2006], Problem 9.9(1), p. 294, for the first index. -/
theorem johnsonAffine_le_succ_left {M : ℕ} (hM : 1 < M) (q r s : ℕ) (θ : ℝ) :
    johnsonAffine M q r s θ ≤ johnsonAffine M q (r + 1) s θ ↔ M * θ ≤ r := by
  have h1 : (0 : ℝ) < M - 1 := sub_pos.mpr (by exact_mod_cast hM)
  have h0 : (0 : ℝ) < M := by linarith
  unfold johnsonAffine
  rw [div_le_div_iff_of_pos_right (by positivity)]
  push_cast
  constructor <;> intro h <;> nlinarith

/-- [Roth2006], Problem 9.9(1), p. 294, for the second index. -/
theorem johnsonAffine_le_succ_right {M q : ℕ} (hM : 1 < M) (hq : 1 < q) (r s : ℕ) (θ : ℝ) :
    johnsonAffine M q r s θ ≤ johnsonAffine M q r (s + 1) θ ↔ M * θ / (q - 1) ≤ s := by
  have h1 : (0 : ℝ) < M - 1 := sub_pos.mpr (by exact_mod_cast hM)
  have h0 : (0 : ℝ) < M := by linarith
  unfold johnsonAffine
  rw [div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hq))]
  push_cast
  constructor <;> intro h <;> nlinarith

/-- [Roth2006], Problem 9.9(2), p. 294: the refined Johnson function is the minimum of the affine
functions. -/
theorem isLeast_refinedJohnsonBound {M q : ℕ} (hq : 1 < q) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    IsLeast {t | ∃ r s : ℕ, t = johnsonAffine M q r s θ} (refinedJohnsonBound M q θ) :=
  ⟨⟨_, _, refinedJohnsonBound_eq_johnsonAffine_ceil hq hθ⟩, by
    rintro _ ⟨r, s, rfl⟩
    exact refinedJohnsonBound_le_johnsonAffine hq r s θ⟩

/-- The inverse function of `johnsonAffine M q r s`, [Roth2006], Problem 9.9(3), p. 294. -/
noncomputable def johnsonAffineInv (M q r s : ℕ) (δ : ℝ) : ℝ :=
  (δ * (M * (M - 1) / 2) - (r : ℝ) * (r - 1) / 2 - (q - 1) * s * (s - 1) / 2) /
    (((M : ℝ) - r - s + 1) * M)

section Inverse

variable {M r s : ℕ} (hM : 1 < M) (h : r + s ≤ M)
include hM h

/-- If `r + s ≤ M`, then `johnsonAffine M q r s` has positive slope and the value `δ` at
`johnsonAffineInv M q r s δ`. -/
private theorem exists_johnsonAffine_sub_eq (q : ℕ) (θ δ : ℝ) :
    ∃ c > 0, johnsonAffine M q r s θ - δ = c * (θ - johnsonAffineInv M q r s δ) := by
  have h1 : (0 : ℝ) < M - 1 := sub_pos.mpr (by exact_mod_cast hM)
  have h0 : (0 : ℝ) < M := by linarith
  have h2 : (0 : ℝ) < (M : ℝ) - r - s + 1 := by
    have : (r : ℝ) + s ≤ M := by exact_mod_cast h
    linarith
  refine ⟨((M : ℝ) - r - s + 1) * M / (M * (M - 1) / 2), by positivity, ?_⟩
  unfold johnsonAffine johnsonAffineInv
  field_simp
  ring

/-- `johnsonAffineInv` is the inverse of `johnsonAffine` if `r + s ≤ M`. -/
theorem johnsonAffine_eq_iff (q : ℕ) (θ δ : ℝ) :
    johnsonAffine M q r s θ = δ ↔ θ = johnsonAffineInv M q r s δ := by
  obtain ⟨c, hc, e⟩ := exists_johnsonAffine_sub_eq hM h q θ δ
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right hc.ne', sub_eq_zero]

/-- The inverse reflects the order, since `johnsonAffine` is increasing if `r + s ≤ M`. -/
theorem le_johnsonAffine_iff (q : ℕ) (θ δ : ℝ) :
    δ ≤ johnsonAffine M q r s θ ↔ johnsonAffineInv M q r s δ ≤ θ := by
  obtain ⟨c, hc, e⟩ := exists_johnsonAffine_sub_eq hM h q θ δ
  rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left hc, sub_nonneg]

end Inverse

/-- Below the maximum of the refined Johnson function its two ceilings add up to at most `M`. -/
private theorem ceil_add_ceil_le {M q : ℕ} (hM : 0 < M) (hq : 1 < q) {θ : ℝ}
    (hθ : θ ≤ 1 - (M ⌈/⌉ q : ℕ) / (M : ℝ)) :
    ⌈(M : ℝ) * θ⌉₊ + ⌈(M : ℝ) * θ / ((q : ℝ) - 1)⌉₊ ≤ M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ceil_mul_add_ceil_mul_div_le
    ((ceilDiv_le_iff_le_mul (by omega)).mpr (Nat.le_mul_of_pos_left _ (by omega)))
    (mul_comm q _ ▸ (ceilDiv_le_iff_le_mul (by omega)).mp le_rfl) ?_
  have := mul_le_mul_of_nonneg_left hθ hM0.le
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ hM0.ne'] at this

/-- [Roth2006], Problem 9.9(3), p. 294: on the interval where the refined Johnson function
increases, its inverse is the maximum of the inverses of the affine functions. Here
`δ = refinedJohnsonBound M q θ`. -/
theorem isGreatest_johnsonAffineInv {M q : ℕ} (hM : 1 < M) (hq : 1 < q) {θ : ℝ} (h0 : 0 ≤ θ)
    (hθ : θ ≤ 1 - (M ⌈/⌉ q : ℕ) / (M : ℝ)) :
    IsGreatest {t | ∃ r s : ℕ, r + s ≤ M ∧
      t = johnsonAffineInv M q r s (refinedJohnsonBound M q θ)} θ := by
  have hs := ceil_add_ceil_le (by omega) hq hθ
  refine ⟨⟨_, _, hs, (johnsonAffine_eq_iff hM hs q _ _).mp
    (refinedJohnsonBound_eq_johnsonAffine_ceil hq h0).symm⟩, ?_⟩
  rintro _ ⟨r, s, h, rfl⟩
  exact (le_johnsonAffine_iff hM h q _ _).mp (refinedJohnsonBound_le_johnsonAffine hq r s θ)

/-- [Roth2006], Problem 9.9(4), p. 294: the inverses are the Koetter–Vardy radii. The source
has `s < r ≤ l`. -/
theorem johnsonAffineInv_eq_kvRadius {l r s : ℕ} (hr : r ≤ l + 1) (q : ℕ) (δ : ℝ) :
    johnsonAffineInv (l + 1) q (l + 1 - r) (s + 1) δ = kvRadius l r s q (1 - δ) := by
  rw [johnsonAffineInv, kvRadius, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast [Nat.cast_sub hr]
  rw [show (l : ℝ) + 1 - (l + 1 - r) - (s + 1) + 1 = r - s by ring]
  congr 1 <;> ring

/-- No Koetter–Vardy radius exceeds the inverse of the refined Johnson function. -/
private theorem kvRadius_one_sub_refinedJohnsonBound_le {l r s q : ℕ} (hq : 1 < q) (hsr : s < r)
    (hr : r ≤ l) (θ : ℝ) :
    kvRadius l r s q (1 - refinedJohnsonBound (l + 1) q θ) ≤ θ := by
  rw [← johnsonAffineInv_eq_kvRadius (by omega)]
  exact (le_johnsonAffine_iff (by omega) (by omega) q _ _).mp
    (refinedJohnsonBound_le_johnsonAffine hq _ _ θ)

/-- Some multiplicities attain the inverse of the refined Johnson function. -/
private theorem exists_kvRadius_eq {l q : ℕ} (hq : 1 < q) {θ : ℝ} (h0 : 0 < θ)
    (hθ : θ ≤ 1 - ((l + 1) ⌈/⌉ q : ℕ) / ((l + 1 : ℕ) : ℝ)) :
    ∃ r s : ℕ, s < r ∧ r ≤ l ∧
      kvRadius l r s q (1 - refinedJohnsonBound (l + 1) q θ) = θ := by
  have hq' : (0 : ℝ) < q - 1 := sub_pos.mpr (by exact_mod_cast hq)
  have hs := ceil_add_ceil_le (M := l + 1) (by omega) hq hθ
  have hm0 : 0 < ⌈((l + 1 : ℕ) : ℝ) * θ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hv0 : 0 < ⌈((l + 1 : ℕ) : ℝ) * θ / (q - 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h := (johnsonAffine_eq_iff (by omega) hs q _ _).mp
    (refinedJohnsonBound_eq_johnsonAffine_ceil hq h0.le).symm
  set m := ⌈((l + 1 : ℕ) : ℝ) * θ⌉₊
  set v := ⌈((l + 1 : ℕ) : ℝ) * θ / (q - 1)⌉₊
  refine ⟨l + 1 - m, v - 1, by omega, by omega, ?_⟩
  rw [← johnsonAffineInv_eq_kvRadius (by omega),
    show l + 1 - (l + 1 - m) = m by omega, show v - 1 + 1 = v by omega, ← h]

/-- An upper bound for the largest radius by the refined Johnson function. -/
private theorem kvRadiusMax_le_of_le_refinedJohnsonBound {l q : ℕ} (hl : 1 ≤ l) (hq : 1 < q)
    {R θ : ℝ} (h : 1 - R ≤ refinedJohnsonBound (l + 1) q θ) : kvRadiusMax l q R ≤ θ := by
  obtain ⟨r, s, h1, h2, e⟩ := exists_kvRadius_eq_kvRadiusMax hl q R
  exact e ▸ (kvRadius_anti h1.le q (by linarith)).trans
    (kvRadius_one_sub_refinedJohnsonBound_le hq h1 h2 θ)

/-- A lower bound for the largest radius by the refined Johnson function. -/
private theorem le_kvRadiusMax_of_refinedJohnsonBound_le {l q : ℕ} (hq : 1 < q) {R θ : ℝ}
    (h0 : 0 < θ) (hθ : θ ≤ 1 - ((l + 1) ⌈/⌉ q : ℕ) / ((l + 1 : ℕ) : ℝ))
    (h : refinedJohnsonBound (l + 1) q θ ≤ 1 - R) : θ ≤ kvRadiusMax l q R := by
  obtain ⟨r, s, h1, h2, h3⟩ := exists_kvRadius_eq hq h0 hθ
  exact h3.symm.le.trans
    ((kvRadius_anti h1.le q (by linarith)).trans (kvRadius_le_kvRadiusMax h1 h2 q R))

/-- [Roth2006], Problem 9.9(5), p. 294: the largest radius is the inverse of the refined Johnson
function on the interval where that function increases. The source excludes `δ = 0`,
that is `θ = 0`. -/
theorem kvRadiusMax_one_sub_refinedJohnsonBound {l q : ℕ} (hq : 1 < q) {θ : ℝ}
    (h0 : 0 ≤ θ) (hθ : θ ≤ 1 - ((l + 1) ⌈/⌉ q : ℕ) / ((l + 1 : ℕ) : ℝ)) :
    kvRadiusMax l q (1 - refinedJohnsonBound (l + 1) q θ) = θ := by
  rcases h0.eq_or_lt with rfl | h0
  · have hz : refinedJohnsonBound (l + 1) q 0 = 0 := by simp [refinedJohnsonBound]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    rw [hz, sub_zero]
    refine le_antisymm (kvRadiusMax_le_of_le_refinedJohnsonBound hl hq (by rw [hz, sub_self])) ?_
    have h := kvRadius_le_kvRadiusMax hl le_rfl q 1
    rwa [kvRadius_zero_right hl (by omega), gsRadius_self hl, sub_self, zero_div] at h
  obtain ⟨r, s, h1, h2, -⟩ := exists_kvRadius_eq hq h0 hθ
  exact le_antisymm (kvRadiusMax_le_of_le_refinedJohnsonBound (by omega) hq (by linarith))
    (le_kvRadiusMax_of_refinedJohnsonBound_le hq h0 hθ (by linarith))

/-- [Roth2006], Problem 9.10(1), p. 294: for rates `R < 1` with `1 - R` at most the maximum of the
refined Johnson function, the largest radius is the point `θ` of the increasing part with
`refinedJohnsonBound (l + 1) q θ = 1 - R`. -/
theorem refinedJohnsonBound_kvRadiusMax {l q : ℕ} (hq : 1 < q) {R : ℝ} (hR : R < 1)
    (hR' : 1 - refinedJohnsonBound (l + 1) q (1 - ((l + 1) ⌈/⌉ q : ℕ) / ((l + 1 : ℕ) : ℝ)) ≤ R) :
    0 < kvRadiusMax l q R ∧
      kvRadiusMax l q R ≤ 1 - ((l + 1) ⌈/⌉ q : ℕ) / ((l + 1 : ℕ) : ℝ) ∧
      refinedJohnsonBound (l + 1) q (kvRadiusMax l q R) = 1 - R := by
  have hl : 1 ≤ l := by
    by_contra h
    obtain rfl : l = 0 := by omega
    simp [refinedJohnsonBound] at hR'
    linarith
  have hz : refinedJohnsonBound (l + 1) q 0 = 0 := by simp [refinedJohnsonBound]
  have hm := (refinedJohnsonBound_maximum (M := l + 1) (by omega) hq).1
  obtain ⟨θ, ⟨h0, h1⟩, h⟩ := intermediate_value_Icc hm.1
    ((continuousOn_refinedJohnsonBound (l + 1) hq).mono (Set.Icc_subset_Icc_right hm.2))
    (show 1 - R ∈ Set.Icc _ _ by rw [hz]; exact ⟨by linarith, by linarith⟩)
  have h0 : 0 < θ := h0.lt_of_ne (by rintro rfl; rw [hz] at h; linarith)
  have e : kvRadiusMax l q R = θ := by
    rw [← kvRadiusMax_one_sub_refinedJohnsonBound hq h0.le h1, h, sub_sub_cancel]
  rw [e]
  exact ⟨h0, h1, h⟩

private theorem ceil_sq (x : ℝ) : -x ^ 2 / 2 - x / 2 - 1 / 8 ≤ (⌈x⌉ : ℝ) * (⌈x⌉ - 1) / 2 - ⌈x⌉ * x ∧
    (⌈x⌉ : ℝ) * (⌈x⌉ - 1) / 2 - ⌈x⌉ * x ≤ -x ^ 2 / 2 - x / 2 := by
  have h1 := Int.le_ceil x
  have h2 := Int.ceil_lt_add_one x
  constructor
  · nlinarith [sq_nonneg ((⌈x⌉ : ℝ) - x - 1 / 2)]
  · nlinarith

/-- The refined Johnson function differs from the quadratic Johnson bound by at most
`q / (4 * M * (M - 1))`. The upper bound is the hint of [Roth2006], Problem 9.10(2), p. 295. -/
theorem refinedJohnsonBound_mem_Icc (M : ℕ) {q : ℕ} (hq : 1 < q) (θ : ℝ) :
    refinedJohnsonBound M q θ ∈ Set.Icc
      ((M : ℝ) / (M - 1) * (2 * θ - q / (q - 1) * θ ^ 2) - q / (4 * (M * (M - 1))))
      ((M : ℝ) / (M - 1) * (2 * θ - q / (q - 1) * θ ^ 2)) := by
  rcases le_or_gt M 1 with hM | hM
  · obtain rfl | rfl : M = 0 ∨ M = 1 := by omega
    all_goals simp [refinedJohnsonBound]
  have hM1 : (0 : ℝ) < M - 1 := sub_pos.mpr (by exact_mod_cast hM)
  have hM0 : (0 : ℝ) < M := by linarith
  have hq' : (0 : ℝ) < q - 1 := sub_pos.mpr (by exact_mod_cast hq)
  obtain ⟨a1, a2⟩ := ceil_sq (M * θ)
  obtain ⟨b1, b2⟩ := ceil_sq (M * θ / (q - 1))
  have b1 := mul_le_mul_of_nonneg_left b1 hq'.le
  have b2 := mul_le_mul_of_nonneg_left b2 hq'.le
  have e (a : ℝ) : (q - 1 : ℝ) * (a * (a - 1) / 2 - a * (M * θ / (q - 1))) =
      (q - 1) * a * (a - 1) / 2 - a * (M * θ) := by field_simp
  rw [e] at b1 b2
  have e1 : (q - 1 : ℝ) * (-(M * θ / (q - 1)) ^ 2 / 2 - M * θ / (q - 1) / 2) =
      -(M * θ) ^ 2 / (2 * (q - 1)) - M * θ / 2 := by field_simp
  have e2 : (M : ℝ) / (M - 1) * (2 * θ - q / (q - 1) * θ ^ 2) =
      (M * (M * θ) - (M * θ) ^ 2 / 2 - (M * θ) ^ 2 / (2 * (q - 1))) / (M * (M - 1) / 2) := by
    field_simp; ring
  have e3 : (q : ℝ) / (4 * (M * (M - 1))) = (q / 8) / (M * (M - 1) / 2) := by field_simp; norm_num
  rw [Set.mem_Icc, e2, e3, ← sub_div]
  simp only [refinedJohnsonBound]
  have hd : (0 : ℝ) ≤ M * (M - 1) / 2 := by positivity
  have e4 : (q - 1 : ℝ) * (-(M * θ / (q - 1)) ^ 2 / 2 - M * θ / (q - 1) / 2 - 1 / 8) =
      -(M * θ) ^ 2 / (2 * (q - 1)) - M * θ / 2 - (q - 1) / 8 := by rw [mul_sub, e1]; ring
  rw [e4] at b1
  rw [e1] at b2
  rw [neg_div] at b1 b2
  constructor <;> refine div_le_div_of_nonneg_right ?_ hd <;> linarith

/-- [Roth2006], Problem 9.10(2), p. 295: a lower bound for the largest radius in closed form. -/
theorem le_kvRadiusMax_of_lt_one {l q : ℕ} (hq : 1 < q) {R : ℝ} (hR : R < 1)
    (hR' : 1 - refinedJohnsonBound (l + 1) q (1 - ((l + 1) ⌈/⌉ q : ℕ) / ((l + 1 : ℕ) : ℝ)) ≤ R) :
    (q - 1) / q * (1 - √((l * q * R + q - l - 1) / ((l + 1) * (q - 1)))) ≤
      kvRadiusMax l q R := by
  obtain ⟨hpos, -, hθ⟩ := refinedJohnsonBound_kvRadiusMax hq hR hR'
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hpos
  set θ := kvRadiusMax l q R
  have hq' : (0 : ℝ) < q - 1 := sub_pos.mpr (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < q := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 := (refinedJohnsonBound_mem_Icc (l + 1) hq θ).2
  rw [hθ] at h1
  push_cast at h1
  rw [show (l : ℝ) + 1 - 1 = l by ring, div_mul_eq_mul_div, le_div_iff₀ hl0] at h1
  have h2 : 1 - q * θ / (q - 1) ≤ √((l * q * R + q - l - 1) / ((l + 1) * (q - 1))) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have e : (1 - q * θ / (q - 1)) ^ 2 * ((l + 1) * (q - 1)) =
        (l + 1) * (q - 1) - q * ((l + 1) * (2 * θ - q / (q - 1) * θ ^ 2)) := by
      field_simp; ring
    rw [e]
    nlinarith
  have h3 : (q - 1 : ℝ) / q * (1 - (1 - q * θ / (q - 1))) = θ := by field_simp; ring
  rw [← h3]
  gcongr

open Filter Topology

/-- For large codes the refined Johnson function tends to the quadratic Johnson bound, the hint of
[Roth2006], Problem 9.10(3), p. 295. -/
theorem tendsto_refinedJohnsonBound {q : ℕ} (hq : 1 < q) (θ : ℝ) :
    Tendsto (fun l : ℕ => refinedJohnsonBound (l + 1) q θ) atTop
      (𝓝 (2 * θ - q / (q - 1) * θ ^ 2)) := by
  have h1 : Tendsto (fun l : ℕ => 1 + 1 / (l : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have h2 := h1.mul_const (2 * θ - q / (q - 1) * θ ^ 2)
  rw [one_mul] at h2
  have h3 : Tendsto (fun l : ℕ => (1 + 1 / (l : ℝ)) * (2 * θ - q / (q - 1) * θ ^ 2) - q / (l : ℝ))
      atTop (𝓝 (2 * θ - q / (q - 1) * θ ^ 2)) := by
    simpa using h2.sub (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h2 ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with l hl
  all_goals
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    have h := refinedJohnsonBound_mem_Icc (l + 1) hq θ
    rw [Set.mem_Icc] at h
    push_cast at h
    rw [show (l : ℝ) + 1 - 1 = l by ring, show ((l : ℝ) + 1) / l = 1 + 1 / l by field_simp] at h
  · refine le_trans (sub_le_sub_left ?_ _) h.1
    exact div_le_div_of_nonneg_left (by positivity) hl0 (by nlinarith)
  · exact h.2

/-- Every `θ < 1 - 1 / q` is below the maximum point of the refined Johnson function for long
lists. -/
private theorem eventually_le_one_sub_ceilDiv {q : ℕ} (hq : 1 < q) {θ : ℝ} (hθ : θ < 1 - 1 / q) :
    ∀ᶠ l : ℕ in atTop, θ ≤ 1 - ((l + 1) ⌈/⌉ q : ℕ) / ((l + 1 : ℕ) : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const
    (sub_pos.mpr hθ), eventually_ge_atTop 1] with l h1 h2
  have hl0 : (0 : ℝ) < l := by exact_mod_cast h2
  have hce : (((l + 1) ⌈/⌉ q : ℕ) : ℝ) * q ≤ l + q := by
    have : (l + 1) ⌈/⌉ q * q ≤ l + q := by
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.div_mul_le_self _ _).trans (by omega)
    exact_mod_cast this
  have h3 : (((l + 1) ⌈/⌉ q : ℕ) : ℝ) / (l + 1) ≤ 1 / q + 1 / l := by
    have e : (1 : ℝ) / q + 1 / l = (l + q) / (q * l) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hce hl0.le]
  rw [Nat.cast_add_one]
  linarith

/-- [Roth2006], Problem 9.10(3), p. 295: for long lists the largest radius tends to the `q`-ary
Johnson radius `(q - 1) / q * (1 - √((q * R - 1) / (q - 1)))`. -/
theorem tendsto_kvRadiusMax {q : ℕ} (hq : 1 < q) {R : ℝ} (hR : 1 / q < R) (hR1 : R < 1) :
    Tendsto (fun l : ℕ => kvRadiusMax l q R) atTop (𝓝 (johnsonRadius q (1 - R))) := by
  have hq' : (0 : ℝ) < q - 1 := sub_pos.mpr (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < q := by linarith
  have hJ : johnsonRadius q (1 - R) = (q - 1) / q * (1 - √((q * R - 1) / (q - 1))) := by
    have e : 1 - q * (1 - R) / (q - 1 : ℝ) = (q * R - 1) / (q - 1) := by field_simp; ring
    rw [johnsonRadius, e, one_sub_div hq0.ne']
  rw [hJ]
  have hqR : 0 < q * R - 1 := by rw [div_lt_iff₀ hq0] at hR; linarith
  set w := √((q * R - 1) / (q - 1))
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w ^ 2 = (q * R - 1) / (q - 1) := Real.sq_sqrt (by positivity)
  have hw1 : w < 1 := by
    rw [← abs_of_pos hw0, ← sq_lt_one_iff_abs_lt_one, hw2, div_lt_one hq']
    nlinarith
  -- the limit function at `(q - 1) / q * (1 - u)`
  have hg (u : ℝ) : 2 * ((q - 1) / q * (1 - u)) - q / (q - 1) * ((q - 1) / q * (1 - u)) ^ 2 =
      (1 - R) + (q - 1) / q * (w ^ 2 - u ^ 2) := by
    rw [hw2]; field_simp; ring
  have hc : Continuous fun u : ℝ => (q - 1 : ℝ) / q * (1 - u) := by fun_prop
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, w < u ∧ u < 1 ∧ a < (q - 1) / q * (1 - u) :=
      ((eventually_mem_nhdsWithin (s := Set.Ioi w)).and
        (((eventually_lt_nhds hw1).filter_mono nhdsWithin_le_nhds).and
        ((hc.continuousAt.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds))).exists
    have hJ := (tendsto_refinedJohnsonBound hq ((q - 1) / q * (1 - u))).eventually_lt_const
      (u := 1 - R) (by
        rw [hg]
        have := mul_pos (show 0 < (q - 1 : ℝ) / q by positivity)
          (show 0 < u ^ 2 - w ^ 2 by nlinarith)
        linarith)
    have hθ := eventually_le_one_sub_ceilDiv hq (θ := (q - 1) / q * (1 - u)) (by
      rw [one_sub_div hq0.ne']
      exact mul_lt_of_lt_one_right (by positivity) (by linarith))
    filter_upwards [hJ, hθ] with l h1 h2
    exact hu3.trans_le (le_kvRadiusMax_of_refinedJohnsonBound_le hq
      (by have := sub_pos.mpr hu2; positivity) h2 h1.le)
  · intro a ha
    obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, u < w ∧ 0 < u ∧ (q - 1) / q * (1 - u) < a :=
      ((eventually_mem_nhdsWithin (s := Set.Iio w)).and
        (((eventually_gt_nhds hw0).filter_mono nhdsWithin_le_nhds).and
        ((hc.continuousAt.eventually_lt_const ha).filter_mono nhdsWithin_le_nhds))).exists
    have hJ := (tendsto_refinedJohnsonBound hq ((q - 1) / q * (1 - u))).eventually_const_lt
      (u := 1 - R) (by
        rw [hg]
        have := mul_pos (show 0 < (q - 1 : ℝ) / q by positivity)
          (show 0 < w ^ 2 - u ^ 2 by nlinarith)
        linarith)
    filter_upwards [hJ, eventually_ge_atTop 1] with l h1 h2
    exact (kvRadiusMax_le_of_le_refinedJohnsonBound h2 hq h1.le).trans_lt hu3

/-- [Roth2006], Problem 9.10(4), p. 295: over large alphabets the largest Koetter–Vardy radius is
the Guruswami–Sudan radius. Equality holds from some `q` on, which is stronger than the limit. -/
theorem eventually_kvRadiusMax_eq (l : ℕ) (R : ℝ) :
    ∀ᶠ q : ℝ in atTop, kvRadiusMax l q R = gsRadiusMax l R := by
  have hev : ∀ᶠ q : ℝ in atTop, ∀ r ∈ Finset.range (l + 1), ∀ s ∈ Finset.range r,
      kvRadius l r s q R ≤ gsRadiusMax l R := by
    refine (eventually_all_finset _).mpr fun r h2 => (eventually_all_finset _).mpr fun s h1 => ?_
    rw [Finset.mem_range] at h1 h2
    replace h2 : r ≤ l := by omega
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact .of_forall fun q => (kvRadius_zero_right h1 (by omega) q R).trans_le
        (gsRadius_le_gsRadiusMax h1 h2 R)
    · have : (0 : ℝ) < r - s := sub_pos.mpr (by exact_mod_cast h1)
      have hc : (1 : ℝ) ≤ (s + 1).choose 2 := by
        exact_mod_cast Nat.choose_pos (by omega : 2 ≤ s + 1)
      filter_upwards [eventually_ge_atTop (max 1 (1 + (l + 1).choose 2 * (1 - R) -
        (l + 1 - r).choose 2 - gsRadiusMax l R * ((l + 1) * (r - s))))] with q hq
      have h3 := (le_max_left _ _).trans hq
      have h4 := (le_max_right _ _).trans hq
      rw [kvRadius, div_le_iff₀ (by positivity)]
      nlinarith
  filter_upwards [hev] with q hq
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  obtain ⟨r, s, h1, h2, e⟩ := exists_kvRadius_eq_kvRadiusMax hl q R
  exact le_antisymm (e ▸ hq r (Finset.mem_range.mpr (by omega)) s (Finset.mem_range.mpr h1))
    (gsRadiusMax_le_kvRadiusMax l q R)

end Cslib.Code
