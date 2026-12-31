/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.Peres
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.InfluenceBasic
import CslibFrontier.Foundations.BooleanAnalysis.InfluenceIdentities
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSensitivityInfluence
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThresholdSignRound
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary total-influence and noise-sensitivity bounds for polynomial threshold functions

Every degree-`k` polynomial threshold function `f : (ι → Bool) → Bool` on `n = |ι|` bits has total
influence at most `2 * n ^ (1 - 1 / 2 ^ k)` (`BitString.IsPTF.totalInfluence_le_two_mul_rpow`) and
noise sensitivity at most `3 * δ ^ (1 / 2 ^ k)` for all `0 ≤ δ ≤ 1 / 2`
(`BitString.IsPTF.noiseSensitivity_le_three_mul_rpow`), so the class of degree-`k` PTFs is
uniformly noise-stable (`BitString.isUniformlyNoiseStable_isPTF`)
[O'Donnell, Exercise 5.45][ODonnell2014]
(Diakonikolas–Harsha–Klivans–Meka–Raghavendra–Servedio–Tan, 2010).

For `k = 0`, `f` is constant and has total influence `0`. For `k > 0`, writing `f = sgn(p)` with
`p` of Fourier degree at most `k`, each coordinate influence equals the correlation
`𝔼[f(x) xᵢ sgn(Dᵢ p(x))]` (part (a)), so summing over `i` gives `I[f] ≤ 𝔼[|∑ᵢ xᵢ sgn(Dᵢ p(x))|]`
(part (b)). Cauchy–Schwarz expands the square into `n` plus off-diagonal terms
`𝔼[xᵢ xⱼ sgn(Dᵢ p(x)) sgn(Dⱼ p(x))]` (part (c)), which reduce via
[O'Donnell, Exercise 2.19][ODonnell2014] (`expect_chi_mul_chi_mul_eq_expect_derivative_mul`) and
AM–GM to `I[f] ≤ √(n + ∑ᵢ I[sgn(Dᵢ p)])` (part (d)). Because each `sgn(Dᵢ p)` is a degree-`(k - 1)`
PTF by `isPTF_iff_exists_signRound_weak`, induction on `k` yields `2 * n ^ (1 - 1 / 2 ^ k)`
(part (e)). Applying [O'Donnell, Theorem 5.35][ODonnell2014]
(`noiseSensitivity_le_div_of_totalInfluence_le`) together with `IsPTF.comp_add_comp` yields
`NS_δ[f] ≤ 3 * δ ^ (1 / 2 ^ k)` for `0 ≤ δ ≤ 1 / 2` and uniform noise stability of degree-`k` PTFs
(part (f)).

## Main results

* `Cslib.BitString.expect_signVal_mul_chi_mul_signRound_derivative`: Exercise 5.45(a).
* `Cslib.BitString.totalInfluence_le_expect_abs_sum_chi_mul_signRound_derivative`: Exercise 5.45(b).
* `Cslib.BitString.totalInfluence_le_sqrt_card_add_sum_offDiag`: Exercise 5.45(c).
* `Cslib.BitString.totalInfluence_le_sqrt_card_add_sum_totalInfluence_derivative`: Exercise 5.45(d).
* `Cslib.BitString.IsPTF.totalInfluence_le_two_mul_rpow`: Exercise 5.45(e),
  `I[f] ≤ 2 * n ^ (1 - 1 / 2 ^ k)`.
* `Cslib.BitString.IsPTF.noiseSensitivity_le_three_mul_rpow`,
  `Cslib.BitString.isUniformlyNoiseStable_isPTF`: Exercise 5.45(f),
  `NS_δ[f] ≤ 3 * δ ^ (1 / 2 ^ k)` for `0 ≤ δ ≤ 1 / 2` and uniform noise stability of degree-`k`
  PTFs.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercise 5.45, pp. 139–140.
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exercise 5.45(a)** [ODonnell2014]: if `f = sgn(p)`, then
`𝔼[f(x) xᵢ sgn(Dᵢ p(x))] = Infᵢ[f]` for every coordinate `i`. -/
theorem expect_signVal_mul_chi_mul_signRound_derivative {f : (ι → Bool) → Bool}
    {p : (ι → Bool) → ℝ} (hp : ∀ x, signRound p x = f x) (i : ι) :
    𝔼 x, signVal (f x) * chi ℝ {i} x * signVal (signRound (derivative i p) x) =
      influence i (fun x => signVal (f x)) := by
  have hpoint (x : ι → Bool) :
      derivative i (fun y => signVal (f y)) x * signVal (signRound (derivative i p) x) =
        derivative i (fun y => signVal (f y)) x ^ 2 := by
    have hf0 := hp (update x i false)
    have hf1 := hp (update x i true)
    rw [signRound_apply] at hf0 hf1
    rw [signRound_apply, derivative, derivative]
    cases h0 : f (update x i false) <;> cases h1 : f (update x i true) <;>
      simp only [h0, h1, decide_eq_false_iff_not, decide_eq_true_eq, not_lt, signVal_false,
        signVal_true] at hf0 hf1 ⊢
    · ring
    · have hpos : 0 < (p (update x i false) - p (update x i true)) / 2 := by linarith
      rw [decide_eq_false (not_lt.mpr hpos.le), signVal_false]
      ring
    · have hneg : (p (update x i false) - p (update x i true)) / 2 < 0 := by linarith
      rw [decide_eq_true hneg, signVal_true]
      ring
    · ring
  have hflip := expect_update_false_add_update_true
    (fun x => signVal (f x) * chi ℝ {i} x * signVal (signRound (derivative i p) x)) i
  have havg :
      𝔼 x, (signVal (f (update x i false)) * chi ℝ {i} (update x i false) *
          signVal (signRound (derivative i p) (update x i false)) +
        signVal (f (update x i true)) * chi ℝ {i} (update x i true) *
          signVal (signRound (derivative i p) (update x i true))) =
        2 * influence i (fun x => signVal (f x)) := by
    rw [influence, mul_expect]
    refine expect_congr rfl fun x _ => ?_
    have hs (b : Bool) :
        signRound (derivative i p) (update x i b) = signRound (derivative i p) x := by
      simp only [signRound_apply, derivative_update]
    rw [← hpoint x, hs false, hs true, chi_singleton, chi_singleton, update_self, update_self,
      signVal_false, signVal_true]
    change _ = 2 * ((signVal (f (update x i false)) - signVal (f (update x i true))) / 2 * _)
    ring
  linarith

/-- **Exercise 5.45(b)** [ODonnell2014]: if `f = sgn(p)`, then
`I[f] ≤ 𝔼[|∑ᵢ xᵢ sgn(Dᵢ p(x))|]`. -/
theorem totalInfluence_le_expect_abs_sum_chi_mul_signRound_derivative {f : (ι → Bool) → Bool}
    {p : (ι → Bool) → ℝ} (hp : ∀ x, signRound p x = f x) :
    totalInfluence (fun x => signVal (f x)) ≤
      𝔼 x, |∑ i, chi ℝ {i} x * signVal (signRound (derivative i p) x)| := by
  have heq : totalInfluence (fun x => signVal (f x)) =
      𝔼 x, signVal (f x) * ∑ i, chi ℝ {i} x * signVal (signRound (derivative i p) x) := by
    rw [totalInfluence]
    simp_rw [← expect_signVal_mul_chi_mul_signRound_derivative hp, ← expect_sum_comm]
    refine expect_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [heq]
  refine expect_le_expect fun x _ => ?_
  calc signVal (f x) * ∑ i, chi ℝ {i} x * signVal (signRound (derivative i p) x)
      ≤ |signVal (f x) * ∑ i, chi ℝ {i} x * signVal (signRound (derivative i p) x)| :=
        le_abs_self _
    _ = |∑ i, chi ℝ {i} x * signVal (signRound (derivative i p) x)| := by
        rw [abs_mul, abs_signVal, one_mul]

/-- **Exercise 5.45(c)** [ODonnell2014]: Cauchy–Schwarz yields
`I[f] ≤ √(n + ∑_{i ≠ j} 𝔼[xᵢ xⱼ sgn(Dᵢ p(x)) sgn(Dⱼ p(x))])`. -/
theorem totalInfluence_le_sqrt_card_add_sum_offDiag {f : (ι → Bool) → Bool}
    {p : (ι → Bool) → ℝ} (hp : ∀ x, signRound p x = f x) :
    totalInfluence (fun x => signVal (f x)) ≤
      Real.sqrt ((Fintype.card ι : ℝ) +
        ∑ i, ∑ j ∈ univ.erase i,
          𝔼 x, chi ℝ {i} x * chi ℝ {j} x *
            signVal (signRound (derivative i p) x) *
            signVal (signRound (derivative j p) x)) := by
  let a : ι → (ι → Bool) → ℝ := fun i x => chi ℝ {i} x * signVal (signRound (derivative i p) x)
  have hsq_eq :
      𝔼 x, (∑ i, a i x) ^ 2 =
        (Fintype.card ι : ℝ) +
          ∑ i, ∑ j ∈ univ.erase i,
            𝔼 x, chi ℝ {i} x * chi ℝ {j} x *
              signVal (signRound (derivative i p) x) *
              signVal (signRound (derivative j p) x) := by
    have hdiag (i : ι) : 𝔼 x, a i x * a i x = 1 := by
      have h1 (x : ι → Bool) : a i x * a i x = 1 := by
        dsimp only [a]
        calc chi ℝ {i} x * signVal (signRound (derivative i p) x) *
              (chi ℝ {i} x * signVal (signRound (derivative i p) x))
            = (chi ℝ {i} x * chi ℝ {i} x) *
                (signVal (signRound (derivative i p) x) *
                  signVal (signRound (derivative i p) x)) := by ring
          _ = 1 := by rw [chi_mul_self, signVal_mul_self, mul_one]
      simpa only [h1] using expect_const (univ_nonempty : (univ : Finset (ι → Bool)).Nonempty)
        (1 : ℝ)
    calc 𝔼 x, (∑ i, a i x) ^ 2
        = 𝔼 x, ∑ i, ∑ j, a i x * a j x :=
          expect_congr rfl fun x _ => by rw [sq, sum_mul_sum]
      _ = ∑ i, ∑ j, 𝔼 x, a i x * a j x := by
          rw [expect_sum_comm]
          exact sum_congr rfl fun i _ => expect_sum_comm _ _ _
      _ = ∑ i, (1 + ∑ j ∈ univ.erase i, 𝔼 x, a i x * a j x) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← add_sum_erase _ _ (mem_univ i), hdiag i]
      _ = (Fintype.card ι : ℝ) + ∑ i, ∑ j ∈ univ.erase i, 𝔼 x, a i x * a j x := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      _ = _ := by
          congr 1
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => expect_congr rfl fun x _ => ?_
          dsimp only [a]
          ring
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := totalInfluence_le_expect_abs_sum_chi_mul_signRound_derivative hp
  have h2 : (𝔼 x, |∑ i, a i x|) ^ 2 ≤ 𝔼 x, (∑ i, a i x) ^ 2 := by
    simpa only [sq_abs] using
      sq_expect_le_expect_sq (univ : Finset (ι → Bool)) fun x => |∑ i, a i x|
  calc totalInfluence (fun x => signVal (f x)) ^ 2
      ≤ (𝔼 x, |∑ i, a i x|) ^ 2 :=
        pow_le_pow_left₀ (totalInfluence_nonneg _) h1 2
    _ ≤ 𝔼 x, (∑ i, a i x) ^ 2 := h2
    _ = _ := hsq_eq

/-- **Exercise 5.45(d)** [ODonnell2014]: applying Exercise 2.19 and AM–GM bounds
`I[f] ≤ √(n + ∑ᵢ I[sgn(Dᵢ p)])`. -/
theorem totalInfluence_le_sqrt_card_add_sum_totalInfluence_derivative {f : (ι → Bool) → Bool}
    {p : (ι → Bool) → ℝ} (hp : ∀ x, signRound p x = f x) :
    totalInfluence (fun x => signVal (f x)) ≤
      Real.sqrt ((Fintype.card ι : ℝ) +
        ∑ i, totalInfluence (fun x => signVal (signRound (derivative i p) x))) := by
  let g : ι → (ι → Bool) → ℝ := fun i x => signVal (signRound (derivative i p) x)
  have hpair (i j : ι) (hij : i ≠ j) :
      𝔼 x, chi ℝ {i} x * chi ℝ {j} x * g i x * g j x ≤
        (influence j (g i) + influence i (g j)) / 2 := by
    rw [expect_chi_mul_chi_mul_eq_expect_derivative_mul hij
      (fun x => by simp only [g, signRound_apply, derivative_update])
      (fun x => by simp only [g, signRound_apply, derivative_update])]
    have hpt (x : ι → Bool) :
        derivative j (g i) x * derivative i (g j) x ≤
          (derivative j (g i) x ^ 2 + derivative i (g j) x ^ 2) / 2 := by
      nlinarith [sq_nonneg (derivative j (g i) x - derivative i (g j) x)]
    calc 𝔼 x, derivative j (g i) x * derivative i (g j) x
        ≤ 𝔼 x, (derivative j (g i) x ^ 2 + derivative i (g j) x ^ 2) / 2 :=
          expect_le_expect fun x _ => hpt x
      _ = (influence j (g i) + influence i (g j)) / 2 := by
          simp only [div_eq_mul_inv, ← expect_mul, expect_add_distrib, influence]
  have hoff_le :
      ∑ i, ∑ j ∈ univ.erase i, 𝔼 x, chi ℝ {i} x * chi ℝ {j} x * g i x * g j x ≤
        ∑ i, totalInfluence (g i) := by
    have hsum1 :
        ∑ i, ∑ j ∈ univ.erase i, 𝔼 x, chi ℝ {i} x * chi ℝ {j} x * g i x * g j x ≤
          ∑ i, ∑ j ∈ univ.erase i, (influence j (g i) + influence i (g j)) / 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j hj => hpair i j (mem_erase.mp hj).1.symm
    have hswap :
        ∑ i : ι, ∑ j ∈ univ.erase i, influence i (g j) =
          ∑ i : ι, ∑ j ∈ univ.erase i, influence j (g i) := by
      simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
      congr 1
      exact sum_comm
    have hsum2 :
        ∑ i : ι, ∑ j ∈ univ.erase i, (influence j (g i) + influence i (g j)) / 2 =
          ∑ i : ι, ∑ j ∈ univ.erase i, influence j (g i) := by
      simp_rw [div_eq_mul_inv, add_mul, sum_add_distrib, ← sum_mul, hswap]
      ring
    calc ∑ i, ∑ j ∈ univ.erase i, 𝔼 x, chi ℝ {i} x * chi ℝ {j} x * g i x * g j x
        ≤ ∑ i, ∑ j ∈ univ.erase i, influence j (g i) := hsum1.trans_eq hsum2
      _ ≤ ∑ i, totalInfluence (g i) :=
          sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
            influence_nonneg _ _
  exact (totalInfluence_le_sqrt_card_add_sum_offDiag hp).trans
    (Real.sqrt_le_sqrt (add_le_add_right hoff_le _))

/-- **Elementary inductive total-influence bound for degree-`k` PTFs**
[O'Donnell, Exercise 5.45][ODonnell2014] (DHK+10): every degree-`k` polynomial threshold function
on `n` bits satisfies `I[f] ≤ 2 * n ^ (1 - 1 / 2 ^ k)`. -/
theorem IsPTF.totalInfluence_le_two_mul_rpow {k : ℕ} {f : (ι → Bool) → Bool} (hf : IsPTF k f) :
    totalInfluence (fun x => signVal (f x)) ≤
      2 * (Fintype.card ι : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) := by
  induction k generalizing f with
  | zero =>
    have hconst : (fun x => signVal (f x)) = fun _ => signVal (f fun _ => false) :=
      funext fun x => congrArg signVal (hf.apply_eq_of_zero x _)
    rw [hconst, totalInfluence_const]
    positivity
  | succ k ih =>
    set n := Fintype.card ι
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
      rw [totalInfluence, Finset.univ_eq_empty, sum_empty]
      positivity
    · obtain ⟨p, hpdeg, hp⟩ := isPTF_iff_exists_signRound_weak.1 hf
      have hptf_deriv (i : ι) : IsPTF k (signRound (derivative i p)) := by
        refine isPTF_iff_exists_signRound_weak.2 ⟨derivative i p, fun S hS => ?_, fun _ => rfl⟩
        rw [fourierCoeff_derivative]
        split_ifs with hi
        · rfl
        · refine hpdeg (insert i S) ?_
          rw [card_insert_of_notMem hi]
          omega
      have hsum_le :
          ∑ i : ι, totalInfluence (fun x => signVal (signRound (derivative i p) x)) ≤
            (n : ℝ) * (2 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)) := by
        simpa only [sum_const, card_univ, nsmul_eq_mul] using
          sum_le_sum fun i (_ : i ∈ univ) => ih (hptf_deriv i)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn0_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv_le : 1 / (2 : ℝ) ^ k ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
      have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (2 : ℝ) ^ k) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 : ℝ) ≤ 2 - 1 / (2 : ℝ) ^ k)
      have hmul_rpow : (n : ℝ) * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k) =
          (n : ℝ) ^ (2 - 1 / (2 : ℝ) ^ k) := by
        rw [← Real.rpow_one_add' hn0_pos.le (by linarith)]
        congr 1
        ring
      have hsq_eq : (2 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1))) ^ 2 =
          4 * (n : ℝ) ^ (2 - 1 / (2 : ℝ) ^ k) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1))) 2,
          ← Real.rpow_mul hn0_pos.le]
        have hexp : (1 - 1 / (2 : ℝ) ^ (k + 1)) * (2 : ℕ) = 2 - 1 / (2 : ℝ) ^ k := by
          rw [pow_succ, Nat.cast_ofNat]
          field_simp
        rw [hexp]
        norm_num
      refine (totalInfluence_le_sqrt_card_add_sum_totalInfluence_derivative hp).trans ?_
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ (k + 1)))]
      refine Real.sqrt_le_sqrt ?_
      rw [hsq_eq]
      linarith [hsum_le, hmul_rpow, hn_le_rpow]

/-- **Exercise 5.45(f)** [ODonnell2014]: every degree-`k` polynomial threshold function `f` on any
finite Boolean cube satisfies `NS_δ[f] ≤ 3 * δ ^ (1 / 2 ^ k)` for all `0 ≤ δ ≤ 1 / 2`. -/
theorem IsPTF.noiseSensitivity_le_three_mul_rpow {k : ℕ} {f : (ι → Bool) → Bool} (hf : IsPTF k f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ 3 * δ ^ (1 / (2 : ℝ) ^ k) := by
  rcases hδ.eq_or_lt with rfl | hδ
  · rw [noiseSensitivity_zero, Real.zero_rpow (by positivity), mul_zero]
  set m := ⌊δ⁻¹⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor (by rw [Nat.cast_ofNat, le_inv_comm₀ two_pos hδ]; linarith)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hns : noiseSensitivity δ f ≤ (2 * (m : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)) / (m : ℝ) :=
    noiseSensitivity_le_div_of_totalInfluence_le hδ hδ' f fun z π => by
      simpa only [Fintype.card_fin] using (hf.comp_add_comp z π).totalInfluence_le_two_mul_rpow
  have hinv_le : (m : ℝ)⁻¹ ≤ (3 / 2 : ℝ) * δ := inv_floor_le_three_div_two_mul hδ hδ'
  have hexp_pos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
  have hexp_le : 1 / (2 : ℝ) ^ k ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  have h32 : (3 / 2 : ℝ) ^ (1 / (2 : ℝ) ^ k) ≤ 3 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hexp_le
  calc noiseSensitivity δ f
      ≤ (2 * (m : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)) / (m : ℝ) := hns
    _ = 2 * ((m : ℝ)⁻¹) ^ (1 / (2 : ℝ) ^ k) := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hmpos.ne',
        show 1 - 1 / (2 : ℝ) ^ k - 1 = -(1 / (2 : ℝ) ^ k) by ring, Real.rpow_neg hmpos.le,
        Real.inv_rpow hmpos.le]
    _ ≤ 2 * ((3 / 2 : ℝ) * δ) ^ (1 / (2 : ℝ) ^ k) := by gcongr
    _ = 2 * (3 / 2 : ℝ) ^ (1 / (2 : ℝ) ^ k) * δ ^ (1 / (2 : ℝ) ^ k) := by
      rw [Real.mul_rpow (by positivity) hδ.le, mul_assoc]
    _ ≤ 2 * (3 / 2 : ℝ) * δ ^ (1 / (2 : ℝ) ^ k) := by gcongr
    _ = 3 * δ ^ (1 / (2 : ℝ) ^ k) := by ring

/-- **Degree-`k` PTFs are uniformly noise-stable** [O'Donnell, Exercise 5.45(f)][ODonnell2014]:
for every `k : ℕ`, the class `IsPTF k` is uniformly noise-stable with modulus
`ε(δ) = 3 * δ ^ (1 / 2 ^ k)`. -/
theorem isUniformlyNoiseStable_isPTF (k : ℕ) : IsUniformlyNoiseStable fun _ => IsPTF k := by
  refine ⟨fun δ => 3 * δ ^ (1 / (2 : ℝ) ^ k), ?_, fun δ hδ _ _ hf =>
    hf.noiseSensitivity_le_three_mul_rpow hδ.1.le hδ.2⟩
  have h : Filter.Tendsto (fun δ : ℝ => 3 * δ ^ (1 / (2 : ℝ) ^ k))
      (nhds 0) (nhds (3 * (0 : ℝ) ^ (1 / (2 : ℝ) ^ k))) :=
    (continuous_const.mul (Real.continuous_rpow_const (by positivity))).tendsto 0
  rw [Real.zero_rpow (by positivity), mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

end Cslib.BitString
