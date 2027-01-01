/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.PiFinset
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic -- shake: keep (used in ZMod boundary witnesses)

/-!
# Croot-Sisask `L^p` Almost-Periodicity of Convolutions in Finite Groups

This module formalizes the probabilistic Croot-Sisask almost-periodicity method
([Croot-Sisask][CrootSisask2010], Propositions 1.1 and 3.3; [Sanders][Sanders2012],
Section 4 Lemma 4.3, Propositions 4.1-4.2, and Lemma A.3; [Lovett][Lovett2015],
Lemmas 4.1-4.2) for arbitrary real functions `f : G → ℝ` on any finite (possibly non-abelian)
additive group `G`, reusing the uniform probability-normalized `L^p` norm `Cslib.lpNorm` from
`CslibFrontier.Foundations.Analysis.LpNorm`.

## Overview

1. **Convolutions and empirical convolutions:** `convProb S f x = 𝔼 s ∈ S, f (x - s)` and
   `empConv s f x = 𝔼 j : Fin k, f (x - s j)`, together with unbiasedness
   (`expect_piFinset_empConv`, via `Cslib.ForMathlib.Finset.expect_piFinset_avg_eq`),
   exact non-abelian right-translation cancellation (`empConv_sub_right`), and `L^p` contraction
   (`lpNorm_convProb_le`, via `Cslib.lpNorm_expect_le` and `Cslib.lpNorm_equiv`).
2. **General `L^(2q)` empirical-convolution sampling (Marcinkiewicz-Zygmund bound):**
   `expect_piFinset_empConv_sub_convProb_pow_le` bounds
   `𝔼 s ∈ S^k, 𝔼 y, (empConv s f y - convProb S f y) ^ (2 * q)` by
   `(8 * q / k) ^ q * 𝔼 y, |f y| ^ (2 * q)` for arbitrary `f : G → ℝ` via
   `Cslib.BitString.expect_piFinset_avg_sub_expect_pow_le` (Rademacher symmetrization and
   Khintchine's inequality in `CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments`).
3. **Local and global Croot-Sisask `L^(2q)` and `L^2` almost-periodicity:** using the exact
   non-abelian right-translation cancellation `(y - t) - (u j - t) = y - u j` and double counting
   on `(S + T)^k` (`exists_translate_filter_card_ge`), `croot_sisask_lp_almost_periodicity`
   constructs a symmetric set `0 ∈ X ⊆ T - T` of size at least
   `(1 / 2) * K ^ (-⌈64 * q / ε ^ 2⌉₊) * #T` of `(ε, L^(2q))` almost-periods of `convProb S f`.
   Specializations give global density (`croot_sisask_lp_almost_periodicity_global`) and `L^2`
   (`croot_sisask_l2_almost_periodicity`) forms.
4. **Iterated `k`-fold almost-periodicity:** combining `L^(2q)` almost-periodicity at
   `q = max 1 ⌈log K⌉₊` with `k`-fold telescoping (`IsAlmostPeriodSet.lpNorm_nsmul_sub_le`) and
   `Cslib.abs_expect_sub_le_lpNorm_mul_rpow` yields `sanders_iterated_almost_periodicity`
   ([Sanders][Sanders2012], Proposition 4.2), `sanders_prop_4_1` ([Sanders][Sanders2012],
   Proposition 4.1: `k • X ⊆ (-A) + A + S + (-S)`), and `lovett_near_invariant_set`
   ([Lovett][Lovett2015], Lemma 4.1).

## Main definitions

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.convProb`: probability-normalized right
  convolution `𝔼 s ∈ S, f (x - s)`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.empConv`: empirical convolution along a
  `k`-tuple `s : Fin k → G`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.IsAlmostPeriodSet`: named-field certificate for
  a symmetric `L^p` almost-period set `0 ∈ X ⊆ T - T`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.IsNearInvariantSet`: named-field certificate
  for a symmetric `k`-fold near-invariant set `0 ∈ X ⊆ (-T) + T`.

## Main results

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.lpNorm_convProb_le`: `L^p` contraction of
  normalized convolution for `1 ≤ p`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.expect_piFinset_empConv_sub_convProb_pow_le`:
  general `L^(2q)` empirical-convolution Marcinkiewicz-Zygmund bound.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.exists_translate_filter_card_ge`: non-abelian
  Croot-Sisask double-counting translate extraction on `(S + T)^k`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.croot_sisask_lp_almost_periodicity`: local
  Croot-Sisask `L^(2q)` almost-periodicity in any finite additive group.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.croot_sisask_lp_almost_periodicity_global`:
  global density-parameterized Croot-Sisask `L^(2q)` almost-periodicity.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.croot_sisask_l2_almost_periodicity`:
  `L^2` Croot-Sisask almost-periodicity.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_iterated_almost_periodicity`:
  explicit-constant Sanders Proposition 4.2 iterated `k`-fold almost-periodicity.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sanders_prop_4_1`: explicit-constant Sanders
  Proposition 4.1 iterated sumset containment `k • X ⊆ (-A) + A + S + (-S)`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.lovett_near_invariant_set`: explicit-constant
  Lovett Lemma 4.1 dense near-invariant set in any finite abelian group.

## References

* [E. Croot and O. Sisask, *A Probabilistic Technique for Finding Almost-Periods of
  Convolutions*, Geom. Funct. Anal. 20(6):1367-1396 (2010), arXiv:1003.2978v2][CrootSisask2010]
* [T. Sanders, *On the Bogolyubov-Ruzsa lemma*, Analysis & PDE 5(3):627-655 (2012),
  arXiv:1011.0107v2][Sanders2012]
* [S. Lovett, *An Exposition of Sanders' Quasi-Polynomial Freiman-Ruzsa Theorem*,
  Theory of Computing, Graduate Surveys 6:1-14 (2015)][Lovett2015]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* Reuses existing `CslibFrontier.Foundations.*` modules (Apache-2.0):
  `CslibFrontier.Foundations.Analysis.LpNorm` (Samuel Schlesinger and Vincent Liew),
  `CslibFrontier.Foundations.Algebra.BigOperators.PiFinset` (Anthropic, PBC, Aviv Bar Natan,
  and Samuel Schlesinger), `CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments`
  (Samuel Schlesinger), `CslibFrontier.Foundations.Data.Finset.Expect` (Samuel Schlesinger and
  Vincent Liew), `CslibFrontier.Foundations.Data.Finset.Markov` (Samuel Schlesinger), and
  `CslibFrontier.Foundations.Data.Finset.SumAveraging` (Samuel Schlesinger).
-/

public section

namespace Cslib.Combinatorics.Additive.BogolyubovRuzsa

open Finset
open scoped BigOperators Pointwise

section Convolutions

variable {G : Type*}

/-- Probability-normalized right convolution `(f * μ_S)(x) = 𝔼 s ∈ S, f (x - s)` of a real
function `f : G → ℝ` against the uniform probability measure on a finite subset `S ⊆ G`. -/
noncomputable def convProb [Sub G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  𝔼 s ∈ S, f (x - s)

/-- Defining equation for `convProb`. -/
@[scoped grind =]
theorem convProb_apply [Sub G] (S : Finset G) (f : G → ℝ) (x : G) :
    convProb S f x = 𝔼 s ∈ S, f (x - s) := by rfl

/-- Convolution against the empty set vanishes. -/
@[simp, scoped grind =]
theorem convProb_empty [Sub G] (f : G → ℝ) (x : G) : convProb (∅ : Finset G) f x = 0 := by
  simp only [convProb, expect_empty]

/-- Convolution against a singleton translates by that element. -/
@[simp, scoped grind =]
theorem convProb_singleton [Sub G] (a : G) (f : G → ℝ) (x : G) :
    convProb ({a} : Finset G) f x = f (x - a) := by
  simp only [convProb, expect_singleton]

/-- Convolution of the zero function vanishes. -/
@[simp, scoped grind =]
theorem convProb_zero [Sub G] (S : Finset G) (x : G) : convProb S 0 x = 0 := by
  simp only [convProb, Pi.zero_apply, expect_const_zero]

/-- Convolution of a constant against a nonempty set equals that constant. -/
@[simp]
theorem convProb_const [Sub G] {S : Finset G} (hS : S.Nonempty) (c : ℝ) (x : G) :
    convProb S (fun _ => c) x = c := by
  simp only [convProb, expect_const hS]

/-- Convolution commutes with negation. -/
@[simp]
theorem convProb_neg [Sub G] (S : Finset G) (f : G → ℝ) (x : G) :
    convProb S (fun y => -f y) x = -convProb S f x := by
  simp only [convProb, expect_neg_distrib]

/-- Convolution commutes with left scalar multiplication. -/
@[simp]
theorem convProb_const_mul [Sub G] (S : Finset G) (c : ℝ) (f : G → ℝ) (x : G) :
    convProb S (fun y => c * f y) x = c * convProb S f x := by
  simp only [convProb, mul_expect]

/-- Convolution distributes over pointwise addition. -/
theorem convProb_add [Sub G] (S : Finset G) (f g : G → ℝ) (x : G) :
    convProb S (fun y => f y + g y) x = convProb S f x + convProb S g x := by
  simp only [convProb, expect_add_distrib]

/-- Convolution distributes over pointwise subtraction. -/
theorem convProb_sub [Sub G] (S : Finset G) (f g : G → ℝ) (x : G) :
    convProb S (fun y => f y - g y) x = convProb S f x - convProb S g x := by
  simp only [convProb, expect_sub_distrib]

/-- Convolution of a nonnegative function is nonnegative. -/
theorem convProb_nonneg [Sub G] (S : Finset G) {f : G → ℝ} (hf : ∀ y, 0 ≤ f y) (x : G) :
    0 ≤ convProb S f x :=
  expect_nonneg fun _ _ => hf _

/-- Convolution against `-S` averages `f (x + s)` over `s ∈ S`. -/
@[scoped grind =]
theorem convProb_neg_set [AddGroup G] [DecidableEq G] (S : Finset G) (f : G → ℝ) (x : G) :
    convProb (-S) f x = 𝔼 s ∈ S, f (x + s) := by
  rw [convProb_apply, ← Finset.image_neg_eq_neg,
    Finset.expect_image (fun _ _ _ _ h => neg_injective h)]
  exact Finset.expect_congr rfl fun s _ => by rw [sub_neg_eq_add]

/-- Empirical convolution `(f * μ_s)(x) = 𝔼 j : Fin k, f (x - s j)` of `f : G → ℝ` along a
`k`-tuple `s : Fin k → G`. -/
noncomputable def empConv [Sub G] {k : ℕ} (s : Fin k → G) (f : G → ℝ) (x : G) : ℝ :=
  𝔼 j : Fin k, f (x - s j)

/-- Defining equation for `empConv`. -/
@[scoped grind =]
theorem empConv_apply [Sub G] {k : ℕ} (s : Fin k → G) (f : G → ℝ) (x : G) :
    empConv s f x = 𝔼 j : Fin k, f (x - s j) := by rfl

/-- Empirical convolution along the empty tuple vanishes. -/
@[simp, scoped grind =]
theorem empConv_zero_len [Sub G] (s : Fin 0 → G) (f : G → ℝ) (x : G) :
    empConv s f x = 0 := by
  simp only [empConv, Finset.univ_eq_empty, expect_empty]

/-- Empirical convolution of the zero function vanishes. -/
@[simp, scoped grind =]
theorem empConv_zero_fn [Sub G] {k : ℕ} (s : Fin k → G) (x : G) :
    empConv s 0 x = 0 := by
  simp only [empConv, Pi.zero_apply, expect_const_zero]

/-- Empirical convolution along a nonempty constant tuple evaluates at the single shift. -/
@[simp]
theorem empConv_const_tuple [Sub G] {k : ℕ} (hk : k ≠ 0) (a : G) (f : G → ℝ) (x : G) :
    empConv (fun _ : Fin k => a) f x = f (x - a) := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  simp only [empConv, Fintype.expect_const]

/-- Empirical convolution of a constant along a nonempty tuple equals that constant. -/
@[simp]
theorem empConv_const_fn [Sub G] {k : ℕ} (hk : k ≠ 0) (s : Fin k → G) (c : ℝ) (x : G) :
    empConv s (fun _ => c) x = c := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  simp only [empConv, Fintype.expect_const]

/-- **Exact non-abelian right-translation cancellation**: shifting both the sample tuple `s`
and evaluation point `x` on the right by `-t` leaves `empConv` unchanged in any additive group
via `(x - t) - (s j - t) = x - s j`. -/
@[simp]
theorem empConv_sub_right [AddGroup G] {k : ℕ} (s : Fin k → G) (f : G → ℝ) (t x : G) :
    empConv (fun j => s j - t) f (x - t) = empConv s f x := by
  simp only [empConv, sub_sub_sub_cancel_right]

/-- Unbiasedness of empirical convolution: averaging `empConv s f x` uniformly over `s ∈ S ^ k`
recovers `convProb S f x` for any finite set `S` and `1 ≤ k`. -/
theorem expect_piFinset_empConv [Sub G] (S : Finset G) (f : G → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (x : G) :
    𝔼 s ∈ Fintype.piFinset (fun _ : Fin k => S), empConv s f x = convProb S f x := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  simpa only [empConv_apply, convProb_apply] using
    Cslib.ForMathlib.Finset.expect_piFinset_avg_eq S (fun u => f (x - u))

/-- **Convolution contraction**: normalized convolution against any finite subset `S`
is a contraction in `Cslib.lpNorm p` for `1 ≤ p`. -/
theorem lpNorm_convProb_le [AddGroup G] [Fintype G] (S : Finset G)
    {p : ℝ} (hp : 1 ≤ p) (f : G → ℝ) :
    lpNorm p (convProb S f) ≤ lpNorm p f := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hzero : convProb (∅ : Finset G) f = fun _ => 0 := funext fun x => convProb_empty f x
    rw [hzero, lpNorm_zero_fn (zero_lt_one.trans_le hp).ne']
    exact lpNorm_nonneg p f
  calc lpNorm p (convProb S f)
      ≤ 𝔼 s ∈ S, lpNorm p (fun x => f (x - s)) := lpNorm_expect_le hp S fun s x => f (x - s)
    _ = 𝔼 _s ∈ S, lpNorm p f := Finset.expect_congr rfl fun s _ => by
          simpa only [Function.comp_def, Equiv.coe_addRight, ← sub_eq_add_neg] using
            lpNorm_equiv (Equiv.addRight (-s)) p f
    _ = lpNorm p f := Finset.expect_const hS _

end Convolutions

section EmpiricalSampling

variable {G : Type*} [AddGroup G] [Fintype G]

private theorem expect_sub_pow_two_mul_le (f : G → ℝ) {q : ℕ} (hq : 1 ≤ q) (a b : G) :
    𝔼 y : G, (f (y - a) - f (y - b)) ^ (2 * q) ≤ (4 : ℝ) ^ q * 𝔼 y : G, |f y| ^ (2 * q) := by
  have hp1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q)
  have hcast : (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have hsub (t : G) : lpNorm (2 * (q : ℝ)) (fun y => f (y - t)) = lpNorm (2 * (q : ℝ)) f := by
    simpa only [Function.comp_def, Equiv.coe_addRight, ← sub_eq_add_neg] using
      lpNorm_equiv (Equiv.addRight (-t)) (2 * (q : ℝ)) f
  have htri :
      lpNorm (2 * (q : ℝ)) (fun y => f (y - a) - f (y - b)) ≤ 2 * lpNorm (2 * (q : ℝ)) f := by
    have h := lpNorm_add_le hp1 (fun y => f (y - a)) (fun y => -f (y - b))
    rw [hsub a, lpNorm_neg, hsub b] at h
    simpa only [sub_eq_add_neg, two_mul] using h
  have hpow := pow_le_pow_left₀ (lpNorm_nonneg _ _) htri (2 * q)
  have hmom (g : G → ℝ) : lpNorm (2 * (q : ℝ)) g ^ (2 * q) = 𝔼 y : G, |g y| ^ (2 * q) := by
    simpa only [hcast, Real.rpow_natCast] using lpNorm_rpow (by positivity : (2 * (q : ℝ)) ≠ 0) g
  rw [hmom, mul_pow, hmom, pow_mul] at hpow
  simpa only [(even_two_mul q).pow_abs, show ((2 : ℝ) ^ 2) = 4 by norm_num] using hpow

/-- **General `L^(2q)` empirical-convolution Marcinkiewicz-Zygmund bound** ([Sanders][Sanders2012],
Lemma 4.3, eq. (4.1), p. 6; [Lovett][Lovett2015], eq. (4.9), p. 9): for any finite additive group
`G`, subset `S ⊆ G`, arbitrary `f : G → ℝ`, `1 ≤ k`, and `q : ℕ`,
`𝔼 s ∈ S^k, 𝔼 y, (empConv s f y - convProb S f y) ^ (2 * q) ≤`
`(8 * q / k) ^ q * 𝔼 y, |f y| ^ (2 * q)`. -/
theorem expect_piFinset_empConv_sub_convProb_pow_le (S : Finset G) (f : G → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    𝔼 s ∈ Fintype.piFinset (fun _ : Fin k => S),
        𝔼 y : G, (empConv s f y - convProb S f y) ^ (2 * q) ≤
      (8 * (q : ℝ) / (k : ℝ)) ^ q * 𝔼 y : G, |f y| ^ (2 * q) := by
  classical
  set piS := Fintype.piFinset (fun _ : Fin k => S)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hpi_empty : piS = ∅ := eq_empty_of_forall_notMem fun s hs =>
      notMem_empty _ (Fintype.mem_piFinset.mp hs ⟨0, by omega⟩)
    rw [hpi_empty, expect_empty]
    exact mul_nonneg (by positivity) (expect_nonneg fun _ _ => by positivity)
  have hpi_ne : piS.Nonempty :=
    ⟨fun _ => hS.choose, Fintype.mem_piFinset.mpr fun _ => hS.choose_spec⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [mul_zero, pow_zero, Fintype.expect_const, expect_const hpi_ne, one_mul, le_rfl]
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  calc 𝔼 s ∈ piS, 𝔼 y : G, (empConv s f y - convProb S f y) ^ (2 * q)
      = 𝔼 y : G, 𝔼 s ∈ piS, (empConv s f y - convProb S f y) ^ (2 * q) := Finset.expect_comm _ _ _
    _ ≤ 𝔼 y : G, (2 * (q : ℝ) / (k : ℝ)) ^ q *
          𝔼 s ∈ piS, 𝔼 s' ∈ piS, 𝔼 j : Fin k, (f (y - s j) - f (y - s' j)) ^ (2 * q) :=
        Finset.expect_le_expect fun y _ => by
          simpa only [empConv_apply, convProb_apply, Fintype.card_fin] using
            Cslib.BitString.expect_piFinset_avg_sub_expect_pow_le (ι := Fin k) S
              (fun u => f (y - u)) q
    _ = (2 * (q : ℝ) / (k : ℝ)) ^ q *
          𝔼 s ∈ piS, 𝔼 s' ∈ piS, 𝔼 j : Fin k, 𝔼 y : G, (f (y - s j) - f (y - s' j)) ^ (2 * q) := by
        rw [← Finset.mul_expect, Finset.expect_comm]
        congr 1
        refine Finset.expect_congr rfl fun s _ => ?_
        rw [Finset.expect_comm]
        exact Finset.expect_congr rfl fun s' _ => Finset.expect_comm _ _ _
    _ ≤ (2 * (q : ℝ) / (k : ℝ)) ^ q *
          𝔼 _s ∈ piS, 𝔼 _s' ∈ piS, 𝔼 _j : Fin k, ((4 : ℝ) ^ q * 𝔼 y : G, |f y| ^ (2 * q)) :=
        mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun s _ =>
          Finset.expect_le_expect fun s' _ => Finset.expect_le_expect fun j _ =>
            expect_sub_pow_two_mul_le f hq (s j) (s' j)) (by positivity)
    _ = (8 * (q : ℝ) / (k : ℝ)) ^ q * 𝔼 y : G, |f y| ^ (2 * q) := by
        simp only [Fintype.expect_const, expect_const hpi_ne]
        rw [← mul_assoc, ← mul_pow]
        congr 2
        ring

end EmpiricalSampling

section AlmostPeriodicityCore

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- Named-field certificate for Croot-Sisask `L^p` almost-periodicity of `convProb S f` with
respect to a translate set `T`: `X` is a symmetric subset of `T - T` containing `0`, of size
at least `ρ * #T`, such that every `x ∈ X` right-translates `convProb S f` by at most
`ε * lpNorm p f` in `L^p`. -/
structure IsAlmostPeriodSet (S T X : Finset G) (f : G → ℝ) (p ε ρ : ℝ) : Prop where
  /-- Zero belongs to `X`. -/
  zero_mem : (0 : G) ∈ X
  /-- `X` is symmetric under negation. -/
  neg_mem : ∀ ⦃x : G⦄, x ∈ X → -x ∈ X
  /-- Every almost-period lies in `T - T`. -/
  subset_sub : X ⊆ T - T
  /-- Cardinality lower bound `#X ≥ ρ * #T`. -/
  card_ge : ρ * (T.card : ℝ) ≤ (X.card : ℝ)
  /-- Every `x ∈ X` is an `(ε, L^p)` right-translate almost-period of `convProb S f`. -/
  lpNorm_sub_le : ∀ ⦃x : G⦄, x ∈ X →
    lpNorm p (fun y => convProb S f (y + x) - convProb S f y) ≤ ε * lpNorm p f

/-- An almost-period set is always nonempty (since `0 ∈ X`). -/
theorem IsAlmostPeriodSet.nonempty {S T X : Finset G} {f : G → ℝ} {p ε ρ : ℝ}
    (hX : IsAlmostPeriodSet S T X f p ε ρ) : X.Nonempty :=
  ⟨0, hX.zero_mem⟩

/-- `m`-fold sumset telescoping for `IsAlmostPeriodSet`: every `z ∈ m • X` translates
`convProb S f` by at most `m * ε * lpNorm p f` in `L^p`. -/
theorem IsAlmostPeriodSet.lpNorm_nsmul_sub_le {S T X : Finset G} {f : G → ℝ} {p ε ρ : ℝ}
    (hX : IsAlmostPeriodSet S T X f p ε ρ) (hp : 1 ≤ p) :
    ∀ {m : ℕ} {z : G}, z ∈ m • X →
      lpNorm p (fun y => convProb S f (y + z) - convProb S f y) ≤ (m : ℝ) * ε * lpNorm p f
  | 0, z, hz => by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [zero_nsmul, Finset.mem_zero] at hz
    subst hz
    simp only [add_zero, sub_self, lpNorm_zero_fn hp0, Nat.cast_zero, zero_mul, le_rfl]
  | m + 1, z, hz => by
    rw [succ_nsmul, Finset.mem_add] at hz
    rcases hz with ⟨w, hw, x, hx, rfl⟩
    have htri := Cslib.lpNorm_sub_le hp (fun y => convProb S f (y + (w + x)))
      (fun y => convProb S f (y + w)) (convProb S f)
    have hshift : lpNorm p (fun y => convProb S f (y + (w + x)) - convProb S f (y + w)) =
        lpNorm p (fun y => convProb S f (y + x) - convProb S f y) := by
      simpa only [Function.comp_def, Equiv.coe_addRight, add_assoc] using
        lpNorm_equiv (Equiv.addRight w) p (fun y => convProb S f (y + x) - convProb S f y)
    have h1 := hX.lpNorm_sub_le hx
    have h2 := hX.lpNorm_nsmul_sub_le hp hw
    rw [hshift] at htri
    cast_linarith

/-- Convolving `convProb S f` by the almost-period set `X` changes it by at most
`ε * lpNorm p f` in `L^p`. -/
theorem IsAlmostPeriodSet.lpNorm_convProb_sub_le {S T X : Finset G} {f : G → ℝ} {p ε ρ : ℝ}
    (hX : IsAlmostPeriodSet S T X f p ε ρ) (hp : 1 ≤ p) :
    lpNorm p (fun y => convProb X (convProb S f) y - convProb S f y) ≤ ε * lpNorm p f := by
  have heq : (fun y => convProb X (convProb S f) y - convProb S f y) =
      fun y => 𝔼 x ∈ X, (convProb S f (y - x) - convProb S f y) := by
    funext y
    rw [convProb_apply, Finset.expect_sub_distrib, Finset.expect_const hX.nonempty]
  rw [heq]
  refine (lpNorm_expect_le hp X _).trans ?_
  calc 𝔼 x ∈ X, lpNorm p (fun y => convProb S f (y - x) - convProb S f y)
      ≤ 𝔼 _x ∈ X, (ε * lpNorm p f) := Finset.expect_le_expect fun x hx => by
        simpa only [sub_eq_add_neg] using hX.lpNorm_sub_le (hX.neg_mem hx)
    _ = ε * lpNorm p f := Finset.expect_const hX.nonempty _

/-- `k`-fold iterated convolution `(convProb X)^[k]` approximates `convProb S f` within
`k * ε * lpNorm p f` in `L^p`. -/
theorem IsAlmostPeriodSet.lpNorm_iterate_convProb_sub_le {S T X : Finset G} {f : G → ℝ}
    {p ε ρ : ℝ} (hX : IsAlmostPeriodSet S T X f p ε ρ) (hp : 1 ≤ p) (k : ℕ) :
    lpNorm p (fun y => (convProb X)^[k] (convProb S f) y - convProb S f y) ≤
      (k : ℝ) * ε * lpNorm p f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, sub_self, lpNorm_zero_fn hp0, Nat.cast_zero,
      zero_mul, le_rfl]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have htri := Cslib.lpNorm_sub_le hp
      (convProb X ((convProb X)^[k] (convProb S f)))
      (convProb X (convProb S f)) (convProb S f)
    have h1 : lpNorm p (fun y => convProb X ((convProb X)^[k] (convProb S f)) y -
          convProb X (convProb S f) y) ≤ (k : ℝ) * ε * lpNorm p f := by
      have hsub : (fun y => convProb X ((convProb X)^[k] (convProb S f)) y -
            convProb X (convProb S f) y) =
          convProb X (fun y => (convProb X)^[k] (convProb S f) y - convProb S f y) :=
        funext fun y => (convProb_sub X _ _ y).symm
      rw [hsub]
      exact (lpNorm_convProb_le X hp _).trans ih
    have h2 := hX.lpNorm_convProb_sub_le hp
    cast_linarith

/-- Squared `L^2` form of `IsAlmostPeriodSet` at `p = 2`. -/
theorem IsAlmostPeriodSet.expect_sq_sub_le {S T X : Finset G} {f : G → ℝ} {ε ρ : ℝ}
    (hX : IsAlmostPeriodSet S T X f 2 ε ρ) {x : G} (hx : x ∈ X) :
    𝔼 y : G, (convProb S f (y + x) - convProb S f y) ^ 2 ≤ ε ^ 2 * 𝔼 y : G, f y ^ 2 := by
  have h := pow_le_pow_left₀ (lpNorm_nonneg 2 _) (hX.lpNorm_sub_le hx) 2
  rwa [lpNorm_two_sq, mul_pow, lpNorm_two_sq] at h

/-- `L^1` / mean-absolute-difference bridge from any `L^p` (`1 ≤ p`) almost-period set. -/
theorem IsAlmostPeriodSet.expect_abs_sub_le {S T X : Finset G} {f : G → ℝ} {p ε ρ : ℝ}
    (hX : IsAlmostPeriodSet S T X f p ε ρ) (hp : 1 ≤ p) {x : G} (hx : x ∈ X) :
    𝔼 y : G, |convProb S f (y + x) - convProb S f y| ≤ ε * lpNorm p f := by
  rw [← lpNorm_one]
  exact (lpNorm_le_lpNorm_of_exponent_le one_pos hp _).trans (hX.lpNorm_sub_le hx)

/-- `m`-fold `L^1` / mean-absolute-difference bridge from any `L^p` (`1 ≤ p`) almost-period set. -/
theorem IsAlmostPeriodSet.expect_abs_nsmul_sub_le {S T X : Finset G} {f : G → ℝ} {p ε ρ : ℝ}
    (hX : IsAlmostPeriodSet S T X f p ε ρ) (hp : 1 ≤ p) {m : ℕ} {z : G} (hz : z ∈ m • X) :
    𝔼 y : G, |convProb S f (y + z) - convProb S f y| ≤ (m : ℝ) * ε * lpNorm p f := by
  rw [← lpNorm_one]
  exact (lpNorm_le_lpNorm_of_exponent_le one_pos hp _).trans (hX.lpNorm_nsmul_sub_le hp hz)

omit [Fintype G] in
/-- **Croot-Sisask non-abelian double-counting translate extraction**: for nonempty `S, T ⊆ G`
and any subset `L ⊆ S ^ k`, there exists `uStar ∈ (S + T) ^ k` such that at least
`#L * #T / #(S + T) ^ k` translates `t ∈ T` satisfy `(fun j => uStar j - t) ∈ L`. -/
theorem exists_translate_filter_card_ge {k : ℕ} {S T : Finset G}
    (hS : S.Nonempty) (hT : T.Nonempty)
    {L : Finset (Fin k → G)} (hL : L ⊆ Fintype.piFinset fun _ : Fin k => S) :
    ∃ uStar ∈ Fintype.piFinset (fun _ : Fin k => S + T),
      (L.card : ℝ) * (T.card : ℝ) / ((S + T).card : ℝ) ^ k ≤
        ((T.filter fun t => (fun j => uStar j - t) ∈ L).card : ℝ) := by
  set piST := Fintype.piFinset fun _ : Fin k => S + T
  have hST_ne : (S + T).Nonempty := hS.add hT
  have hpiST_ne : piST.Nonempty :=
    ⟨fun _ => hST_ne.choose, Fintype.mem_piFinset.mpr fun _ => hST_ne.choose_spec⟩
  have hbi : piST.biUnion (fun u => (L ×ˢ T).filter fun p => (fun j => p.1 j + p.2) = u) =
      L ×ˢ T := by
    ext p
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨fun j => p.1 j + p.2,
      let ⟨hs, ht⟩ := mem_product.mp hp
      Fintype.mem_piFinset.mpr fun j =>
        Finset.add_mem_add (Fintype.mem_piFinset.mp (hL hs) j) ht, hp, rfl⟩⟩
  have hdouble : ∑ u ∈ piST, (T.filter fun t => (fun j => u j - t) ∈ L).card = L.card * T.card := by
    rw [← card_product, ← hbi, card_biUnion
      (fun _ _ _ _ hne => disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
    refine sum_congr rfl fun u _ => card_bij (fun t _ => (fun j => u j - t, t))
      (fun t ht => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ht).2, (mem_filter.mp ht).1⟩,
        funext fun j => sub_add_cancel _ _⟩)
      (fun _ _ _ _ h => congrArg Prod.snd h) (fun p hp => by
        rcases mem_filter.mp hp with ⟨hpLT, hpeq⟩
        have hfst : (fun j => u j - p.2) = p.1 :=
          funext fun j => by rw [← congrFun hpeq j, add_sub_cancel_right]
        exact ⟨p.2, mem_filter.mpr ⟨(mem_product.mp hpLT).2, hfst.symm ▸ (mem_product.mp hpLT).1⟩,
          Prod.ext hfst rfl⟩)
  have hpiST_card : (piST.card : ℝ) = ((S + T).card : ℝ) ^ k := by
    simp only [piST, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  have hST_pos : (0 : ℝ) < ((S + T).card : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr hST_ne.card_pos) k
  exact Finset.exists_le_of_card_mul_le_sum hpiST_ne <| by
    rw [← Nat.cast_sum, hdouble, Nat.cast_mul, hpiST_card, mul_div_cancel₀ _ hST_pos.ne']

private theorem ceil_sample_bound {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ ⌈64 * (q : ℝ) / ε ^ 2⌉₊ ∧
      (8 * (q : ℝ) / (⌈64 * (q : ℝ) / ε ^ 2⌉₊ : ℝ)) ^ q ≤ (1 / 2 : ℝ) * (ε / 2) ^ (2 * q) := by
  set k := ⌈64 * (q : ℝ) / ε ^ 2⌉₊
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have h8qk : 8 * (q : ℝ) / (k : ℝ) ≤ (1 / 2 : ℝ) * (ε / 2) ^ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (64 * (q : ℝ) / ε ^ 2)) (sq_nonneg ε)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')] at hmul
    linarith only [hmul]
  have hhalf : (1 / 2 : ℝ) ^ q ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq).trans_eq (pow_one _)
  refine ⟨hk, (pow_le_pow_left₀ (by positivity) h8qk q).trans ?_⟩
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right hhalf (by positivity)

omit [Fintype G] in
private theorem card_sub_ge_of_nonempty {T₀ : Finset G} (hT₀ : T₀.Nonempty) :
    T₀.card ≤ (T₀ - T₀).card := by
  obtain ⟨t₀, ht₀⟩ := hT₀
  exact (card_image_of_injective T₀ fun _ _ h => sub_left_inj.mp h).symm.trans_le <|
    card_le_card fun x hx => let ⟨t, ht, h⟩ := mem_image.mp hx; h ▸ Finset.sub_mem_sub ht ht₀

omit [Fintype G] in
private theorem one_le_of_card_add_le {S T : Finset G} (hS : S.Nonempty) (hT : T.Nonempty)
    {K : ℝ} (hK : ((S + T).card : ℝ) ≤ K * (S.card : ℝ)) : 1 ≤ K := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hle : (S.card : ℝ) ≤ ((S + T).card : ℝ) := by
    exact_mod_cast (card_image_of_injective S fun _ _ h => add_right_cancel h).symm.trans_le
      (card_le_card fun x hx => let ⟨s, hs, h⟩ := mem_image.mp hx; h ▸ Finset.add_mem_add hs ht₀)
  nlinarith only [hle, hK, Nat.cast_pos (α := ℝ).mpr hS.card_pos]

omit [DecidableEq G] in
private theorem lpNorm_sub_le_of_empConv_good {k q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ)
    {S : Finset G} {f : G → ℝ} {uStar : Fin k → G} {t₁ t₂ : G}
    (ht₁ : 𝔼 y : G,
      (empConv (fun j => uStar j - t₁) f y - convProb S f y) ^ (2 * q) ≤ δ ^ (2 * q))
    (ht₂ : 𝔼 y : G,
      (empConv (fun j => uStar j - t₂) f y - convProb S f y) ^ (2 * q) ≤ δ ^ (2 * q)) :
    lpNorm (2 * (q : ℝ)) (fun y => convProb S f (y + (t₂ - t₁)) - convProb S f y) ≤ 2 * δ := by
  have hp1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q)
  have hcast : (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have hle {g : G → ℝ} (hg : 𝔼 y : G, g y ^ (2 * q) ≤ δ ^ (2 * q)) :
      lpNorm (2 * (q : ℝ)) g ≤ δ :=
    lpNorm_le_of_expect_abs_rpow_le (by positivity) hδ (by
      simpa only [hcast, Real.rpow_natCast, (even_two_mul q).pow_abs] using hg)
  have h1 : lpNorm (2 * (q : ℝ)) (fun y => convProb S f (y - t₁) - empConv uStar f y) ≤ δ := by
    have h := lpNorm_equiv (Equiv.addRight (-t₁)) (2 * (q : ℝ))
      (fun y => empConv (fun j => uStar j - t₁) f y - convProb S f y)
    rw [← lpNorm_neg] at h
    simpa only [Function.comp_def, Equiv.coe_addRight, ← sub_eq_add_neg, empConv_sub_right,
      neg_sub] using h.trans_le (hle ht₁)
  have h2 : lpNorm (2 * (q : ℝ)) (fun y => empConv uStar f y - convProb S f (y - t₂)) ≤ δ := by
    have h := lpNorm_equiv (Equiv.addRight (-t₂)) (2 * (q : ℝ))
      (fun y => empConv (fun j => uStar j - t₂) f y - convProb S f y)
    simpa only [Function.comp_def, Equiv.coe_addRight, ← sub_eq_add_neg, empConv_sub_right] using
      h.trans_le (hle ht₂)
  have hdiff := lpNorm_equiv (Equiv.addRight t₂) (2 * (q : ℝ))
    (fun y => convProb S f (y - t₁) - convProb S f (y - t₂))
  simp only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right, add_sub_assoc] at hdiff
  linarith only [hdiff, Cslib.lpNorm_sub_le hp1
    (fun y => convProb S f (y - t₁)) (empConv uStar f) (fun y => convProb S f (y - t₂)), h1, h2]

/-- **Local Croot-Sisask `L^(2q)` almost-periodicity** ([Sanders][Sanders2012], Lemma 4.3,
pp. 5-7; [Croot-Sisask][CrootSisask2010], Proposition 3.3, pp. 12-13): over any finite (possibly
non-abelian) additive group `G`, for nonempty `S, T ⊆ G` with `#(S + T) ≤ K * #S`, any
`f : G → ℝ`, `1 ≤ q`, and `0 < ε`, there exists a symmetric set `0 ∈ X ⊆ T - T` of size at
least `(1 / 2) * K ^ (-⌈64 * q / ε ^ 2⌉₊) * #T` such that every `x ∈ X` satisfies
`lpNorm (2 * q) (fun y => convProb S f (y + x) - convProb S f y) ≤ ε * lpNorm (2 * q) f`. -/
theorem croot_sisask_lp_almost_periodicity {S T : Finset G} (hS : S.Nonempty) (hT : T.Nonempty)
    {K : ℝ} (hK : ((S + T).card : ℝ) ≤ K * (S.card : ℝ)) (f : G → ℝ)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset G,
      IsAlmostPeriodSet S T X f (2 * q) ε
        ((1 / 2 : ℝ) * K ^ (-(⌈64 * (q : ℝ) / ε ^ 2⌉₊ : ℤ))) := by
  set k := ⌈64 * (q : ℝ) / ε ^ 2⌉₊
  have hK1 : 1 ≤ K := one_le_of_card_add_le hS hT hK
  have hp1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q)
  obtain ⟨hk_ge1, hsample⟩ := ceil_sample_bound hq hε
  rcases (lpNorm_nonneg (2 * (q : ℝ)) f).eq_or_lt with hf0 | hf_pos
  · refine ⟨T - T, by simpa only [sub_self] using Finset.sub_mem_sub hT.choose_spec hT.choose_spec,
      fun _ hx => let ⟨a, ha, b, hb, h⟩ := Finset.mem_sub.mp hx
        h ▸ neg_sub a b ▸ Finset.sub_mem_sub hb ha, Subset.rfl, ?_, fun x _ => ?_⟩
    · have hpow : K ^ (-(k : ℤ)) ≤ 1 := by
        simpa only [zpow_neg, zpow_natCast] using inv_le_one_of_one_le₀ (one_le_pow₀ hK1 (n := k))
      nlinarith only [hpow, Nat.cast_le (α := ℝ).mpr (card_sub_ge_of_nonempty hT),
        Nat.cast_nonneg (α := ℝ) T.card]
    · have h0 := le_antisymm ((lpNorm_convProb_le S hp1 f).trans_eq hf0.symm) (lpNorm_nonneg _ _)
      have hsh : lpNorm (2 * (q : ℝ)) (fun y => convProb S f (y + x)) = 0 :=
        (lpNorm_equiv (Equiv.addRight x) (2 * (q : ℝ)) (convProb S f)).trans h0
      simpa only [sub_eq_add_neg, hsh, lpNorm_neg, h0, add_zero, ← hf0, mul_zero] using
        lpNorm_add_le hp1 (fun y => convProb S f (y + x)) (fun y => -convProb S f y)
  set piS := Fintype.piFinset (fun _ : Fin k => S)
  set δ := (ε / 2) * lpNorm (2 * (q : ℝ)) f
  let err : (Fin k → G) → ℝ := fun s => 𝔼 y : G, (empConv s f y - convProb S f y) ^ (2 * q)
  have havg_err : 𝔼 s ∈ piS, err s ≤ (1 / 2 : ℝ) * δ ^ (2 * q) := by
    refine (expect_piFinset_empConv_sub_convProb_pow_le S f hk_ge1 q).trans ?_
    have hmom : 𝔼 y : G, |f y| ^ (2 * q) = lpNorm (2 * (q : ℝ)) f ^ (2 * q) := by
      simpa only [show (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat],
        Real.rpow_natCast] using (lpNorm_rpow (by positivity : (2 * (q : ℝ)) ≠ 0) f).symm
    rw [hmom]
    simpa only [δ, mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_right hsample (pow_nonneg hf_pos.le (2 * q))
  set L := piS.filter fun s => err s ≤ δ ^ (2 * q)
  have hL_card : (1 / 2 : ℝ) * (S.card : ℝ) ^ k ≤ (L.card : ℝ) := by
    rw [show (S.card : ℝ) ^ k = (piS.card : ℝ) by
      simp only [piS, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]]
    exact Cslib.ForMathlib.Finset.card_filter_le_ge_half_of_expect_le (f := err)
      (fun _ _ => expect_nonneg fun _ _ => (even_two_mul q).pow_nonneg _) havg_err
  obtain ⟨uStar, _, huStar⟩ :=
    exists_translate_filter_card_ge hS hT (filter_subset (fun s => err s ≤ δ ^ (2 * q)) piS)
  set T₀ := T.filter fun t => (fun j => uStar j - t) ∈ L
  have hT₀_card : (1 / 2 : ℝ) * K ^ (-(k : ℤ)) * (T.card : ℝ) ≤ (T₀.card : ℝ) := by
    refine le_trans ?_ huStar
    rw [zpow_neg, zpow_natCast, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (hS.add hT).card_pos) k),
      mul_right_comm]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (by simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hK k)
      (by positivity)).trans ?_) (Nat.cast_nonneg _)
    rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero k (zero_lt_one.trans_le hK1).ne')]
    exact hL_card
  have hT₀_ne : T₀.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (zpow_pos (zero_lt_one.trans_le hK1) _))
      (Nat.cast_pos.mpr hT.card_pos)) hT₀_card
  refine ⟨T₀ - T₀,
    by simpa only [sub_self] using Finset.sub_mem_sub hT₀_ne.choose_spec hT₀_ne.choose_spec,
    fun _ hx => let ⟨a, ha, b, hb, h⟩ := Finset.mem_sub.mp hx
      h ▸ neg_sub a b ▸ Finset.sub_mem_sub hb ha,
    Finset.sub_subset_sub (filter_subset _ T) (filter_subset _ T),
    hT₀_card.trans (Nat.cast_le.mpr (card_sub_ge_of_nonempty hT₀_ne)), fun x hx => ?_⟩
  rcases Finset.mem_sub.mp hx with ⟨t₂, ht₂, t₁, ht₁, rfl⟩
  simpa only [δ, ← mul_assoc, mul_div_cancel₀ ε (two_ne_zero (α := ℝ))] using
    lpNorm_sub_le_of_empConv_good hq (mul_pos (half_pos hε) hf_pos).le
      (mem_filter.mp (mem_filter.mp ht₁).2).2 (mem_filter.mp (mem_filter.mp ht₂).2).2

/-- **Global Croot-Sisask `L^(2q)` almost-periodicity** ([Sanders][Sanders2012], Lemma A.3,
p. 26; [Croot-Sisask][CrootSisask2010], Corollary 1.4, p. 4; [Lovett][Lovett2015], Lemma 4.2,
p. 8): for a subset `S ⊆ G` of density at least `α > 0`, any `f : G → ℝ`, `1 ≤ q`, and `0 < ε`,
there exists a symmetric set `0 ∈ X ⊆ G` of size at least `(1 / 2) * α ^ ⌈64 * q / ε ^ 2⌉₊ * |G|`
of `(ε, L^(2q))` almost-periods of `convProb S f`. -/
theorem croot_sisask_lp_almost_periodicity_global {S : Finset G} {α : ℝ} (hα : 0 < α)
    (hS : α * (Fintype.card G : ℝ) ≤ (S.card : ℝ)) (f : G → ℝ)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset G,
      IsAlmostPeriodSet S Finset.univ X f (2 * q) ε
        ((1 / 2 : ℝ) * α ^ ⌈64 * (q : ℝ) / ε ^ 2⌉₊) := by
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hS_ne : S.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (mul_pos hα hG_pos) hS
  have hK : ((S + Finset.univ).card : ℝ) ≤ α⁻¹ * (S.card : ℝ) := by
    have hle : ((S + Finset.univ).card : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast (S + Finset.univ).card_le_univ
    have hinv : (Fintype.card G : ℝ) ≤ α⁻¹ * (S.card : ℝ) := by
      rwa [inv_mul_eq_div, le_div_iff₀' hα]
    exact hle.trans hinv
  obtain ⟨X, hX⟩ := croot_sisask_lp_almost_periodicity hS_ne Finset.univ_nonempty hK f hq hε
  refine ⟨X, hX.zero_mem, hX.neg_mem, hX.subset_sub, ?_, hX.lpNorm_sub_le⟩
  simpa only [zpow_neg, zpow_natCast, inv_pow, inv_inv] using hX.card_ge

/-- **`L^2` Croot-Sisask almost-periodicity** ([Croot-Sisask][CrootSisask2010], Proposition 1.1,
p. 3): the `q = 1` specialization of `croot_sisask_lp_almost_periodicity`. -/
theorem croot_sisask_l2_almost_periodicity {S T : Finset G} (hS : S.Nonempty) (hT : T.Nonempty)
    {K : ℝ} (hK : ((S + T).card : ℝ) ≤ K * (S.card : ℝ)) (f : G → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset G,
      IsAlmostPeriodSet S T X f 2 ε ((1 / 2 : ℝ) * K ^ (-(⌈64 / ε ^ 2⌉₊ : ℤ))) := by
  simpa only [Nat.cast_one, mul_one] using
    croot_sisask_lp_almost_periodicity hS hT hK f le_rfl hε

end AlmostPeriodicityCore

section IteratedAlmostPeriodicity

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- Named-field certificate for Sanders's iterated `k`-fold almost-periodicity
([Sanders][Sanders2012], Proposition 4.2, p. 5): a symmetric set `0 ∈ X ⊆ (-T) + T` of size at
least `ρ * #T` whose `k`-fold sumset `k • X` preserves `A + S` on `A × S` up to `ε`. -/
structure IsNearInvariantSet (A S T X : Finset G) (k : ℕ) (ε ρ : ℝ) : Prop where
  /-- Zero belongs to `X`. -/
  zero_mem : (0 : G) ∈ X
  /-- `X` is symmetric under negation. -/
  neg_mem : ∀ ⦃x : G⦄, x ∈ X → -x ∈ X
  /-- `X` lies in `(-T) + T`. -/
  subset_neg_add : X ⊆ (-T) + T
  /-- Cardinality lower bound `#X ≥ ρ * #T`. -/
  card_ge : ρ * (T.card : ℝ) ≤ (X.card : ℝ)
  /-- Every `x ∈ k • X` preserves `A + S` averaged over `A × S` up to `ε`. -/
  abs_expect_sub_one_le : ∀ ⦃x : G⦄, x ∈ k • X →
    |𝔼 a ∈ A, 𝔼 s ∈ S, (if a + x + s ∈ A + S then (1 : ℝ) else 0) - 1| ≤ ε

/-- When `ε < 1`, every `x ∈ k • X` of a near-invariant set lies in
`(-A) + A + S + (-S)` (in multiplicative notation, `A⁻¹ A S S⁻¹`). -/
theorem IsNearInvariantSet.nsmul_subset_quad {A S T X : Finset G} {k : ℕ} {ε ρ : ℝ}
    (hX : IsNearInvariantSet A S T X k ε ρ) (hε : ε < 1) :
    k • X ⊆ (-A) + A + S + (-S) := by
  intro x hx
  have hpos : 0 < 𝔼 a ∈ A, 𝔼 s ∈ S, (if a + x + s ∈ A + S then (1 : ℝ) else 0) := by
    linarith only [(abs_le.mp (hX.abs_expect_sub_one_le hx)).1, hε]
  have hA : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp only [expect_empty, lt_self_iff_false] at hpos
    · exact hA
  rw [Finset.expect_eq_sum_div_card] at hpos
  obtain ⟨a, ha, ha_pos⟩ := Finset.exists_pos_of_sum_pos
    ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hA.card_pos)).mp hpos)
  have hS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [expect_empty, lt_self_iff_false] at ha_pos
    · exact hS
  rw [Finset.expect_eq_sum_div_card] at ha_pos
  obtain ⟨s, hs, hs_pos⟩ := Finset.exists_pos_of_sum_pos
    ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hS.card_pos)).mp ha_pos)
  have hmem : a + x + s ∈ A + S := by
    by_contra hnot
    simp only [hnot, ite_false, lt_self_iff_false] at hs_pos
  rcases Finset.mem_add.mp hmem with ⟨a', ha', s', hs', heq⟩
  have hx_eq : x = (-a + a') + s' + -s := by
    have h1 := congrArg (fun z => -a + z + -s) heq.symm
    simpa only [add_assoc, neg_add_cancel_left, add_neg_cancel, add_zero] using h1
  rw [hx_eq]
  exact Finset.add_mem_add
    (Finset.add_mem_add (Finset.add_mem_add (Finset.neg_mem_neg ha) ha') hs')
    (Finset.neg_mem_neg hs)

private theorem expect_ind_add_eq_one {A S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) :
    𝔼 a ∈ A, 𝔼 s ∈ S, (if a + s ∈ A + S then (1 : ℝ) else 0) = 1 :=
  (Finset.expect_congr rfl fun _ ha =>
    (Finset.expect_congr rfl fun _ hs => by
      simp only [Finset.add_mem_add ha hs, ite_true]).trans (Finset.expect_const hS _)).trans
    (Finset.expect_const hA _)

private theorem rpow_inv_two_mul_le_two {K : ℝ} (hK : 1 ≤ K) :
    K ^ (1 / (2 * ((max 1 ⌈Real.log K⌉₊ : ℕ) : ℝ))) ≤ 2 := by
  set q := max 1 ⌈Real.log K⌉₊
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hdiv : Real.log K * (1 / (2 * (q : ℝ))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [(Nat.le_ceil (Real.log K)).trans (Nat.cast_le.mpr (le_max_right 1 _))]
  have hsq : Real.exp (1 / 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith only [Real.exp_one_lt_d9]
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hK)]
  exact (Real.exp_le_exp.mpr hdiv).trans (by nlinarith [Real.exp_pos (1 / 2)])

private theorem sanders_iterated_zero {A S T : Finset G} (hA : A.Nonempty) (hS : S.Nonempty)
    (hT : T.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    IsNearInvariantSet A S T ((-T) + T) 0 ε (1 / 2 : ℝ) := by
  refine ⟨by simpa only [neg_add_cancel] using
      Finset.add_mem_add (Finset.neg_mem_neg hT.choose_spec) hT.choose_spec,
    fun _ hx => let ⟨u, hu, t₂, ht₂, h⟩ := Finset.mem_add.mp hx
      h ▸ neg_add_rev u t₂ ▸ Finset.add_mem_add (Finset.neg_mem_neg ht₂) (Finset.mem_neg'.mp hu),
    Subset.rfl, ?_, fun x hx => ?_⟩
  · have hcard : (T.card : ℝ) ≤ (((-T) + T).card : ℝ) := by
      simpa only [sub_eq_add_neg, neg_neg, Finset.card_neg] using
        Nat.cast_le (α := ℝ).mpr (card_sub_ge_of_nonempty hT.neg)
    linarith only [hcard, Nat.cast_nonneg (α := ℝ) T.card]
  · rw [zero_nsmul, Finset.mem_zero] at hx
    simpa only [hx, add_zero, expect_ind_add_eq_one hA hS, sub_self, abs_zero] using hε.le

/-- **Sanders's iterated `k`-fold almost-periodicity** ([Sanders][Sanders2012], Proposition 4.2,
pp. 5, 7): over any finite (possibly non-abelian) additive group `G`, given nonempty `A, S, T ⊆ G`
with `#(A + S) ≤ K * #A` and `#(T + S) ≤ L * #S`, any `k : ℕ`, and `0 < ε`, there exists a
symmetric set `0 ∈ X ⊆ (-T) + T` of size at least
`(1 / 2) * L ^ (-⌈256 * max 1 ⌈log K⌉₊ * k ^ 2 / ε ^ 2⌉₊) * #T` such that every `x ∈ k • X`
satisfies `|𝔼 a ∈ A, 𝔼 s ∈ S, ind (A + S) (a + x + s) - 1| ≤ ε`. -/
theorem sanders_iterated_almost_periodicity [Finite G] {A S T : Finset G}
    (hA : A.Nonempty) (hS : S.Nonempty) (hT : T.Nonempty)
    {K L : ℝ} (hK : ((A + S).card : ℝ) ≤ K * (A.card : ℝ))
    (hL : ((T + S).card : ℝ) ≤ L * (S.card : ℝ)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset G,
      IsNearInvariantSet A S T X k ε
        ((1 / 2 : ℝ) *
          L ^ (-(⌈256 * ((max 1 ⌈Real.log K⌉₊ : ℕ) : ℝ) * (k : ℝ) ^ 2 / ε ^ 2⌉₊ : ℤ))) := by
  let : Fintype G := Fintype.ofFinite G
  set q := max 1 ⌈Real.log K⌉₊
  have hq_ge1 : 1 ≤ q := le_max_left _ _
  have hK1 : 1 ≤ K := one_le_of_card_add_le hA hS hK
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨(-T) + T, ?_⟩
    simpa only [zero_pow two_ne_zero, mul_zero, zero_div, Nat.ceil_zero, CharP.cast_eq_zero,
      neg_zero, zpow_zero, mul_one] using sanders_iterated_zero hA hS hT hε
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set δ := ε / (2 * (k : ℝ))
  have hL' : (((-S) + (-T)).card : ℝ) ≤ L * ((-S).card : ℝ) := by
    have hneg_add : (-S) + (-T) = -(T + S) := by
      ext x
      simp only [Finset.mem_add, Finset.mem_neg']
      exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨-b, hb, -a, ha, by rw [← neg_add_rev, h]⟩,
        fun ⟨t, ht, s, hs, h⟩ => ⟨-s, by simpa only [neg_neg] using hs, -t,
          by simpa only [neg_neg] using ht, by rw [← neg_add_rev, h, neg_neg]⟩⟩
    simpa only [hneg_add, Finset.card_neg] using hL
  set f : G → ℝ := (↑(A + S) : Set G).indicator 1
  have hf_eq (y : G) : f y = if y ∈ A + S then (1 : ℝ) else 0 := by
    simp only [f, Set.indicator_apply, Pi.one_apply, mem_coe]
  obtain ⟨X, hX⟩ := croot_sisask_lp_almost_periodicity hS.neg hT.neg hL' f hq_ge1
    (ε := δ) (div_pos hε (mul_pos two_pos hk_pos))
  have hceil_eq : ⌈64 * (q : ℝ) / δ ^ 2⌉₊ = ⌈256 * (q : ℝ) * (k : ℝ) ^ 2 / ε ^ 2⌉₊ := by
    congr 1
    dsimp only [δ]
    field_simp [hε.ne', hk_pos.ne']
    ring
  refine ⟨X, hX.zero_mem, hX.neg_mem, hX.subset_sub.trans_eq (by rw [sub_eq_add_neg, neg_neg]),
    by simpa only [Finset.card_neg, hceil_eq] using hX.card_ge, fun x hx => ?_⟩
  have hp1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q)
  have hcancel :
      ((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (1 / (2 * (q : ℝ))) * lpNorm (2 * (q : ℝ)) f ≤ 2 := by
    have hf_avg : 𝔼 y : G, f y = ((A + S).card : ℝ) / (Fintype.card G : ℝ) := by
      have hboole := Fintype.expect_boole_mem (𝕜 := ℝ) (A + S)
      rw [nnratCast_dens] at hboole
      simpa only [hf_eq] using hboole
    rw [lpNorm_indicator_one (zero_lt_one.trans_le hp1).ne', hf_avg, ← one_div,
      ← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀' (Nat.cast_pos.mpr Fintype.card_pos).ne']
    exact (Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ (Nat.cast_pos.mpr hA.card_pos)).mpr hK) (by positivity)).trans
      (rpow_inv_two_mul_le_two hK1)
  have hhold := (abs_expect_sub_le_lpNorm_mul_rpow hA (fun y => convProb (-S) f (y + x))
    (convProb (-S) f) hp1).trans
    (mul_le_mul_of_nonneg_left (hX.lpNorm_nsmul_sub_le hp1 hx) (by positivity))
  simp only [convProb_neg_set, hf_eq, expect_ind_add_eq_one hA hS] at hhold
  have hmul : (k : ℝ) * δ *
      (((Fintype.card G : ℝ) / (A.card : ℝ)) ^ (1 / (2 * (q : ℝ))) * lpNorm (2 * (q : ℝ)) f) ≤
      (k : ℝ) * δ * 2 :=
    mul_le_mul_of_nonneg_left hcancel (mul_nonneg hk_pos.le (by positivity))
  refine (hhold.trans_eq (by ring)).trans (hmul.trans_eq ?_)
  dsimp only [δ]
  field_simp [hk_pos.ne']

/-- **Sanders's Proposition 4.1** ([Sanders][Sanders2012], Proposition 4.1, pp. 5, 7): over any
finite (possibly non-abelian) additive group `G`, if nonempty `A, S ⊆ G` satisfy
`#(A + S) ≤ K * #A` and `#(A + S) ≤ K * #S`, then for every `k : ℕ`, `(-A) + A + S + (-S)`
contains `k • X` for a symmetric set `0 ∈ X ⊆ (-A) + A` with
`#X ≥ (1 / 2) * K ^ (-(1024 * max 1 ⌈log K⌉₊ * k ^ 2 + 1)) * #(A + S)`. -/
theorem sanders_prop_4_1 [Finite G] {A S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) {K : ℝ}
    (hKA : ((A + S).card : ℝ) ≤ K * (A.card : ℝ))
    (hKS : ((A + S).card : ℝ) ≤ K * (S.card : ℝ)) (k : ℕ) :
    ∃ X : Finset G,
      (0 : G) ∈ X ∧ (∀ ⦃x : G⦄, x ∈ X → -x ∈ X) ∧ X ⊆ (-A) + A ∧
      k • X ⊆ (-A) + A + S + (-S) ∧
      (1 / 2 : ℝ) * K ^ (-((1024 * max 1 ⌈Real.log K⌉₊ * k ^ 2 + 1 : ℕ) : ℤ)) *
        ((A + S).card : ℝ) ≤ (X.card : ℝ) := by
  have hK1 : 1 ≤ K := one_le_of_card_add_le hA hS hKA
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  obtain ⟨X, hX⟩ := sanders_iterated_almost_periodicity hA hS hA hKA hKS k
    (ε := 1 / 2) (by norm_num)
  refine ⟨X, hX.zero_mem, hX.neg_mem, hX.subset_neg_add,
    hX.nsmul_subset_quad (by norm_num), ?_⟩
  set m := 1024 * max 1 ⌈Real.log K⌉₊ * k ^ 2
  have hceil :
      ⌈256 * ((max 1 ⌈Real.log K⌉₊ : ℕ) : ℝ) * (k : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2⌉₊ = m := by
    have heq : 256 * ((max 1 ⌈Real.log K⌉₊ : ℕ) : ℝ) * (k : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2 =
        (m : ℝ) := by
      dsimp only [m]
      push_cast
      ring
    rw [heq, Nat.ceil_natCast]
  have hcard := hX.card_ge
  rw [hceil] at hcard
  have hA_ge : K⁻¹ * ((A + S).card : ℝ) ≤ (A.card : ℝ) := by
    rw [inv_mul_eq_div, div_le_iff₀' hK_pos]
    exact hKA
  calc (1 / 2 : ℝ) * K ^ (-((m + 1 : ℕ) : ℤ)) * ((A + S).card : ℝ)
      = (1 / 2 : ℝ) * K ^ (-(m : ℤ)) * (K⁻¹ * ((A + S).card : ℝ)) := by
        simp only [zpow_neg, zpow_natCast, pow_succ, mul_inv]
        ring
    _ ≤ (1 / 2 : ℝ) * K ^ (-(m : ℤ)) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_left hA_ge (by positivity)
    _ ≤ (X.card : ℝ) := hcard

/-- **Lovett's near-invariant set lemma** ([Lovett][Lovett2015], Lemma 4.1, pp. 7-9): over any
finite abelian group `H`, if `A ⊆ H` has density at least `α > 0`, then for any `t : ℕ` and
`0 < η`, there exists a symmetric set `0 ∈ X ⊆ H` of size at least
`(1 / 2) * α ^ ⌈256 * max 1 ⌈log α⁻¹⌉₊ * t ^ 2 / η ^ 2⌉₊ * |H|` such that for every `x ∈ t • X`,
`1 - η ≤ 𝔼 a₁ ∈ A, 𝔼 a₂ ∈ A, if a₁ + a₂ + x ∈ A + A then 1 else 0`. -/
theorem lovett_near_invariant_set {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {A : Finset H} {α : ℝ} (hα : 0 < α) (hA : α * (Fintype.card H : ℝ) ≤ (A.card : ℝ))
    (t : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ X : Finset H,
      (0 : H) ∈ X ∧ (∀ ⦃x : H⦄, x ∈ X → -x ∈ X) ∧
      (1 / 2 : ℝ) * α ^ ⌈256 * ((max 1 ⌈Real.log α⁻¹⌉₊ : ℕ) : ℝ) * (t : ℝ) ^ 2 / η ^ 2⌉₊ *
        (Fintype.card H : ℝ) ≤ (X.card : ℝ) ∧
      ∀ ⦃x : H⦄, x ∈ t • X →
        1 - η ≤ 𝔼 a₁ ∈ A, 𝔼 a₂ ∈ A, (if a₁ + a₂ + x ∈ A + A then (1 : ℝ) else 0) := by
  have hH_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hA_ne : A.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (mul_pos hα hH_pos) hA
  have hle_inv (U : Finset H) : (U.card : ℝ) ≤ α⁻¹ * (A.card : ℝ) := by
    have hU : (U.card : ℝ) ≤ (Fintype.card H : ℝ) := by exact_mod_cast U.card_le_univ
    have hinv : (Fintype.card H : ℝ) ≤ α⁻¹ * (A.card : ℝ) := by
      rwa [inv_mul_eq_div, le_div_iff₀' hα]
    exact hU.trans hinv
  obtain ⟨X, hX⟩ := sanders_iterated_almost_periodicity hA_ne hA_ne Finset.univ_nonempty
    (hle_inv (A + A)) (hle_inv (Finset.univ + A)) t hη
  refine ⟨X, hX.zero_mem, hX.neg_mem, ?_, fun x hx => ?_⟩
  · simpa only [zpow_neg, zpow_natCast, inv_pow, inv_inv, card_univ] using hX.card_ge
  · have hbound := (abs_le.mp (hX.abs_expect_sub_one_le hx)).1
    have hcomm : 𝔼 a₁ ∈ A, 𝔼 a₂ ∈ A, (if a₁ + x + a₂ ∈ A + A then (1 : ℝ) else 0) =
        𝔼 a₁ ∈ A, 𝔼 a₂ ∈ A, (if a₁ + a₂ + x ∈ A + A then (1 : ℝ) else 0) :=
      Finset.expect_congr rfl fun a₁ _ => Finset.expect_congr rfl fun a₂ _ => by
        rw [add_right_comm]
    linarith only [hbound, hcomm]

end IteratedAlmostPeriodicity

section BoundaryWitnesses

/-! ### Inline Non-Vacuity and Boundary Witnesses -/

-- Trivial group (`ZMod 1`) and `f = 0` boundary witness for local Croot-Sisask.
private example :
    ∃ X : Finset (ZMod 1),
      IsAlmostPeriodSet {0} {0} X (fun _ => 0) (2 * (1 : ℕ)) (1 : ℝ)
        ((1 / 2 : ℝ) * (1 : ℝ) ^ (-(⌈64 * ((1 : ℕ) : ℝ) / (1 : ℝ) ^ 2⌉₊ : ℤ))) :=
  croot_sisask_lp_almost_periodicity (by simp) (by simp) (by simp) (fun _ => 0) le_rfl one_pos

-- Concrete nontrivial (`ZMod 2`, `α = 1 / 2`, `t = 1`, `η = 1 / 2`) non-vacuity witness for
-- `lovett_near_invariant_set`.
private example :
    ∃ X : Finset (ZMod 2),
      (0 : ZMod 2) ∈ X ∧ (∀ ⦃x : ZMod 2⦄, x ∈ X → -x ∈ X) ∧
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^
        ⌈256 * ((max 1 ⌈Real.log (1 / 2 : ℝ)⁻¹⌉₊ : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 /
          (1 / 2 : ℝ) ^ 2⌉₊ *
        (Fintype.card (ZMod 2) : ℝ) ≤ (X.card : ℝ) ∧
      ∀ ⦃x : ZMod 2⦄, x ∈ (1 : ℕ) • X →
        1 - (1 / 2 : ℝ) ≤
          𝔼 a₁ ∈ ({0} : Finset (ZMod 2)), 𝔼 a₂ ∈ ({0} : Finset (ZMod 2)),
            (if a₁ + a₂ + x ∈ ({0} : Finset (ZMod 2)) + {0} then (1 : ℝ) else 0) :=
  lovett_near_invariant_set (A := ({0} : Finset (ZMod 2))) (α := 1 / 2) (by norm_num)
    (by norm_num [ZMod.card]) 1 (η := 1 / 2) (by norm_num)

-- Concrete `k = 0` boundary witness for `sanders_prop_4_1`.
private example :
    ∃ X : Finset (ZMod 2),
      (0 : ZMod 2) ∈ X ∧ (∀ ⦃x : ZMod 2⦄, x ∈ X → -x ∈ X) ∧
      X ⊆ (-({0} : Finset (ZMod 2))) + {0} ∧
      (0 : ℕ) • X ⊆ (-({0} : Finset (ZMod 2))) + {0} + {0} + -({0} : Finset (ZMod 2)) ∧
      (1 / 2 : ℝ) * (1 : ℝ) ^ (-((1024 * max 1 ⌈Real.log (1 : ℝ)⌉₊ * 0 ^ 2 + 1 : ℕ) : ℤ)) *
        ((({0} : Finset (ZMod 2)) + {0}).card : ℝ) ≤ (X.card : ℝ) :=
  sanders_prop_4_1 (A := ({0} : Finset (ZMod 2))) (S := {0}) (K := 1) (by simp) (by simp)
    (by simp) (by simp) 0

end BoundaryWitnesses

end Cslib.Combinatorics.Additive.BogolyubovRuzsa
