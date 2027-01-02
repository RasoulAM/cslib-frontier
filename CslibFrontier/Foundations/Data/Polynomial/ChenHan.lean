/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.Polynomial.FiniteDifference
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chen-Han Lowest-Digit-Removal Polynomials and Degree Optimality

Formalizes integer lowest-digit-retention and lowest-digit-removal polynomials modulo prime powers
`p ^ e` attaining the degree upper bound `(e - 1) * (p - 1) + 1` of [ChenHan2018], Section 3.2,
Lemma 3 (EUROCRYPT 2018, LNCS 10820, pp. 315-337; Cryptology ePrint Archive, Report 2018/067),
together with library-original proofs of the `p`-adic forward-difference law, explicit
falling-factorial Newton construction, exact degree minimality, and comparison against
[BeigelTarui1994]:

1. **`p`-adic forward-difference law (library-original)** (`fwdDiff_mod_modEq_neg_pow`,
   `pow_dvd_fwdDiff_mod`, `pow_multiplicity_factorial_dvd_fwdDiff_mod`): for a prime `p` and
   `f(n) := ((n % p : ℕ) : ℤ)`, the `(r * (p - 1) + 1)`-th unit forward difference satisfies
   `Δ^[r * (p - 1) + 1] f x ≡ (-p) ^ r [ZMOD p ^ (r + 1)]`, every higher difference is divisible by
   `p ^ (r + 1)`, and Legendre's inequality `(p - 1) * v_p(k!) < k` ensures `p ^ v_p(k!)` divides
   `Δ^[k] f 0` for all `k`.
2. **Explicit falling-factorial Newton polynomials realizing the [ChenHan2018] degree bound**
   (`chenHanLiftPoly`, `chenHanRemovePoly`): whereas [ChenHan2018], Section 3.2, Lemma 3 proves
   existence of a lowest-digit-removal polynomial of degree at most `(e - 1) * (p - 1) + 1` via a
   Taylor generating-function argument (using centered residues `|x mod p| ≤ (p - 1) / 2` for odd
   `p`), this module gives a library-original explicit construction over canonical nonnegative
   residues `x % p` by truncating the discrete Gregory-Newton expansion at degree
   `(e - 1) * (p - 1) + 1` with Bézout inverses modulo `p ^ e` for the prime-to-`p` part of `k!`,
   proving congruence modulo `p ^ e` (`eval_chenHanLiftPoly_modEq`,
   `eval_chenHanRemovePoly_modEq`), ring-homomorphism evaluation into `ZMod (p ^ e)`
   (`map_eval₂_chenHanLiftPoly`), and the degree upper bound `natDegree_chenHanLiftPoly_le`.
3. **Exact degree optimality and Beigel-Tarui comparison (library-original)**
   (`le_natDegree_of_eval_modEq_mod`, `natDegree_chenHanLiftPoly_eq`,
   `natDegree_chenHanLiftPoly_lt_beigelTarui`): any integer polynomial lifting `x % p` modulo
   `p ^ e` has degree at least `(e - 1) * (p - 1) + 1`, so `chenHanLiftPoly p e` attains the minimum
   possible degree and strictly improves on the [BeigelTarui1994]-based degree bound
   `(2 * e - 1) * (p - 1)` used in `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean`
   for all `e ≥ 2`. Neither a degree lower bound nor a Beigel-Tarui comparison appears in
   [ChenHan2018] (which compares against S. Halevi and V. Shoup, *Bootstrapping for HElib*,
   EUROCRYPT 2015, LNCS 9056, pp. 641-670; Cryptology ePrint Archive, Report 2014/873, Section 5.3,
   Corollary 5.5).

## Scope

All results are pure number-theoretic and polynomial identities over `ℤ` and `ZMod (p ^ e)`. Only
the existence of lowest-digit-removal/retention polynomials of degree at most
`(e - 1) * (p - 1) + 1` is attributed to [ChenHan2018], Section 3.2, Lemma 3 (stated there with
centered residues `|x mod p| ≤ (p - 1) / 2` for odd `p`); the `p`-adic forward-difference law,
explicit falling-factorial Newton construction over canonical `x % p`, degree optimality lower
bound, exact degree equality, and Beigel-Tarui comparison are library-original. The lower-bound
theorem holds for arbitrary `P : Polynomial ℤ` satisfying
`∀ x : ℤ, P.eval x ≡ x % p [ZMOD (p : ℤ) ^ e]` and does not claim uniqueness of coefficients
modulo `p ^ e`.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.ForMathlib.Polynomial.chenHanLiftPoly`: library-original explicit lowest-digit-retention
  polynomial modulo `p ^ e` in falling-factorial Newton form realizing the [ChenHan2018] Section
  3.2, Lemma 3 degree bound `(e - 1) * (p - 1) + 1`.
* `Cslib.ForMathlib.Polynomial.chenHanRemovePoly`: `X - chenHanLiftPoly p e`, clearing the
  least-significant base-`p` digit modulo `p ^ e`.

## Main results

* `Cslib.ForMathlib.Polynomial.fwdDiff_mod_modEq_neg_pow`: library-original `p`-adic forward
  difference law
  `(_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] (fun n => ((n % p : ℕ) : ℤ)) x ≡ (-p) ^ r`
  modulo `p ^ (r + 1)`.
* `Cslib.ForMathlib.Polynomial.pow_dvd_fwdDiff_mod`: library-original divisibility by `p ^ r` for
  all orders `k ≥ (r - 1) * (p - 1) + 2`.
* `Cslib.ForMathlib.Polynomial.pow_multiplicity_factorial_dvd_fwdDiff_mod`: library-original
  Legendre bridge `((p : ℤ) ^ multiplicity p k.factorial) ∣ Δ^[k] (fun n => ((n % p : ℕ) : ℤ)) 0`.
* `Cslib.ForMathlib.Polynomial.natDegree_chenHanLiftPoly_le`: degree upper bound
  `(chenHanLiftPoly p e).natDegree ≤ (e - 1) * (p - 1) + 1` matching [ChenHan2018], Section 3.2,
  Lemma 3.
* `Cslib.ForMathlib.Polynomial.eval_chenHanLiftPoly_modEq`:
  `(chenHanLiftPoly p e).eval x ≡ x % p [ZMOD (p : ℤ) ^ e]`.
* `Cslib.ForMathlib.Polynomial.eval_chenHanRemovePoly_modEq`:
  `(chenHanRemovePoly p e).eval x ≡ x - x % p [ZMOD (p : ℤ) ^ e]`.
* `Cslib.ForMathlib.Polynomial.map_eval₂_eq_mod_of_eval_modEq`: generic evaluation into
  `ZMod (p ^ e)` for any integer polynomial satisfying `P.eval x ≡ x % p [ZMOD (p : ℤ) ^ e]`.
* `Cslib.ForMathlib.Polynomial.map_eval₂_chenHanLiftPoly`: evaluation into `ZMod (p ^ e)` via any
  ring homomorphism `φ : R →+* ZMod (p ^ e)`.
* `Cslib.ForMathlib.Polynomial.le_natDegree_of_eval_modEq_mod`: library-original degree optimality
  lower bound `(e - 1) * (p - 1) + 1 ≤ P.natDegree`.
* `Cslib.ForMathlib.Polynomial.natDegree_chenHanLiftPoly_eq`: library-original exact degree equality
  `(chenHanLiftPoly p e).natDegree = (e - 1) * (p - 1) + 1`.
* `Cslib.ForMathlib.Polynomial.natDegree_chenHanLiftPoly_lt_beigelTarui`: library-original strict
  comparison `(chenHanLiftPoly p e).natDegree < (2 * e - 1) * (p - 1)` for `2 ≤ e` against the
  [BeigelTarui1994]-based degree bound.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315-337, Springer, 2018; Cryptology
  ePrint Archive, Report 2018/067, Section 3.2, Lemma 3: existence of lowest-digit-removal
  polynomials of degree at most `(e - 1) * (p - 1) + 1` via generating functions (comparing against
  S. Halevi and V. Shoup, *Bootstrapping for HElib*, EUROCRYPT 2015, LNCS 9056, pp. 641-670,
  Cryptology ePrint Archive, Report 2014/873, Section 5.3, Corollary 5.5; no degree lower bound,
  direct forward-difference proof, or Beigel-Tarui comparison).
* [R. Beigel and J. Tarui, *On ACC*][BeigelTarui1994], Computational Complexity 4(4), pp. 350-366,
  1994: background for the modulus-amplification degree bound `(2 * e - 1) * (p - 1)` compared in
  `natDegree_chenHanLiftPoly_lt_beigelTarui` (not cited in [ChenHan2018]).
-/

public section

namespace Cslib.ForMathlib.Polynomial

open Finset _root_.Polynomial

/-! ### `p`-adic Forward Differences of `n ↦ (n % p : ℤ)` -/

private lemma fwdDiff_iter_dvd {g : ℕ → ℤ} {c : ℤ} :
    ∀ m : ℕ, (∀ y : ℕ, c ∣ g y) → ∀ x : ℕ, c ∣ (_root_.fwdDiff (1 : ℕ))^[m] g x
  | 0, h, x => h x
  | m + 1, h, x => by
    rw [Function.iterate_succ_apply]
    exact fwdDiff_iter_dvd m (fun y => dvd_sub (h (y + 1)) (h y)) x

private lemma fwdDiff_iter_add_apply (f : ℕ → ℤ) (a b x : ℕ) :
    (_root_.fwdDiff (1 : ℕ))^[a + b] f x =
      (_root_.fwdDiff (1 : ℕ))^[b] ((_root_.fwdDiff (1 : ℕ))^[a] f) x := by
  rw [add_comm, Function.iterate_add_apply]

private lemma fwdDiff_mod_periodic_sum {p : ℕ} (hp : p.Prime) (k x : ℕ) :
    (_root_.fwdDiff (1 : ℕ))^[k + p] (fun n : ℕ => ((n % p : ℕ) : ℤ)) x =
      -∑ j ∈ Ico 1 p, (p.choose j : ℤ) *
        (_root_.fwdDiff (1 : ℕ))^[k + j] (fun n : ℕ => ((n % p : ℕ) : ℤ)) x := by
  let g : ℕ → ℤ := (_root_.fwdDiff (1 : ℕ))^[k] (fun n : ℕ => ((n % p : ℕ) : ℤ))
  have hper : ∀ y : ℕ, g (y + p) = g y := by
    intro y
    rw [show g (y + p) = (_root_.fwdDiff (1 : ℕ))^[k]
        (fun n : ℕ => (((n + p) % p : ℕ) : ℤ)) y by
      have h := fwdDiff_iter_comp_add (1 : ℕ) (fun n : ℕ => ((n % p : ℕ) : ℤ)) p k y
      exact h.symm]
    simp only [Nat.add_mod_right, g]
  have hgn := shift_eq_sum_fwdDiff_iter (1 : ℕ) g p x
  simp only [nsmul_one, Nat.cast_id] at hgn
  change g (x + p) = _ at hgn
  rw [hper x, sum_range_succ, Nat.choose_self, one_smul] at hgn
  have hpos : 0 < p := hp.pos
  have hsplit : ∑ j ∈ range p, p.choose j • (_root_.fwdDiff (1 : ℕ))^[j] g x =
      g x + ∑ j ∈ Ico 1 p, (p.choose j : ℤ) * (_root_.fwdDiff (1 : ℕ))^[j] g x := by
    rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hpos]
    simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero, id_eq, zero_add,
      nsmul_eq_mul]
  rw [hsplit] at hgn
  have hres : (_root_.fwdDiff (1 : ℕ))^[p] g x =
      -∑ j ∈ Ico 1 p, (p.choose j : ℤ) * (_root_.fwdDiff (1 : ℕ))^[j] g x := by linarith
  simpa only [g, ← fwdDiff_iter_add_apply] using hres

/-- For any prime `p`, `r : ℕ`, and `x : ℕ`, the `(r * (p - 1) + 1)`-th unit forward difference
of `n ↦ ((n % p : ℕ) : ℤ)` at `x` is congruent to `(-p) ^ r` modulo `p ^ (r + 1)`. -/
theorem fwdDiff_mod_modEq_neg_pow {p : ℕ} (hp : p.Prime) :
    ∀ (r x : ℕ),
      (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] (fun n : ℕ => ((n % p : ℕ) : ℤ)) x ≡
        (-(p : ℤ)) ^ r [ZMOD (p : ℤ) ^ (r + 1)]
  | 0, x => by
    simp only [zero_mul, zero_add, Function.iterate_one, fwdDiff, pow_zero, pow_one]
    have h1 : (((x + 1) % p : ℕ) : ℤ) ≡ (x + 1 : ℤ) [ZMOD (p : ℤ)] := by
      have h := Int.mod_modEq (x + 1 : ℤ) (p : ℤ)
      rw [← Nat.cast_add_one, ← Int.natCast_emod] at h
      simpa only [Nat.cast_add_one] using h
    have h2 : ((x % p : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)] := by
      have h := Int.mod_modEq (x : ℤ) (p : ℤ)
      rwa [← Int.natCast_emod] at h
    simpa only [add_sub_cancel_left] using h1.sub h2
  | r + 1, x => by
    let f : ℕ → ℤ := fun n => ((n % p : ℕ) : ℤ)
    have ih : ∀ y : ℕ, (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] f y ≡
        (-(p : ℤ)) ^ r [ZMOD (p : ℤ) ^ (r + 1)] := fwdDiff_mod_modEq_neg_pow hp r
    have hstep_dvd : ∀ y : ℕ,
        (p : ℤ) ^ (r + 1) ∣ (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 2] f y := by
      intro y
      rw [show r * (p - 1) + 2 = (r * (p - 1) + 1) + 1 by omega, Function.iterate_succ_apply']
      change (p : ℤ) ^ (r + 1) ∣
        (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] f (y + 1) -
          (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] f y
      exact Int.modEq_zero_iff_dvd.mp (by simpa only [sub_self] using (ih (y + 1)).sub (ih y))
    have hk_eq : (r + 1) * (p - 1) + 1 = r * (p - 1) + p := by
      have hp1 : 1 ≤ p := hp.one_le
      rw [Nat.succ_mul]
      omega
    rw [hk_eq, fwdDiff_mod_periodic_sum hp (r * (p - 1)) x,
      sum_eq_sum_Ico_succ_bot hp.one_lt, Nat.choose_one_right, neg_add]
    have htail : (p : ℤ) ^ (r + 2) ∣
        ∑ j ∈ Ico 2 p, (p.choose j : ℤ) * (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + j] f x := by
      refine dvd_sum fun j hj => ?_
      have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
      have hjp : j < p := (mem_Ico.mp hj).2
      have hch : (p : ℤ) ∣ (p.choose j : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hjp)
      have hdiff : (p : ℤ) ^ (r + 1) ∣ (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + j] f x := by
        rw [show r * (p - 1) + j = (r * (p - 1) + 2) + (j - 2) by omega, fwdDiff_iter_add_apply]
        exact fwdDiff_iter_dvd (j - 2) hstep_dvd x
      rw [show (p : ℤ) ^ (r + 2) = (p : ℤ) * (p : ℤ) ^ (r + 1) by ring]
      exact mul_dvd_mul hch hdiff
    have hmain : -((p : ℤ) * (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] f x) ≡
        (-(p : ℤ)) ^ (r + 1) [ZMOD (p : ℤ) ^ (r + 2)] := by
      have hmul : (-(p : ℤ)) * (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] f x ≡
          (-(p : ℤ)) * (-(p : ℤ)) ^ r [ZMOD (p : ℤ) ^ (r + 2)] := by
        have h := Int.modEq_iff_dvd.mp (ih x)
        refine Int.modEq_iff_dvd.mpr ?_
        rw [show (p : ℤ) ^ (r + 2) = (p : ℤ) * (p : ℤ) ^ (r + 1) by ring]
        rw [show (-(p : ℤ)) * (-(p : ℤ)) ^ r -
            (-(p : ℤ)) * (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] f x =
            -(p : ℤ) * ((-(p : ℤ)) ^ r -
              (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + 1] f x) by ring]
        exact mul_dvd_mul (dvd_neg.mpr dvd_rfl) h
      simpa only [neg_mul, pow_succ'] using hmul
    have hzero : -(∑ j ∈ Ico 2 p,
        (p.choose j : ℤ) * (_root_.fwdDiff (1 : ℕ))^[r * (p - 1) + j] f x) ≡
        0 [ZMOD (p : ℤ) ^ (r + 2)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr htail)
    simpa only [add_zero] using hmain.add hzero

/-- For any prime `p`, `r : ℕ`, and `k ≥ (r - 1) * (p - 1) + 2`, the `k`-th unit forward difference
of `n ↦ ((n % p : ℕ) : ℤ)` is divisible by `p ^ r`. -/
theorem pow_dvd_fwdDiff_mod {p r k : ℕ} (hp : p.Prime)
    (hk : (r - 1) * (p - 1) + 2 ≤ k) (x : ℕ) :
    ((p : ℤ) ^ r) ∣ (_root_.fwdDiff (1 : ℕ))^[k] (fun n : ℕ => ((n % p : ℕ) : ℤ)) x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  let f : ℕ → ℤ := fun n => ((n % p : ℕ) : ℤ)
  have hbase : ∀ y : ℕ, (p : ℤ) ^ r ∣ (_root_.fwdDiff (1 : ℕ))^[(r - 1) * (p - 1) + 2] f y := by
    intro y
    have h1 := fwdDiff_mod_modEq_neg_pow hp (r - 1) (y + 1)
    have h2 := fwdDiff_mod_modEq_neg_pow hp (r - 1) y
    rw [show r - 1 + 1 = r by omega] at h1 h2
    rw [show (r - 1) * (p - 1) + 2 = ((r - 1) * (p - 1) + 1) + 1 by omega,
      Function.iterate_succ_apply']
    change (p : ℤ) ^ r ∣
      (_root_.fwdDiff (1 : ℕ))^[(r - 1) * (p - 1) + 1] f (y + 1) -
        (_root_.fwdDiff (1 : ℕ))^[(r - 1) * (p - 1) + 1] f y
    exact Int.modEq_zero_iff_dvd.mp (by simpa only [sub_self] using h1.sub h2)
  rw [show k = ((r - 1) * (p - 1) + 2) + (k - ((r - 1) * (p - 1) + 2)) by omega,
    fwdDiff_iter_add_apply]
  exact fwdDiff_iter_dvd _ hbase x

/-- Legendre bridge: for any prime `p`, `k : ℕ`, and `x : ℕ`, `p ^ multiplicity p k!` divides the
`k`-th unit forward difference of `n ↦ ((n % p : ℕ) : ℤ)` at `x`. -/
theorem pow_multiplicity_factorial_dvd_fwdDiff_mod {p : ℕ} (hp : p.Prime) (k x : ℕ) :
    ((p : ℤ) ^ multiplicity p k.factorial) ∣
      (_root_.fwdDiff (1 : ℕ))^[k] (fun n : ℕ => ((n % p : ℕ) : ℤ)) x := by
  set v := multiplicity p k.factorial
  rcases Nat.eq_zero_or_pos v with hv0 | hv
  · simp [hv0]
  · have hk0 : k ≠ 0 := by
      rintro rfl
      have h0 : multiplicity p (0 : ℕ).factorial = 0 := by
        simp [Nat.factorial_zero, multiplicity_eq_zero_of_not_dvd hp.not_dvd_one]
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hleg : (p - 1) * v < k := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hk0
    have hbound : (v - 1) * (p - 1) + 2 ≤ k := by
      zify [hv, hp.one_le] at hleg ⊢
      nlinarith [hp.two_le]
    exact pow_dvd_fwdDiff_mod hp hbound x

/-! ### Explicit Falling-Factorial Digit-Lifting Polynomials -/

private noncomputable def chenHanCoeff (p e k : ℕ) : ℤ :=
  let v := multiplicity p k.factorial
  ((_root_.fwdDiff (1 : ℕ))^[k] (fun n : ℕ => ((n % p : ℕ) : ℤ)) 0 / (p : ℤ) ^ v) *
    Nat.gcdA (k.factorial / p ^ v) (p ^ e)

private lemma chenHanCoeff_mul_factorial_modEq {p e k : ℕ} (hp : p.Prime) :
    chenHanCoeff p e k * (k.factorial : ℤ) ≡
      (_root_.fwdDiff (1 : ℕ))^[k] (fun n : ℕ => ((n % p : ℕ) : ℤ)) 0 [ZMOD (p : ℤ) ^ e] := by
  set v := multiplicity p k.factorial
  set u := k.factorial / p ^ v
  set d := (_root_.fwdDiff (1 : ℕ))^[k] (fun n : ℕ => ((n % p : ℕ) : ℤ)) 0
  have hdvd_fac : p ^ v ∣ k.factorial := pow_multiplicity_dvd p k.factorial
  have hnot_dvd : ¬p ∣ u := fun hpu => by
    have hpow : p ^ (v + 1) ∣ k.factorial := by
      rw [pow_succ, ← Nat.mul_div_cancel' hdvd_fac]
      exact Nat.mul_dvd_mul_left (p ^ v) hpu
    have hle := (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos k⟩
      ).pow_dvd_iff_le_multiplicity.mp hpow
    change multiplicity p k.factorial + 1 ≤ multiplicity p k.factorial at hle
    omega
  have hcop : Nat.Coprime u (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right e
  have hbez : (u : ℤ) * Nat.gcdA u (p ^ e) ≡ 1 [ZMOD (p : ℤ) ^ e] := by
    have h := Nat.gcd_eq_gcd_ab u (p ^ e)
    rw [hcop.gcd_eq_one, Nat.cast_one, Nat.cast_pow] at h
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB u (p ^ e), by linarith⟩
  have hfac_eq : (k.factorial : ℤ) = (p : ℤ) ^ v * (u : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd_fac).symm
  have hd_eq := Int.mul_ediv_cancel' (pow_multiplicity_factorial_dvd_fwdDiff_mod hp k 0)
  rw [show chenHanCoeff p e k * (k.factorial : ℤ) = d * ((u : ℤ) * Nat.gcdA u (p ^ e)) by
    rw [chenHanCoeff, hfac_eq]
    calc _ = ((p : ℤ) ^ v * (d / (p : ℤ) ^ v)) * ((u : ℤ) * Nat.gcdA u (p ^ e)) := by ring
      _ = d * ((u : ℤ) * Nat.gcdA u (p ^ e)) := by rw [hd_eq]]
  simpa only [mul_one] using hbez.mul_left d

/-- Library-original explicit lowest-digit-retention polynomial modulo `p ^ e` in falling-factorial
Newton form realizing the [ChenHan2018], Section 3.2, Lemma 3 degree bound `(e - 1) * (p - 1) + 1`
(proved minimal by `le_natDegree_of_eval_modEq_mod`). -/
noncomputable def chenHanLiftPoly (p e : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range ((e - 1) * (p - 1) + 2), C (chenHanCoeff p e k) * descPochhammer ℤ k

/-- Explicit lowest-digit-removal polynomial `X - chenHanLiftPoly p e`, mapping `x ↦ x - (x % p)`
modulo `p ^ e` at degree at most `(e - 1) * (p - 1) + 1`. -/
@[expose] noncomputable def chenHanRemovePoly (p e : ℕ) : Polynomial ℤ :=
  X - chenHanLiftPoly p e

/-- The degree of `chenHanLiftPoly p e` is at most `(e - 1) * (p - 1) + 1`. -/
theorem natDegree_chenHanLiftPoly_le (p e : ℕ) :
    (chenHanLiftPoly p e).natDegree ≤ (e - 1) * (p - 1) + 1 := by
  refine (natDegree_sum_le (range ((e - 1) * (p - 1) + 2)) _).trans
    ((fold_max_le _).mpr ⟨Nat.zero_le _, fun k hk => ?_⟩)
  have hk_le : k ≤ (e - 1) * (p - 1) + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  calc (C (chenHanCoeff p e k) * descPochhammer ℤ k).natDegree
      ≤ (C (chenHanCoeff p e k)).natDegree + (descPochhammer ℤ k).natDegree := natDegree_mul_le
    _ ≤ 0 + k := Nat.add_le_add (by simp) (descPochhammer_natDegree ℤ k).le
    _ ≤ (e - 1) * (p - 1) + 1 := by omega

private lemma eval_chenHanLiftPoly_nat_modEq {p e : ℕ} (hp : p.Prime) (n : ℕ) :
    (chenHanLiftPoly p e).eval (n : ℤ) ≡ ((n % p : ℕ) : ℤ) [ZMOD (p : ℤ) ^ e] := by
  set D := (e - 1) * (p - 1) + 1
  let f : ℕ → ℤ := fun m => ((m % p : ℕ) : ℤ)
  have hnewt : ((n % p : ℕ) : ℤ) =
      ∑ k ∈ range (n + 1), (_root_.fwdDiff (1 : ℕ))^[k] f 0 * (n.choose k : ℤ) := by
    have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f n 0
    simp only [nsmul_one, zero_add, Nat.cast_id] at h
    simpa only [f, nsmul_eq_mul, mul_comm] using h
  rw [chenHanLiftPoly, ← coe_evalRingHom, map_sum, hnewt, ← Nat.cast_pow,
    ← ZMod.intCast_eq_intCast_iff, Int.cast_sum, Int.cast_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hterm : ∑ k ∈ range (D + 1),
      ((chenHanCoeff p e k * ((k.factorial : ℤ) * (n.choose k : ℤ)) : ℤ) : ZMod (p ^ e)) =
      ∑ k ∈ range (D + 1),
        (((_root_.fwdDiff (1 : ℕ))^[k] f 0 * (n.choose k : ℤ) : ℤ) : ZMod (p ^ e)) :=
    sum_congr rfl fun k _ => by
      have hc : ((chenHanCoeff p e k * (k.factorial : ℤ) : ℤ) : ZMod (p ^ e)) =
          (((_root_.fwdDiff (1 : ℕ))^[k] f 0 : ℤ) : ZMod (p ^ e)) :=
        (ZMod.intCast_eq_intCast_iff _ _ (p ^ e)).mpr
          (by simpa [Nat.cast_pow, f, ← Int.natCast_emod] using
            chenHanCoeff_mul_factorial_modEq (e := e) (k := k) hp)
      rw [← mul_assoc, Int.cast_mul (chenHanCoeff p e k * (k.factorial : ℤ)), hc, ← Int.cast_mul]
  rw [hterm]
  rcases le_or_gt n D with hnD | hDn
  · exact (sum_subset (range_mono (Nat.succ_le_succ hnD)) fun k _ hkn => by
      have hlt : n < k := not_le.mp (Nat.lt_succ_iff.not.mp (mt mem_range.mpr hkn))
      simp [Nat.choose_eq_zero_of_lt hlt]).symm
  · refine sum_subset (range_mono (Nat.succ_le_succ (le_of_lt hDn))) fun k _ hkD => ?_
    have hk_ge : (e - 1) * (p - 1) + 2 ≤ k :=
      Nat.succ_le_of_lt (not_le.mp (Nat.lt_succ_iff.not.mp (mt mem_range.mpr hkD)))
    have hdvd := pow_dvd_fwdDiff_mod hp (r := e) hk_ge 0
    have hz : (((_root_.fwdDiff (1 : ℕ))^[k] f 0 : ℤ) : ZMod (p ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hdvd)
    simp [hz]

private lemma eval_int_modEq_nat (P : Polynomial ℤ) {x y : ℤ} {m : ℕ}
    (h : x ≡ y [ZMOD (m : ℤ)]) : P.eval x ≡ P.eval y [ZMOD (m : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff, eval_eq_sum_range, eval_eq_sum_range,
    Int.cast_sum, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Int.cast_mul, Int.cast_pow, (ZMod.intCast_eq_intCast_iff x y m).mpr h]

/-- For any prime `p`, `e : ℕ`, and `x : ℤ`, `chenHanLiftPoly p e` retains the least-significant
base-`p` digit modulo `p ^ e`: `(chenHanLiftPoly p e).eval x ≡ x % p [ZMOD (p : ℤ) ^ e]`. -/
theorem eval_chenHanLiftPoly_modEq {p e : ℕ} (hp : p.Prime) (x : ℤ) :
    (chenHanLiftPoly p e).eval x ≡ x % p [ZMOD (p : ℤ) ^ e] := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa only [pow_zero] using Int.modEq_one
  have hm_pos : (0 : ℤ) < (p : ℤ) ^ e := pow_pos (Int.natCast_pos.mpr hp.pos) e
  let n : ℕ := (x % (p : ℤ) ^ e).toNat
  have hn_eq : (n : ℤ) = x % (p : ℤ) ^ e := Int.toNat_of_nonneg (Int.emod_nonneg x hm_pos.ne')
  have hxn : x ≡ (n : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    simpa only [hn_eq, Nat.cast_pow] using (Int.mod_modEq x ((p : ℤ) ^ e)).symm
  have hmod : ((n % p : ℕ) : ℤ) = x % p := by
    rw [Int.natCast_emod, hn_eq, Int.emod_emod_of_dvd x (dvd_pow_self (p : ℤ) (by omega))]
  have hev : (chenHanLiftPoly p e).eval x ≡ (chenHanLiftPoly p e).eval (n : ℤ) [ZMOD (p : ℤ) ^ e] :=
    by simpa only [Nat.cast_pow] using eval_int_modEq_nat _ hxn
  exact (hev.trans (eval_chenHanLiftPoly_nat_modEq hp n)).trans (hmod ▸ Int.ModEq.refl _)

/-- For any prime `p`, `e : ℕ`, and `x : ℤ`, `chenHanRemovePoly p e` removes the least-significant
base-`p` digit modulo `p ^ e`: `(chenHanRemovePoly p e).eval x ≡ x - x % p [ZMOD (p : ℤ) ^ e]`. -/
theorem eval_chenHanRemovePoly_modEq {p e : ℕ} (hp : p.Prime) (x : ℤ) :
    (chenHanRemovePoly p e).eval x ≡ x - x % p [ZMOD (p : ℤ) ^ e] := by
  rw [chenHanRemovePoly, eval_sub, eval_X]
  exact (Int.ModEq.refl x).sub (eval_chenHanLiftPoly_modEq hp x)

/-- Evaluating any integer polynomial `P` satisfying `P.eval x ≡ x % p [ZMOD (p : ℤ) ^ e]` in any
ring `R` and applying a ring homomorphism `φ : R →+* ZMod (p ^ e)` returns
`((φ x).val % p : ℕ)` in `ZMod (p ^ e)`. -/
theorem map_eval₂_eq_mod_of_eval_modEq {R : Type*} [Ring R] {p e : ℕ} [NeZero (p ^ e)]
    (φ : R →+* ZMod (p ^ e)) (P : Polynomial ℤ)
    (hP : ∀ x : ℤ, P.eval x ≡ x % p [ZMOD (p : ℤ) ^ e]) (x : R) :
    φ (eval₂ (Int.castRingHom R) x P) = (((φ x).val % p : ℕ) : ZMod (p ^ e)) := by
  rw [hom_eval₂, show φ.comp (Int.castRingHom R) = Int.castRingHom (ZMod (p ^ e)) from
    Subsingleton.elim _ _]
  conv_lhs => rw [← ZMod.natCast_zmod_val (φ x), ← Int.cast_natCast (R := ZMod (p ^ e))]
  have hev : eval₂ (Int.castRingHom (ZMod (p ^ e))) (((φ x).val : ℤ) : ZMod (p ^ e)) P =
      ((P.eval ((φ x).val : ℤ) : ℤ) : ZMod (p ^ e)) := by
    have h := (hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod (p ^ e))) ((φ x).val : ℤ)).symm
    simpa only [RingHom.comp_id, Int.coe_castRingHom, eval] using h
  have hmod : P.eval ((φ x).val : ℤ) ≡ (((φ x).val % p : ℕ) : ℤ) [ZMOD (p : ℤ) ^ e] := by
    have h := hP ((φ x).val : ℤ)
    rwa [← Int.natCast_emod] at h
  rw [hev]
  have hcast : ((P.eval ((φ x).val : ℤ) : ℤ) : ZMod (p ^ e)) =
      ((((φ x).val % p : ℕ) : ℤ) : ZMod (p ^ e)) :=
    (ZMod.intCast_eq_intCast_iff _ _ (p ^ e)).mpr (by simpa [Nat.cast_pow] using hmod)
  rw [hcast, Int.cast_natCast]

/-- Evaluating `chenHanLiftPoly p e` in any ring `R` and applying a ring homomorphism
`φ : R →+* ZMod (p ^ e)` returns `((φ x).val % p : ℕ)` in `ZMod (p ^ e)`. -/
theorem map_eval₂_chenHanLiftPoly {R : Type*} [Ring R] {p e : ℕ} (hp : p.Prime)
    (φ : R →+* ZMod (p ^ e)) (x : R) :
    φ (eval₂ (Int.castRingHom R) x (chenHanLiftPoly p e)) =
      (((φ x).val % p : ℕ) : ZMod (p ^ e)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  exact map_eval₂_eq_mod_of_eval_modEq φ (chenHanLiftPoly p e) (eval_chenHanLiftPoly_modEq hp) x

/-! ### Exact Degree Optimality (Library-Original) -/

/-- Library-original degree lower bound: any integer polynomial satisfying
`P.eval x ≡ x % p [ZMOD (p : ℤ) ^ e]` for all `x : ℤ` has degree at least
`(e - 1) * (p - 1) + 1`. -/
theorem le_natDegree_of_eval_modEq_mod {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {P : Polynomial ℤ}
    (hP : ∀ x : ℤ, P.eval x ≡ x % p [ZMOD (p : ℤ) ^ e]) :
    (e - 1) * (p - 1) + 1 ≤ P.natDegree := by
  set D := (e - 1) * (p - 1) + 1
  by_contra hlt
  push Not at hlt
  have hzero : ∑ j ∈ range (D + 1),
      (-1 : ℤ) ^ j * (D.choose j : ℤ) * P.eval (j : ℤ) = 0 := by
    have h := _root_.Polynomial.sum_neg_one_pow_choose_eval_eq_zero P
      (Nat.lt_succ_iff.mp hlt : P.natDegree ≤ D - 1) 0
    rw [show D - 1 + 1 = D by omega, show D - 1 + 2 = D + 1 by omega] at h
    simpa only [zero_add] using h
  have hsum_eq : ∑ j ∈ range (D + 1),
      (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * P.eval (j : ℤ) = 0 := by
    have hfac : ∑ j ∈ range (D + 1),
        (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * P.eval (j : ℤ) =
        (-1 : ℤ) ^ D * ∑ j ∈ range (D + 1),
          (-1 : ℤ) ^ j * (D.choose j : ℤ) * P.eval (j : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjle : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsign : (-1 : ℤ) ^ (D - j) = (-1 : ℤ) ^ D * (-1 : ℤ) ^ j := by
        conv_rhs => rw [show D = (D - j) + j by omega, pow_add]
        rw [mul_assoc, ← pow_add, show j + j = 2 * j by omega, pow_mul]
        simp
      rw [hsign]
      ring
    rw [hfac, hzero, mul_zero]
  have hfd : (_root_.fwdDiff (1 : ℕ))^[D] (fun n : ℕ => ((n % p : ℕ) : ℤ)) 0 ≡
      0 [ZMOD (p : ℤ) ^ e] := by
    rw [fwdDiff_iter_eq_sum_shift, ← hsum_eq, ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff,
      Int.cast_sum, Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [nsmul_one, zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    congr 1
    refine (ZMod.intCast_eq_intCast_iff _ _ (p ^ e)).mpr ?_
    simpa [Nat.cast_pow, Int.natCast_emod] using (hP (j : ℤ)).symm
  have hneg := fwdDiff_mod_modEq_neg_pow hp (e - 1) 0
  rw [show e - 1 + 1 = e by omega] at hneg
  have hdvd : (p : ℤ) ^ e ∣ (-(p : ℤ)) ^ (e - 1) :=
    Int.modEq_zero_iff_dvd.mp (hneg.symm.trans hfd)
  have hdvd' : (p : ℤ) ^ e ∣ (p : ℤ) ^ (e - 1) := by
    have hu : IsUnit ((-1 : ℤ) ^ (e - 1)) := isUnit_one.neg.pow (e - 1)
    have hrew : (-(p : ℤ)) ^ (e - 1) = (-1 : ℤ) ^ (e - 1) * (p : ℤ) ^ (e - 1) := by
      rw [← mul_pow, neg_one_mul]
    rw [hrew, hu.dvd_mul_left] at hdvd
    exact hdvd
  have hndvd : p ^ e ∣ p ^ (e - 1) := by exact_mod_cast hdvd'
  have hle : p ^ e ≤ p ^ (e - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hndvd
  have hlt_pow : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

/-- Library-original exact degree of `chenHanLiftPoly p e`:
`(chenHanLiftPoly p e).natDegree = (e - 1) * (p - 1) + 1` for any prime `p` and `1 ≤ e`. -/
theorem natDegree_chenHanLiftPoly_eq {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (chenHanLiftPoly p e).natDegree = (e - 1) * (p - 1) + 1 :=
  le_antisymm (natDegree_chenHanLiftPoly_le p e)
    (le_natDegree_of_eval_modEq_mod hp he (eval_chenHanLiftPoly_modEq hp))

/-- Library-original comparison against the [BeigelTarui1994]-based bound: for any prime `p` and
`2 ≤ e`, `chenHanLiftPoly p e` has strictly smaller degree than `(2 * e - 1) * (p - 1)`. -/
theorem natDegree_chenHanLiftPoly_lt_beigelTarui {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (chenHanLiftPoly p e).natDegree < (2 * e - 1) * (p - 1) := by
  rw [natDegree_chenHanLiftPoly_eq hp (by omega)]
  zify [hp.one_le, show 1 ≤ 2 * e - 1 by omega, show 1 ≤ e by omega, show 1 ≤ 2 * e by omega]
  nlinarith [hp.two_le]

end Cslib.ForMathlib.Polynomial
