/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ChienSearch
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureBerlekampMassey
public import CslibFrontier.Foundations.Data.Code.CoordinateErasures
public import CslibFrontier.Foundations.Data.Code.PrefixProd
import Mathlib.LinearAlgebra.Lagrange

/-!
# Errors-and-erasures decoding from consecutive parity checks

A word `c : Fin n → F` satisfies `r` consecutive parity checks for distinct nonzero locators
`loc` when `∑ i, c i * loc i ^ (b + j) = 0` for all `j < r`.
Over a finite field with `r < n`, these checks define a generalized Reed–Solomon code
of redundancy `r` with column multipliers `loc i ^ b`. The decoder is told a set `E` of erased
positions. The received values there are arbitrary. Outside `E` there may be unknown errors.

Following [Blahut2003], Section 7.5, the Berlekamp–Massey recurrence is initialized with the
erasure locator `∏ i ∈ E, (1 - loc i * X)` and run on the remaining `r - #E` checks. Its output is
the locator of the erasures together with the errors.

## Main definitions

* `Cslib.Code.BerlekampMasseyBCHForney.recoverOn`: direct coordinate recovery on a marked set
  from consecutive power checks.
* `Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode`: noncomputable mixed decoder using the
  erasure-initialized Berlekamp-Massey recurrence and Forney's formula.
* `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidate`: executable full-word candidate decoder
  by erasure scaling, bounded synthesis, Chien search, and direct recovery.
* `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidateImpl`: compiled backend for
  `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidate` using materialized arrays, a `t = 0`
  bypass, Horner root evaluation when `t > 0`, an `O(1)` empty-target bypass, and prefix-suffix
  product recovery via `Cslib.Code.fillPrefix`.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidate_eq_mixedCandidateImpl`: unconditional
  `@[csimp]` replacement of `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidate` by
  `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidateImpl`.
* `Cslib.Code.BerlekampMasseyBCHForney.mixedCandidate_eq`: an executable alternative for
  the same recovery radius. Scale away erasures, locate the remaining errors with bounded
  synthesis, then recover their union with the erasures by direct products. This original
  variant uses power weights and arbitrary erasure values. It does not implement the Euclidean
  stopping rule in [Roth2006], Problem 6.11, part 7, pp. 207–208.

* `Cslib.Code.BerlekampMasseyBCHForney.recoverOn_eq`: an original application for known
  erasure positions. Only the marked weights must be nonzero. The executable product
  formula isolates one marked symbol at a time without building polynomials.
* `Cslib.Code.BerlekampMasseyBCHForney.erasureBM_eq_locator`: when twice the number of errors
  plus the number of erasures is at most `r`, the erasure-initialized recurrence returns the
  locator of the union of the erased and the erroneous positions, and its length is the size of
  that union.
* `Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode_eq`: under the same bound,
  `Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode` returns the codeword.
* `Cslib.Code.BerlekampMasseyBCHForney.erasureBMDecode_eq_of_shorten`: an original application
  to shortened and punctured words. Each puncture costs one check. Restoring a known
  zero costs none.

## Differences from the sources

* [Blahut2003] treats BCH codes with first exponent `1` whose locators are the powers of a root
  of unity, and `2 * t` checks. Here the locators are any distinct nonzero elements of any field,
  and the first exponent `b` and the number `r` of checks are arbitrary.
* [Blahut2003] computes the values by extending the syndromes recursively and inverting a Fourier
  transform. `erasureBMDecode` instead corrects each root position of the locator by Forney's
  formula ([Roth2006], Section 6.5, p. 195), with the product of the locator and the syndrome
  polynomial truncated to degree below `r` as evaluator ([Roth2006], Problem 6.11, part 6).
* [Roth2006], Problem 6.11, allows arbitrary nonzero column multipliers, solves the key equation
  by Euclid's algorithm on the modified syndrome polynomial, and sets erased values to zero. Here
  the multipliers are `loc i ^ b`, the key equation is solved by the recurrence, and erased
  values are arbitrary.
* The length update of the recurrence follows the rule in the text of [Blahut2003], p. 205, not
  the update printed in Figure 7.10; see the module docstring of `ErasureBerlekampMassey`.
* The erasure locator is given as a product. The first `ρ` iterations of Figure 7.10 of
  [Blahut2003], which build it, are not formalized.
* `erasureBMDecode` is a noncomputable function on polynomials, unlike the array-based
  `bmForneyDecode`.

The proof multiplies each symbol by the value at its locator of the monic polynomial whose roots
are the erased locators. This removes the erased positions from the error and uses up one check
per erasure (the modified senseword and modified syndromes of [Blahut2003], p. 203). Ordinary
Berlekamp–Massey correctness then applies to the scaled word, and `ErasureBMState.run_eq`
transports it to the erasure-initialized recurrence.

## References

* [R. E. Blahut, *Algebraic Codes for Data Transmission*][Blahut2003], Section 7.5, pp. 201–205.
* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Section 6.5, p. 195, and Problem 6.11,
  pp. 207–208.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial Finset Lagrange

variable {F : Type*} [Field F] {n r b t : ℕ} {loc : Fin n → F}

/-- Multiply each symbol by the evaluation of the monic polynomial whose roots are the
erased points. No supplied value at an erased position survives this operation. -/
private noncomputable def scaleErasures (loc : Fin n → F) (E : Finset (Fin n)) (w : Fin n → F) :
    Fin n → F :=
  fun i => w i * (nodal E loc).eval (loc i)

/-- For an arbitrary number of available syndromes, coefficient `s + j` of the product
with the erasure locator is check `j` on the scaled word, where `s` is the erasure count. -/
private theorem coeff_locator_mul_syndrome {S : F[X]} {w : Fin n → F}
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (E : Finset (Fin n)) (j : ℕ) (hj : E.card + j < r) :
    (bchLocatorOn loc E * S).coeff (E.card + j) =
      ∑ i, scaleErasures loc E w i * loc i ^ (b + j) := by
  induction E using Finset.induction_on generalizing j with
  | empty => simpa [bchLocatorOn, scaleErasures] using hS j (by simpa using hj)
  | @insert a E ha ih =>
    rw [card_insert_of_notMem ha] at hj ⊢
    rw [bchLocatorOn, prod_insert ha, ← bchLocatorOn, mul_assoc, sub_mul, one_mul, mul_assoc,
      coeff_sub, coeff_C_mul, Nat.add_right_comm E.card 1 j, coeff_X_mul, Nat.add_assoc E.card j 1,
      ih (j + 1) (by omega), ih j (by omega), Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [scaleErasures, scaleErasures, eval_nodal, eval_nodal, prod_insert ha,
      ← Nat.add_assoc, pow_succ]
    ring

/-- Correct the positions in `U` from consecutive power checks with column weights `v`.
Only values outside `U` need to be reliable. -/
@[expose] def recoverOn (loc v : Fin n → F) (U : Finset (Fin n))
    (w : Fin n → F) (i : Fin n) : F :=
  if i ∈ U then
    let weight := fun j => v j * ∏ a ∈ U.erase i, (loc j - loc a)
    w i - (∑ j, w j * weight j) / weight i
  else w i

/-- Direct recovery needs distinct locators and nonzero weights only at marked
positions. The first `U.card` weighted checks suffice, even when some marked symbols
are already correct. -/
theorem recoverOn_eq {v c w : Fin n → F} {U : Finset (Fin n)}
    (hne : ∀ i ∈ U, v i ≠ 0) (hinj : Set.InjOn loc U)
    (hc : ∀ j < U.card, ∑ i, (c * v) i * loc i ^ j = 0)
    (cover : ∀ i, w i ≠ c i → i ∈ U) :
    recoverOn loc v U w = c := by
  funext i
  by_cases hi : i ∈ U
  · let weight := fun j => v j * ∏ a ∈ U.erase i, (loc j - loc a)
    have hi' : weight i ≠ 0 := mul_ne_zero (hne i hi) <| by
      simpa only [nodalWeight_eq_eval_nodal_erase_inv, eval_nodal, ne_eq, inv_eq_zero] using
        nodalWeight_ne_zero hinj hi
    have hz : ∑ j, c j * weight j = 0 := by
      simpa only [weight, scaleErasures, Pi.mul_apply, eval_nodal, zero_add, pow_zero,
        mul_one, mul_zero, coeff_zero, mul_assoc] using
        (coeff_locator_mul_syndrome (r := U.card) (b := 0) (S := 0) (w := c * v)
          (fun j hj => by rw [zero_add, hc j hj, coeff_zero]) (U.erase i) 0
          (by simpa only [add_zero] using card_erase_lt_of_mem hi)).symm
    have eq : ∑ j, w j * weight j = (w i - c i) * weight i := by
      rw [← sub_zero (∑ j, w j * weight j), ← hz, ← sum_sub_distrib, sub_mul]
      refine sum_eq_single i (fun j _ hji => ?_) (by simp)
      by_cases h : w j = c j
      · rw [h, sub_self]
      · simp [weight, ← eval_nodal, eval_nodal_at_node (mem_erase.2 ⟨hji, cover j h⟩)]
    rw [recoverOn, ite_eq_left hi]
    change w i - (∑ j, w j * weight j) / weight i = _
    rw [eq, mul_div_cancel_right₀ _ hi', sub_sub_cancel]
  · rw [recoverOn, ite_eq_right hi]
    exact not_ne_iff.1 fun h => hi (cover i h)

/-- Filling the marked positions enforces the first `U.card` weighted checks on
any input, even when no codeword is supplied. Only the marked locators must be
distinct and only the marked weights must be nonzero. -/
theorem sum_recoverOn_mul_pow_eq_zero {v : Fin n → F} {U : Finset (Fin n)}
    (hne : ∀ i ∈ U, v i ≠ 0) (hinj : Set.InjOn loc U) (w : Fin n → F) (j : ℕ) (hj : j < U.card) :
    ∑ i, (recoverOn loc v U w * v) i * loc i ^ j = 0 := by
  -- Interpolate the check monomial on the marked coordinates.
  have interp (a : F) : a ^ j = ∑ i ∈ U,
      loc i ^ j / (∏ b ∈ U.erase i, (loc i - loc b)) * ∏ b ∈ U.erase i, (a - loc b) := by
    have hp := eq_interpolate (f := (X : F[X]) ^ j) hinj (by
      rw [degree_X_pow]
      exact_mod_cast hj)
    rw [interpolate_eq_sum] at hp
    simpa only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub] using
      congrArg (Polynomial.eval a) hp
  -- The correction is supported on U and has the same check as the input.
  refine (sub_eq_self (a := ∑ i, w i * v i * loc i ^ j)).mp ?_
  rw [← sum_sub_distrib, ← sum_subset (subset_univ U) (by
    intro i _ hi
    simp [recoverOn, hi])]
  calc
    _ = ∑ i ∈ U, ∑ l, w l * v l * (loc i ^ j / (∏ b ∈ U.erase i, (loc i - loc b)) *
          ∏ b ∈ U.erase i, (loc l - loc b)) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [Pi.mul_apply, recoverOn, hi, ↓reduceIte, sub_mul, sub_sub_cancel,
        div_eq_mul_inv, mul_inv_rev, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_assoc _ _ (v i)⁻¹, inv_mul_cancel_right₀ (hne i hi)]
      ac_rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun l _ => by rw [← mul_sum, ← interp]

private theorem scale_ne_zero (hinj : Function.Injective loc) {E : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ E) : (nodal E loc).eval (loc i) ≠ 0 :=
  eval_nodal_not_at_node fun _ hj => hinj.ne (ne_of_mem_of_not_mem hj hi).symm

/-- Each erasure consumes one consecutive parity check. -/
private theorem isAlternantBCHWord_scaleErasures {c : Fin n → F} (E : Finset (Fin n))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0) (budget : 2 * t + E.card ≤ r) :
    IsAlternantBCHWord loc b t (scaleErasures loc E c) := fun j => by
  rw [← coeff_locator_mul_syndrome (fun k hk => by rw [coeff_zero, hc k hk]) E j.val (by omega),
    mul_zero, coeff_zero]

variable [DecidableEq F]

/-- Scaling removes precisely the marked positions from the disagreement set. -/
private theorem support_scaleErasures (hinj : Function.Injective loc) (E : Finset (Fin n))
    (w c : Fin n → F) :
    (univ.filter fun i => (scaleErasures loc E w - scaleErasures loc E c) i ≠ 0) =
      disagreementsOutside E w c :=
  filter_congr fun i _ => by
    rw [Pi.sub_apply, sub_ne_zero]
    by_cases hi : i ∈ E
    · simp [scaleErasures, eval_nodal_at_node hi, hi]
    · simp [scaleErasures, hi, mul_left_inj' (scale_ne_zero hinj hi)]

omit [DecidableEq F] in
private theorem discrepancy_zero_of_cover {S : F[X]} {w c : Fin n → F}
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0)
    (U : Finset (Fin n)) (cover : ∀ i, w i ≠ c i → i ∈ U)
    {k : ℕ} (lo : U.card ≤ k) (hi : k < r) : (bchLocatorOn loc U * S).coeff k = 0 := by
  classical
  have eq : scaleErasures loc U w = scaleErasures loc U c := funext fun i => by
    by_cases he : w i = c i
    · simp [scaleErasures, he]
    · simp [scaleErasures, eval_nodal_at_node (cover i he)]
  rw [← Nat.add_sub_of_le lo, coeff_locator_mul_syndrome hS U _ (by omega), eq,
    ← coeff_locator_mul_syndrome (fun j hj => by rw [coeff_zero, hc j hj]) U _ (by omega),
    mul_zero, coeff_zero]

/-- **Berlekamp–Massey initialized with the erasure locator** ([Blahut2003], Section 7.5,
pp. 203–205). Starting with the known erasures and consuming every remaining check gives the
locator of their union with the unknown errors. This includes erased positions with
zero error magnitude and permits any surplus of checks, odd or even. -/
theorem erasureBM_eq_locator (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {S : F[X]} (E : Finset (Fin n))
    (hS : ∀ k < r, S.coeff k = ∑ i, w i * loc i ^ (b + k))
    (hc : ∀ k < r, ∑ i, c i * loc i ^ (b + k) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    let U := E ∪ disagreementsOutside E w c
    let st := ErasureBMState.run (bchLocatorOn loc E) E.card S (r - E.card)
    st.len = U.card ∧ st.locator = bchLocatorOn loc U := by
  set D := disagreementsOutside E w c
  set U := E ∪ D
  let run := ErasureBMState.run (bchLocatorOn loc E) E.card S
  have disj := disjoint_disagreementsOutside E w c
  suffices ∀ m, 2 * D.card ≤ m → m ≤ r - E.card →
      (run m).len = U.card ∧ (run m).locator = bchLocatorOn loc U from
    this _ (by omega) le_rfl
  intro m hmin
  induction m, hmin using Nat.le_induction with
  | base =>
    intro _
    let syn := fun j => (bchLocatorOn loc E * S).coeff (E.card + j)
    have hsupp := support_scaleErasures hinj E w c
    have he : cyclicWordWeight (scaleErasures loc E w - scaleErasures loc E c) = D.card :=
      congrArg Finset.card hsupp
    obtain ⟨hlen, hpoly, _⟩ := berlekampMassey_eq_locator_evaluator loc hne hinj b D.card
      (isAlternantBCHWord_scaleErasures E hc budget) he.le (syn := syn) fun j hj => by
        dsimp only [syn]
        rw [add_sub_cancel, coeff_locator_mul_syndrome hS E j (by omega)]
    rw [bchErrorLocator, hsupp] at hpoly
    unfold run
    rw [ErasureBMState.run_eq]
    change E.card + (berlekampMasseyLFSR syn _).len = U.card ∧
      bchLocatorOn loc E * (berlekampMasseyLFSR syn _).connectionPoly = bchLocatorOn loc U
    rw [hlen, he, card_union_of_disjoint disj, hpoly, bchLocatorOn, bchLocatorOn, bchLocatorOn,
      prod_union disj]
    exact ⟨rfl, rfl⟩
  | succ m _ ih =>
    intro h
    obtain ⟨hlen, hloc⟩ := ih (by omega)
    have hcard : U.card = E.card + D.card := card_union_of_disjoint disj
    simp [run, ErasureBMState.run, ErasureBMState.step, hloc, hlen,
      discrepancy_zero_of_cover hS hc U (mem_union_disagreementsOutside_of_ne E)
        (k := E.card + m) (by omega) (by omega)]

/-- Mixed decoding by the erasure-initialized recurrence on the original syndromes,
reciprocal root search, and Forney correction. The decoder consumes all `r` checks and
does not need an estimate of the number of unknown errors. It is a noncomputable function on
polynomials. -/
@[expose] noncomputable def erasureBMDecode (loc : Fin n → F) (b r : ℕ)
    (E : Finset (Fin n)) (w : Fin n → F) : Fin n → F :=
  let S := bchSyndromePrefix loc b r w
  let Λ := (ErasureBMState.run (bchLocatorOn loc E) E.card S (r - E.card)).locator
  let Ω := (Λ * S) %ₘ (X ^ r)
  fun i =>
    let x := (loc i)⁻¹
    if Λ.eval x = 0 then
      w i - (-loc i * (loc i ^ b)⁻¹ * Ω.eval x * (Λ.derivative.eval x)⁻¹)
    else w i

/-- **Errors-and-erasures decoding** ([Blahut2003], Section 7.5, pp. 201–205; the bound is that
of [Roth2006], Problem 6.11, with `d - 1 = r`). Direct recovery with consecutive parity checks.
The erasures need not be errors, and every received value at an erased position is allowed. -/
theorem erasureBMDecode_eq (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {w c : Fin n → F} {E : Finset (Fin n)}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    erasureBMDecode loc b r E w = c := by
  let U := E ∪ disagreementsOutside E w c
  have hloc := (erasureBM_eq_locator hne hinj E
    (fun _ hj => bchSyndromePrefix_coeff loc b r w hj) hc budget).2
  funext i
  simp only [erasureBMDecode, hloc, bchLocatorOn_eval_inv_eq_zero_iff hne hinj]
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi, ← (forney_formula_of_cover hne hinj hc U
      (mem_union_disagreementsOutside_of_ne E) ((card_union_le _ _).trans (by omega)) hi).2,
      sub_sub_cancel]
  · rw [ite_eq_right hi]
    exact not_ne_iff.1 fun h => hi (mem_union_disagreementsOutside_of_ne E i h)

/-- Direct mixed decoding after restoring shortened zeros and designating punctured
positions as erasures. Only the redundancy remaining after puncturing is available. -/
theorem erasureBMDecode_eq_of_shorten {m l : ℕ}
    (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    (kept : Fin m ↪ Fin n) (sent : Fin l ↪ Fin m) {E : Finset (Fin l)}
    {c : Fin n → F} (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    {x rx : Fin l → F} (restore : extend sent x = c ∘ kept)
    (budget : 2 * (disagreementsOutside E rx x).card + E.card + (n - m) ≤ r) :
    erasureBMDecode loc b r ((univ.map kept)ᶜ ∪ E.map (sent.trans kept))
      (extend kept (extend sent rx)) = c := by
  apply erasureBMDecode_eq hne hinj hc
  rw [← map_map, card_erasures_puncture, disagreementsOutside_puncture]
  simp only [extend_emb, ← Function.comp_def (f := c) (g := kept), ← restore,
    disagreementsOutside_extend, card_map, Fintype.card_fin]
  omega

/-! ### Executable recovery by scaling away the erasures -/

-- Store the scaled symbols and checks once before synthesis.
private def locateOutside (loc : Fin n → F) (b t : ℕ) (E : Finset (Fin n))
    (w : Fin n → F) : Option (Finset (Fin n)) :=
  let scaled := Vector.ofFn fun i => w i * ∏ a ∈ E, (loc i - loc a)
  let checks := Array.ofFn fun j : Fin (2 * t) =>
    ∑ i : Fin n, scaled[i.val] * loc i ^ (b + j.val)
  let syn := fun j => if h : j < checks.size then checks[j] else 0
  (boundedBerlekampMassey t syn (2 * t)).map fun result =>
    chienSearch (fun i => (loc i)⁻¹) result.conn

private theorem locateOutside_eq (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {E : Finset (Fin n)} {c w : Fin n → F}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    locateOutside loc b ((r - E.card) / 2) E w = some (disagreementsOutside E w c) := by
  let t := (r - E.card) / 2
  have hsupp := support_scaleErasures hinj E w c
  unfold locateOutside
  extract_lets scaled checks syn
  have found := boundedBerlekampMassey_chienSearch hne hinj id (syn := syn)
    (isAlternantBCHWord_scaleErasures E hc (by dsimp [t]; omega : 2 * t + E.card ≤ r))
    (by rw [cyclicWordWeight, hsupp]; dsimp [t]; omega)
    (fun j (hj : j < 2 * t) => by simp [syn, checks, scaled, t, hj, scaleErasures, eval_nodal])
  simp only [Pi.sub_apply, sub_ne_zero] at hsupp
  simpa only [Option.map_map, Option.map_some, Function.comp_def, id, hsupp] using
    congrArg (Option.map Prod.snd) found

/-- A full-word candidate for `r` consecutive checks. Overflow or more than `r`
erasures leaves the input unchanged. Beyond the mixed radius the caller must
validate the candidate, including membership in the desired code. -/
def mixedCandidate (loc : Fin n → F) (b r : ℕ) (E : Finset (Fin n))
    (w : Fin n → F) : Vector F n :=
  if E.card ≤ r then
    match locateOutside loc b ((r - E.card) / 2) E w with
    | some D => Vector.ofFn (recoverOn loc (fun i => loc i ^ b) (E ∪ D) w)
    | none => Vector.ofFn w
  else Vector.ofFn w

/-- Every symbol is recovered when twice the number of errors outside the
erasures plus the number of erasures is at most the number of checks. -/
theorem mixedCandidate_eq (hne : ∀ i, loc i ≠ 0) (hinj : Function.Injective loc)
    {E : Finset (Fin n)} {c w : Fin n → F}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (budget : 2 * (disagreementsOutside E w c).card + E.card ≤ r) :
    mixedCandidate loc b r E w = Vector.ofFn c := by
  rw [mixedCandidate, ite_eq_left (by omega), locateOutside_eq hne hinj hc budget]
  refine congrArg Vector.ofFn (recoverOn_eq (fun i _ => pow_ne_zero b (hne i)) hinj.injOn
    (fun j hj => ?_) (mem_union_disagreementsOutside_of_ne E))
  simpa only [Pi.mul_apply, pow_add, mul_assoc] using
    hc j (hj.trans_le ((card_union_le _ _).trans (by omega)))

private def evalPolyHorner {F : Type*} [Add F] [Mul F] {d : ℕ}
    (a : Vector F d) (x : F) : (j : ℕ) → j ≤ d → F → F
  | 0, _, acc => acc
  | j + 1, hj, acc => evalPolyHorner a x j (Nat.le_of_lt hj) (acc * x + a[j])

/-- Accumulated recovery numerators and denominators over the marked coordinates. -/
private structure RecoveryAcc (F : Type*) (m : ℕ) where
  /-- Accumulated numerator `∑ j, w j * weight j` for each marked position. -/
  totals : Vector F m
  /-- Recorded denominator `weight i` for each marked position. -/
  denom : Vector F m

private def accumSuffix {F : Type*} [Add F] [Sub F] [Mul F] {n m : ℕ}
    (uIdx : Vector (Fin n) m) (uLoc pref : Vector F m) (j : ℕ) (y vj wvj : F) :
    (r : ℕ) → r ≤ m → F → Vector F m → Vector F m → RecoveryAcc F m
  | 0, _, _, totals, denom => ⟨totals, denom⟩
  | r + 1, hr, suff, totals, denom =>
    let p := pref[r] * suff
    let totals' := totals.set r (totals[r] + wvj * p)
    let denom' := if uIdx[r].val = j then denom.set r (vj * p) else denom
    accumSuffix uIdx uLoc pref j y vj wvj r (Nat.le_of_lt hr) ((y - uLoc[r]) * suff)
      totals' denom'

private def accumAll {F : Type*} [Add F] [Sub F] [Mul F] (one : F) {n m : ℕ}
    (locVec vVec wVec : Vector F n) (uIdx : Vector (Fin n) m) (uLoc : Vector F m)
    (j : ℕ) (pref totals denom : Vector F m) : RecoveryAcc F m :=
  if hj : j < n then
    let y := locVec[j]
    let vj := vVec[j]
    let pref' := Cslib.Code.fillPrefix le_rfl uLoc y 0 one pref
    let td := accumSuffix uIdx uLoc pref' j y vj (wVec[j] * vj) m le_rfl one totals denom
    accumAll one locVec vVec wVec uIdx uLoc (j + 1) pref' td.totals td.denom
  else ⟨totals, denom⟩
termination_by n - j

private def writeRecovered {F : Type*} [Sub F] [Div F] {n m : ℕ}
    (uIdx : Vector (Fin n) m) (totals denom : Vector F m) (k : ℕ) (out : Vector F n) :
    Vector F n :=
  if hk : k < m then
    let i := uIdx[k].val
    writeRecovered uIdx totals denom (k + 1) (out.set i (out[i] - totals[k] / denom[k]))
  else out
termination_by m - k

/-- Compiled backend for `mixedCandidate`. When `E.card ≤ r`, skips erasure scaling, syndrome
checks, synthesis, and Horner root evaluation when `t = (r - E.card) / 2 = 0`, evaluates the
synthesized locator by Horner's rule when `t > 0`, and collects the marked set `U = E ∪ D`.
When `|U| = 0`, returns `Vector.ofFn w` immediately, skipping both the `vVec` power table and
recovery (`0` recovery field operations). When `|U| > 0`, builds `vVec` in `n` field powers
(separately counted) and recovers all coordinates in `U` via shared `Cslib.Code.fillPrefix` and
fused suffix accumulation in `O(n * |U|)` field multiplications, additions, and subtractions
plus `|U|` field divisions (separate from `[Field F]` and `[DecidableEq F]` implementations,
evaluating `loc`, `w`, and `E` membership, `boundedBerlekampMassey` synthesis, and when `t > 0`,
erasure scaling, check accumulation, and Horner root evaluation). -/
def mixedCandidateImpl (loc : Fin n → F) (b r : ℕ) (E : Finset (Fin n))
    (w : Fin n → F) : Vector F n :=
  if E.card ≤ r then
    let locVec := Vector.ofFn loc
    let wVec := Vector.ofFn w
    let t := (r - E.card) / 2
    let bm :=
      if t = 0 then boundedBerlekampMassey t (fun _ => (0 : F)) (2 * t)
      else
        let scaled := Vector.ofFn fun i => w i * ∏ a ∈ E, (loc i - loc a)
        let checks := Array.ofFn fun j : Fin (2 * t) =>
          ∑ i : Fin n, scaled[i.val] * loc i ^ (b + j.val)
        let syn := fun j => if h : j < checks.size then checks[j] else (0 : F)
        boundedBerlekampMassey t syn (2 * t)
    match bm with
    | none => wVec
    | some result =>
      let uArr := (Array.finRange n).filter fun i => decide (i ∈ E) || (decide (t ≠ 0) &&
        decide (evalPolyHorner result.conn (locVec[i.val])⁻¹ (t + 1) le_rfl (0 : F) = (0 : F)))
      let m := uArr.size
      if m = 0 then wVec
      else
        let vVec := Vector.ofFn fun i : Fin n => locVec[i.val] ^ b
        let uIdx : Vector (Fin n) m := ⟨uArr, rfl⟩
        let uLoc := Vector.ofFn fun k : Fin m => locVec[uIdx[k.val].val]
        let td := accumAll (1 : F) locVec vVec wVec uIdx uLoc 0
          (Vector.replicate m (1 : F)) (Vector.replicate m (0 : F)) (Vector.replicate m (0 : F))
        writeRecovered uIdx td.totals td.denom 0 wVec
  else Vector.ofFn w

private theorem filter_finRange_spec {n : ℕ} (p : Fin n → Bool) :
    let a := (Array.finRange n).filter p
    a.toList.Nodup ∧ (∀ x, x ∈ a.toList ↔ p x = true) ∧
      Function.Injective (fun k : Fin a.size => a[k.val]) ∧
      univ.image (fun k : Fin a.size => a[k.val]) = univ.filter fun i => p i = true := by
  intro a
  have hl : a.toList = (List.finRange n).filter p :=
    (Array.toList_filter (p := p)).trans
      (congrArg (List.filter p) (Array.toList_ofFn.trans (List.ofFn_id n)))
  have hnd : a.toList.Nodup := hl ▸ (List.nodup_finRange n).filter p
  refine ⟨hnd, by simp [hl], fun k₁ k₂ h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp
      (by simpa using h)), Finset.ext fun x => ?_⟩
  simp only [mem_image, mem_univ, true_and, Fin.exists_iff, ← Array.mem_iff_getElem,
    ← Array.mem_toList_iff, hl, List.mem_filter, List.mem_finRange, mem_filter]

omit [DecidableEq F] in
private theorem evalPolyHorner_eq {d : ℕ} (a : Vector F d) (x : F)
    (j : ℕ) (hj : j ≤ d) (acc : F) :
    evalPolyHorner a x j hj acc = acc * x ^ j + ∑ k ∈ range j, a[k]?.getD 0 * x ^ k := by
  induction j generalizing acc with
  | zero => simp [evalPolyHorner]
  | succ j ih =>
    rw [evalPolyHorner, ih, sum_range_succ, Vector.getElem?_eq_getElem hj, Option.getD_some]
    ring

omit [DecidableEq F] in
private theorem accumSuffix_getElem {n m : ℕ} (uIdx : Vector (Fin n) m)
    (uLoc pref : Vector F m) (j : ℕ) (y vj wvj : F) (r : ℕ) (hr : r ≤ m)
    (suff : F) (totals denom : Vector F m) (k : ℕ) (hk : k < m) :
    let res := accumSuffix uIdx uLoc pref j y vj wvj r hr suff totals denom
    let p := pref[k] * (∏ s ∈ Ico (k + 1) r, (y - uLoc[s]?.getD 0)) * suff
    res.totals[k] = (if k < r then totals[k] + wvj * p else totals[k]) ∧
    res.denom[k] = (if k < r ∧ uIdx[k].val = j then vj * p else denom[k]) := by
  induction r generalizing suff totals denom with
  | zero => simp [accumSuffix]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt hr) ((y - uLoc[r]) * suff) _ _
    simp only [accumSuffix] at h1 h2 ⊢
    rw [h1, h2, Vector.getElem_set]
    rcases lt_trichotomy k r with hkr | rfl | hgt
    · rw [ite_eq_left hkr, ite_eq_left (Nat.lt_succ_of_lt hkr), ite_eq_right hkr.ne',
        prod_Ico_succ_top hkr, Vector.getElem?_eq_getElem hr, Option.getD_some]
      exact ⟨by ring, by split_ifs <;> first | omega | simp_all [hkr.ne', mul_assoc, mul_left_comm]⟩
    · split_ifs <;> simp_all
    · split_ifs <;> first | omega | simp_all [hgt.ne]

omit [DecidableEq F] in
private theorem accumAll_getElem {n m : ℕ} (locVec vVec wVec : Vector F n)
    (uIdx : Vector (Fin n) m) (uLoc : Vector F m) (j : ℕ) (pref totals denom : Vector F m)
    (k : ℕ) (hk : k < m) :
    let res := accumAll (1 : F) locVec vVec wVec uIdx uLoc j pref totals denom
    let prodAt (s : ℕ) := ∏ t ∈ (range m).erase k, (locVec[s]?.getD 0 - uLoc[t]?.getD 0)
    res.totals[k] = totals[k] + ∑ s ∈ Ico j n, wVec[s]?.getD 0 * (vVec[s]?.getD 0 * prodAt s) ∧
    res.denom[k] =
      if j ≤ uIdx[k].val then vVec[uIdx[k].val] * prodAt uIdx[k].val else denom[k] := by
  fun_induction accumAll with
  | case1 j pref totals denom hj y vj pref' td ih =>
    obtain ⟨hs1, hs2⟩ := accumSuffix_getElem _ _ _ _ _ _ _ _ le_rfl 1 totals denom k hk
    dsimp only at ih ⊢
    rw [ih.1, ih.2, hs1, hs2, ite_eq_left hk, mul_one, fillPrefix_getElem le_rfl _ _ _ _ _ k hk,
      ite_eq_left (Nat.zero_le k), one_mul, Nat.Ico_zero_eq_range,
      ← prod_union (disjoint_left.mpr fun s h1 h2 => by grind),
      show range k ∪ Ico (k + 1) m = (range m).erase k from Finset.ext fun s => by grind,
      sum_eq_sum_Ico_succ_bot hj]
    simp only [Vector.getElem?_eq_getElem hj, Option.getD_some, y, vj]
    exact ⟨by ring, by split_ifs <;> first | omega | simp_all⟩
  | case2 j pref totals denom hj =>
    simp [Ico_eq_empty hj, Nat.not_le.mpr (lt_of_lt_of_le uIdx[k].isLt (Nat.le_of_not_lt hj))]

omit [DecidableEq F] in
private theorem writeRecovered_getElem {n m : ℕ} (uIdx : Vector (Fin n) m)
    (totals denom : Vector F m) (f : Fin n → F) (hnd : uIdx.toList.Nodup)
    (k : ℕ) (out : Vector F n)
    (hf : ∀ s : Fin m, k ≤ s.val → totals[s.val] / denom[s.val] = f uIdx[s.val])
    (a : ℕ) (ha : a < n) :
    (writeRecovered uIdx totals denom k out)[a] =
      if (⟨a, ha⟩ : Fin n) ∈ uIdx.toList.drop k then out[a] - f ⟨a, ha⟩ else out[a] := by
  fun_induction writeRecovered with
  | case1 k out hk i ih =>
    have hdrop : uIdx.toList.drop k = uIdx[k] :: uIdx.toList.drop (k + 1) :=
      (List.drop_eq_getElem_cons (by simpa using hk)).trans (by simp)
    simp only [ih (fun s hs => hf s (by omega)), Vector.getElem_set, hdrop, List.mem_cons]
    by_cases hia : uIdx[k] = ⟨a, ha⟩
    · simpa [i, hia, hia ▸ (List.nodup_cons.mp (hdrop ▸ hnd.drop)).1] using hf ⟨k, hk⟩ le_rfl
    · simp [Ne.symm hia, show i ≠ a from fun h => hia (Fin.ext h)]
  | case2 k _ hk => simp [List.drop_eq_nil_of_le (uIdx.length_toList ▸ Nat.le_of_not_lt hk)]

/-- Unconditional `@[csimp]` replacement of `mixedCandidate` by `mixedCandidateImpl`. -/
@[csimp] theorem mixedCandidate_eq_mixedCandidateImpl :
    @mixedCandidate = @mixedCandidateImpl := by
  funext F _ n _ loc b r E w
  unfold mixedCandidate mixedCandidateImpl
  by_cases hEr : E.card ≤ r
  · rw [ite_eq_left hEr, ite_eq_left hEr]
    extract_lets locVec wVec t scaled checks syn bm vVec
    have hbm : locateOutside loc b t E w =
        bm.map fun result => chienSearch (fun i => (loc i)⁻¹) result.conn := by
      by_cases ht : t = 0 <;> simp [locateOutside, bm, ht, syn, checks, scaled]
    rw [hbm]
    cases hres : bm with
    | none => rfl
    | some result =>
      dsimp -zeta only [Option.map_some]
      extract_lets uArr m uIdx uLoc td
      let U := E ∪ chienSearch (fun i => (loc i)⁻¹) result.conn
      let p : Fin n → Bool := fun i => decide (i ∈ E) || (decide (t ≠ 0) &&
        decide (evalPolyHorner result.conn (locVec[i.val])⁻¹ (t + 1) le_rfl 0 = 0))
      obtain ⟨hnd, hmem, hinj, himg⟩ := filter_finRange_spec p
      have hp (i : Fin n) : p i = true ↔ i ∈ U := by
        by_cases ht : t = 0
        · simp only [bm, ht, ↓reduceIte, Nat.mul_zero, boundedBerlekampMassey_eq,
            berlekampMasseyLFSR, berlekampMasseyRun, bmInitState, Nat.zero_le,
            Option.some.injEq] at hres
          simp [p, U, ht, ← hres, chienSearch]
        · simp [p, U, ht, locVec, chienSearch, evalPolyHorner_eq, sum_range,
            Vector.getElem?_eq_getElem (Fin.isLt _)]
      have hU : univ.image (fun k : Fin m => uIdx[k.val]) = U :=
        himg.trans (Finset.ext fun i => by simp [hp])
      by_cases hm : m = 0
      · rw [ite_eq_left hm]
        exact Vector.ext fun a ha => by
          rw [Vector.getElem_ofFn, recoverOn,
            ite_eq_right (hU ▸ by simp [hm] : (⟨a, ha⟩ : Fin n) ∉ U), Vector.getElem_ofFn]
      · rw [ite_eq_right hm]
        refine Vector.ext fun a ha => ?_
        rw [Vector.getElem_ofFn, recoverOn, writeRecovered_getElem uIdx td.totals td.denom
          (fun i => (∑ j, w j * (loc j ^ b * ∏ c ∈ U.erase i, (loc j - loc c))) /
            (loc i ^ b * ∏ c ∈ U.erase i, (loc i - loc c))) hnd 0 wVec (fun s _ => ?_) a ha]
        · simp only [List.drop_zero, show (⟨a, ha⟩ : Fin n) ∈ uIdx.toList ↔ ⟨a, ha⟩ ∈ U from
            (hmem _).trans (hp _), U, wVec, Vector.getElem_ofFn]
        · obtain ⟨h1, h2⟩ := accumAll_getElem locVec vVec wVec uIdx uLoc 0 _ _ _ s.val s.isLt
          have hu : Function.Injective (fun k : Fin m => uIdx[k.val]) := hinj
          have hprod (y : F) : ∏ t ∈ (range m).erase s.val, (y - uLoc[t]?.getD 0) =
              ∏ c ∈ U.erase uIdx[s.val], (y - loc c) := by
            rw [← filter_ne', prod_filter, ← Fin.prod_univ_eq_prod_range, ← hU, ← filter_ne',
              prod_filter, prod_image (fun _ _ _ _ h => hu h)]
            exact prod_congr rfl fun r _ => by simp [uLoc, locVec, hu.eq_iff, Fin.ext_iff]
          rw [h1, h2, Vector.getElem_replicate, zero_add, Nat.Ico_zero_eq_range,
            ← Fin.sum_univ_eq_sum_range, ite_eq_left (Nat.zero_le _)]
          simp [wVec, vVec, locVec, hprod]
  · rw [ite_eq_right hEr, ite_eq_right hEr]

end Cslib.Code.BerlekampMasseyBCHForney
