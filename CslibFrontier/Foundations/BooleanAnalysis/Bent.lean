/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Foundations.BooleanAnalysis.GranularDegree
import CslibFrontier.Foundations.BooleanAnalysis.Subspace
import CslibFrontier.Foundations.BooleanAnalysis.WalshHadamard
import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bent Boolean functions, constructions, duality, and Rothaus's degree bound

A Boolean function `f : (ι → Bool) → Bool` (read as `±1` via `signVal`) is *bent* if every Fourier
coefficient has magnitude `2 ^ (-|ι| / 2)` (`BitString.IsBent`)
[O'Donnell, Definition 6.26][ODonnell2014]. By Parseval's identity, bent functions exist only in
even dimension (`BitString.IsBent.even_card`) and are `2 ^ (-|ι| / 2)`-regular
(`BitString.IsBent.isFourierRegular`).

This module develops the core closure properties, constructions, duality, and `𝔽₂`-degree bound
from O'Donnell §6.3 and §6.6:

* **Direct sums** (Proposition 6.27): the XOR direct sum of two bent functions on `ι` and `κ` is
  bent on `ι ⊕ κ` (`BitString.IsBent.sum_xor`).
* **Affine and `GL_n(𝔽₂)` invariance** (Proposition 6.28): bentness is preserved under negation,
  character twists `±χ_T · f`, and invertible linear/affine changes of variables `f (M *ᵥ x + a)`
  (`BitString.IsBent.xor_const`, `BitString.IsBent.xor_parityOn`, `BitString.IsBent.xor_affine`,
  `BitString.IsBent.comp_units_mulVec_add`, `BitString.IsBent.comp_units_mulVec`).
* **Maiorana–McFarland family** (Proposition 6.29 and Exercise 6.18): for any permutation
  `π : (ι → Bool) ≃ (ι → Bool)` and arbitrary `g : (ι → Bool) → Bool`, the function
  `(x, y) ↦ ⟨x, π(y)⟩ ^^ g(y)` is bent (`BitString.isBent_maioranaMcFarland`,
  `BitString.isBent_maioranaMcFarland_id`, `BitString.isBent_dotProduct_perm_xor`).
* **Duality** (Exercise 6.17): for every bent function `f`, the normalized Fourier transform
  `γ ↦ 2 ^ (|ι| / 2) * F̂(supportEquiv γ)` is `±1`-valued, defining the dual Boolean function
  `BitString.bentDual f`, which is itself bent (`BitString.IsBent.isBent_bentDual`) and involutive
  (`BitString.IsBent.bentDual_bentDual`).
* **Rothaus's degree bound** (Exercise 6.13): every bent function on `n > 2` bits has
  `𝔽₂`-degree at most `n / 2` over every commutative ring of characteristic two
  (`BitString.IsBent.totalDegree_bitVal_le_half`).

## Relation to `DicksonSloaneBerlekampAndBent`

An existing bent-function library under
`CslibFrontier/Foundations/BooleanAnalysis/DicksonSloaneBerlekampAndBent/` (namespace
`Cslib.BooleanAnalysis.DicksonBent`) formalizes bent functions on `(Fin n → ZMod 2) → ZMod 2`
using integer Walsh sums (`boolWalshSum`, under `assert_not_exists Real`) and algebraic degree
`boolAlgDeg`, proving `DicksonBent.IsBent`, `exists_isBent_iff_even`, `DicksonBent.bentDual`,
`isBent_bentDual_and_involutive`, `isBent_and_dual_maioranaMcFarland`, `boolAlgDeg_le_of_isBent`
(`2 ≤ deg ∧ deg ≤ k`), and `mul_boolAlgDeg_bentDual_le`. The present module works natively in the
`Cslib.BitString` real-Fourier (`fourierCoeff`, `IsFourierRegular`, `totalDegree (bitVal R ∘ f)`)
framework over arbitrary finite coordinate types `ι` without introducing a `Fin n → ZMod 2`
transport layer; it adds Proposition 6.27 direct-sum closure (`IsBent.sum_xor`), Proposition 6.28
affine and `GL_n(𝔽₂)` invariance (`xor_affine`, `comp_units_mulVec`, `comp_units_mulVec_add`),
`IsBent.isFourierRegular`, and `isBent_dotProduct_fstBits_sndBits`. On the overlapping statements,
`IsBent.even_card` is the necessity half of `DicksonBent.exists_isBent_iff_even` and
`IsBent.totalDegree_bitVal_le_half` is the upper-bound half of `DicksonBent.boolAlgDeg_le_of_isBent`
(generalized here to every `[CommRing R] [CharP R 2]`).

## Main definitions

* `Cslib.BitString.IsBent`: predicate for bent Boolean functions.
* `Cslib.BitString.bentDual`: dual Boolean function of a bent function.

## Main results

* `Cslib.BitString.IsBent.even_card`, `Cslib.BitString.IsBent.isFourierRegular`,
  `Cslib.BitString.isBent_dotProduct_fstBits_sndBits`.
* `Cslib.BitString.IsBent.sum_xor` (Proposition 6.27).
* `Cslib.BitString.IsBent.xor_affine`, `Cslib.BitString.IsBent.comp_units_mulVec`,
  `Cslib.BitString.IsBent.comp_units_mulVec_add` (Proposition 6.28).
* `Cslib.BitString.isBent_maioranaMcFarland`, `Cslib.BitString.isBent_maioranaMcFarland_id`,
  `Cslib.BitString.isBent_dotProduct_perm_xor` (Proposition 6.29 and Exercise 6.18).
* `Cslib.BitString.IsBent.signVal_bentDual`, `Cslib.BitString.IsBent.fourierCoeff_signVal_bentDual`,
  `Cslib.BitString.IsBent.isBent_bentDual`, `Cslib.BitString.IsBent.bentDual_bentDual`
  (Exercise 6.17).
* `Cslib.BitString.IsBent.totalDegree_bitVal_le_half` (Exercise 6.13, Rothaus's bound).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.3, pp. 151–152, and §6.6,
  p. 165.
-/

public section

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Definition 6.26: Bent functions and basic properties -/

/-- A Boolean function `f : (ι → Bool) → Bool` (read as `±1` via `signVal`) is *bent* if every
Fourier coefficient has magnitude `1 / 2 ^ (|ι| / 2)` (which forces `|ι|` to be even)
[O'Donnell, Definition 6.26][ODonnell2014]. -/
@[expose] def IsBent (f : (ι → Bool) → Bool) : Prop :=
  ∀ S : Finset ι, |fourierCoeff (fun x => signVal (f x)) S| = 1 / (2 : ℝ) ^ (Fintype.card ι / 2)

/-- Every bent function lives on an even number of coordinates. -/
theorem IsBent.even_card {f : (ι → Bool) → Bool} (hf : IsBent f) : Even (Fintype.card ι) := by
  have hsum := sum_fourierCoeff_sq_signVal f
  have hterm (S : Finset ι) :
      fourierCoeff (fun x => signVal (f x)) S ^ 2 = (1 / (2 : ℝ) ^ (Fintype.card ι / 2)) ^ 2 := by
    rw [← sq_abs, hf S]
  simp_rw [hterm, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul] at hsum
  have hpow : (2 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ (2 * (Fintype.card ι / 2)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (Fintype.card ι / 2)) := by positivity
    rw [one_div_pow, ← pow_mul, mul_comm (Fintype.card ι / 2) 2] at hsum
    have hmul : (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ (2 * (Fintype.card ι / 2)) = 1 := by
      simpa [div_eq_mul_inv] using hsum
    exact (div_eq_one_iff_eq hpos.ne').1 hmul
  have hnat : Fintype.card ι = 2 * (Fintype.card ι / 2) := by
    have hcast : (2 : ℕ) ^ Fintype.card ι = 2 ^ (2 * (Fintype.card ι / 2)) := by
      exact_mod_cast hpow
    exact Nat.pow_right_injective (by norm_num) hcast
  exact ⟨Fintype.card ι / 2, by omega⟩

/-- Every bent function is `2 ^ (-|ι| / 2)`-regular [O'Donnell, §6.3, p. 151][ODonnell2014]. -/
theorem IsBent.isFourierRegular {f : (ι → Bool) → Bool} (hf : IsBent f) :
    IsFourierRegular (1 / (2 : ℝ) ^ (Fintype.card ι / 2)) (fun x => signVal (f x)) :=
  fun S _ => (hf S).le

/-- The inner product modulo two `IP_{2n}` is bent [O'Donnell, §6.3, p. 151][ODonnell2014]. -/
theorem isBent_dotProduct_fstBits_sndBits (n : ℕ) :
    IsBent (fun z : BitString (n + n) => fstBits z ⬝ᵥ sndBits z) := fun S => by
  rw [abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits, Fintype.card_fin, ← two_mul,
    Nat.mul_div_right n zero_lt_two]

/-- Relabelling the coordinates of a bent function by an equivalence preserves bentness. -/
private theorem IsBent.comp_arrowCongr {f : (κ → Bool) → Bool} (hf : IsBent f) (e : ι ≃ κ) :
    IsBent (fun x : ι → Bool => f (fun j => x (e.symm j))) := fun S => by
  rw [fourierCoeff_comp_arrowCongr e (fun y => signVal (f y)) S, hf, Fintype.card_congr e]

/-! ### Proposition 6.27: Direct sums of bent functions -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The character on `ι ⊕ κ` splits as the product of the characters on the left and right
preimages. -/
private theorem chi_sum_elim (S : Finset (ι ⊕ κ)) (x : ι → Bool) (y : κ → Bool) :
    chi ℝ S (Sum.elim x y) =
      chi ℝ (S.preimage Sum.inl Sum.inl_injective.injOn) x *
        chi ℝ (S.preimage Sum.inr Sum.inr_injective.injOn) y := by
  classical
  have hunion : S = (S.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl ∪
      (S.preimage Sum.inr Sum.inr_injective.injOn).map Function.Embedding.inr := by
    ext p
    cases p <;> simp
  have hdisj : Disjoint
      ((S.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl)
      ((S.preimage Sum.inr Sum.inr_injective.injOn).map Function.Embedding.inr) :=
    disjoint_left.2 fun p hp1 hp2 => by
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h⟩ := hp2
      exact Sum.inr_ne_inl h
  conv_lhs => rw [hunion]
  rw [chi_union hdisj]
  simp [chi, prod_map]

/-- **Direct sum of bent functions** [O'Donnell, Proposition 6.27][ODonnell2014]: if
`f : (ι → Bool) → Bool` and `g : (κ → Bool) → Bool` are bent, then their XOR direct sum
`z ↦ f (z ∘ Sum.inl) ^^ g (z ∘ Sum.inr)` on `ι ⊕ κ` is bent. -/
theorem IsBent.sum_xor {f : (ι → Bool) → Bool} {g : (κ → Bool) → Bool}
    (hf : IsBent f) (hg : IsBent g) :
    IsBent (fun z : ι ⊕ κ → Bool => f (z ∘ Sum.inl) ^^ g (z ∘ Sum.inr)) := fun S => by
  let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hcoeff : fourierCoeff (fun z : ι ⊕ κ → Bool => signVal (f (z ∘ Sum.inl) ^^ g (z ∘ Sum.inr)))
      S = fourierCoeff (fun x => signVal (f x)) S₁ * fourierCoeff (fun y => signVal (g y)) S₂ := by
    rw [fourierCoeff, ← Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow ι κ Bool).symm
      (fun p : (ι → Bool) × (κ → Bool) =>
        signVal (f p.fst ^^ g p.snd) * chi ℝ S (Sum.elim p.fst p.snd))
      _ (fun _ => rfl), Fintype.expect_prod_type]
    have hsplit (x : ι → Bool) (y : κ → Bool) :
        signVal (f x ^^ g y) * chi ℝ S (Sum.elim x y) =
          (signVal (f x) * chi ℝ S₁ x) * (signVal (g y) * chi ℝ S₂ y) := by
      rw [signVal_xor, chi_sum_elim]
      ring
    simp_rw [hsplit, ← mul_expect, ← expect_mul]
    rfl
  obtain ⟨m, hm⟩ := hf.even_card
  obtain ⟨k, hk⟩ := hg.even_card
  rw [hcoeff, abs_mul, hf S₁, hg S₂, Fintype.card_sum, hm, hk,
    show (m + m + (k + k)) / 2 = m + k by omega,
    show (m + m) / 2 = m by omega, show (k + k) / 2 = k by omega,
    one_div_mul_one_div, ← pow_add]

/-! ### Proposition 6.28: Affine and `GL_n(𝔽₂)` invariance of bentness -/

/-- Flipping the output bit (negating the `±1` sign) preserves bentness
[O'Donnell, Proposition 6.28][ODonnell2014]. -/
theorem IsBent.xor_const {f : (ι → Bool) → Bool} (hf : IsBent f) (b : Bool) :
    IsBent (fun x => b ^^ f x) := fun S => by
  have heq : (fun x => signVal (b ^^ f x)) = fun x => signVal b * signVal (f x) :=
    funext fun x => signVal_xor b (f x)
  rw [heq, fourierCoeff_const_mul, abs_mul, abs_signVal, one_mul, hf S]

/-- Twisting by a parity character `χ_T · f` preserves bentness
[O'Donnell, Proposition 6.28][ODonnell2014]. -/
theorem IsBent.xor_parityOn {f : (ι → Bool) → Bool} (hf : IsBent f) (T : Finset ι) :
    IsBent (fun x => parityOn T x ^^ f x) := fun S => by
  have heq : (fun x => signVal (parityOn T x ^^ f x)) = fun x => chi ℝ T x * signVal (f x) :=
    funext fun x => by rw [signVal_xor, chi_eq_signVal_parityOn]
  rw [heq, fourierCoeff_chi_mul, hf]

/-- Adding an arbitrary affine Boolean function `b ^^ parityOn T x` (multiplying `signVal ∘ f` by
`±χ_T`) preserves bentness [O'Donnell, Proposition 6.28][ODonnell2014]. -/
theorem IsBent.xor_affine {f : (ι → Bool) → Bool} (hf : IsBent f) (b : Bool) (T : Finset ι) :
    IsBent (fun x => b ^^ parityOn T x ^^ f x) := by
  simpa only [Bool.xor_assoc] using (hf.xor_parityOn T).xor_const b

/-- Composing with an invertible affine map `x ↦ M *ᵥ x + a` (`M ∈ GL_n(𝔽₂)`) preserves bentness
[O'Donnell, Proposition 6.28][ODonnell2014]. -/
theorem IsBent.comp_units_mulVec_add {f : (ι → Bool) → Bool} (hf : IsBent f)
    (M : (Matrix ι ι Bool)ˣ) (a : ι → Bool) :
    IsBent (fun x => f (M.val *ᵥ x + a)) := fun S => by
  obtain ⟨w, rfl⟩ := supportEquiv.surjective S
  rw [fourierCoeff_units_mulVec_add (fun x => signVal (f x)) M a w, abs_mul, abs_chi, one_mul, hf]

/-- Composing with an invertible linear map `x ↦ M *ᵥ x` (`M ∈ GL_n(𝔽₂)`) preserves bentness
[O'Donnell, Proposition 6.28][ODonnell2014]. -/
theorem IsBent.comp_units_mulVec {f : (ι → Bool) → Bool} (hf : IsBent f)
    (M : (Matrix ι ι Bool)ˣ) :
    IsBent (fun x => f (M.val *ᵥ x)) := by
  simpa only [add_zero] using hf.comp_units_mulVec_add M 0

/-! ### Proposition 6.29 and Exercise 6.18: Generalized Maiorana–McFarland bent functions -/

/-- **Generalized Maiorana–McFarland bent functions**
[O'Donnell, Exercise 6.18][ODonnell2014]: for any permutation `π` of `ι → Bool` and any function
`g : (ι → Bool) → Bool`, the function `(x, y) ↦ (x ⬝ᵥ π y) ^^ g y` on `ι ⊕ ι` is bent. -/
theorem isBent_maioranaMcFarland (π : (ι → Bool) ≃ (ι → Bool)) (g : (ι → Bool) → Bool) :
    IsBent (fun z : ι ⊕ ι → Bool => ((z ∘ Sum.inl) ⬝ᵥ π (z ∘ Sum.inr)) ^^ g (z ∘ Sum.inr)) :=
  fun S => by
    let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
    let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
    have hcoeff : fourierCoeff
        (fun z : ι ⊕ ι → Bool => signVal (((z ∘ Sum.inl) ⬝ᵥ π (z ∘ Sum.inr)) ^^ g (z ∘ Sum.inr)))
        S = signVal (g (π.symm (supportEquiv.symm S₁))) *
          chi ℝ S₂ (π.symm (supportEquiv.symm S₁)) / (2 : ℝ) ^ Fintype.card ι := by
      rw [fourierCoeff, ← Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow ι ι Bool).symm
        (fun p : (ι → Bool) × (ι → Bool) =>
          signVal ((p.fst ⬝ᵥ π p.snd) ^^ g p.snd) * chi ℝ S (Sum.elim p.fst p.snd))
        _ (fun _ => rfl), Fintype.expect_prod_type, expect_comm]
      have hinner (y : ι → Bool) :
          (𝔼 x : ι → Bool,
            signVal ((x ⬝ᵥ π y) ^^ g y) * chi ℝ S (Sum.elim x y)) =
            if y = π.symm (supportEquiv.symm S₁) then signVal (g y) * chi ℝ S₂ y else 0 := by
        have hstep (x : ι → Bool) :
            signVal ((x ⬝ᵥ π y) ^^ g y) * chi ℝ S (Sum.elim x y) =
              (signVal (g y) * chi ℝ S₂ y) * (chi ℝ (supportEquiv (π y)) x * chi ℝ S₁ x) := by
          rw [signVal_xor, chi_sum_elim, dotProduct_comm, signVal_dotProduct, supportEquiv_apply]
          ring
        simp_rw [hstep, ← mul_expect, expect_chi_mul_chi]
        have heq : supportEquiv (π y) = S₁ ↔ y = π.symm (supportEquiv.symm S₁) := by
          rw [← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply]
        simp only [heq]
        split_ifs <;> ring
      simp_rw [hinner]
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat, sum_ite_eq', ite_eq_left (mem_univ _)]
    rw [hcoeff, abs_div, abs_mul, abs_signVal, abs_chi, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι),
      Fintype.card_sum, ← two_mul, Nat.mul_div_right _ zero_lt_two]

/-- **Maiorana–McFarland bent functions** [O'Donnell, Proposition 6.29][ODonnell2014]: for any
`g : (ι → Bool) → Bool`, the function `(x, y) ↦ (x ⬝ᵥ y) ^^ g y` on `ι ⊕ ι` is bent. -/
theorem isBent_maioranaMcFarland_id (g : (ι → Bool) → Bool) :
    IsBent (fun z : ι ⊕ ι → Bool => ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inr)) ^^ g (z ∘ Sum.inr)) :=
  isBent_maioranaMcFarland (Equiv.refl _) g

/-- **Generalized Maiorana–McFarland bent functions on `BitString (n + n)`**
[O'Donnell, Proposition 6.29 and Exercise 6.18][ODonnell2014]: for any permutation
`π : BitString n ≃ BitString n` and any `g : BitString n → Bool`,
`z ↦ (fstBits z ⬝ᵥ π (sndBits z)) ^^ g (sndBits z)` is bent. -/
theorem isBent_dotProduct_perm_xor {n : ℕ} (π : BitString n ≃ BitString n)
    (g : BitString n → Bool) :
    IsBent (fun z : BitString (n + n) => (fstBits z ⬝ᵥ π (sndBits z)) ^^ g (sndBits z)) := by
  have h := (isBent_maioranaMcFarland π g).comp_arrowCongr finSumFinEquiv.symm
  have heq : (fun z : BitString (n + n) =>
      ((fun j => z (finSumFinEquiv j)) ∘ Sum.inl ⬝ᵥ π ((fun j => z (finSumFinEquiv j)) ∘ Sum.inr))
        ^^ g ((fun j => z (finSumFinEquiv j)) ∘ Sum.inr)) =
      fun z : BitString (n + n) => (fstBits z ⬝ᵥ π (sndBits z)) ^^ g (sndBits z) := rfl
  simpa only [Equiv.symm_symm, heq] using h

/-! ### Exercise 6.17: Dual bent functions -/

/-- The **dual Boolean function** of a bent function `f : (ι → Bool) → Bool`
[O'Donnell, Exercise 6.17][ODonnell2014], sending `γ : ι → Bool` to `true` iff
`f̂(supportEquiv γ) < 0`, so that `signVal (bentDual f γ) = 2 ^ (|ι| / 2) * f̂(supportEquiv γ)`. -/
@[expose] noncomputable def bentDual (f : (ι → Bool) → Bool) (γ : ι → Bool) : Bool :=
  decide (fourierCoeff (fun x => signVal (f x)) (supportEquiv γ) < 0)

/-- For a bent function `f`, the sign of `bentDual f` is the normalized Fourier transform
`2 ^ (|ι| / 2) * f̂` [O'Donnell, Exercise 6.17][ODonnell2014]. -/
theorem IsBent.signVal_bentDual {f : (ι → Bool) → Bool} (hf : IsBent f) (γ : ι → Bool) :
    signVal (bentDual f γ) =
      (2 : ℝ) ^ (Fintype.card ι / 2) * fourierCoeff (fun x => signVal (f x)) (supportEquiv γ) := by
  have habs := hf (supportEquiv γ)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι / 2) := by positivity
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (Fintype.card ι / 2)) |>.1 habs with
    h | h
  · have hnot : ¬fourierCoeff (fun x => signVal (f x)) (supportEquiv γ) < 0 := by
      rw [h]; exact not_lt.2 (by positivity)
    rw [bentDual, decide_eq_false hnot, signVal_false, h]
    field_simp
  · have hlt : fourierCoeff (fun x => signVal (f x)) (supportEquiv γ) < 0 := by
      rw [h]; exact neg_lt_zero.2 (by positivity)
    rw [bentDual, decide_eq_true hlt, signVal_true, h]
    field_simp

/-- The Fourier coefficient of `bentDual f` at `S` equals
`signVal (f (supportEquiv.symm S)) / 2 ^ (|ι| / 2)` [O'Donnell, Exercise 6.17][ODonnell2014]. -/
theorem IsBent.fourierCoeff_signVal_bentDual {f : (ι → Bool) → Bool} (hf : IsBent f)
    (S : Finset ι) :
    fourierCoeff (fun γ => signVal (bentDual f γ)) S =
      signVal (f (supportEquiv.symm S)) / (2 : ℝ) ^ (Fintype.card ι / 2) := by
  have hfun : (fun γ => signVal (bentDual f γ)) =
      fun γ => (2 : ℝ) ^ (Fintype.card ι / 2) *
        fourierCoeff (fun x => signVal (f x)) (univ.filter fun i => γ i = true) :=
    funext fun γ => by rw [hf.signVal_bentDual γ, supportEquiv_apply]
  obtain ⟨m, hm⟩ := hf.even_card
  rw [hfun, fourierCoeff_const_mul, fourierCoeff_fourierCoeff, hm,
    show (m + m) / 2 = m by omega, pow_add, inv_pow, ← one_div]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hsymm : (fun i => decide (i ∈ S)) = supportEquiv.symm S := rfl
  rw [hsymm]
  field_simp

/-- **Bent functions come in pairs** [O'Donnell, Exercise 6.17][ODonnell2014]: if `f` is bent, then
its dual `bentDual f` (corresponding to `2 ^ (n / 2) * f̂`) is also bent. -/
theorem IsBent.isBent_bentDual {f : (ι → Bool) → Bool} (hf : IsBent f) :
    IsBent (bentDual f) := fun S => by
  rw [hf.fourierCoeff_signVal_bentDual S, abs_div, abs_signVal,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι / 2))]

/-- Taking the bent dual twice recovers `f` [O'Donnell, Exercise 6.17][ODonnell2014]. -/
theorem IsBent.bentDual_bentDual {f : (ι → Bool) → Bool} (hf : IsBent f) :
    bentDual (bentDual f) = f := by
  funext x
  have hs := hf.isBent_bentDual.signVal_bentDual x
  rw [hf.fourierCoeff_signVal_bentDual (supportEquiv x), Equiv.symm_apply_apply] at hs
  have h2 : (2 : ℝ) ^ (Fintype.card ι / 2) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2] at hs
  cases h1 : bentDual (bentDual f) x <;> cases hfx : f x <;>
    simp_all [signVal_false, signVal_true] <;> linarith

/-! ### Exercise 6.13: Rothaus's degree bound for bent functions -/

/-- **Rothaus's bound** [O'Donnell, Exercise 6.13][ODonnell2014]: every bent Boolean function on
`n > 2` bits has `𝔽₂`-degree at most `n / 2` over every commutative ring `R` of characteristic two.
-/
theorem IsBent.totalDegree_bitVal_le_half {R : Type*} [CommRing R] [CharP R 2]
    {f : (ι → Bool) → Bool} (hf : IsBent f) (hn : 2 < Fintype.card ι) :
    totalDegree (fun x => bitVal R (f x)) ≤ Fintype.card ι / 2 := by
  obtain ⟨m, hm⟩ := hf.even_card
  have hm2 : 2 ≤ m := by omega
  have hhalf : Fintype.card ι / 2 = m := by omega
  rw [hhalf, totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hSm
  rw [subsetMobius_bitVal_eq_zero_iff]
  have hc := card_subcube_true_eq_two_pow_mul_sum_fourierCoeff f S
  have hbit_sum : ∑ T ∈ Sᶜ.powerset, fourierCoeff (fun x => bitVal ℝ (f x)) T =
      (1 - ∑ T ∈ Sᶜ.powerset, fourierCoeff (fun x => signVal (f x)) T) / 2 := by
    have hcoeff (T : Finset ι) :
        fourierCoeff (fun x => bitVal ℝ (f x)) T =
          (if T = ∅ then (1 : ℝ) else 0) / 2 - fourierCoeff (fun x => signVal (f x)) T / 2 := by
      by_cases hT : T = ∅
      · subst hT
        rw [ite_eq_left rfl, fourierCoeff_empty, fourierCoeff_empty]
        have hpt (x : ι → Bool) : bitVal ℝ (f x) = (1 - signVal (f x)) / 2 := by
          rw [signVal_eq_one_sub_two_mul_bitVal]; ring
        simp_rw [hpt]
        rw [← expect_div, expect_sub_distrib, Fintype.expect_const]
        ring
      · rw [ite_eq_right hT, zero_div, zero_sub,
          fourierCoeff_bitVal_of_nonempty f (ne_empty_iff_nonempty.1 hT), neg_div]
    simp_rw [hcoeff, sum_sub_distrib, ← sum_div, sum_ite_eq', empty_mem_powerset, ite_true]
    ring
  let s : Finset ι → ℤ := fun T => if bentDual f (supportEquiv.symm T) then -1 else 1
  have hf_eq (T : Finset ι) :
      fourierCoeff (fun x => signVal (f x)) T = (s T : ℝ) / (2 : ℝ) ^ m := by
    have hd := hf.signVal_bentDual (supportEquiv.symm T)
    rw [Equiv.apply_symm_apply, hhalf] at hd
    have hs : (s T : ℝ) = signVal (bentDual f (supportEquiv.symm T)) := by
      simp only [s]
      cases bentDual f (supportEquiv.symm T) <;> norm_num
    rw [hs, hd, mul_div_cancel_left₀ _ (by positivity)]
  rw [hbit_sum] at hc
  simp_rw [hf_eq, ← sum_div] at hc
  have h2m : (2 : ℝ) ^ #S = (2 : ℝ) ^ (#S - 1) * 2 := by
    rw [← pow_succ, show #S - 1 + 1 = #S by omega]
  have h2sm : (2 : ℝ) ^ (#S - 1) = (2 : ℝ) ^ (#S - m - 1) * (2 : ℝ) ^ m := by
    rw [← pow_add, show #S - m - 1 + m = #S - 1 by omega]
  have hcast : (#{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} : ℝ) =
      (((2 : ℤ) ^ (#S - 1) - (2 : ℤ) ^ (#S - m - 1) * ∑ T ∈ Sᶜ.powerset, s T : ℤ) : ℝ) := by
    push_cast
    rw [hc, h2m]
    have hpowm : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ (#S - 1) * 2 * ((1 - (∑ T ∈ Sᶜ.powerset, (s T : ℝ)) / (2 : ℝ) ^ m) / 2) =
        (2 : ℝ) ^ (#S - 1) - (2 : ℝ) ^ (#S - 1) / (2 : ℝ) ^ m * ∑ T ∈ Sᶜ.powerset, (s T : ℝ) by
      ring, h2sm, mul_div_cancel_right₀ _ hpowm]
  have hint : (#{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true} : ℤ) =
      (2 : ℤ) ^ (#S - 1) - (2 : ℤ) ^ (#S - m - 1) * ∑ T ∈ Sᶜ.powerset, s T := by
    exact_mod_cast hcast
  have h2a : (2 : ℤ) ∣ (2 : ℤ) ^ (#S - 1) :=
    dvd_pow_self (2 : ℤ) (by omega)
  have h2b : (2 : ℤ) ∣ (2 : ℤ) ^ (#S - m - 1) * ∑ T ∈ Sᶜ.powerset, s T := by
    by_cases hgt : m + 1 < #S
    · exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) _
    · have hSc_pos : 1 ≤ #Sᶜ := by
        have hsum_card := card_add_card_compl S
        omega
      have hcard_even : (2 : ℤ) ∣ (#Sᶜ.powerset : ℤ) := by
        rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        exact dvd_pow_self (2 : ℤ) (by omega)
      have hdiff_even : (2 : ℤ) ∣ ∑ T ∈ Sᶜ.powerset, (s T - 1) :=
        Finset.dvd_sum fun T _ => by
          simp only [s]
          split_ifs <;> decide
      have hsum_even : (2 : ℤ) ∣ ∑ T ∈ Sᶜ.powerset, s T := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hdiff_even
        simpa only [sub_add_cancel] using dvd_add hdiff_even hcard_even
      exact dvd_mul_of_dvd_right hsum_even _
  exact even_iff_two_dvd.2 (Int.ofNat_dvd.1 (hint ▸ dvd_sub h2a h2b))

end Cslib.BitString
