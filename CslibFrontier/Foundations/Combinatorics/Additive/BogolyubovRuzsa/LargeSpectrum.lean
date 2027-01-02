/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
import CslibFrontier.Foundations.BooleanAnalysis.Subspace
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large Fourier Spectra, Sharp Chang's Lemma, and Subspace Smoothing over `𝔽₂^ι`

This module provides the characteristic-2 Fourier-analytic toolkit underlying Sanders's
quasi-polynomial Bogolyubov-Ruzsa theorem and Kelley-Meka subspace density increment over
`ι → ZMod 2` (and `ι → Bool` via `Cslib.BitString.toZModSpace` and `submoduleZModIso`):

1. **Real characters and subspace finsets (`zmod2Char`, `subspaceFinset`, `fourierCoeffZMod2`,
   `convSet`, `convSubspace`)**: real-valued additive characters `(-1) ^ (r ⬝ᵥ x)` on `ι → ZMod 2`,
   bridged directly to `Cslib.BitString.chi` and `Cslib.BitString.fourierCoeff` without complex
   overhead, together with Plancherel/Parseval and subspace character annihilation.
2. **Division-free large spectra (`largeSpecZMod2`, `largeSpecBool`)**: defined without division
   as `{r | A.Nonempty ∧ γ |A| ≤ |∑ x ∈ A, (-1) ^ (r ⬝ᵥ x)|}`, empty when `A = ∅`, and bridged
   across `ι → Bool` and `ι → ZMod 2` via `toZModSpace` and `submoduleZModIso`.
3. **Sharp `𝔽₂^ι` Chang's lemma (`chang_finrank_span_largeSpec_le`,
   `chang_finrank_span_signed_le`, `chang_codim_orthogonal_largeSpec_le`)**: extends any linearly
   independent set of large-spectrum frequencies to a basis of `ι → ZMod 2`, transports Fourier
   coefficients via `Cslib.BitString.fourierCoeff_units_mulVec_add`, and applies the sharp
   Level-1 inequalities `Cslib.BitString.levelWeight_one_le_of_mem_Icc` (for `[0, 1]`-valued
   functions, yielding the sharp constant `2 ln(1 / α) / γ²`) and
   `Cslib.BitString.levelWeight_one_le_two_mul_sq_mul_log_two_div` (for `[-1, 1]`-valued
   functions, yielding `2 ln(2 / 𝔼 |f|) / γ²`).
4. **Fourier subspace-smoothing annihilation (`expect_conv_subspace_fourier_diff_le`)**:
   whenever `largeSpecZMod2 X γ ⊆ Vᗮ`, convolving `f * μ_A * μ_X^(k)` with `μ_V` perturbs its
   inner product against `μ_A` by at most `(𝔼 |f|) γ^k / α`.
5. **Characteristic-2 `4A` pigeonhole containment
   (`subspace_subset_four_nsmul_of_coset_density_gt_half`)**: if a coset `b + V` meets `2 • A`
   in density `ρ > 1 / 2`, then `V ⊆ 4 • A` and every `v ∈ V` has at least `(2 ρ - 1) |V|`
   representations as a sum of two elements of `2 • A`.

## Main definitions

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.subspaceFinset`: finite carrier of a `ZMod 2`
  subspace of `ι → ZMod 2`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.zmod2Char`: real additive character
  `(-1) ^ (r ⬝ᵥ x)` on `ι → ZMod 2`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.convSet`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.convSubspace`: uniform-measure convolution by a
  finite set or subspace.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.fourierCoeffZMod2`: real Fourier coefficient on
  `ι → ZMod 2`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.largeSpecZMod2`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.largeSpecBool`: division-free large spectra on
  `ι → ZMod 2` and `ι → Bool`.

## Main results

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.chang_finrank_span_largeSpec_le`: sharp `𝔽₂^ι`
  Chang's lemma `finrank(span(largeSpecZMod2 A γ)) ≤ 2 ln(1 / α) / γ²`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.chang_finrank_span_signed_le`: signed `[-1, 1]`
  Chang bound `finrank(span R) ≤ 2 ln(2 / 𝔼 |f|) / γ²`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.chang_codim_orthogonal_largeSpec_le`: dual
  codimension bound `codim(largeSpec^⊥) ≤ 2 ln(1 / α) / γ²`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.expect_conv_subspace_fourier_diff_le`: Fourier
  subspace-smoothing annihilation bound `(𝔼 |f|) γ^k / α`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.subspace_subset_four_nsmul_of_coset_density_gt_half`
  proves characteristic-2 `4A` pigeonhole containment with `(2 ρ - 1) |V|` representations.

## References

* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113(3):399-419 (2002).
* T. Sanders, *On the Bogolyubov-Ruzsa lemma*, Analysis & PDE 5(3):627-655 (2012), Lemma A.4 and
  Appendix A (arXiv:1011.0107v2).
* S. Lovett, *An Exposition of Sanders' Quasi-Polynomial Freiman-Ruzsa Theorem*, Theory of
  Computing Graduate Surveys 6:1-14 (2015), Theorem 5.1 and Section 5.
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [R. Impagliazzo, C. Moore, A. Russell, *An Entropic Proof of Chang's
  Inequality*][ImpagliazzoMooreRussell2014]
* Directly reuses in-repo foundational modules by Samuel Schlesinger (`LowDegreeTailAndLevelOne`,
  `Fourier`, `Expect`, `ZModTwo`, `Support/Equiv`), Vincent Liew (`Subspace`, `LevelWeight`), and
  Christian Reitwiessner and Samuel Schlesinger (`ZModSpace`, `DotProductOrthogonal`).
-/

public section

namespace Cslib.Combinatorics.Additive.BogolyubovRuzsa

open Finset Matrix Module Cslib.BitString
open scoped BigOperators Pointwise

/-! ### Subspace finsets and real characters over `𝔽₂^ι` -/

section Char

variable {ι : Type*} [Fintype ι]

/-- Membership in the dot-product orthogonal complement of `span R` is orthogonality to every
generator `r ∈ R`. -/
@[scoped grind =]
theorem mem_orthogonal_span_finset {R : Finset (ι → ZMod 2)} {x : ι → ZMod 2} :
    x ∈ Cslib.BitString.orthogonal (Submodule.span (ZMod 2) (R : Set (ι → ZMod 2))) ↔
      ∀ r ∈ R, r ⬝ᵥ x = 0 := by
  simp only [Cslib.BitString.mem_orthogonal]
  refine ⟨fun h r hr => h r (Submodule.subset_span hr), fun h y hy => ?_⟩
  rw [Submodule.mem_span_finset] at hy
  obtain ⟨c, _, rfl⟩ := hy
  rw [sum_dotProduct]
  exact Finset.sum_eq_zero fun r hr => by rw [smul_dotProduct, h r hr, smul_zero]

/-- Real additive character `(-1) ^ (r ⬝ᵥ x)` on `ι → ZMod 2`. -/
def zmod2Char (r x : ι → ZMod 2) : ℝ :=
  Cslib.BitString.signVal (Cslib.BitString.bitEquiv (r ⬝ᵥ x))

/-- Defining equation for `zmod2Char`. -/
theorem zmod2Char_apply (r x : ι → ZMod 2) :
    zmod2Char r x = Cslib.BitString.signVal (Cslib.BitString.bitEquiv (r ⬝ᵥ x)) := by
  rfl

/-- Symmetry of `zmod2Char` in frequency and evaluation point. -/
theorem zmod2Char_comm (r x : ι → ZMod 2) : zmod2Char r x = zmod2Char x r := by
  rw [zmod2Char_apply, zmod2Char_apply, dotProduct_comm]

/-- The trivial character evaluates to `1`. -/
@[simp, scoped grind =]
theorem zmod2Char_zero_left (x : ι → ZMod 2) : zmod2Char 0 x = 1 := by
  simp [zmod2Char_apply, Bool.zero_eq_false]

/-- Every character evaluates to `1` at `0`. -/
@[simp, scoped grind =]
theorem zmod2Char_zero_right (r : ι → ZMod 2) : zmod2Char r 0 = 1 := by
  simp [zmod2Char_apply, Bool.zero_eq_false]

/-- Every character has absolute value `1`. -/
@[simp, scoped grind =]
theorem abs_zmod2Char (r x : ι → ZMod 2) : |zmod2Char r x| = 1 := by
  exact Cslib.BitString.abs_signVal _

/-- Every real characteristic-2 character squares to `1`. -/
@[simp, scoped grind =]
theorem zmod2Char_mul_self (r x : ι → ZMod 2) : zmod2Char r x * zmod2Char r x = 1 := by
  exact Cslib.BitString.signVal_mul_self _

/-- Additivity of `zmod2Char` in its second argument. -/
theorem zmod2Char_add_right (r x y : ι → ZMod 2) :
    zmod2Char r (x + y) = zmod2Char r x * zmod2Char r y := by
  rw [zmod2Char_apply, dotProduct_add, Cslib.BitString.signVal_bitEquiv_add]
  rfl

/-- Additivity of `zmod2Char` in its first argument. -/
theorem zmod2Char_add_left (r s x : ι → ZMod 2) :
    zmod2Char (r + s) x = zmod2Char r x * zmod2Char s x := by
  rw [zmod2Char_comm, zmod2Char_add_right, zmod2Char_comm x r, zmod2Char_comm x s]

/-- Bridge between `zmod2Char` on `ι → ZMod 2` and `Cslib.BitString.chi` on `ι → Bool`. -/
@[simp, scoped grind =]
theorem zmod2Char_toZModSpace [DecidableEq ι] (w x : ι → Bool) :
    zmod2Char (toZModSpace ι w) (toZModSpace ι x) =
      Cslib.BitString.chi ℝ (Cslib.BitString.supportEquiv w) x := by
  rw [zmod2Char_apply, toZModSpace_dotProduct, bitEquiv.apply_symm_apply,
    Cslib.BitString.signVal_dotProduct, Cslib.BitString.supportEquiv_apply]

/-- Bridge evaluating `zmod2Char r` on `toZModSpace ι x`. -/
theorem zmod2Char_toZModSpace_right [DecidableEq ι] (r : ι → ZMod 2) (x : ι → Bool) :
    zmod2Char r (toZModSpace ι x) =
      Cslib.BitString.chi ℝ (Cslib.BitString.supportEquiv ((toZModSpace ι).symm r)) x := by
  simpa only [(toZModSpace ι).apply_symm_apply] using
    zmod2Char_toZModSpace ((toZModSpace ι).symm r) x

end Char

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- The finite carrier of a `ZMod 2`-subspace `W ≤ ι → ZMod 2` as a `Finset`. -/
noncomputable def subspaceFinset (W : Submodule (ZMod 2) (ι → ZMod 2)) : Finset (ι → ZMod 2) :=
  Finset.univ.filter (· ∈ W)

/-- Defining filter characterization of `subspaceFinset`. -/
theorem subspaceFinset_eq_filter (W : Submodule (ZMod 2) (ι → ZMod 2))
    [DecidablePred (· ∈ W)] :
    subspaceFinset W = Finset.univ.filter (· ∈ W) := by
  ext x
  simp [subspaceFinset]

/-- Membership in `subspaceFinset W` is membership in `W`. -/
@[simp, scoped grind =]
theorem mem_subspaceFinset {W : Submodule (ZMod 2) (ι → ZMod 2)} {x : ι → ZMod 2} :
    x ∈ subspaceFinset W ↔ x ∈ W := by
  classical
  simp [subspaceFinset]

/-- Every subspace finset contains `0` and is therefore nonempty. -/
theorem subspaceFinset_nonempty (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    (subspaceFinset W).Nonempty :=
  ⟨0, mem_subspaceFinset.mpr W.zero_mem⟩

/-- A `ZMod 2`-subspace `W` has `2 ^ finrank (ZMod 2) W` elements. -/
@[simp, scoped grind =]
theorem card_subspaceFinset (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    (subspaceFinset W).card = 2 ^ Module.finrank (ZMod 2) W := by
  classical
  have hcard : (subspaceFinset W).card = Nat.card W := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hcard, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- Monotonicity of `subspaceFinset` with respect to submodule inclusion. -/
theorem subspaceFinset_mono {W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)} (h : W₁ ≤ W₂) :
    subspaceFinset W₁ ⊆ subspaceFinset W₂ := fun _ hx =>
  mem_subspaceFinset.mpr (h (mem_subspaceFinset.mp hx))

/-- Averaging `zmod2Char r` over a subspace `W` detects membership of `r` in `Wᗮ`. -/
theorem expect_zmod2Char_subspace (W : Submodule (ZMod 2) (ι → ZMod 2)) (r : ι → ZMod 2)
    [Decidable (r ∈ Cslib.BitString.orthogonal W)] :
    𝔼 x ∈ subspaceFinset W, zmod2Char r x =
      if r ∈ Cslib.BitString.orthogonal W then 1 else 0 := by
  split_ifs with hr
  · refine (Finset.expect_congr rfl fun x hx => ?_).trans
      (Finset.expect_const (subspaceFinset_nonempty W) (1 : ℝ))
    rw [zmod2Char_apply, dotProduct_comm, Cslib.BitString.mem_orthogonal.mp hr x
      (mem_subspaceFinset.mp hx), map_zero, Bool.zero_eq_false, signVal_false]
  · rw [Cslib.BitString.mem_orthogonal] at hr
    push Not at hr
    obtain ⟨y, hyW, hry⟩ := hr
    have hneg : zmod2Char r y = -1 := by
      rw [zmod2Char_apply, dotProduct_comm, ZMod.eq_one_of_ne_zero hry]
      simp [bitEquiv]
    have hshift : 𝔼 x ∈ subspaceFinset W, zmod2Char r x =
        𝔼 x ∈ subspaceFinset W, zmod2Char r (x + y) := by
      have hadd (x : ι → ZMod 2) : x + y + y = x := by
        funext i
        have := CharTwo.add_self_eq_zero (y i)
        simp only [Pi.add_apply, add_assoc, this, add_zero]
      refine Finset.expect_nbij' (· + y) (· + y) ?_ ?_ (fun x _ => hadd x) (fun x _ => hadd x)
        fun x _ => (congrArg (zmod2Char r) (hadd x)).symm
      · exact fun x hx => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hx) hyW)
      · exact fun x hx => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hx) hyW)
    simp_rw [zmod2Char_add_right, hneg, mul_neg_one, Finset.expect_neg_distrib] at hshift
    linarith

end Basic

/-! ### Convolution and real Fourier transform on `ι → ZMod 2` -/

section Convolution

variable {ι : Type*}

/-- Convolution of `f : (ι → ZMod 2) → ℝ` with the uniform probability measure on a finite set `S`.
-/
noncomputable def convSet (S : Finset (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ)
    (x : ι → ZMod 2) : ℝ :=
  𝔼 s ∈ S, f (x + s)

/-- Defining equation for `convSet`. -/
theorem convSet_apply (S : Finset (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    convSet S f x = 𝔼 s ∈ S, f (x + s) := by
  rfl

/-- In characteristic 2, `convSet S f x` agrees with subtraction-form convolution
`𝔼 s ∈ S, f (x - s)`. -/
theorem convSet_eq_sub (S : Finset (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    convSet S f x = 𝔼 s ∈ S, f (x - s) := by
  refine Finset.expect_congr rfl fun s _ => congrArg f ?_
  funext i
  exact (CharTwo.sub_eq_add (x i) (s i)).symm

/-- `convSet` operators commute on `ι → ZMod 2`. -/
theorem convSet_comm (S T : Finset (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) :
    convSet S (convSet T f) = convSet T (convSet S f) := by
  funext x
  simp only [convSet_apply]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ => by rw [add_right_comm]

/-- Iterating `convSet X` `k` times averages over `k`-tuples in `X^k`. -/
theorem convSet_iterate_eq_expect_piFinset (X : Finset (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) :
    ∀ k x, (convSet X)^[k] f x =
      𝔼 t ∈ Fintype.piFinset (fun _ : Fin k => X), f (x + ∑ i, t i)
  | 0, x => by
    have hpi : Fintype.piFinset (fun _ : Fin 0 => X) = {Fin.elim0} := by
      ext t
      simp [funext_iff]
    rw [Function.iterate_zero_apply, hpi, Finset.expect_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
  | k + 1, x => by
    rw [Function.iterate_succ_apply', convSet_apply]
    simp_rw [convSet_iterate_eq_expect_piFinset X f k]
    let e : (ι → ZMod 2) × (Fin k → ι → ZMod 2) ≃ (Fin (k + 1) → ι → ZMod 2) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => ι → ZMod 2)
    have hmap : Fintype.piFinset (fun _ : Fin (k + 1) => X) =
        (X ×ˢ Fintype.piFinset (fun _ : Fin k => X)).map e.toEmbedding := by
      ext t
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding]
      refine ⟨fun ht => ⟨(t 0, Fin.tail t), ⟨ht 0, fun i => ht i.succ⟩, Fin.cons_self_tail t⟩, ?_⟩
      rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ i
      exact Fin.cases ha hu i
    conv_rhs =>
      rw [hmap, Finset.expect_eq_sum_div_card, Finset.card_map, Finset.sum_map,
        ← Finset.expect_eq_sum_div_card, Finset.expect_product]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun u _ => ?_
    simp only [e, Equiv.coe_toEmbedding, Fin.consEquiv_apply, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, add_assoc]

end Convolution

section FourierZMod2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Convolution of `f : (ι → ZMod 2) → ℝ` with the uniform probability measure on a subspace `V`.
-/
noncomputable def convSubspace (V : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  convSet (subspaceFinset V) f x

/-- Defining equation for `convSubspace`. -/
@[simp, scoped grind =]
theorem convSubspace_apply (V : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    convSubspace V f x = 𝔼 v ∈ subspaceFinset V, f (x + v) := by
  rfl

/-- Real Fourier coefficient `f̂(r) = 𝔼 x, f x * (-1) ^ (r ⬝ᵥ x)` on `ι → ZMod 2`. -/
noncomputable def fourierCoeffZMod2 (f : (ι → ZMod 2) → ℝ) (r : ι → ZMod 2) : ℝ :=
  𝔼 x : ι → ZMod 2, f x * zmod2Char r x

/-- Defining equation for `fourierCoeffZMod2`. -/
theorem fourierCoeffZMod2_apply (f : (ι → ZMod 2) → ℝ) (r : ι → ZMod 2) :
    fourierCoeffZMod2 f r = 𝔼 x : ι → ZMod 2, f x * zmod2Char r x := by
  rfl

/-- Transport between `fourierCoeffZMod2` and `Cslib.BitString.fourierCoeff` along `toZModSpace`.
-/
theorem fourierCoeffZMod2_eq_bool (f : (ι → ZMod 2) → ℝ) (r : ι → ZMod 2) :
    fourierCoeffZMod2 f r =
      Cslib.BitString.fourierCoeff (fun x => f (toZModSpace ι x))
        (Cslib.BitString.supportEquiv ((toZModSpace ι).symm r)) := by
  rw [fourierCoeffZMod2_apply, Cslib.BitString.fourierCoeff]
  exact (Fintype.expect_equiv (toZModSpace ι).toEquiv
    (fun x => f (toZModSpace ι x) *
      Cslib.BitString.chi ℝ (Cslib.BitString.supportEquiv ((toZModSpace ι).symm r)) x)
    (fun x => f x * zmod2Char r x) fun x => by
      simp only [LinearEquiv.coe_toEquiv, zmod2Char_toZModSpace_right]).symm

/-- Every Fourier coefficient on `ι → ZMod 2` is bounded by the `L¹` norm `𝔼 x, |f x|`. -/
theorem abs_fourierCoeffZMod2_le_expect_abs (f : (ι → ZMod 2) → ℝ) (r : ι → ZMod 2) :
    |fourierCoeffZMod2 f r| ≤ 𝔼 x : ι → ZMod 2, |f x| := by
  classical
  rw [fourierCoeffZMod2_eq_bool]
  refine (Cslib.BitString.abs_fourierCoeff_le_expect_abs _ _).trans_eq ?_
  exact Fintype.expect_equiv (toZModSpace ι).toEquiv _ _ fun _ => rfl

/-- **Plancherel's identity** for real functions on `ι → ZMod 2`. -/
theorem expect_mul_eq_sum_fourierCoeffZMod2 (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x : ι → ZMod 2, f x * g x =
      ∑ r : ι → ZMod 2, fourierCoeffZMod2 f r * fourierCoeffZMod2 g r := by
  classical
  have hlhs : 𝔼 x : ι → ZMod 2, f x * g x =
      𝔼 x : ι → Bool, f (toZModSpace ι x) * g (toZModSpace ι x) :=
    (Fintype.expect_equiv (toZModSpace ι).toEquiv _ _ fun _ => rfl).symm
  rw [hlhs, Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul]
  let e : Finset ι ≃ (ι → ZMod 2) := supportEquiv.symm.trans (toZModSpace ι).toEquiv
  exact Fintype.sum_equiv e _ _ fun S => by
    simp only [e, Equiv.trans_apply, LinearEquiv.coe_toEquiv, fourierCoeffZMod2_eq_bool,
      (toZModSpace ι).symm_apply_apply, Equiv.apply_symm_apply]

/-- **Parseval's identity** for real functions on `ι → ZMod 2`. -/
theorem expect_sq_eq_sum_fourierCoeffZMod2_sq (f : (ι → ZMod 2) → ℝ) :
    𝔼 x : ι → ZMod 2, f x ^ 2 = ∑ r : ι → ZMod 2, fourierCoeffZMod2 f r ^ 2 := by
  simpa only [sq] using expect_mul_eq_sum_fourierCoeffZMod2 f f

/-- Fourier transform of convolution with the uniform measure on `S`. -/
theorem fourierCoeffZMod2_convSet (S : Finset (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ)
    (r : ι → ZMod 2) :
    fourierCoeffZMod2 (convSet S f) r =
      (𝔼 s ∈ S, zmod2Char r s) * fourierCoeffZMod2 f r := by
  rw [fourierCoeffZMod2_apply]
  simp_rw [convSet_apply, Finset.expect_mul]
  rw [Finset.expect_comm]
  have hshift (s : ι → ZMod 2) :
      𝔼 x : ι → ZMod 2, f (x + s) * zmod2Char r x = zmod2Char r s * fourierCoeffZMod2 f r := by
    rw [fourierCoeffZMod2_apply, Finset.mul_expect]
    refine Fintype.expect_equiv (Equiv.addRight s) _ _ fun x => ?_
    rw [Equiv.coe_addRight, zmod2Char_add_right]
    have hsq : zmod2Char r s * zmod2Char r s = 1 := zmod2Char_mul_self r s
    calc f (x + s) * zmod2Char r x
        = f (x + s) * (zmod2Char r x * (zmod2Char r s * zmod2Char r s)) := by rw [hsq, mul_one]
      _ = zmod2Char r s * (f (x + s) * (zmod2Char r x * zmod2Char r s)) := by ring
  simp_rw [hshift]

/-- Fourier transform of `k`-fold iterated convolution by `S`. -/
theorem fourierCoeffZMod2_convSet_iterate (S : Finset (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ)
    (r : ι → ZMod 2) :
    ∀ k : ℕ, fourierCoeffZMod2 ((convSet S)^[k] f) r =
      (𝔼 s ∈ S, zmod2Char r s) ^ k * fourierCoeffZMod2 f r
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', fourierCoeffZMod2_convSet,
      fourierCoeffZMod2_convSet_iterate S f r k, pow_succ', mul_assoc]

/-- Convolving with a subspace `V` projects the Fourier spectrum onto `Vᗮ`. -/
theorem fourierCoeffZMod2_convSubspace (V : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) (r : ι → ZMod 2)
    [Decidable (r ∈ Cslib.BitString.orthogonal V)] :
    fourierCoeffZMod2 (convSubspace V f) r =
      if r ∈ Cslib.BitString.orthogonal V then fourierCoeffZMod2 f r else 0 := by
  have heq : convSubspace V f = convSet (subspaceFinset V) f := funext fun _ => rfl
  rw [heq, fourierCoeffZMod2_convSet, expect_zmod2Char_subspace]
  split_ifs <;> simp

end FourierZMod2

/-! ### Division-free large spectra on `ι → ZMod 2` and `ι → Bool` -/

section LargeSpec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- Division-free `γ`-large Fourier spectrum of `A ⊆ ι → ZMod 2`:
`{r | A.Nonempty ∧ γ * |A| ≤ |∑ x ∈ A, (-1) ^ (r ⬝ᵥ x)|}`. Empty when `A = ∅`. -/
noncomputable def largeSpecZMod2 (A : Finset (ι → ZMod 2)) (γ : ℝ) : Finset (ι → ZMod 2) :=
  Finset.univ.filter fun r => A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, zmod2Char r x|

/-- Defining filter equation for `largeSpecZMod2`. -/
theorem largeSpecZMod2_eq_filter (A : Finset (ι → ZMod 2)) (γ : ℝ)
    [DecidablePred fun r => A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, zmod2Char r x|] :
    largeSpecZMod2 A γ =
      Finset.univ.filter fun r => A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, zmod2Char r x| := by
  ext r
  simp only [largeSpecZMod2, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `largeSpecZMod2`. -/
@[simp, scoped grind =]
theorem mem_largeSpecZMod2 {A : Finset (ι → ZMod 2)} {γ : ℝ} {r : ι → ZMod 2} :
    r ∈ largeSpecZMod2 A γ ↔ A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, zmod2Char r x| := by
  classical
  simp only [largeSpecZMod2, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The large spectrum of the empty set is empty for every threshold `γ`. -/
@[simp, scoped grind =]
theorem largeSpecZMod2_empty (γ : ℝ) : largeSpecZMod2 (∅ : Finset (ι → ZMod 2)) γ = ∅ := by
  ext r
  simp

/-- Raising the threshold `γ` shrinks `largeSpecZMod2`. -/
theorem largeSpecZMod2_anti (A : Finset (ι → ZMod 2)) {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    largeSpecZMod2 A γ₂ ⊆ largeSpecZMod2 A γ₁ := fun r hr => by
  rw [mem_largeSpecZMod2] at hr ⊢
  exact ⟨hr.1, (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hr.2⟩

/-- For nonempty `A`, `r ∈ largeSpecZMod2 A γ` iff `γ ≤ |𝔼 x ∈ A, (-1) ^ (r ⬝ᵥ x)|`. -/
theorem mem_largeSpecZMod2_iff_abs_expect {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {γ : ℝ} {r : ι → ZMod 2} :
    r ∈ largeSpecZMod2 A γ ↔ γ ≤ |𝔼 x ∈ A, zmod2Char r x| := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [mem_largeSpecZMod2, and_iff_right hA, Finset.expect_eq_sum_div_card, abs_div,
    abs_of_pos hpos, le_div_iff₀ hpos]

/-- The zero frequency lies in `largeSpecZMod2 A γ` iff `A` is nonempty and `γ ≤ 1`. -/
theorem zero_mem_largeSpecZMod2_iff {A : Finset (ι → ZMod 2)} {γ : ℝ} :
    (0 : ι → ZMod 2) ∈ largeSpecZMod2 A γ ↔ A.Nonempty ∧ γ ≤ 1 := by
  rw [mem_largeSpecZMod2]
  refine and_congr_right fun hA => ?_
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  simp only [zmod2Char_zero_left, Finset.sum_const, nsmul_eq_mul, mul_one, abs_of_pos hpos]
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

open scoped Classical in
/-- Division-free `γ`-large Fourier spectrum of `A ⊆ ι → Bool`:
`{w | A.Nonempty ∧ γ * |A| ≤ |∑ x ∈ A, χ_{supp w}(x)|}`. Empty when `A = ∅`. -/
noncomputable def largeSpecBool (A : Finset (ι → Bool)) (γ : ℝ) :
    Finset (ι → Bool) :=
  Finset.univ.filter fun w =>
    A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, Cslib.BitString.chi ℝ (supportEquiv w) x|

/-- Defining filter equation for `largeSpecBool`. -/
theorem largeSpecBool_eq_filter (A : Finset (ι → Bool)) (γ : ℝ)
    [DecidablePred fun w =>
      A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, Cslib.BitString.chi ℝ (supportEquiv w) x|] :
    largeSpecBool A γ = Finset.univ.filter fun w =>
      A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, Cslib.BitString.chi ℝ (supportEquiv w) x| := by
  ext w
  simp only [largeSpecBool, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `largeSpecBool`. -/
@[simp, scoped grind =]
theorem mem_largeSpecBool {A : Finset (ι → Bool)} {γ : ℝ} {w : ι → Bool} :
    w ∈ largeSpecBool A γ ↔
      A.Nonempty ∧ γ * (A.card : ℝ) ≤ |∑ x ∈ A, Cslib.BitString.chi ℝ (supportEquiv w) x| := by
  classical
  simp only [largeSpecBool, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The large spectrum of the empty Boolean set is empty. -/
@[simp, scoped grind =]
theorem largeSpecBool_empty (γ : ℝ) :
    largeSpecBool (∅ : Finset (ι → Bool)) γ = ∅ := by
  ext w
  simp

/-- Transport of `largeSpecBool` to `largeSpecZMod2` along `Cslib.BitString.toZModSpace`. -/
theorem largeSpecBool_map_toZModSpace (A : Finset (ι → Bool)) (γ : ℝ) :
    (largeSpecBool A γ).map (toZModSpace ι).toEquiv.toEmbedding =
      largeSpecZMod2 (A.map (toZModSpace ι).toEquiv.toEmbedding) γ := by
  ext r
  obtain ⟨w, rfl⟩ := (toZModSpace ι).surjective r
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, mem_largeSpecBool, mem_largeSpecZMod2,
    Finset.map_nonempty, Finset.card_map, Finset.sum_map, zmod2Char_toZModSpace]

/-- `submoduleZModIso` transports the `Bool`-span of `largeSpecBool A γ` to the `ZMod 2`-span of
`largeSpecZMod2`. -/
theorem submoduleZModIso_span_largeSpecBool (A : Finset (ι → Bool)) (γ : ℝ) :
    submoduleZModIso ι (Submodule.span Bool (largeSpecBool A γ : Set (ι → Bool))) =
      Submodule.span (ZMod 2)
        (largeSpecZMod2 (A.map (toZModSpace ι).toEquiv.toEmbedding) γ : Set (ι → ZMod 2)) := by
  rw [submoduleZModIso_span, ← largeSpecBool_map_toZModSpace, Finset.coe_map]
  rfl

end LargeSpec

/-! ### Sharp `𝔽₂^ι` Chang's lemma via `GL(𝔽₂^ι)` basis change and Level-1 inequalities -/

section Chang

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any linearly independent `t : Finset (ι → ZMod 2)` can be placed into the degree-1 Fourier
spectrum of `x ↦ f (U.val *ᵥ x)` for some invertible Boolean matrix `U : (Matrix ι ι Bool)ˣ`. -/
private theorem exists_units_sum_sq_le_levelWeight_one (f : (ι → Bool) → ℝ)
    (t : Finset (ι → ZMod 2))
    (ht : LinearIndependent (ZMod 2) (Subtype.val : t → ι → ZMod 2)) :
    ∃ U : (Matrix ι ι Bool)ˣ,
      ∑ r ∈ t, Cslib.BitString.fourierCoeff f (supportEquiv ((toZModSpace ι).symm r)) ^ 2 ≤
        Cslib.BitString.levelWeight 1 (fun x => f (U.val *ᵥ x)) := by
  classical
  let s : Set (ι → ZMod 2) := (t : Set (ι → ZMod 2))
  have hs_li : LinearIndepOn (ZMod 2) id s := ht
  let B₀ : Module.Basis (hs_li.extend (Set.subset_univ s)) (ZMod 2) (ι → ZMod 2) :=
    Module.Basis.extend hs_li
  have hcard : Fintype.card (hs_li.extend (Set.subset_univ s)) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis B₀, Module.finrank_fintype_fun_eq_card]
  let b : Module.Basis ι (ZMod 2) (ι → ZMod 2) := B₀.reindex (Fintype.equivOfCardEq hcard)
  let e : t → ι := fun r =>
    Fintype.equivOfCardEq hcard ⟨r.val, Module.Basis.subset_extend hs_li r.property⟩
  have he_inj : Function.Injective e := fun r₁ r₂ h =>
    Subtype.ext (Subtype.mk.inj ((Fintype.equivOfCardEq hcard).injective h))
  have hb_e (r : t) : b (e r) = r.val := by simp [b, B₀, e]
  let std := Pi.basisFun (ZMod 2) ι
  let P : Matrix ι ι (ZMod 2) := (std.toMatrix b)ᵀ
  let Q : Matrix ι ι (ZMod 2) := (b.toMatrix std)ᵀ
  have hQP : Q * P = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have hPQ : P * Q = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  let φ := bitEquiv.toRingHom.mapMatrix (m := ι)
  let U : (Matrix ι ι Bool)ˣ :=
    ⟨φ Q, φ P, by rw [← map_mul, hQP, map_one], by rw [← map_mul, hPQ, map_one]⟩
  refine ⟨U, ?_⟩
  have hrow (i : ι) : Pi.single i true ᵥ* U.inv = (toZModSpace ι).symm (b i) := by
    funext k
    change (Pi.single i (1 : Bool) ᵥ* φ P) k = bitEquiv (b i k)
    simp [Matrix.vecMul, dotProduct, φ, P, std, Module.Basis.toMatrix_apply, Pi.single_apply]
  have hfc (i : ι) :
      Cslib.BitString.fourierCoeff (fun x => f (U.val *ᵥ x)) {i} =
        Cslib.BitString.fourierCoeff f (supportEquiv ((toZModSpace ι).symm (b i))) := by
    have hsing : supportEquiv (Pi.single i true) = ({i} : Finset ι) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    simpa only [add_zero, hsing, chi_zero, one_mul, hrow] using
      Cslib.BitString.fourierCoeff_units_mulVec_add f U 0 (Pi.single i true)
  rw [Cslib.BitString.levelWeight_one]
  calc ∑ r ∈ t, Cslib.BitString.fourierCoeff f (supportEquiv ((toZModSpace ι).symm r)) ^ 2
      = ∑ r : t, Cslib.BitString.fourierCoeff (fun x => f (U.val *ᵥ x)) {e r} ^ 2 := by
        rw [← Finset.sum_coe_sort t]
        exact Finset.sum_congr rfl fun r _ => by rw [hfc (e r), hb_e r]
    _ = ∑ i ∈ Finset.univ.image e,
          Cslib.BitString.fourierCoeff (fun x => f (U.val *ᵥ x)) {i} ^ 2 :=
        (Finset.sum_image (f := fun i =>
          Cslib.BitString.fourierCoeff (fun x => f (U.val *ᵥ x)) {i} ^ 2)
          fun _ _ _ _ h => he_inj h).symm
    _ ≤ ∑ i : ι, Cslib.BitString.fourierCoeff (fun x => f (U.val *ᵥ x)) {i} ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- Invertible linear maps preserve uniform expectations on `ι → Bool`. -/
private theorem expect_units_mulVec (U : (Matrix ι ι Bool)ˣ) (f : (ι → Bool) → ℝ) :
    𝔼 x : ι → Bool, f (U.val *ᵥ x) = 𝔼 x : ι → Bool, f x := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun x => U.val *ᵥ x, fun x => U.inv *ᵥ x,
     fun x => by dsimp only; rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec],
     fun x => by dsimp only; rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]⟩
  exact Fintype.expect_equiv e _ _ fun _ => rfl

/-- **Sharp quadratic Chang inequality for `[0, 1]`-valued functions on `ι → ZMod 2`**: for any
`[0, 1]`-valued `g` and any linearly independent `t : Finset (ι → ZMod 2)`,
`∑ r ∈ t, ĝ(r)² ≤ 2 (𝔼 g)² ln(1 / 𝔼 g)`. -/
theorem sum_fourierCoeffZMod2_sq_le_of_linearIndependent_Icc {g : (ι → ZMod 2) → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {t : Finset (ι → ZMod 2)}
    (ht : LinearIndependent (ZMod 2) (Subtype.val : t → ι → ZMod 2)) :
    ∑ r ∈ t, fourierCoeffZMod2 g r ^ 2 ≤
      2 * (𝔼 x : ι → ZMod 2, g x) ^ 2 * Real.log (𝔼 x : ι → ZMod 2, g x)⁻¹ := by
  classical
  let gB : (ι → Bool) → ℝ := fun x => g (toZModSpace ι x)
  obtain ⟨U, hU⟩ := exists_units_sum_sq_le_levelWeight_one gB t ht
  have hexp : 𝔼 x : ι → Bool, gB (U.val *ᵥ x) = 𝔼 x : ι → ZMod 2, g x :=
    (expect_units_mulVec U gB).trans (Fintype.expect_equiv (toZModSpace ι).toEquiv _ _ fun _ => rfl)
  calc ∑ r ∈ t, fourierCoeffZMod2 g r ^ 2
      = ∑ r ∈ t, Cslib.BitString.fourierCoeff gB (supportEquiv ((toZModSpace ι).symm r)) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by rw [fourierCoeffZMod2_eq_bool]
    _ ≤ Cslib.BitString.levelWeight 1 (fun x => gB (U.val *ᵥ x)) := hU
    _ ≤ 2 * (𝔼 x : ι → Bool, gB (U.val *ᵥ x)) ^ 2 *
          Real.log (𝔼 x : ι → Bool, gB (U.val *ᵥ x))⁻¹ :=
        Cslib.BitString.levelWeight_one_le_of_mem_Icc (fun _ => hg0 _) (fun _ => hg1 _)
    _ = 2 * (𝔼 x : ι → ZMod 2, g x) ^ 2 * Real.log (𝔼 x : ι → ZMod 2, g x)⁻¹ := by rw [hexp]

/-- **Sharp quadratic Chang inequality for `[-1, 1]`-valued functions on `ι → ZMod 2`**: for any
`[-1, 1]`-valued `f` and any linearly independent `t : Finset (ι → ZMod 2)`,
`∑ r ∈ t, f̂(r)² ≤ 2 (𝔼 |f|)² ln(2 / 𝔼 |f|)`. -/
theorem sum_fourierCoeffZMod2_sq_le_of_linearIndependent_abs_le_one {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {t : Finset (ι → ZMod 2)}
    (ht : LinearIndependent (ZMod 2) (Subtype.val : t → ι → ZMod 2)) :
    ∑ r ∈ t, fourierCoeffZMod2 f r ^ 2 ≤
      2 * (𝔼 x : ι → ZMod 2, |f x|) ^ 2 * Real.log (2 / 𝔼 x : ι → ZMod 2, |f x|) := by
  classical
  let fB : (ι → Bool) → ℝ := fun x => f (toZModSpace ι x)
  obtain ⟨U, hU⟩ := exists_units_sum_sq_le_levelWeight_one fB t ht
  have hexp : 𝔼 x : ι → Bool, |fB (U.val *ᵥ x)| = 𝔼 x : ι → ZMod 2, |f x| :=
    (expect_units_mulVec U (fun x => |fB x|)).trans
      (Fintype.expect_equiv (toZModSpace ι).toEquiv _ _ fun _ => rfl)
  calc ∑ r ∈ t, fourierCoeffZMod2 f r ^ 2
      = ∑ r ∈ t, Cslib.BitString.fourierCoeff fB (supportEquiv ((toZModSpace ι).symm r)) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by rw [fourierCoeffZMod2_eq_bool]
    _ ≤ Cslib.BitString.levelWeight 1 (fun x => fB (U.val *ᵥ x)) := hU
    _ ≤ 2 * (𝔼 x : ι → Bool, |fB (U.val *ᵥ x)|) ^ 2 *
          Real.log (2 / 𝔼 x : ι → Bool, |fB (U.val *ᵥ x)|) :=
        Cslib.BitString.levelWeight_one_le_two_mul_sq_mul_log_two_div fun _ => hf _
    _ = 2 * (𝔼 x : ι → ZMod 2, |f x|) ^ 2 * Real.log (2 / 𝔼 x : ι → ZMod 2, |f x|) := by
        rw [hexp]

/-- Extract a linearly independent `Finset` basis of `span R` contained in `R`. -/
private theorem exists_linearIndependent_subset_span_eq {ι : Type*} [Finite ι]
    (R : Finset (ι → ZMod 2)) :
    ∃ t : Finset (ι → ZMod 2), t ⊆ R ∧
      LinearIndependent (ZMod 2) (Subtype.val : t → ι → ZMod 2) ∧
      t.card = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (R : Set (ι → ZMod 2))) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent (ZMod 2) (R : Set (ι → ZMod 2))
  let t : Finset (ι → ZMod 2) := s.toFinite.toFinset
  have ht_coe : (t : Set (ι → ZMod 2)) = s := Set.Finite.coe_toFinset _
  let e : t ≃ s :=
    ⟨fun x => ⟨x.val, (Set.ext_iff.mp ht_coe x.val).mp x.property⟩,
     fun x => ⟨x.val, (Set.ext_iff.mp ht_coe x.val).mpr x.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  have ht_li : LinearIndependent (ZMod 2) (Subtype.val : t → ι → ZMod 2) :=
    hs_li.comp e e.injective
  refine ⟨t, fun x hx => hs_sub ((Set.ext_iff.mp ht_coe x).mp hx), ht_li, ?_⟩
  have hrange : Set.range (Subtype.val : t → ι → ZMod 2) = (t : Set (ι → ZMod 2)) :=
    Subtype.range_coe
  rw [← hs_span, ← ht_coe, ← hrange, finrank_span_eq_card ht_li, Fintype.card_coe]

/-- Fourier coefficient of a set indicator `1_A` equals density times the character average over
`A`. -/
theorem fourierCoeffZMod2_ind_eq (A : Finset (ι → ZMod 2)) (r : ι → ZMod 2) :
    fourierCoeffZMod2 (fun x => if x ∈ A then (1 : ℝ) else 0) r =
      ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι) * (𝔼 a ∈ A, zmod2Char r a) := by
  classical
  rw [fourierCoeffZMod2_apply, Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    show ∑ x : ι → ZMod 2, (if x ∈ A then (1 : ℝ) else 0) * zmod2Char r x =
      ∑ a ∈ A, zmod2Char r a by simp]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    field_simp

/-- **Sharp `𝔽₂^ι` Chang's Lemma** (Chang 2002; Sanders 2012, Lemma A.4; Lovett 2015, Theorem 5.1):
for any nonempty `A ⊆ ι → ZMod 2` with density `α = |A| / 2^|ι|` and any `γ > 0`,
`finrank(span(largeSpecZMod2 A γ)) ≤ 2 ln(1 / α) / γ²`. -/
theorem chang_finrank_span_largeSpec_le {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {γ : ℝ} (hγ : 0 < γ) :
    (Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (largeSpecZMod2 A γ : Set (ι → ZMod 2))) : ℝ) ≤
      2 * Real.log ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι)⁻¹ / γ ^ 2 := by
  classical
  let g : (ι → ZMod 2) → ℝ := fun x => if x ∈ A then 1 else 0
  set α : ℝ := (A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) (by positivity)
  have hEg : 𝔼 x : ι → ZMod 2, g x = α := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [g, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, α]
  have hfc_ge (r : ι → ZMod 2) (hr : r ∈ largeSpecZMod2 A γ) :
      γ * α ≤ |fourierCoeffZMod2 g r| := by
    rw [show fourierCoeffZMod2 g r = α * (𝔼 a ∈ A, zmod2Char r a) from fourierCoeffZMod2_ind_eq A r,
      abs_mul, abs_of_pos hα_pos, mul_comm γ α]
    exact mul_le_mul_of_nonneg_left ((mem_largeSpecZMod2_iff_abs_expect hA).mp hr) hα_pos.le
  obtain ⟨t, ht_sub, ht_li, ht_card⟩ := exists_linearIndependent_subset_span_eq (largeSpecZMod2 A γ)
  have hlb : (t.card : ℝ) * (γ * α) ^ 2 ≤ ∑ r ∈ t, fourierCoeffZMod2 g r ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun r hr => by
      rw [← sq_abs (fourierCoeffZMod2 g r)]
      exact pow_le_pow_left₀ (by positivity) (hfc_ge r (ht_sub hr)) 2
  have hub := sum_fourierCoeffZMod2_sq_le_of_linearIndependent_Icc
    (g := g) (fun x => by dsimp only [g]; split_ifs <;> norm_num)
    (fun x => by dsimp only [g]; split_ifs <;> norm_num) ht_li
  rw [hEg] at hub
  rw [← ht_card, le_div_iff₀ (sq_pos_of_pos hγ)]
  exact le_of_mul_le_mul_right (by nlinarith [hlb.trans hub]) (sq_pos_of_pos hα_pos)

/-- **Sharp `𝔽₂^ι` Chang's Lemma on `ι → Bool`**: for nonempty `A ⊆ ι → Bool` of density
`α = |A| / 2^|ι|` and `γ > 0`, `finrank Bool (span(largeSpecBool A γ)) ≤ 2 ln(1 / α) / γ²`. -/
theorem chang_finrank_span_largeSpecBool_le {A : Finset (ι → Bool)}
    (hA : A.Nonempty) {γ : ℝ} (hγ : 0 < γ) :
    (Module.finrank Bool
        (Submodule.span Bool (largeSpecBool A γ : Set (ι → Bool))) : ℝ) ≤
      2 * Real.log ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι)⁻¹ / γ ^ 2 := by
  rw [← finrank_submoduleZModIso, submoduleZModIso_span_largeSpecBool]
  simpa only [Finset.card_map] using
    chang_finrank_span_largeSpec_le (A := A.map (toZModSpace ι).toEquiv.toEmbedding)
      (Finset.Nonempty.map hA) hγ

/-- **Signed `[-1, 1]` Chang's Lemma**: for `f : (ι → ZMod 2) → ℝ` with `|f x| ≤ 1`,
`0 < 𝔼 |f|`, and `γ > 0`, any finite set `R` of frequencies satisfying `γ * 𝔼 |f| ≤ |f̂(r)|`
spans a subspace of dimension at most `2 ln(2 / 𝔼 |f|) / γ²`. -/
theorem chang_finrank_span_signed_le {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hα : 0 < 𝔼 x : ι → ZMod 2, |f x|) {γ : ℝ} (hγ : 0 < γ) {R : Finset (ι → ZMod 2)}
    (hR : ∀ r ∈ R, γ * (𝔼 x : ι → ZMod 2, |f x|) ≤ |fourierCoeffZMod2 f r|) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (R : Set (ι → ZMod 2))) : ℝ) ≤
      2 * Real.log (2 / 𝔼 x : ι → ZMod 2, |f x|) / γ ^ 2 := by
  set α : ℝ := 𝔼 x : ι → ZMod 2, |f x|
  obtain ⟨t, ht_sub, ht_li, ht_card⟩ := exists_linearIndependent_subset_span_eq R
  have hlb : (t.card : ℝ) * (γ * α) ^ 2 ≤ ∑ r ∈ t, fourierCoeffZMod2 f r ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun r hr => by
      rw [← sq_abs (fourierCoeffZMod2 f r)]
      exact pow_le_pow_left₀ (by positivity) (hR r (ht_sub hr)) 2
  have hub := sum_fourierCoeffZMod2_sq_le_of_linearIndependent_abs_le_one hf ht_li
  rw [← ht_card, le_div_iff₀ (sq_pos_of_pos hγ)]
  exact le_of_mul_le_mul_right (by nlinarith [hlb.trans hub]) (sq_pos_of_pos hα)

/-- **Dual codimension form of Chang's Lemma**: the annihilator
`V = (span(largeSpecZMod2 A γ))ᗮ` satisfies `codim(V) ≤ 2 ln(1 / α) / γ²`. -/
theorem chang_codim_orthogonal_largeSpec_le {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    {γ : ℝ} (hγ : 0 < γ) :
    ((Fintype.card ι - Module.finrank (ZMod 2)
        (Cslib.BitString.orthogonal
          (Submodule.span (ZMod 2) (largeSpecZMod2 A γ : Set (ι → ZMod 2)))) : ℕ) : ℝ) ≤
      2 * Real.log ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι)⁻¹ / γ ^ 2 := by
  have horth := Cslib.BitString.finrank_orthogonal_add_finrank
    (Submodule.span (ZMod 2) (largeSpecZMod2 A γ : Set (ι → ZMod 2)))
  have hsub : Fintype.card ι - Module.finrank (ZMod 2)
      (Cslib.BitString.orthogonal
        (Submodule.span (ZMod 2) (largeSpecZMod2 A γ : Set (ι → ZMod 2)))) =
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (largeSpecZMod2 A γ : Set (ι → ZMod 2))) := by omega
  rw [hsub]
  exact chang_finrank_span_largeSpec_le hA hγ

end Chang

/-! ### Fourier subspace-smoothing annihilation and coset extraction -/

section Smoothing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Plancherel expansion of `𝔼 a ∈ A, g a` in terms of Fourier coefficients on `ι → ZMod 2`. -/
private theorem expect_mem_eq_sum_fourierCoeffZMod2 {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    (g : (ι → ZMod 2) → ℝ) :
    𝔼 a ∈ A, g a =
      ∑ r : ι → ZMod 2, fourierCoeffZMod2 g r * (𝔼 a ∈ A, zmod2Char r a) := by
  classical
  let indA : (ι → ZMod 2) → ℝ := fun x => if x ∈ A then 1 else 0
  have hcardA : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hlhs : 𝔼 a ∈ A, g a =
      ((2 : ℝ) ^ Fintype.card ι / (A.card : ℝ)) * (𝔼 x : ι → ZMod 2, g x * indA x) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
      ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
      show ∑ x : ι → ZMod 2, g x * indA x = ∑ a ∈ A, g a by simp [indA]]
    field_simp
  rw [hlhs, expect_mul_eq_sum_fourierCoeffZMod2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show fourierCoeffZMod2 indA r =
    ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι) * (𝔼 a ∈ A, zmod2Char r a) from
    fourierCoeffZMod2_ind_eq A r]
  field_simp

/-- Parseval identity for the uniform probability measure on a nonempty `A ⊆ ι → ZMod 2`:
`∑ r, (𝔼 a ∈ A, (-1)^(r ⬝ᵥ a))² = 1 / α`. -/
theorem sum_expect_zmod2Char_sq {A : Finset (ι → ZMod 2)} (hA : A.Nonempty) :
    ∑ r : ι → ZMod 2, (𝔼 a ∈ A, zmod2Char r a) ^ 2 =
      ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  classical
  let indA : (ι → ZMod 2) → ℝ := fun x => if x ∈ A then 1 else 0
  set α : ℝ := (A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA.card_pos) (by positivity)
  have hparseval := expect_sq_eq_sum_fourierCoeffZMod2_sq indA
  have hEsq : 𝔼 x : ι → ZMod 2, indA x ^ 2 = α := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    simp [indA, α]
  rw [hEsq] at hparseval
  simp_rw [show ∀ r, fourierCoeffZMod2 indA r = α * (𝔼 a ∈ A, zmod2Char r a) from
    fun r => fourierCoeffZMod2_ind_eq A r, mul_pow, ← Finset.mul_sum] at hparseval
  calc ∑ r : ι → ZMod 2, (𝔼 a ∈ A, zmod2Char r a) ^ 2
      = α ^ 2 * (∑ r : ι → ZMod 2, (𝔼 a ∈ A, zmod2Char r a) ^ 2) / α ^ 2 := by field_simp
    _ = α / α ^ 2 := by rw [← hparseval]
    _ = α⁻¹ := by field_simp

/-- **Fourier subspace-smoothing annihilation** (Sanders 2012, Appendix A; Lovett 2015, Section 5):
whenever `largeSpecZMod2 X γ ⊆ Vᗮ` (`0 ≤ γ`), convolving `f * μ_A * μ_X^(k)` with `μ_V` shifts
its inner product with `μ_A` by at most `(𝔼 |f|) * γ^k / α`. -/
theorem expect_conv_subspace_fourier_diff_le {A : Finset (ι → ZMod 2)} (hA : A.Nonempty)
    (X : Finset (ι → ZMod 2)) (V : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) (k : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hspec : ∀ r ∈ largeSpecZMod2 X γ, r ∈ Cslib.BitString.orthogonal V) :
    |𝔼 a ∈ A, (convSet X)^[k] (convSet A f) a -
        𝔼 a ∈ A, convSubspace V ((convSet X)^[k] (convSet A f)) a| ≤
      (𝔼 x : ι → ZMod 2, |f x|) * γ ^ k / ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι) := by
  classical
  set g := (convSet X)^[k] (convSet A f)
  have hdiff : 𝔼 a ∈ A, g a - 𝔼 a ∈ A, convSubspace V g a =
      ∑ r : ι → ZMod 2,
        (if r ∈ Cslib.BitString.orthogonal V then (0 : ℝ) else
          fourierCoeffZMod2 f r * (𝔼 a ∈ A, zmod2Char r a) ^ 2 *
            (𝔼 x ∈ X, zmod2Char r x) ^ k) := by
    rw [expect_mem_eq_sum_fourierCoeffZMod2 hA g,
      expect_mem_eq_sum_fourierCoeffZMod2 hA (convSubspace V g), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [fourierCoeffZMod2_convSubspace]
    split_ifs
    · ring
    · rw [zero_mul, sub_zero, fourierCoeffZMod2_convSet_iterate, fourierCoeffZMod2_convSet]
      ring
  have hpow_le (r : ι → ZMod 2) (hr : r ∉ Cslib.BitString.orthogonal V) :
      |𝔼 x ∈ X, zmod2Char r x| ^ k ≤ γ ^ k := by
    rcases X.eq_empty_or_nonempty with rfl | hX
    · rcases k with _ | k
      · simp
      · simp only [Finset.expect_empty, abs_zero, zero_pow (Nat.succ_ne_zero k)]
        positivity
    · have hnot : r ∉ largeSpecZMod2 X γ := fun h => hr (hspec r h)
      rw [mem_largeSpecZMod2_iff_abs_expect hX, not_le] at hnot
      exact pow_le_pow_left₀ (abs_nonneg _) hnot.le k
  rw [hdiff]
  calc |∑ r : ι → ZMod 2,
          if r ∈ Cslib.BitString.orthogonal V then (0 : ℝ) else
            fourierCoeffZMod2 f r * (𝔼 a ∈ A, zmod2Char r a) ^ 2 *
              (𝔼 x ∈ X, zmod2Char r x) ^ k|
      ≤ ∑ r : ι → ZMod 2,
          |if r ∈ Cslib.BitString.orthogonal V then (0 : ℝ) else
            fourierCoeffZMod2 f r * (𝔼 a ∈ A, zmod2Char r a) ^ 2 *
              (𝔼 x ∈ X, zmod2Char r x) ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : ι → ZMod 2,
          ((𝔼 x : ι → ZMod 2, |f x|) * γ ^ k) * (𝔼 a ∈ A, zmod2Char r a) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        split_ifs with hr
        · rw [abs_zero]
          have hEf : 0 ≤ 𝔼 x : ι → ZMod 2, |f x| := Finset.expect_nonneg fun _ _ => abs_nonneg _
          positivity
        · rw [abs_mul, abs_mul, abs_pow, sq_abs, abs_pow]
          have h3 : |fourierCoeffZMod2 f r| * |𝔼 x ∈ X, zmod2Char r x| ^ k ≤
              (𝔼 x : ι → ZMod 2, |f x|) * γ ^ k :=
            mul_le_mul (abs_fourierCoeffZMod2_le_expect_abs f r) (hpow_le r hr)
              (pow_nonneg (abs_nonneg _) _) (Finset.expect_nonneg fun _ _ => abs_nonneg _)
          calc |fourierCoeffZMod2 f r| * (𝔼 a ∈ A, zmod2Char r a) ^ 2 *
                |𝔼 x ∈ X, zmod2Char r x| ^ k
              = (|fourierCoeffZMod2 f r| * |𝔼 x ∈ X, zmod2Char r x| ^ k) *
                  (𝔼 a ∈ A, zmod2Char r a) ^ 2 := by ring
            _ ≤ ((𝔼 x : ι → ZMod 2, |f x|) * γ ^ k) * (𝔼 a ∈ A, zmod2Char r a) ^ 2 :=
                mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = ((𝔼 x : ι → ZMod 2, |f x|) * γ ^ k) *
          ∑ r : ι → ZMod 2, (𝔼 a ∈ A, zmod2Char r a) ^ 2 := by rw [← Finset.mul_sum]
    _ = (𝔼 x : ι → ZMod 2, |f x|) * γ ^ k / ((A.card : ℝ) / (2 : ℝ) ^ Fintype.card ι) := by
        rw [sum_expect_zmod2Char_sq hA, ← div_eq_mul_inv]

/-- Averaging pigeonhole for `𝔼` on a nonempty `Finset`. -/
private theorem exists_ge_of_le_expect {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} {c : ℝ} (hc : c ≤ 𝔼 x ∈ s, f x) : ∃ x ∈ s, c ≤ f x := by
  by_contra h
  push Not at h
  have hsum : ∑ x ∈ s, f x < ∑ _x ∈ s, c := Finset.sum_lt_sum_of_nonempty hs fun x hx => h x hx
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [Finset.expect_eq_sum_div_card, le_div_iff₀ hcard] at hc
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

/-- Averaging extraction from a smoothed subspace convolution: if
`c ≤ 𝔼 a ∈ A, convSubspace V ((convSet X)^[k] (convSet A f)) a` with `A, X` nonempty, then some
coset `b + V` attains average at least `c` for `f`. -/
theorem exists_coset_expect_ge_of_expect_convSubspace_ge {A X : Finset (ι → ZMod 2)}
    (hA : A.Nonempty) (hX : X.Nonempty) (V : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) (k : ℕ) {c : ℝ}
    (hc : c ≤ 𝔼 a ∈ A, convSubspace V ((convSet X)^[k] (convSet A f)) a) :
    ∃ b : ι → ZMod 2, c ≤ 𝔼 v ∈ subspaceFinset V, f (b + v) := by
  have hrew : 𝔼 a ∈ A, convSubspace V ((convSet X)^[k] (convSet A f)) a =
      𝔼 a ∈ A, 𝔼 t ∈ Fintype.piFinset (fun _ : Fin k => X), 𝔼 a' ∈ A,
        𝔼 v ∈ subspaceFinset V, f ((a + a' + ∑ i, t i) + v) := by
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [convSubspace_apply]
    simp_rw [convSet_iterate_eq_expect_piFinset, convSet_apply]
    rw [Finset.expect_comm (s := subspaceFinset V) (t := Fintype.piFinset (fun _ : Fin k => X))]
    refine Finset.expect_congr rfl fun t _ => ?_
    rw [Finset.expect_comm (s := subspaceFinset V) (t := A)]
    refine Finset.expect_congr rfl fun a' _ => Finset.expect_congr rfl fun v _ => by
      congr 1; abel
  rw [hrew] at hc
  obtain ⟨a, _, ha⟩ := exists_ge_of_le_expect hA hc
  obtain ⟨t, _, ht⟩ := exists_ge_of_le_expect (Fintype.piFinset_nonempty.mpr fun _ => hX) ha
  obtain ⟨a', _, ha'⟩ := exists_ge_of_le_expect hA ht
  exact ⟨a + a' + ∑ i, t i, ha'⟩

end Smoothing

/-! ### Characteristic-2 `4A` pigeonhole containment -/

section FourSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any `v ∈ V` in a `ZMod 2`-subspace `V`, the number of pairs `(u₁, u₂) ∈ (2 • A)²` summing
to `v` is at least `2 * |(V ∩ (b +ᵥ (2 • A)))| - |V|`. -/
theorem subspace_four_nsmul_rep_count_ge (V : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (b : ι → ZMod 2) {v : ι → ZMod 2} (hv : v ∈ V) :
    2 * ((subspaceFinset V ∩ (b +ᵥ (2 • A))).card) - (subspaceFinset V).card ≤
      (((2 • A) ×ˢ (2 • A)).filter fun p => p.1 + p.2 = v).card := by
  classical
  set S := subspaceFinset V ∩ (b +ᵥ (2 • A))
  have hS_sub : S ⊆ subspaceFinset V := Finset.inter_subset_left
  have hvS_sub : v +ᵥ S ⊆ subspaceFinset V := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_vadd_finset.mp hx
    exact mem_subspaceFinset.mpr (V.add_mem hv (mem_subspaceFinset.mp (hS_sub hw)))
  have hvS_card : (v +ᵥ S).card = S.card :=
    Finset.card_bij (fun x _ => v + x)
      (fun x hx => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_vadd_finset.mp hx
        have hvv : v + (v + w) = w := by
          funext i; have := CharTwo.add_self_eq_zero (v i)
          simp only [Pi.add_apply, ← add_assoc, this, zero_add]
        simpa only [vadd_eq_add, hvv] using hw)
      (fun _ _ _ _ h => add_left_cancel h)
      (fun w hw => ⟨v + w, Finset.mem_vadd_finset.mpr ⟨w, hw, rfl⟩, by
        funext i; have := CharTwo.add_self_eq_zero (v i)
        simp only [Pi.add_apply, ← add_assoc, this, zero_add]⟩)
  have hie : (S ∩ (v +ᵥ S)).card + (S ∪ (v +ᵥ S)).card = 2 * S.card := by
    rw [Finset.card_inter_add_card_union, hvS_card, two_mul]
  have hunion : (S ∪ (v +ᵥ S)).card ≤ (subspaceFinset V).card :=
    Finset.card_le_card (Finset.union_subset hS_sub hvS_sub)
  have hinter_ge : 2 * S.card - (subspaceFinset V).card ≤ (S ∩ (v +ᵥ S)).card :=
    Nat.sub_le_iff_le_add.mpr (hie ▸ Nat.add_le_add_left hunion _)
  have hchar2 (x : ι → ZMod 2) : x + x = 0 := funext fun i => CharTwo.add_self_eq_zero (x i)
  have hmem2A {w : ι → ZMod 2} (hw : w ∈ S) : w + b ∈ 2 • A := by
    obtain ⟨u, hu, hwu⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hw).2
    have hwb : w + b = u := by
      rw [← hwu, vadd_eq_add, add_comm b u, add_assoc, hchar2 b, add_zero]
    rwa [hwb]
  refine hinter_ge.trans (Finset.card_le_card_of_injOn (fun w => (w + b, v + w + b)) ?_ ?_)
  · intro w hw
    have hwS : w ∈ S := (Finset.mem_inter.mp hw).1
    obtain ⟨w', hw', hww'⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hw).2
    have hvw : v + w = w' := by
      rw [← hww', vadd_eq_add, ← add_assoc, hchar2 v, zero_add]
    have h2 : v + w + b ∈ 2 • A := by
      rw [hvw]
      exact hmem2A hw'
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem2A hwS, h2⟩, ?_⟩)
    calc (w + b) + (v + w + b) = v + (w + w) + (b + b) := by abel
      _ = v := by rw [hchar2 w, hchar2 b, add_zero, add_zero]
  · intro w₁ _ w₂ _ h
    exact add_right_cancel (congrArg Prod.fst h)

/-- **Characteristic-2 `4A` pigeonhole containment**: if a coset `b + V` meets `2 • A` in density
`ρ > 1 / 2` (i.e., `ρ * |V| ≤ |V ∩ (b +ᵥ (2 • A))|`), then `V ⊆ 4 • A` and every `v ∈ V` has at
least `(2 ρ - 1) * |V|` representations as `u₁ + u₂ = v` with `u₁, u₂ ∈ 2 • A`. -/
theorem subspace_subset_four_nsmul_of_coset_density_gt_half
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (A : Finset (ι → ZMod 2)) (b : ι → ZMod 2)
    {ρ : ℝ} (hρ : 1 / 2 < ρ)
    (hdens : ρ * ((subspaceFinset V).card : ℝ) ≤
      ((subspaceFinset V ∩ (b +ᵥ (2 • A))).card : ℝ)) :
    subspaceFinset V ⊆ 4 • A ∧
      ∀ v ∈ V, (2 * ρ - 1) * ((subspaceFinset V).card : ℝ) ≤
        ((((2 • A) ×ˢ (2 • A)).filter fun p => p.1 + p.2 = v).card : ℝ) := by
  classical
  have hV_pos : (0 : ℝ) < ((subspaceFinset V).card : ℝ) :=
    Nat.cast_pos.mpr (subspaceFinset_nonempty V).card_pos
  have hrep (v : ι → ZMod 2) (hv : v ∈ V) :
      (2 * ρ - 1) * ((subspaceFinset V).card : ℝ) ≤
        ((((2 • A) ×ˢ (2 • A)).filter fun p => p.1 + p.2 = v).card : ℝ) := by
    have hnat := subspace_four_nsmul_rep_count_ge V A b hv
    have hle : (subspaceFinset V).card ≤ 2 * (subspaceFinset V ∩ (b +ᵥ (2 • A))).card := by
      have hreal : ((subspaceFinset V).card : ℝ) <
          2 * ((subspaceFinset V ∩ (b +ᵥ (2 • A))).card : ℝ) := by nlinarith
      exact_mod_cast hreal.le
    have hcast : (2 * ((subspaceFinset V ∩ (b +ᵥ (2 • A))).card : ℝ) -
        ((subspaceFinset V).card : ℝ)) ≤
        ((((2 • A) ×ˢ (2 • A)).filter fun p => p.1 + p.2 = v).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      rwa [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at this
    linarith
  refine ⟨fun v hv => ?_, hrep⟩
  have hpos : 0 < ((((2 • A) ×ˢ (2 • A)).filter fun p => p.1 + p.2 = v).card : ℝ) :=
    lt_of_lt_of_le (by nlinarith) (hrep v (mem_subspaceFinset.mp hv))
  obtain ⟨⟨u₁, u₂⟩, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hu, hsum⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
  rw [show (4 : ℕ) • A = 2 • A + 2 • A by rw [← add_nsmul]]
  exact Finset.mem_add.mpr ⟨u₁, hu₁, u₂, hu₂, hsum⟩

end FourSum

/-! ### Boundary and non-vacuity witnesses -/

-- Boundary witness (`α = 1`): on `A = univ`, every nonzero character cancels, so the large
-- spectrum is `{0}`, its span has dimension `0`, and Chang's bound `0 ≤ 2 ln(1) / γ² = 0` is tight.
private example :
    let A : Finset (Fin 2 → ZMod 2) := Finset.univ
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (largeSpecZMod2 A (1 / 2) : Set (Fin 2 → ZMod 2))) = 0 := by
  classical
  intro A
  have hsub : largeSpecZMod2 A (1 / 2) ⊆ ({0} : Finset (Fin 2 → ZMod 2)) := by
    intro r hr
    rw [Finset.mem_singleton]
    by_contra hr0
    have hnot : r ∉ Cslib.BitString.orthogonal (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
      rw [Cslib.BitString.mem_orthogonal]
      intro hall
      apply hr0
      funext i
      simpa [dotProduct_comm] using hall (Pi.single i 1) trivial
    have hsum : ∑ x : Fin 2 → ZMod 2, zmod2Char r x = 0 := by
      have h := expect_zmod2Char_subspace (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) r
      rw [ite_eq_right hnot, Finset.expect_eq_sum_div_card] at h
      have htop : subspaceFinset (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) = Finset.univ := by
        ext x; simp
      rw [htop] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
    have hge := (mem_largeSpecZMod2.mp hr).2
    rw [hsum, abs_zero] at hge
    have hcard : (0 : ℝ) < (A.card : ℝ) := by norm_num [A]
    linarith
  have hspan : Submodule.span (ZMod 2) (largeSpecZMod2 A (1 / 2) : Set (Fin 2 → ZMod 2)) = ⊥ :=
    le_antisymm (Submodule.span_le.mpr fun r hr => by
      simp [Finset.mem_singleton.mp (hsub hr)]) bot_le
  rw [hspan, finrank_bot]

-- Non-vacuity witness for `4A` containment: if `V` is a subspace and `A = subspaceFinset V`, then
-- `ρ = 1 > 1/2` gives `subspaceFinset V ⊆ 4 • A`.
private example (V : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :
    subspaceFinset V ⊆ 4 • subspaceFinset V := by
  have h2 : subspaceFinset V ⊆ 2 • subspaceFinset V := fun v hv => by
    rw [two_nsmul]
    exact Finset.mem_add.mpr ⟨v, hv, 0, mem_subspaceFinset.mpr V.zero_mem, add_zero v⟩
  have hzero : (0 : Fin 2 → ZMod 2) +ᵥ (2 • subspaceFinset V) = 2 • subspaceFinset V := by
    ext x
    simp [Finset.mem_vadd_finset]
  have hdens : (1 : ℝ) * ((subspaceFinset V).card : ℝ) ≤
      ((subspaceFinset V ∩ ((0 : Fin 2 → ZMod 2) +ᵥ (2 • subspaceFinset V))).card : ℝ) := by
    rw [hzero, one_mul, Finset.inter_eq_left.mpr h2]
  exact (subspace_subset_four_nsmul_of_coset_density_gt_half V (subspaceFinset V) 0
    (by norm_num) hdens).1

end Cslib.Combinatorics.Additive.BogolyubovRuzsa
