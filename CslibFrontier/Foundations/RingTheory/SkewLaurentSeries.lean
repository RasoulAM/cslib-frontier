/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.RingTheory.LaurentSeries

/-!
# Skew Laurent Series Division Rings and Cyclic Matrix Representations

Formal skew Laurent series `L((U; σ))` over a ring `L` with automorphism `σ : L ≃+* L`, explicit
geometric-series inversion making `L((U; σ))` a division ring over any division ring `L`, cyclic
matrix representations over `E = L⸨Z⸩` when `σ ^ d = 1`, the Division-Ring Rank Divisibility
Theorem, and the cyclic Laurent division algebra `K⸨Y⸩((U; Y ↦ ζY))` over its central subfield
`F₀ = K⸨Y^d⸩⸨U^d⸩`.

## Main definitions

* `Cslib.RingTheory.SkewLaurentSeries`: formal series `∑_{k ≥ m} a_k U^k` with bounded-below
  support, `Ring` and `DivisionRing` instances, monomials `single`, constants `C`, generator `U`,
  and valuation `order`.
* `Cslib.RingTheory.SkewLaurentSeries.embedE`, `cyclicMatRep`, `blockMat`: embedding of `E = L⸨Z⸩`
  (commutative intermediate subfield when `L` is a field; only `F₀ = centralSubfieldE` is central)
  via `Z ↦ U ^ d`, injective representation `D →+* Matrix (Fin d) (Fin d) E`, and block lifting to
  `Matrix (Fin m × Fin d) (Fin n × Fin d) E`.
* `Cslib.RingTheory.SkewLaurentSeries.scaleAut`, `powEmbed`, `embedF0ToE`, `centralSubfieldE`,
  `centralSubfieldAlgebraD`, `cyclicMatRepAlgHom`, `cyclicMatRepBasis`: the cyclic Laurent
  division algebra over `K`, its infinite central subfield `F₀ = K⸨Y^d⸩⸨U^d⸩`, `F₀`-algebra
  homomorphism into `M_d(E)`, and explicit `E`-basis of `M_d(E)` in `Set.range cyclicMatRep`.

## Main results

* `Cslib.RingTheory.SkewLaurentSeries.instDivisionRing`: `DivisionRing (SkewLaurentSeries L σ)` via
  explicit geometric-series inversion `(1 - h)⁻¹ = ∑_{k ≥ 0} h ^ k` without Brauer/Wedderburn tools.
* `Cslib.RingTheory.SkewLaurentSeries.dvd_rank_blockMat`: `d ∣ (blockMat hd hσ A).rank` for every
  matrix `A : Matrix (Fin m) (Fin n) D`.
* `Cslib.RingTheory.SkewLaurentSeries.finrank_E_over_centralSubfieldE`,
  `finrank_D_over_centralSubfieldE`: `[E : F₀] = d` and `dim_{F₀} D = d²`.
* `Cslib.RingTheory.SkewLaurentSeries.span_range_cyclicMatRep`:
  `Submodule.span E (Set.range cyclicMatRep) = ⊤` via Vandermonde inversion and cyclic shifts.

## References

* O. Ore (1933), *Theory of non-commutative polynomials*, Ann. Math. 34(3), 480-508; P. M. Cohn
  (1995), *Skew Fields: Theory of General Division Rings*, Cambridge Univ. Press.
* G. Ivanyos, Y. Qiao, and K. V. Subrahmanyam (2017), Comput. Complexity 26(3), 717-763
  (arXiv:1508.00690v2, §5.2, Lemma 5.6); H. Derksen and V. Makam (2017), Adv. Math. 310, 44-63
  (arXiv:1512.03393v1, §2, Prop. 2.3); [GargGurvitsOliveiraWigderson2020].
* Reuses `Cslib.RingTheory.LaurentSeries.mapHom` and `mapHom_injective` from
  `CslibFrontier/Foundations/RingTheory/LaurentSeries.lean` (Authors: Anthropic, PBC,
  Samuel Schlesinger).
-/

public section

open scoped LaurentSeries

namespace Cslib.RingTheory

universe u

/-- Formal skew Laurent series `L((U; σ))` with `ℤ`-indexed coefficients of bounded-below support.
-/
@[ext]
structure SkewLaurentSeries (L : Type u) [Ring L] (σ : L ≃+* L) : Type u where
  /-- The coefficient of `U ^ k`. -/
  coeff : ℤ → L
  /-- The set of exponents with nonzero coefficient is bounded below. -/
  bddBelow_support : BddBelow (Function.support coeff)

namespace SkewLaurentSeries

/-! ### Basic operations and ring structure -/

section Ring

variable {L : Type u} [Ring L] {σ : L ≃+* L}

private abbrev zpowAut (σ : L ≃+* L) (i : ℤ) : L ≃+* L := (σ : RingAut L) ^ i

private theorem zpowAut_add (i j : ℤ) (a : L) :
    zpowAut σ (i + j) a = zpowAut σ i (zpowAut σ j a) := by
  simp [zpowAut, zpow_add]

private theorem zpowAut_apply_neg (i : ℤ) (a : L) : zpowAut σ i (zpowAut σ (-i) a) = a := by
  simp [zpowAut]

private theorem exists_coeff_eq_zero_of_lt (f : SkewLaurentSeries L σ) :
    ∃ m : ℤ, ∀ i < m, f.coeff i = 0 :=
  let ⟨m, hm⟩ := f.bddBelow_support
  ⟨m, fun _ hi => by_contra fun hne => not_lt_of_ge (hm hne) hi⟩

/-- The monomial `a · U ^ k` in `SkewLaurentSeries L σ`. -/
def single (k : ℤ) (a : L) : SkewLaurentSeries L σ :=
  ⟨fun n => if n = k then a else 0, ⟨k, fun _ hn => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff] at hn
    exact by_contra fun h => hn fun hEq => absurd hEq (ne_of_lt (not_le.mp h))⟩⟩

private def zeroDef : SkewLaurentSeries L σ := ⟨0, by simp [Function.support_zero]⟩

private def addDef (f g : SkewLaurentSeries L σ) : SkewLaurentSeries L σ :=
  ⟨fun k => f.coeff k + g.coeff k, let ⟨mf, hmf⟩ := exists_coeff_eq_zero_of_lt f
    let ⟨mg, hmg⟩ := exists_coeff_eq_zero_of_lt g
    ⟨min mf mg, fun k hk => by_contra fun h => hk (by
      change f.coeff k + g.coeff k = 0
      rw [hmf k (lt_of_lt_of_le (not_le.mp h) (min_le_left _ _)),
        hmg k (lt_of_lt_of_le (not_le.mp h) (min_le_right _ _)), add_zero])⟩⟩

private def negDef (f : SkewLaurentSeries L σ) : SkewLaurentSeries L σ :=
  ⟨fun k => -f.coeff k, let ⟨mf, hmf⟩ := f.bddBelow_support
    ⟨mf, fun _ hk => hmf (by simpa [Function.mem_support] using hk)⟩⟩

private noncomputable def mulDef (f g : SkewLaurentSeries L σ) : SkewLaurentSeries L σ :=
  ⟨fun n => ∑ᶠ i : ℤ, f.coeff i * zpowAut σ i (g.coeff (n - i)),
    let ⟨mf, hmf⟩ := exists_coeff_eq_zero_of_lt f
    let ⟨mg, hmg⟩ := exists_coeff_eq_zero_of_lt g
    ⟨mf + mg, fun n hn => by_contra fun h => hn (finsum_eq_zero_of_forall_eq_zero fun i => by
      by_cases hi : i < mf
      · rw [hmf i hi, zero_mul]
      · rw [hmg (n - i) (by omega), map_zero, mul_zero])⟩⟩

private theorem mulDef_support_subset {f g : SkewLaurentSeries L σ} {a b : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) (n : ℤ) :
    Function.support (fun i : ℤ => f.coeff i * zpowAut σ i (g.coeff (n - i))) ⊆
      Finset.Icc a (n - b) := fun i hi =>
  Finset.mem_coe.mpr (Finset.mem_Icc.mpr
    ⟨by_contra fun h => hi (by simp [hf i (not_le.mp h)]),
     by_contra fun h => hi (by simp [hg (n - i) (by omega)])⟩)

private theorem mulDef_coeff_eq_sum {f g : SkewLaurentSeries L σ} {a b : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) (n : ℤ) :
    (mulDef f g).coeff n =
      ∑ i ∈ Finset.Icc a (n - b), f.coeff i * zpowAut σ i (g.coeff (n - i)) :=
  finsum_eq_sum_of_support_subset _ (mulDef_support_subset hf hg n)

private theorem mulDef_support_finite (f g : SkewLaurentSeries L σ) (n : ℤ) :
    Function.HasFiniteSupport (fun i : ℤ => f.coeff i * zpowAut σ i (g.coeff (n - i))) :=
  let ⟨mf, hf⟩ := exists_coeff_eq_zero_of_lt f
  let ⟨mg, hg⟩ := exists_coeff_eq_zero_of_lt g
  (Finset.Icc mf (n - mg)).finite_toSet.subset (mulDef_support_subset hf hg n)

private theorem mulDef_coeff_eq_zero_of_lt {f g : SkewLaurentSeries L σ} {a b : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) {k : ℤ} (hk : k < a + b) :
    (mulDef f g).coeff k = 0 := by
  rw [mulDef_coeff_eq_sum hf hg k, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private theorem mulDef_assoc (f g h : SkewLaurentSeries L σ) :
    mulDef (mulDef f g) h = mulDef f (mulDef g h) := by
  obtain ⟨mf, hf⟩ := exists_coeff_eq_zero_of_lt f
  obtain ⟨mg, hg⟩ := exists_coeff_eq_zero_of_lt g
  obtain ⟨mh, hh⟩ := exists_coeff_eq_zero_of_lt h
  have hfg : ∀ k < mf + mg, (mulDef f g).coeff k = 0 := fun _ => mulDef_coeff_eq_zero_of_lt hf hg
  have hgh : ∀ k < mg + mh, (mulDef g h).coeff k = 0 := fun _ => mulDef_coeff_eq_zero_of_lt hg hh
  ext n
  let F (i k : ℤ) : L := f.coeff i * zpowAut σ i (g.coeff (k - i)) * zpowAut σ k (h.coeff (n - k))
  rw [mulDef_coeff_eq_sum hfg hh n, mulDef_coeff_eq_sum hf hgh n]
  calc ∑ k ∈ Finset.Icc (mf + mg) (n - mh), (mulDef f g).coeff k * zpowAut σ k (h.coeff (n - k))
      = ∑ k ∈ Finset.Icc (mf + mg) (n - mh), ∑ i ∈ Finset.Icc mf (k - mg), F i k :=
        Finset.sum_congr rfl fun k _ => by rw [mulDef_coeff_eq_sum hf hg k, Finset.sum_mul]
    _ = ∑ k ∈ Finset.Icc (mf + mg) (n - mh), ∑ i ∈ Finset.Icc mf (n - (mg + mh)), F i k :=
        Finset.sum_congr rfl fun k hk => Finset.sum_subset
          (fun _ hi => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
            by linarith [(Finset.mem_Icc.mp hi).2, (Finset.mem_Icc.mp hk).2]⟩) fun i hi hnot => by
          have hi' := Finset.mem_Icc.mp hi
          simp only [F, hg (k - i) (by_contra fun _ => hnot (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)),
            map_zero, mul_zero, zero_mul]
    _ = ∑ i ∈ Finset.Icc mf (n - (mg + mh)), ∑ k ∈ Finset.Icc (mf + mg) (n - mh), F i k :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.Icc mf (n - (mg + mh)), ∑ k ∈ Finset.Icc (i + mg) (n - mh), F i k :=
        Finset.sum_congr rfl fun i hi => (Finset.sum_subset
          (fun _ hk => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1,
            (Finset.mem_Icc.mp hi).1], (Finset.mem_Icc.mp hk).2⟩) fun k hk hnot => by
          have hk' := Finset.mem_Icc.mp hk
          simp only [F, hg (k - i) (by_contra fun _ => hnot (Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩)),
            map_zero, mul_zero, zero_mul]).symm
    _ = ∑ i ∈ Finset.Icc mf (n - (mg + mh)), f.coeff i * zpowAut σ i ((mulDef g h).coeff (n - i)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [mulDef_coeff_eq_sum hg hh (n - i), map_sum, Finset.mul_sum]
          refine (Finset.sum_bij (fun j _ => i + j)
            (fun _ hj => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hj).1],
              by linarith [(Finset.mem_Icc.mp hj).2]⟩) (fun _ _ _ _ _ => by omega)
            (fun k hk => ⟨k - i, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hk).1],
              by linarith [(Finset.mem_Icc.mp hk).2]⟩, by omega⟩) fun j _ => ?_).symm
          simp only [F, map_mul, ← mul_assoc, ← zpowAut_add, show i + j - i = j by omega,
            show n - i - j = n - (i + j) by omega]

/-- Ring structure on `SkewLaurentSeries L σ` with twisted convolution multiplication. -/
@[no_expose]
noncomputable instance instRing : Ring (SkewLaurentSeries L σ) :=
  letI : Zero (SkewLaurentSeries L σ) := ⟨zeroDef⟩
  letI : One (SkewLaurentSeries L σ) := ⟨single 0 1⟩
  letI : Add (SkewLaurentSeries L σ) := ⟨addDef⟩
  letI : Neg (SkewLaurentSeries L σ) := ⟨negDef⟩
  letI : Mul (SkewLaurentSeries L σ) := ⟨mulDef⟩
  { add_assoc := fun _ _ _ => SkewLaurentSeries.ext (funext fun _ => add_assoc _ _ _)
    zero_add := fun _ => SkewLaurentSeries.ext (funext fun _ => zero_add _)
    add_zero := fun _ => SkewLaurentSeries.ext (funext fun _ => add_zero _)
    nsmul := nsmulRec, zsmul := zsmulRec
    neg_add_cancel := fun _ => SkewLaurentSeries.ext (funext fun _ => neg_add_cancel _)
    add_comm := fun _ _ => SkewLaurentSeries.ext (funext fun _ => add_comm _ _)
    left_distrib := fun f g h => SkewLaurentSeries.ext (funext fun n => by
      change (∑ᶠ i : ℤ, f.coeff i * zpowAut σ i (g.coeff (n - i) + h.coeff (n - i))) = _
      simp_rw [map_add, mul_add]
      exact finsum_add_distrib (mulDef_support_finite f g n) (mulDef_support_finite f h n))
    right_distrib := fun f g h => SkewLaurentSeries.ext (funext fun n => by
      change (∑ᶠ i : ℤ, (f.coeff i + g.coeff i) * zpowAut σ i (h.coeff (n - i))) = _
      simp_rw [add_mul]
      exact finsum_add_distrib (mulDef_support_finite f h n) (mulDef_support_finite g h n))
    zero_mul := fun f => SkewLaurentSeries.ext (funext fun n => by
      change (∑ᶠ i : ℤ, (0 : L) * zpowAut σ i (f.coeff (n - i))) = 0
      simp)
    mul_zero := fun f => SkewLaurentSeries.ext (funext fun n => by
      change (∑ᶠ i : ℤ, f.coeff i * zpowAut σ i (0 : L)) = 0
      simp)
    mul_assoc := mulDef_assoc
    one_mul := fun f => SkewLaurentSeries.ext (funext fun n => by
      change (∑ᶠ i : ℤ, (if i = 0 then (1 : L) else 0) * zpowAut σ i (f.coeff (n - i))) = f.coeff n
      rw [finsum_eq_single _ 0 (fun _ hi => by simp [hi])]
      simp)
    mul_one := fun f => SkewLaurentSeries.ext (funext fun n => by
      change (∑ᶠ i : ℤ, f.coeff i * zpowAut σ i (if n - i = 0 then (1 : L) else 0)) = f.coeff n
      rw [finsum_eq_single _ n (fun _ hi => by simp [sub_ne_zero.mpr hi.symm]), sub_self,
        ite_eq_left rfl, map_one, mul_one]) }

/-- The `n`-th coefficient of `0` is `0`. -/
@[simp, scoped grind =]
theorem coeff_zero (n : ℤ) : (0 : SkewLaurentSeries L σ).coeff n = 0 := by rfl

/-- The `n`-th coefficient of `1` is `1` at `n = 0` and `0` otherwise. -/
@[simp, scoped grind =]
theorem coeff_one (n : ℤ) : (1 : SkewLaurentSeries L σ).coeff n = if n = 0 then 1 else 0 := by rfl

/-- Addition of skew Laurent series is coefficientwise. -/
@[simp, scoped grind =]
theorem coeff_add (f g : SkewLaurentSeries L σ) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by rfl

/-- Negation of skew Laurent series is coefficientwise. -/
@[simp, scoped grind =]
theorem coeff_neg (f : SkewLaurentSeries L σ) (n : ℤ) : (-f).coeff n = -f.coeff n := by rfl

/-- Subtraction of skew Laurent series is coefficientwise. -/
@[simp, scoped grind =]
theorem coeff_sub (f g : SkewLaurentSeries L σ) (n : ℤ) : (f - g).coeff n = f.coeff n - g.coeff n :=
  by rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg]

/-- Finite sums of skew Laurent series are computed coefficientwise. -/
@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewLaurentSeries L σ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Twisted convolution formula for the `n`-th coefficient of a product. -/
theorem coeff_mul (f g : SkewLaurentSeries L σ) (n : ℤ) :
    (f * g).coeff n = ∑ᶠ i : ℤ, f.coeff i * ((σ : RingAut L) ^ i) (g.coeff (n - i)) := by rfl

/-- Finite-sum form of `(f * g).coeff n` given lower bounds on the supports of `f` and `g`. -/
theorem coeff_mul_eq_sum {f g : SkewLaurentSeries L σ} {a b : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) (n : ℤ) :
    (f * g).coeff n =
      ∑ i ∈ Finset.Icc a (n - b), f.coeff i * ((σ : RingAut L) ^ i) (g.coeff (n - i)) :=
  mulDef_coeff_eq_sum hf hg n

/-- If `f` vanishes below `a` and `g` vanishes below `b`, then `f * g` vanishes below `a + b`. -/
theorem coeff_mul_eq_zero_of_lt {f g : SkewLaurentSeries L σ} {a b : ℤ}
    (hf : ∀ i < a, f.coeff i = 0) (hg : ∀ j < b, g.coeff j = 0) {k : ℤ} (hk : k < a + b) :
    (f * g).coeff k = 0 :=
  mulDef_coeff_eq_zero_of_lt hf hg hk

/-! ### Monomials, constant embedding, generator `U`, and valuation order -/

/-- Coefficient of a monomial `single k a`. -/
@[simp, scoped grind =]
theorem coeff_single (k : ℤ) (a : L) (n : ℤ) :
    (single (σ := σ) k a).coeff n = if n = k then a else 0 := by rfl

/-- `single k 0 = 0`. -/
@[simp, scoped grind =]
theorem single_zero (k : ℤ) : single (σ := σ) k (0 : L) = 0 :=
  SkewLaurentSeries.ext (funext fun _ => by simp)

/-- `single 0 1 = 1`. -/
@[simp, scoped grind =]
theorem single_zero_one : single (σ := σ) 0 (1 : L) = 1 :=
  SkewLaurentSeries.ext (funext fun _ => by simp)

/-- Additivity of `single` in the coefficient argument. -/
@[simp, scoped grind =]
theorem single_add (k : ℤ) (a b : L) : single (σ := σ) k (a + b) = single k a + single k b := by
  ext n
  simp only [coeff_single, coeff_add]
  split_ifs <;> simp

/-- Left multiplication by a monomial shifts exponents and twists coefficients by `σ ^ k`. -/
@[simp, scoped grind =]
theorem coeff_single_mul (k : ℤ) (a : L) (f : SkewLaurentSeries L σ) (n : ℤ) :
    (single k a * f).coeff n = a * ((σ : RingAut L) ^ k) (f.coeff (n - k)) := by
  rw [coeff_mul, finsum_eq_single _ k (fun _ hi => by simp [hi])]
  simp

/-- Right multiplication by a monomial shifts exponents and twists the scalar by `σ ^ (n - k)`. -/
@[simp, scoped grind =]
theorem coeff_mul_single (f : SkewLaurentSeries L σ) (k : ℤ) (a : L) (n : ℤ) :
    (f * single k a).coeff n = f.coeff (n - k) * ((σ : RingAut L) ^ (n - k)) a := by
  rw [coeff_mul, finsum_eq_single _ (n - k) (fun i hi => by simp [show n - i ≠ k by omega])]
  simp

/-- Product of two monomials: `(a · U ^ i) * (b · U ^ j) = (a * σ ^ i b) · U ^ (i + j)`. -/
@[simp, scoped grind =]
theorem single_mul_single (i j : ℤ) (a b : L) :
    single (σ := σ) i a * single j b = single (i + j) (a * ((σ : RingAut L) ^ i) b) := by
  ext n
  rw [coeff_single_mul, coeff_single, coeff_single]
  split_ifs <;> first | omega | simp

/-- The canonical ring homomorphism `L →+* SkewLaurentSeries L σ` sending `a` to `a · U ^ 0`. -/
def C : L →+* SkewLaurentSeries L σ where
  toFun := single 0
  map_one' := single_zero_one
  map_mul' _ _ := by simp [single_mul_single]
  map_zero' := single_zero 0
  map_add' := single_add 0

/-- `C a` is the degree-0 monomial `single 0 a`. -/
theorem C_eq_single (a : L) : (C (σ := σ) a) = single 0 a := by rfl

/-- Coefficient of a constant series `C a`. -/
@[simp, scoped grind =]
theorem coeff_C (a : L) (n : ℤ) : (C (σ := σ) a).coeff n = if n = 0 then a else 0 := by
  rw [C_eq_single, coeff_single]

/-- Left multiplication by `C a` scales every coefficient on the left by `a`. -/
@[simp, scoped grind =]
theorem coeff_C_mul (a : L) (f : SkewLaurentSeries L σ) (n : ℤ) :
    (C a * f).coeff n = a * f.coeff n := by
  rw [C_eq_single, coeff_single_mul, sub_zero, zpow_zero]
  rfl

/-- The constant embedding `C : L →+* SkewLaurentSeries L σ` is injective. -/
theorem C_injective : Function.Injective (C (L := L) (σ := σ)) := fun _ _ h => by
  simpa using congrArg (fun f : SkewLaurentSeries L σ => f.coeff 0) h

/-- The distinguished skew Laurent variable `U := single 1 1`. -/
def U : SkewLaurentSeries L σ := single 1 1

/-- Defining equation `U = single 1 1`. -/
theorem U_eq_single : (U (L := L) (σ := σ)) = single 1 1 := by rfl

/-- Coefficient of `U`. -/
@[simp, scoped grind =]
theorem coeff_U (n : ℤ) : (U (L := L) (σ := σ)).coeff n = if n = 1 then 1 else 0 := by
  rw [U_eq_single, coeff_single]

/-- Natural powers of `U` are monomials `single k 1`. -/
theorem U_pow_eq_single (k : ℕ) : (U (L := L) (σ := σ)) ^ k = single (k : ℤ) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, U_eq_single, single_mul_single, map_one, mul_one, Nat.cast_succ]

/-- The fundamental skew commutation relation `U * C a = C (σ a) * U`. -/
@[simp, scoped grind =]
theorem U_mul_C (a : L) : (U (σ := σ)) * C a = C (σ a) * U := by
  rw [U_eq_single, C_eq_single, C_eq_single, single_mul_single, single_mul_single,
    one_mul, zpow_one, add_zero, zero_add, map_one, mul_one]

/-- Iterated skew commutation `U ^ k * C a = C ((σ ^ k) a) * U ^ k`. -/
theorem U_pow_mul_C (k : ℕ) (a : L) :
    (U (σ := σ)) ^ k * C a = C (((σ : RingAut L) ^ (k : ℤ)) a) * U ^ k := by
  rw [U_pow_eq_single, C_eq_single, C_eq_single, single_mul_single, single_mul_single,
    one_mul, add_zero, zero_add, map_one, mul_one]

/-- `SkewLaurentSeries L σ` is nontrivial whenever `L` is nontrivial. -/
instance instNontrivial [Nontrivial L] : Nontrivial (SkewLaurentSeries L σ) :=
  ⟨⟨0, 1, fun h => (zero_ne_one (α := L)) (by
    simpa using congrArg (fun f : SkewLaurentSeries L σ => f.coeff 0) h)⟩⟩

/-- The least exponent `k : ℤ` with `f.coeff k ≠ 0` for nonzero `f`, and `0` for `f = 0`. -/
noncomputable def order (f : SkewLaurentSeries L σ) : ℤ :=
  open Classical in
  if h : (Function.support f.coeff).Nonempty then f.bddBelow_support.isWF.min h else 0

/-- The valuation order of `0` is `0`. -/
@[simp, scoped grind =]
theorem order_zero : (0 : SkewLaurentSeries L σ).order = 0 := by
  classical
  unfold order
  exact dite_eq_right fun ⟨k, hk⟩ => hk (coeff_zero k)

/-- The leading coefficient `f.coeff f.order` of a nonzero skew Laurent series is nonzero. -/
theorem coeff_order_ne_zero {f : SkewLaurentSeries L σ} (hf : f ≠ 0) : f.coeff f.order ≠ 0 := by
  classical
  have hne : (Function.support f.coeff).Nonempty := by_contra fun h => hf (SkewLaurentSeries.ext
    (funext fun n => by
      simpa [Function.mem_support] using
        ((Set.not_nonempty_iff_eq_empty.mp h) ▸ Set.notMem_empty n : n ∉ Function.support f.coeff)))
  unfold order
  rw [dite_eq_left hne]
  exact f.bddBelow_support.isWF.min_mem hne

/-- Every coefficient strictly below `f.order` vanishes. -/
theorem coeff_eq_zero_of_lt_order (f : SkewLaurentSeries L σ) {k : ℤ} (hk : k < f.order) :
    f.coeff k = 0 := by
  classical
  by_cases hne : (Function.support f.coeff).Nonempty
  · unfold order at hk
    rw [dite_eq_left hne] at hk
    exact by_contra fun hc => not_lt_of_ge (f.bddBelow_support.isWF.min_le hne hc) hk
  · exact by_contra fun hc => hne ⟨k, hc⟩

/-- If `f.coeff k ≠ 0`, then `f.order ≤ k`. -/
theorem order_le_of_coeff_ne_zero {f : SkewLaurentSeries L σ} {k : ℤ} (hk : f.coeff k ≠ 0) :
    f.order ≤ k := by_contra fun h => hk (coeff_eq_zero_of_lt_order f (not_le.mp h))

scoped grind_pattern order_le_of_coeff_ne_zero => f.coeff k

end Ring

/-! ### Division ring via explicit geometric series -/

section DivisionRing

variable {L : Type u} [DivisionRing L] {σ : L ≃+* L}

private theorem coeff_pow_eq_zero_of_lt {h : SkewLaurentSeries L σ}
    (hh : ∀ k ≤ 0, h.coeff k = 0) : ∀ (m : ℕ) {k : ℤ}, k < (m : ℤ) → (h ^ m).coeff k = 0
  | 0, _, hk => by rw [pow_zero, coeff_one, ite_eq_right (ne_of_lt (by simpa using hk))]
  | m + 1, _, hk => by
    rw [pow_succ]
    exact coeff_mul_eq_zero_of_lt (a := (m : ℤ)) (b := 1)
      (fun _ hi => coeff_pow_eq_zero_of_lt hh m hi) (fun j hj => hh j (by omega)) (by omega)

private noncomputable def geomInv (h : SkewLaurentSeries L σ) : SkewLaurentSeries L σ :=
  ⟨fun n => if 0 ≤ n then ∑ m ∈ Finset.range (n.toNat + 1), (h ^ m).coeff n else 0,
    ⟨0, fun _ hn => by_contra fun hlt => hn (ite_eq_right hlt)⟩⟩

private theorem mul_geomInv_eq_sub_one {h : SkewLaurentSeries L σ}
    (hh : ∀ k ≤ 0, h.coeff k = 0) : h * geomInv h = geomInv h - 1 := by
  have h1 : ∀ i < (1 : ℤ), h.coeff i = 0 := fun i hi => hh i (by omega)
  have hs0 : ∀ j < (0 : ℤ), (geomInv h).coeff j = 0 := fun _ hj => ite_eq_right (not_le.mpr hj)
  ext n
  rw [coeff_sub]
  by_cases hn : n ≤ 0
  · rw [coeff_mul_eq_zero_of_lt h1 hs0 (by omega)]
    by_cases hn0 : n = 0
    · exact hn0 ▸ by simp [geomInv]
    · rw [hs0 n (by omega), coeff_one, ite_eq_right hn0, sub_zero]
  · have hn_pos : 0 < n := not_le.mp hn
    have hN_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn_pos)
    rw [coeff_mul_eq_sum h1 hs0 n]
    have htrunc : ∀ i ∈ Finset.Icc 1 (n - 0),
        (geomInv h).coeff (n - i) = ∑ m ∈ Finset.range n.toNat, (h ^ m).coeff (n - i) := by
      intro i hi
      simp only [Finset.mem_Icc, sub_zero] at hi
      simp only [geomInv, ite_eq_left (show 0 ≤ n - i by omega)]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot => ?_
      have := Finset.mem_range.not.mp hnot
      exact coeff_pow_eq_zero_of_lt hh m (by omega)
    let T (i : ℤ) (m : ℕ) : L := h.coeff i * ((σ : RingAut L) ^ i) ((h ^ m).coeff (n - i))
    calc ∑ i ∈ Finset.Icc 1 (n - 0),
            h.coeff i * ((σ : RingAut L) ^ i) ((geomInv h).coeff (n - i))
        = ∑ i ∈ Finset.Icc 1 (n - 0), ∑ m ∈ Finset.range n.toNat, T i m :=
          Finset.sum_congr rfl fun i hi => by rw [htrunc i hi, map_sum, Finset.mul_sum]
      _ = ∑ m ∈ Finset.range n.toNat, ∑ i ∈ Finset.Icc 1 (n - 0), T i m := Finset.sum_comm
      _ = ∑ m ∈ Finset.range n.toNat, (h ^ (m + 1)).coeff n := Finset.sum_congr rfl fun m _ => by
          rw [pow_succ', coeff_mul_eq_sum h1 (fun _ hj => coeff_pow_eq_zero_of_lt hh m
            (lt_of_lt_of_le hj (Nat.cast_nonneg m))) n]
      _ = (geomInv h).coeff n - (1 : SkewLaurentSeries L σ).coeff n := by
          simp [geomInv, le_of_lt hn_pos, ne_of_gt hn_pos, Finset.sum_range_succ']

/-- `SkewLaurentSeries L σ` is a division ring for every division ring `L` and `σ : L ≃+* L`. -/
noncomputable instance instDivisionRing : DivisionRing (SkewLaurentSeries L σ) where
  toRing := instRing
  inv f := open Classical in
    if _ : f = 0 then 0 else
      let u := single (-f.order) (((σ : RingAut L) ^ (-f.order)) (f.coeff f.order)⁻¹)
      u * ⟨fun n =>
        if 0 ≤ n then ∑ m ∈ Finset.range (n.toNat + 1), ((1 - f * u) ^ m).coeff n else 0,
        ⟨0, fun _ hn => by_contra fun hlt => hn (ite_eq_right hlt)⟩⟩
  mul_inv_cancel f hf := by
    classical
    change f * (if _ : f = 0 then 0 else _) = 1
    rw [dite_eq_right hf]
    set u : SkewLaurentSeries L σ :=
      single (-f.order) (((σ : RingAut L) ^ (-f.order)) (f.coeff f.order)⁻¹)
    set h : SkewLaurentSeries L σ := 1 - f * u
    have hh : ∀ k ≤ 0, h.coeff k = 0 := fun k hk => by
      rw [show h = 1 - f * u from rfl, coeff_sub, coeff_mul_single, sub_neg_eq_add]
      by_cases hk0 : k = 0
      · subst hk0
        simp [mul_inv_cancel₀ (coeff_order_ne_zero hf)]
      · rw [coeff_one, ite_eq_right hk0, coeff_eq_zero_of_lt_order f (by omega), zero_mul, sub_zero]
    calc f * (u * geomInv h) = (f * u) * geomInv h := (mul_assoc _ _ _).symm
      _ = (1 - h) * geomInv h := by simp [h]
      _ = 1 := by rw [sub_mul, one_mul, mul_geomInv_eq_sub_one hh, sub_sub_cancel]
  inv_zero := by
    classical
    change (if _ : (0 : SkewLaurentSeries L σ) = 0 then 0 else _) = 0
    simp
  nnqsmul := _
  qsmul := _

end DivisionRing

/-! ### Periodic automorphisms, `E = L⸨Z⸩`, cyclic matrix representation, and rank divisibility -/

section PeriodicRing

variable {L : Type u} [Ring L] {σ : L ≃+* L} {d : ℕ}

private def intModFin (hd : 0 < d) (k : ℤ) : Fin d :=
  ⟨(k % (d : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hd.ne'))).mpr
    (Int.emod_lt_of_pos k (Int.natCast_pos.mpr hd))⟩

private theorem intModFin_coe (hd : 0 < d) (k : ℤ) : ((intModFin hd k : Fin d) : ℤ) = k % (d : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hd.ne'))

private theorem int_mul_add_eq_iff (q₁ q₂ : ℤ) (i₁ i₂ : Fin d) :
    (d : ℤ) * q₁ + (i₁ : ℤ) = (d : ℤ) * q₂ + (i₂ : ℤ) ↔ q₁ = q₂ ∧ i₁ = i₂ :=
  ⟨fun h => by
    have hq : q₁ = q₂ := by nlinarith [i₁.isLt, i₂.isLt]
    subst hq
    exact ⟨rfl, Fin.ext (by omega)⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private theorem int_dvd_sub_fin_iff (k : ℤ) (j : Fin d) :
    (d : ℤ) ∣ (k - (j : ℤ)) ↔ k % (d : ℤ) = (j : ℤ) :=
  ⟨fun ⟨q, hq⟩ => by
    rw [show k = (d : ℤ) * q + (j : ℤ) by omega, Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)],
   fun hmod => ⟨k / (d : ℤ), by linarith [Int.emod_add_mul_ediv k (d : ℤ)]⟩⟩

private theorem zpowAut_mul_period (hσ : (σ : RingAut L) ^ d = 1) (q : ℤ) (a : L) :
    ((σ : RingAut L) ^ ((d : ℤ) * q)) a = a := by
  simp [zpow_mul, hσ]

private noncomputable def embedEFun (hd : 0 < d) (e : LaurentSeries L) : SkewLaurentSeries L σ :=
  ⟨fun k => if (d : ℤ) ∣ k then e.coeff (k / (d : ℤ)) else 0, by
    refine ⟨(d : ℤ) * e.order, fun k hk => ?_⟩
    simp only [Function.mem_support, ne_eq] at hk
    split_ifs at hk with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne')] at hk
      exact Int.mul_le_mul_of_nonneg_left
        (by_contra fun h => hk (HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp h))) (by omega)
    · exact absurd rfl hk⟩

private theorem embedEFun_mul (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1)
    (e₁ e₂ : LaurentSeries L) :
    embedEFun (σ := σ) hd (e₁ * e₂) = embedEFun hd e₁ * embedEFun hd e₂ := by
  classical
  have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  have hmul (e : LaurentSeries L) (a : ℤ) :
      (embedEFun (σ := σ) hd e).coeff ((d : ℤ) * a) = e.coeff a := by
    simp [embedEFun, Int.mul_ediv_cancel_left _ hd0]
  ext k
  rw [coeff_mul]
  by_cases hdvd : (d : ℤ) ∣ k
  · obtain ⟨q, rfl⟩ := hdvd
    rw [hmul, HahnSeries.coeff_mul]
    let S := Finset.antidiagonal e₁.isPWO_support e₂.isPWO_support q
    symm
    rw [finsum_eq_sum_of_support_subset (s := S.image fun ij => (d : ℤ) * ij.1)]
    · rw [Finset.sum_image fun p₁ hp₁ p₂ hp₂ heq => Prod.ext (mul_left_cancel₀ hd0 heq) (by
        have := (Finset.mem_antidiagonal.mp hp₁).2.2
        have := (Finset.mem_antidiagonal.mp hp₂).2.2
        have := mul_left_cancel₀ hd0 heq
        omega)]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have := (Finset.mem_antidiagonal.mp hij).2.2
      rw [show (d : ℤ) * q - (d : ℤ) * ij.1 = (d : ℤ) * ij.2 by
        rw [← mul_sub, show q - ij.1 = ij.2 by omega], hmul, hmul, zpowAut_mul_period hσ]
    · intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      by_cases hdi : (d : ℤ) ∣ i
      · obtain ⟨a, rfl⟩ := hdi
        rw [show (d : ℤ) * q - (d : ℤ) * a = (d : ℤ) * (q - a) by ring, hmul, hmul,
          zpowAut_mul_period hσ] at hi
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, q - a),
          Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi, by omega⟩,
          rfl⟩)
      · simp [embedEFun, hdi] at hi
  · simp only [embedEFun, ite_eq_right hdvd]
    refine (finsum_eq_zero_of_forall_eq_zero fun i => ?_).symm
    by_cases hi : (d : ℤ) ∣ i
    · obtain ⟨a, rfl⟩ := hi
      have hnot : ¬ ((d : ℤ) ∣ (k - (d : ℤ) * a)) := fun ⟨b, hb⟩ => hdvd ⟨a + b, by linarith⟩
      simp [hnot]
    · simp [hi]

/-- Embedding `L⸨Z⸩ →+* SkewLaurentSeries L σ` sending `Z ↦ U ^ d` when `σ ^ d = 1`. -/
noncomputable def embedE (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    LaurentSeries L →+* SkewLaurentSeries L σ where
  toFun := embedEFun hd
  map_one' := SkewLaurentSeries.ext (funext fun k => by
    simp only [embedEFun, coeff_one]
    by_cases hk : k = 0
    · subst hk
      simp
    · split_ifs with hdvd
      · obtain ⟨q, rfl⟩ := hdvd
        rw [Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne'), HahnSeries.coeff_one,
          ite_eq_right fun h0 => hk (by simp [h0])]
      · rfl)
  map_zero' := SkewLaurentSeries.ext (funext fun _ => by simp [embedEFun])
  map_add' _ _ := SkewLaurentSeries.ext (funext fun _ => by
    simp only [embedEFun, coeff_add]
    split_ifs <;> simp)
  map_mul' := embedEFun_mul hd hσ

/-- Coefficient formula for `embedE`. -/
@[simp, scoped grind =]
theorem coeff_embedE (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (e : LaurentSeries L) (k : ℤ) :
    (embedE hd hσ e).coeff k = if (d : ℤ) ∣ k then e.coeff (k / (d : ℤ)) else 0 := by rfl

/-- `embedE` maps `HahnSeries.single q a` to `single (d * q) a`. -/
@[simp, scoped grind =]
theorem embedE_single (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (q : ℤ) (a : L) :
    embedE hd hσ (HahnSeries.single q a) = single ((d : ℤ) * q) a := SkewLaurentSeries.ext (funext
  fun k => by
    have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
    rw [coeff_embedE, coeff_single]
    by_cases hdvd : (d : ℤ) ∣ k
    · obtain ⟨r, rfl⟩ := hdvd
      rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left r hd0, HahnSeries.coeff_single]
      simp [mul_right_inj' hd0]
    · rw [ite_eq_right hdvd, ite_eq_right fun h => hdvd ⟨q, h⟩])

/-- `embedE` maps constants `HahnSeries.C a` to `C a`. -/
@[scoped grind =]
theorem embedE_C (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (a : L) :
    embedE hd hσ (HahnSeries.C a) = C a := by
  rw [HahnSeries.C_apply, embedE_single, mul_zero, C_eq_single]

/-- `embedE` is injective. -/
theorem embedE_injective (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    Function.Injective (embedE hd hσ) := fun _ _ h => HahnSeries.ext (funext fun q => by
  have hk := congrArg (fun f : SkewLaurentSeries L σ => f.coeff ((d : ℤ) * q)) h
  simpa [Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne')] using hk)

end PeriodicRing

section PeriodicCommRing

variable {L : Type u} [CommRing L] {σ : L ≃+* L} {d : ℕ}

@[instance_reducible]
private noncomputable def rightEModule (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    Module (LaurentSeries L) (SkewLaurentSeries L σ) where
  smul e x := x * embedE hd hσ e
  one_smul _ := by simp [HSMul.hSMul]
  mul_smul e₁ e₂ _ := by simp [HSMul.hSMul, mul_comm e₁ e₂, mul_assoc]
  smul_zero _ := zero_mul _
  smul_add _ x y := add_mul x y _
  add_smul _ _ _ := by simp [HSMul.hSMul, mul_add]
  zero_smul _ := by simp [HSMul.hSMul]

private noncomputable def coord (hd : 0 < d) (x : SkewLaurentSeries L σ) (j : Fin d) :
    LaurentSeries L where
  coeff q := ((σ : RingAut L) ^ (-(j : ℤ))) (x.coeff ((d : ℤ) * q + (j : ℤ)))
  isPWO_support' := let ⟨m, hm⟩ := exists_coeff_eq_zero_of_lt x
    Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨(m - (j : ℤ)) / (d : ℤ) - 1, fun q hq => by
      have hge : m ≤ (d : ℤ) * q + (j : ℤ) :=
        by_contra fun h => hq (by simp [hm _ (not_le.mp h)])
      have h2 : (m - (j : ℤ)) / (d : ℤ) ≤ q :=
        Int.ediv_le_of_le_mul (by omega) (by linarith [mul_comm (d : ℤ) q])
      omega⟩)

private theorem sum_U_pow_mul_embedE_coord (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1)
    (x : SkewLaurentSeries L σ) : ∑ j : Fin d, U ^ (j : ℕ) * embedE hd hσ (coord hd x j) = x := by
  ext k
  rw [coeff_sum, Finset.sum_eq_single (intModFin hd k) (fun j _ hjr => by
    rw [U_pow_eq_single, coeff_single_mul, one_mul, coeff_embedE, ite_eq_right fun hdvd =>
      hjr (Fin.ext (Int.natCast_inj.mp
        (((int_dvd_sub_fin_iff k j).mp hdvd).symm.trans (intModFin_coe hd k).symm))),
      map_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  have hr := intModFin_coe hd k
  have hdm := Int.emod_add_mul_ediv k (d : ℤ)
  rw [U_pow_eq_single, coeff_single_mul, one_mul, coeff_embedE,
    show k - ((intModFin hd k : Fin d) : ℤ) = (d : ℤ) * (k / (d : ℤ)) by omega,
    ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd.ne')]
  change zpowAut σ _ (zpowAut σ (-_) (x.coeff _)) = x.coeff k
  rw [zpowAut_apply_neg, show (d : ℤ) * (k / (d : ℤ)) + ((intModFin hd k : Fin d) : ℤ) = k by omega]

private theorem coord_sum_U_pow_mul_embedE (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1)
    (c : Fin d → LaurentSeries L) (i : Fin d) :
    coord hd (∑ j : Fin d, U ^ (j : ℕ) * embedE hd hσ (c j)) i = c i := by
  ext q
  change zpowAut σ (-(i : ℤ))
    ((∑ j : Fin d, U ^ (j : ℕ) * embedE hd hσ (c j)).coeff ((d : ℤ) * q + (i : ℤ))) = (c i).coeff q
  rw [coeff_sum, Finset.sum_eq_single i (fun j _ hji => by
    rw [U_pow_eq_single, coeff_single_mul, one_mul, coeff_embedE,
      ite_eq_right fun ⟨r, hr⟩ => hji ((int_mul_add_eq_iff q r i j).mp (by omega)).2.symm,
      map_zero]) (fun h => absurd (Finset.mem_univ i) h),
    U_pow_eq_single, coeff_single_mul, one_mul, coeff_embedE, add_sub_cancel_right,
    ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne'),
    ← zpowAut_add, neg_add_cancel, zpowAut, zpow_zero]
  rfl

private noncomputable def equivFunE (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    letI := rightEModule hd hσ
    SkewLaurentSeries L σ ≃ₗ[LaurentSeries L] (Fin d → LaurentSeries L) :=
  letI := rightEModule hd hσ
  { toFun := coord hd
    invFun := fun c => ∑ j : Fin d, U ^ (j : ℕ) * embedE hd hσ (c j)
    map_add' := fun _ _ => funext fun _ => HahnSeries.ext (funext fun _ => map_add _ _ _)
    map_smul' := fun e x => funext fun _ => by
      change coord hd (x * embedE hd hσ e) _ = e * coord hd x _
      rw [show x * embedE hd hσ e = ∑ k : Fin d, U ^ (k : ℕ) * embedE hd hσ (e * coord hd x k) by
        conv_lhs => rw [← sum_U_pow_mul_embedE_coord hd hσ x]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc, ← map_mul, mul_comm],
        coord_sum_U_pow_mul_embedE]
    left_inv := sum_U_pow_mul_embedE_coord hd hσ
    right_inv := fun c => funext (coord_sum_U_pow_mul_embedE hd hσ c) }

private noncomputable def basisE (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    letI := rightEModule hd hσ
    Module.Basis (Fin d) (LaurentSeries L) (SkewLaurentSeries L σ) :=
  letI := rightEModule hd hσ
  Module.Basis.ofEquivFun (equivFunE hd hσ)

private theorem basisE_apply (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (j : Fin d) :
    letI := rightEModule hd hσ
    basisE hd hσ j = U ^ (j : ℕ) := by
  let _ := rightEModule hd hσ
  unfold basisE
  rw [Module.Basis.coe_ofEquivFun]
  change ∑ k : Fin d, U ^ (k : ℕ) * embedE hd hσ (Pi.single (M := fun _ => LaurentSeries L) j 1 k) =
    U ^ (j : ℕ)
  rw [Finset.sum_eq_single j (fun _ _ h => by simp [Pi.single_eq_of_ne h])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

private noncomputable def leftMulEnd (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    letI := rightEModule hd hσ
    SkewLaurentSeries L σ →+* Module.End (LaurentSeries L) (SkewLaurentSeries L σ) :=
  letI := rightEModule hd hσ
  { toFun := fun a =>
      { toFun := fun x => a * x, map_add' := mul_add a,
        map_smul' := fun _ _ => by
          change a * (_ * _) = (a * _) * _
          rw [mul_assoc]
          rfl }
    map_one' := LinearMap.ext one_mul, map_mul' := fun a b => LinearMap.ext (mul_assoc a b),
    map_zero' := LinearMap.ext zero_mul, map_add' := fun a b => LinearMap.ext (add_mul a b) }

/-- Cyclic matrix representation `D →+* Matrix (Fin d) (Fin d) E` on the right `E`-basis `U ^ j`.
-/
noncomputable def cyclicMatRep (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    SkewLaurentSeries L σ →+* Matrix (Fin d) (Fin d) (LaurentSeries L) :=
  letI := rightEModule hd hσ
  (LinearMap.toMatrixAlgEquiv (basisE hd hσ)).toRingHom.comp (leftMulEnd hd hσ)

/-- Explicit coefficient formula for the `(i, j)` entry of `cyclicMatRep hd hσ x`. -/
@[scoped grind =]
theorem cyclicMatRep_apply_coeff (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1)
    (x : SkewLaurentSeries L σ) (i j : Fin d) (q : ℤ) :
    (cyclicMatRep hd hσ x i j).coeff q =
      ((σ : RingAut L) ^ (-(i : ℤ))) ((x * U ^ (j : ℕ)).coeff ((d : ℤ) * q + (i : ℤ))) := by
  let _ := rightEModule hd hσ
  change (LinearMap.toMatrix (basisE hd hσ) (basisE hd hσ) (leftMulEnd hd hσ x) i j).coeff q = _
  rw [LinearMap.toMatrix_apply, basisE_apply]
  rfl

/-- `cyclicMatRep` is injective for every `d > 0`. -/
theorem cyclicMatRep_injective (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) :
    Function.Injective (cyclicMatRep hd hσ) := fun _ _ h => SkewLaurentSeries.ext (funext fun k =>
  by
    let i := intModFin hd k
    have hi := intModFin_coe hd k
    have hdm := Int.emod_add_mul_ediv k (d : ℤ)
    have hcoeff := congrArg (fun M => (M i ⟨0, hd⟩).coeff (k / (d : ℤ))) h
    simp only [cyclicMatRep_apply_coeff, pow_zero, mul_one,
      show (d : ℤ) * (k / (d : ℤ)) + (i : ℤ) = k by omega] at hcoeff
    exact ((σ : RingAut L) ^ (-(i : ℤ))).injective hcoeff)

/-- `cyclicMatRep` evaluated on an arbitrary monomial `single n a`. -/
theorem cyclicMatRep_single (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (n : ℤ) (a : L)
    (i j : Fin d) :
    cyclicMatRep hd hσ (single n a) i j =
      if (n + (j : ℤ)) % (d : ℤ) = (i : ℤ) then
        HahnSeries.single ((n + (j : ℤ)) / (d : ℤ)) (((σ : RingAut L) ^ (-(i : ℤ))) a)
      else 0 := by
  let r := intModFin hd (n + (j : ℤ))
  have hr : (r : ℤ) = (n + (j : ℤ)) % (d : ℤ) := intModFin_coe hd (n + (j : ℤ))
  have hnj : n + (j : ℤ) = (d : ℤ) * ((n + (j : ℤ)) / (d : ℤ)) + (r : ℤ) := by
    linarith [Int.emod_add_mul_ediv (n + (j : ℤ)) (d : ℤ)]
  ext q
  rw [cyclicMatRep_apply_coeff, U_pow_eq_single, single_mul_single, map_one, mul_one, coeff_single]
  have hiff : ((d : ℤ) * q + (i : ℤ) = n + (j : ℤ)) ↔ q = (n + (j : ℤ)) / (d : ℤ) ∧ i = r := by
    conv_lhs => rw [hnj]
    exact int_mul_add_eq_iff q ((n + (j : ℤ)) / (d : ℤ)) i r
  simp_rw [hiff]
  by_cases hir : (n + (j : ℤ)) % (d : ℤ) = (i : ℤ)
  · have hi_eq : i = r := Fin.ext (by omega)
    rw [ite_eq_left hir, HahnSeries.coeff_single]
    simp only [hi_eq, and_true]
    split_ifs <;> simp
  · rw [ite_eq_right (fun h => hir (by rw [← hr, h.2])), map_zero, ite_eq_right hir,
      HahnSeries.coeff_zero]

/-- `cyclicMatRep` sends `C a` to the diagonal matrix `diag (j ↦ HahnSeries.C (σ ^ (-j) a))`. -/
@[simp, scoped grind =]
theorem cyclicMatRep_C (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (a : L) :
    cyclicMatRep hd hσ (C a) =
      Matrix.diagonal (fun j : Fin d => HahnSeries.C (((σ : RingAut L) ^ (-(j : ℤ))) a)) := by
  refine Matrix.ext fun i j => ?_
  rw [C_eq_single, cyclicMatRep_single, zero_add, Matrix.diagonal_apply,
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt),
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.isLt)]
  have hiff : ((j : ℤ) = (i : ℤ)) ↔ i = j := ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
  simp_rw [hiff]
  split_ifs <;> simp [HahnSeries.C_apply]

/-- `cyclicMatRep` sends `U ^ s` (`s : Fin d`) to the monomial cyclic-shift matrix. -/
@[simp, scoped grind =]
theorem cyclicMatRep_U_pow (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (s i j : Fin d) :
    cyclicMatRep hd hσ (U ^ (s : ℕ)) i j =
      if (j.val + s.val) % d = i.val then
        if j.val + s.val < d then 1 else HahnSeries.single 1 1
      else 0 := by
  rw [U_pow_eq_single, cyclicMatRep_single, map_one,
    show (s : ℤ) + (j : ℤ) = ((j.val + s.val : ℕ) : ℤ) by omega, ← Int.natCast_emod,
    ← Int.natCast_ediv]
  by_cases hm : (j.val + s.val) % d = i.val
  · rw [ite_eq_left (congrArg Nat.cast hm), ite_eq_left hm]
    by_cases hlt : j.val + s.val < d
    · rw [ite_eq_left hlt, Nat.div_eq_of_lt hlt, Nat.cast_zero, HahnSeries.single_zero_one]
    · have hdiv : (j.val + s.val) / d = 1 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by omega)))
          ((Nat.le_div_iff_mul_le hd).mpr (by omega))
      rw [ite_eq_right hlt, hdiv, Nat.cast_one]
  · rw [ite_eq_right (fun h => hm (Int.natCast_inj.mp h)), ite_eq_right hm]

/-- `cyclicMatRep` sends `U` to the cyclic shift with `Z = HahnSeries.single 1 1` at `(0, d - 1)`.
-/
@[simp, scoped grind =]
theorem cyclicMatRep_U (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (i j : Fin d) :
    cyclicMatRep hd hσ U i j =
      if j.val + 1 < d then if i.val = j.val + 1 then 1 else 0
      else if i.val = 0 then HahnSeries.single 1 1 else 0 := by
  rw [U_eq_single, cyclicMatRep_single, map_one,
    show (1 : ℤ) + (j : ℤ) = ((j.val + 1 : ℕ) : ℤ) by omega, ← Int.natCast_emod,
    ← Int.natCast_ediv]
  by_cases hlt : j.val + 1 < d
  · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.cast_zero,
      HahnSeries.single_zero_one]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hlt, show j.val + 1 = d by omega, Nat.mod_self, Nat.div_self hd,
      Nat.cast_zero, Nat.cast_one]
    split_ifs <;> first | rfl | omega

/-! ### Block matrices over `D` and the Division-Ring Rank Divisibility Theorem -/

/-- Entrywise application of `cyclicMatRep` to an `m × n` matrix over `SkewLaurentSeries L σ`. -/
noncomputable def blockMat (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (SkewLaurentSeries L σ)) :
    Matrix (Fin m × Fin d) (Fin n × Fin d) (LaurentSeries L) :=
  Matrix.of fun pi qj => cyclicMatRep hd hσ (A pi.1 qj.1) pi.2 qj.2

/-- Defining entry equation for `blockMat`. -/
@[simp, scoped grind =]
theorem blockMat_apply (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (SkewLaurentSeries L σ)) (p : Fin m) (i : Fin d) (q : Fin n)
    (j : Fin d) : blockMat hd hσ A (p, i) (q, j) = cyclicMatRep hd hσ (A p q) i j := by rfl

end PeriodicCommRing

section PeriodicField

variable {L : Type u} [Field L] {σ : L ≃+* L} {d : ℕ}

private noncomputable def vecEquiv (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) (k : ℕ) :
    letI := rightEModule hd hσ
    (Fin k → SkewLaurentSeries L σ) ≃ₗ[LaurentSeries L] (Fin k × Fin d → LaurentSeries L) :=
  letI := rightEModule hd hσ
  { toFun := fun v pi => (equivFunE hd hσ (v pi.1)) pi.2
    invFun := fun w p => (equivFunE hd hσ).symm (fun i => w (p, i))
    map_add' := fun _ _ => funext fun _ => by simp
    map_smul' := fun _ _ => funext fun _ => by simp
    left_inv := fun _ => funext fun _ => by simp
    right_inv := fun w => funext fun ⟨p, i⟩ =>
      congrFun ((equivFunE hd hσ).apply_symm_apply fun j => w (p, j)) i }

private theorem blockMat_mulVec_vecEquiv (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (SkewLaurentSeries L σ)) (v : Fin n → SkewLaurentSeries L σ) :
    letI := rightEModule hd hσ
    (blockMat hd hσ A).mulVec (vecEquiv hd hσ n v) = vecEquiv hd hσ m (A.mulVec v) := by
  let _ := rightEModule hd hσ
  funext ⟨p, i⟩
  change (∑ qj : Fin n × Fin d, cyclicMatRep hd hσ (A p qj.1) i qj.2 *
    (equivFunE hd hσ (v qj.1)) qj.2) = (equivFunE hd hσ (∑ q : Fin n, A p q * v q)) i
  rw [Fintype.sum_prod_type, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun q _ => congrFun (LinearMap.toMatrix_mulVec_repr (basisE hd hσ)
    (basisE hd hσ) (leftMulEnd hd hσ (A p q)) (v q)) i

/-- **Division-Ring Rank Divisibility Theorem:** `d ∣ (blockMat hd hσ A).rank` for every `m × n`
matrix `A` over `SkewLaurentSeries L σ` (`σ ^ d = 1`, `d > 0`). -/
theorem dvd_rank_blockMat (hd : 0 < d) (hσ : (σ : RingAut L) ^ d = 1) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (SkewLaurentSeries L σ)) : d ∣ (blockMat hd hσ A).rank := by
  let D := SkewLaurentSeries L σ
  let E := LaurentSeries L
  let _ : Module E D := rightEModule hd hσ
  let embedEOp : E →+* Dᵐᵒᵖ :=
    { toFun := fun e => MulOpposite.op (embedE hd hσ e), map_one' := by simp,
      map_mul' := fun e₁ e₂ => by rw [mul_comm e₁ e₂, map_mul, MulOpposite.op_mul],
      map_zero' := by simp, map_add' := fun _ _ => by rw [map_add, MulOpposite.op_add] }
  let _ : Module E Dᵐᵒᵖ := Module.compHom Dᵐᵒᵖ embedEOp
  have _ : IsScalarTower E Dᵐᵒᵖ Dᵐᵒᵖ := ⟨fun e c x => mul_assoc (embedEOp e) c x⟩
  let opE : D ≃ₗ[E] Dᵐᵒᵖ :=
    { toFun := MulOpposite.op, invFun := MulOpposite.unop, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have _ : Module.Finite E Dᵐᵒᵖ := Module.Finite.equiv ((equivFunE hd hσ).symm.trans opE)
  let fOp : (Fin n → Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] (Fin m → Dᵐᵒᵖ) :=
    { toFun := fun v p => MulOpposite.op (A.mulVec (fun q => MulOpposite.unop (v q)) p)
      map_add' := fun v₁ v₂ => funext fun p =>
        congrArg MulOpposite.op (congrFun (A.mulVec_add (fun q => MulOpposite.unop (v₁ q))
          (fun q => MulOpposite.unop (v₂ q))) p)
      map_smul' := fun c v => funext fun p => by
        change MulOpposite.op (∑ q : Fin n, A p q * (MulOpposite.unop (v q) * MulOpposite.unop c)) =
          c * MulOpposite.op (∑ q : Fin n, A p q * MulOpposite.unop (v q))
        rw [← MulOpposite.op_unop c, ← MulOpposite.op_mul, Finset.sum_mul]
        exact congrArg MulOpposite.op (Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm) }
  let R := LinearMap.range fOp
  let k := Module.finrank Dᵐᵒᵖ R
  let eR_E : R.restrictScalars E ≃ₗ[E] (Fin k → Dᵐᵒᵖ) :=
    { (Module.finBasis Dᵐᵒᵖ R).equivFun.toEquiv with
      map_add' := (Module.finBasis Dᵐᵒᵖ R).equivFun.map_add'
      map_smul' := fun e x => (Module.finBasis Dᵐᵒᵖ R).equivFun.map_smul (embedEOp e) x }
  let equivM : (Fin m → Dᵐᵒᵖ) ≃ₗ[E] (Fin m × Fin d → E) :=
    (LinearEquiv.piCongrRight fun _ => opE.symm).trans (vecEquiv hd hσ m)
  have hrange : Submodule.map equivM.toLinearMap (R.restrictScalars E) =
      LinearMap.range (blockMat hd hσ A).mulVecLin := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_range,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨vecEquiv hd hσ n (fun q => MulOpposite.unop (v q)),
        blockMat_mulVec_vecEquiv hd hσ A _⟩
    · rintro ⟨u, rfl⟩
      let v : Fin n → Dᵐᵒᵖ := fun q => MulOpposite.op ((vecEquiv hd hσ n).symm u q)
      refine ⟨fOp v, ⟨v, rfl⟩, ?_⟩
      change vecEquiv hd hσ m (A.mulVec ((vecEquiv hd hσ n).symm u)) = (blockMat hd hσ A).mulVec u
      rw [← blockMat_mulVec_vecEquiv hd hσ A, LinearEquiv.apply_symm_apply]
  exact ⟨k, by
    rw [← Matrix.finrank_range_mulVecLin, ← hrange,
      LinearEquiv.finrank_map_eq equivM (R.restrictScalars E), eR_E.finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← opE.finrank_eq, (equivFunE hd hσ).finrank_eq, Module.finrank_fin_fun,
      mul_comm]⟩

end PeriodicField

/-! ### Cyclic Laurent division algebras over `K`, central subfield `F₀`, and Vandermonde span -/

section PowEmbed

variable {K : Type u} [Semiring K]

/-- Embedding `K⸨W⸩ →+* K⸨Y⸩` sending `W ↦ Y ^ d` for `d > 0`. -/
noncomputable def powEmbed (d : ℕ) (hd : 0 < d) : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (d : ℤ))
    (fun _ _ h => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') h)
    (fun _ _ => mul_le_mul_iff_right₀ (by omega))

/-- Coefficient formula for `powEmbed`. -/
@[simp, scoped grind =]
theorem coeff_powEmbed (d : ℕ) (hd : 0 < d) (f : LaurentSeries K) (k : ℤ) :
    (powEmbed d hd f).coeff k = if (d : ℤ) ∣ k then f.coeff (k / (d : ℤ)) else 0 := by
  change (HahnSeries.embDomain _ f).coeff k = _
  by_cases hdvd : (d : ℤ) ∣ k
  · obtain ⟨q, rfl⟩ := hdvd
    rw [ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne')]
    exact HahnSeries.embDomain_coeff (a := q)
  · rw [ite_eq_right hdvd]
    exact HahnSeries.embDomain_of_notMem_range fun ⟨q, hq⟩ => hdvd ⟨q, hq.symm⟩

/-- `powEmbed` is injective. -/
theorem powEmbed_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (powEmbed (K := K) d hd) := fun _ _ h => HahnSeries.ext (funext fun q => by
  have hk := congrArg (fun s : LaurentSeries K => s.coeff ((d : ℤ) * q)) h
  simpa [Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne')] using hk)

/-- Coefficientwise embedding `K⸨W⸩⸨Z⸩ →+* K⸨Y⸩⸨Z⸩` induced by `W ↦ Y ^ d`. -/
noncomputable def embedF0ToE (d : ℕ) (hd : 0 < d) :
    LaurentSeries (LaurentSeries K) →+* LaurentSeries (LaurentSeries K) :=
  Cslib.RingTheory.LaurentSeries.mapHom (powEmbed d hd)

/-- Coefficient formula for `embedF0ToE`. -/
@[simp, scoped grind =]
theorem coeff_embedF0ToE (d : ℕ) (hd : 0 < d) (c : LaurentSeries (LaurentSeries K)) (q : ℤ) :
    (embedF0ToE d hd c).coeff q = powEmbed d hd (c.coeff q) := by rfl

/-- `embedF0ToE` is injective. -/
theorem embedF0ToE_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (embedF0ToE (K := K) d hd) :=
  Cslib.RingTheory.LaurentSeries.mapHom_injective (powEmbed_injective d hd)

end PowEmbed

section CyclicAlgebra

variable {K : Type u} [Field K]

private noncomputable def scaleFun (c : K) (f : LaurentSeries K) : LaurentSeries K :=
  ⟨fun k => c ^ k * f.coeff k, f.isPWO_support.mono fun _ hk h0 => hk (by simp [h0])⟩

/-- The `K`-automorphism of `K⸨Y⸩` scaling `Y ↦ ζ * Y` (`a_k ↦ ζ ^ k * a_k`). -/
noncomputable def scaleAut (ζ : K) (hζ : ζ ≠ 0) : LaurentSeries K ≃+* LaurentSeries K where
  toFun := scaleFun ζ
  invFun := scaleFun ζ⁻¹
  left_inv f := HahnSeries.ext (funext fun k => by
    simp [scaleFun, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero k hζ)])
  right_inv f := HahnSeries.ext (funext fun k => by
    simp [scaleFun, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hζ)])
  map_add' _ _ := HahnSeries.ext (funext fun _ => mul_add _ _ _)
  map_mul' f g := HahnSeries.ext (funext fun q => by
    change ζ ^ q * (f * g).coeff q = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr (Finset.ext fun ⟨_, _⟩ => by
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, scaleFun, ne_eq, mul_eq_zero,
        zpow_ne_zero _ hζ, false_or]) fun ij hij => ?_
    have hq := (Finset.mem_antidiagonal.mp hij).2.2
    change ζ ^ q * (f.coeff ij.1 * g.coeff ij.2) =
      (ζ ^ ij.1 * f.coeff ij.1) * (ζ ^ ij.2 * g.coeff ij.2)
    rw [← hq, zpow_add₀ hζ]
    ring)

/-- Coefficient formula for `scaleAut`. -/
@[simp, scoped grind =]
theorem coeff_scaleAut (ζ : K) (hζ : ζ ≠ 0) (f : LaurentSeries K) (k : ℤ) :
    (scaleAut ζ hζ f).coeff k = ζ ^ k * f.coeff k := by rfl

/-- Iterated integer power of `scaleAut` scales the `k`-th coefficient by `ζ ^ (m * k)`. -/
@[simp, scoped grind =]
theorem coeff_scaleAut_zpow (ζ : K) (hζ : ζ ≠ 0) (m : ℤ) (f : LaurentSeries K) (k : ℤ) :
    (((scaleAut ζ hζ : RingAut (LaurentSeries K)) ^ m) f).coeff k = ζ ^ (m * k) * f.coeff k := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add]
    change (scaleAut ζ hζ (((scaleAut ζ hζ : RingAut (LaurentSeries K)) ^ (n : ℤ)) f)).coeff k = _
    rw [coeff_scaleAut, ih, ← mul_assoc, ← zpow_add₀ hζ, show k + (n : ℤ) * k = (1 + n) * k by ring]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one]
    change ζ⁻¹ ^ k *
      (((scaleAut ζ hζ : RingAut (LaurentSeries K)) ^ (-(n : ℤ))) f).coeff k = _
    rw [ih, ← mul_assoc, inv_zpow, ← zpow_neg, ← zpow_add₀ hζ,
      show -k + -(n : ℤ) * k = (-1 + -(n : ℤ)) * k by ring]

/-- Action of `(scaleAut ζ) ^ m` on a monomial `HahnSeries.single k a`. -/
@[simp, scoped grind =]
theorem scaleAut_zpow_single (ζ : K) (hζ : ζ ≠ 0) (m k : ℤ) (a : K) :
    ((scaleAut ζ hζ : RingAut (LaurentSeries K)) ^ m) (HahnSeries.single k a) =
      HahnSeries.single k (ζ ^ (m * k) * a) := HahnSeries.ext (funext fun n => by
  rw [coeff_scaleAut_zpow, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with hn
  · exact hn ▸ rfl
  · exact mul_zero _)

/-- If `ζ ^ d = 1`, then `scaleAut ζ` has order dividing `d`. -/
theorem scaleAut_pow_eq_one {d : ℕ} {ζ : K} (hζ : ζ ≠ 0) (hζd : ζ ^ d = 1) :
    (scaleAut ζ hζ : RingAut (LaurentSeries K)) ^ d = 1 := by
  ext f k
  rw [← zpow_natCast, coeff_scaleAut_zpow, zpow_mul, zpow_natCast, hζd, one_zpow, one_mul]
  rfl

/-- Every power of `scaleAut ζ` fixes the image of `powEmbed d hd` when `ζ ^ d = 1`. -/
@[simp, scoped grind =]
theorem scaleAut_zpow_powEmbed {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0) (hζd : ζ ^ d = 1)
    (m : ℤ) (f : LaurentSeries K) :
    ((scaleAut ζ hζ : RingAut (LaurentSeries K)) ^ m) (powEmbed d hd f) = powEmbed d hd f :=
  HahnSeries.ext (funext fun k => by
    rw [coeff_scaleAut_zpow, coeff_powEmbed]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [show m * ((d : ℤ) * q) = (d : ℤ) * (m * q) by ring, zpow_mul, zpow_natCast, hζd,
        one_zpow, one_mul]
    · exact mul_zero _)

/-- The central subfield `F₀ = K⸨Y^d⸩⸨U^d⸩` inside `E = K⸨Y⸩⸨U^d⸩`. -/
noncomputable def centralSubfieldE (K : Type u) [Field K] (d : ℕ) (hd : 0 < d) :
    Subfield (LaurentSeries (LaurentSeries K)) := (embedF0ToE (K := K) d hd).fieldRange

/-- Membership characterization for `centralSubfieldE`. -/
@[simp, scoped grind =]
theorem mem_centralSubfieldE_iff {d : ℕ} (hd : 0 < d) {e : LaurentSeries (LaurentSeries K)} :
    e ∈ centralSubfieldE K d hd ↔ ∃ c, embedF0ToE d hd c = e := by rfl

/-- Every scalar `a : K` embeds as `HahnSeries.C (HahnSeries.C a)` in `centralSubfieldE`. -/
theorem C_C_mem_centralSubfieldE {d : ℕ} (hd : 0 < d) (a : K) :
    HahnSeries.C (HahnSeries.C a) ∈ centralSubfieldE K d hd :=
  ⟨HahnSeries.C (HahnSeries.C a), by
    ext q k
    rw [coeff_embedF0ToE, coeff_powEmbed, HahnSeries.C_apply, HahnSeries.coeff_single]
    rcases eq_or_ne q 0 with rfl | hq
    · rw [ite_eq_left rfl, HahnSeries.C_apply]
      by_cases hdvd : (d : ℤ) ∣ k
      · obtain ⟨t, rfl⟩ := hdvd
        simp [HahnSeries.coeff_single, hd.ne',
          Int.mul_ediv_cancel_left t (Int.natCast_ne_zero.mpr hd.ne')]
      · rw [ite_eq_right hdvd, HahnSeries.coeff_single, ite_eq_right fun h => hdvd (by simp [h])]
    · simp [hq]⟩

/-- The central subfield `F₀ = K⸨Y^d⸩⸨U^d⸩` is infinite (for every field `K` and `d > 0`). -/
instance infinite_centralSubfieldE (d : ℕ) (hd : 0 < d) : Infinite (centralSubfieldE K d hd) :=
  Infinite.of_injective
    (fun n : ℕ => (⟨embedF0ToE d hd (HahnSeries.single (n : ℤ) 1), ⟨_, rfl⟩⟩ :
      centralSubfieldE K d hd)) fun m n h => by_contra fun hne => by
    have h2 := congrArg (fun s : LaurentSeries (LaurentSeries K) => s.coeff (m : ℤ))
      (embedF0ToE_injective d hd (congrArg Subtype.val h))
    simp only [HahnSeries.coeff_single_same, HahnSeries.coeff_single,
      ite_eq_right (show (m : ℤ) ≠ (n : ℤ) by omega)] at h2
    exact one_ne_zero h2

private noncomputable def coordE (d : ℕ) (hd : 0 < d) (e : LaurentSeries (LaurentSeries K))
    (r : Fin d) : centralSubfieldE K d hd :=
  ⟨embedF0ToE d hd ⟨fun q => ⟨fun t => (e.coeff q).coeff ((d : ℤ) * t + (r : ℤ)),
      Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨((e.coeff q).order - (r : ℤ)) / (d : ℤ) - 1,
        fun t ht => by
          have hge : (e.coeff q).order ≤ (d : ℤ) * t + (r : ℤ) :=
            by_contra fun h => ht (by simp [HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp h)])
          have h1 : ((e.coeff q).order - (r : ℤ)) / (d : ℤ) ≤ t :=
            Int.ediv_le_of_le_mul (by omega) (by linarith [mul_comm (d : ℤ) t])
          omega⟩)⟩,
    e.isPWO_support.mono fun _ hq h0 => hq (HahnSeries.ext (funext fun _ => by simp [h0]))⟩,
    ⟨_, rfl⟩⟩

private theorem coordE_coeff (d : ℕ) (hd : 0 < d) (e : LaurentSeries (LaurentSeries K))
    (r : Fin d) (q k : ℤ) :
    (((coordE d hd e r).val.coeff q).coeff k) =
      if (d : ℤ) ∣ k then (e.coeff q).coeff (k + (r : ℤ)) else 0 := by
  change (powEmbed d hd _).coeff k = _
  rw [coeff_powEmbed]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    rw [Int.mul_ediv_cancel_left t (Int.natCast_ne_zero.mpr hd.ne')]
  · rfl

private theorem sum_coordE_mul_Y_pow {d : ℕ} (hd : 0 < d) (e : LaurentSeries (LaurentSeries K)) :
    ∑ r : Fin d, (coordE d hd e r).val * HahnSeries.C (HahnSeries.single (r : ℤ) 1) = e := by
  ext q k
  rw [HahnSeries.coeff_sum, HahnSeries.coeff_sum, Finset.sum_eq_single (intModFin hd k)
    (fun r _ hrs => by
      rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_mul_single,
        mul_one, coordE_coeff, ite_eq_right fun hdvd => hrs (Fin.ext (Int.natCast_inj.mp
          (((int_dvd_sub_fin_iff k r).mp hdvd).symm.trans (intModFin_coe hd k).symm)))])
      (fun h => absurd (Finset.mem_univ _) h),
    HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, HahnSeries.coeff_mul_single, mul_one,
    coordE_coeff, ite_eq_left ((int_dvd_sub_fin_iff k _).mpr (intModFin_coe hd k).symm),
    sub_add_cancel]

private theorem coordE_sum {d : ℕ} (hd : 0 < d) (c : Fin d → centralSubfieldE K d hd) (i : Fin d) :
    coordE d hd (∑ r : Fin d, (c r).val * HahnSeries.C (HahnSeries.single (r : ℤ) 1)) i = c i := by
  obtain ⟨ci, hci⟩ := (c i).property
  have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  refine Subtype.ext (HahnSeries.ext (funext fun q => HahnSeries.ext (funext fun k => ?_)))
  rw [coordE_coeff, ← hci, coeff_embedF0ToE, coeff_powEmbed]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    rw [Int.mul_ediv_cancel_left t hd0, HahnSeries.coeff_sum, HahnSeries.coeff_sum,
      Finset.sum_eq_single i (fun r _ hri => by
        obtain ⟨cr, hcr⟩ := (c r).property
        rw [← hcr, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, coeff_embedF0ToE,
          HahnSeries.coeff_mul_single, mul_one, coeff_powEmbed,
          ite_eq_right fun ⟨u, hu⟩ => hri ((int_mul_add_eq_iff t u i r).mp (by omega)).2.symm])
        (fun h => absurd (Finset.mem_univ i) h),
      ← hci, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, coeff_embedF0ToE,
      HahnSeries.coeff_mul_single, mul_one, add_sub_cancel_right, coeff_powEmbed,
      ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left t hd0]
  · rfl

/-- The commutative intermediate field `E = K⸨Y⸩⸨U^d⸩` has degree `d` over `F₀ = K⸨Y^d⸩⸨U^d⸩`. -/
theorem finrank_E_over_centralSubfieldE (d : ℕ) (hd : 0 < d) :
    Module.finrank (centralSubfieldE K d hd) (LaurentSeries (LaurentSeries K)) = d := by
  let eEquiv : LaurentSeries (LaurentSeries K) ≃ₗ[centralSubfieldE K d hd]
      (Fin d → centralSubfieldE K d hd) :=
    { toFun := coordE d hd
      invFun := fun c => ∑ r : Fin d, (c r).val * HahnSeries.C (HahnSeries.single (r : ℤ) 1)
      map_add' := fun _ _ => funext fun _ => Subtype.ext (HahnSeries.ext (funext fun _ =>
        HahnSeries.ext (funext fun _ => by
          rw [Pi.add_apply, Subfield.coe_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
            coordE_coeff, coordE_coeff, coordE_coeff]
          split_ifs <;> simp)))
      map_smul' := fun a e => funext fun _ => by
        change coordE d hd (a.val * e) _ = a * coordE d hd e _
        rw [show a.val * e = ∑ s : Fin d, (a * coordE d hd e s).val *
            HahnSeries.C (HahnSeries.single (s : ℤ) 1) by
          conv_lhs => rw [← sum_coordE_mul_Y_pow hd e]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [Subfield.coe_mul, mul_assoc], coordE_sum]
      left_inv := sum_coordE_mul_Y_pow hd
      right_inv := fun c => funext (coordE_sum hd c) }
  rw [eEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Every element of `centralSubfieldE` embeds into the center of `K⸨Y⸩((U; Y ↦ ζY))`. -/
theorem embedE_comm_of_mem_centralSubfieldE {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0)
    (hζd : ζ ^ d = 1) {e : LaurentSeries (LaurentSeries K)} (he : e ∈ centralSubfieldE K d hd)
    (x : SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ)) :
    embedE hd (scaleAut_pow_eq_one hζ hζd) e * x =
      x * embedE hd (scaleAut_pow_eq_one hζ hζd) e := by
  obtain ⟨c, rfl⟩ := he
  let hσ := scaleAut_pow_eq_one hζ hζd
  obtain ⟨me, hme⟩ := exists_coeff_eq_zero_of_lt (embedE hd hσ (embedF0ToE d hd c))
  obtain ⟨mx, hmx⟩ := exists_coeff_eq_zero_of_lt x
  refine SkewLaurentSeries.ext (funext fun n => ?_)
  rw [coeff_mul_eq_sum hme hmx n, coeff_mul_eq_sum hmx hme n]
  refine Finset.sum_bij (fun i _ => n - i)
    (fun _ hi => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hi).2],
      by linarith [(Finset.mem_Icc.mp hi).1]⟩) (fun _ _ _ _ _ => by omega)
    (fun j hj => ⟨n - j, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hj).2],
      by linarith [(Finset.mem_Icc.mp hj).1]⟩, by omega⟩) fun i _ => ?_
  rw [sub_sub_cancel]
  simp only [coeff_embedE]
  split_ifs with hdi
  · obtain ⟨q, hq⟩ := hdi
    rw [hq, zpowAut_mul_period hσ q, ← hq, coeff_embedF0ToE,
      scaleAut_zpow_powEmbed hd hζ hζd, mul_comm]
  · rw [zero_mul, map_zero, mul_zero]

/-- Central `F₀`-algebra structure on `K⸨Y⸩((U; Y ↦ ζY))` over `F₀ = centralSubfieldE K d hd`. -/
@[instance_reducible]
noncomputable def centralSubfieldAlgebraD {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0)
    (hζd : ζ ^ d = 1) :
    Algebra (centralSubfieldE K d hd) (SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ)) :=
  let hσ := scaleAut_pow_eq_one hζ hζd
  { smul := fun a x => embedE hd hσ a.val * x
    algebraMap := (embedE hd hσ).comp (centralSubfieldE K d hd).subtype
    commutes' := fun a x => embedE_comm_of_mem_centralSubfieldE hd hζ hζd a.property x
    smul_def' := fun _ _ => rfl }

/-- Defining `algebraMap` equation for `centralSubfieldAlgebraD`. -/
theorem centralSubfieldAlgebraD_algebraMap {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0)
    (hζd : ζ ^ d = 1) (a : centralSubfieldE K d hd) :
    letI := centralSubfieldAlgebraD hd hζ hζd
    algebraMap (centralSubfieldE K d hd)
      (SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ)) a =
      embedE hd (scaleAut_pow_eq_one hζ hζd) a.val := by rfl

/-- Dimension `dim_{F₀} D = d²` over the central subfield `F₀ = centralSubfieldE K d hd`. -/
theorem finrank_D_over_centralSubfieldE {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0)
    (hζd : ζ ^ d = 1) :
    letI := centralSubfieldAlgebraD hd hζ hζd
    Module.finrank (centralSubfieldE K d hd)
      (SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ)) = d * d := by
  let hσ := scaleAut_pow_eq_one hζ hζd
  let _ := centralSubfieldAlgebraD hd hζ hζd
  let eDF : SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ) ≃ₗ[centralSubfieldE K d hd]
      (Fin d → LaurentSeries (LaurentSeries K)) :=
    { (equivFunE hd hσ).toEquiv with
      map_add' := (equivFunE hd hσ).map_add'
      map_smul' := fun a x => by
        change coord hd (embedE hd hσ a.val * x) = fun j => a.val * coord hd x j
        rw [embedE_comm_of_mem_centralSubfieldE hd hζ hζd a.property x]
        exact (equivFunE hd hσ).map_smul a.val x }
  have _ : Module.Finite (centralSubfieldE K d hd) (LaurentSeries (LaurentSeries K)) :=
    Module.finite_of_finrank_pos ((finrank_E_over_centralSubfieldE (K := K) d hd).symm ▸ hd)
  rw [eDF.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, finrank_E_over_centralSubfieldE d hd]

/-- `cyclicMatRep` commutes with scalars from `F₀ = centralSubfieldE K d hd`. -/
theorem cyclicMatRep_embedE_mem_centralSubfieldE {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0)
    (hζd : ζ ^ d = 1) {e : LaurentSeries (LaurentSeries K)} (he : e ∈ centralSubfieldE K d hd) :
    cyclicMatRep hd (scaleAut_pow_eq_one hζ hζd) (embedE hd (scaleAut_pow_eq_one hζ hζd) e) =
      Matrix.scalar (Fin d) e := by
  let hσ := scaleAut_pow_eq_one hζ hζd
  refine Matrix.ext fun i j => HahnSeries.ext (funext fun q => ?_)
  rw [cyclicMatRep_apply_coeff,
    embedE_comm_of_mem_centralSubfieldE hd hζ hζd he ((U (σ := scaleAut ζ hζ)) ^ (j : ℕ)),
    U_pow_eq_single, coeff_single_mul, one_mul, coeff_embedE, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [add_sub_cancel_right, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne'), ← zpowAut_add, neg_add_cancel,
      ite_eq_left rfl, zpowAut, zpow_zero]
    rfl
  · rw [ite_eq_right fun ⟨r, hr⟩ => hij ((int_mul_add_eq_iff q r i j).mp (by omega)).2,
      map_zero, map_zero, ite_eq_right hij, HahnSeries.coeff_zero]

/-- The `F₀`-algebra embedding `D →ₐ[F₀] Matrix (Fin d) (Fin d) E` induced by `cyclicMatRep`. -/
noncomputable def cyclicMatRepAlgHom {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0) (hζd : ζ ^ d = 1) :
    letI := centralSubfieldAlgebraD hd hζ hζd
    SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ) →ₐ[centralSubfieldE K d hd]
      Matrix (Fin d) (Fin d) (LaurentSeries (LaurentSeries K)) :=
  letI := centralSubfieldAlgebraD hd hζ hζd
  { toRingHom := cyclicMatRep hd (scaleAut_pow_eq_one hζ hζd)
    commutes' := fun a => cyclicMatRep_embedE_mem_centralSubfieldE hd hζ hζd a.property }

/-- Defining evaluation equation for `cyclicMatRepAlgHom`. -/
@[simp, scoped grind =]
theorem cyclicMatRepAlgHom_apply {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : ζ ≠ 0) (hζd : ζ ^ d = 1)
    (x : SkewLaurentSeries (LaurentSeries K) (scaleAut ζ hζ)) :
    cyclicMatRepAlgHom hd hζ hζd x = cyclicMatRep hd (scaleAut_pow_eq_one hζ hζd) x := by rfl

/-- The `d²` matrices `cyclicMatRep (C (Y ^ r) * U ^ s)` span `Matrix (Fin d) (Fin d) E` over `E`.
-/
theorem span_cyclicMatRep_monomials {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    let hσ := scaleAut_pow_eq_one (hζ.ne_zero hd.ne') hζ.pow_eq_one
    Submodule.span (LaurentSeries (LaurentSeries K))
      (Set.range fun rs : Fin d × Fin d =>
        cyclicMatRep hd hσ (C (HahnSeries.single (rs.1 : ℤ) 1) * U ^ (rs.2 : ℕ))) = ⊤ := by
  have _ : NeZero d := ⟨hd.ne'⟩
  let hσ := scaleAut_pow_eq_one (hζ.ne_zero hd.ne') hζ.pow_eq_one
  let E := LaurentSeries (LaurentSeries K)
  let Y (r : Fin d) : LaurentSeries K := HahnSeries.single (r : ℤ) 1
  let S : Submodule E (Matrix (Fin d) (Fin d) E) := Submodule.span E (Set.range fun rs : Fin d ×
    Fin d => cyclicMatRep hd hσ (C (Y rs.1) * U ^ (rs.2 : ℕ)))
  let φ : K →+* E := (HahnSeries.C : LaurentSeries K →+* E).comp HahnSeries.C
  let V : Matrix (Fin d) (Fin d) K := Matrix.vandermonde fun j : Fin d => ζ⁻¹ ^ (j : ℕ)
  let y (r : Fin d) : E := HahnSeries.C (Y r)
  have hVmul : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr fun j₁ j₂ h => Fin.ext (hζ.inv.injOn_pow
      (Finset.mem_range.mpr j₁.isLt) (Finset.mem_range.mpr j₂.isLt) h)))
  have hdiag (i : Fin d) : ∑ r : Fin d, (φ (V⁻¹ r i) * (y r)⁻¹) • cyclicMatRep hd hσ (C (Y r)) =
      Matrix.diagonal (Pi.single i 1) := Matrix.ext fun a b => by
    simp only [cyclicMatRep_C, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Pi.single_apply, show (if a = i then (1 : E) else 0) =
        φ ((V * V⁻¹) a i) by rw [hVmul, Matrix.one_apply, apply_ite φ, map_one, map_zero],
        Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hV : ζ ^ (-(a : ℤ) * (r : ℤ)) = V a r := by simp [V, zpow_mul]
      rw [ite_eq_left rfl, scaleAut_zpow_single, mul_one, hV, show HahnSeries.single (r : ℤ)
        (V a r) = HahnSeries.C (V a r) * Y r by simp [Y, HahnSeries.C_apply], map_mul]
      change φ (V⁻¹ r i) * (y r)⁻¹ * (φ (V a r) * y r) = φ (V a r * V⁻¹ r i)
      rw [mul_assoc, mul_left_comm (y r)⁻¹,
        inv_mul_cancel₀ (HahnSeries.single_ne_zero (HahnSeries.single_ne_zero one_ne_zero)),
        mul_one, map_mul, mul_comm]
    · simp [hab]
  have hsingle_mem (i j : Fin d) : Matrix.single i j (1 : E) ∈ S := by
    let s : Fin d := i - j
    let c : E := if j.val + s.val < d then 1 else HahnSeries.single 1 1
    have hprod : Matrix.diagonal (Pi.single i (1 : E)) * cyclicMatRep hd hσ (U ^ (s : ℕ)) =
        c • Matrix.single i j 1 := Matrix.ext fun a b => by
      rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, Pi.single_apply, smul_eq_mul]
      by_cases hai : a = i
      · subst hai
        have hiff : (b.val + s.val) % d = a.val ↔ b = j := by
          rw [← Fin.val_add, Fin.val_inj, ← eq_sub_iff_add_eq, sub_sub_cancel]
        rcases eq_or_ne b j with rfl | hbj
        · simp [cyclicMatRep_U_pow, hiff, c]
        · simp [cyclicMatRep_U_pow, hiff, hbj, hbj.symm]
      · simp [hai, Ne.symm hai]
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      split_ifs <;> first | exact one_ne_zero | exact HahnSeries.single_ne_zero one_ne_zero
    have hsmul := Submodule.smul_mem S c⁻¹ (show c • Matrix.single i j (1 : E) ∈ S by
      rw [← hprod, ← hdiag i, Finset.sum_mul]
      exact Submodule.sum_mem S fun r _ => (Matrix.ext fun _ _ => by
        simp only [map_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          mul_assoc] :
        (φ (V⁻¹ r i) * (y r)⁻¹) • cyclicMatRep hd hσ (C (Y r)) * cyclicMatRep hd hσ (U ^ (s : ℕ)) =
        (φ (V⁻¹ r i) * (y r)⁻¹) • cyclicMatRep hd hσ (C (Y r) * U ^ (s : ℕ))) ▸
        Submodule.smul_mem S _ (Submodule.subset_span ⟨(r, s), rfl⟩))
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul
  exact eq_top_iff.mpr fun A _ => (show A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : E) from
    Matrix.ext fun _ _ => by simp [Matrix.single_apply, ite_and]) ▸ Submodule.sum_mem S fun _ _ =>
    Submodule.sum_mem S fun _ _ => Submodule.smul_mem S _ (hsingle_mem _ _)

/-- `Submodule.span E (Set.range cyclicMatRep) = ⊤` for a primitive `d`-th root of unity `ζ`. -/
theorem span_range_cyclicMatRep {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    let hσ := scaleAut_pow_eq_one (hζ.ne_zero hd.ne') hζ.pow_eq_one
    Submodule.span (LaurentSeries (LaurentSeries K)) (Set.range (cyclicMatRep hd hσ)) = ⊤ :=
  eq_top_iff.mpr ((span_cyclicMatRep_monomials hd hζ).symm ▸ Submodule.span_mono fun _ ⟨rs, hr⟩ =>
    ⟨C (HahnSeries.single (rs.1 : ℤ) 1) * U ^ (rs.2 : ℕ), hr⟩)

/-- Explicit `E`-basis of `Matrix (Fin d) (Fin d) E` inside `Set.range cyclicMatRep`. -/
noncomputable def cyclicMatRepBasis {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    Module.Basis (Fin d × Fin d) (LaurentSeries (LaurentSeries K))
      (Matrix (Fin d) (Fin d) (LaurentSeries (LaurentSeries K))) :=
  basisOfTopLeSpanOfCardEqFinrank
    (fun rs : Fin d × Fin d =>
      cyclicMatRep hd (scaleAut_pow_eq_one (hζ.ne_zero hd.ne') hζ.pow_eq_one)
        (C (HahnSeries.single (rs.1 : ℤ) 1) * U ^ (rs.2 : ℕ)))
    (span_cyclicMatRep_monomials hd hζ).ge (by simp [Module.finrank_matrix])

/-- Defining evaluation equation for `cyclicMatRepBasis`. -/
@[simp, scoped grind =]
theorem cyclicMatRepBasis_apply {d : ℕ} (hd : 0 < d) {ζ : K} (hζ : IsPrimitiveRoot ζ d)
    (r s : Fin d) :
    cyclicMatRepBasis hd hζ (r, s) =
      cyclicMatRep hd (scaleAut_pow_eq_one (hζ.ne_zero hd.ne') hζ.pow_eq_one)
        (C (HahnSeries.single (r : ℤ) 1) * U ^ (s : ℕ)) := by
  unfold cyclicMatRepBasis
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

end CyclicAlgebra

/-! ### Concrete `d = 2` quaternion-like non-vacuity witness -/

private example :
    ∃ hσ : (scaleAut (-1 : ℚ) (by norm_num) : RingAut (LaurentSeries ℚ)) ^ 2 = 1,
      let I : SkewLaurentSeries (LaurentSeries ℚ) (scaleAut (-1 : ℚ) (by norm_num)) :=
        C (HahnSeries.single 1 1)
      let J : SkewLaurentSeries (LaurentSeries ℚ) (scaleAut (-1 : ℚ) (by norm_num)) := U
      J * I = -(I * J) ∧ (I + J) * (I + J)⁻¹ = 1 ∧
        2 ∣ (blockMat (by decide : 0 < 2) hσ !![I + J]).rank ∧
        (blockMat (by decide : 0 < 2) hσ !![I + J]).rank = 2 := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  let hσ := scaleAut_pow_eq_one (hζ.ne_zero (by decide)) hζ.pow_eq_one
  refine ⟨hσ, ?_⟩
  extract_lets I J
  have hanti : J * I = -(I * J) := by
    have hscaleY : scaleAut (-1 : ℚ) (by norm_num) (HahnSeries.single 1 1) =
        -(HahnSeries.single 1 1) := by
      simpa using scaleAut_zpow_single (-1 : ℚ) (by norm_num) 1 1 1
    rw [show J * I = U * C (HahnSeries.single 1 1) from rfl, U_mul_C, hscaleY, map_neg, neg_mul]
  have hne : I + J ≠ 0 := fun h0 =>
    one_ne_zero (α := LaurentSeries ℚ) (by simpa [I, J] using congrArg (fun f => f.coeff 1) h0)
  let M := blockMat (by decide : 0 < 2) hσ !![I + J]
  have hdvd : 2 ∣ M.rank := dvd_rank_blockMat (by decide) hσ !![I + J]
  have hrank : M.rank = 2 := by
    have hle : M.rank ≤ 2 :=
      Matrix.finrank_range_mulVecLin M ▸ (Submodule.finrank_le _).trans (by simp)
    have hpos : 0 < M.rank := by_contra fun h0 => by
      have hbot : LinearMap.range M.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (Matrix.finrank_range_mulVecLin M ▸ Nat.eq_zero_of_not_pos h0)
      let v : Fin 1 × Fin 2 → LaurentSeries (LaurentSeries ℚ) := Pi.single (0, 0) 1
      have h00 := congrFun ((Submodule.mem_bot _).mp
        (hbot ▸ LinearMap.mem_range_self M.mulVecLin v)) ((0 : Fin 1), (0 : Fin 2))
      simp [M, v, I, J, Matrix.mulVec_single, map_add, cyclicMatRep_C, cyclicMatRep_U] at h00
    obtain ⟨k, hk⟩ := hdvd
    omega
  exact ⟨hanti, mul_inv_cancel₀ hne, hdvd, hrank⟩

end SkewLaurentSeries

end Cslib.RingTheory
