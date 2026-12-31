/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.GabberGalil
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
public import CslibFrontier.Probability.SmallBias.TaShma.Starter
import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel

/-!
# Expander-walk parity sampling and Theorem 8 bounds

This module formalizes ordinary expander-walk bias amplification
([Ta-Shma, Section 3, Theorem 15, pp. 14-16][TaShma2017]) and derives the unconditional
polynomial-in-`(1 / ε)` linear-in-`k` bias and support-size bounds of
[Ta-Shma, Theorem 8, pp. 10 and 17][TaShma2017] using powered Gabber-Galil expanders:

1. **Ordinary expander-walk parity sampling (`Cslib.BitString.expanderParityWalk`):**
   A `t`-step walk `p = (v, k)` on `G : RotationMap V D` outputs the parity sum
   `∑ r : Fin (t + 1), Z (G.walkAt p r)`. Its bias at `S : Finset ι` equals
   `|V|⁻¹ ⟪1, ((diagSign χ_S * walkOp G) ^ t * diagSign χ_S) 1⟫`
   (`bias_expanderParityWalk_eq_inner`, Theorem 15(1)-(3)), yielding
   `(ε₀ + 2 * λ(G)) ^ (t / 2)`-bias (`isSmallBias_expanderParityWalk`, Theorem 15(5)). For one step
   (`rozenmanWigdersonSample`), `abs_expect_diagSign_walk_diagSign_le` gives the sharper
   Rozenman-Wigderson bound `ε₀ ^ 2 + λ(G)` (`isSmallBias_rozenmanWigderson`,
   `isSmallBias_expanderParityWalk_one`).
2. **Unconditional `O(k / ε ^ c)` small-bias spaces
   (`Cslib.BitString.expanderWalkSmallBias`):**
   Combines `justesenStarter k`, `modPadGridSample` (`q = 512`), and `(gabberGalil m₀).pow 170`
   (`λ ≤ 1 / 1024`), giving `((1 / 2) ^ κ)`-biased spaces (`isSmallBias_expanderWalkSmallBias`)
   of size `≤ 2 ^ 32 * k * (2 ^ expanderWalkExp) ^ κ` (`expanderWalkSmallBiasSize_le`) and, for
   every `0 < ε ≤ 1`, `ε`-biased spaces of size `O(k / ε ^ expanderWalkExp)`
   (`isSmallBias_expanderWalkSmallBias_precision`, `expanderWalkSmallBiasSize_precision_le`).

The sample space `expanderWalkSmallBias` is a `noncomputable` mathematical construction. This module
certifies only its bias and support-size bounds; deterministic polynomial-time constructibility
(`ComputableInPolyTime`, [Ta-Shma, Definition 5 and Lemma 16, pp. 9 and 17][TaShma2017]) is not
certified here.

## Main definitions

* `Cslib.BitString.expanderParityWalk`, `Cslib.BitString.rozenmanWigdersonSample`: `t`-step and
  one-edge expander parity sample spaces.
* `Cslib.BitString.expanderWalkSmallBiasSize`, `Cslib.BitString.expanderWalkSmallBias`,
  `Cslib.BitString.expanderWalkPrecision`: unconditional linear-in-`k`, polynomial-in-`(1 / ε)`
  small-bias sample space (`noncomputable`).

## Main results

* `Cslib.RotationMap.expect_prod_sign_walkAt_eq_ofLp`: fixed-vertex sign-product expectation
  along a `t`-step rotation-map walk.
* `Cslib.BitString.bias_expanderParityWalk_eq_inner`,
  `Cslib.BitString.isSmallBias_expanderParityWalk`: algebraic parity-walk identity and
  `(ε₀ + 2 * λ(G)) ^ (t / 2)` bias amplification [Ta-Shma, Theorem 15, pp. 15-16][TaShma2017].
* `Cslib.BitString.isSmallBias_rozenmanWigderson`,
  `Cslib.BitString.isSmallBias_expanderParityWalk_one`: Rozenman-Wigderson `ε₀ ^ 2 + λ(G)`
  one-edge bias amplification.
* `Cslib.BitString.twentyThree_div_twentyFour_pow_seventeen_mul_le`: concrete Gabber-Galil
  halving rate `(23 / 24) ^ (17 * m) ≤ (1 / 2) ^ m`.
* `Cslib.BitString.isSmallBias_expanderWalkSmallBias`,
  `Cslib.BitString.expanderWalkSmallBiasSize_le`,
  `Cslib.BitString.isSmallBias_expanderWalkSmallBias_precision`,
  `Cslib.BitString.expanderWalkSmallBiasSize_precision_le`: bias and support-size bounds of
  [Ta-Shma, Theorem 8, pp. 10 and 17][TaShma2017] (polynomial-time explicitness is not certified
  here).

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 1 (pp. 2-3), Section 2 (Theorem 8, p. 10), and Section 3 (Theorem 15, pp. 14-17).
* [O. Gabber, Z. Galil, *Explicit constructions of linear-sized
  superconcentrators*][GabberGalil1981].
* Builds on `CslibFrontier.Foundations.Combinatorics.Expander.Walk` (Bolton Bailey, Samuel
  Schlesinger), `CslibFrontier.Foundations.Combinatorics.Expander.GabberGalil` (Edward Lockhart,
  Samuel Schlesinger), `CslibFrontier.Foundations.Algebra.Group.AddChar`, and
  `CslibFrontier.Probability.SmallBias.TaShma.Starter` (Samuel Schlesinger).
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators Cslib.RotationMap

/-- From a fixed starting vertex `v`, the uniform expectation of the sign product along a `t`-step
walk equals coordinate `v` of `((diagSign χ * walkOp G) ^ t * diagSign χ) 1`. -/
theorem expect_prod_sign_walkAt_eq_ofLp {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (χ : V → ℝ) (t : ℕ) (v : V) :
    𝔼 k : Fin t → D, ∏ r : Fin (t + 1), χ (G.walkAt (v, k) r) =
      (((diagSign χ * walkOp G) ^ t * diagSign χ)
        (WithLp.toLp 2 fun _ : V => (1 : ℝ))).ofLp v := by
  induction t generalizing v with
  | zero =>
    have h1 (k : Fin 0 → D) : ∏ r : Fin 1, χ (G.walkAt (v, k) r) = χ v := by
      rw [Fin.prod_univ_one]
      rfl
    simp only [h1, Fintype.expect_const, pow_zero, one_mul, diagSign_apply_ofLp, mul_one]
  | succ t ih =>
    rw [Fin.expect_univ_cons]
    have hstep (a : D) (k : Fin t → D) :
        ∏ r : Fin (t + 2), χ (G.walkAt (v, Fin.cons a k) r) =
          χ v * ∏ r : Fin (t + 1), χ (G.walkAt (G.neighbor v a, k) r) := by
      simp only [Fin.prod_univ_succ, Fin.val_zero, G.walkAt_zero, Fin.val_succ, G.walkAt_cons_succ]
    simp only [hstep, ← mul_expect, ih]
    rw [pow_succ', mul_assoc]
    simp only [mul_apply_eq_comp, diagSign_apply_ofLp, walkOp_apply_ofLp, walk_apply]

end Cslib.RotationMap

namespace Cslib.BitString

open Finset Probability Cslib.RotationMap
open scoped BigOperators RealInnerProductSpace Cslib.RotationMap

section ExpanderParityWalk

variable {V D ι : Type*}

/-- **`t`-step expander-walk parity sample space** [Ta-Shma, Section 3.1, p. 14][TaShma2017]:
outputs the coordinatewise XOR sum of `Z` along all `t + 1` vertices of the walk `p = (v, k)`. -/
@[expose]
def expanderParityWalk (G : RotationMap V D) (Z : V → ι → Bool) (t : ℕ)
    (p : V × (Fin t → D)) : ι → Bool :=
  ∑ r : Fin (t + 1), Z (G.walkAt p r)

/-- A `0`-step expander parity walk outputs the base sample at the starting vertex. -/
@[simp, scoped grind =]
theorem expanderParityWalk_zero (G : RotationMap V D) (Z : V → ι → Bool)
    (p : V × (Fin 0 → D)) : expanderParityWalk G Z 0 p = Z p.1 := by
  rw [expanderParityWalk, Fin.sum_univ_one]
  rfl

/-- Splitting off the first step of a `(t + 1)`-step expander parity walk adds `Z v` to the
remaining `t`-step parity walk starting from `G.neighbor v a`. -/
@[simp, scoped grind =]
theorem expanderParityWalk_succ (G : RotationMap V D) (Z : V → ι → Bool) (t : ℕ)
    (v : V) (a : D) (k : Fin t → D) :
    expanderParityWalk G Z (t + 1) (v, Fin.cons a k) =
      Z v + expanderParityWalk G Z t (G.neighbor v a, k) := by
  simp only [expanderParityWalk, Fin.sum_univ_succ, Fin.val_zero, G.walkAt_zero, Fin.val_succ,
    G.walkAt_cons_succ]

/-- One-edge expander parity sample space (Rozenman-Wigderson): samples `(v, a) : V × D` and
outputs `Z v + Z (G.neighbor v a)`. -/
@[expose]
def rozenmanWigdersonSample (G : RotationMap V D) (Z : V → ι → Bool) (p : V × D) : ι → Bool :=
  Z p.1 + Z (G.neighbor p.1 p.2)

/-- Evaluation formula for `rozenmanWigdersonSample`. -/
@[simp, scoped grind =]
theorem rozenmanWigdersonSample_apply (G : RotationMap V D) (Z : V → ι → Bool) (p : V × D) :
    rozenmanWigdersonSample G Z p = Z p.1 + Z (G.neighbor p.1 p.2) :=
  rfl

/-- **Algebraic parity-walk expectation identity**: the bias of `expanderParityWalk G Z t` at `S`
is the uniform average of `((diagSign χ_S * walkOp G) ^ t * diagSign χ_S) 1`. -/
theorem bias_expanderParityWalk_eq_expect [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    [Fintype ι] [DecidableEq ι] (G : RotationMap V D) (Z : V → ι → Bool) (t : ℕ) (S : Finset ι) :
    bias ((PMF.uniformOfFintype (V × (Fin t → D))).map (expanderParityWalk G Z t)) S =
      𝔼 v : V, (((diagSign (fun u => chi ℝ S (Z u)) * walkOp G) ^ t *
        diagSign (fun u => chi ℝ S (Z u)))
        (WithLp.toLp 2 fun _ : V => (1 : ℝ))).ofLp v := by
  rw [bias_uniformOfFintype_map, Fintype.expect_prod_type]
  refine expect_congr rfl fun v _ => ?_
  have hchi (k : Fin t → D) :
      chi ℝ S (expanderParityWalk G Z t (v, k)) =
        ∏ r : Fin (t + 1), chi ℝ S (Z (G.walkAt (v, k) r)) :=
    Cslib.ForMathlib.AddChar.map_sum_eq_prod (chiChar ℝ S) univ
      (fun r : Fin (t + 1) => Z (G.walkAt (v, k) r))
  rw [expect_congr rfl fun k _ => hchi k]
  exact expect_prod_sign_walkAt_eq_ofLp G (fun u => chi ℝ S (Z u)) t v

/-- **Inner-product parity-walk identity** [Ta-Shma, Section 3.1, Theorem 15(2)-(3), pp. 15-16]
[TaShma2017]: `bias (expanderParityWalk G Z t) S = |V|⁻¹ ⟪1, ((Π_S G)^t Π_S) 1⟫`. -/
theorem bias_expanderParityWalk_eq_inner [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    [Fintype ι] [DecidableEq ι] (G : RotationMap V D) (Z : V → ι → Bool) (t : ℕ) (S : Finset ι) :
    bias ((PMF.uniformOfFintype (V × (Fin t → D))).map (expanderParityWalk G Z t)) S =
      (Fintype.card V : ℝ)⁻¹ *
        ⟪WithLp.toLp 2 fun _ : V => (1 : ℝ),
          ((diagSign (fun u => chi ℝ S (Z u)) * walkOp G) ^ t *
            diagSign (fun u => chi ℝ S (Z u)))
          (WithLp.toLp 2 fun _ : V => (1 : ℝ))⟫ := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [bias_expanderParityWalk_eq_expect, ← card_mul_expect_mul_ofLp]
  simp only [one_mul, inv_mul_cancel_left₀ hcard]

/-- Pointwise bias bound for `expanderParityWalk G Z t` at any mask `S`. -/
theorem abs_bias_expanderParityWalk_le [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    [Fintype ι] [DecidableEq ι] (G : RotationMap V D) (Z : V → ι → Bool) (t : ℕ) (S : Finset ι) :
    |bias ((PMF.uniformOfFintype (V × (Fin t → D))).map (expanderParityWalk G Z t)) S| ≤
      (|bias ((PMF.uniformOfFintype V).map Z) S| + 2 * G.spectralExpansion) ^ (t / 2) := by
  set χ : V → ℝ := fun u => chi ℝ S (Z u)
  have hχ : ∀ v, |χ v| ≤ 1 := fun v => (abs_chi S (Z v)).le
  rw [bias_expanderParityWalk_eq_expect]
  calc |𝔼 v : V, (((diagSign χ * walkOp G) ^ t * diagSign χ)
          (WithLp.toLp 2 fun _ : V => (1 : ℝ))).ofLp v|
      ≤ ‖(diagSign χ * walkOp G) ^ t * diagSign χ‖ := abs_expect_apply_one_le_opNorm _
    _ ≤ ‖(diagSign χ * walkOp G) ^ t‖ * ‖diagSign χ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (|𝔼 v, χ v| + 2 * G.spectralExpansion) ^ (t / 2) * 1 :=
        mul_le_mul (norm_diagSign_walk_pow_le G hχ t) (norm_diagSign_le_one hχ)
          (norm_nonneg _) (by positivity)
    _ = (|bias ((PMF.uniformOfFintype V).map Z) S| + 2 * G.spectralExpansion) ^ (t / 2) := by
        rw [mul_one, bias_uniformOfFintype_map]

/-- **Expander-walk bias amplification** [Ta-Shma, Section 3.1, Theorem 15(5), p. 16][TaShma2017]:
if `Z` is `ε₀`-biased on `V`, then `expanderParityWalk G Z t` is
`(ε₀ + 2 * λ(G)) ^ (t / 2)`-biased. -/
theorem isSmallBias_expanderParityWalk [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    [Fintype ι] [DecidableEq ι] (G : RotationMap V D) {Z : V → ι → Bool} {ε₀ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype V).map Z)) (t : ℕ) :
    IsSmallBias ((ε₀ + 2 * G.spectralExpansion) ^ (t / 2))
      ((PMF.uniformOfFintype (V × (Fin t → D))).map (expanderParityWalk G Z t)) := fun S hS =>
  (abs_bias_expanderParityWalk_le G Z t S).trans <|
    pow_le_pow_left₀ (by positivity) (add_le_add_left (hZ S hS) _) (t / 2)

/-- Exact bias formula for the one-edge Rozenman-Wigderson sample space:
`bias (rozenmanWigdersonSample G Z) S = 𝔼 v, χ_S(Z v) * G.walk (χ_S ∘ Z) v`. -/
theorem bias_rozenmanWigdersonSample [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    [Fintype ι] [DecidableEq ι] (G : RotationMap V D) (Z : V → ι → Bool) (S : Finset ι) :
    bias ((PMF.uniformOfFintype (V × D)).map (rozenmanWigdersonSample G Z)) S =
      𝔼 v, chi ℝ S (Z v) * G.walk (fun u => chi ℝ S (Z u)) v := by
  rw [bias_uniformOfFintype_map, Fintype.expect_prod_type]
  refine expect_congr rfl fun v _ => ?_
  simp only [rozenmanWigdersonSample_apply, chi_add, ← mul_expect, walk_apply]

/-- **Rozenman-Wigderson one-edge bias amplification** [Ta-Shma, Section 1, pp. 2-3][TaShma2017]:
if `Z` is `ε₀`-biased on `V`, then `rozenmanWigdersonSample G Z` is
`(ε₀ ^ 2 + λ(G))`-biased. -/
theorem isSmallBias_rozenmanWigderson [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    [Fintype ι] [DecidableEq ι] (G : RotationMap V D) {Z : V → ι → Bool} {ε₀ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype V).map Z)) :
    IsSmallBias (ε₀ ^ 2 + G.spectralExpansion)
      ((PMF.uniformOfFintype (V × D)).map (rozenmanWigdersonSample G Z)) := by
  intro S hS
  rw [bias_rozenmanWigdersonSample]
  have hbound := abs_expect_diagSign_walk_diagSign_le G (χ := fun u => chi ℝ S (Z u))
    fun v => (abs_chi S (Z v)).le
  have hbias : |𝔼 v, chi ℝ S (Z v)| ≤ ε₀ := by
    simpa only [bias_uniformOfFintype_map] using hZ S hS
  have hsq : (𝔼 v, chi ℝ S (Z v)) ^ 2 ≤ ε₀ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbias 2
  linarith

/-- One-step specialization of `expanderParityWalk`: `expanderParityWalk G Z 1` achieves the
Rozenman-Wigderson bound `ε₀ ^ 2 + λ(G)`. -/
theorem isSmallBias_expanderParityWalk_one [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    [Fintype ι] [DecidableEq ι] (G : RotationMap V D) {Z : V → ι → Bool} {ε₀ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype V).map Z)) :
    IsSmallBias (ε₀ ^ 2 + G.spectralExpansion)
      ((PMF.uniformOfFintype (V × (Fin 1 → D))).map (expanderParityWalk G Z 1)) := by
  have heq :
      (PMF.uniformOfFintype (V × (Fin 1 → D))).map (expanderParityWalk G Z 1) =
        (PMF.uniformOfFintype (V × D)).map (rozenmanWigdersonSample G Z) := by
    relabel_uniform (Equiv.prodCongr (Equiv.refl V) (Equiv.funUnique (Fin 1) D)) with p
    rcases p with ⟨v, k⟩
    have hk : k = Fin.cons (k 0) (Fin.tail k) := (Fin.cons_self_tail k).symm
    conv_lhs => rw [hk]
    simp only [expanderParityWalk_succ, expanderParityWalk_zero, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.funUnique_apply, Fin.default_eq_zero,
      rozenmanWigdersonSample_apply]
  rw [heq]
  exact isSmallBias_rozenmanWigderson G hZ

end ExpanderParityWalk

section UnconditionalExpanderWalk

/-- Elementary halving rate for powered Gabber-Galil expanders:
`(23 / 24) ^ (17 * m) ≤ (1 / 2) ^ m` for every `m : ℕ`. -/
theorem twentyThree_div_twentyFour_pow_seventeen_mul_le (m : ℕ) :
    (23 / 24 : ℝ) ^ (17 * m) ≤ (1 / 2 : ℝ) ^ m := by
  have h17 : (23 / 24 : ℝ) ^ 17 ≤ 1 / 2 := by norm_num
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h17 m

/-- Elementary halving bound via Bernoulli's inequality: `(255 / 256) ^ 255 ≤ 1 / 2`. -/
private theorem twoFiftyFive_div_twoFiftySix_pow_le_half :
    (255 / 256 : ℝ) ^ 255 ≤ 1 / 2 := by
  have hbern : (2 : ℝ) ≤ (256 / 255 : ℝ) ^ 255 := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 255) 255
    simpa only [show (1 : ℝ) + 1 / 255 = 256 / 255 by norm_num,
      show (1 : ℝ) + (255 : ℕ) * (1 / 255 : ℝ) = 2 by norm_num] using h
  have hpos : (0 : ℝ) < (255 / 256 : ℝ) ^ 255 := by positivity
  have hmul : (255 / 256 : ℝ) ^ 255 * (256 / 255 : ℝ) ^ 255 = 1 := by
    rw [← mul_pow]
    norm_num
  nlinarith

/-- Grid side `m₀` for modular alignment of `justesenStarter k` with `q = 512` repetitions. -/
@[expose] def expanderWalkGridSide (k : ℕ) : ℕ := modPadGridSide 512 (justesenStarterSize k)

/-- `expanderWalkGridSide k` is always nonzero as a typeclass instance. -/
instance (k : ℕ) : NeZero (expanderWalkGridSide k) :=
  inferInstanceAs (NeZero (modPadGridSide 512 (justesenStarterSize k)))

/-- Graph power exponent `r₀ = 170` for `(gabberGalil m₀).pow r₀`, giving `λ ≤ 1 / 1024`. -/
@[expose] def expanderWalkPower : ℕ := 170

/-- Walk length `t = 510 * κ` achieving bias `≤ (1 / 2) ^ κ`. -/
@[expose] def expanderWalkSteps (κ : ℕ) : ℕ := 510 * κ

/-- Polynomial exponent `c₀ = 3 * 170 * 510` in the `O(k / ε ^ c₀)` support size bound. -/
@[expose] def expanderWalkExp : ℕ := 3 * expanderWalkPower * 510

/-- Support size of `expanderWalkSmallBias k κ`. -/
@[expose] def expanderWalkSmallBiasSize (k κ : ℕ) : ℕ :=
  expanderWalkGridSide k * expanderWalkGridSide k *
    (2 ^ (3 * expanderWalkPower)) ^ (expanderWalkSteps κ)

/-- `expanderWalkSmallBiasSize k κ` is always positive. -/
theorem expanderWalkSmallBiasSize_pos (k κ : ℕ) : 0 < expanderWalkSmallBiasSize k κ := by
  have hm : 0 < expanderWalkGridSide k := modPadGridSide_pos 512 (justesenStarterSize k)
  simp only [expanderWalkSmallBiasSize]
  positivity

scoped grind_pattern expanderWalkSmallBiasSize_pos => expanderWalkSmallBiasSize k κ

/-- `expanderWalkSmallBiasSize k κ` is always nonzero as a typeclass instance. -/
instance (k κ : ℕ) : NeZero (expanderWalkSmallBiasSize k κ) :=
  ⟨(expanderWalkSmallBiasSize_pos k κ).ne'⟩

/-- Bijection between `Fin r → Fin 4 × Bool` and `Fin (2 ^ (3 * r))`. -/
@[expose]
def gabberGalilPowLabelEquiv (r : ℕ) : (Fin r → Fin 4 × Bool) ≃ Fin (2 ^ (3 * r)) :=
  let stepEquiv : Fin 4 × Bool ≃ Fin 8 :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) finTwoEquiv.symm).trans finProdFinEquiv
  ((Equiv.arrowCongr (Equiv.refl (Fin r)) stepEquiv).trans finFunctionFinEquiv).trans
    (finCongr ((show (2 ^ 3 : ℕ) = 8 by decide) ▸ (Nat.pow_mul 2 3 r).symm))

/-- Seed equivalence between `Fin (expanderWalkSmallBiasSize k κ)` and walk seeds
`(ZMod m₀ × ZMod m₀) × (Fin t → Fin 170 → Fin 4 × Bool)`. -/
@[expose]
def expanderWalkSeedEquiv (k κ : ℕ) :
    Fin (expanderWalkSmallBiasSize k κ) ≃
      (ZMod (expanderWalkGridSide k) × ZMod (expanderWalkGridSide k)) ×
        (Fin (expanderWalkSteps κ) → Fin expanderWalkPower → Fin 4 × Bool) :=
  finProdFinEquiv.symm.trans <|
    Equiv.prodCongr (zmodProdEquivFin (expanderWalkGridSide k)).symm <|
      finFunctionFinEquiv.symm.trans
        (Equiv.arrowCongr (Equiv.refl (Fin (expanderWalkSteps κ)))
          (gabberGalilPowLabelEquiv expanderWalkPower).symm)

/-- **Unconditional `((1 / 2) ^ κ)`-biased sample space** on `BitString k` (mathematical
construction for the bias and support-size bounds of
[Ta-Shma, Theorem 8, pp. 10 and 17][TaShma2017]), built from `justesenStarter k`,
`modPadGridSample` (`q = 512`), and `(gabberGalil m₀).pow 170`. This is a `noncomputable`
definition; polynomial-time constructibility ([Ta-Shma, Definition 5 and Lemma 16, pp. 9 and 17]
[TaShma2017]) is not certified here. -/
noncomputable def expanderWalkSmallBias (k κ : ℕ)
    (idx : Fin (expanderWalkSmallBiasSize k κ)) : BitString k :=
  expanderParityWalk
    ((gabberGalil (expanderWalkGridSide k)).pow expanderWalkPower)
    (modPadGridSample 512 (justesenStarter k))
    (expanderWalkSteps κ)
    (expanderWalkSeedEquiv k κ idx)

/-- Unfolding formula for `expanderWalkSmallBias`. -/
@[simp, scoped grind =]
theorem expanderWalkSmallBias_apply (k κ : ℕ) (idx : Fin (expanderWalkSmallBiasSize k κ)) :
    expanderWalkSmallBias k κ idx =
      expanderParityWalk
        ((gabberGalil (expanderWalkGridSide k)).pow expanderWalkPower)
        (modPadGridSample 512 (justesenStarter k))
        (expanderWalkSteps κ)
        (expanderWalkSeedEquiv k κ idx) := by rfl

/-- **`expanderWalkSmallBias k κ` is `((1 / 2) ^ κ)`-biased** for all `k, κ : ℕ`. -/
theorem isSmallBias_expanderWalkSmallBias (k κ : ℕ) :
    IsSmallBias ((1 / 2 : ℝ) ^ κ)
      ((PMF.uniformOfFintype (Fin (expanderWalkSmallBiasSize k κ))).map
        (expanderWalkSmallBias k κ)) := by
  have hlaw :
      (PMF.uniformOfFintype (Fin (expanderWalkSmallBiasSize k κ))).map
          (expanderWalkSmallBias k κ) =
        (PMF.uniformOfFintype _).map
          (expanderParityWalk
            ((gabberGalil (expanderWalkGridSide k)).pow expanderWalkPower)
            (modPadGridSample 512 (justesenStarter k))
            (expanderWalkSteps κ)) := by
    relabel_uniform (expanderWalkSeedEquiv k κ)
  rw [hlaw]
  have hgrid := isSmallBias_modPadGridSample (by omega : 0 < 512) (isSmallBias_justesenStarter k)
  refine (isSmallBias_expanderParityWalk
    ((gabberGalil (expanderWalkGridSide k)).pow expanderWalkPower) hgrid
    (expanderWalkSteps κ)).mono ?_
  have hlam : ((gabberGalil (expanderWalkGridSide k)).pow expanderWalkPower).spectralExpansion ≤
      1 / 1024 :=
    ((spectralExpansion_gabberGalil_pow_le _ 170).trans
      (twentyThree_div_twentyFour_pow_seventeen_mul_le 10)).trans_eq (by norm_num)
  have hbase :
      (127 / 128 : ℝ) + 1 / (512 : ℕ) +
        2 * ((gabberGalil (expanderWalkGridSide k)).pow expanderWalkPower).spectralExpansion ≤
      255 / 256 := by
    cast_linarith [hlam]
  have hdiv : expanderWalkSteps κ / 2 = 255 * κ := by
    simp only [expanderWalkSteps]
    omega
  rw [hdiv]
  calc _ ≤ (255 / 256 : ℝ) ^ (255 * κ) := pow_le_pow_left₀ (by positivity) hbase (255 * κ)
    _ = ((255 / 256 : ℝ) ^ 255) ^ κ := pow_mul (255 / 256 : ℝ) 255 κ
    _ ≤ (1 / 2 : ℝ) ^ κ :=
        pow_le_pow_left₀ (by positivity) twoFiftyFive_div_twoFiftySix_pow_le_half κ

/-- Linear-in-`k`, polynomial-in-`2 ^ κ` support size bound for `expanderWalkSmallBias k κ`. -/
theorem expanderWalkSmallBiasSize_le {k : ℕ} (hk : 1 ≤ k) (κ : ℕ) :
    expanderWalkSmallBiasSize k κ ≤ 2 ^ 32 * k * (2 ^ expanderWalkExp) ^ κ := by
  have hm : expanderWalkGridSide k * expanderWalkGridSide k ≤ 2 ^ 32 * k := by
    calc expanderWalkGridSide k * expanderWalkGridSide k
        ≤ 2 * 512 * justesenStarterSize k :=
          modPadGridSide_sq_le_two_mul (by omega : 0 < 512) (justesenStarterSize_pos k)
      _ ≤ 2 * 512 * (2 ^ 22 * k) := Nat.mul_le_mul_left _ (card_justesenStarter_le hk)
      _ = 2 ^ 32 * k := by
          rw [← mul_assoc, show (2 * 512 : ℕ) = 2 ^ 10 by norm_num, ← pow_add]
  have hexp : 3 * expanderWalkPower * expanderWalkSteps κ = expanderWalkExp * κ :=
    (Nat.mul_assoc (3 * expanderWalkPower) 510 κ).symm
  have hpow : (2 ^ (3 * expanderWalkPower)) ^ (expanderWalkSteps κ) =
      (2 ^ expanderWalkExp) ^ κ :=
    (Nat.pow_mul 2 (3 * expanderWalkPower) (expanderWalkSteps κ)).symm.trans <|
      (congrArg (2 ^ ·) hexp).trans (Nat.pow_mul 2 expanderWalkExp κ)
  rw [expanderWalkSmallBiasSize, hpow]
  exact Nat.mul_le_mul_right _ hm

/-- Dyadic precision `κ = ⌈log₂ ⌈1 / ε⌉⌉` selected to achieve target bias `≤ ε`. -/
noncomputable def expanderWalkPrecision (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈ε⁻¹⌉₊

/-- Unfolding formula for `expanderWalkPrecision`. -/
@[simp, scoped grind =]
theorem expanderWalkPrecision_eq (ε : ℝ) :
    expanderWalkPrecision ε = Nat.clog 2 ⌈ε⁻¹⌉₊ := by rfl

/-- `(1 / 2) ^ expanderWalkPrecision ε ≤ ε` for every `0 < ε`. -/
theorem half_pow_expanderWalkPrecision_le {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ expanderWalkPrecision ε ≤ ε := by
  have hceil : ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.le_ceil ε⁻¹
  have hlog : (⌈ε⁻¹⌉₊ : ℝ) ≤ (2 : ℝ) ^ expanderWalkPrecision ε := by
    exact_mod_cast Nat.le_pow_clog one_lt_two ⌈ε⁻¹⌉₊
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ expanderWalkPrecision ε := by positivity
  rw [one_div, inv_pow, inv_le_comm₀ hpow_pos hε]
  exact hceil.trans hlog

/-- **Bias bound for Ta-Shma Theorem 8** [Ta-Shma, Theorem 8, pp. 10 and 17][TaShma2017]: for
every `k : ℕ` and every real `0 < ε`, the `noncomputable` sample space
`expanderWalkSmallBias k (expanderWalkPrecision ε)` is `ε`-biased (polynomial-time constructibility
is not certified here). -/
theorem isSmallBias_expanderWalkSmallBias_precision (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsSmallBias ε
      ((PMF.uniformOfFintype (Fin (expanderWalkSmallBiasSize k (expanderWalkPrecision ε)))).map
        (expanderWalkSmallBias k (expanderWalkPrecision ε))) :=
  (isSmallBias_expanderWalkSmallBias k (expanderWalkPrecision ε)).mono
    (half_pow_expanderWalkPrecision_le hε)

/-- **Support-size bound for Ta-Shma Theorem 8** [Ta-Shma, Theorem 8, pp. 10 and 17][TaShma2017]:
for every `k ≥ 1` and `0 < ε ≤ 1`, the support size of
`expanderWalkSmallBias k (expanderWalkPrecision ε)` is at most
`(2 ^ 32 * 4 ^ expanderWalkExp) * k / ε ^ expanderWalkExp` (polynomial-time constructibility is
not certified here). -/
theorem expanderWalkSmallBiasSize_precision_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (expanderWalkSmallBiasSize k (expanderWalkPrecision ε) : ℝ) ≤
      (2 ^ 32 * 4 ^ expanderWalkExp : ℝ) * k / ε ^ expanderWalkExp := by
  have h2pow : ((2 : ℝ) ^ expanderWalkPrecision ε) ≤ 4 / ε := by
    rcases Nat.eq_zero_or_pos (expanderWalkPrecision ε) with h0 | hpos
    · rw [h0, pow_zero, le_div_iff₀ hε]
      linarith
    · have hgt : 1 < ⌈ε⁻¹⌉₊ := by
        by_contra hle
        have h0' : expanderWalkPrecision ε = 0 := Nat.clog_of_right_le_one (by omega) 2
        omega
      have hlt : 2 ^ (expanderWalkPrecision ε - 1) < ⌈ε⁻¹⌉₊ := by
        simpa only [expanderWalkPrecision, Nat.pred_eq_sub_one] using
          Nat.pow_pred_clog_lt_self (b := 2) hgt
      have hceil_lt : (⌈ε⁻¹⌉₊ : ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hε.le)
      have h1le : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
      have hsplit : (2 : ℝ) ^ expanderWalkPrecision ε =
          2 * (2 : ℝ) ^ (expanderWalkPrecision ε - 1) := by
        rw [← pow_succ']
        exact congrArg ((2 : ℝ) ^ ·) (by omega)
      rw [hsplit, div_eq_mul_inv]
      cast_linarith [hlt, hceil_lt, h1le]
  have hsize : (expanderWalkSmallBiasSize k (expanderWalkPrecision ε) : ℝ) ≤
      (2 ^ 32 : ℝ) * k * ((2 : ℝ) ^ expanderWalkPrecision ε) ^ expanderWalkExp := by
    have hnat : (expanderWalkSmallBiasSize k (expanderWalkPrecision ε) : ℝ) ≤
        ((2 ^ 32 * k * (2 ^ expanderWalkExp) ^ expanderWalkPrecision ε : ℕ) : ℝ) := by
      exact_mod_cast expanderWalkSmallBiasSize_le hk (expanderWalkPrecision ε)
    refine hnat.trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, ← pow_mul, mul_comm expanderWalkExp]
  calc (expanderWalkSmallBiasSize k (expanderWalkPrecision ε) : ℝ)
      ≤ (2 ^ 32 : ℝ) * k * ((2 : ℝ) ^ expanderWalkPrecision ε) ^ expanderWalkExp := hsize
    _ ≤ (2 ^ 32 : ℝ) * k * (4 / ε) ^ expanderWalkExp := by gcongr
    _ = (2 ^ 32 * 4 ^ expanderWalkExp : ℝ) * k / ε ^ expanderWalkExp := by
        rw [div_pow]
        ring

end UnconditionalExpanderWalk

section Witnesses

/-- Non-vacuity witness: on `gabberGalil 2`, one-edge Rozenman-Wigderson sampling achieves strict
bias `< 1`, and `expanderWalkSmallBias 1 1` satisfies its `1 / 2` small-bias bound. -/
private example :
    (∃ Z : ZMod 2 × ZMod 2 → BitString 1,
      IsSmallBias (23 / 24 : ℝ)
        ((PMF.uniformOfFintype ((ZMod 2 × ZMod 2) × (Fin 4 × Bool))).map
          (rozenmanWigdersonSample (gabberGalil 2) Z))) ∧
    IsSmallBias (1 / 2 : ℝ)
      ((PMF.uniformOfFintype (Fin (expanderWalkSmallBiasSize 1 1))).map
        (expanderWalkSmallBias 1 1)) := by
  refine ⟨⟨fun v _ => decide (v.1 = 0), ?_⟩, ?_⟩
  · have hZ : IsSmallBias (0 : ℝ)
        ((PMF.uniformOfFintype (ZMod 2 × ZMod 2)).map
          fun (v : ZMod 2 × ZMod 2) (_ : Fin 1) => decide (v.1 = 0)) := by
      intro S hS
      have hSeq : S = {0} := by
        ext i
        rw [Fin.eq_zero i]
        obtain ⟨j, hj⟩ := hS
        rw [Fin.eq_zero j] at hj
        simp only [mem_singleton, hj]
      rw [hSeq, bias_uniformOfFintype_map,
        Fintype.expect_comp_fst (fun a : ZMod 2 => chi ℝ ({0} : Finset (Fin 1)) fun _ =>
          decide (a = 0)),
        Fintype.expect_eq_sum_div_card, show (univ : Finset (ZMod 2)) = {0, 1} by decide,
        sum_pair (by decide)]
      norm_num [chi]
    exact (isSmallBias_rozenmanWigderson (gabberGalil 2) hZ).mono
      (by linarith [spectralExpansion_gabberGalil_le 2])
  · simpa only [pow_one] using isSmallBias_expanderWalkSmallBias 1 1

end Witnesses

end Cslib.BitString
