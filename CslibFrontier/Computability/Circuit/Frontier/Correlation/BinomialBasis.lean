/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.RectangleRank
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# First-moment and rank bounds from the binomial basis

A function of a rectangle multiplicity can be written in the binomial basis
`m ↦ ∑ j, c j * m.choose j`. The degree-`j` term is a sum over intersections of `j` rectangles.
Grouping coincident intersections bounds rank by the support of their total coefficients, while
applying the quadratic rectangle bound before summing needs only the first moment of the resulting
nonnegative subset mass rather than the second moment of the approximating polynomial.

The technique is useful when the polynomial value has a heavy tail: its ordinary Frobenius
bound grows like the square of a degree-`d` polynomial, whereas the first-moment mass contains
only `m.choose j` for `j ≤ d`. These coefficient-general criteria are original to this development.

## Main results

* `Cslib.Circuits.Frontier.rank_binomialBasis_le_weightedRectangleSupport` counts distinct
  nonempty intersections whose combined coefficient is nonzero.
* `Cslib.Circuits.Frontier.rank_binomialBasis_le` bounds the real cut-matrix rank of any
  bounded-degree binomial-basis combination of rectangle multiplicities by the number of small
  subsets.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_binomialBasis` bounds correlation
  using the approximation error and a coefficient-weighted first moment.
* `Cslib.Circuits.Frontier.Network.exists_feasibleCutStateData` represents feasible crossing-state
  counts of a Boolean constraint network as a family of singleton-indexed rectangles.
* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_cutBinomialBasis`
  applies the first-moment bound to feasible crossing-state counts of a network.
* `Cslib.Circuits.Frontier.Network.abs_correlation_le_of_cutBinomialBasisMoments`
  normalizes the approximation error and first-moment mass into a correlation bound.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_hiddenCutBinomialBasis`
  is the direct multi-output hidden-witness circuit specialization.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix Cslib.ForMathlib.Matrix
open scoped Finset

variable {ι κ : Type*}

private theorem sum_subsets_card [Fintype κ] [DecidableEq κ] (d : ℕ) (f : ℕ → ℝ) (A : Finset κ) :
    ∑ t ∈ (Finset.univ : Finset (Finset κ)).filter (fun t => t.card ≤ d),
        (if t ⊆ A then f t.card else 0) =
      ∑ j ∈ Finset.range (d + 1), f j * A.card.choose j := by
  have he : ((Finset.univ : Finset (Finset κ)).filter (fun t => t.card ≤ d)).filter (· ⊆ A) =
      (Finset.range (d + 1)).biUnion A.powersetCard := by
    ext t
    simp [and_comm]
  rw [← Finset.sum_filter, he, Finset.sum_biUnion fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun t hi hj =>
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun t ht => congrArg f (Finset.mem_powersetCard.mp ht).2,
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

private theorem subset_fiber_eq_rectangle_rectInter (X : Set ι)
    (A : (ι → Bool) → Finset κ) (C : κ → Set (X → Bool) × Set (↥Xᶜ → Bool))
    (hr : ∀ s, {x | s ∈ A x} = rectangle X (C s).1 (C s).2) (t : Finset κ) :
    {x | t ⊆ A x} = rectangle X (rectInter C t).1 (rectInter C t).2 := by
  ext x
  have h (s : κ) : s ∈ A x ↔ X.domRestrict x ∈ (C s).1 ∧ Xᶜ.domRestrict x ∈ (C s).2 :=
    Set.ext_iff.mp (hr s) x
  simp only [Set.mem_ofPred_eq, Finset.subset_iff, h, rectangle, rectInter, forall_and]

private theorem subset_rectangles_of_singletons (X : Set ι)
    (A : (ι → Bool) → Finset κ)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) (t : Finset κ) :
    ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | t ⊆ A x} = rectangle X U V := by
  choose U V huv using hr
  exact ⟨_, _, subset_fiber_eq_rectangle_rectInter X A (fun s => (U s, V s)) huv t⟩

open Classical in
/-- Reindex a weighted subset sum on the Boolean cube along a fixed cut. A term contributes
precisely on the intersection of the rectangles indexed by its subset of labels. -/
theorem rank_subsetSum_le_weightedRectangleSupport [DecidableEq κ] (X : Set ι)
    (A : (ι → Bool) → Finset κ) (C : κ → Set (X → Bool) × Set (↥Xᶜ → Bool))
    (hr : ∀ s, {x | s ∈ A x} = rectangle X (C s).1 (C s).2)
    (D : Finset (Finset κ)) (w : Finset κ → ℝ) (F : (ι → Bool) → ℝ)
    (hF : ∀ x, F x = ∑ t ∈ D, if t ⊆ A x then w t else 0) :
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      F ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (p, q))).rank ≤
        (weightedRectangleSupport D (rectInter C) w).card := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  refine rank_le_card_weightedRectangleSupport fun p q => ?_
  have hp : X.domRestrict (e.symm (p, q)) = p :=
    congrArg Prod.fst (e.apply_symm_apply (p, q))
  have hq : Xᶜ.domRestrict (e.symm (p, q)) = q :=
    congrArg Prod.snd (e.apply_symm_apply (p, q))
  change F (e.symm (p, q)) = _
  rw [hF]
  refine Finset.sum_congr rfl fun t _ => if_congr ?_ rfl rfl
  simpa [rectangle, hp, hq] using
    Set.ext_iff.mp (subset_fiber_eq_rectangle_rectInter X A C hr t) (e.symm (p, q))

open Classical in
/-- **Grouped binomial-basis rank bound.** Each subset `t` of size at most `d` contributes
`c t.card` to the weight of its intersection. The empty subset contributes the constant term. -/
theorem rank_binomialBasis_le_weightedRectangleSupport [Fintype κ] (X : Set ι)
    (A : (ι → Bool) → Finset κ) (C : κ → Set (X → Bool) × Set (↥Xᶜ → Bool))
    (hr : ∀ s, {x | s ∈ A x} = rectangle X (C s).1 (C s).2) (c : ℕ → ℝ) (d : ℕ) :
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ∑ j ∈ Finset.range (d + 1), c j *
        ((A ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
          (p, q))).card.choose j : ℝ)).rank ≤
      (weightedRectangleSupport (Finset.univ.filter fun t : Finset κ => t.card ≤ d)
        (rectInter C) (fun t => c t.card)).card := by
  exact rank_subsetSum_le_weightedRectangleSupport X A C hr _ _
    (fun x => ∑ j ∈ Finset.range (d + 1), c j * (A x).card.choose j)
    (fun x => (sum_subsets_card d c (A x)).symm)

open Classical in
/-- **Binomial-basis rank bound.** Any degree-`d` binomial-basis combination of rectangle
multiplicities has real cut-matrix rank at most the number of subsets of size at most `d`. -/
theorem rank_binomialBasis_le [Fintype κ] (X : Set ι)
    (A : (ι → Bool) → Finset κ)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V) (c : ℕ → ℝ) (d : ℕ) :
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ∑ j ∈ Finset.range (d + 1), c j *
        ((A ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
          (p, q))).card.choose j : ℝ)).rank ≤
      ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j := by
  choose U V huv using hr
  refine (rank_binomialBasis_le_weightedRectangleSupport X A (fun s => (U s, V s)) huv c d).trans ?_
  exact (card_weightedRectangleSupport_le ..).trans_eq
    (Finset.card_filter_card_le_eq_sum_choose (α := κ) d)

/-- **Binomial-basis first-moment bound.** Approximate the target sign by
`∑ j ≤ d, c j * m.choose j`, where `m` counts the rectangles containing an input.
The approximation contributes its `L¹` error. The remaining term depends on the first
moment of the nonnegative mass `∑ j ≤ d, c j ^ 2 * m.choose j`.

Unlike a Frobenius estimate for the polynomial value itself, this mass has degree only `d`
in `m`, not `2d`. -/
theorem abs_correlation_quadForm_le_of_binomialBasis [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (T : Set (ι → Bool))
    [DecidablePred (· ∈ T)]
    (A : (ι → Bool) → Finset κ)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V)
    (c : ℕ → ℝ) (d : ℕ) :
    let F : (ι → Bool) → ℝ := fun x =>
      ∑ j ∈ Finset.range (d + 1), c j * ((A x).card.choose j : ℝ)
    let E : ℝ := ∑ x, |(if x ∈ T then (1 : ℝ) else -1) - F x|
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (Fintype.card κ).choose j
    let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1),
      (c j) ^ 2 * ((A x).card.choose j : ℝ)
    let N : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      E + √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  intro F E B M N
  let S := {x | BitString.quadForm Q x}
  let D : Finset (Finset κ) := (Finset.univ : Finset (Finset κ)).filter (fun t => t.card ≤ d)
  let g := ∑ t ∈ D, c t.card * signedCount S {x | t ⊆ A x}
  let f (t : Finset κ) := |c t.card * signedCount S {x | t ⊆ A x}|
  have hK : (0 : ℝ) < 2 ^ (Q + Qᵀ).cutRank X := by positivity
  have hn : N = 2 ^ Fintype.card ι := by simp [N, Fintype.card_bool]
  have hD : (D.card : ℝ) = B := by
    simpa only [D, B, Nat.cast_sum] using
      congrArg (Nat.cast (R := ℝ)) (Finset.card_filter_card_le_eq_sum_choose (α := κ) d)
  have hmain : g = ∑ x, (if x ∈ S then (1 : ℝ) else -1) * F x := by
    simp_rw [g, signedCount_eq_sum, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show F x = ∑ t ∈ D, if t ⊆ A x then c t.card else 0 from (sum_subsets_card d c (A x)).symm,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by by_cases ht : t ⊆ A x <;> simp [ht]
  have happrox : |correlation S T * N - g| ≤ E := by
    rw [hmain, show N = Fintype.card (ι → Bool) by rfl,
      correlation_mul_card_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    let s : ℝ := if x ∈ S then 1 else -1
    have he : (if x ∈ S ↔ x ∈ T then (1 : ℝ) else -1) = (if x ∈ T then (1 : ℝ) else -1) * s := by
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [s, hs, ht]
    rw [he, mul_comm s (F x), ← sub_mul, abs_mul,
      show |s| = 1 by simp [s, apply_ite abs], mul_one]
  have hmass : (∑ t ∈ D, (c t.card) ^ 2 * ({x | t ⊆ A x}.ncard : ℝ)) = M := by
    have hcard (t : Finset κ) :
        ({x | t ⊆ A x}.ncard : ℝ) = ∑ x, if t ⊆ A x then 1 else 0 := by
      rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by
      simpa [D, mul_ite] using sum_subsets_card d (fun j => (c j) ^ 2) (A x)
  have hbound : |g| ≤ √(B * M * N / 2 ^ (Q + Qᵀ).cutRank X) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hK]
    calc
      |g| ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤ (∑ t ∈ D, f t) ^ 2 * 2 ^ (Q + Qᵀ).cutRank X := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (D.card : ℝ) * (∑ t ∈ D, f t ^ 2 * 2 ^ (Q + Qᵀ).cutRank X) := by
            rw [← Finset.sum_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s := D) (f := f)) hK.le
      _ ≤ (D.card : ℝ) * (∑ t ∈ D, (c t.card) ^ 2 * (({x | t ⊆ A x}.ncard : ℝ) * N)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (Nat.cast_nonneg _)
            obtain ⟨U, V, he⟩ := subset_rectangles_of_singletons X A hr t
            simp only [f, abs_mul, mul_pow, sq_abs, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [he, hn]
            exact_mod_cast sq_signedCount_quadForm_rectangle_mul_le Q X U V
      _ = B * M * N := by
            simp_rw [← mul_assoc, ← Finset.sum_mul, hmass, hD]
            ring
  simpa only [N, sub_add_cancel, abs_mul, Nat.abs_cast] using
    (abs_add_le _ _).trans (add_le_add happrox hbound)

namespace Network

variable {V E : Type*} [Finite E]

/-- Represent feasible cut states by finite sets whose singleton membership fibers are
rectangles across the network's input partition. -/
theorem exists_feasibleCutStateData (N : Network Bool ι V E) (L : Set V) :
    ∃ A : (ι → Bool) → Finset (N.edgeCut L → Bool),
      (∀ x, (A x).card = (N.feasibleCutStates L x).ncard) ∧
      (∀ x, x ∈ N.accepted ↔ (A x).card ≠ 0) ∧
      ∀ s, ∃ (U : Set (N.readIn L → Bool)) (V : Set (↥(N.readIn L)ᶜ → Bool)),
        {x | s ∈ A x} = rectangle (N.readIn L) U V := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let A := fun x => (N.feasibleCutStates L x).toFinset
  have ha (x) : (A x).card = (N.feasibleCutStates L x).ncard := by
    rw [ncard_eq_toFinset_card']
  refine ⟨A, ha, ?_, ?_⟩
  · intro x
    rw [ha, ← Nat.pos_iff_ne_zero, Set.ncard_pos, N.nonempty_feasibleCutStates_iff]
  · intro s
    let R := {x | s ∈ N.feasibleCutStates L x}
    refine ⟨(N.readIn L).domRestrict '' R, (N.readIn L)ᶜ.domRestrict '' R, ?_⟩
    ext z
    simp only [A, R, rectangle, Set.mem_toFinset, mem_ofPred_eq, mem_image,
      and_comm (a := s ∈ N.feasibleCutStates L _)]
    exact N.mem_feasibleCutStates_iff L s z

/-- Apply the binomial-basis first-moment criterion to feasible crossing-state counts.
This is an actual Boolean constraint-network endpoint; the cut width determines the number
of available rectangle indices, while callers choose coefficients suited to their
multiplicity distribution. -/
theorem abs_correlation_quadForm_le_of_cutBinomialBasis [Fintype ι] [DecidableEq ι]
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    (c : ℕ → ℝ) (d : ℕ) :
    let a := fun x => (N.feasibleCutStates L x).ncard
    let F : (ι → Bool) → ℝ := fun x =>
      ∑ j ∈ Finset.range (d + 1), c j * (a x).choose j
    let E₁ : ℝ := ∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - F x|
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (2 ^ (N.edgeCut L).ncard).choose j
    let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1), (c j) ^ 2 * (a x).choose j
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      E₁ + √(B * M * C / 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  classical
  intro a F E₁ B M C
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, he, hrect⟩ := N.exists_feasibleCutStateData L
  have H := abs_correlation_quadForm_le_of_binomialBasis
    Q (N.readIn L) N.accepted A hrect c d
  have hsign (x : ι → Bool) :
      (if (N.feasibleCutStates L x).ncard ≠ 0 then (1 : ℝ) else -1) =
        if (N.feasibleCutStates L x).ncard = 0 then -1 else 1 := by
    by_cases hx : (N.feasibleCutStates L x).ncard = 0 <;> simp [hx]
  simp_rw [he, ha, hsign] at H
  simpa only [a, F, E₁, B, M, C, Fintype.card_fun, Fintype.card_bool,
    Set.fintypeCard_eq_ncard, Nat.cast_pow, Nat.cast_ofNat] using H

/-- Normalize the approximation error and coefficient-weighted first-moment mass in the
binomial-basis bound. This is the reusable cut criterion for choosing coefficients adapted to a
particular multiplicity distribution. -/
theorem abs_correlation_le_of_cutBinomialBasisMoments [Fintype ι] [DecidableEq ι]
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    (coeff : ℕ → ℝ) (d : ℕ) {ε p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (he : (∑ x, |(if (N.feasibleCutStates L x).ncard = 0 then (-1 : ℝ) else 1) -
      ∑ j ∈ Finset.range (d + 1), coeff j *
        (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)|) ≤
          ε * 2 ^ Fintype.card ι)
    (hm : (∑ x, ∑ j ∈ Finset.range (d + 1), (coeff j) ^ 2 *
      (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)) ≤
        p ^ 2 * 2 ^ Fintype.card ι)
    (hgap : (∑ j ∈ Finset.range (d + 1),
      ((2 ^ (N.edgeCut L).ncard).choose j : ℕ) : ℝ) ≤
        r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤ ε + p * r := by
  classical
  let C : ℝ := 2 ^ Fintype.card ι
  let K : ℝ := 2 ^ (Q + Qᵀ).cutRank (N.readIn L)
  let B : ℝ := ∑ j ∈ Finset.range (d + 1), ((2 ^ (N.edgeCut L).ncard).choose j : ℕ)
  let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1), (coeff j) ^ 2 *
    (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)
  let A : ℝ := ∑ x, |(if (N.feasibleCutStates L x).ncard = 0 then (-1 : ℝ) else 1) -
    ∑ j ∈ Finset.range (d + 1), coeff j *
      (((N.feasibleCutStates L x).ncard.choose j : ℕ) : ℝ)|
  have H := N.abs_correlation_quadForm_le_of_cutBinomialBasis L Q coeff d
  dsimp only at H
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at H
  change |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
    A + √(B * M * C / K) at H
  have hC : 0 < C := by positivity
  have hK : 0 < K := by positivity
  have hmain : √(B * M * C / K) ≤ p * r * C := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hK).mpr ?_⟩
    calc
      B * M * C ≤ (r ^ 2 * K) * (p ^ 2 * C) * C := by gcongr
      _ = (p * r * C) ^ 2 * K := by ring
  apply le_of_mul_le_mul_right _ hC
  change |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤ (ε + p * r) * C
  calc
    _ ≤ A + √(B * M * C / K) := H
    _ ≤ ε * C + p * r * C := add_le_add he hmain
    _ = _ := by ring

end Network

/-- **Circuit-level binomial-basis first-moment bound.** Hide the witness inputs and apply
the coefficient-weighted rectangle estimate directly to the feasible cut-state count.
The hidden length and output arity are unrestricted. -/
theorem abs_correlation_quadForm_le_of_hiddenCutBinomialBasis
    {σ : Signature} {n k m : ℕ} (circuit : Circuit σ (n + k) m)
    (I : Interpretation σ Bool) (Acc : Fin m → Set Bool)
    (L : Set (Compiler.Vertex circuit)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (coeff : ℕ → ℝ) (d : ℕ) :
    let N := Compiler.hiddenNetwork circuit I Acc
    let a := fun x => (N.feasibleCutStates L x).ncard
    let F : (Fin n → Bool) → ℝ := fun x =>
      ∑ j ∈ Finset.range (d + 1), coeff j * (a x).choose j
    let E₁ : ℝ := ∑ x, |(if a x = 0 then (-1 : ℝ) else 1) - F x|
    let B : ℝ := ∑ j ∈ Finset.range (d + 1), (2 ^ (N.edgeCut L).ncard).choose j
    let M : ℝ := ∑ x, ∑ j ∈ Finset.range (d + 1), (coeff j) ^ 2 * (a x).choose j
    let C : ℝ := 2 ^ n
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, ∀ o, circuit.eval I (Fin.append x y) o ∈ Acc o}| * C ≤
      E₁ + √(B * M * C / 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  dsimp only
  rw [← Compiler.accepted_hiddenNetwork circuit I Acc]
  have H := (Compiler.hiddenNetwork circuit I Acc).abs_correlation_quadForm_le_of_cutBinomialBasis
    L Q coeff d
  classical
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat] using H

end Cslib.Circuits.Frontier
