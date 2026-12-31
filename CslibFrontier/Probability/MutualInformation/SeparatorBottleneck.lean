/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Simplex
import Mathlib.Tactic.FieldSimp

/-!
# Mutual information bottleneck across a separator and nonnegative factorizations

Establishes the mutual-information bottleneck for a joint distribution generated through a finite
separator state `S` and connects normalized nonnegative matrix factorizations to it:

* `Cslib.Probability.PMF.sepJoint`: joint law of `(X, Y)` obtained by drawing `s ~ pS` and then
  drawing `X ~ pX s` and `Y ~ pY s` conditionally independently given `s`.
* `Cslib.Probability.PMF.mutualInfo_sepJoint_le_entropy` and
  `Cslib.Probability.PMF.mutualInfo_sepJoint_le_log_card`: by stochastic data processing
  (`Cslib.Probability.PMF.mutualInfo_bind_fst_le`), `I(X; Y) ≤ H(S) ≤ log₂ |S|`.
* `Cslib.Probability.PMF.factorStateLaw`, `Cslib.Probability.PMF.factorLeftKernel`,
  `Cslib.Probability.PMF.factorRightKernel`, `Cslib.Probability.PMF.factorJointPMF`, and
  `Cslib.Probability.PMF.factorJointPMF_eq_sepJoint`: given nonnegative factors `L : Matrix X S ℝ`
  and `R : Matrix S Y ℝ` with positive total mass `Z = ∑ x, ∑ y, (L * R) x y`, weighting each
  state by `(∑ x, L x s) * (∑ y, R s y)` and **discarding zero-mass states before dividing** yields
  a conditionally independent separator law realizing the normalized joint distribution
  `(L * R) x y / Z`.
* `Cslib.Probability.PMF.mutualInfo_factorJointPMF_le_entropy`,
  `Cslib.Probability.PMF.mutualInfo_factorJointPMF_le_log_card_pos`,
  `Cslib.Probability.PMF.mutualInfo_factorJointPMF_le_log_card`,
  `Cslib.Probability.PMF.mutualInfo_le_log_card_of_hasNonnegFactorization`, and
  `Cslib.Probability.PMF.mutualInfo_le_log_of_nonnegRank_le`: resulting entropy and
  `log₂`-dimension mutual-information bounds for normalized nonnegative factorizations and
  `Matrix.nonnegRank`.

## Main definitions

* `Cslib.Probability.PMF.sepJoint`: conditionally independent joint law given a separator state.
* `Cslib.Probability.PMF.factorJointPMF`: normalized joint PMF of a nonnegative factorization.
* `Cslib.Probability.PMF.factorStateLaw`, `Cslib.Probability.PMF.factorLeftKernel`,
  `Cslib.Probability.PMF.factorRightKernel`: latent state law and conditional kernels on the
  positive-mass states.

## Main results

* `Cslib.Probability.PMF.mutualInfo_sepJoint_le_entropy`: `I(X; Y) ≤ H(S)`.
* `Cslib.Probability.PMF.mutualInfo_sepJoint_le_log_card`: `I(X; Y) ≤ log₂ |S|`.
* `Cslib.Probability.PMF.factorJointPMF_eq_sepJoint`: normalized nonnegative factors equal a
  separator law on positive-mass states.
* `Cslib.Probability.PMF.mutualInfo_factorJointPMF_le_entropy`,
  `Cslib.Probability.PMF.mutualInfo_factorJointPMF_le_log_card_pos`,
  `Cslib.Probability.PMF.mutualInfo_factorJointPMF_le_log_card`: information bottleneck for
  normalized nonnegative factors.
* `Cslib.Probability.PMF.hasNonnegFactorization_of_toReal_eq_div`: nonnegative factorization of a
  normalized joint probability table obtained by dividing an unnormalized factorization by `Z`.
* `Cslib.Probability.PMF.exists_sepJoint_of_eq_tsum_mul`: normalize nonnegative product weights
  on arbitrary discrete spaces, retaining the mass of each latent state.
* `Cslib.Probability.PMF.hasNonnegFactorization_iff_exists_sepJoint` and
  `Cslib.Probability.PMF.nonnegRank_le_iff_exists_sepJoint`: factoring the joint table through
  a finite set is equivalent to sampling a latent state in that set, then two independent
  observations given the state.
* `Cslib.Probability.PMF.mutualInfo_le_log_card_of_hasNonnegFactorization`,
  `Cslib.Probability.PMF.mutualInfo_le_log_of_nonnegRank_le`: mutual information bounded by the
  logarithm of the nonnegative rank of the joint probability table.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

section LatentSeparator

variable {S X Y : Type*}

/-- Joint distribution of `(X, Y)` obtained by sampling a separator state `s ~ pS` and then
sampling `X ~ pX s` and `Y ~ pY s` conditionally independently given `s`. -/
@[expose] noncomputable def sepJoint (pS : PMF S) (pX : S → PMF X) (pY : S → PMF Y) :
    PMF (X × Y) :=
  pS.bind fun s => (pX s).bind fun x => (pY s).map (x, ·)

/-- Pointwise mass of `sepJoint` as a sum over separator states. -/
theorem sepJoint_apply (pS : PMF S) (pX : S → PMF X) (pY : S → PMF Y) (x : X) (y : Y) :
    sepJoint pS pX pY (x, y) = ∑' s, pS s * (pX s x * pY s y) := by
  simp only [sepJoint, PMF.bind_apply]
  refine tsum_congr fun s => congrArg (pS s * ·) ?_
  exact bind_map_prodMk_apply (pX s) (fun _ => pY s) (x, y)

/-- Real-valued pointwise mass of `sepJoint` over a finite state space `S`. -/
theorem sepJoint_apply_toReal [Fintype S] (pS : PMF S) (pX : S → PMF X) (pY : S → PMF Y)
    (x : X) (y : Y) :
    (sepJoint pS pX pY (x, y)).toReal =
      ∑ s, (pS s).toReal * ((pX s x).toReal * (pY s y).toReal) := by
  rw [sepJoint_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul]

/-- **Mutual information bottleneck across a separator state.** If `X` and `Y` are conditionally
independent given `S ~ pS`, then `I(X; Y) ≤ H(S)` via stochastic data processing
(`mutualInfo_bind_fst_le`). -/
theorem mutualInfo_sepJoint_le_entropy [Finite S] [Finite X] [Finite Y]
    (pS : PMF S) (pX : S → PMF X) (pY : S → PMF Y) :
    mutualInfo (sepJoint pS pX pY) ≤ entropy pS := by
  let q : PMF (S × Y) := pS.bind fun s => (pY s).map (s, ·)
  have hproc : q.bind (fun z => (pX z.1).map (·, z.2)) = sepJoint pS pX pY := by
    unfold q sepJoint
    rw [PMF.bind_bind]
    refine congrArg pS.bind (funext fun s => ?_)
    rw [PMF.bind_map]
    exact PMF.bind_comm (pY s) (pX s) fun y x => PMF.pure (x, y)
  calc mutualInfo (sepJoint pS pX pY)
      = mutualInfo (q.bind fun z => (pX z.1).map (·, z.2)) := congrArg mutualInfo hproc.symm
    _ ≤ mutualInfo q := mutualInfo_bind_fst_le q pX
    _ ≤ entropy (q.map Prod.fst) := mutualInfo_le_entropy_map_fst q
    _ = entropy pS := congrArg entropy (map_fst_bind_pair pS pY)

/-- **Log-cardinality mutual information bottleneck.** If `X` and `Y` are conditionally independent
given `S ~ pS` over a finite state space `S`, then `I(X; Y) ≤ log₂ |S|`. -/
theorem mutualInfo_sepJoint_le_log_card [Fintype S] [Finite X] [Finite Y]
    (pS : PMF S) (pX : S → PMF X) (pY : S → PMF Y) :
    mutualInfo (sepJoint pS pX pY) ≤ Real.logb 2 (Fintype.card S) :=
  (mutualInfo_sepJoint_le_entropy pS pX pY).trans (entropy_le_log_card pS)

/-- A trivial (subsingleton) separator state space forces `I(X; Y) = 0`. -/
theorem mutualInfo_sepJoint_eq_zero_of_subsingleton [Subsingleton S]
    [Finite X] [Finite Y] (pS : PMF S) (pX : S → PMF X) (pY : S → PMF Y) :
    mutualInfo (sepJoint pS pX pY) = 0 :=
  le_antisymm
    ((mutualInfo_sepJoint_le_entropy pS pX pY).trans_eq
      (entropy_eq_zero_of_subsingleton_support pS (Set.subsingleton_of_subsingleton)))
    (mutualInfo_nonneg _)

end LatentSeparator

section NonnegFactors

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

private lemma sum_mul_eq_sum_stateMass (L : Matrix X S ℝ) (R : Matrix S Y ℝ) :
    (∑ x : X, ∑ y : Y, (L * R) x y) = ∑ s : S, (∑ x : X, L x s) * (∑ y : Y, R s y) := by
  simp_rw [Matrix.mul_apply]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul_sum]

omit [Fintype S] in
private lemma leftMass_pos_of_stateMass_pos {L : Matrix X S ℝ} {R : Matrix S Y ℝ}
    (hL : ∀ x s, 0 ≤ L x s) {s : S}
    (hs : 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)) :
    0 < ∑ x : X, L x s := by
  have hl : 0 ≤ ∑ x : X, L x s := Finset.sum_nonneg fun x _ => hL x s
  rcases hl.eq_or_lt with h0 | hpos
  · simp [← h0] at hs
  · exact hpos

omit [Fintype S] in
private lemma rightMass_pos_of_stateMass_pos {L : Matrix X S ℝ} {R : Matrix S Y ℝ}
    (hR : ∀ s y, 0 ≤ R s y) {s : S}
    (hs : 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)) :
    0 < ∑ y : Y, R s y := by
  have hr : 0 ≤ ∑ y : Y, R s y := Finset.sum_nonneg fun y _ => hR s y
  rcases hr.eq_or_lt with h0 | hpos
  · simp [← h0] at hs
  · exact hpos

omit [Fintype S] in
private lemma entry_mul_eq_zero_of_stateMass_not_pos {L : Matrix X S ℝ} {R : Matrix S Y ℝ}
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y) {s : S}
    (hs : ¬0 < (∑ x : X, L x s) * (∑ y : Y, R s y)) (x : X) (y : Y) :
    L x s * R s y = 0 := by
  have hl : 0 ≤ ∑ x' : X, L x' s := Finset.sum_nonneg fun x' _ => hL x' s
  have hr : 0 ≤ ∑ y' : Y, R s y' := Finset.sum_nonneg fun y' _ => hR s y'
  have hprod : (∑ x' : X, L x' s) * (∑ y' : Y, R s y') = 0 :=
    le_antisymm (not_lt.mp hs) (mul_nonneg hl hr)
  rcases mul_eq_zero.mp hprod with hl0 | hr0
  · have hx0 : L x s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hL x' s).mp hl0 x (Finset.mem_univ x)
    simp [hx0]
  · have hy0 : R s y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => hR s y').mp hr0 y (Finset.mem_univ y)
    simp [hy0]

/-- Normalized joint PMF on `X × Y` defined by entrywise nonnegative factors `L : Matrix X S ℝ`
and `R : Matrix S Y ℝ` with positive total mass `Z = ∑ x, ∑ y, (L * R) x y`. -/
noncomputable def factorJointPMF (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y) : PMF (X × Y) :=
  ofRealWeights (w := fun p : X × Y => (L * R) p.1 p.2 / ∑ x : X, ∑ y : Y, (L * R) x y)
    ⟨fun p => div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hL p.1 s) (hR s p.2)) hZ.le,
      by
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.sum_div]
        exact div_self hZ.ne'⟩

/-- Pointwise real probability mass of `factorJointPMF`. -/
@[simp] theorem factorJointPMF_apply_toReal (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y) (x : X) (y : Y) :
    (factorJointPMF L R hL hR hZ (x, y)).toReal =
      (L * R) x y / ∑ x' : X, ∑ y' : Y, (L * R) x' y' :=
  ofRealWeights_toReal _ (x, y)

open Classical in
/-- State distribution obtained from nonnegative factors `L, R` by weighting each state by its total
mass `(∑ x, L x s) * (∑ y, R s y)` and discarding zero-mass states before dividing. -/
noncomputable def factorStateLaw (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y) :
    PMF {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)} :=
  ofRealWeights
    (w := fun s => ((∑ x : X, L x s.val) * (∑ y : Y, R s.val y)) /
      ∑ x : X, ∑ y : Y, (L * R) x y)
    ⟨fun s => div_nonneg s.property.le hZ.le, by
      rw [← Finset.sum_div, sum_mul_eq_sum_stateMass L R]
      have hsum :
          (∑ s : {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)},
            (∑ x : X, L x s.val) * (∑ y : Y, R s.val y)) =
          ∑ s : S, (∑ x : X, L x s) * (∑ y : Y, R s y) :=
        Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun s hs => by
          have hnp : ¬0 < (∑ x : X, L x s) * (∑ y : Y, R s y) := fun hpos =>
            hs ⟨⟨s, hpos⟩, rfl⟩
          have hl : 0 ≤ ∑ x : X, L x s := Finset.sum_nonneg fun x _ => hL x s
          have hr : 0 ≤ ∑ y : Y, R s y := Finset.sum_nonneg fun y _ => hR s y
          exact le_antisymm (not_lt.mp hnp) (mul_nonneg hl hr)) fun _ => rfl
      rw [hsum, div_self (sum_mul_eq_sum_stateMass L R ▸ hZ.ne')]⟩

/-- Pointwise real probability mass of `factorStateLaw`. -/
@[simp] theorem factorStateLaw_apply_toReal (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y)
    (s : {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}) :
    (factorStateLaw L R hL hR hZ s).toReal =
      ((∑ x : X, L x s.val) * (∑ y : Y, R s.val y)) / ∑ x : X, ∑ y : Y, (L * R) x y :=
  ofRealWeights_toReal _ s

/-- Left conditional kernel on positive-mass states, dividing `L x s` by its strictly positive
column sum `∑ x', L x' s`. -/
noncomputable def factorLeftKernel (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s)
    (s : {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}) : PMF X :=
  ofRealWeights (w := fun x => L x s.val / ∑ x' : X, L x' s.val)
    ⟨fun x => div_nonneg (hL x s.val) (leftMass_pos_of_stateMass_pos hL s.property).le,
      by rw [← Finset.sum_div, div_self (leftMass_pos_of_stateMass_pos hL s.property).ne']⟩

omit [Fintype S] in
/-- Pointwise real probability mass of `factorLeftKernel`. -/
@[simp] theorem factorLeftKernel_apply_toReal (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s)
    (s : {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}) (x : X) :
    (factorLeftKernel L R hL s x).toReal = L x s.val / ∑ x' : X, L x' s.val :=
  ofRealWeights_toReal _ x

/-- Right conditional kernel on positive-mass states, dividing `R s y` by its strictly positive
row sum `∑ y', R s y'`. -/
noncomputable def factorRightKernel (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hR : ∀ s y, 0 ≤ R s y)
    (s : {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}) : PMF Y :=
  ofRealWeights (w := fun y => R s.val y / ∑ y' : Y, R s.val y')
    ⟨fun y => div_nonneg (hR s.val y) (rightMass_pos_of_stateMass_pos hR s.property).le,
      by rw [← Finset.sum_div, div_self (rightMass_pos_of_stateMass_pos hR s.property).ne']⟩

omit [Fintype S] in
/-- Pointwise real probability mass of `factorRightKernel`. -/
@[simp] theorem factorRightKernel_apply_toReal (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hR : ∀ s y, 0 ≤ R s y)
    (s : {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}) (y : Y) :
    (factorRightKernel L R hR s y).toReal = R s.val y / ∑ y' : Y, R s.val y' :=
  ofRealWeights_toReal _ y

/-- **Normalized nonnegative factors realize a separator law on positive-mass states.** Discarding
zero-mass states before dividing preserves every joint entry of `(L * R) / Z`. -/
theorem factorJointPMF_eq_sepJoint (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y) :
    factorJointPMF L R hL hR hZ =
      sepJoint (factorStateLaw L R hL hR hZ)
        (factorLeftKernel L R hL) (factorRightKernel L R hR) := by
  classical
  refine PMF.ext fun ⟨x, y⟩ => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    factorJointPMF_apply_toReal, sepJoint_apply_toReal]
  have hterm (s : {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}) :
      (factorStateLaw L R hL hR hZ s).toReal *
          ((factorLeftKernel L R hL s x).toReal *
            (factorRightKernel L R hR s y).toReal) =
        L x s.val * R s.val y / ∑ x' : X, ∑ y' : Y, (L * R) x' y' := by
    rw [factorStateLaw_apply_toReal, factorLeftKernel_apply_toReal,
      factorRightKernel_apply_toReal]
    have hl := (leftMass_pos_of_stateMass_pos hL s.property).ne'
    have hr := (rightMass_pos_of_stateMass_pos hR s.property).ne'
    field_simp [hl, hr, hZ.ne']
  simp_rw [hterm]
  rw [Matrix.mul_apply, Finset.sum_div]
  symm
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun s hs => by
    have hnp : ¬0 < (∑ x' : X, L x' s) * (∑ y' : Y, R s y') := fun hpos =>
      hs ⟨⟨s, hpos⟩, rfl⟩
    rw [entry_mul_eq_zero_of_stateMass_not_pos hL hR hnp x y, zero_div]) fun _ => rfl

/-- **Entropy bottleneck for normalized nonnegative factors.** -/
theorem mutualInfo_factorJointPMF_le_entropy (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y) :
    mutualInfo (factorJointPMF L R hL hR hZ) ≤ entropy (factorStateLaw L R hL hR hZ) := by
  rw [factorJointPMF_eq_sepJoint]
  exact mutualInfo_sepJoint_le_entropy _ _ _

/-- **Positive-mass state bottleneck for normalized nonnegative factors.** Discarding zero-mass
states sharpens the log-cardinality bound to the count of positive-mass states. -/
theorem mutualInfo_factorJointPMF_le_log_card_pos (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y) :
    mutualInfo (factorJointPMF L R hL hR hZ) ≤
      Real.logb 2 (Nat.card {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}) := by
  classical
  rw [Nat.card_eq_fintype_card, factorJointPMF_eq_sepJoint]
  exact mutualInfo_sepJoint_le_log_card _ _ _

/-- **Ambient state-cardinality bottleneck for normalized nonnegative factors.** -/
theorem mutualInfo_factorJointPMF_le_log_card (L : Matrix X S ℝ) (R : Matrix S Y ℝ)
    (hL : ∀ x s, 0 ≤ L x s) (hR : ∀ s y, 0 ≤ R s y)
    (hZ : 0 < ∑ x : X, ∑ y : Y, (L * R) x y) :
    mutualInfo (factorJointPMF L R hL hR hZ) ≤ Real.logb 2 (Fintype.card S) := by
  classical
  let Pos := {s : S // 0 < (∑ x : X, L x s) * (∑ y : Y, R s y)}
  have hne : Nonempty Pos := ⟨(factorStateLaw L R hL hR hZ).support_nonempty.choose⟩
  have hpos : (0 : ℝ) < (Fintype.card Pos : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (Fintype.card Pos : ℝ) ≤ (Fintype.card S : ℝ) :=
    Nat.cast_le.mpr (Fintype.card_subtype_le _)
  refine (mutualInfo_factorJointPMF_le_log_card_pos L R hL hR hZ).trans ?_
  rw [Nat.card_eq_fintype_card]
  exact Real.logb_le_logb_of_le one_lt_two hpos hle

end NonnegFactors

section NonnegRankBounds

variable {S X Y : Type*}

/-- Rescaling a nonnegative matrix factorization by a normalizing constant `Z` gives a nonnegative
factorization of the normalized joint probability table of `P : PMF (X × Y)`. -/
theorem hasNonnegFactorization_of_toReal_eq_div [Fintype S]
    (P : PMF (X × Y)) {M : Matrix X Y ℝ} {Z : ℝ}
    (hfac : M.HasNonnegFactorization S)
    (hP : ∀ x y, (P (x, y)).toReal = M x y / Z) :
    (Matrix.of fun x y => (P (x, y)).toReal).HasNonnegFactorization S := by
  obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := P.support_nonempty
  have hpos : 0 < M x₀ y₀ / Z := hP x₀ y₀ ▸ ENNReal.toReal_pos hp₀ (P.apply_ne_top _)
  have hZ : 0 ≤ Z := le_of_not_gt fun hneg =>
    (div_nonpos_of_nonneg_of_nonpos (hfac.nonneg x₀ y₀) hneg.le).not_gt hpos
  obtain ⟨L, R, hL, hR, hLR⟩ := hfac
  refine ⟨Matrix.of fun x s => L x s / Z, R,
    fun x s => div_nonneg (hL x s) hZ, hR, Matrix.ext fun x y => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, div_mul_eq_mul_div, ← Finset.sum_div, hP x y]
  exact congrArg (· / Z) (congrFun (congrFun hLR x) y)

/-- A sum of nonnegative product weights giving a probability law is a mixture of product
laws. The mixing mass is the product of the two marginal totals, even on unused states.
Neither the state nor the observation spaces need be finite. -/
theorem exists_sepJoint_of_eq_tsum_mul (P : PMF (X × Y)) (L : S → X → ℝ≥0∞)
    (R : S → Y → ℝ≥0∞) (h : ∀ x y, P (x, y) = ∑' s, L s x * R s y) :
    ∃ (q : PMF S) (a : S → PMF X) (b : S → PMF Y), P = sepJoint q a b ∧
      ∀ s, q s = (∑' x, L s x) * ∑' y, R s y := by
  let l (s : S) := ∑' x, L s x
  let r (s : S) := ∑' y, R s y
  have mass (s : S) : l s * r s = ∑' p : X × Y, L s p.1 * R s p.2 := by
    rw [tsum_prod' (f := fun p : X × Y => L s p.1 * R s p.2)]
    simp only [l, r, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hw : (∑' s, l s * r s) = 1 := by
    simp_rw [mass]
    rw [tsum_comm]
    exact (tsum_congr fun p : X × Y => (h p.1 p.2).symm).trans P.tsum_coe
  let q : PMF S := ⟨fun s => l s * r s, CompleteLattice.summable.hasSum_iff.2 hw⟩
  have kernels (s : S) : ∃ (a : PMF X) (b : PMF Y),
      ∀ x y, l s * r s * (a x * b y) = L s x * R s y := by
    by_cases h0 : l s * r s = 0
    · refine ⟨P.map Prod.fst, P.map Prod.snd, fun x y => ?_⟩
      rw [h0, zero_mul]
      exact (tsum_eq_zero_iff.mp ((mass s).symm.trans h0) (x, y)).symm
    have hl : l s ≠ 0 := left_ne_zero_of_mul h0
    have hr : r s ≠ 0 := right_ne_zero_of_mul h0
    have hfin : l s * r s ≠ ∞ := q.apply_ne_top s
    have hl' := (ENNReal.lt_top_of_mul_ne_top_left hfin hr).ne
    have hr' := (ENNReal.lt_top_of_mul_ne_top_right hfin hl).ne
    refine ⟨PMF.normalize (L s) hl hl', PMF.normalize (R s) hr hr', fun x y => ?_⟩
    change l s * r s * (L s x / l s * (R s y / r s)) = _
    rw [mul_mul_mul_comm, ENNReal.mul_div_cancel hl hl', ENNReal.mul_div_cancel hr hr']
  choose a b hab using kernels
  refine ⟨q, a, b, PMF.ext fun ⟨x, y⟩ => ?_, fun _ => rfl⟩
  rw [h, sepJoint_apply]
  exact tsum_congr fun s => (hab s x y).symm

/-- A nonnegative factorization of a joint probability table through `S` is equivalent to
a mixture of product distributions indexed by `S`. Zero-weight states are allowed. -/
theorem hasNonnegFactorization_iff_exists_sepJoint [Fintype S]
    (P : PMF (X × Y)) :
    (Matrix.of fun x y => (P (x, y)).toReal).HasNonnegFactorization S ↔
      ∃ (q : PMF S) (a : S → PMF X) (b : S → PMF Y), P = sepJoint q a b := by
  constructor
  · rintro ⟨L, R, hL, hR, hLR⟩
    have h (x : X) (y : Y) : P (x, y) =
        ∑' s, ENNReal.ofReal (L x s) * ENNReal.ofReal (R s y) := by
      have he : (L * R) x y = (P (x, y)).toReal :=
        congrArg (fun M : Matrix X Y ℝ => M x y) hLR
      rw [tsum_fintype, ← ENNReal.ofReal_toReal (P.apply_ne_top (x, y)), ← he, Matrix.mul_apply,
        ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (hL x s) (hR s y)]
      exact Finset.sum_congr rfl fun s _ => ENNReal.ofReal_mul (hL x s)
    obtain ⟨q, a, b, hp, _⟩ := exists_sepJoint_of_eq_tsum_mul P
      (fun s x => ENNReal.ofReal (L x s)) (fun s y => ENNReal.ofReal (R s y)) h
    exact ⟨q, a, b, hp⟩
  · rintro ⟨q, a, b, rfl⟩
    refine ⟨Matrix.of fun x s => (q s).toReal * (a s x).toReal,
      Matrix.of fun s y => (b s y).toReal,
      fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      fun _ _ => ENNReal.toReal_nonneg, Matrix.ext fun x y => ?_⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, sepJoint_apply_toReal, mul_assoc]

/-- Nonnegative rank at most `r` is exactly realizability with `r` latent states, allowing
states of probability zero. -/
theorem nonnegRank_le_iff_exists_sepJoint (P : PMF (X × Y)) {r : ℕ} :
    (Matrix.of fun x y => (P (x, y)).toReal).nonnegRank ≤ r ↔
      ∃ (q : PMF (Fin r)) (a : Fin r → PMF X) (b : Fin r → PMF Y), P = sepJoint q a b :=
  Matrix.nonnegRank_le_iff.trans (hasNonnegFactorization_iff_exists_sepJoint P)

/-- **Mutual information bound from a nonnegative matrix factorization.** If the real probability
table of `P : PMF (X × Y)` admits a nonnegative factorization through `S`, then
`I(X; Y) ≤ log₂ |S|`. -/
theorem mutualInfo_le_log_card_of_hasNonnegFactorization [Fintype S] [Finite X] [Finite Y]
    (P : PMF (X × Y))
    (hfac : (Matrix.of fun x y => (P (x, y)).toReal).HasNonnegFactorization S) :
    mutualInfo P ≤ Real.logb 2 (Fintype.card S) := by
  obtain ⟨q, a, b, rfl⟩ := (hasNonnegFactorization_iff_exists_sepJoint P).1 hfac
  exact mutualInfo_sepJoint_le_log_card q a b

/-- **Mutual information bound from nonnegative rank.** If the real probability table of
`P : PMF (X × Y)` has nonnegative rank at most `r`, then `I(X; Y) ≤ log₂ r`. -/
theorem mutualInfo_le_log_of_nonnegRank_le [Finite X] [Finite Y] (P : PMF (X × Y)) {r : ℕ}
    (hr : (Matrix.of fun x y => (P (x, y)).toReal).nonnegRank ≤ r) :
    mutualInfo P ≤ Real.logb 2 r := by
  obtain ⟨q, a, b, rfl⟩ := (nonnegRank_le_iff_exists_sepJoint P).1 hr
  simpa only [Fintype.card_fin] using mutualInfo_sepJoint_le_log_card q a b

end NonnegRankBounds

end Cslib.Probability.PMF
