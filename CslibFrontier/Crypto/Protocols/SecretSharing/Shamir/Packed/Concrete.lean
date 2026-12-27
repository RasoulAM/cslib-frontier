/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Games and Attacks for Packed Shamir Secret Sharing

This module wraps the exact-`PMF` privacy and ramp-gap results from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed` in resource-indexed
`Game.IndistinguishableWithin` bounds over arbitrary `Within` predicates, paired with two sharp
exact `= 1` distinguishing attacks beyond the privacy threshold:

1. **Concrete `t`-threshold privacy (`0` advantage):**
   - `packedPrivacy_indistinguishableWithin` proves `0`-error indistinguishability of `T n`'s packed
     shares across arbitrary `Within` whenever `(T n).card ≤ (params n).privacyThreshold`.
2. **Sharp `(d + 1)`-share SIMD reconstruction break (`= 1` advantage):**
   - `packedReconstructDistinguisher` recovers the entire secret vector whenever
     `(params n).degree + 1 ≤ (U n).card`, achieving exact advantage `= 1` for any `s₀ n ≠ s₁ n`
     (`advantage_packedReconstruct`).
3. **Sharp `(paddingDim + 1)`-share / ramp-gap linear-functional break (`= 1` advantage):**
   - Even below `degree + 1`, whenever `(params n).paddingDim < (U n).card` (which equals
     `privacyThreshold < (U n).card` when `t + ℓ = d + 1`), `rampGapSecretEval` is uniquely
     determined by `U n`'s shares via `rampGapShareEval_packShare`, giving an exact `= 1`
     distinguishing attack `packedRampGapDistinguisher` whenever `s₀ n` and `s₁ n` separate
     `rampGapSecretEval` (`advantage_packedRampGap`), and in particular whenever they differ at a
     single coordinate `j₀ n` (`advantage_packedRampGap_singleCoord`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.PackedViewAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packedShareViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packedReconstructDistinguisher`:
  packed-share view game and `(d + 1)`-share full-vector distinguisher.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.rampGapSecretEval`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.rampGapShareEval`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.packedRampGapDistinguisher`:
  ramp-gap linear functional on secrets/shares and `(paddingDim + 1)`-share distinguisher.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.packedPrivacy_indistinguishableWithin`:
  `0`-advantage concrete privacy for `|T n| ≤ privacyThreshold`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_packedReconstruct`:
  exact `= 1` advantage for `degree + 1 ≤ |U n|` and `s₀ n ≠ s₁ n`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.rampGapShareEval_packShare`:
  algebraic identity equating `rampGapShareEval` on `U`'s shares with `rampGapSecretEval`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_packedRampGap`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_packedRampGap_singleCoord`:
  exact `= 1` ramp-gap distinguishing advantage for `paddingDim < |U n|`.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section PackedGames

variable {F SecretIdx Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)]
variable [∀ n, Fintype (SecretIdx n)] [∀ n, Fintype (Party n)]

/-- Distinguisher over the packed shares observed by coalition `T n`. -/
abbrev PackedViewAdversary (F Party : ℕ → Type*) (T : ∀ n, Finset (Party n)) :=
  ∀ n, (T n → F n) → ProbComp Bool

/-- Concrete packed Shamir view game for secret vector `s n : SecretIdx n → F n` on `T n`. -/
@[expose] noncomputable def packedShareViewGame
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (T : ∀ n, Finset (Party n)) (s : ∀ n, SecretIdx n → F n)
    (D : PackedViewAdversary F Party T) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (PackedRandomness (params n))).bind fun r =>
    ProbComp.eval (D n fun i => packShare (params n) r (s n) i)

/-- **Concrete `t`-threshold packed privacy:** any coalition `T n` of size at most
`(params n).privacyThreshold` has `0` distinguishing advantage between `s₀` and `s₁` over arbitrary
`Within`. -/
theorem packedPrivacy_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (T : ∀ n, Finset (Party n))
    (hT : ∀ n, (T n).card ≤ (params n).privacyThreshold)
    (s₀ s₁ : ∀ n, SecretIdx n → F n)
    (Within : ℕ → Resource → PackedViewAdversary F Party T → Prop) :
    Game.IndistinguishableWithin (packedShareViewGame params T s₀)
      (packedShareViewGame params T s₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : packedShareViewGame params T s₀ D n = packedShareViewGame params T s₁ D n := by
    have hrewrite : ∀ s : ∀ n, SecretIdx n → F n,
        packedShareViewGame params T s D n =
          (viewDistOf (PMF.uniformOfFintype (PackedRandomness (params n)))
            (packShare (params n)) (T n) (s n)).bind (fun v => ProbComp.eval (D n v)) := fun s =>
      (PMF.bind_map (PMF.uniformOfFintype (PackedRandomness (params n)))
        (fun r (i : T n) => packShare (params n) r (s n) i)
        (fun v => ProbComp.eval (D n v))).symm
    rw [hrewrite s₀, hrewrite s₁,
      viewDist_packShare_eq (params n) (T n) (hT n) (s₀ n) (s₁ n)]
  rw [hdist, Game.advantage_self]

/-- Deterministic `(d + 1)`-share distinguisher applying `packReconstruct` to `U n`'s shares. -/
@[expose] noncomputable def packedReconstructDistinguisher [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (U : ∀ n, Finset (Party n)) (s₀ : ∀ n, SecretIdx n → F n) :
    PackedViewAdversary F Party U :=
  fun n v => pure (decide (packReconstruct (params n) (U n) v = s₀ n))

/-- **Sharp `(d + 1)`-share full-vector break (`= 1` advantage):** whenever
`(params n).degree + 1 ≤ (U n).card` and `s₀ n ≠ s₁ n`, `packedReconstructDistinguisher` achieves
exact distinguishing advantage `1`. -/
theorem advantage_packedReconstruct [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (U : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, SecretIdx n → F n)
    {n : ℕ} (hU : (params n).degree + 1 ≤ (U n).card) (hne : s₀ n ≠ s₁ n) :
    Game.advantage
      (packedShareViewGame params U s₀ (packedReconstructDistinguisher params U s₀) n)
      (packedShareViewGame params U s₁ (packedReconstructDistinguisher params U s₀) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [packedShareViewGame, packedReconstructDistinguisher] with ⟨r, rfl⟩
    simp [packReconstruct_packShare_eq (params n) r (s₀ n) hU]
  · supp_cases hb [packedShareViewGame, packedReconstructDistinguisher] with ⟨r, rfl⟩
    simp [packReconstruct_packShare_eq (params n) r (s₁ n) hU, hne.symm]

/-- Secret-side linear functional determined by `U`'s shares at `secretPoint j₀` when
`params.paddingDim < U.card` (`t < U.card` for tight `t + ℓ = d + 1`). -/
@[expose] noncomputable def rampGapSecretEval {F SecretIdx Party : Type*} [Field F]
    [Fintype SecretIdx] [Fintype Party] [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (j₀ : SecretIdx) (U : Finset Party)
    (s : SecretIdx → F) : F :=
  s j₀ -
    ∑ j ∈ Finset.univ.erase j₀,
      (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
        (Sum.inl j)).eval (params.secretPoint j₀) * s j

/-- Share-side linear combination of `U`'s shares equaling `rampGapSecretEval params j₀ U s`. -/
@[expose] noncomputable def rampGapShareEval {F SecretIdx Party : Type*} [Field F]
    [Fintype SecretIdx] [Fintype Party] [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (j₀ : SecretIdx) (U : Finset Party)
    (v : U → F) : F :=
  ∑ i : U,
    (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
      (Sum.inr i.val)).eval (params.secretPoint j₀) * v i

/-- Evaluating `rampGapShareEval` on `U`'s packed shares deterministically recovers
`rampGapSecretEval params j₀ U s` whenever `params.paddingDim < U.card`. -/
theorem rampGapShareEval_packShare {F SecretIdx Party : Type*} [Field F]
    [Fintype SecretIdx] [Fintype Party] [DecidableEq SecretIdx] [DecidableEq Party]
    (params : PackedParams F SecretIdx Party) (j₀ : SecretIdx) (U : Finset Party)
    (hU : params.paddingDim < U.card) (r : PackedRandomness params) (s : SecretIdx → F) :
    rampGapShareEval params j₀ U (fun i => packShare params r s i) =
      rampGapSecretEval params j₀ U s := by
  have hcard : params.degree + 1 ≤ (Finset.univ.erase j₀).card + U.card := by
    have herase : (Finset.univ.erase j₀).card + 1 = Fintype.card SecretIdx := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j₀, Finset.mem_univ j₀⟩)
    dsimp [PackedParams.paddingDim] at hU
    omega
  have hmix := eval_secretPoint_eq_sum_eval_basis_mixed params j₀ U hcard r s
  have hsum :
      rampGapShareEval params j₀ U (fun i => packShare params r s i) =
        ∑ i ∈ U,
          (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
            (Sum.inr i)).eval (params.secretPoint j₀) * packShare params r s i :=
    Finset.sum_coe_sort U
      (fun i => (_root_.Lagrange.basis ((Finset.univ.erase j₀).disjSum U) params.allPoint
        (Sum.inr i)).eval (params.secretPoint j₀) * packShare params r s i)
  rw [hsum]
  exact eq_sub_of_add_eq' hmix.symm

/-- Deterministic `(paddingDim + 1)`-share / ramp-gap distinguisher evaluating
`rampGapShareEval`. -/
@[expose] noncomputable def packedRampGapDistinguisher
    [∀ n, DecidableEq (SecretIdx n)] [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (j₀ : ∀ n, SecretIdx n) (U : ∀ n, Finset (Party n)) (s₀ : ∀ n, SecretIdx n → F n) :
    PackedViewAdversary F Party U :=
  fun n v =>
    pure
      (decide (rampGapShareEval (params n) (j₀ n) (U n) v =
        rampGapSecretEval (params n) (j₀ n) (U n) (s₀ n)))

/-- **Sharp `(paddingDim + 1)`-share / ramp-gap break (`= 1` advantage):** whenever
`(params n).paddingDim < (U n).card` (in particular `(params n).privacyThreshold < (U n).card`
when `t + ℓ = d + 1`) and `rampGapSecretEval` separates `s₀ n` and `s₁ n`,
`packedRampGapDistinguisher` achieves exact advantage `1` without needing `degree + 1` shares. -/
theorem advantage_packedRampGap
    [∀ n, DecidableEq (SecretIdx n)] [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (j₀ : ∀ n, SecretIdx n) (U : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, SecretIdx n → F n)
    {n : ℕ} (hU : (params n).paddingDim < (U n).card)
    (hne : rampGapSecretEval (params n) (j₀ n) (U n) (s₀ n) ≠
      rampGapSecretEval (params n) (j₀ n) (U n) (s₁ n)) :
    Game.advantage
      (packedShareViewGame params U s₀ (packedRampGapDistinguisher params j₀ U s₀) n)
      (packedShareViewGame params U s₁ (packedRampGapDistinguisher params j₀ U s₀) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [packedShareViewGame, packedRampGapDistinguisher] with ⟨r, rfl⟩
    simp [rampGapShareEval_packShare (params n) (j₀ n) (U n) hU r (s₀ n)]
  · supp_cases hb [packedShareViewGame, packedRampGapDistinguisher] with ⟨r, rfl⟩
    simp [rampGapShareEval_packShare (params n) (j₀ n) (U n) hU r (s₁ n), hne.symm]

/-- Single-coordinate specialization of `advantage_packedRampGap`: for any parameters (tight or
non-tight) with `(params n).paddingDim < (U n).card`, any two secret vectors differing solely at
`j₀ n` are distinguished with exact advantage `1`. -/
theorem advantage_packedRampGap_singleCoord
    [∀ n, DecidableEq (SecretIdx n)] [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, PackedParams (F n) (SecretIdx n) (Party n))
    (j₀ : ∀ n, SecretIdx n) (U : ∀ n, Finset (Party n)) (s₀ s₁ : ∀ n, SecretIdx n → F n)
    {n : ℕ} (hU : (params n).paddingDim < (U n).card)
    (hdiff : s₀ n (j₀ n) ≠ s₁ n (j₀ n))
    (hagree : ∀ j, j ≠ j₀ n → s₀ n j = s₁ n j) :
    Game.advantage
      (packedShareViewGame params U s₀ (packedRampGapDistinguisher params j₀ U s₀) n)
      (packedShareViewGame params U s₁ (packedRampGapDistinguisher params j₀ U s₀) n) = 1 := by
  have hne : rampGapSecretEval (params n) (j₀ n) (U n) (s₀ n) ≠
      rampGapSecretEval (params n) (j₀ n) (U n) (s₁ n) := by
    have hsum :
        ∑ j ∈ Finset.univ.erase (j₀ n),
          (_root_.Lagrange.basis ((Finset.univ.erase (j₀ n)).disjSum (U n))
            (params n).allPoint (Sum.inl j)).eval ((params n).secretPoint (j₀ n)) * s₀ n j =
        ∑ j ∈ Finset.univ.erase (j₀ n),
          (_root_.Lagrange.basis ((Finset.univ.erase (j₀ n)).disjSum (U n))
            (params n).allPoint (Sum.inl j)).eval ((params n).secretPoint (j₀ n)) * s₁ n j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hagree j (Finset.ne_of_mem_erase hj)]
    simp only [rampGapSecretEval, hsum]
    intro heq
    exact hdiff (sub_left_inj.mp heq)
  exact advantage_packedRampGap params j₀ U s₀ s₁ hU hne

end PackedGames

end Cslib.Crypto.Protocols.SecretSharing.Shamir
