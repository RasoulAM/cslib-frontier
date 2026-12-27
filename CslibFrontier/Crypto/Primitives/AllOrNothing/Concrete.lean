/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AllOrNothing
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Game-Based Security for Linear All-or-Nothing Transforms

Game-based concrete distinguishing experiments for the randomized `(k, r)`-AONT threshold model
(`aontObsGame`) and the semantic coordinate-`1`-AONT model (`oneAontRealGame`, `oneAontIdealGame`)
from `CslibFrontier/Crypto/Primitives/AllOrNothing.lean`, expressed directly in terms of
`Game.IndistinguishableWithin`.

## Main definitions

* `ObsAdversary`: partial-observation adversary bundle choosing a challenge message pair and
  distinguishing from observed coordinates `O n → F n`.
* `aontObsGame`: partial-observation threshold game for randomized linear `(k, r)`-AONTs.
* `fullInvObsAdversary`: full-output adversary recovering the challenged message via `invert`.
* `oneAontRealGame`, `oneAontIdealGame`: real and ideal coordinate-`1`-AONT games.
* `recoverCoordDist`: deterministic coordinate-recovery distinguisher built from `recoverCoord`.

## Main results

* `indistinguishableWithin_aontObsGame_of_observedDist_eq`,
  `indistinguishableWithin_aontObsGame_revVandermonde`:
  concrete `0`-error `Game.IndistinguishableWithin` secrecy whenever `observedDist` is
  message-independent, including `≤ r n`-block observations of `revVandermonde` over any
  commutative ring without requiring distinct evaluation points.
* `not_indistinguishableWithin_aontObsGame_of_fullInv`:
  full-output `invert` attack yielding advantage `1` whenever `IsUnit (M n).det`, `0 < k n`, and
  `Nontrivial (F n)`.
* `indistinguishableWithin_oneAontCoordGame_of_inv_ne_zero`,
  `indistinguishableWithin_oneAontCoordGame_of_isLinearOneAONT`,
  `indistinguishableWithin_oneAontCoordGame_offDiagOnes`:
  concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy whenever `IsUnit (M n).det`
  and `(M n)⁻¹ (i n) (j₀ n) ≠ 0`, covering `IsLinearOneAONT` and `offDiagOnes` over any
  `CommRing` (the latter needing `IsUnit ((s n : F n) - 2)` only when `i n = j₀ n`).
* `not_indistinguishableWithin_oneAontCoordGame_of_inv_zero`,
  `not_indistinguishableWithin_oneAontCoordGame_offDiagOnes_of_eq_two`:
  deterministic `recoverCoord` converse attack achieving advantage `1 - |F n|⁻¹` whenever
  `(M n)⁻¹ i j₀ = 0`, in particular over any `CommRing` for `offDiagOnes (F n) (s n)` when
  `(s n : F n) = 2`.
-/

public section

namespace Cslib.Crypto.Primitives.AllOrNothing

open Cslib.Probability
open scoped ENNReal NNReal Matrix

section PartialObservation

/-- Distinguishing adversary against a linear `(k, r)`-AONT observing output blocks `O n`:
samples a challenge pair `(m₀, m₁)` and returns a Boolean guess from `(m₀, m₁)` and `O n → F n`. -/
structure ObsAdversary (F : ℕ → Type*) (k r : ℕ → ℕ)
    (O : ∀ n, Finset (Fin (k n + r n))) where
  /-- Distribution over challenge message pairs `(m₀, m₁)`. -/
  choosePair : ∀ n, PMF ((Fin (k n) → F n) × (Fin (k n) → F n))
  /-- Distinguisher run on `(m₀, m₁)` and the observed output blocks `O n → F n`. -/
  distinguish : ∀ n, (Fin (k n) → F n) × (Fin (k n) → F n) → (O n → F n) → PMF Bool

/-- Concrete partial-observation experiment for challenge bit `b : Bool` against a linear
`(k, r)`-AONT matrix family `M`: sample `(m₀, m₁) ← adv.choosePair n`, sample uniform auxiliary
randomness `rVec`, expose the blocks `O n` of `transform (M n) (cond b m₁ m₀) rVec`, and output
`adv.distinguish n (m₀, m₁) obs`. -/
@[expose] noncomputable def aontObsGame {F : ℕ → Type*} [∀ n, Semiring (F n)]
    [∀ n, Fintype (F n)] {k r : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n))) (b : Bool) (adv : ObsAdversary F k r O) (n : ℕ) :
    Game :=
  (adv.choosePair n).bind fun pair =>
    (PMF.uniformOfFintype (Fin (r n) → F n)).bind fun rVec =>
      adv.distinguish n pair (fun i : O n => transform (M n) (cond b pair.2 pair.1) rVec i.val)

private theorem aontObsGame_eq_bind_observedDist {F : ℕ → Type*} [∀ n, Semiring (F n)]
    [∀ n, Fintype (F n)] {k r : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n))) (b : Bool) (adv : ObsAdversary F k r O) (n : ℕ) :
    aontObsGame M O b adv n =
      (adv.choosePair n).bind fun pair =>
        (observedDist (M n) (O n) (cond b pair.2 pair.1)).bind (adv.distinguish n pair) := by
  unfold aontObsGame observedDist
  congr 1
  funext pair
  simp only [PMF.bind_map]
  rfl

/-- Concrete `0`-error `Game.IndistinguishableWithin` secrecy whenever `observedDist` is
message-independent (`∀ n m₀ m₁, observedDist (M n) (O n) m₀ = observedDist (M n) (O n) m₁`). -/
theorem indistinguishableWithin_aontObsGame_of_observedDist_eq {Resource : Type*}
    {F : ℕ → Type*} [∀ n, Semiring (F n)] [∀ n, Fintype (F n)] {k r : ℕ → ℕ}
    {M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n)}
    {O : ∀ n, Finset (Fin (k n + r n))}
    (hobs : ∀ n m₀ m₁, observedDist (M n) (O n) m₀ = observedDist (M n) (O n) m₁)
    (Within : ℕ → Resource → ObsAdversary F k r O → Prop) :
    Game.IndistinguishableWithin (aontObsGame M O false) (aontObsGame M O true) Within
      (fun _ _ => 0) := by
  intro n _ adv _
  have heq : aontObsGame M O false adv n = aontObsGame M O true adv n := by
    rw [aontObsGame_eq_bind_observedDist, aontObsGame_eq_bind_observedDist]
    congr 1
    funext pair
    simp only [Bool.cond_false, Bool.cond_true, hobs n pair.1 pair.2]
  rw [heq, Game.advantage_self]

private theorem transform_revVandermonde_eq_eval {F : Type*} [CommRing F] {k r : ℕ}
    (α : Fin (k + r) → F) (m : Fin k → F) (rVec : Fin r → F) (i : Fin (k + r)) :
    transform (revVandermonde α) m rVec i =
      (∑ a : Fin k, Polynomial.C (m a) * Polynomial.X ^ (r + (k - 1 - a.val)) +
        ∑ b : Fin r, Polynomial.C (rVec b) * Polynomial.X ^ (r - 1 - b.val)).eval (α i) := by
  have hev : ∀ p : Polynomial F, p.eval (α i) = Polynomial.evalRingHom (α i) p := fun _ => rfl
  simp only [hev, map_add, map_sum, map_mul, map_pow]
  simp only [← hev, Polynomial.eval_C, Polynomial.eval_X, transform, Matrix.mulVec, dotProduct,
    revVandermonde, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, mul_comm]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.val_rev, Fin.val_castAdd]
    have ha : a.val < k := a.isLt
    rw [show k + r - (a.val + 1) = r + (k - 1 - a.val) by omega]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.val_rev, Fin.val_natAdd]
    have hb : b.val < r := b.isLt
    rw [show k + r - (k + b.val + 1) = r - 1 - b.val by omega]

private theorem revVandermonde_exists_shift {F : Type*} [CommRing F] [Nontrivial F]
    {k r : ℕ} (α : Fin (k + r) → F) {O : Finset (Fin (k + r))} (hOne : O.Nonempty)
    (hcard : O.card ≤ r) (m : Fin k → F) :
    ∃ shift : Fin r → F, ∀ i ∈ O,
      transform (revVandermonde α) m 0 i = transform (revVandermonde α) 0 shift i := by
  classical
  let P : Polynomial F := ∏ o ∈ O, (Polynomial.X - Polynomial.C (α o))
  have hPmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hPdeg : P.natDegree = O.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  let msgPoly : Polynomial F :=
    ∑ a : Fin k, Polynomial.C (m a) * Polynomial.X ^ (r + (k - 1 - a.val))
  let remPoly : Polynomial F := msgPoly %ₘ P
  have hlt_deg : remPoly.natDegree < P.natDegree :=
    Polynomial.natDegree_modByMonic_lt msgPoly hPmon (by
      intro hP1
      have hdeg1 := congrArg Polynomial.natDegree hP1
      rw [hPdeg, Polynomial.natDegree_one] at hdeg1
      exact hOne.card_pos.ne' hdeg1)
  have hrem_deg : remPoly.natDegree < r := by omega
  let shift : Fin r → F := fun b => remPoly.coeff (r - 1 - b.val)
  refine ⟨shift, fun i hi => ?_⟩
  have hPi : P.eval (α i) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hmod_eval : msgPoly.eval (α i) = remPoly.eval (α i) := by
    have hdiv := Polynomial.modByMonic_add_div msgPoly P
    have h1 := congrArg (Polynomial.eval (α i)) hdiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hPi, zero_mul, add_zero] at h1
    exact h1.symm
  have hrem_eval : remPoly.eval (α i) =
      (∑ b : Fin r, Polynomial.C (shift b) * Polynomial.X ^ (r - 1 - b.val)).eval (α i) := by
    rw [Polynomial.eval_eq_sum_range' hrem_deg]
    have hev : ∀ p : Polynomial F, p.eval (α i) = Polynomial.evalRingHom (α i) p := fun _ => rfl
    rw [hev, map_sum]
    simp only [← hev, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    refine (Finset.sum_bij (s := Finset.univ) (t := Finset.range r)
      (fun (b : Fin r) _ => r - 1 - b.val) (fun b _ => ?_) (fun b₁ _ b₂ _ h => ?_)
      (fun d hd => ?_) (fun b _ => ?_)).symm
    · rw [Finset.mem_range]
      omega
    · ext
      have hb₁ := b₁.isLt
      have hb₂ := b₂.isLt
      omega
    · rw [Finset.mem_range] at hd
      refine ⟨⟨r - 1 - d, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · rfl
  rw [transform_revVandermonde_eq_eval, transform_revVandermonde_eq_eval]
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  exact hmod_eval.trans hrem_eval

private theorem revVandermonde_observedDist_eq_zero {F : Type*} [CommRing F] [Fintype F]
    {k r : ℕ} (α : Fin (k + r) → F) {O : Finset (Fin (k + r))} (hcard : O.card ≤ r)
    (m : Fin k → F) :
    observedDist (revVandermonde α) O m = observedDist (revVandermonde α) O 0 := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact PMF.eq_of_subsingleton _ _
  rcases O.eq_empty_or_nonempty with rfl | hOne
  · exact PMF.eq_of_subsingleton _ _
  obtain ⟨shift, heval_eq⟩ := revVandermonde_exists_shift α hOne hcard m
  have hmap_shift :
      (fun rVec (i : O) => transform (revVandermonde α) m rVec i.val) =
        (fun rVec' (i : O) => transform (revVandermonde α) 0 rVec' i.val) ∘
          (fun rVec => rVec + shift) := by
    funext rVec ⟨i, hi⟩
    have hm_split := transform_revVandermonde_eq_eval α m rVec i
    have h0_split := transform_revVandermonde_eq_eval α 0 (rVec + shift) i
    have hm0 := transform_revVandermonde_eq_eval α m 0 i
    have h0s := transform_revVandermonde_eq_eval α 0 shift i
    have hlin : (∑ b : Fin r, Polynomial.C (rVec b + shift b) *
          Polynomial.X ^ (r - 1 - b.val)).eval (α i) =
        (∑ b : Fin r, Polynomial.C (rVec b) * Polynomial.X ^ (r - 1 - b.val)).eval (α i) +
        (∑ b : Fin r, Polynomial.C (shift b) * Polynomial.X ^ (r - 1 - b.val)).eval (α i) := by
      have hev : ∀ p : Polynomial F, p.eval (α i) = Polynomial.evalRingHom (α i) p := fun _ => rfl
      simp only [hev, map_sum, map_mul, map_pow]
      simp only [← hev, Polynomial.eval_C, Polynomial.eval_X, add_mul, Finset.sum_add_distrib]
    dsimp only [Function.comp_apply]
    rw [hm_split, h0_split, Polynomial.eval_add, Polynomial.eval_add]
    simp_rw [Pi.add_apply]
    rw [hlin]
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Polynomial.eval_zero] at h0s ⊢
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero] at hm0
    rw [← hm0, heval_eq i hi, h0s, add_comm]
  rw [observedDist, observedDist, hmap_shift, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_add_right]

/-- Concrete `0`-error `Game.IndistinguishableWithin` threshold secrecy for the column-reversed
Vandermonde `(k, r)`-AONT over any commutative ring whenever `(O n).card ≤ r n`. -/
theorem indistinguishableWithin_aontObsGame_revVandermonde {Resource : Type*}
    {F : ℕ → Type*} [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] {k r : ℕ → ℕ}
    (α : ∀ n, Fin (k n + r n) → F n)
    (O : ∀ n, Finset (Fin (k n + r n))) (hcard : ∀ n, (O n).card ≤ r n)
    (Within : ℕ → Resource → ObsAdversary F k r O → Prop) :
    Game.IndistinguishableWithin
      (aontObsGame (fun n => revVandermonde (α n)) O false)
      (aontObsGame (fun n => revVandermonde (α n)) O true) Within (fun _ _ => 0) :=
  indistinguishableWithin_aontObsGame_of_observedDist_eq
    (fun n m₀ m₁ => (revVandermonde_observedDist_eq_zero (α n) (hcard n) m₀).trans
      (revVandermonde_observedDist_eq_zero (α n) (hcard n) m₁).symm)
    Within

/-- Full-observation distinguishing adversary targeting parameter `n` via `invert (M n)`. -/
@[expose] noncomputable def fullInvObsAdversary {F : ℕ → Type*} [∀ n, CommRing (F n)]
    {k r : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n))) {n : ℕ} [DecidableEq (F n)]
    (hO : ∀ i, i ∈ O n) (hk : 0 < k n) :
    ObsAdversary F k r O where
  choosePair m :=
    if hm : m = n then hm ▸ PMF.pure ((0 : Fin (k n) → F n), fun _ => (1 : F n))
    else PMF.pure (0, 0)
  distinguish m :=
    if hm : m = n then hm ▸ fun _ obs =>
      PMF.pure (decide ((invert (M n) fun i => obs ⟨i, hO i⟩).msg ⟨0, hk⟩ = 1))
    else fun _ _ => PMF.pure false

/-- Over-threshold full-output refutation: when `IsUnit (M n).det`, `0 < k n`, `Nontrivial (F n)`,
and every output coordinate lies in `O n`, `fullInvObsAdversary` achieves advantage `1`, refuting
`Game.IndistinguishableWithin` for any error `< 1`. -/
theorem not_indistinguishableWithin_aontObsGame_of_fullInv {Resource : Type*}
    {F : ℕ → Type*} [∀ n, CommRing (F n)] [∀ n, Fintype (F n)]
    {k r : ℕ → ℕ} (M : ∀ n, Matrix (Fin (k n + r n)) (Fin (k n + r n)) (F n))
    (O : ∀ n, Finset (Fin (k n + r n)))
    (Within : ℕ → Resource → ObsAdversary F k r O → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource} [DecidableEq (F n)] [Nontrivial (F n)] (hdet : IsUnit (M n).det)
    (hk : 0 < k n) (hO : ∀ i, i ∈ O n)
    (hWithin : Within n r₀ (fullInvObsAdversary M O hO hk)) (hε : ε n r₀ < 1) :
    ¬ Game.IndistinguishableWithin (aontObsGame M O false) (aontObsGame M O true) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n r₀ _ hWithin ?_
  rw [Game.advantage_eq_one_of_support Bool.false_ne_true
    (by simp [aontObsGame, fullInvObsAdversary, invert_transform hdet])
    (by simp [aontObsGame, fullInvObsAdversary, invert_transform hdet])]
  exact hε

end PartialObservation

section LinearOneAONT

/-- Concrete real-world coordinate-`1`-AONT distinguishing experiment for matrix family `M`,
target input coordinate `i n`, and omitted output coordinate `j₀ n`. -/
@[expose] noncomputable def oneAontRealGame {F : ℕ → Type*} [∀ n, Semiring (F n)]
    [∀ n, Fintype (F n)] {s : ℕ → ℕ} (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n))
    (i j₀ : ∀ n, Fin (s n))
    (dist : ∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (s n) → F n)).bind fun x =>
    dist n (puncture (j₀ n) (M n *ᵥ x), x (i n))

/-- Ideal-world coordinate-`1`-AONT experiment sampling an independent uniform punctured output
vector `v` and an independent uniform field coordinate `u : F n`. -/
@[expose] noncomputable def oneAontIdealGame (F : ℕ → Type*) [∀ n, Fintype (F n)]
    [∀ n, Nonempty (F n)] (s : ℕ → ℕ) (j₀ : ∀ n, Fin (s n))
    (dist : ∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (({j : Fin (s n) // j ≠ j₀ n} → F n) × F n)).bind (dist n)

/-- Concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy whenever `IsUnit (M n).det`
and `(M n)⁻¹ (i n) (j₀ n) ≠ 0`. -/
theorem indistinguishableWithin_oneAontCoordGame_of_inv_ne_zero {Resource : Type*}
    {F : ℕ → Type*} [∀ n, Field (F n)] [∀ n, Fintype (F n)] {s : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n)) (i j₀ : ∀ n, Fin (s n))
    (hdet : ∀ n, IsUnit (M n).det) (hinv : ∀ n, (M n)⁻¹ (i n) (j₀ n) ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (oneAontRealGame M i j₀) (oneAontIdealGame F s j₀) Within
      (fun _ _ => 0) := by
  intro n _ dist _
  have heq : oneAontRealGame M i j₀ dist n = oneAontIdealGame F s j₀ dist n := by
    have hmap : oneAontRealGame M i j₀ dist n =
        ((PMF.uniformOfFintype (Fin (s n) → F n)).map
          (fun x => (puncture (j₀ n) (M n *ᵥ x), x (i n)))).bind (dist n) := by
      simp only [oneAontRealGame, PMF.bind_map]
      rfl
    rw [hmap, map_puncture_coord_eq_uniform (hdet n) (hinv n), oneAontIdealGame]
  rw [heq, Game.advantage_self]

/-- Concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy for every
`IsLinearOneAONT` matrix family. -/
theorem indistinguishableWithin_oneAontCoordGame_of_isLinearOneAONT {Resource : Type*}
    {F : ℕ → Type*} [∀ n, Field (F n)] [∀ n, Fintype (F n)] {s : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n))
    (hont : ∀ n, IsLinearOneAONT (M n)) (i j₀ : ∀ n, Fin (s n))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (oneAontRealGame M i j₀) (oneAontIdealGame F s j₀) Within
      (fun _ _ => 0) :=
  indistinguishableWithin_oneAontCoordGame_of_inv_ne_zero M i j₀
    (fun n => ((isLinearOneAONT_iff (M n)).mp (hont n)).1)
    (fun n => ((isLinearOneAONT_iff (M n)).mp (hont n)).2 (i n) (j₀ n)) Within

private theorem offDiagOnes_mulVec_apply {F : Type*} [Ring F] {s : ℕ} (x : Fin s → F)
    (j : Fin s) : (offDiagOnes F s *ᵥ x) j = (∑ m, x m) - x j := by
  rw [offDiagOnes, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]

private theorem card_ne_sub_one {F : Type*} [Ring F] {s : ℕ} (j₀ : Fin s) :
    (Fintype.card {j : Fin s // j ≠ j₀} : F) = (s : F) - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, Nat.cast_sub j₀.pos,
    Nat.cast_one]

private noncomputable abbrev offDiagOnesPunctureCoordInv {F : Type*} [CommRing F] {s : ℕ}
    {i j₀ : Fin s} (hs2 : i = j₀ → IsUnit ((s : F) - 2)) :
    ({j : Fin s // j ≠ j₀} → F) × F → (Fin s → F) := fun (v, a) =>
  let S : F :=
    if hi : i = j₀ then (↑(hs2 hi).unit⁻¹ : F) * ((∑ j, v j) - a) else v ⟨i, hi⟩ + a
  fun k => if hk : k = j₀ then S - ∑ j : {j : Fin s // j ≠ j₀}, (S - v j) else S - v ⟨k, hk⟩

private theorem offDiagOnesPunctureCoordEquiv_left_inv {F : Type*} [CommRing F] {s : ℕ}
    {i j₀ : Fin s} (hs2 : i = j₀ → IsUnit ((s : F) - 2)) (x : Fin s → F) :
    offDiagOnesPunctureCoordInv hs2 (puncture j₀ (offDiagOnes F s *ᵥ x), x i) = x := by
  classical
  have hsum_v : ∑ j : {j : Fin s // j ≠ j₀}, puncture j₀ (offDiagOnes F s *ᵥ x) j =
      ((s : F) - 2) * (∑ m, x m) + x j₀ := by
    have h1 : ∀ j : {j : Fin s // j ≠ j₀}, puncture j₀ (offDiagOnes F s *ᵥ x) j =
        (∑ m, x m) - x j.val := fun j => offDiagOnes_mulVec_apply x j.val
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_ne_sub_one j₀]
    have hsub_x : ∑ j : {j : Fin s // j ≠ j₀}, x j.val = (∑ m, x m) - x j₀ := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun m : Fin s => m ≠ j₀)
        (p := fun m => m ≠ j₀) (fun _ => by simp)]
      have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
      rw [← Finset.filter_ne'] at hsplit
      exact eq_sub_of_add_eq' hsplit
    rw [hsub_x]
    ring
  have hS : (if hi : i = j₀ then
      (↑(hs2 hi).unit⁻¹ : F) * ((∑ j, puncture j₀ (offDiagOnes F s *ᵥ x) j) - x i) else
      puncture j₀ (offDiagOnes F s *ᵥ x) ⟨i, hi⟩ + x i) = ∑ m, x m := by
    split_ifs with hi
    · rw [hi, hsum_v, add_sub_cancel_right]
      simpa only [(hs2 hi).unit_spec] using Units.inv_mul_cancel_left (hs2 hi).unit (∑ m, x m)
    · simp [puncture, offDiagOnes_mulVec_apply x i]
  funext k
  dsimp only [offDiagOnesPunctureCoordInv]
  rw [hS]
  split_ifs with hk
  · rw [hk]
    have h2 : ∑ j : {j : Fin s // j ≠ j₀},
        ((∑ m, x m) - puncture j₀ (offDiagOnes F s *ᵥ x) j) =
        ∑ j : {j : Fin s // j ≠ j₀}, x j.val :=
      Finset.sum_congr rfl fun j _ => by simp [puncture, offDiagOnes_mulVec_apply x j.val]
    rw [h2, ← Finset.sum_subtype (Finset.univ.filter fun m : Fin s => m ≠ j₀)
      (p := fun m => m ≠ j₀) (fun _ => by simp)]
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
    rw [← Finset.filter_ne'] at hsplit
    exact (eq_sub_of_add_eq hsplit).symm
  · simp [puncture, offDiagOnes_mulVec_apply x k]

private theorem offDiagOnesPunctureCoordEquiv_right_inv {F : Type*} [CommRing F] {s : ℕ}
    {i j₀ : Fin s} (hs2 : i = j₀ → IsUnit ((s : F) - 2))
    (va : ({j : Fin s // j ≠ j₀} → F) × F) :
    (puncture j₀ (offDiagOnes F s *ᵥ offDiagOnesPunctureCoordInv hs2 va),
      offDiagOnesPunctureCoordInv hs2 va i) = va := by
  classical
  obtain ⟨v, a⟩ := va
  dsimp only [offDiagOnesPunctureCoordInv]
  set S : F :=
    if hi : i = j₀ then (↑(hs2 hi).unit⁻¹ : F) * ((∑ j, v j) - a) else v ⟨i, hi⟩ + a
  let y : Fin s → F := fun k =>
    if hk : k = j₀ then S - ∑ j : {j : Fin s // j ≠ j₀}, (S - v j) else S - v ⟨k, hk⟩
  have hsum_y : ∑ k, y k = S := by
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ j₀), ← Finset.filter_ne']
    have hy0 : y j₀ = S - ∑ j : {j : Fin s // j ≠ j₀}, (S - v j) := by simp [y]
    have hy_rest : Finset.sum (Finset.univ.filter fun k : Fin s => k ≠ j₀) y =
        ∑ j : {j : Fin s // j ≠ j₀}, (S - v j) := by
      rw [Finset.sum_subtype (Finset.univ.filter fun k : Fin s => k ≠ j₀)
        (p := fun k => k ≠ j₀) (fun _ => by simp)]
      exact Finset.sum_congr rfl fun j _ => by simp [j.property]
    rw [hy0, hy_rest, sub_add_cancel]
  have hmul : ∀ j : Fin s, (offDiagOnes F s *ᵥ y) j = S - y j := fun j => by
    rw [offDiagOnes_mulVec_apply, hsum_y]
  apply Prod.ext
  · funext ⟨j, hj⟩
    simp only [puncture, hmul j, y, hj, ↓reduceDIte, sub_sub_cancel]
  · dsimp only [y]
    split_ifs with hi
    · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_ne_sub_one j₀]
      have hmul_S : ((s : F) - 2) * S = (∑ j, v j) - a := by
        simp only [S, hi, ↓reduceDIte]
        simpa only [(hs2 hi).unit_spec] using
          Units.mul_inv_cancel_left (hs2 hi).unit ((∑ j, v j) - a)
      linear_combination -hmul_S
    · simp only [S, hi, ↓reduceDIte, add_sub_cancel_left]

private noncomputable def offDiagOnesPunctureCoordEquiv {F : Type*} [CommRing F] {s : ℕ}
    {i j₀ : Fin s} (hs2 : i = j₀ → IsUnit ((s : F) - 2)) :
    (Fin s → F) ≃ ({j : Fin s // j ≠ j₀} → F) × F where
  toFun x := (puncture j₀ (offDiagOnes F s *ᵥ x), x i)
  invFun := offDiagOnesPunctureCoordInv hs2
  left_inv := offDiagOnesPunctureCoordEquiv_left_inv hs2
  right_inv := offDiagOnesPunctureCoordEquiv_right_inv hs2

/-- Concrete `0`-error `Game.IndistinguishableWithin` coordinate secrecy for `offDiagOnes` over
any finite `CommRing`, requiring `IsUnit ((s n : F n) - 2)` only when `i n = j₀ n`
(`0 < s n` comes from `i : ∀ n, Fin (s n)`). -/
theorem indistinguishableWithin_oneAontCoordGame_offDiagOnes {Resource : Type*}
    (F : ℕ → Type*) [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] (s : ℕ → ℕ)
    (i j₀ : ∀ n, Fin (s n))
    (hs2 : ∀ n, i n = j₀ n → IsUnit ((s n : F n) - 2))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
      (oneAontRealGame (fun n => offDiagOnes (F n) (s n)) i j₀)
      (oneAontIdealGame F s j₀) Within (fun _ _ => 0) := by
  intro n _ dist _
  have heq : oneAontRealGame (fun n => offDiagOnes (F n) (s n)) i j₀ dist n =
      oneAontIdealGame F s j₀ dist n := by
    simp only [oneAontRealGame, oneAontIdealGame]
    relabel_uniform (offDiagOnesPunctureCoordEquiv (hs2 n))
  rw [heq, Game.advantage_self]

/-- Deterministic `recoverCoord`-based distinguisher comparing `recoverCoord M⁻¹ i j₀ v` against
the challenge field element `u`. -/
@[expose] noncomputable def recoverCoordDist {F : Type*} [CommRing F] [DecidableEq F] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) F) (i j₀ : Fin s)
    (vu : ({j : Fin s // j ≠ j₀} → F) × F) : PMF Bool :=
  PMF.pure (decide (recoverCoord M⁻¹ i j₀ vu.1 = vu.2))

private theorem oneAontIdealGame_recoverCoordDist {F : ℕ → Type*} [∀ n, CommRing (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] {s : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n)) (i j₀ : ∀ n, Fin (s n)) (n : ℕ) :
    (oneAontIdealGame F s j₀ (fun m => recoverCoordDist (M m) (i m) (j₀ m)) n) true =
      (Fintype.card (F n) : ℝ≥0∞)⁻¹ := by
  rw [oneAontIdealGame, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun v => ?_
  simpa only [PMF.bind_map, Function.comp_def, recoverCoordDist] using
    Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true
      (recoverCoord (M n)⁻¹ (i n) (j₀ n) v)

/-- Coordinate-recovery attack when `(M n)⁻¹ (i n) (j₀ n) = 0`: `recoverCoordDist` distinguishes
`oneAontRealGame` from `oneAontIdealGame` with advantage `1 - |F n|⁻¹`, refuting
`Game.IndistinguishableWithin` for any error `< 1 - |F n|⁻¹`. -/
theorem not_indistinguishableWithin_oneAontCoordGame_of_inv_zero {Resource : Type*}
    {F : ℕ → Type*} [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    {s : ℕ → ℕ} (M : ∀ n, Matrix (Fin (s n)) (Fin (s n)) (F n)) (i j₀ : ∀ n, Fin (s n))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ j₀ n} → F n) × F n → PMF Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hdet : IsUnit (M n).det) (hzero : (M n)⁻¹ (i n) (j₀ n) = 0)
    (hWithin : Within n r₀ fun m => recoverCoordDist (M m) (i m) (j₀ m))
    (hε : ε n r₀ < 1 - (Fintype.card (F n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (oneAontRealGame M i j₀) (oneAontIdealGame F s j₀) Within
      ε := by
  let dist : ∀ m, ({j : Fin (s m) // j ≠ j₀ m} → F m) × F m → PMF Bool :=
    fun m => recoverCoordDist (M m) (i m) (j₀ m)
  have hreal : oneAontRealGame M i j₀ dist n = PMF.pure true := by
    rw [oneAontRealGame]
    drop_uniform with x
    simp only [dist, recoverCoordDist,
      recoverCoord_puncture_eq (Matrix.nonsing_inv_mul (M n) hdet) hzero x, decide_true]
  refine Game.IndistinguishableWithin.not_of_lt n r₀ dist hWithin ?_
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    (Game.succProbability_eq_iff_apply_true_eq (c := (Fintype.card (F n) : ℝ≥0)⁻¹)).mpr (by
      simpa only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        ENNReal.coe_natCast] using oneAontIdealGame_recoverCoordDist M i j₀ n)]
  exact hε

/-- Concrete `recoverCoordDist` coordinate-recovery attack against `offDiagOnes` over any
`CommRing` whenever `(s n : F n) = 2` (so `(offDiagOnes (F n) (s n)) ^ 2 = 1`), giving advantage
`1 - |F n|⁻¹` on `i n = j₀ n`. -/
theorem not_indistinguishableWithin_oneAontCoordGame_offDiagOnes_of_eq_two {Resource : Type*}
    (F : ℕ → Type*) [∀ n, CommRing (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (s : ℕ → ℕ) (i : ∀ n, Fin (s n))
    (Within : ℕ → Resource →
      (∀ n, ({j : Fin (s n) // j ≠ i n} → F n) × F n → PMF Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource} (hs2 : (s n : F n) = 2)
    (hWithin : Within n r₀ fun m => recoverCoordDist (offDiagOnes (F m) (s m)) (i m) (i m))
    (hε : ε n r₀ < 1 - (Fintype.card (F n) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (oneAontRealGame (fun n => offDiagOnes (F n) (s n)) i i)
        (oneAontIdealGame F s i) Within ε := by
  have hsq : offDiagOnes (F n) (s n) * offDiagOnes (F n) (s n) = 1 := by
    ext a b
    simp only [offDiagOnes, Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply, mul_sub,
      mul_one, Matrix.one_apply, mul_ite, mul_zero]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hs2]
    split_ifs <;> ring
  have hdet : IsUnit (offDiagOnes (F n) (s n)).det := Matrix.isUnit_det_of_left_inverse hsq
  have hzero : (offDiagOnes (F n) (s n))⁻¹ (i n) (i n) = 0 := by
    rw [Matrix.inv_eq_right_inv hsq]
    simp only [offDiagOnes, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, sub_self]
  exact not_indistinguishableWithin_oneAontCoordGame_of_inv_zero
    (fun n => offDiagOnes (F n) (s n)) i i Within ε hdet hzero hWithin hε

end LinearOneAONT

end Cslib.Crypto.Primitives.AllOrNothing
