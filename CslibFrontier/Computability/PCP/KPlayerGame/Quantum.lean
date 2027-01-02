/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerGame.Bridges
public import CslibFrontier.Computability.PCP.TwoProverGame.CommutingValue
public import CslibFrontier.Foundations.Quantum.GHZ
public import CslibFrontier.Probability.IID
import CslibFrontier.Foundations.Quantum.Bipartite
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event

/-!
# Multipartite quantum and commuting-operator strategies for `k`-player games

Equips `Cslib.PCP.KPlayerGame` with finite-dimensional tensor-product quantum strategies
(`Cslib.PCP.KPlayerQuantumStrategy`) and C*-algebraic commuting-operator strategies
(`Cslib.PCP.KPlayerCommutingStrategy`), proving `value ≤ quantumValue ≤ commutingValue ≤ 1`,
exact `k = 2` compatibility with `TwoProverGame`, `k`-player anchoring
([Bavarian, Vidick, and Yuen, Prop. 10, eq. (8)][BavarianVidickYuen2015]), and GHZ
pseudo-telepathy ([Mermin][Mermin1990]). Parallel-repetition inequalities for `commutingValue` are
deferred until C*-algebra tensor products are available in Mathlib.

## Main definitions

* `Cslib.PCP.KPlayerGame.piKroneckerMatrix`, `Cslib.PCP.KPlayerGame.piKroneckerPOVM`:
  `P`-fold Kronecker products of matrices and POVMs.
* `Cslib.PCP.KPlayerQuantumStrategy`, `Cslib.PCP.KPlayerGame.quantumWinProb`,
  `Cslib.PCP.KPlayerGame.quantumValue`: multipartite quantum strategies and entangled value
  ([Bavarian, Vidick, and Yuen, Sec. 3.3][BavarianVidickYuen2015];
  [Buhrman, Fehr, and Schaffner, Def. 10][BuhrmanFehrSchaffner2014]).
* `Cslib.PCP.KPlayerCommutingStrategy`, `Cslib.PCP.KPlayerGame.commutingWinProb`,
  `Cslib.PCP.KPlayerGame.commutingValue`, `Cslib.PCP.KPlayerQuantumStrategy.toCommuting`:
  C*-algebraic commuting-operator strategies, commuting value, and tensor-to-commuting lift.
* `Cslib.PCP.KPlayerGame.ghzQuantumStrategy`: perfect three-qubit GHZ strategy for `ghzGame`.

## Main results

* `Cslib.PCP.KPlayerGame.value_le_quantumValue`,
  `Cslib.PCP.KPlayerGame.quantumValue_le_commutingValue`,
  `Cslib.PCP.KPlayerGame.pow_quantumValue_le_quantumValue_pow`,
  `Cslib.PCP.KPlayerGame.quantumValue_pow_antitone`: hierarchy and parallel-repetition bounds.
* `Cslib.PCP.KPlayerGame.quantumValue_anchored`, `Cslib.PCP.KPlayerGame.commutingValue_anchored`:
  exact `k`-player anchoring identities.
* `Cslib.PCP.KPlayerGame.quantumValue_ofTwoProverGame`,
  `Cslib.PCP.KPlayerGame.commutingValue_ofTwoProverGame`: exact `k = 2` value bridges.
* `Cslib.PCP.KPlayerGame.quantumValue_ghzGame`, `Cslib.PCP.KPlayerGame.commutingValue_ghzGame`,
  `Cslib.PCP.KPlayerGame.value_ghzGame_lt_quantumValue`: Mermin's GHZ separation (`3/4 < 1`).

## References

* [Bavarian, Vidick, and Yuen (2015)][BavarianVidickYuen2015]
* [Buhrman, Fehr, and Schaffner (2014)][BuhrmanFehrSchaffner2014]
* [Cleve, Høyer, Toner, and Watrous (2004)][CleveHoyerTonerWatrous2004]
* [Ji, Natarajan, Vidick, Wright, and Yuen (2020)][JNVWY2020]
* [Mermin (1990)][Mermin1990]
* Builds on `CslibFrontier.Computability.PCP.TwoProverGame.CommutingValue` and algebraic quantum
  infrastructure authored by Christian Reitwiessner, `CslibFrontier.Foundations.Quantum.GHZ`
  (hoisted from `TopologicalDepthLB.lean`) authored by Johannes Bausch and Samuel Schlesinger, and
  discrete probability modules in `CslibFrontier.Probability.PMF.*` authored by Josha Dekker,
  Devon Tuma, Kexing Ying, Karn Seth, Samuel Schlesinger, and Renfei Zhou.
-/

public section

namespace Cslib.PCP

open Matrix Quantum
open scoped BigOperators ENNReal Kronecker ComplexOrder MatrixOrder unitInterval

universe u v w

/-! ### `P`-fold Kronecker products of matrices and POVMs -/

namespace KPlayerGame

variable {P : Type*} [Fintype P] {ι : P → Type*}

/-- The **`P`-fold Kronecker product** of square complex matrices:
entry `(x, y)` is `∏ i : P, M i (x i) (y i)`. -/
noncomputable def piKroneckerMatrix (M : ∀ i : P, Matrix (ι i) (ι i) ℂ) :
    Matrix (∀ i : P, ι i) (∀ i : P, ι i) ℂ := fun x y => ∏ i : P, M i (x i) (y i)

/-- Entrywise formula for `piKroneckerMatrix`. -/
@[simp, scoped grind =]
theorem piKroneckerMatrix_apply (M : ∀ i : P, Matrix (ι i) (ι i) ℂ) (x y : ∀ i : P, ι i) :
    piKroneckerMatrix M x y = ∏ i : P, M i (x i) (y i) := by rw [piKroneckerMatrix]

/-- The `P`-fold Kronecker product of identity matrices is the identity matrix. -/
@[simp, scoped grind =]
theorem piKroneckerMatrix_one [∀ i, DecidableEq (ι i)] :
    piKroneckerMatrix (fun i : P => (1 : Matrix (ι i) (ι i) ℂ)) = 1 := by
  ext x y
  rw [piKroneckerMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The `P`-fold Kronecker product is multiplicative: `(⨂ M_i) * (⨂ N_i) = ⨂ (M_i * N_i)`. -/
theorem piKroneckerMatrix_mul [DecidableEq P] [∀ i, Fintype (ι i)]
    (M N : ∀ i : P, Matrix (ι i) (ι i) ℂ) :
    piKroneckerMatrix M * piKroneckerMatrix N = piKroneckerMatrix (fun i => M i * N i) := by
  ext x z
  simp only [Matrix.mul_apply, piKroneckerMatrix_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k => M i (x i) k * N i k (z i)).symm

/-- Conjugate transpose commutes with `piKroneckerMatrix`. -/
@[simp, scoped grind =]
theorem piKroneckerMatrix_conjTranspose (M : ∀ i : P, Matrix (ι i) (ι i) ℂ) :
    (piKroneckerMatrix M)ᴴ = piKroneckerMatrix (fun i => (M i)ᴴ) := by
  ext _ _
  simp [Matrix.conjTranspose_apply]

/-- The `P`-fold Kronecker product of positive semidefinite matrices is positive semidefinite. -/
theorem piKroneckerMatrix_posSemidef [∀ i, Finite (ι i)]
    {M : ∀ i : P, Matrix (ι i) (ι i) ℂ} (hM : ∀ i, (M i).PosSemidef) :
    (piKroneckerMatrix M).PosSemidef := by
  classical
  have (i : P) : Fintype (ι i) := Fintype.ofFinite (ι i)
  have hfact : piKroneckerMatrix M =
      (piKroneckerMatrix fun i => CFC.sqrt (M i))ᴴ * piKroneckerMatrix fun i => CFC.sqrt (M i) := by
    rw [piKroneckerMatrix_conjTranspose, piKroneckerMatrix_mul]
    refine congrArg piKroneckerMatrix (funext fun i => ?_)
    rw [← star_eq_conjTranspose, (CFC.sqrt_nonneg (M i)).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self (M i) (hM i).nonneg]
  exact hfact ▸ Matrix.posSemidef_conjTranspose_mul_self _

/-- Summing a `P`-fold Kronecker product over product outcomes distributes into each factor. -/
theorem sum_piKroneckerMatrix [DecidableEq P] {A : P → Type*} [∀ i, Fintype (A i)]
    (E : ∀ i : P, A i → Matrix (ι i) (ι i) ℂ) :
    ∑ a : ∀ i : P, A i, piKroneckerMatrix (fun i => E i (a i)) =
      piKroneckerMatrix (fun i => ∑ b : A i, E i b) := by
  ext x y
  simp only [Matrix.sum_apply, piKroneckerMatrix_apply]
  exact (Fintype.prod_sum fun i b => E i b (x i) (y i)).symm

/-- The **`P`-fold Kronecker product POVM** on `⨂_{i : P} ℂ^{ι i}`. -/
noncomputable def piKroneckerPOVM [DecidableEq P] {A : P → Type*} [∀ i, Fintype (A i)]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (M : ∀ i : P, POVM (A i) (ι i)) :
    POVM (∀ i : P, A i) (∀ i : P, ι i) where
  effect a := piKroneckerMatrix fun i => (M i).effect (a i)
  posSemidef a := piKroneckerMatrix_posSemidef fun i => (M i).posSemidef (a i)
  sum_effect := by
    rw [sum_piKroneckerMatrix]
    simp only [POVM.sum_effect, piKroneckerMatrix_one]

/-- Effects of `piKroneckerPOVM` are `P`-fold Kronecker products of local effects. -/
@[simp, scoped grind =]
theorem piKroneckerPOVM_effect [DecidableEq P] {A : P → Type*} [∀ i, Fintype (A i)]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (M : ∀ i : P, POVM (A i) (ι i))
    (a : ∀ i : P, A i) : (piKroneckerPOVM M).effect a =
      piKroneckerMatrix fun i => (M i).effect (a i) := by rw [piKroneckerPOVM]

/-- At `P = Fin 2`, `piKroneckerMatrix` agrees with Mathlib's binary Kronecker product `⊗ₖ`. -/
theorem piKroneckerMatrix_fin2 {ι : Fin 2 → Type*} (M : ∀ i : Fin 2, Matrix (ι i) (ι i) ℂ)
    (x y : ∀ i : Fin 2, ι i) : piKroneckerMatrix M x y = (M 0 ⊗ₖ M 1) (x 0, x 1) (y 0, y 1) := by
  rw [piKroneckerMatrix_apply, Fin.prod_univ_two, Matrix.kroneckerMap_apply]

end KPlayerGame

/-! ### Multipartite finite-dimensional quantum strategies -/

/-- A **multipartite quantum strategy** in the finite-dimensional tensor-product model
([Bavarian, Vidick, and Yuen, Section 3.3, p. 12][BavarianVidickYuen2015];
[Buhrman, Fehr, and Schaffner, Section 2.4, Definition 10][BuhrmanFehrSchaffner2014]). -/
structure KPlayerQuantumStrategy (P : Type u) (Q A ι : P → Type*) [Fintype P] [DecidableEq P]
    [∀ i, Fintype (A i)] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] where
  /-- The shared entangled unit state. -/
  state : EuclideanSpace ℂ (∀ i : P, ι i)
  /-- The shared state has unit norm. -/
  norm_state : ‖state‖ = 1
  /-- Player `i`'s local POVM on question `x : Q i`. -/
  measure : ∀ i : P, Q i → POVM (A i) (ι i)

namespace KPlayerQuantumStrategy

variable {P : Type u} {Q A ι ι' : P → Type*} [Fintype P] [DecidableEq P]
  [∀ i, Fintype (A i)] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

/-- Probability `⟨ψ | ⨂_i E_{i, q_i}^{a_i} | ψ⟩` of answer tuple `a` on question tuple `q`. -/
noncomputable def prob (S : KPlayerQuantumStrategy P Q A ι) (q : ∀ i : P, Q i)
    (a : ∀ i : P, A i) : ℝ :=
  (KPlayerGame.piKroneckerPOVM fun i => S.measure i (q i)).prob S.state a

/-- Unfolding equation for `KPlayerQuantumStrategy.prob`. -/
@[scoped grind =]
theorem prob_eq (S : KPlayerQuantumStrategy P Q A ι) (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    S.prob q a = (star S.state.ofLp ⬝ᵥ ((KPlayerGame.piKroneckerMatrix fun i =>
      (S.measure i (q i)).effect (a i)) *ᵥ S.state.ofLp)).re := by
  rw [prob, POVM.prob, KPlayerGame.piKroneckerPOVM_effect]

/-- Answer probabilities of a quantum strategy are nonnegative. -/
theorem prob_nonneg (S : KPlayerQuantumStrategy P Q A ι) (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    0 ≤ S.prob q a := POVM.prob_nonneg _ _ _

/-- Answer probabilities on any question tuple sum to `1`. -/
@[simp]
theorem sum_prob (S : KPlayerQuantumStrategy P Q A ι) (q : ∀ i : P, Q i) :
    ∑ a : ∀ i : P, A i, S.prob q a = 1 := by
  have h := (KPlayerGame.piKroneckerPOVM fun i => S.measure i (q i)).sum_prob S.state
  rwa [S.norm_state, one_pow] at h

/-- Joint answer distribution on question tuple `q`. -/
noncomputable def answers (S : KPlayerQuantumStrategy P Q A ι) (q : ∀ i : P, Q i) :
    PMF (∀ i : P, A i) :=
  (KPlayerGame.piKroneckerPOVM fun i => S.measure i (q i)).measure S.state S.norm_state

/-- Pointwise mass of `KPlayerQuantumStrategy.answers`. -/
@[simp, scoped grind =]
theorem answers_apply (S : KPlayerQuantumStrategy P Q A ι) (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    S.answers q a = ENNReal.ofReal (S.prob q a) := POVM.measure_apply _ _ _ _

/-- Embed a deterministic strategy `f` as a quantum strategy on one-dimensional local spaces. -/
noncomputable def ofDeterministic [∀ i, DecidableEq (A i)] (f : ∀ i : P, Q i → A i) :
    KPlayerQuantumStrategy P Q A (fun _ => Fin 1) where
  state := EuclideanSpace.single (fun _ => (0 : Fin 1)) 1
  norm_state := by simp
  measure i x := POVM.const (f i x)

/-- The quantum embedding of a deterministic strategy produces point-mass answers. -/
@[simp, scoped grind =]
theorem answers_ofDeterministic [∀ i, DecidableEq (A i)] (f : ∀ i : P, Q i → A i)
    (q : ∀ i : P, Q i) : (ofDeterministic f).answers q = PMF.pure (fun i => f i (q i)) := by
  ext a
  rw [answers_apply, prob_eq, PMF.pure_apply]
  suffices star (ofDeterministic f).state.ofLp ⬝ᵥ ((KPlayerGame.piKroneckerMatrix fun i =>
      ((ofDeterministic f).measure i (q i)).effect (a i)) *ᵥ (ofDeterministic f).state.ofLp) =
      if a = fun i => f i (q i) then 1 else 0 by
    rw [this]
    split_ifs <;> simp
  simp only [ofDeterministic, dotProduct, mulVec, Fintype.sum_unique,
    KPlayerGame.piKroneckerMatrix_apply, POVM.const, Pi.star_apply,
    show (default : P → Fin 1) = fun _ => 0 from funext fun _ => Subsingleton.elim _ _,
    show (EuclideanSpace.single (fun _ : P => (0 : Fin 1)) (1 : ℂ)).ofLp (fun _ => 0) = 1 by simp,
    star_one, one_mul, mul_one]
  rw [Finset.prod_congr rfl fun i _ => show
      ((if a i = f i (q i) then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) 0 0) =
      if a i = f i (q i) then (1 : ℂ) else 0 by split_ifs <;> simp]
  by_cases ha : a = fun i => f i (q i)
  · simp [ha]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    rw [ite_eq_right ha]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Relabel each player's local Hilbert-space basis along `e : ∀ i, ι i ≃ ι' i`. -/
noncomputable def reindex [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)]
    (S : KPlayerQuantumStrategy P Q A ι) (e : ∀ i : P, ι i ≃ ι' i) :
    KPlayerQuantumStrategy P Q A ι' where
  state := reindexVec (Equiv.piCongrRight e) S.state
  norm_state := ((reindexVec (Equiv.piCongrRight e)).norm_map S.state).trans S.norm_state
  measure i x := (S.measure i x).reindex (e i)

/-- Basis reindexing preserves the answer distribution. -/
@[simp, scoped grind =]
theorem answers_reindex [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)]
    (S : KPlayerQuantumStrategy P Q A ι) (e : ∀ i : P, ι i ≃ ι' i) (q : ∀ i : P, Q i) :
    (S.reindex e).answers q = S.answers q := by
  ext a
  rw [answers_apply, answers_apply, prob_eq, prob_eq]
  congr 2
  rw [← star_dotProduct_submatrix_mulVec (Equiv.piCongrRight e)
    (KPlayerGame.piKroneckerMatrix fun i => (S.measure i (q i)).effect (a i)) S.state.ofLp]
  rfl

/-- Tensor `n`-fold parallel repetition of a multipartite quantum strategy. -/
noncomputable def pow (S : KPlayerQuantumStrategy P Q A ι) (n : ℕ) :
    KPlayerQuantumStrategy P (fun i => Fin n → Q i) (fun i => Fin n → A i)
      (fun i => Fin n → ι i) where
  state := WithLp.toLp 2 fun x : (∀ i : P, Fin n → ι i) => ∏ r : Fin n, S.state.ofLp fun i => x i r
  norm_state := by
    rw [EuclideanSpace.norm_eq]
    have h1 : ∑ z : ∀ i : P, ι i, ‖S.state.ofLp z‖ ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) S.norm_state
      rwa [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        one_pow] at hn
    refine (congrArg Real.sqrt ?_).trans Real.sqrt_one
    simp_rw [norm_prod, ← Finset.prod_pow]
    rw [← (Equiv.piComm fun (i : P) (_ : Fin n) => ι i).symm.sum_comp]
    exact (Fintype.prod_sum fun (_ : Fin n) (z : ∀ i : P, ι i) => ‖S.state.ofLp z‖ ^ 2).symm.trans
      (by simp [h1])
  measure i x := KPlayerGame.piKroneckerPOVM fun r : Fin n => S.measure i (x r)

/-- Answer probabilities of `S.pow n` factor as the product across the `n` coordinates. -/
theorem prob_pow (S : KPlayerQuantumStrategy P Q A ι) (n : ℕ)
    (x : ∀ i : P, Fin n → Q i) (a : ∀ i : P, Fin n → A i) :
    (S.pow n).prob x a = ∏ r : Fin n, S.prob (fun i => x i r) (fun i => a i r) := by
  have hofReal : ((S.pow n).prob x a : ℂ) =
      ∏ r : Fin n, (S.prob (fun i => x i r) (fun i => a i r) : ℂ) := by
    simp_rw [prob, POVM.ofReal_prob, KPlayerGame.piKroneckerPOVM_effect]
    change (star (fun u : ∀ i : P, Fin n → ι i => ∏ r : Fin n, S.state.ofLp fun i => u i r) ⬝ᵥ
      ((KPlayerGame.piKroneckerMatrix fun i =>
        KPlayerGame.piKroneckerMatrix fun r => (S.measure i (x i r)).effect (a i r)) *ᵥ
        fun v => ∏ r : Fin n, S.state.ofLp fun i => v i r)) = _
    simp only [dotProduct, mulVec, Pi.star_apply, star_prod, KPlayerGame.piKroneckerMatrix_apply]
    let e := Equiv.piComm fun (i : P) (_ : Fin n) => ι i
    rw [← e.symm.sum_comp]
    have hinner (u : Fin n → ∀ i : P, ι i) :
        (∑ v : ∀ i : P, Fin n → ι i,
          (∏ i : P, ∏ r : Fin n, (S.measure i (x i r)).effect (a i r) (u r i) (v i r)) *
            ∏ r : Fin n, S.state.ofLp fun i => v i r) =
        ∏ r : Fin n, ∑ w : ∀ i : P, ι i,
          (∏ i : P, (S.measure i (x i r)).effect (a i r) (u r i) (w i)) * S.state.ofLp w := by
      rw [← e.symm.sum_comp]
      simp_rw [show ∀ (v : Fin n → ∀ i : P, ι i),
        (∏ i : P, ∏ r : Fin n, (S.measure i (x i r)).effect (a i r) (u r i) (e.symm v i r)) *
          (∏ r : Fin n, S.state.ofLp fun i => e.symm v i r) =
        ∏ r : Fin n, (∏ i : P, (S.measure i (x i r)).effect (a i r) (u r i) (v r i)) *
          S.state.ofLp (v r) from fun v => by
            rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
            rfl]
      exact (Fintype.prod_sum fun r w =>
        (∏ i : P, (S.measure i (x i r)).effect (a i r) (u r i) (w i)) * S.state.ofLp w).symm
    change ∑ u : Fin n → ∀ i : P, ι i, (∏ r : Fin n, star (S.state.ofLp (u r))) * _ = _
    simp_rw [hinner, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun r z => star (S.state.ofLp z) * ∑ w : ∀ i : P, ι i,
      (∏ i : P, (S.measure i (x i r)).effect (a i r) (z i) (w i)) * S.state.ofLp w).symm
  simpa [Complex.ofReal_re, ← Complex.ofReal_prod] using congrArg Complex.re hofReal

/-- Answer law of `S.pow n` is the independent product of `S.answers` across coordinates. -/
theorem answers_pow (S : KPlayerQuantumStrategy P Q A ι) (n : ℕ) (x : ∀ i : P, Fin n → Q i) :
    (S.pow n).answers x =
      (Probability.PMF.piFin fun r : Fin n => S.answers fun i => x i r).map fun a i r => a r i := by
  ext a
  rw [answers_apply, prob_pow, ENNReal.ofReal_prod_of_nonneg fun _ _ => S.prob_nonneg _ _,
    PMF.map_apply, tsum_eq_single (fun r i => a i r) fun _ hb => ite_eq_right fun h => hb
      (funext fun r => funext fun i => congrFun (congrFun h i) r).symm,
    ite_eq_left rfl, Probability.PMF.piFin_apply]
  simp only [answers_apply]

end KPlayerQuantumStrategy

/-! ### Multipartite commuting-operator strategies -/

/-- A **multipartite commuting-operator strategy** in an ordered `*`-algebra `𝒜`. -/
@[ext]
structure KPlayerCommutingStrategy (P : Type u) (Q A : P → Type*) (𝒜 : Type*)
    [∀ i, Fintype (A i)] [Ring 𝒜] [PartialOrder 𝒜] [Algebra ℂ 𝒜] where
  /-- The shared algebraic state. -/
  state : AlgState 𝒜
  /-- Player `i`'s measurement on question `x : Q i`. -/
  measure : ∀ i : P, Q i → Measurement (A i) 𝒜
  /-- Effects of distinct players pairwise commute. -/
  commute : ∀ {i j : P}, i ≠ j → ∀ (x : Q i) (y : Q j) (a : A i) (b : A j),
    Commute ((measure i x).effect a) ((measure j y).effect b)

namespace KPlayerCommutingStrategy

variable {P : Type u} {Q A : P → Type*} {𝒜 : Type*} [∀ i, Fintype (A i)]

section Ring

variable [Ring 𝒜] [PartialOrder 𝒜] [Algebra ℂ 𝒜]

/-- Pairwise commutation of local effects on any player subset `s`. -/
theorem pairwise_commute (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (a : ∀ i : P, A i) (s : Finset P) :
    (s : Set P).Pairwise (Function.onFun Commute fun i : P => (S.measure i (q i)).effect (a i)) :=
  fun _ _ _ _ hij => S.commute hij _ _ _ _

/-- Pairwise commutation for a `dite`-gated family of effects on `s : Finset P`. -/
theorem pairwise_ite [DecidableEq P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (s : Finset P) (b : ∀ i : s, A i.val) :
    (s : Set P).Pairwise (Function.onFun Commute fun i : P =>
      if h : i ∈ s then (S.measure i (q i)).effect (b ⟨i, h⟩) else 1) := by
  intro i hi j hj hij
  rw [Finset.mem_coe] at hi hj
  simp only [Function.onFun, hi, hj, ↓reduceDIte]
  exact S.commute hij _ _ _ _

/-- Joint product effect `∏_{i : P} E_{i, q_i}^{a_i}` of a commuting-operator strategy. -/
noncomputable def jointEffect [Fintype P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (a : ∀ i : P, A i) : 𝒜 :=
  Finset.univ.noncommProd (fun i : P => (S.measure i (q i)).effect (a i))
    (S.pairwise_commute q a Finset.univ)

/-- Unfolding equation for `KPlayerCommutingStrategy.jointEffect`. -/
@[scoped grind =]
theorem jointEffect_eq [Fintype P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    S.jointEffect q a = Finset.univ.noncommProd (fun i : P => (S.measure i (q i)).effect (a i))
      (S.pairwise_commute q a Finset.univ) := by rw [jointEffect]

/-- Summing a commuting family of measurements over all outcomes of a subset `s` yields `1`. -/
private theorem sum_subsetEffect_eq_one [DecidableEq P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (s : Finset P) :
    ∑ b : ∀ i : s, A i.val, s.noncommProd
      (fun i : P => if h : i ∈ s then (S.measure i (q i)).effect (b ⟨i, h⟩) else 1)
      (S.pairwise_ite q s b) = 1 := by
  induction s using Finset.induction_on with
  | empty => exact (Fintype.sum_unique _).trans (Finset.noncommProd_empty _ _)
  | @insert i₀ s hi₀ ih =>
    let e : (∀ j : (insert i₀ s : Finset P), A j.val) ≃ A i₀ × (∀ j : s, A j.val) :=
      ⟨fun b => (b ⟨i₀, Finset.mem_insert_self _ _⟩,
         fun j => b ⟨j.val, Finset.mem_insert_of_mem j.property⟩),
       fun p j => if h : j.val = i₀ then cast (congrArg A h.symm) p.1
         else p.2 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩,
       fun _ => funext fun ⟨j, _⟩ => by rcases eq_or_ne j i₀ with rfl | h <;> [simp; simp [h]],
       fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨_, hj⟩ => by
         simp [show _ ≠ i₀ from fun h => hi₀ (h ▸ hj)])⟩
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hterm (a₀ : A i₀) (b' : ∀ j : s, A j.val) :
        (insert i₀ s).noncommProd (fun i => if h : i ∈ insert i₀ s then
          (S.measure i (q i)).effect (e.symm (a₀, b') ⟨i, h⟩) else 1)
          (S.pairwise_ite q (insert i₀ s) (e.symm (a₀, b'))) =
        (S.measure i₀ (q i₀)).effect a₀ * s.noncommProd
          (fun i => if h : i ∈ s then (S.measure i (q i)).effect (b' ⟨i, h⟩) else 1)
          (S.pairwise_ite q s b') := by
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi₀]
      simp only [Finset.mem_insert_self, ↓reduceDIte, e, Equiv.coe_fn_symm_mk, cast_eq]
      exact congrArg _ <| Finset.noncommProd_congr rfl (fun _ hj => by
        simp [Finset.mem_insert_of_mem hj, hj, show _ ≠ i₀ from fun h => hi₀ (h ▸ hj)]) _
    simp_rw [hterm, ← Finset.mul_sum, ih, mul_one, (S.measure i₀ (q i₀)).sum_effect]

/-- Marginalizing `jointEffect` over all players outside `T` leaves the `T`-product effect. -/
theorem sum_jointEffect_eq_subsetEffect [Fintype P] [DecidableEq P]
    (S : KPlayerCommutingStrategy P Q A 𝒜)
    (T : Finset P) (q : ∀ i : P, Q i) (aT : ∀ i : T, A i.val) :
    ∑ b : ∀ i : (Tᶜ : Finset P), A i.val, S.jointEffect q (fun i => if h : i ∈ T then aT ⟨i, h⟩
        else b ⟨i, Finset.mem_compl.mpr h⟩) =
      T.noncommProd (fun i => if h : i ∈ T then (S.measure i (q i)).effect (aT ⟨i, h⟩) else 1)
        (S.pairwise_ite q T aT) := by
  have hterm (b : ∀ i : (Tᶜ : Finset P), A i.val) :
      S.jointEffect q (fun i => if h : i ∈ T then aT ⟨i, h⟩ else b ⟨i, Finset.mem_compl.mpr h⟩) =
      T.noncommProd (fun i => if h : i ∈ T then (S.measure i (q i)).effect (aT ⟨i, h⟩) else 1)
        (S.pairwise_ite q T aT) *
      Tᶜ.noncommProd (fun i => if h : i ∈ Tᶜ then (S.measure i (q i)).effect (b ⟨i, h⟩) else 1)
        (S.pairwise_ite q Tᶜ b) := by
    have h1 : Finset.univ.noncommProd (fun i => (S.measure i (q i)).effect
        (if h : i ∈ T then aT ⟨i, h⟩ else b ⟨i, Finset.mem_compl.mpr h⟩))
        (S.pairwise_commute q _ Finset.univ) =
        (T ∪ Tᶜ).noncommProd (fun i => (S.measure i (q i)).effect
          (if h : i ∈ T then aT ⟨i, h⟩ else b ⟨i, Finset.mem_compl.mpr h⟩))
          (S.pairwise_commute q _ (T ∪ Tᶜ)) :=
      Finset.noncommProd_congr (Finset.union_compl T).symm (fun _ _ => rfl) _
    rw [jointEffect_eq, h1, Finset.noncommProd_union_of_disjoint
      (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp h2) h1)]
    exact congrArg₂ (· * ·)
      (Finset.noncommProd_congr rfl (fun _ hi => by simp [hi]) _)
      (Finset.noncommProd_congr rfl (fun _ hi => by simp [hi, Finset.mem_compl.mp hi]) _)
  simp_rw [hterm, ← Finset.mul_sum, S.sum_subsetEffect_eq_one q Tᶜ, mul_one]

/-- Probability `Re φ(∏_i E_{i, q_i}^{a_i})` of answer tuple `a` on question tuple `q`. -/
noncomputable def prob [Fintype P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (a : ∀ i : P, A i) : ℝ := (S.state (S.jointEffect q a)).re

/-- Unfolding equation for `KPlayerCommutingStrategy.prob`. -/
@[scoped grind =]
theorem prob_eq [Fintype P] (S : KPlayerCommutingStrategy P Q A 𝒜) (q : ∀ i : P, Q i)
    (a : ∀ i : P, A i) : S.prob q a = (S.state (S.jointEffect q a)).re := by rw [prob]

/-- Summing `prob` over all answer tuples yields `1`. -/
@[simp]
theorem sum_prob [Fintype P] [DecidableEq P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) : ∑ a : ∀ i : P, A i, S.prob q a = 1 := by
  have hsum : ∑ a : ∀ i : P, A i, S.jointEffect q a = 1 := by
    let e : (∀ i : ((∅ : Finset P)ᶜ : Finset P), A i.val) ≃ ∀ i : P, A i :=
      ⟨fun b i => b ⟨i, by simp⟩, fun a i => a i.val, fun _ => rfl, fun _ => rfl⟩
    have h0 := S.sum_jointEffect_eq_subsetEffect ∅ q fun i => nomatch i.property
    rw [Finset.noncommProd_empty] at h0
    simp only [Finset.notMem_empty, ↓reduceDIte] at h0
    rwa [← e.sum_comp]
  simp only [prob, ← Complex.re_sum, ← map_sum, hsum, AlgState.map_one, Complex.one_re]

end Ring

section CFC

variable [Ring 𝒜] [StarRing 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [Algebra ℂ 𝒜]
  [TopologicalSpace 𝒜] [ContinuousFunctionalCalculus ℝ 𝒜 IsSelfAdjoint]

/-- Every joint effect of a commuting-operator strategy is nonnegative. -/
theorem jointEffect_nonneg [Fintype P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (a : ∀ i : P, A i) : 0 ≤ S.jointEffect q a := by
  classical
  have hsub (s : Finset P) : 0 ≤ s.noncommProd (fun i : P => (S.measure i (q i)).effect (a i))
      (S.pairwise_commute q a s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      exact zero_le_one
    | @insert i₀ s hi₀ ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi₀]
      exact Commute.mul_nonneg ((S.measure i₀ (q i₀)).nonneg (a i₀)) ih <|
        Finset.noncommProd_commute _ _ _ _ fun j hj =>
          S.commute (show i₀ ≠ j from fun h => hi₀ (h ▸ hj)) _ _ _ _
  exact hsub Finset.univ

/-- Answer probabilities of a commuting-operator strategy are nonnegative. -/
theorem prob_nonneg [Fintype P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    0 ≤ S.prob q a := S.state.re_apply_nonneg (S.jointEffect_nonneg q a)

/-- Joint answer distribution of a commuting-operator strategy on question tuple `q`. -/
noncomputable def answers [Fintype P] [DecidableEq P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) : PMF (∀ i : P, A i) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (S.prob q a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => S.prob_nonneg q a, S.sum_prob q,
      ENNReal.ofReal_one]

/-- Pointwise mass of `KPlayerCommutingStrategy.answers`. -/
@[simp, scoped grind =]
theorem answers_apply [Fintype P] [DecidableEq P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (q : ∀ i : P, Q i) (a : ∀ i : P, A i) :
    S.answers q a = ENNReal.ofReal (S.prob q a) := PMF.ofFintype_apply _ _

/-- **No-signaling marginal invariance for commuting-operator strategies**. -/
theorem answers_map_subset [Fintype P] [DecidableEq P] (S : KPlayerCommutingStrategy P Q A 𝒜)
    (T : Set P) {q₁ q₂ : ∀ i : P, Q i} (hq : ∀ i ∈ T, q₁ i = q₂ i) :
    (S.answers q₁).map (fun a (i : T) => a i.val) =
      (S.answers q₂).map (fun a (i : T) => a i.val) := by
  classical
  let Tf : Finset P := T.toFinset
  let split : (∀ i : P, A i) ≃ (∀ i : Tf, A i.val) × (∀ i : (Tfᶜ : Finset P), A i.val) :=
    ⟨fun a => (fun i => a i.val, fun i => a i.val),
     fun p i => if h : i ∈ Tf then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩,
     fun _ => funext fun i => by by_cases h : i ∈ Tf <;> simp [h],
     fun ⟨_, _⟩ => Prod.ext (funext fun ⟨_, hi⟩ => by simp [hi])
       (funext fun ⟨_, hi⟩ => by simp [Finset.mem_compl.mp hi])⟩
  have hmarg (q : ∀ i : P, Q i) (aT : ∀ i : T, A i.val) :
      ((S.answers q).map (fun a (i : T) => a i.val)) aT = ENNReal.ofReal (S.state (Tf.noncommProd
        (fun i => if h : i ∈ Tf then (S.measure i (q i)).effect (aT ⟨i, Set.mem_toFinset.mp h⟩)
          else 1)
        (S.pairwise_ite q Tf fun i => aT ⟨i.val, Set.mem_toFinset.mp i.property⟩))).re := by
    let aTf : ∀ i : Tf, A i.val := fun i => aT ⟨i.val, Set.mem_toFinset.mp i.property⟩
    rw [PMF.map_apply, tsum_fintype, ← split.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [show ∀ (p1 : ∀ i : Tf, A i.val) (p2 : ∀ i : (Tfᶜ : Finset P), A i.val),
        (aT = fun i : T => split.symm (p1, p2) i.val) ↔ p1 = aTf from fun _ _ =>
      ⟨fun h => funext fun ⟨i, hi⟩ => by
          simpa [split, hi, aTf] using (congrFun h ⟨i, Set.mem_toFinset.mp hi⟩).symm,
        fun h => by
          subst h
          exact funext fun ⟨i, hi⟩ => by
            simp [split, show i ∈ Tf from Set.mem_toFinset.mpr hi, aTf]⟩]
    rw [Finset.sum_eq_single aTf (fun _ _ hp1 => by simp [hp1]) (by simp)]
    simp only [↓reduceIte, answers_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => S.prob_nonneg _ _]
    simp only [prob, ← Complex.re_sum, ← map_sum]
    exact congrArg (fun x => ENNReal.ofReal (S.state x).re)
      (S.sum_jointEffect_eq_subsetEffect Tf q aTf)
  ext aT
  rw [hmarg q₁ aT, hmarg q₂ aT]
  exact congrArg (fun x => ENNReal.ofReal (S.state x).re) <| Finset.noncommProd_congr rfl
    (fun i hi => by simp only [hi, ↓reduceDIte, hq i (Set.mem_toFinset.mp hi)]) _

end CFC

end KPlayerCommutingStrategy

/-! ### Tensor-to-commuting lift -/

namespace KPlayerQuantumStrategy

variable {P : Type u} {Q A ι : P → Type*} [Fintype P] [DecidableEq P]
  [∀ i, Fintype (A i)] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

/-- Lift a single player's matrix `E` onto the `i`-th tensor factor of `⨂_j ℂ^{ι j}`. -/
private noncomputable def liftMatrix (i : P) (E : Matrix (ι i) (ι i) ℂ) :
    Matrix (∀ j : P, ι j) (∀ j : P, ι j) ℂ :=
  KPlayerGame.piKroneckerMatrix (Function.update (fun j : P => (1 : Matrix (ι j) (ι j) ℂ)) i E)

/-- Lifted matrices on distinct players commute. -/
private theorem commute_liftMatrix {i j : P} (hij : i ≠ j)
    (E : Matrix (ι i) (ι i) ℂ) (F : Matrix (ι j) (ι j) ℂ) :
    Commute (liftMatrix i E) (liftMatrix j F) := by
  change liftMatrix i E * liftMatrix j F = liftMatrix j F * liftMatrix i E
  simp only [liftMatrix, KPlayerGame.piKroneckerMatrix_mul]
  refine congrArg KPlayerGame.piKroneckerMatrix (funext fun k => ?_)
  rcases eq_or_ne k i with rfl | hki
  · simp [hij]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hij.symm]
    · simp [hki, hkj]

/-- Lift a single player's POVM onto the `i`-th tensor factor, reindexed along `e`. -/
private noncomputable def liftMeasurementEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : (∀ j : P, ι j) ≃ κ) (i : P) (M : POVM (A i) (ι i)) :
    Measurement (A i) (Matrix κ κ ℂ) where
  effect a := (liftMatrix i (M.effect a)).submatrix e.symm e.symm
  nonneg a := Matrix.nonneg_iff_posSemidef.mpr <|
    (KPlayerGame.piKroneckerMatrix_posSemidef fun j => by
      rcases eq_or_ne j i with rfl | h
      · simpa using M.posSemidef a
      · simp [h, Matrix.PosSemidef.one]).submatrix _
  sum_effect := by
    have hsum : ∑ a : A i, liftMatrix i (M.effect a) = 1 := by
      ext x y
      simp only [Matrix.sum_apply, liftMatrix, KPlayerGame.piKroneckerMatrix_apply]
      simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
        show ∀ a : A i, ∏ j ∈ Finset.univ.erase i,
          Function.update (fun k => (1 : Matrix (ι k) (ι k) ℂ)) i (M.effect a) j (x j) (y j) =
          ∏ j ∈ Finset.univ.erase i, (1 : Matrix (ι j) (ι j) ℂ) (x j) (y j) from fun _ =>
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1],
        ← Finset.sum_mul, ← Matrix.sum_apply, M.sum_effect]
      rw [← KPlayerGame.piKroneckerMatrix_one (P := P) (ι := ι),
        KPlayerGame.piKroneckerMatrix_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h := congrArg (Matrix.reindexAlgEquiv ℂ ℂ e) hsum
    rwa [map_sum, map_one] at h

/-- Embed a quantum strategy into the commuting-operator model on `Matrix κ κ ℂ` via `e`. -/
private noncomputable def toCommutingEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : KPlayerQuantumStrategy P Q A ι) (e : (∀ i : P, ι i) ≃ κ) :
    KPlayerCommutingStrategy P Q A (Matrix κ κ ℂ) where
  state := AlgState.vector (reindexVec e S.state) <|
    ((reindexVec e).norm_map S.state).trans S.norm_state
  measure i x := liftMeasurementEquiv e i (S.measure i x)
  commute hij _ _ _ _ := by
    change ((liftMatrix _ _).submatrix e.symm e.symm) * ((liftMatrix _ _).submatrix e.symm e.symm) =
      ((liftMatrix _ _).submatrix e.symm e.symm) * ((liftMatrix _ _).submatrix e.symm e.symm)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact congrArg (fun M => M.submatrix e.symm e.symm) (commute_liftMatrix hij _ _)

/-- `toCommutingEquiv` preserves answer distributions identically. -/
private theorem answers_toCommutingEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : KPlayerQuantumStrategy P Q A ι) (e : (∀ i : P, ι i) ≃ κ) (q : ∀ i : P, Q i) :
    (S.toCommutingEquiv e).answers q = S.answers q := by
  have hprod (s : Finset P) (a : ∀ i : P, A i) :
      s.noncommProd (fun i : P => ((S.toCommutingEquiv e).measure i (q i)).effect (a i))
        ((S.toCommutingEquiv e).pairwise_commute q a s) =
      (KPlayerGame.piKroneckerMatrix
        (fun j : P => if j ∈ s then (S.measure j (q j)).effect (a j) else 1)).submatrix
        e.symm e.symm := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      simp [Matrix.submatrix_one_equiv]
    | @insert i₀ s hi₀ ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi₀, ih]
      change ((liftMatrix i₀ _).submatrix e.symm e.symm) * _ = _
      rw [Matrix.submatrix_mul_equiv, liftMatrix, KPlayerGame.piKroneckerMatrix_mul]
      refine congrArg (fun M => M.submatrix e.symm e.symm)
        (congrArg KPlayerGame.piKroneckerMatrix (funext fun j => ?_))
      rcases eq_or_ne j i₀ with rfl | hji
      · simp [hi₀]
      · by_cases hjs : j ∈ s <;> simp [hji, hjs]
  ext a
  rw [KPlayerCommutingStrategy.answers_apply, answers_apply, KPlayerCommutingStrategy.prob_eq,
    prob_eq]
  congr 2
  rw [KPlayerCommutingStrategy.jointEffect_eq, hprod Finset.univ a]
  simp only [Finset.mem_univ, ↓reduceIte, toCommutingEquiv, AlgState.vector_apply]
  exact star_dotProduct_submatrix_mulVec e _ S.state.ofLp

/-- Embed a finite-dimensional quantum strategy into `Matrix (∀ i, ι i) (∀ i, ι i) ℂ`. -/
noncomputable def toCommuting (S : KPlayerQuantumStrategy P Q A ι) :
    KPlayerCommutingStrategy P Q A (Matrix (∀ i : P, ι i) (∀ i : P, ι i) ℂ) :=
  S.toCommutingEquiv (Equiv.refl _)

/-- The tensor-product strategy and its commuting-operator lift have identical answer laws. -/
@[simp, scoped grind =]
theorem answers_toCommuting (S : KPlayerQuantumStrategy P Q A ι) (q : ∀ i : P, Q i) :
    S.toCommuting.answers q = S.answers q := S.answers_toCommutingEquiv (Equiv.refl _) q

end KPlayerQuantumStrategy

/-! ### Shared parallel-repetition lemmas for general answer kernels -/

namespace KPlayerGame

variable {P : Type u} {Q : P → Type v} {A : P → Type w} (G : KPlayerGame P Q A)

/-- Product answer-kernel winning probability on `G.pow n` equals `(G.answersWinProb ans) ^ n`. -/
theorem answersWinProb_pow [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Q i) → PMF (∀ i : P, A i)) :
    (G.pow n).answersWinProb
      (fun x => (Probability.PMF.piFin fun r : Fin n => ans fun i => x i r).map
        fun a i r => a r i) =
      (G.answersWinProb ans) ^ n := by
  let joint := G.questions.bind fun q => (ans q).map (q, ·)
  have hpi : Probability.PMF.piFin (fun _ : Fin n => joint) =
      (Probability.PMF.piFin fun _ : Fin n => G.questions).bind fun q =>
        (Probability.PMF.piFin fun r : Fin n => ans (q r)).map fun a r => (q r, a r) := by
    simp_rw [← Probability.PMF.piFin_map]
    exact (Probability.PMF.piFin_bind (fun _ : Fin n => G.questions)
      (fun _ q => (ans q).map (q, ·))).symm
  have hlaw : ((G.pow n).questions.bind fun x =>
      ((Probability.PMF.piFin fun r : Fin n => ans fun i => x i r).map fun a i r => a r i).map
        (x, ·)) = (Probability.PMF.piFin fun _ : Fin n => joint).map
        (fun qa => (fun i r => (qa r).1 i, fun i r => (qa r).2 i)) := by
    simp only [hpi, pow_questions, ← Probability.PMF.piFin_eq_pi, pmf_norm]
  rw [answersWinProb_eq, answersWinProb_eq, hlaw, PMF.toOuterMeasure_map_apply,
    Probability.PMF.piFin_const]
  have h := Cslib.Probability.PMF.toOuterMeasure_iid_forall joint
    {qa : (∀ i : P, Q i) × (∀ i : P, A i) | G.accepts qa.1 qa.2} n
  rw [← ENNReal.toReal_pow, ← h]
  exact congrArg (fun S => ((Probability.PMF.iid joint n).toOuterMeasure S).toReal)
    (Set.ext fun _ => by simp only [Set.mem_preimage, Set.mem_ofPred_eq, pow_accepts])

/-- Dropping the head coordinate `0` of an answer kernel on `G.pow (n + 1)`. -/
theorem answersWinProb_pow_succ_le_of_forall [Finite P] [∀ i, Finite (Q i)] (n : ℕ)
    (ans : (∀ i : P, Fin (n + 1) → Q i) → PMF (∀ i : P, Fin (n + 1) → A i)) {c : ℝ}
    (h : ∀ q0 : ∀ i : P, Q i, (G.pow n).answersWinProb
      (fun x => (ans fun i => Fin.cons (q0 i) (x i)).map fun a i => Fin.tail (a i)) ≤ c) :
    (G.pow (n + 1)).answersWinProb ans ≤ c := by
  have hc : 0 ≤ c :=
    ((G.pow n).answersWinProb_nonneg _).trans (h G.questions.support_nonempty.choose)
  have hpi : Probability.PMF.pi (fun _ : Fin (n + 1) => G.questions) =
      G.questions.bind fun q0 =>
        (Probability.PMF.pi fun _ : Fin n => G.questions).map (Fin.cons q0) := by
    rw [← Probability.PMF.piFin_eq_pi, ← Probability.PMF.piFin_eq_pi]
    rfl
  rw [answersWinProb_eq]
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  rw [pow_questions, hpi]
  simp only [pmf_norm, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le G.questions fun q0 => ?_
  have hcons (qt : Fin n → ∀ i : P, Q i) :
      (fun (i : P) (r : Fin (n + 1)) => (Fin.cons q0 qt : Fin (n + 1) → ∀ j : P, Q j) r i) =
      fun i => Fin.cons (q0 i) (fun r => qt r i) :=
    funext fun _ => funext fun r => Fin.cases rfl (fun _ => rfl) r
  have hmap :
      ((G.pow n).questions.bind fun x =>
        ((ans fun i => Fin.cons (q0 i) (x i)).map fun a i => Fin.tail (a i)).map (x, ·)) =
      ((Probability.PMF.pi fun _ : Fin n => G.questions).bind fun qt =>
        (ans fun i => Fin.cons (q0 i) fun r => qt r i).map fun a =>
          (fun i => Fin.cons (q0 i) fun r => qt r i, a)).map
        fun qa : (∀ i : P, Fin (n + 1) → Q i) × (∀ i : P, Fin (n + 1) → A i) =>
          (fun i => Fin.tail (qa.1 i), fun i => Fin.tail (qa.2 i)) := by
    simp only [pow_questions, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg PMF.pure (Prod.ext (funext fun _ => rfl) rfl)))
  simp_rw [hcons]
  rw [← PMF.toOuterMeasure_bind_apply]
  refine (le_trans (b := ((G.pow n).questions.bind fun x =>
      ((ans fun i => Fin.cons (q0 i) (x i)).map fun a i => Fin.tail (a i)).map
        (x, ·)).toOuterMeasure {qa | (G.pow n).accepts qa.1 qa.2}) ?_ <|
    (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hc).mpr
      (by simpa [answersWinProb_eq] using h q0))
  rw [hmap, PMF.toOuterMeasure_map_apply]
  exact MeasureTheory.measure_mono fun ⟨_, _⟩ hx => (G.pow_accepts n _ _).mpr fun r =>
    (G.pow_accepts (n + 1) _ _).mp hx r.succ

/-- Affine reduction for `k`-player anchored game values. -/
private theorem anchored_value_eq (α : I) (k : ℕ) {vG vH : ℝ} (hvG : 0 ≤ vG)
    (hupper : 0 ≤ (1 - (α : ℝ)) ^ k → 0 ≤ 1 - (1 - (α : ℝ)) ^ k * (1 - vG) →
      vH ≤ 1 - (1 - (α : ℝ)) ^ k * (1 - vG))
    (hlower0 : 0 ≤ (1 - (α : ℝ)) ^ k → 1 - (1 - (α : ℝ)) ^ k ≤ vH)
    (hG : ∀ b : ℝ, 0 ≤ b → (∀ t : ℝ, 1 - (1 - (α : ℝ)) ^ k * (1 - t) ≤ vH → t ≤ b) → vG ≤ b) :
    vH = 1 - (1 - (α : ℝ)) ^ k * (1 - vG) := by
  have hc : 0 ≤ (1 - (α : ℝ)) ^ k := pow_nonneg (sub_nonneg.mpr α.property.2) _
  have hc1 : (1 - (α : ℝ)) ^ k ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr α.property.2) (by linarith [α.property.1])
  refine le_antisymm (hupper hc (by nlinarith)) ?_
  rcases hc.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hlower0 hc
  · have hb : 0 ≤ 1 - (1 - vH) / (1 - (α : ℝ)) ^ k :=
      sub_nonneg.mpr <| (div_le_one hpos).mpr (by linarith [hlower0 hc])
    have hv : vG ≤ 1 - (1 - vH) / (1 - (α : ℝ)) ^ k := hG _ hb fun t ht => by
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hpos]
      linarith
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hv 1) hc
    rw [sub_sub_cancel, mul_div_cancel₀ _ hpos.ne'] at hmul
    linarith

/-! ### Game-level quantum value -/

section QuantumValue

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (A i)]

/-- Winning probability of a multipartite quantum strategy `S` in `G`. -/
noncomputable def quantumWinProb {ι : P → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (S : KPlayerQuantumStrategy P Q A ι) : ℝ := G.answersWinProb S.answers

/-- Unfolding equation for `KPlayerGame.quantumWinProb`. -/
@[scoped grind =]
theorem quantumWinProb_eq {ι : P → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (S : KPlayerQuantumStrategy P Q A ι) :
    G.quantumWinProb S = G.answersWinProb S.answers := by rw [quantumWinProb]

/-- Quantum winning probability is nonnegative. -/
theorem quantumWinProb_nonneg {ι : P → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (S : KPlayerQuantumStrategy P Q A ι) : 0 ≤ G.quantumWinProb S := G.answersWinProb_nonneg _

/-- Quantum winning probability is at most `1`. -/
theorem quantumWinProb_le_one {ι : P → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (S : KPlayerQuantumStrategy P Q A ι) : G.quantumWinProb S ≤ 1 := G.answersWinProb_le_one _

/-- Embedding a deterministic strategy preserves winning probability. -/
@[simp, scoped grind =]
theorem quantumWinProb_ofDeterministic [∀ i, DecidableEq (A i)] (f : ∀ i : P, Q i → A i) :
    G.quantumWinProb (KPlayerQuantumStrategy.ofDeterministic f) = G.winProb f := by
  rw [quantumWinProb_eq, show (KPlayerQuantumStrategy.ofDeterministic f).answers = _ from
    funext (KPlayerQuantumStrategy.answers_ofDeterministic f), G.answersWinProb_pure]

/-- Basis reindexing preserves quantum winning probability. -/
@[simp, scoped grind =]
theorem quantumWinProb_reindex {ι ι' : P → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)]
    (S : KPlayerQuantumStrategy P Q A ι) (e : ∀ i : P, ι i ≃ ι' i) :
    G.quantumWinProb (S.reindex e) = G.quantumWinProb S := by
  rw [quantumWinProb_eq, quantumWinProb_eq]
  exact congrArg G.answersWinProb (funext (S.answers_reindex e))

/-- The **entangled (quantum) value** `ω*(G)` ([Bavarian et al., Sec. 3.3][BavarianVidickYuen2015];
[Buhrman et al., Def. 10][BuhrmanFehrSchaffner2014]). -/
noncomputable def quantumValue : ℝ :=
  ⨆ (d : P → ℕ) (S : KPlayerQuantumStrategy P Q A (fun i => Fin (d i))), G.quantumWinProb S

/-- Unfolding equation for `KPlayerGame.quantumValue`. -/
@[scoped grind =]
theorem quantumValue_eq : G.quantumValue =
    ⨆ (d : P → ℕ) (S : KPlayerQuantumStrategy P Q A (fun i => Fin (d i))), G.quantumWinProb S := by
  rw [quantumValue]

/-- Every finite-dimensional quantum strategy wins with probability at most `G.quantumValue`. -/
theorem quantumWinProb_le_quantumValue {ι : P → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : KPlayerQuantumStrategy P Q A ι) :
    G.quantumWinProb S ≤ G.quantumValue := by
  rw [← G.quantumWinProb_reindex S (fun i => Fintype.equivFin (ι i))]
  let d : P → ℕ := fun i => Fintype.card (ι i)
  refine (le_ciSup (f := fun S' : KPlayerQuantumStrategy P Q A (fun i => Fin (d i)) =>
      G.quantumWinProb S') ⟨1, Set.forall_mem_range.mpr fun S' => G.quantumWinProb_le_one S'⟩ _
    ).trans <| le_ciSup (f := fun d' : P → ℕ =>
      ⨆ S' : KPlayerQuantumStrategy P Q A (fun i => Fin (d' i)), G.quantumWinProb S')
    ⟨1, Set.forall_mem_range.mpr fun d' =>
      Real.iSup_le (fun S' => G.quantumWinProb_le_one S') zero_le_one⟩ d

/-- Upper bound on `G.quantumValue` from a uniform bound over all finite-dimensional strategies. -/
theorem quantumValue_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ {ι : P → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
      (S : KPlayerQuantumStrategy P Q A ι), G.quantumWinProb S ≤ c) :
    G.quantumValue ≤ c := Real.iSup_le (fun _ => Real.iSup_le (fun S => h S) hc) hc

/-- The entangled value is nonnegative. -/
theorem quantumValue_nonneg : 0 ≤ G.quantumValue :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun S => G.quantumWinProb_nonneg S

/-- The entangled value is at most `1`. -/
theorem quantumValue_le_one : G.quantumValue ≤ 1 :=
  G.quantumValue_le zero_le_one fun S => G.quantumWinProb_le_one S

scoped grind_pattern quantumWinProb_nonneg => G.quantumWinProb S
scoped grind_pattern quantumWinProb_le_one => G.quantumWinProb S
scoped grind_pattern quantumWinProb_le_quantumValue => G.quantumWinProb S
scoped grind_pattern quantumValue_nonneg => G.quantumValue
scoped grind_pattern quantumValue_le_one => G.quantumValue

/-- **Entanglement does not hurt**: `G.value ≤ G.quantumValue`. -/
theorem value_le_quantumValue : G.value ≤ G.quantumValue :=
  G.value_le G.quantumValue_nonneg fun f => open scoped Classical in
    G.quantumWinProb_ofDeterministic f ▸ G.quantumWinProb_le_quantumValue _

/-- Running `S.pow n` on `G.pow n` wins with probability `G.quantumWinProb S ^ n`. -/
theorem quantumWinProb_pow [∀ i, Finite (Q i)] {ι : P → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (n : ℕ) (S : KPlayerQuantumStrategy P Q A ι) :
    (G.pow n).quantumWinProb (S.pow n) = G.quantumWinProb S ^ n := by
  rw [quantumWinProb_eq, quantumWinProb_eq]
  exact (congrArg (G.pow n).answersWinProb (funext (S.answers_pow n))).trans
    (G.answersWinProb_pow n S.answers)

/-- `0`-fold parallel repetition has quantum value `1`. -/
@[simp, scoped grind =]
theorem quantumValue_pow_zero [∀ i, Finite (Q i)] : (G.pow 0).quantumValue = 1 :=
  le_antisymm (G.pow 0).quantumValue_le_one (G.value_pow_zero ▸ (G.pow 0).value_le_quantumValue)

/-- Local POVM post-processing pushes the joint answer distribution forward coordinatewise. -/
private theorem answers_map_local {B ι : P → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (S : KPlayerQuantumStrategy P Q A ι) (f : ∀ i : P, A i → B i) (q : ∀ i : P, Q i) :
    ({ state := S.state, norm_state := S.norm_state
       measure := fun i x => ((S.measure i x).toMeasurement.map (f i)).toPOVM } :
        KPlayerQuantumStrategy P Q B ι).answers q =
      (S.answers q).map (fun a i => f i (a i)) := by
  classical
  ext b
  rw [KPlayerQuantumStrategy.answers_apply, PMF.map_apply, tsum_fintype]
  simp_rw [KPlayerQuantumStrategy.answers_apply]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => S.prob_nonneg _ _]
  refine congrArg ENNReal.ofReal ?_
  simp only [KPlayerQuantumStrategy.prob_eq, Measurement.toPOVM_effect, Measurement.map_effect,
    POVM.toMeasurement_effect, ← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec]
  refine congrArg (fun M => (star S.state.ofLp ⬝ᵥ (M *ᵥ S.state.ofLp)).re) <|
    Matrix.ext fun u v => ?_
  simp only [Matrix.sum_apply, piKroneckerMatrix_apply, Finset.sum_filter]
  rw [Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
      show (if f i c = b i then (S.measure i (q i)).effect c else 0) (u i) (v i) =
        if f i c = b i then (S.measure i (q i)).effect c (u i) (v i) else 0 by split_ifs <;> simp,
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : b = fun i => f i (a i)
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])

/-- Independent coordinate play gives `G.quantumValue ^ n ≤ (G.pow n).quantumValue`. -/
theorem pow_quantumValue_le_quantumValue_pow [∀ i, Finite (Q i)] (n : ℕ) :
    G.quantumValue ^ n ≤ (G.pow n).quantumValue := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simpa [Real.rpow_natCast] using
      (Real.le_rpow_inv_iff_of_pos G.quantumValue_nonneg (G.pow n).quantumValue_nonneg
        (Nat.cast_pos.mpr hn)).mp <|
      G.quantumValue_le (Real.rpow_nonneg (G.pow n).quantumValue_nonneg _) fun S =>
        (Real.le_rpow_inv_iff_of_pos (G.quantumWinProb_nonneg S)
          (G.pow n).quantumValue_nonneg (Nat.cast_pos.mpr hn)).mpr <| by
          simpa [Real.rpow_natCast, G.quantumWinProb_pow n S] using
            (G.pow n).quantumWinProb_le_quantumValue (S.pow n)

/-- Entangled parallel repetition value is antitone in the number of repetitions. -/
theorem quantumValue_pow_antitone [∀ i, Finite (Q i)] :
    Antitone fun n => (G.pow n).quantumValue := by
  classical
  refine antitone_nat_of_succ_le fun n =>
    (G.pow (n + 1)).quantumValue_le (G.pow n).quantumValue_nonneg fun {ι} _ _ S =>
      G.answersWinProb_pow_succ_le_of_forall n S.answers fun q0 => ?_
  let S0 : KPlayerQuantumStrategy P (fun i => Fin n → Q i) (fun i => Fin (n + 1) → A i) ι :=
    ⟨S.state, S.norm_state, fun i y => S.measure i (Fin.cons (q0 i) y)⟩
  let S' : KPlayerQuantumStrategy P (fun i => Fin n → Q i) (fun i => Fin n → A i) ι :=
    ⟨S.state, S.norm_state, fun i x => ((S0.measure i x).toMeasurement.map Fin.tail).toPOVM⟩
  rw [show (fun x => (S.answers fun i => Fin.cons (q0 i) (x i)).map fun a i => Fin.tail (a i)) =
      S'.answers from funext fun x => (answers_map_local S0 (fun _ => Fin.tail) x).symm]
  exact (G.pow n).quantumWinProb_le_quantumValue S'

/-- **Multiplayer anchoring entangled-value identity**
([Bavarian, Vidick, and Yuen, Prop. 10, eq. (8)][BavarianVidickYuen2015]). -/
theorem quantumValue_anchored [∀ i, Nonempty (A i)] (α : I) :
    (G.anchored α).quantumValue = 1 - (1 - (α : ℝ)) ^ Fintype.card P * (1 - G.quantumValue) := by
  classical
  let dA (i : P) : A i := Classical.choice (‹∀ i, Nonempty (A i)› i)
  have hlower {ι : P → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
      (S : KPlayerQuantumStrategy P Q A ι) :
      1 - (1 - (α : ℝ)) ^ Fintype.card P * (1 - G.quantumWinProb S) ≤
        (G.anchored α).quantumValue := by
    let S' : KPlayerQuantumStrategy P (fun i => Option (Q i)) A ι :=
      ⟨S.state, S.norm_state, fun i x => x.elim (POVM.const (dA i)) (S.measure i)⟩
    exact G.answersWinProb_anchored α S'.answers ▸ (G.anchored α).quantumWinProb_le_quantumValue S'
  let S₀ := KPlayerQuantumStrategy.ofDeterministic (Q := Q) fun i _ => dA i
  refine anchored_value_eq α (Fintype.card P) G.quantumValue_nonneg
    (fun hc hb => (G.anchored α).quantumValue_le hb fun {ι} _ _ S => by
      let S' : KPlayerQuantumStrategy P Q A ι :=
        ⟨S.state, S.norm_state, fun i x => S.measure i (some x)⟩
      rw [quantumWinProb_eq, G.answersWinProb_anchored α]
      have hle : G.answersWinProb (fun q => S.answers fun i => some (q i)) ≤ G.quantumValue :=
        G.quantumWinProb_le_quantumValue S'
      nlinarith)
    (fun hc => by nlinarith [hlower S₀, G.quantumWinProb_nonneg S₀])
    (fun _ hb hstep => G.quantumValue_le hb fun S => hstep _ (hlower S))

end QuantumValue

/-! ### Game-level commuting-operator value -/

section CommutingValue

variable [Fintype P] [DecidableEq P] [∀ i, Fintype (A i)]

section CommutingWinProb

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [Algebra ℂ 𝒜]
  [TopologicalSpace 𝒜] [ContinuousFunctionalCalculus ℝ 𝒜 IsSelfAdjoint]

/-- Winning probability of a multipartite commuting-operator strategy `S` in `G`. -/
noncomputable def commutingWinProb (S : KPlayerCommutingStrategy P Q A 𝒜) : ℝ :=
  G.answersWinProb S.answers

/-- Unfolding equation for `KPlayerGame.commutingWinProb`. -/
@[scoped grind =]
theorem commutingWinProb_eq (S : KPlayerCommutingStrategy P Q A 𝒜) :
    G.commutingWinProb S = G.answersWinProb S.answers := by rw [commutingWinProb]

/-- Commuting-operator winning probability is nonnegative. -/
theorem commutingWinProb_nonneg (S : KPlayerCommutingStrategy P Q A 𝒜) :
    0 ≤ G.commutingWinProb S := G.answersWinProb_nonneg _

/-- Commuting-operator winning probability is at most `1`. -/
theorem commutingWinProb_le_one (S : KPlayerCommutingStrategy P Q A 𝒜) :
    G.commutingWinProb S ≤ 1 := G.answersWinProb_le_one _

end CommutingWinProb

/-- A tensor-product strategy and its commuting-operator lift win with the same probability. -/
@[simp, scoped grind =]
theorem commutingWinProb_toCommuting {ι : P → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : KPlayerQuantumStrategy P Q A ι) :
    G.commutingWinProb S.toCommuting = G.quantumWinProb S := by
  rw [commutingWinProb_eq, quantumWinProb_eq]
  exact congrArg G.answersWinProb (funext S.answers_toCommuting)

/-- The **commuting-operator value** `ω_qc(G)` of a `k`-player game: supremum over `CStarAlg`. -/
noncomputable def commutingValue : ℝ :=
  ⨆ (𝒜 : CStarAlg) (S : KPlayerCommutingStrategy P Q A 𝒜.carrier), G.commutingWinProb S

/-- Unfolding equation for `KPlayerGame.commutingValue`. -/
@[scoped grind =]
theorem commutingValue_eq : G.commutingValue =
    ⨆ (𝒜 : CStarAlg) (S : KPlayerCommutingStrategy P Q A 𝒜.carrier), G.commutingWinProb S := by
  rw [commutingValue]

/-- Every C*-algebraic strategy wins with probability at most `G.commutingValue`. -/
theorem commutingWinProb_le_commutingValue {𝒜 : Type} [CStarAlgebra 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] (S : KPlayerCommutingStrategy P Q A 𝒜) :
    G.commutingWinProb S ≤ G.commutingValue :=
  (le_ciSup (f := fun S' : KPlayerCommutingStrategy P Q A (CStarAlg.mk 𝒜).carrier =>
      G.commutingWinProb S') ⟨1, Set.forall_mem_range.mpr fun S' => G.commutingWinProb_le_one S'⟩ S
    ).trans <| le_ciSup (f := fun ℬ : CStarAlg =>
      ⨆ S' : KPlayerCommutingStrategy P Q A ℬ.carrier, G.commutingWinProb S')
    ⟨1, Set.forall_mem_range.mpr fun _ =>
      Real.iSup_le (fun S' => G.commutingWinProb_le_one S') zero_le_one⟩ ⟨𝒜⟩

/-- Upper bound on `G.commutingValue` from a uniform bound over all C*-algebraic strategies. -/
theorem commutingValue_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (𝒜 : Type) [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
      (S : KPlayerCommutingStrategy P Q A 𝒜), G.commutingWinProb S ≤ c) :
    G.commutingValue ≤ c := Real.iSup_le (fun 𝒜 => Real.iSup_le (fun S => h 𝒜.carrier S) hc) hc

/-- The commuting-operator value is nonnegative. -/
theorem commutingValue_nonneg : 0 ≤ G.commutingValue :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun S => G.commutingWinProb_nonneg S

/-- The commuting-operator value is at most `1`. -/
theorem commutingValue_le_one : G.commutingValue ≤ 1 :=
  G.commutingValue_le zero_le_one fun _ _ _ _ S => G.commutingWinProb_le_one S

scoped grind_pattern commutingWinProb_nonneg => G.commutingWinProb S
scoped grind_pattern commutingWinProb_le_one => G.commutingWinProb S
scoped grind_pattern commutingWinProb_le_commutingValue => G.commutingWinProb S
scoped grind_pattern commutingValue_nonneg => G.commutingValue
scoped grind_pattern commutingValue_le_one => G.commutingValue

open scoped Matrix.Norms.L2Operator in
/-- **Entangled value is at most commuting-operator value**: `ω*(G) ≤ ω_qc(G)`. -/
theorem quantumValue_le_commutingValue : G.quantumValue ≤ G.commutingValue :=
  G.quantumValue_le G.commutingValue_nonneg fun {ι} _ _ S => by
    let e := Fintype.equivFin (∀ i : P, ι i)
    have hwin : G.commutingWinProb (S.toCommutingEquiv e) = G.quantumWinProb S := by
      rw [commutingWinProb_eq, quantumWinProb_eq]
      exact congrArg G.answersWinProb (funext (S.answers_toCommutingEquiv e))
    exact hwin ▸ G.commutingWinProb_le_commutingValue (𝒜 := Matrix (Fin _) (Fin _) ℂ)
      (S.toCommutingEquiv e)

/-- **Classical value is at most commuting-operator value**: `ω(G) ≤ ω_qc(G)`. -/
theorem value_le_commutingValue : G.value ≤ G.commutingValue :=
  G.value_le_quantumValue.trans G.quantumValue_le_commutingValue

/-- **Multiplayer anchoring commuting-operator value identity**. -/
theorem commutingValue_anchored [∀ i, Nonempty (A i)] (α : I) :
    (G.anchored α).commutingValue =
      1 - (1 - (α : ℝ)) ^ Fintype.card P * (1 - G.commutingValue) := by
  classical
  let dA (i : P) : A i := Classical.choice (‹∀ i, Nonempty (A i)› i)
  have hlower {𝒜 : Type} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
      (S : KPlayerCommutingStrategy P Q A 𝒜) :
      1 - (1 - (α : ℝ)) ^ Fintype.card P * (1 - G.commutingWinProb S) ≤
        (G.anchored α).commutingValue := by
    have hconst (k : P) (c : A k) (z : 𝒜) :
        Commute ((Measurement.const (dA k) : Measurement (A k) 𝒜).effect c) z := by
      simp only [Measurement.const]
      split_ifs <;> [exact Commute.one_left z; exact Commute.zero_left z]
    let S' : KPlayerCommutingStrategy P (fun i => Option (Q i)) A 𝒜 :=
      ⟨S.state, fun i x => x.elim (Measurement.const (dA i)) (S.measure i),
        fun hij x y a b => by
          cases x <;> cases y <;>
            first | exact hconst _ a _ | exact (hconst _ b _).symm | exact S.commute hij _ _ a b⟩
    exact G.answersWinProb_anchored α S'.answers ▸
      (G.anchored α).commutingWinProb_le_commutingValue S'
  let S₀ : KPlayerCommutingStrategy P Q A ℂ :=
    ⟨{ toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
       monotone' := fun _ _ h => h, map_one' := rfl },
      fun i _ => Measurement.const (dA i), fun _ _ _ _ _ => Commute.all _ _⟩
  refine anchored_value_eq α (Fintype.card P) G.commutingValue_nonneg
    (fun hc hb => (G.anchored α).commutingValue_le hb fun 𝒜 _ _ _ S => by
      let S' : KPlayerCommutingStrategy P Q A 𝒜 :=
        ⟨S.state, fun i x => S.measure i (some x), fun hij _ _ _ _ => S.commute hij _ _ _ _⟩
      rw [commutingWinProb_eq, G.answersWinProb_anchored α]
      have hle : G.answersWinProb (fun q => S.answers fun i => some (q i)) ≤ G.commutingValue :=
        G.commutingWinProb_le_commutingValue S'
      nlinarith)
    (fun hc => by nlinarith [hlower S₀, G.commutingWinProb_nonneg S₀])
    (fun _ hb hstep => G.commutingValue_le hb fun _ _ _ _ S => hstep _ (hlower S))

end CommutingValue

/-! ### Exact `k = 2` quantum and commuting bridges -/

/-- `toTwoProverGame` preserves answer-kernel winning probability under `piFinTwoEquiv`. -/
private theorem answersWinProb_toTwoProverGame {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    (G : KPlayerGame (Fin 2) Q A) (ans : (∀ i : Fin 2, Q i) → PMF (∀ i : Fin 2, A i)) :
    (toTwoProverGame G).answersWinProb
      (fun x y => (ans ((piFinTwoEquiv Q).symm (x, y))).map (piFinTwoEquiv A)) =
      G.answersWinProb ans := by
  rw [TwoProverGame.answersWinProb_eq, answersWinProb_eq, toTwoProverGame_questions]
  have hlaw : ((G.questions.map fun q => (q 0, q 1)).bind fun xy =>
        ((ans ((piFinTwoEquiv Q).symm (xy.1, xy.2))).map (piFinTwoEquiv A)).map (xy, ·)) =
      (G.questions.bind fun q => (ans q).map (q, ·)).map
        (fun qa => (piFinTwoEquiv Q qa.1, piFinTwoEquiv A qa.2)) := by
    simp only [pmf_norm]
    exact congrArg (PMF.bind G.questions) (funext fun q => by
      rw [show (piFinTwoEquiv Q).symm (q 0, q 1) = q from (piFinTwoEquiv Q).symm_apply_apply q]
      rfl)
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  congr 2
  ext ⟨_, _⟩
  simp [TwoProverGame.acceptsRound_eq, piFinTwoEquiv]

/-- `toTwoProverGame` preserves the entangled value exactly. -/
@[simp, scoped grind =]
theorem quantumValue_toTwoProverGame {Q : Fin 2 → Type u} {A : Fin 2 → Type v}
    [∀ i, Fintype (A i)] (G : KPlayerGame (Fin 2) Q A) :
    (toTwoProverGame G).quantumValue = G.quantumValue := by
  refine le_antisymm
    ((toTwoProverGame G).quantumValue_le G.quantumValue_nonneg fun {ι κ} _ _ _ _ S => ?_)
    (G.quantumValue_le (toTwoProverGame G).quantumValue_nonneg fun {ι} _ _ S => ?_)
  · let ι' : Fin 2 → Type := Fin.cases ι (Fin.cases κ finZeroElim)
    let : ∀ i, Fintype (ι' i) := Fin.cases ‹Fintype ι› (Fin.cases ‹Fintype κ› finZeroElim)
    let : ∀ i, DecidableEq (ι' i) :=
      Fin.cases ‹DecidableEq ι› (Fin.cases ‹DecidableEq κ› finZeroElim)
    let e := piFinTwoEquiv ι'
    let S' : KPlayerQuantumStrategy (Fin 2) Q A ι' :=
      { state := reindexVec e.symm S.state
        norm_state := ((reindexVec e.symm).norm_map S.state).trans S.norm_state
        measure := Fin.cases (motive := fun i => Q i → POVM (A i) (ι' i)) S.alice
          (Fin.cases (motive := fun i => Q i.succ → POVM (A i.succ) (ι' i.succ)) S.bob
            finZeroElim) }
    have hans (x : Q 0) (y : Q 1) :
        S.answers x y = (S'.answers ((piFinTwoEquiv Q).symm (x, y))).map (piFinTwoEquiv A) := by
      ext ⟨a, b⟩
      rw [QuantumStrategy.answers_apply, Cslib.Probability.PMF.map_equiv_apply,
        KPlayerQuantumStrategy.answers_apply, KPlayerQuantumStrategy.prob_eq]
      congr 2
      have hsub : ((S.alice x).effect a ⊗ₖ (S.bob y).effect b).submatrix e e =
          piKroneckerMatrix fun i => (S'.measure i ((piFinTwoEquiv Q).symm (x, y) i)).effect
            ((piFinTwoEquiv A).symm (a, b) i) := by
        ext _ _
        simp only [piKroneckerMatrix_fin2]
        rfl
      rw [← hsub]
      convert (star_dotProduct_submatrix_mulVec e.symm
        ((S.alice x).effect a ⊗ₖ (S.bob y).effect b) S.state.ofLp).symm using 1
      · congr 1
      · simp only [S', Equiv.symm_symm]
        congr 1
    rw [TwoProverGame.quantumWinProb, show S.answers = _ from funext₂ hans,
      answersWinProb_toTwoProverGame]
    exact G.quantumWinProb_le_quantumValue S'
  · let e := piFinTwoEquiv ι
    let S' : QuantumStrategy (Q 0) (Q 1) (A 0) (A 1) (ι 0) (ι 1) :=
      { state := reindexVec e S.state
        norm_state := ((reindexVec e).norm_map S.state).trans S.norm_state
        alice := S.measure 0, bob := S.measure 1 }
    have hans (x : Q 0) (y : Q 1) :
        S'.answers x y = (S.answers ((piFinTwoEquiv Q).symm (x, y))).map (piFinTwoEquiv A) := by
      ext ⟨a, b⟩
      rw [QuantumStrategy.answers_apply, Cslib.Probability.PMF.map_equiv_apply,
        KPlayerQuantumStrategy.answers_apply, KPlayerQuantumStrategy.prob_eq]
      congr 2
      have hsub : (piKroneckerMatrix fun i =>
            (S.measure i ((piFinTwoEquiv Q).symm (x, y) i)).effect
              ((piFinTwoEquiv A).symm (a, b) i)).submatrix e.symm e.symm =
          (S'.alice x).effect a ⊗ₖ (S'.bob y).effect b := by
        ext ⟨_, _⟩ ⟨_, _⟩
        simp only [Matrix.submatrix_apply, piKroneckerMatrix_fin2]
        rfl
      exact hsub ▸ star_dotProduct_submatrix_mulVec e _ S.state.ofLp
    have hwin : G.quantumWinProb S = (toTwoProverGame G).quantumWinProb S' := by
      rw [TwoProverGame.quantumWinProb, show S'.answers = _ from funext₂ hans,
        answersWinProb_toTwoProverGame, quantumWinProb_eq]
    exact hwin ▸ (toTwoProverGame G).quantumWinProb_le_quantumValue S'

/-- `ofTwoProverGame` preserves the entangled value exactly. -/
@[simp, scoped grind =]
theorem quantumValue_ofTwoProverGame {X Y : Type u} {A B : Type v} [Fintype A] [Fintype B]
    (G : TwoProverGame X Y A B) : (ofTwoProverGame G).quantumValue = G.quantumValue := by
  rw [← quantumValue_toTwoProverGame, toTwoProverGame_ofTwoProverGame]

/-- `toTwoProverGame` preserves the commuting-operator value exactly. -/
@[simp, scoped grind =]
theorem commutingValue_toTwoProverGame {Q A : Fin 2 → Type} [∀ i, Fintype (A i)]
    (G : KPlayerGame (Fin 2) Q A) : (toTwoProverGame G).commutingValue = G.commutingValue := by
  have hfin2 {𝒜 : Type} [Ring 𝒜] [PartialOrder 𝒜] [Algebra ℂ 𝒜]
      (S : KPlayerCommutingStrategy (Fin 2) Q A 𝒜) (q : ∀ i : Fin 2, Q i) (a : ∀ i : Fin 2, A i) :
      S.jointEffect q a = (S.measure 0 (q 0)).effect (a 0) * (S.measure 1 (q 1)).effect (a 1) := by
    have h1 : Finset.univ.noncommProd (fun i : Fin 2 => (S.measure i (q i)).effect (a i))
        (S.pairwise_commute q a Finset.univ) =
        ({0, 1} : Finset (Fin 2)).noncommProd (fun i : Fin 2 => (S.measure i (q i)).effect (a i))
          (S.pairwise_commute q a {0, 1}) :=
      Finset.noncommProd_congr (by decide) (fun _ _ => rfl) _
    rw [KPlayerCommutingStrategy.jointEffect_eq, h1, Finset.noncommProd_insert_of_notMem _ _ _ _
      (by decide : (0 : Fin 2) ∉ ({1} : Finset _)), Finset.noncommProd_singleton]
  refine le_antisymm
    ((toTwoProverGame G).commutingValue_le G.commutingValue_nonneg fun 𝒜 _ _ _ S => ?_)
    (G.commutingValue_le (toTwoProverGame G).commutingValue_nonneg fun 𝒜 _ _ _ S => ?_)
  · let S' : KPlayerCommutingStrategy (Fin 2) Q A 𝒜 :=
      { state := S.state
        measure := Fin.cases (motive := fun i => Q i → Measurement (A i) 𝒜) S.alice
          (Fin.cases S.bob finZeroElim)
        commute := fun {i j} hij => by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hij | exact S.commute
                  | exact fun x y a b => (S.commute y x b a).symm }
    have hans (x : Q 0) (y : Q 1) :
        S.answers x y = (S'.answers ((piFinTwoEquiv Q).symm (x, y))).map (piFinTwoEquiv A) :=
      PMF.ext fun ⟨_, _⟩ => by
        rw [CommutingStrategy.answers_apply, Cslib.Probability.PMF.map_equiv_apply,
          KPlayerCommutingStrategy.answers_apply, KPlayerCommutingStrategy.prob_eq, hfin2]
        rfl
    rw [TwoProverGame.commutingWinProb, show S.answers = _ from funext₂ hans,
      answersWinProb_toTwoProverGame]
    exact G.commutingWinProb_le_commutingValue S'
  · let S' : CommutingStrategy (Q 0) (Q 1) (A 0) (A 1) 𝒜 :=
      { state := S.state, alice := S.measure 0, bob := S.measure 1
        commute := S.commute (by decide : (0 : Fin 2) ≠ 1) }
    have hans (x : Q 0) (y : Q 1) :
        S'.answers x y = (S.answers ((piFinTwoEquiv Q).symm (x, y))).map (piFinTwoEquiv A) :=
      PMF.ext fun ⟨_, _⟩ => by
        rw [CommutingStrategy.answers_apply, Cslib.Probability.PMF.map_equiv_apply,
          KPlayerCommutingStrategy.answers_apply, KPlayerCommutingStrategy.prob_eq, hfin2]
        rfl
    have hwin : G.commutingWinProb S = (toTwoProverGame G).commutingWinProb S' := by
      rw [TwoProverGame.commutingWinProb, show S'.answers = _ from funext₂ hans,
        answersWinProb_toTwoProverGame, commutingWinProb_eq]
    exact hwin ▸ (toTwoProverGame G).commutingWinProb_le_commutingValue S'

/-- `ofTwoProverGame` preserves the commuting-operator value exactly. -/
@[simp, scoped grind =]
theorem commutingValue_ofTwoProverGame {X Y A B : Type} [Fintype A] [Fintype B]
    (G : TwoProverGame X Y A B) : (ofTwoProverGame G).commutingValue = G.commutingValue := by
  rw [← commutingValue_toTwoProverGame, toTwoProverGame_ofTwoProverGame]

/-! ### GHZ pseudo-telepathy (`Mermin1990`) -/

/-- Single-qubit Pauli observable for GHZ: `-X` on `true` and `-Y` on `false`. -/
private noncomputable def ghzObs (b : Bool) : Matrix Bool Bool ℂ := if b then -pauliX else -pauliY

private theorem ghzObs_isHermitian (b : Bool) : (ghzObs b).IsHermitian := by
  cases b <;> [exact pauliY_isHermitian.neg; exact pauliX_isHermitian.neg]

private theorem ghzObs_mul_self (b : Bool) : ghzObs b * ghzObs b = 1 := by
  cases b <;> simp [ghzObs, pauliY_mul_self, pauliX_mul_self]

/-- On `ghzQuestion k`, `⨂_i ghzObs (q i)` acts on `ghzState 3` by `signVal (q 0 && q 1 && q 2)`. -/
private theorem ghzObs_mulVec_ghzState (k : Fin 4) :
    piKroneckerMatrix (fun i : Fin 3 => ghzObs (ghzQuestion k i)) *ᵥ (ghzState 3).ofLp =
      (BitString.signVal (ghzQuestion k 0 && ghzQuestion k 1 && ghzQuestion k 2) : ℂ) •
        (ghzState 3).ofLp := by
  funext x
  rw [mulVec, dotProduct,
    ← Finset.sum_subset (s₁ := {fun _ => false, fun _ => true}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (fun h => by simpa using congrFun h 0)]
    simp only [Pi.smul_apply, smul_eq_mul, ghzState_apply, true_or, or_true, ↓reduceIte,
      piKroneckerMatrix_apply, Fin.prod_univ_three]
    rw [show x = ![x 0, x 1, x 2] from funext fun j => by fin_cases j <;> rfl]
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ghzQuestion_zero, ghzQuestion_one,
        ghzQuestion_two, ghzQuestion_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Bool.and_true, Bool.and_false] <;>
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [ghzObs, BitString.signVal, pauliX_apply, pauliY_apply, funext_iff, Fin.forall_fin_succ]
  · intro _ _ hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [ghzState_apply, hy.1, hy.2]

/-- The **perfect three-qubit GHZ quantum strategy** ([Mermin][Mermin1990]). -/
noncomputable def ghzQuantumStrategy :
    KPlayerQuantumStrategy (Fin 3) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) where
  state := ghzState 3
  norm_state := norm_ghzState (by decide)
  measure _ b := POVM.ofObservable (ghzObs b) (ghzObs_isHermitian b) (ghzObs_mul_self b)

/-- The shared state of `ghzQuantumStrategy` is `Cslib.Quantum.ghzState 3`. -/
@[simp, scoped grind =]
theorem ghzQuantumStrategy_state : ghzQuantumStrategy.state = ghzState 3 := by
  rw [ghzQuantumStrategy]

/-- Every rejecting outcome on a supported GHZ question triple has probability `0`. -/
theorem ghzQuantumStrategy_prob_eq_zero (k : Fin 4) (a : Fin 3 → Bool)
    (hrej : ¬ ghzGame.accepts (ghzQuestion k) a) :
    ghzQuantumStrategy.prob (ghzQuestion k) a = 0 := by
  have heff (b c : Bool) :
      (POVM.ofObservable (ghzObs b) (ghzObs_isHermitian b) (ghzObs_mul_self b)).effect c *
        ghzObs b = (BitString.signVal c : ℂ) •
        (POVM.ofObservable (ghzObs b) (ghzObs_isHermitian b) (ghzObs_mul_self b)).effect c := by
    cases c <;>
      simp only [POVM.ofObservable_effect, Bool.cond_false, Bool.cond_true, BitString.signVal,
        Bool.false_eq_true, ↓reduceIte, smul_mul_assoc, add_mul, sub_mul, one_mul,
        ghzObs_mul_self] <;> module
  set E := piKroneckerMatrix fun i : Fin 3 =>
    (ghzQuantumStrategy.measure i (ghzQuestion k i)).effect (a i)
  set O := piKroneckerMatrix fun i : Fin 3 => ghzObs (ghzQuestion k i)
  have hEO : E * O = (∏ i : Fin 3, (BitString.signVal (a i) : ℂ)) • E := by
    rw [piKroneckerMatrix_mul]
    exact Matrix.ext fun _ _ => by
      simp only [Matrix.smul_apply, piKroneckerMatrix_apply, smul_eq_mul, ghzQuantumStrategy, heff,
        Finset.prod_mul_distrib, E]
  have heig : (BitString.signVal (ghzQuestion k 0 && ghzQuestion k 1 && ghzQuestion k 2) : ℂ) *
      (star (ghzState 3).ofLp ⬝ᵥ (E *ᵥ (ghzState 3).ofLp)) =
      (∏ i : Fin 3, (BitString.signVal (a i) : ℂ)) *
        (star (ghzState 3).ofLp ⬝ᵥ (E *ᵥ (ghzState 3).ofLp)) := by
    calc _ = star (ghzState 3).ofLp ⬝ᵥ ((E * O) *ᵥ (ghzState 3).ofLp) := by
          rw [← Matrix.mulVec_mulVec, ghzObs_mulVec_ghzState k, Matrix.mulVec_smul, dotProduct_smul,
            smul_eq_mul]
      _ = _ := by rw [hEO, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsign_ne : (BitString.signVal (ghzQuestion k 0 && ghzQuestion k 1 && ghzQuestion k 2) : ℂ) ≠
      ∏ i : Fin 3, (BitString.signVal (a i) : ℂ) := by
    rw [Fin.prod_univ_three, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← BitString.signVal_xor, ← BitString.signVal_xor]
    rw [ghzGame_accepts] at hrej
    cases ha : (a 0 ^^ a 1) ^^ a 2 <;>
      cases hq : ghzQuestion k 0 && ghzQuestion k 1 && ghzQuestion k 2 <;>
      simp [ha, hq, BitString.signVal] at hrej ⊢ <;> norm_num
  have hval : star (ghzState 3).ofLp ⬝ᵥ (E *ᵥ (ghzState 3).ofLp) = 0 :=
    by_contra fun hnz => hsign_ne (mul_right_cancel₀ hnz heig)
  rw [KPlayerQuantumStrategy.prob_eq]
  exact (congrArg Complex.re hval).trans Complex.zero_re

/-- The GHZ quantum strategy wins `ghzGame` with probability `1`. -/
theorem quantumWinProb_ghzGame_ghzQuantumStrategy :
    ghzGame.quantumWinProb ghzQuantumStrategy = 1 := by
  rw [quantumWinProb_eq, answersWinProb_eq, ghzGame_questions, PMF.bind_map,
    PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  have hterm (k : Fin 4) :
      ((ghzQuantumStrategy.answers (ghzQuestion k)).map (ghzQuestion k, ·) |>.toOuterMeasure
        {qa | ghzGame.accepts qa.1 qa.2}).toReal = 1 := by
    rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      ← ghzQuantumStrategy.sum_prob (ghzQuestion k)]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hacc : ghzGame.accepts (ghzQuestion k) a
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hacc, ↓reduceIte,
        KPlayerQuantumStrategy.answers_apply,
        ENNReal.toReal_ofReal (ghzQuantumStrategy.prob_nonneg _ _)]
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hacc, ↓reduceIte,
        ghzQuantumStrategy_prob_eq_zero k a hacc]
  simp_rw [ENNReal.toReal_mul, Function.comp_apply, hterm, mul_one,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
  norm_num

/-- **GHZ entangled value is `1`** ([Mermin][Mermin1990]). -/
@[simp, scoped grind =]
theorem quantumValue_ghzGame : ghzGame.quantumValue = 1 :=
  le_antisymm ghzGame.quantumValue_le_one
    (quantumWinProb_ghzGame_ghzQuantumStrategy ▸
      ghzGame.quantumWinProb_le_quantumValue ghzQuantumStrategy)

/-- **GHZ commuting-operator value is `1`**. -/
@[simp, scoped grind =]
theorem commutingValue_ghzGame : ghzGame.commutingValue = 1 :=
  le_antisymm ghzGame.commutingValue_le_one
    (quantumValue_ghzGame ▸ ghzGame.quantumValue_le_commutingValue)

/-- **Mermin's GHZ quantum pseudo-telepathy separation** ([Mermin][Mermin1990]): `3 / 4 < 1`. -/
theorem value_ghzGame_lt_quantumValue : ghzGame.value < ghzGame.quantumValue := by
  norm_num [value_ghzGame, quantumValue_ghzGame]

/-! ### Inline non-vacuity and boundary witnesses -/

private example :
    let G0 : KPlayerGame (Fin 0) (fun _ => Bool) (fun _ => Bool) :=
      { questions := PMF.pure Fin.elim0, accepts := fun _ _ => False }
    G0.quantumValue = 0 ∧ (G0.anchored 1).quantumValue = 0 ∧
    (ghzGame.anchored ⟨1 / 2, by norm_num, by norm_num⟩).quantumValue = 1 ∧
    (ofTwoProverGame TwoProverGame.chsh).quantumValue = Real.cos (Real.pi / 8) ^ 2 ∧
    (ofTwoProverGame TwoProverGame.chsh).commutingValue = Real.cos (Real.pi / 8) ^ 2 := by
  intro G0
  have h0 : G0.quantumValue = 0 := le_antisymm
    (G0.quantumValue_le le_rfl fun _ => by simp [quantumWinProb_eq, answersWinProb_eq, G0])
    G0.quantumValue_nonneg
  exact ⟨h0, by simp [G0.quantumValue_anchored, h0],
    by norm_num [ghzGame.quantumValue_anchored, quantumValue_ghzGame, Fintype.card_fin],
    by rw [quantumValue_ofTwoProverGame, TwoProverGame.quantumValue_chsh],
    by rw [commutingValue_ofTwoProverGame, TwoProverGame.commutingValue_chsh]⟩

end KPlayerGame

end Cslib.PCP
