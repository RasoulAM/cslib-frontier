/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Condenser.Basic
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupIrreducible
public import CslibFrontier.Probability.Extractor.Trevisan.RSHadamard
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.NNReal.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryIrreducible
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Probability.KWiseIndependent.Trinomial
import Mathlib.Data.List.GetD
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parvaresh-Vardy lossless condenser

Formalizes the information-theoretic Parvaresh-Vardy unbalanced bipartite vertex expander and
strong lossless condenser ([Vadhan2012], Construction 5.21 and Theorem 5.34, pp. 145, 156;
originally [GuruswamiUmansVadhan2009]), together with a concrete `TrinomialField` /
`Cslib.AffineDisperser.Li.shoupIrreducibleBits` parameter instantiation and executable bit-string
function `pvCondenserBits` toward [Vadhan2012], Theorem 6.34 (p. 194; originally
[GuruswamiUmansVadhan2009]). Multi-tape TM polynomial-time computability of `pvCondenserBits` is
deferred to the downstream TM runtime milestone (#895).

## Main definitions

* `Cslib.Probability.pvLift`, `Cslib.Probability.pvCondenser`:
  abstract Parvaresh-Vardy encoding and condenser ([Vadhan2012], Construction 5.21).
* `Cslib.Probability.shoupTrinomialPoly`: deterministic monic irreducible polynomial of prime
  degree `r ≥ 5` over `TrinomialField s`.
* `Cslib.Probability.PVTrinomialParams`, `Cslib.Probability.pvParamsFor`,
  `Cslib.Probability.pvCondenserBitString`: concrete parameter bundle, parameter constructor, and
  bit-string condenser over `TrinomialField`.
* `Cslib.Probability.trinomialPolyMulXMod`, `Cslib.Probability.trinomialPolyMulMod`,
  `Cslib.Probability.trinomialPolyIterSqMod`, `Cslib.Probability.pvCondenserBits`: executable
  word-level implementation using repeated squaring modulo `shoupIrreducibleBits`.

## Main results

* `Cslib.Probability.pvCondenser_vertexExpander`,
  `Cslib.Probability.isStrongLosslessCondenser_pvCondenser`: bipartite vertex expansion and strong
  lossless condensing over any finite field ([Vadhan2012], Theorem 5.34).
* `Cslib.Probability.irreducible_shoupTrinomialPoly`: irreducibility of Shoup's binary polynomial
  lifted to `TrinomialField s` for every prime `r ≥ 5`.
* `Cslib.Probability.pvParamsFor_isStrongLosslessCondenser`: concrete `TrinomialField` strong
  lossless condenser simultaneously for all `k' ≤ k` with `d = O_α(log(n / ε))`,
  `m ≤ (1 + α) * k + d`, and explicit parameter bounds (toward [Vadhan2012], Theorem 6.34, p. 194,
  originally [GuruswamiUmansVadhan2009]; deferred to the downstream TM runtime milestone (#895)).
* `Cslib.Probability.pvCondenserBits_eq_pvCondenserBitString`: bit-for-bit executable agreement.

## References

* [V. Guruswami, C. Umans, S. Vadhan, *Unbalanced expanders and randomness extractors from
  Parvaresh-Vardy codes*][GuruswamiUmansVadhan2009]
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012], Construction 5.21 (p. 145), Theorem 5.34
  (p. 156), Theorem 6.34 (p. 194)
* [V. Shoup, *New algorithms for finding irreducible polynomials over finite fields*][Shoup1990]
* Direct-import infrastructure: `CslibFrontier.Foundations.Combinatorics.Expander.Bipartite`
  (Samuel Schlesinger, Karn Seth), `CslibFrontier.Foundations.FieldTheory.Finite.Trinomial`
  (Renfei Zhou), `CslibFrontier.Probability.KWiseIndependent.Trinomial` (Renfei Zhou),
  `CslibFrontier.Foundations.Data.BitString.Binary` (Samuel Schlesinger, Renfei Zhou),
  `CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupIrreducible`
  (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots`
  (The Tau Ceti contributors, Brandon Weeks, Samuel Schlesinger), and
  `CslibFrontier.Foundations.Data.List.FlatMapPositions` (Erik Demaine).
-/

public section

namespace Cslib.Probability

open Finset Polynomial
open scoped BigOperators NNReal

/-! ### Abstract Parvaresh-Vardy condenser (Vadhan 2012, Construction 5.21) -/

/-- Iterated `h`-th powering modulo `E`: `f_0 = f %ₘ E` and `f_{i+1} = (f_i ^ h) %ₘ E`. -/
@[expose] noncomputable def pvLift {F : Type*} [Field F] (E : F[X]) (h : ℕ) (f : F[X]) :
    ℕ → F[X]
  | 0 => f %ₘ E
  | i + 1 => (pvLift E h f i ^ h) %ₘ E

/-- Zero-th iterate of `pvLift` is `f %ₘ E`. -/
@[simp, scoped grind =] theorem pvLift_zero {F : Type*} [Field F] (E : F[X]) (h : ℕ) (f : F[X]) :
    pvLift E h f 0 = f %ₘ E := rfl

/-- Successor step of `pvLift`: raising to the `h`-th power modulo `E`. -/
@[simp, scoped grind =] theorem pvLift_succ {F : Type*} [Field F] (E : F[X]) (h : ℕ) (f : F[X])
    (i : ℕ) : pvLift E h f (i + 1) = (pvLift E h f i ^ h) %ₘ E := rfl

/-- Every iterate `pvLift E h f i` has degree strictly less than `E.degree`. -/
theorem degree_pvLift_lt {F : Type*} [Field F] {E : F[X]} (hE : E.Monic) (h : ℕ) (f : F[X])
    (i : ℕ) : (pvLift E h f i).degree < E.degree := by
  cases i with
  | zero => exact Polynomial.degree_modByMonic_lt f hE
  | succ i => exact Polynomial.degree_modByMonic_lt _ hE

/-- Every iterate `pvLift E h f i` has `natDegree ≤ E.natDegree - 1`. -/
theorem natDegree_pvLift_le {F : Type*} [Field F] {E : F[X]} (hE : E.Monic)
    (h : ℕ) (f : F[X]) (i : ℕ) :
    (pvLift E h f i).natDegree ≤ E.natDegree - 1 := by
  rcases eq_or_ne (pvLift E h f i) 0 with h0 | hne
  · simp [h0]
  · have hlt := degree_pvLift_lt hE h f i
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hE.ne_zero] at hlt
    have hlt' : (pvLift E h f i).natDegree < E.natDegree := by exact_mod_cast hlt
    omega

/-- In `AdjoinRoot E`, `pvLift E h f i` equals `(AdjoinRoot.mk E f) ^ (h ^ i)`. -/
theorem mk_pvLift {F : Type*} [Field F] (E : F[X]) (h : ℕ) (f : F[X]) (i : ℕ) :
    AdjoinRoot.mk E (pvLift E h f i) = (AdjoinRoot.mk E f) ^ (h ^ i) := by
  have hmod (g : F[X]) : AdjoinRoot.mk E (g %ₘ E) = AdjoinRoot.mk E g := by
    have := congrArg (AdjoinRoot.mk E) (Polynomial.modByMonic_add_div g E)
    simpa [map_add, map_mul, AdjoinRoot.mk_self] using this
  induction i with
  | zero => simp [hmod]
  | succ i ih => rw [pvLift_succ, hmod, map_pow, ih, ← pow_mul, ← pow_succ]

/-- **Parvaresh-Vardy condenser** ([Vadhan2012], Construction 5.21): given `c : Fin r → F` and seed
`y : F`, evaluates `f_i(y)` for `i = 0, ..., m - 1` where
`f_i = pvLift E h (Polynomial.ofCoeffList (List.ofFn c)) i`. -/
@[expose] noncomputable def pvCondenser {F : Type*} [Field F] (E : F[X]) (r h m : ℕ)
    (c : Fin r → F) (y : F) : Fin m → F :=
  fun i => (pvLift E h (Polynomial.ofCoeffList (List.ofFn c)) i.val).eval y

/-- Coordinate evaluation formula for `pvCondenser`. -/
@[simp, scoped grind =]
theorem pvCondenser_apply {F : Type*} [Field F] (E : F[X]) (r h m : ℕ)
    (c : Fin r → F) (y : F) (i : Fin m) :
    pvCondenser E r h m c y i =
      (pvLift E h (Polynomial.ofCoeffList (List.ofFn c)) i.val).eval y := rfl

/-! ### Base-`h` digits and algebraic expansion proof (Vadhan 2012, Theorem 5.34) -/

/-- `ℓ`-th base-`h` digit of `j`. -/
private def pvDigit (h j ℓ : ℕ) : ℕ := (j / h ^ ℓ) % h

private theorem pvDigit_le {h : ℕ} (hh : 1 ≤ h) (j ℓ : ℕ) : pvDigit h j ℓ ≤ h - 1 :=
  Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))

private theorem pvDigit_sum_eq {h : ℕ} (hh : 1 ≤ h) :
    ∀ {m j : ℕ}, j < h ^ m → ∑ ℓ : Fin m, pvDigit h j ℓ.val * h ^ ℓ.val = j
  | 0, j, hj => by simp [show j = 0 by simpa using hj]
  | m + 1, j, hj => by
    rw [Fin.sum_univ_succ]
    have hdiv : j / h < h ^ m := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hj)
    have htail : ∑ ℓ : Fin m, pvDigit h j (ℓ.val + 1) * h ^ (ℓ.val + 1) =
        (∑ ℓ : Fin m, pvDigit h (j / h) ℓ.val * h ^ ℓ.val) * h := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ℓ _ => by
        simp only [pvDigit, pow_succ', ← Nat.div_div_eq_div_mul]
        ring
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    rw [htail, pvDigit_sum_eq hh hdiv, pvDigit, pow_zero, Nat.div_one, mul_comm, Nat.mod_add_div]

/-- Multivariate evaluation `Q(t.1, t.2 0, ..., t.2 (m - 1))` encoded via base-`h` exponents. -/
private noncomputable def pvEvalTuple {F : Type*} [CommSemiring F] {K m : ℕ} (h : ℕ)
    (q : Fin K → F[X]) (t : F × (Fin m → F)) : F :=
  ∑ j : Fin K, (q j).eval t.1 * ∏ ℓ : Fin m, (t.2 ℓ) ^ pvDigit h j.val ℓ.val

/-- Nonzero interpolation polynomial vanishing on any set `T` of size `< A * K` ([Vadhan2012],
proof of Theorem 5.34, Step 1, p. 156). -/
private theorem exists_pvPoly_vanishing {F : Type*} [Field F] {K m A : ℕ} (h : ℕ)
    (T : Finset (F × (Fin m → F))) (hT : #T < A * K) :
    ∃ q : Fin K → F[X], (∃ j, q j ≠ 0) ∧ (∀ j, (q j).degree < A) ∧
      ∀ t ∈ T, pvEvalTuple h q t = 0 := by
  let Φ : (Fin K × Fin A → F) →ₗ[F] (T → F) :=
    { toFun := fun v t =>
        ∑ j : Fin K, (∑ a : Fin A, v (j, a) * t.val.1 ^ a.val) *
          ∏ ℓ : Fin m, (t.val.2 ℓ) ^ pvDigit h j.val ℓ.val
      map_add' := fun u v => funext fun t => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun t => by
        simp [mul_assoc, Finset.mul_sum, Finset.sum_mul] }
  have hfin : Module.finrank F (T → F) < Module.finrank F (Fin K × Fin A → F) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    linarith
  have hker : LinearMap.ker Φ ≠ ⊥ := fun hbot =>
    (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)).not_gt hfin
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨fun j => Polynomial.ofCoeffList (List.ofFn fun a : Fin A => v (j, a)), ?_, fun j => by
      simpa using Polynomial.degree_ofCoeffList_lt (List.ofFn fun a : Fin A => v (j, a)), ?_⟩
  · have ⟨⟨j, a⟩, hja⟩ : ∃ p, v p ≠ 0 := Function.ne_iff.mp hv_ne
    exact ⟨j, fun hj0 => hja (by
      simpa [Polynomial.coeff_ofCoeffList, a.isLt] using congrArg (·.coeff a.val) hj0)⟩
  · intro t ht
    simpa [Φ, pvEvalTuple, Polynomial.eval_ofCoeffList,
      Polynomial.evalCoeffList_eq_sum_range t.1 _ le_rfl, ← Fin.sum_univ_eq_sum_range] using
      congrFun (LinearMap.mem_ker.mp hv_ker) ⟨t, ht⟩

private theorem eval_ne_zero_of_irreducible {F : Type*} [Field F] {E : F[X]}
    (hE_irr : Irreducible E) (hE2 : 2 ≤ E.natDegree) (y : F) : E.eval y ≠ 0 := by
  intro hy
  obtain ⟨u, hu⟩ := (Polynomial.irreducible_X_sub_C y).associated_of_dvd hE_irr
    (Polynomial.dvd_iff_isRoot.mpr hy)
  have hdeg := congrArg Polynomial.natDegree hu
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y) u.ne_zero,
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit] at hdeg
  omega

/-- Peeling common powers of irreducible `E` (`deg E ≥ 2`) preserves vanishing on `T`
([Vadhan2012], proof of Theorem 5.34, Step 1, p. 156). -/
private theorem pvEvalTuple_peel_common_factor {F : Type*} [Field F] {E : F[X]}
    (hE_irr : Irreducible E) (hE2 : 2 ≤ E.natDegree) {K m A : ℕ} (h : ℕ)
    (T : Finset (F × (Fin m → F))) (q : Fin K → F[X]) (hq_ne : ∃ j, q j ≠ 0)
    (hq_deg : ∀ j, (q j).degree < A) (hq_van : ∀ t ∈ T, pvEvalTuple h q t = 0) :
    ∃ q' : Fin K → F[X], (∃ j, ¬ E ∣ q' j) ∧ (∀ j, (q' j).degree < A) ∧
      ∀ t ∈ T, pvEvalTuple h q' t = 0 := by
  induction hN : ∑ j, (q j).natDegree using Nat.strong_induction_on generalizing q with
  | _ N ih =>
    by_cases hnot : ∃ j, ¬ E ∣ q j
    · exact ⟨q, hnot, hq_deg, hq_van⟩
    · push Not at hnot
      choose q₁ hmul' using hnot
      have hmul (j : Fin K) : E * q₁ j = q j := (hmul' j).symm
      have hdeg1_le (j : Fin K) : (q₁ j).degree ≤ (q j).degree := by
        rcases eq_or_ne (q₁ j) 0 with h0 | h1
        · simp [h0]
        · rw [← hmul j, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hE_irr.ne_zero]
          exact le_add_of_nonneg_left (by exact_mod_cast Nat.zero_le _)
      have hnat_lt {j : Fin K} (hj : q j ≠ 0) : (q₁ j).natDegree < (q j).natDegree := by
        have h1 : q₁ j ≠ 0 := fun h0 => hj (by simpa [h0] using (hmul j).symm)
        have := congrArg Polynomial.natDegree (hmul j)
        rw [Polynomial.natDegree_mul hE_irr.ne_zero h1] at this
        omega
      obtain ⟨j₀, hj₀⟩ := hq_ne
      have hsum_lt : ∑ j, (q₁ j).natDegree < N := hN ▸ Finset.sum_lt_sum (fun j _ => by
        rcases eq_or_ne (q j) 0 with h0 | hne'
        · simp [h0, (mul_eq_zero.mp (h0 ▸ hmul j)).resolve_left hE_irr.ne_zero]
        · exact (hnat_lt hne').le) ⟨j₀, Finset.mem_univ _, hnat_lt hj₀⟩
      refine ih _ hsum_lt q₁ ⟨j₀, fun h0 => hj₀ (by simpa [h0] using (hmul j₀).symm)⟩
        (fun j => (hdeg1_le j).trans_lt (hq_deg j)) (fun t ht =>
        (mul_eq_zero.mp ((show pvEvalTuple h q t = E.eval t.1 * pvEvalTuple h q₁ t by
          simp only [pvEvalTuple, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hmul j, Polynomial.eval_mul]
          ring).symm.trans (hq_van t ht))).resolve_left
          (eval_ne_zero_of_irreducible hE_irr hE2 t.1)) rfl

/-- Composing a vanishing `Q` with `pvLift` yields the zero polynomial ([Vadhan2012],
proof of Theorem 5.34, Step 2, p. 156). -/
private theorem pvComposePoly_eq_zero {F : Type*} [Field F] [Fintype F] {E : F[X]}
    (hE_monic : E.Monic) {r K m A h : ℕ} (hh : 1 ≤ h)
    (hA : A + m * (h - 1) * (E.natDegree - 1) ≤ Fintype.card F)
    (q : Fin K → F[X]) (hq_deg : ∀ j, (q j).degree < A) (c : Fin r → F)
    (hvan : ∀ y : F, pvEvalTuple h q (y, pvCondenser E r h m c y) = 0) :
    ∑ j : Fin K,
      q j * ∏ ℓ : Fin m,
        (pvLift E h (Polynomial.ofCoeffList (List.ofFn c)) ℓ.val) ^ pvDigit h j.val ℓ.val = 0 := by
  classical
  set f : F[X] := Polynomial.ofCoeffList (List.ofFn c)
  set P : F[X] := ∑ j : Fin K, q j * ∏ ℓ : Fin m, (pvLift E h f ℓ.val) ^ pvDigit h j.val ℓ.val
  have hP_eval (y : F) : P.eval y = 0 := by
    rw [← Polynomial.coe_evalRingHom]
    simpa only [P, f, pvEvalTuple, pvCondenser, map_sum, map_mul, map_prod, map_pow,
      Polynomial.coe_evalRingHom] using hvan y
  by_contra hP_ne
  have hP_deg : P.natDegree < Fintype.card F := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_).trans_lt
      (Nat.sub_lt Fintype.card_pos one_pos)
    rcases eq_or_ne (q j) 0 with hq0 | hq_ne
    · simp [hq0]
    · have hqj : (q j).natDegree < A := by
        exact_mod_cast Polynomial.degree_eq_natDegree hq_ne ▸ hq_deg j
      have hprod_le :
          (∏ ℓ : Fin m, (pvLift E h f ℓ.val) ^ pvDigit h j.val ℓ.val).natDegree ≤
            m * (h - 1) * (E.natDegree - 1) :=
        (Polynomial.natDegree_prod_le _ _).trans <|
          (Finset.sum_le_sum fun ℓ _ => Polynomial.natDegree_pow_le.trans <|
            Nat.mul_le_mul (pvDigit_le hh j.val ℓ.val)
              (natDegree_pvLift_le hE_monic h f ℓ.val)).trans_eq
            (by simp [mul_assoc])
      exact (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (show (q j).natDegree ≤ A - 1 by omega) hprod_le)).trans (by omega)
  have hcard : Fintype.card F ≤ P.natDegree :=
    ((Finset.card_le_card fun y _ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hP_eval y))).trans
      (Multiset.toFinset_card_le _)).trans (Polynomial.card_roots' P)
  omega

private theorem pvCondenser_vertexExpander_trivial {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {E : F[X]} (hE_monic : E.Monic) {r h m A : ℕ}
    (hr : r ≤ E.natDegree) (hA_le : A ≤ Fintype.card F) {S : Finset (Fin r → F)}
    (htriv : #S ≤ 1 ∨ (E.natDegree = 1 ∧ 1 ≤ m)) :
    A * #S ≤ #(Cslib.Bipartite.neighbors (strongCondenserGraph (pvCondenser E r h m)) S) := by
  have hinj : Set.InjOn (fun p : (Fin r → F) × F => (p.2, pvCondenser E r h m p.1 p.2))
      (S ×ˢ Finset.univ : Finset ((Fin r → F) × F)) := by
    rintro ⟨c₁, y₁⟩ h₁ ⟨c₂, y₂⟩ h₂ heq
    have hy : y₁ = y₂ := congrArg Prod.fst heq
    refine Prod.ext ?_ hy
    rcases htriv with hS1 | ⟨hE1, hm⟩
    · exact Finset.card_le_one.mp hS1 _ (Finset.mem_product.mp h₁).1 _
        (Finset.mem_product.mp h₂).1
    · refine funext fun i => ?_
      have hr1 : r = 1 := Nat.le_antisymm (hr.trans_eq hE1) (Nat.pos_of_ne_zero (Fin.pos i).ne')
      subst hr1
      have heval (c : Fin 1 → F) :
          (pvLift E h (Polynomial.ofCoeffList (List.ofFn c)) 0).eval y₂ = c 0 := by
        rw [pvLift_zero, List.ofFn_succ, List.ofFn_zero, Polynomial.ofCoeffList_singleton,
          (Polynomial.modByMonic_eq_self_iff hE_monic).mpr (by
            rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE1]
            exact Polynomial.degree_C_le.trans_lt (by decide)), Polynomial.eval_C]
      rw [Fin.eq_zero i]
      simpa only [pvCondenser, hy, heval] using congrFun (congrArg Prod.snd heq) ⟨0, hm⟩
  have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le <|
    Finset.card_le_card
      (t := Cslib.Bipartite.neighbors (strongCondenserGraph (pvCondenser E r h m)) S) fun t ht => by
    obtain ⟨⟨c, y⟩, hcy, rfl⟩ := Finset.mem_image.mp ht
    exact Cslib.Bipartite.mem_neighbors.mpr ⟨c, (Finset.mem_product.mp hcy).1, rfl⟩
  rw [Finset.card_product, Finset.card_univ] at hcard
  exact (Nat.mul_le_mul_right #S hA_le).trans (by simpa [mul_comm] using hcard)

/-- **Parvaresh-Vardy vertex expansion** ([Vadhan2012], Theorem 5.34, p. 156; originally
[GuruswamiUmansVadhan2009]): for an irreducible monic polynomial `E : F[X]` with
`r ≤ E.natDegree`, `K ≤ h ^ m`, and `A + m * (h - 1) * (E.natDegree - 1) ≤ |F|`, every left set
`S` of size at most `K` has at least `A * |S|` right neighbors in the strong Parvaresh-Vardy
bipartite graph. -/
theorem pvCondenser_vertexExpander {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : F[X]} (hE_monic : E.Monic) (hE_irr : Irreducible E) {r h m K A : ℕ}
    (hr : r ≤ E.natDegree) (hK : K ≤ h ^ m)
    (hA : A + m * (h - 1) * (E.natDegree - 1) ≤ Fintype.card F) :
    Cslib.Bipartite.IsVertexExpander
      (strongCondenserGraph (pvCondenser E r h m)) K (A : ℝ) := by
  intro S hS_le
  set T := Cslib.Bipartite.neighbors (strongCondenserGraph (pvCondenser E r h m)) S
  suffices hnat : A * #S ≤ #T by exact_mod_cast hnat
  by_cases htriv : #S ≤ 1 ∨ (E.natDegree = 1 ∧ 1 ≤ m)
  · exact pvCondenser_vertexExpander_trivial hE_monic hr (Nat.le_of_add_right_le hA) htriv
  · push Not at htriv
    have hK2 : 2 ≤ h ^ m := htriv.1.trans_le (hS_le.trans hK)
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by simp [hm0] at hK2
    have hh : 1 ≤ h := Nat.pos_of_ne_zero fun h0 => by simp [h0, zero_pow hm.ne'] at hK2
    have hE1 : E.natDegree ≠ 1 := fun h1 => (htriv.2 h1).not_ge hm
    by_contra hlt
    push Not at hlt
    obtain ⟨q₀, hq₀_ne, hq₀_deg, hq₀_van⟩ := exists_pvPoly_vanishing h T hlt
    obtain ⟨q, ⟨j₀, hj₀⟩, hq_deg, hq_van⟩ := pvEvalTuple_peel_common_factor hE_irr
      (Nat.succ_le_of_lt (lt_of_le_of_ne hE_irr.natDegree_pos (Ne.symm hE1))) h T q₀ hq₀_ne
      hq₀_deg hq₀_van
    have : Fact (Irreducible E) := ⟨hE_irr⟩
    set R : (AdjoinRoot E)[X] :=
      Polynomial.ofCoeffList (List.ofFn fun j : Fin #S => AdjoinRoot.mk E (q j))
    have hR_ne : R ≠ 0 := fun h0 => hj₀ <| AdjoinRoot.mk_eq_zero.mp <| by
      simpa [R, Polynomial.coeff_ofCoeffList, j₀.isLt] using congrArg (·.coeff j₀.val) h0
    let emb (c : Fin r → F) : AdjoinRoot E := AdjoinRoot.mk E (Polynomial.ofCoeffList (List.ofFn c))
    have hR_root (c : Fin r → F) (hc : c ∈ S) : R.eval (emb c) = 0 := by
      have hmk := congrArg (AdjoinRoot.mk E) (pvComposePoly_eq_zero hE_monic hh hA q hq_deg c
        fun y => hq_van (y, pvCondenser E r h m c y)
          (Cslib.Bipartite.mem_neighbors.mpr ⟨c, hc, rfl⟩))
      rw [map_zero, map_sum] at hmk
      dsimp only [R, emb]
      rw [← hmk, Polynomial.eval_ofCoeffList, Polynomial.evalCoeffList_eq_sum_range _ _ le_rfl,
        List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow : (∏ ℓ : Fin m, (emb c ^ h ^ ℓ.val) ^ pvDigit h j.val ℓ.val) = emb c ^ j.val := by
        rw [Finset.prod_congr rfl fun ℓ _ => by rw [← pow_mul, mul_comm],
          Finset.prod_pow_eq_pow_sum, pvDigit_sum_eq hh (j.isLt.trans_le (hS_le.trans hK))]
      simp [emb, map_mul, map_prod, map_pow, mk_pvLift, hpow, j.isLt]
    have hmk_inj : Function.Injective emb := by
      intro c₁ c₂ heq
      have hdeg (c : Fin r → F) : (Polynomial.ofCoeffList (List.ofFn c)).degree < (r : WithBot ℕ) :=
        by simpa using Polynomial.degree_ofCoeffList_lt (List.ofFn c)
      refine List.ofFn_injective (Polynomial.ofCoeffList_injective_of_length_eq (by simp)
        (sub_eq_zero.mp (by_contra fun hne =>
          (Polynomial.degree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp
            ((map_sub _ _ _).trans (sub_eq_zero.mpr heq))) hne).not_gt <|
            Polynomial.degree_eq_natDegree hE_monic.ne_zero ▸
              (Polynomial.degree_sub_le _ _).trans_lt
              (max_lt ((hdeg c₁).trans_le (by exact_mod_cast hr))
                ((hdeg c₂).trans_le (by exact_mod_cast hr))))))
    have hcard : #S ≤ R.natDegree :=
      (((Finset.card_image_of_injective S hmk_inj).symm.trans_le
        (Finset.card_le_card fun α hα => by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hα
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr (hR_root c hc)))).trans
        (Multiset.toFinset_card_le _)).trans (Polynomial.card_roots' R)
    exact ((Polynomial.natDegree_lt_iff_degree_lt hR_ne).mpr <| by
      simpa [R] using Polynomial.degree_ofCoeffList_lt
        (List.ofFn fun j : Fin #S => AdjoinRoot.mk E (q j))).not_ge hcard

/-- **Abstract Parvaresh-Vardy strong lossless condenser** ([Vadhan2012], Theorem 5.34 +
Proposition 6.33): whenever `2 ^ k ≤ h ^ m`, `h ≤ |F|`, and
`m * (h - 1) * (E.natDegree - 1) ≤ ε * |F|`, `pvCondenser E r h m` is a strong lossless
`(k, ε)`-condenser. -/
theorem isStrongLosslessCondenser_pvCondenser {F : Type*} [Field F] [Fintype F]
    {E : F[X]} (hE_monic : E.Monic) (hE_irr : Irreducible E) {r h m k : ℕ} {ε : ℝ≥0}
    (hr : r ≤ E.natDegree) (hhF : h ≤ Fintype.card F)
    (hk : 2 ^ k ≤ h ^ m)
    (hε : ((m * (h - 1) * (E.natDegree - 1) : ℕ) : ℝ) ≤ (ε : ℝ) * Fintype.card F) :
    IsStrongLosslessCondenser (pvCondenser E r h m) k ε := by
  classical
  have hcard_out : 2 ^ k ≤ Fintype.card (Fin m → F) := by
    simpa [Fintype.card_fun] using hk.trans (Nat.pow_le_pow_left hhF m)
  refine isStrongLosslessCondenser_of_isVertexExpander hcard_out ?_
  by_cases hε1 : (1 : ℝ) ≤ (ε : ℝ)
  · intro S _
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · push Not at hε1
    have hloss_le : m * (h - 1) * (E.natDegree - 1) ≤ Fintype.card F := by
      exact_mod_cast hε.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hε1.le)
    set A : ℕ := Fintype.card F - m * (h - 1) * (E.natDegree - 1)
    have hA_eq : A + m * (h - 1) * (E.natDegree - 1) = Fintype.card F := Nat.sub_add_cancel hloss_le
    have hV := pvCondenser_vertexExpander hE_monic hE_irr hr hk hA_eq.le
    intro S hS
    have hcast : (A : ℝ) + ((m * (h - 1) * (E.natDegree - 1) : ℕ) : ℝ) = Fintype.card F := by
      exact_mod_cast hA_eq
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (hV S hS)

/-! ### Irreducibility lifting over `TrinomialField` -/

/-- Shoup's deterministic binary irreducible polynomial of degree `r`, lifted to
`TrinomialField s`. -/
@[expose] noncomputable def shoupTrinomialPoly (s r : ℕ) : (TrinomialField s)[X] :=
  (Cslib.polyOfBits (Cslib.AffineDisperser.Li.shoupIrreducibleBits r)).map
    (algebraMap (ZMod 2) (TrinomialField s))

/-- `shoupTrinomialPoly s r` is monic for every odd prime `r`. -/
theorem monic_shoupTrinomialPoly (s : ℕ) {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    (shoupTrinomialPoly s r).Monic :=
  (Cslib.monic_of_ne_zero
    (Cslib.AffineDisperser.Li.irreducible_polyOfBits_shoupIrreducibleBits hr hr3).ne_zero).map _

/-- `shoupTrinomialPoly s r` has degree `r` for every odd prime `r`. -/
theorem natDegree_shoupTrinomialPoly (s : ℕ) {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    (shoupTrinomialPoly s r).natDegree = r := by
  rw [shoupTrinomialPoly,
    Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) (TrinomialField s)).injective,
    (Cslib.AffineDisperser.Li.shoupIrreducibleBits_spec hr hr3).2.1]

/-- **`shoupTrinomialPoly s r` is irreducible over `TrinomialField s`** for every prime `r ≥ 5`
and every `s : ℕ`, since `gcd(r, 2 * 3 ^ s) = 1`. -/
theorem irreducible_shoupTrinomialPoly (s : ℕ) {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) :
    Irreducible (shoupTrinomialPoly s r) := by
  have hcop : Nat.Coprime r (2 * 3 ^ s) := by
    refine hr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    rcases hr.dvd_mul.mp hdvd with h2 | h3s
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h3s)
      omega
  have hspec := Cslib.AffineDisperser.Li.shoupIrreducibleBits_spec hr (by omega)
  refine Cslib.irreducible_map_of_coprime_finrank hspec.1 ?_
  rw [hspec.2.1, TrinomialField.finrank]
  exact hcop

/-! ### Concrete `TrinomialField` Parvaresh-Vardy condenser (Vadhan 2012, Theorem 6.34) -/

/-- Parameter bundle for the explicit `TrinomialField` Parvaresh-Vardy bit-string condenser. -/
structure PVTrinomialParams where
  /-- Input bit-length `n`. -/
  inLen : ℕ
  /-- Trinomial field level `s` (seed length `2 * 3 ^ s`, field size `2 ^ (2 * 3 ^ s)`). -/
  fieldLevel : ℕ
  /-- Prime degree `r ≥ 5` of the lifted Shoup irreducible modulus. -/
  polyDeg : ℕ
  /-- Log base 2 of the power-raising parameter `h = 2 ^ powerBits`. -/
  powerBits : ℕ
  /-- Number of output field elements `m`. -/
  outCoords : ℕ

namespace PVTrinomialParams

/-- Seed length in bits (`2 * 3 ^ fieldLevel`). -/
abbrev seedLen (p : PVTrinomialParams) : ℕ := 2 * 3 ^ p.fieldLevel

/-- Output length in bits (`outCoords * seedLen`). -/
abbrev outBitLen (p : PVTrinomialParams) : ℕ := p.outCoords * p.seedLen

/-- Power-raising exponent `h = 2 ^ powerBits`. -/
abbrev powerBase (p : PVTrinomialParams) : ℕ := 2 ^ p.powerBits

/-- `0 < p.seedLen` for all parameters. -/
@[scoped grind <=]
theorem seedLen_pos (p : PVTrinomialParams) : 0 < p.seedLen := by positivity

end PVTrinomialParams

private def pvChunk (s r n : ℕ) (x : BitString n) (i : Fin r) : BitString (2 * 3 ^ s) :=
  fun j =>
    if h : i.val * (2 * 3 ^ s) + j.val < n then x ⟨i.val * (2 * 3 ^ s) + j.val, h⟩ else false

private noncomputable def pvCoeffs (s r n : ℕ) (x : BitString n) : Fin r → TrinomialField s :=
  fun i => (TrinomialField.equivBits s).symm (pvChunk s r n x i)

private theorem pvCoeffs_injective {s r n : ℕ} (hn : n ≤ r * (2 * 3 ^ s)) :
    Function.Injective (pvCoeffs s r n) := by
  intro x y hxy
  funext idx
  set w := 2 * 3 ^ s
  have hi_lt : idx.val / w < r := Nat.div_lt_of_lt_mul (mul_comm w r ▸ idx.isLt.trans_le hn)
  have hj_lt : idx.val % w < w := Nat.mod_lt idx.val (by positivity)
  have heq := congrArg
    (fun f => TrinomialField.equivBits s (f ⟨idx.val / w, hi_lt⟩) ⟨idx.val % w, hj_lt⟩) hxy
  simp only [pvCoeffs, AddEquiv.apply_symm_apply] at heq
  have hdiv : idx.val / w * w + idx.val % w = idx.val :=
    (congrArg (· + idx.val % w) (mul_comm _ _)).trans (Nat.div_add_mod idx.val w)
  simpa [pvChunk, w, hdiv, idx.isLt] using heq

private noncomputable def pvPackOut (s m : ℕ) :
    (Fin m → TrinomialField s) ≃ BitString (m * (2 * 3 ^ s)) :=
  (Equiv.piCongrRight fun _ => (TrinomialField.equivBits s).toEquiv).trans
    ((Equiv.curry (Fin m) (Fin (2 * 3 ^ s)) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))

/-- Bit-string Parvaresh-Vardy condenser over `TrinomialField p.fieldLevel` using
`shoupTrinomialPoly p.fieldLevel p.polyDeg`. -/
noncomputable def pvCondenserBitString (p : PVTrinomialParams)
    (x : BitString p.inLen) (y : BitString p.seedLen) : BitString p.outBitLen :=
  pvPackOut p.fieldLevel p.outCoords <|
    pvCondenser (shoupTrinomialPoly p.fieldLevel p.polyDeg) p.polyDeg p.powerBase p.outCoords
      (pvCoeffs p.fieldLevel p.polyDeg p.inLen x)
      ((TrinomialField.equivBits p.fieldLevel).symm y)

/-- Bit-level specification of `pvCondenserBitString` at `finProdFinEquiv (i, j)`. -/
theorem pvCondenserBitString_apply (p : PVTrinomialParams) (x : BitString p.inLen)
    (y : BitString p.seedLen) (i : Fin p.outCoords) (j : Fin p.seedLen) :
    pvCondenserBitString p x y (finProdFinEquiv (i, j)) =
      TrinomialField.equivBits p.fieldLevel
        (pvCondenser (shoupTrinomialPoly p.fieldLevel p.polyDeg) p.polyDeg p.powerBase p.outCoords
          (fun t : Fin p.polyDeg => (TrinomialField.equivBits p.fieldLevel).symm fun b =>
            if h : t.val * p.seedLen + b.val < p.inLen then x ⟨t.val * p.seedLen + b.val, h⟩
            else false)
          ((TrinomialField.equivBits p.fieldLevel).symm y) i) j := by
  simp only [pvCondenserBitString, pvPackOut, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-- Strong lossless condenser theorem for `pvCondenserBitString` under explicit parameter
inequalities. -/
theorem isStrongLosslessCondenser_pvCondenserBitString (p : PVTrinomialParams) {k : ℕ} {ε : ℝ≥0}
    (hr : p.polyDeg.Prime) (hr5 : 5 ≤ p.polyDeg)
    (hn : p.inLen ≤ p.polyDeg * p.seedLen)
    (hb : p.powerBits ≤ p.seedLen)
    (hk : k ≤ p.powerBits * p.outCoords)
    (hε : ((p.outCoords * (p.powerBase - 1) * (p.polyDeg - 1) : ℕ) : ℝ) ≤
      (ε : ℝ) * (2 ^ p.seedLen : ℕ)) :
    IsStrongLosslessCondenser (pvCondenserBitString p) k ε := by
  have hE_deg := natDegree_shoupTrinomialPoly p.fieldLevel hr (by omega)
  have hpowF : p.powerBase ≤ Fintype.card (TrinomialField p.fieldLevel) := by
    simpa [TrinomialField.card] using Nat.pow_le_pow_right two_pos hb
  have hk_pow : 2 ^ k ≤ p.powerBase ^ p.outCoords := by
    simpa [PVTrinomialParams.powerBase, ← pow_mul] using Nat.pow_le_pow_right two_pos hk
  have hcond := isStrongLosslessCondenser_pvCondenser (k := k)
    (E := shoupTrinomialPoly p.fieldLevel p.polyDeg) (monic_shoupTrinomialPoly _ hr (by omega))
    (irreducible_shoupTrinomialPoly _ hr hr5) (r := p.polyDeg) hE_deg.ge
    hpowF hk_pow (by simpa only [hE_deg, TrinomialField.card] using hε)
  exact IsStrongCondenser.comp_equiv hcond (pvCoeffs p.fieldLevel p.polyDeg p.inLen)
    (pvCoeffs_injective hn) (TrinomialField.equivBits p.fieldLevel).symm.toEquiv
    (pvPackOut p.fieldLevel p.outCoords)

private def pvPrimeDeg (N₀ : ℕ) : ℕ :=
  (((List.range N₀).map fun i => N₀ + 1 + i).find? Nat.Prime).getD (2 * N₀)

private theorem pvPrimeDeg_spec {N₀ : ℕ} (hN : 1 ≤ N₀) :
    (pvPrimeDeg N₀).Prime ∧ N₀ < pvPrimeDeg N₀ ∧ pvPrimeDeg N₀ ≤ 2 * N₀ := by
  obtain ⟨q, hqp, hNq, hq2N⟩ := Nat.exists_prime_lt_and_le_two_mul N₀ (by omega)
  dsimp only [pvPrimeDeg]
  cases hfind : ((List.range N₀).map fun i => N₀ + 1 + i).find? Nat.Prime with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind q (List.mem_map.mpr
      ⟨q - (N₀ + 1), List.mem_range.mpr (by omega), by omega⟩)) (by simp [hqp])
  | some p =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
    have := List.mem_range.mp hi
    dsimp only [Option.getD]
    exact ⟨by simpa using List.find?_some hfind, by omega, by omega⟩

/-- Concrete parameter selection for the `TrinomialField` Parvaresh-Vardy strong lossless
condenser (an intermediate step toward [Vadhan2012], Theorem 6.34, p. 194, originally
[GuruswamiUmansVadhan2009]; `noncomputable` via `Real.logb`, with polynomial-time parameter and
evaluation certification deferred to the downstream TM runtime milestone (#895)). -/
noncomputable def pvParamsFor (α : ℝ) (n k : ℕ) (ε : ℝ≥0) : PVTrinomialParams :=
  let L : ℝ := Real.logb 2 (((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (ε : ℝ))
  let M : ℕ := Nat.ceil (((1 + α) / α) * (L + 1)) + 1
  let s : ℕ := trinomialStepAux M
  let w : ℕ := 2 * 3 ^ s
  let b : ℕ := Nat.ceil ((w : ℝ) / (1 + α))
  let r : ℕ := pvPrimeDeg (max 4 (n / w))
  let m : ℕ := max 1 ((k + b - 1) / b)
  ⟨n, s, r, b, m⟩

/-- Input bit-length of `pvParamsFor α n k ε`. -/
@[simp, scoped grind =]
theorem pvParamsFor_inLen (α : ℝ) (n k : ℕ) (ε : ℝ≥0) : (pvParamsFor α n k ε).inLen = n := by rfl

/-- Power-raising bit-width `powerBits` of `pvParamsFor α n k ε`. -/
theorem pvParamsFor_powerBits (α : ℝ) (n k : ℕ) (ε : ℝ≥0) :
    (pvParamsFor α n k ε).powerBits =
      Nat.ceil (((pvParamsFor α n k ε).seedLen : ℝ) / (1 + α)) := by rfl

/-- Output coordinate count `outCoords` of `pvParamsFor α n k ε`. -/
theorem pvParamsFor_outCoords (α : ℝ) (n k : ℕ) (ε : ℝ≥0) :
    (pvParamsFor α n k ε).outCoords =
      max 1 ((k + (pvParamsFor α n k ε).powerBits - 1) / (pvParamsFor α n k ε).powerBits) := by rfl

/-- Upper bound `polyDeg ≤ 2 * n + 8` on the Shoup prime degree chosen by `pvParamsFor`. -/
theorem pvParamsFor_polyDeg_le (α : ℝ) (n k : ℕ) (ε : ℝ≥0) :
    (pvParamsFor α n k ε).polyDeg ≤ 2 * n + 8 := by
  have hr := (pvPrimeDeg_spec (show 1 ≤ max 4 (n / (pvParamsFor α n k ε).seedLen) by omega)).2.2
  have hmax : max 4 (n / (pvParamsFor α n k ε).seedLen) ≤ n + 4 :=
    max_le (by omega) ((Nat.div_le_self n _).trans (Nat.le_add_right n 4))
  exact hr.trans (by omega)

/-- Input bit-length fits in `polyDeg` field-element chunks: `p.inLen ≤ p.polyDeg * p.seedLen`. -/
theorem pvParamsFor_inLen_le (α : ℝ) (n k : ℕ) (ε : ℝ≥0) :
    (pvParamsFor α n k ε).inLen ≤
      (pvParamsFor α n k ε).polyDeg * (pvParamsFor α n k ε).seedLen := by
  let p := pvParamsFor α n k ε
  have h2 : (n / p.seedLen + 1) * p.seedLen ≤ p.polyDeg * p.seedLen :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ((le_max_right 4 _).trans_lt
      (pvPrimeDeg_spec (show 1 ≤ max 4 (n / p.seedLen) by omega)).2.1))
  rw [Nat.add_mul, one_mul] at h2
  exact (Nat.lt_div_mul_add (a := n) p.seedLen_pos).le.trans h2

/-- For `0 ≤ α`, `powerBits ≤ seedLen` for `pvParamsFor α n k ε`. -/
theorem pvParamsFor_powerBits_le_seedLen {α : ℝ} (hα : 0 ≤ α) (n k : ℕ) (ε : ℝ≥0) :
    (pvParamsFor α n k ε).powerBits ≤ (pvParamsFor α n k ε).seedLen :=
  Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (by linarith))

private theorem pvParamsFor_one_le_powerBits {α : ℝ} (hα : -1 < α) (n k : ℕ) (ε : ℝ≥0) :
    1 ≤ (pvParamsFor α n k ε).powerBits := by
  have hb : ((pvParamsFor α n k ε).seedLen : ℝ) / (1 + α) ≤ (pvParamsFor α n k ε).powerBits :=
    Nat.le_ceil _
  exact_mod_cast (div_pos (Nat.cast_pos.mpr (pvParamsFor α n k ε).seedLen_pos)
    (by linarith)).trans_le hb

/-- Upper bound `outCoords ≤ k + 1` for `pvParamsFor α n k ε`. -/
theorem pvParamsFor_outCoords_le (α : ℝ) (n k : ℕ) (ε : ℝ≥0) :
    (pvParamsFor α n k ε).outCoords ≤ k + 1 := by
  rw [pvParamsFor_outCoords]
  rcases Nat.eq_zero_or_pos (pvParamsFor α n k ε).powerBits with hb0 | hb
  · simp [hb0]
  · refine max_le (by omega) (Nat.div_le_of_le_mul ?_)
    have hkb : k ≤ (pvParamsFor α n k ε).powerBits * k := Nat.le_mul_of_pos_left k hb
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Seed-length upper bound for `pvParamsFor α n k ε`: `O_α(log (n / ε))`. -/
theorem pvParamsFor_seedLen_le {α : ℝ} (hα : 0 < α) {n k : ℕ} (hn : 1 ≤ n)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((pvParamsFor α n k ε).seedLen : ℝ) ≤
      6 * ((1 + α) / α) * (Real.logb 2 ((n : ℝ) / (ε : ℝ)) + 3) + 6 := by
  set L : ℝ := Real.logb 2 (((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (ε : ℝ))
  set M : ℕ := Nat.ceil (((1 + α) / α) * (L + 1)) + 1
  have hε0' : (0 : ℝ) < (ε : ℝ) := hε0
  have hε1' : (ε : ℝ) ≤ 1 := hε1
  have hL0 : 0 ≤ L := Real.logb_nonneg one_lt_two <| (one_le_div hε0').mpr <|
    hε1'.trans (by exact_mod_cast (show 1 ≤ (2 * n + 8) * (n + 1) by nlinarith))
  have hprod : ((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (ε : ℝ) ≤
      (2 : ℝ) ^ (5 : ℕ) * (((n : ℝ) / (ε : ℝ)) ^ 2) := by
    have hnumR : ((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 32 * (n : ℝ) ^ 2 := by
      push_cast
      nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    have hsq : (n : ℝ) ^ 2 / (ε : ℝ) ≤ ((n : ℝ) / (ε : ℝ)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hε0' (pow_pos hε0' 2)]
      nlinarith [sq_nonneg (n : ℝ), show (ε : ℝ) ^ 2 ≤ (ε : ℝ) by nlinarith]
    exact (div_le_div_of_nonneg_right hnumR hε0'.le).trans
      ((by ring : 32 * (n : ℝ) ^ 2 / (ε : ℝ) = (2 : ℝ) ^ (5 : ℕ) * ((n : ℝ) ^ 2 / (ε : ℝ))).le.trans
        (by gcongr))
  have hlog_le : L ≤ 2 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) + 5 := by
    have hle := Real.logb_le_logb_of_le one_lt_two (by positivity) hprod
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_two_pow, Real.logb_pow] at hle
    linarith
  have hw_3M : ((pvParamsFor α n k ε).seedLen : ℝ) ≤ 3 * (M : ℝ) := by
    have hM1 : max M 1 = M := max_eq_left (Nat.succ_le_succ (Nat.zero_le _))
    exact_mod_cast hM1 ▸ two_mul_three_pow_trinomialStepAux_le M
  have hM_lt : (M : ℝ) < ((1 + α) / α) * (L + 1) + 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((1 + α) / α) * (L + 1) by positivity)
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  nlinarith [show (0 : ℝ) < (1 + α) / α by positivity]

/-- Output-length upper bound for `pvParamsFor α n k ε`: `m ≤ (1 + α) * k + d` whenever `-1 ≤ α`. -/
theorem pvParamsFor_outBitLen_le {α : ℝ} (hα : -1 ≤ α) (n k : ℕ) (ε : ℝ≥0) :
    ((pvParamsFor α n k ε).outBitLen : ℝ) ≤
      (1 + α) * (k : ℝ) + ((pvParamsFor α n k ε).seedLen : ℝ) := by
  let p := pvParamsFor α n k ε
  rcases eq_or_lt_of_le hα with rfl | hα_gt
  · have hb0 : (pvParamsFor (-1) n k ε).powerBits = 0 := by simp [pvParamsFor_powerBits]
    have hm1 : (pvParamsFor (-1) n k ε).outCoords = 1 := by simp [pvParamsFor_outCoords, hb0]
    simp [PVTrinomialParams.outBitLen, hm1]
  have hb_pos : 1 ≤ p.powerBits := pvParamsFor_one_le_powerBits hα_gt n k ε
  have hm_ge : 1 ≤ p.outCoords := le_max_left 1 _
  have hbm : p.powerBits * (p.outCoords - 1) ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [pvParamsFor_outCoords, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hb_pos one_pos),
        max_eq_left (Nat.zero_le 1)]
      simp
    · rw [pvParamsFor_outCoords, show k + p.powerBits - 1 = k - 1 + p.powerBits by omega,
        Nat.add_div_right _ hb_pos, max_eq_right (Nat.le_add_left 1 _), Nat.add_sub_cancel]
      exact (Nat.mul_div_le (k - 1) p.powerBits).trans (Nat.sub_le k 1)
  have hbmR : (p.powerBits : ℝ) * ((p.outCoords - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hbm
  have hb_ge : (p.seedLen : ℝ) / (1 + α) ≤ (p.powerBits : ℝ) := Nat.le_ceil _
  have hw_le : (p.seedLen : ℝ) ≤ (1 + α) * (p.powerBits : ℝ) := by
    linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < 1 + α)).mp hb_ge]
  change ((p.outCoords * p.seedLen : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, show (p.outCoords : ℝ) = ((p.outCoords - 1 : ℕ) : ℝ) + 1 by
    rw [Nat.cast_sub hm_ge, Nat.cast_one]
    ring, add_mul, one_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) (p.outCoords - 1)]

private theorem pvParamsFor_gap_gt {α : ℝ} (hα : 0 < α) (n k : ℕ) (ε : ℝ≥0) :
    Real.logb 2 (((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (ε : ℝ)) <
      ((pvParamsFor α n k ε).seedLen : ℝ) - ((pvParamsFor α n k ε).powerBits : ℝ) := by
  let p := pvParamsFor α n k ε
  let L : ℝ := Real.logb 2 (((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (ε : ℝ))
  have hb_lt : (p.powerBits : ℝ) < (p.seedLen : ℝ) / (1 + α) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hw_real : ((1 + α) / α) * (L + 1) + 1 ≤ (p.seedLen : ℝ) := by
    have h2 : ((Nat.ceil (((1 + α) / α) * (L + 1)) + 1 : ℕ) : ℝ) ≤ (p.seedLen : ℝ) := by
      exact_mod_cast le_two_mul_three_pow_trinomialStepAux _
    simp only [Nat.cast_add, Nat.cast_one] at h2
    linarith [Nat.le_ceil (((1 + α) / α) * (L + 1))]
  have h1 := mul_le_mul_of_nonneg_left hw_real (show (0 : ℝ) ≤ α / (1 + α) by positivity)
  have hcoef : (α / (1 + α)) * (p.seedLen : ℝ) = (p.seedLen : ℝ) - (p.seedLen : ℝ) / (1 + α) := by
    field_simp
    ring
  have h2 : (α / (1 + α)) * (((1 + α) / α) * (L + 1) + 1) = L + 1 + α / (1 + α) := by field_simp
  linarith [div_pos hα (by linarith : 0 < 1 + α)]

/-- **Concrete `TrinomialField` Parvaresh-Vardy strong lossless condenser** (toward [Vadhan2012],
Theorem 6.34, p. 194, originally [GuruswamiUmansVadhan2009]; TM polytime certification of
`pvCondenserBits` is deferred to the downstream TM runtime milestone (#895)): for `α > 0`, `n ≥ 1`,
`k ≤ n`, `0 < ε ≤ 1`, `p = pvParamsFor α n k ε` gives a strong lossless `(k', ε)`-condenser for all
`k' ≤ k`, with `polyDeg ≤ 2 * n + 8`, `powerBits ≤ seedLen`, `outCoords ≤ n + 1`,
`d ≤ 6 * ((1 + α) / α) * (log₂ (n / ε) + 3) + 6`, and `m ≤ (1 + α) * k + d`. -/
theorem pvParamsFor_isStrongLosslessCondenser {α : ℝ} (hα : 0 < α)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let p := pvParamsFor α n k ε
    p.inLen = n ∧ p.polyDeg.Prime ∧ 5 ≤ p.polyDeg ∧ p.polyDeg ≤ 2 * n + 8 ∧
      p.powerBits ≤ p.seedLen ∧ p.outCoords ≤ n + 1 ∧
      (∀ k' ≤ k, IsStrongLosslessCondenser (pvCondenserBitString p) k' ε) ∧
      (p.seedLen : ℝ) ≤ 6 * ((1 + α) / α) * (Real.logb 2 ((n : ℝ) / (ε : ℝ)) + 3) + 6 ∧
      (p.outBitLen : ℝ) ≤ (1 + α) * (k : ℝ) + (p.seedLen : ℝ) := by
  let p := pvParamsFor α n k ε
  let L : ℝ := Real.logb 2 (((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (ε : ℝ))
  have hε0' : (0 : ℝ) < (ε : ℝ) := hε0
  have hb_pos : 1 ≤ p.powerBits := pvParamsFor_one_le_powerBits (by linarith) n k ε
  have hb_le_w : p.powerBits ≤ p.seedLen := pvParamsFor_powerBits_le_seedLen hα.le n k ε
  have hwb_gt : L < (p.seedLen : ℝ) - (p.powerBits : ℝ) := pvParamsFor_gap_gt hα n k ε
  obtain ⟨hr_prime, hr_gt, _⟩ := pvPrimeDeg_spec (show 1 ≤ max 4 (n / p.seedLen) by omega)
  have hr5 : 5 ≤ p.polyDeg := Nat.succ_le_of_lt ((le_max_left 4 _).trans_lt hr_gt)
  have hr_ub : p.polyDeg ≤ 2 * n + 8 := pvParamsFor_polyDeg_le α n k ε
  have hm_le : p.outCoords ≤ n + 1 :=
    (pvParamsFor_outCoords_le α n k ε).trans (Nat.add_le_add_right hk 1)
  have hk_le_bm : k ≤ p.powerBits * p.outCoords := by
    have := Nat.div_add_mod (k + p.powerBits - 1) p.powerBits
    have := Nat.mod_lt (k + p.powerBits - 1) hb_pos
    exact (by omega : k ≤ p.powerBits * ((k + p.powerBits - 1) / p.powerBits)).trans
      (Nat.mul_le_mul_left _ (le_max_right 1 _))
  have hε_bound : ((p.outCoords * (p.powerBase - 1) * (p.polyDeg - 1) : ℕ) : ℝ) ≤
      (ε : ℝ) * (2 ^ p.seedLen : ℕ) := by
    have hrpow : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ ((p.seedLen - p.powerBits : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        ((Nat.cast_sub (R := ℝ) hb_le_w).symm ▸ hwb_gt.le)
    rw [Real.rpow_logb two_pos one_lt_two.ne' (by positivity), Real.rpow_natCast] at hrpow
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε0').mp hrpow)
      (pow_nonneg zero_le_two p.powerBits)
    have hpow : (2 : ℝ) ^ (p.seedLen - p.powerBits) * (ε : ℝ) * (2 : ℝ) ^ p.powerBits =
        (ε : ℝ) * (2 : ℝ) ^ p.seedLen := by
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hb_le_w, mul_comm]
    have hcast : ((p.outCoords * (p.powerBase - 1) * (p.polyDeg - 1) : ℕ) : ℝ) ≤
        ((2 * n + 8 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ p.powerBits := by
      exact_mod_cast (show p.outCoords * (p.powerBase - 1) * (p.polyDeg - 1) ≤
        (2 * n + 8) * (n + 1) * 2 ^ p.powerBits by
        linarith [Nat.mul_le_mul (Nat.mul_le_mul hm_le (Nat.sub_le (2 ^ p.powerBits) 1))
          ((Nat.sub_le _ 1).trans hr_ub)])
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  exact ⟨rfl, hr_prime, hr5, hr_ub, hb_le_w, hm_le,
    fun k' hk' => isStrongLosslessCondenser_pvCondenserBitString p hr_prime hr5
      (pvParamsFor_inLen_le α n k ε) hb_le_w (hk'.trans hk_le_bm) hε_bound,
    pvParamsFor_seedLen_le hα hn hε0 hε1, pvParamsFor_outBitLen_le (by linarith) n k ε⟩

/-! ### Computable bit-level Parvaresh-Vardy condenser over `TrinomialField` -/

/-- Interpret a list of `TrinomialField s` codes as a univariate polynomial. -/
@[expose] noncomputable def polyOfTrinomialCodes (s : ℕ) (cs : List ℕ) : (TrinomialField s)[X] :=
  Polynomial.ofCoeffList (cs.map fun c => AdjoinRoot.mk (trinomial s) (polyOfCode c))

/-- The `j`-th coefficient of `polyOfTrinomialCodes s cs` is the `j`-th field code for
`j < cs.length` and `0` otherwise. -/
theorem coeff_polyOfTrinomialCodes (s : ℕ) (cs : List ℕ) (j : ℕ) :
    (polyOfTrinomialCodes s cs).coeff j =
      if h : j < cs.length then AdjoinRoot.mk (trinomial s) (polyOfCode cs[j]) else 0 := by
  rw [polyOfTrinomialCodes, Polynomial.coeff_ofCoeffList]
  by_cases hj : j < cs.length
  · simp [hj]
  · rw [dite_eq_right hj, List.getD_eq_default _ _ (by simpa using not_lt.mp hj)]

/-- `polyOfTrinomialCodes s cs` has degree strictly less than `cs.length`. -/
theorem degree_polyOfTrinomialCodes_lt (s : ℕ) (cs : List ℕ) :
    (polyOfTrinomialCodes s cs).degree < cs.length := by
  simpa [polyOfTrinomialCodes] using
    Polynomial.degree_ofCoeffList_lt (cs.map fun c => AdjoinRoot.mk (trinomial s) (polyOfCode c))

/-- Coefficientwise addition of `TrinomialField s` polynomials represented as code lists. -/
@[expose] def trinomialPolyAdd (a b : List ℕ) : List ℕ := List.zipWith (· ^^^ ·) a b

/-- Scalar multiplication of a `TrinomialField s` polynomial code list by a field code `c`. -/
@[expose] def trinomialPolyScale (s : ℕ) (c : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => reduceTrinomialCode s (clmul c x)

/-- Multiply a degree-`< r` code list by `X` modulo the monic binary polynomial `eBits` in a
single `O(r)` `List.zipWith` pass. -/
@[expose] def trinomialPolyMulXMod (r : ℕ) (eBits : List Bool) (a : List ℕ) : List ℕ :=
  let top := a.getD (r - 1) 0
  let shifted := (0 :: a).take r
  let padded := shifted ++ List.replicate (r - shifted.length) 0
  List.zipWith (fun x b => if b then x ^^^ top else x) padded
    (eBits.take r ++ List.replicate (r - eBits.length) false)

/-- `trinomialPolyMulXMod r eBits a` always has length `r`. -/
@[simp, scoped grind =]
theorem length_trinomialPolyMulXMod (r : ℕ) (eBits : List Bool) (a : List ℕ) :
    (trinomialPolyMulXMod r eBits a).length = r := by
  simp only [trinomialPolyMulXMod, List.length_zipWith, List.length_append, List.length_take,
    List.length_cons, List.length_replicate]
  omega

private theorem getElem_trinomialPolyMulXMod (r : ℕ) (eBits : List Bool) (a : List ℕ)
    {i : ℕ} (hi : i < (trinomialPolyMulXMod r eBits a).length) :
    (trinomialPolyMulXMod r eBits a)[i] =
      let shifted := if i = 0 then 0 else a.getD (i - 1) 0
      if eBits.getD i false then shifted ^^^ a.getD (r - 1) 0 else shifted := by
  have hir : i < r := length_trinomialPolyMulXMod r eBits a ▸ hi
  simp only [trinomialPolyMulXMod, List.getElem_zipWith]
  have hpad : (((0 :: a).take r ++ List.replicate (r - ((0 :: a).take r).length) 0)[i]'(by
      simp only [List.length_append, List.length_take, List.length_cons, List.length_replicate]
      omega)) = if i = 0 then 0 else a.getD (i - 1) 0 := by
    by_cases h1 : i < ((0 :: a).take r).length
    · rw [List.getElem_append_left h1, List.getElem_take]
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j < a.length := by
          simp only [List.length_take, List.length_cons] at h1
          omega
        simp [hj]
    · rw [List.getElem_append_right (not_lt.mp h1), List.getElem_replicate]
      cases i with
      | zero =>
        simp only [List.length_take, List.length_cons] at h1
        omega
      | succ j =>
        have hj : a.length ≤ j := by
          simp only [List.length_take, List.length_cons] at h1
          omega
        simp [List.getElem?_eq_none hj]
  have he : ((eBits.take r ++ List.replicate (r - eBits.length) false)[i]'(by
      simp only [List.length_append, List.length_take, List.length_replicate]
      omega)) = eBits.getD i false := by
    by_cases h1 : i < (eBits.take r).length
    · have hi_e : i < eBits.length := by
        simp only [List.length_take] at h1
        omega
      rw [List.getElem_append_left h1, List.getElem_take, List.getD_eq_getElem _ _ hi_e]
    · have hi_e : eBits.length ≤ i := by
        simp only [List.length_take] at h1
        omega
      rw [List.getElem_append_right (not_lt.mp h1), List.getElem_replicate,
        List.getD_eq_default _ _ hi_e]
  rw [hpad, he]

/-- Multiply two degree-`< r` polynomial code lists over `TrinomialField s` modulo `eBits`. -/
@[expose] def trinomialPolyMulMod (s r : ℕ) (eBits : List Bool) (a b : List ℕ) : List ℕ :=
  b.foldr (fun bi acc =>
    trinomialPolyAdd (trinomialPolyScale s bi a) (trinomialPolyMulXMod r eBits acc))
    (List.replicate r 0)

/-- Repeated squaring `b` times modulo `eBits` (computes `a ^ (2 ^ b) mod eBits`). -/
@[expose] def trinomialPolyIterSqMod (s r : ℕ) (eBits : List Bool) (b : ℕ) (a : List ℕ) : List ℕ :=
  (fun cur => trinomialPolyMulMod s r eBits cur cur)^[b] a

/-- Auxiliary recursion emitting `m` consecutive `TrinomialField s` evaluations under `step`. -/
@[expose] def pvCondenserBitsAux (s aCode : ℕ) (step : List ℕ → List ℕ) :
    ℕ → List ℕ → List Bool
  | 0, _ => []
  | m + 1, cur =>
    BitString.lowBits (2 * 3 ^ s) (trinomialHorner s cur aCode) ++
      pvCondenserBitsAux s aCode step m (step cur)

/-- Executable bit-level Parvaresh-Vardy condenser over `TrinomialField p.fieldLevel`. -/
@[expose] def pvCondenserBits (p : PVTrinomialParams) (xBits yBits : List Bool) : List Bool :=
  let w := p.seedLen
  let eBits := Cslib.AffineDisperser.Li.shoupIrreducibleBits p.polyDeg
  let f0 := bitListToCodes w p.polyDeg xBits
  let aCode := BitString.lsbValue (yBits.take w)
  let step := trinomialPolyIterSqMod p.fieldLevel p.polyDeg eBits p.powerBits
  pvCondenserBitsAux p.fieldLevel aCode step p.outCoords f0

/-- Semantic correctness of `trinomialPolyAdd`. -/
theorem polyOfTrinomialCodes_add (s : ℕ) {a b : List ℕ} (hab : a.length = b.length) :
    polyOfTrinomialCodes s (trinomialPolyAdd a b) =
      polyOfTrinomialCodes s a + polyOfTrinomialCodes s b := by
  ext j
  rw [Polynomial.coeff_add, coeff_polyOfTrinomialCodes, coeff_polyOfTrinomialCodes,
    coeff_polyOfTrinomialCodes]
  have hlen : (trinomialPolyAdd a b).length = a.length := by simp [trinomialPolyAdd, hab]
  by_cases hj : j < a.length
  · rw [dite_eq_left (hlen ▸ hj), dite_eq_left hj, dite_eq_left (hab ▸ hj)]
    simp [trinomialPolyAdd, polyOfCode_xor, map_add]
  · simp [dite_eq_right (hlen ▸ hj), dite_eq_right hj, dite_eq_right (hab ▸ hj)]

/-- Semantic correctness of `trinomialHorner` on `polyOfTrinomialCodes`. -/
theorem eval_polyOfTrinomialCodes (s : ℕ) (cs : List ℕ) (a : ℕ) :
    (polyOfTrinomialCodes s cs).eval (AdjoinRoot.mk (trinomial s) (polyOfCode a)) =
      AdjoinRoot.mk (trinomial s) (polyOfCode (trinomialHorner s cs a)) := by
  rw [mk_polyOfCode_trinomialHorner, polyOfTrinomialCodes, Polynomial.eval_ofCoeffList,
    Polynomial.evalCoeffList_map_eq_sum_range _ 0 (by simp) _ _ le_rfl,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]

/-- Semantic correctness of `trinomialPolyScale`. -/
theorem polyOfTrinomialCodes_scale (s c : ℕ) (a : List ℕ) :
    polyOfTrinomialCodes s (trinomialPolyScale s c a) =
      C (AdjoinRoot.mk (trinomial s) (polyOfCode c)) * polyOfTrinomialCodes s a := by
  ext j
  rw [Polynomial.coeff_C_mul, coeff_polyOfTrinomialCodes, coeff_polyOfTrinomialCodes]
  have hlen : (trinomialPolyScale s c a).length = a.length := by simp [trinomialPolyScale]
  by_cases hj : j < a.length
  · rw [dite_eq_left (hlen ▸ hj), dite_eq_left hj]
    simp [trinomialPolyScale, mk_polyOfCode_reduceTrinomialCode, polyOfCode_clmul, map_mul]
  · rw [dite_eq_right (hlen ▸ hj), dite_eq_right hj, mul_zero]

private theorem map_polyOfBits_spec (s r : ℕ) (hr : 1 ≤ r) {eBits : List Bool}
    (he_deg : (polyOfBits eBits).natDegree = r) :
    let E := (polyOfBits eBits).map (algebraMap (ZMod 2) (TrinomialField s))
    polyOfBits eBits ≠ 0 ∧ E.Monic ∧ E.natDegree = r := by
  have he_ne : polyOfBits eBits ≠ 0 := fun h0 => by
    simp [h0] at he_deg
    omega
  exact ⟨he_ne, (Cslib.monic_of_ne_zero he_ne).map _,
    (Polynomial.natDegree_map_eq_of_injective
      (algebraMap (ZMod 2) (TrinomialField s)).injective _).trans he_deg⟩

/-- Semantic correctness of `trinomialPolyMulXMod`. -/
theorem polyOfTrinomialCodes_mulXMod (s r : ℕ) {eBits : List Bool}
    (he_deg : (polyOfBits eBits).natDegree = r) {a : List ℕ} (ha : a.length ≤ r) :
    let E := (polyOfBits eBits).map (algebraMap (ZMod 2) (TrinomialField s))
    polyOfTrinomialCodes s (trinomialPolyMulXMod r eBits a) =
      (X * polyOfTrinomialCodes s a) %ₘ E := by
  intro E
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : a = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ha)
    simp [trinomialPolyMulXMod, polyOfTrinomialCodes, Polynomial.zero_modByMonic]
  obtain ⟨he_ne, hE_monic, hE_deg⟩ := map_polyOfBits_spec s r hr he_deg
  have hcoeff (k : ℕ) : (polyOfTrinomialCodes s a).coeff k =
      AdjoinRoot.mk (trinomial s) (polyOfCode (a.getD k 0)) := by
    rw [coeff_polyOfTrinomialCodes]
    split_ifs with hk
    · rw [List.getD_eq_getElem _ _ hk]
    · simp [List.getElem?_eq_none (not_lt.mp hk)]
  set top := AdjoinRoot.mk (trinomial s) (polyOfCode (a.getD (r - 1) 0))
  have hdiff : polyOfTrinomialCodes s (trinomialPolyMulXMod r eBits a) =
      X * polyOfTrinomialCodes s a + C top * E := by
    ext j
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_polyOfTrinomialCodes,
      Polynomial.coeff_map, Cslib.coeff_polyOfBits]
    have hX : (X * polyOfTrinomialCodes s a).coeff j =
        if j = 0 then 0 else (polyOfTrinomialCodes s a).coeff (j - 1) := by cases j <;> simp
    rw [hX]
    by_cases hj : j < r
    · rw [dite_eq_left (by simpa using hj), getElem_trinomialPolyMulXMod]
      rw [show (if j = 0 then (0 : TrinomialField s) else
            (polyOfTrinomialCodes s a).coeff (j - 1)) =
            AdjoinRoot.mk (trinomial s) (polyOfCode (if j = 0 then 0 else a.getD (j - 1) 0)) by
        split_ifs with hj0 <;> simp [hcoeff]]
      cases eBits.getD j false <;>
        simp [BitString.bitEquiv_symm_false, BitString.bitEquiv_symm_true, polyOfCode_xor, map_add,
          top]
    · rw [dite_eq_right (by simpa using hj)]
      rcases eq_or_lt_of_le (not_lt.mp hj) with rfl | hgt
      · have htop : eBits.getD r false = true := by
          have hc := Cslib.coeff_polyOfBits eBits r
          rw [show (polyOfBits eBits).coeff r = 1 from
            he_deg ▸ (Cslib.monic_of_ne_zero he_ne).coeff_natDegree] at hc
          cases hb : eBits.getD r false with
          | false =>
            rw [hb, BitString.bitEquiv_symm_false] at hc
            exact absurd hc one_ne_zero
          | true => rfl
        rw [htop, BitString.bitEquiv_symm_true, map_one, mul_one, ite_eq_right (by omega), hcoeff]
        exact (CharTwo.add_self_eq_zero top).symm
      · rw [← Cslib.coeff_polyOfBits,
          Polynomial.coeff_eq_zero_of_natDegree_lt (p := polyOfBits eBits) (by omega),
          map_zero, mul_zero, add_zero, ite_eq_right (by omega), coeff_polyOfTrinomialCodes,
          dite_eq_right (by omega)]
  have hlt_E : (polyOfTrinomialCodes s (trinomialPolyMulXMod r eBits a)).degree < E.degree := by
    rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
    simpa using degree_polyOfTrinomialCodes_lt s (trinomialPolyMulXMod r eBits a)
  rw [← (Polynomial.modByMonic_eq_self_iff hE_monic).mpr hlt_E, hdiff, Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr (dvd_mul_left E _), add_zero]

/-- Semantic correctness and output length of `trinomialPolyMulMod`. -/
theorem polyOfTrinomialCodes_mulMod (s r : ℕ) {eBits : List Bool}
    (he_deg : (polyOfBits eBits).natDegree = r) {a : List ℕ} (ha : a.length = r) (b : List ℕ) :
    let E := (polyOfBits eBits).map (algebraMap (ZMod 2) (TrinomialField s))
    (trinomialPolyMulMod s r eBits a b).length = r ∧
      polyOfTrinomialCodes s (trinomialPolyMulMod s r eBits a b) =
        (polyOfTrinomialCodes s a * polyOfTrinomialCodes s b) %ₘ E := by
  intro E
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : a = [] := List.eq_nil_of_length_eq_zero ha
    have hnil : trinomialPolyMulMod s 0 eBits [] b = [] := by
      cases b <;> simp [trinomialPolyMulMod, trinomialPolyAdd, trinomialPolyScale]
    simp [hnil, polyOfTrinomialCodes, Polynomial.zero_modByMonic]
  obtain ⟨_, hE_monic, hE_deg⟩ := map_polyOfBits_spec s r hr he_deg
  induction b with
  | nil =>
    refine ⟨by simp [trinomialPolyMulMod], ?_⟩
    simp [trinomialPolyMulMod, polyOfTrinomialCodes, Polynomial.zero_modByMonic]
  | cons bi bs ih =>
    obtain ⟨hlen_ih, hpoly_ih⟩ := ih
    have hsc_len : (trinomialPolyScale s bi a).length = r := by simp [trinomialPolyScale, ha]
    refine ⟨by simp [trinomialPolyMulMod, trinomialPolyAdd, hsc_len], ?_⟩
    have hcons : polyOfTrinomialCodes s (bi :: bs) =
        C (AdjoinRoot.mk (trinomial s) (polyOfCode bi)) + X * polyOfTrinomialCodes s bs := by
      simp [polyOfTrinomialCodes, Polynomial.ofCoeffList_cons]
    change polyOfTrinomialCodes s (trinomialPolyAdd (trinomialPolyScale s bi a)
      (trinomialPolyMulXMod r eBits (trinomialPolyMulMod s r eBits a bs))) = _
    rw [polyOfTrinomialCodes_add s (by simp [hsc_len]),
      polyOfTrinomialCodes_scale, polyOfTrinomialCodes_mulXMod s r he_deg hlen_ih.le,
      hpoly_ih, hcons, mul_add]
    have hsc_deg : (C (AdjoinRoot.mk (trinomial s) (polyOfCode bi)) *
        polyOfTrinomialCodes s a).degree < E.degree := by
      rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
      exact (Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add_left Polynomial.degree_C_le _).trans_lt
          (by simpa using ha ▸ degree_polyOfTrinomialCodes_lt s a))
    have hmod_X : (X * ((polyOfTrinomialCodes s a * polyOfTrinomialCodes s bs) %ₘ E)) %ₘ E =
        (X * (polyOfTrinomialCodes s a * polyOfTrinomialCodes s bs)) %ₘ E := by
      have hzero :
          (X * (E * (polyOfTrinomialCodes s a * polyOfTrinomialCodes s bs /ₘ E))) %ₘ E = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr
          ⟨X * (polyOfTrinomialCodes s a * polyOfTrinomialCodes s bs /ₘ E), by ring⟩
      conv_rhs =>
        rw [← Polynomial.modByMonic_add_div
          (polyOfTrinomialCodes s a * polyOfTrinomialCodes s bs) E, mul_add,
          Polynomial.add_modByMonic, hzero, add_zero]
    rw [hmod_X, ← (Polynomial.modByMonic_eq_self_iff hE_monic).mpr hsc_deg,
      ← Polynomial.add_modByMonic]
    congr 1
    ring

/-- Coefficient code-width preservation of `trinomialPolyMulMod`. -/
theorem trinomialPolyMulMod_lt (s r : ℕ) (eBits : List Bool) {a b : List ℕ}
    (ha : ∀ c ∈ a, c < 2 ^ (2 * 3 ^ s)) (hb : ∀ c ∈ b, c < 2 ^ (2 * 3 ^ s)) :
    ∀ c ∈ trinomialPolyMulMod s r eBits a b, c < 2 ^ (2 * 3 ^ s) := by
  have h4 : 4 * 3 ^ s = 2 * (2 * 3 ^ s) := by ring
  have hget (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ (2 * 3 ^ s)) (i : ℕ) :
      l.getD i 0 < 2 ^ (2 * 3 ^ s) :=
    if hi : i < l.length then List.getD_eq_getElem _ _ hi ▸ hl _ (List.getElem_mem hi)
    else (List.getD_eq_default _ _ (not_lt.mp hi)).symm ▸ Nat.two_pow_pos _
  induction b with
  | nil => exact fun c hc => (List.mem_replicate.mp hc).2 ▸ Nat.two_pow_pos _
  | cons bi bs ih =>
    have ih' := ih fun x hx => hb x (List.mem_cons_of_mem bi hx)
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [trinomialPolyMulMod, List.foldr_cons, trinomialPolyAdd, List.getElem_zipWith]
    refine Nat.xor_lt_two_pow ?_ ?_
    · simp only [trinomialPolyScale, List.getElem_map]
      exact reduceTrinomialCode_lt s
        (h4 ▸ clmul_lt_two_pow_two_mul (hb bi List.mem_cons_self) (ha _ (List.getElem_mem _)))
    · rw [getElem_trinomialPolyMulXMod]
      have hsh : (if i = 0 then 0 else (trinomialPolyMulMod s r eBits a bs).getD (i - 1) 0) <
          2 ^ (2 * 3 ^ s) :=
        if hi0 : i = 0 then by simp [hi0] else by simpa [hi0] using hget _ ih' (i - 1)
      by_cases he : eBits.getD i false = true <;> simp only [he]
      · exact Nat.xor_lt_two_pow hsh (hget _ ih' _)
      · exact hsh

/-- Length, code-width, and semantic correctness of `trinomialPolyIterSqMod`. -/
theorem trinomialPolyIterSqMod_spec (s r : ℕ) {eBits : List Bool}
    (he_deg : (polyOfBits eBits).natDegree = r) (b : ℕ)
    {a : List ℕ} (ha_len : a.length = r) (ha_lt : ∀ c ∈ a, c < 2 ^ (2 * 3 ^ s)) :
    let E := (polyOfBits eBits).map (algebraMap (ZMod 2) (TrinomialField s))
    let res := trinomialPolyIterSqMod s r eBits b a
    res.length = r ∧ (∀ c ∈ res, c < 2 ^ (2 * 3 ^ s)) ∧
      polyOfTrinomialCodes s res = (polyOfTrinomialCodes s a ^ (2 ^ b)) %ₘ E := by
  intro E
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : a = [] := List.eq_nil_of_length_eq_zero ha_len
    have hnil : trinomialPolyIterSqMod s 0 eBits b [] = [] := by
      induction b with
      | zero => rfl
      | succ b ih =>
        rw [trinomialPolyIterSqMod, Function.iterate_succ_apply',
          show (fun cur => trinomialPolyMulMod s 0 eBits cur cur)^[b] [] = [] from ih]
        rfl
    simp [hnil, polyOfTrinomialCodes, zero_pow (pow_ne_zero b two_ne_zero),
      Polynomial.zero_modByMonic]
  obtain ⟨_, hE_monic, hE_deg⟩ := map_polyOfBits_spec s r hr he_deg
  induction b with
  | zero =>
    refine ⟨ha_len, ha_lt, ?_⟩
    have hlt : (polyOfTrinomialCodes s a).degree < E.degree := by
      rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero, hE_deg]
      exact ha_len ▸ degree_polyOfTrinomialCodes_lt s a
    rw [trinomialPolyIterSqMod, Function.iterate_zero, id_eq, pow_zero, pow_one,
      (Polynomial.modByMonic_eq_self_iff hE_monic).mpr hlt]
  | succ b ih =>
    obtain ⟨hlen_b, hlt_b, hpoly_b⟩ := ih
    obtain ⟨hlen', hpoly'⟩ := polyOfTrinomialCodes_mulMod s r he_deg hlen_b
      (trinomialPolyIterSqMod s r eBits b a)
    have hstep : trinomialPolyIterSqMod s r eBits (b + 1) a =
        trinomialPolyMulMod s r eBits (trinomialPolyIterSqMod s r eBits b a)
          (trinomialPolyIterSqMod s r eBits b a) := Function.iterate_succ_apply' _ b a
    refine ⟨hstep ▸ hlen', hstep ▸ trinomialPolyMulMod_lt s r eBits hlt_b hlt_b, ?_⟩
    rw [hstep, hpoly', hpoly_b, pow_succ, pow_mul, sq]
    set qm := polyOfTrinomialCodes s a ^ 2 ^ b %ₘ E
    set qd := polyOfTrinomialCodes s a ^ 2 ^ b /ₘ E
    have hzero : (qm * (E * qd) + (E * qd * qm + E * qd * (E * qd))) %ₘ E = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hE_monic).mpr
        ⟨qm * qd + qd * qm + E * qd * qd, by ring⟩
    conv_rhs =>
      rw [← Polynomial.modByMonic_add_div (polyOfTrinomialCodes s a ^ 2 ^ b) E, add_mul, mul_add,
        mul_add, add_assoc, Polynomial.add_modByMonic, hzero, add_zero]

private theorem polyOfTrinomialCodes_bitListToCodes (s r n : ℕ) (x : BitString n) :
    polyOfTrinomialCodes s (bitListToCodes (2 * 3 ^ s) r (List.ofFn x)) =
      Polynomial.ofCoeffList (List.ofFn (pvCoeffs s r n x)) := by
  rw [polyOfTrinomialCodes]
  refine congrArg Polynomial.ofCoeffList
    (List.ext_getElem (by simp [bitListToCodes]) fun i hi _ => ?_)
  have hi' : i < r := by simpa [bitListToCodes] using hi
  simp only [bitListToCodes, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  set seg := ((List.ofFn x).drop (i * (2 * 3 ^ s))).take (2 * 3 ^ s)
  have hpad : List.ofFn (pvChunk s r n x ⟨i, hi'⟩) =
      seg ++ List.replicate (2 * 3 ^ s - seg.length) false := by
    refine List.ext_getElem (by simp [seg]) fun j hj₁ _ => ?_
    have hj_w : j < 2 * 3 ^ s := by simpa using hj₁
    have hseg : seg.length = min (2 * 3 ^ s) (n - i * (2 * 3 ^ s)) := by simp [seg]
    simp only [List.getElem_ofFn, pvChunk]
    by_cases hlt : i * (2 * 3 ^ s) + j < n
    · rw [dite_eq_left hlt, List.getElem_append_left (by omega),
        List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    · rw [dite_eq_right hlt, List.getElem_append_right (by omega), List.getElem_replicate]
  rw [show BitString.lsbValue seg = (TrinomialField.equivFin s (pvCoeffs s r n x ⟨i, hi'⟩)).val by
    rw [show BitString.lsbValue seg = BitString.lsbValue (List.ofFn (pvChunk s r n x ⟨i, hi'⟩)) by
      rw [hpad, BitString.lsbValue_append, BitString.lsbValue_replicate_false, mul_zero, add_zero],
      BitString.lsbValue_ofFn]
    simp [TrinomialField.equivFin, pvCoeffs], TrinomialField.mk_polyOfCode_val_equivFin]

private theorem pvCondenserBitsAux_eq_flatten (p : PVTrinomialParams)
    (hr : p.polyDeg.Prime) (hr3 : 3 ≤ p.polyDeg)
    (x : BitString p.inLen) (y : BitString p.seedLen) :
    let s := p.fieldLevel
    let r := p.polyDeg
    let f0 := bitListToCodes p.seedLen r (List.ofFn x)
    let aCode := BitString.lsbValue ((List.ofFn y).take p.seedLen)
    let step :=
      trinomialPolyIterSqMod s r (Cslib.AffineDisperser.Li.shoupIrreducibleBits r) p.powerBits
    ∀ (k i : ℕ), pvCondenserBitsAux s aCode step k (step^[i] f0) =
      ((List.range k).map fun j => List.ofFn (TrinomialField.equivBits s
        ((pvLift (shoupTrinomialPoly s r) p.powerBase
          (Polynomial.ofCoeffList (List.ofFn (pvCoeffs s r p.inLen x))) (i + j)).eval
            ((TrinomialField.equivBits s).symm y)))).flatten := by
  intro s r f0 aCode step
  have hspec := Cslib.AffineDisperser.Li.shoupIrreducibleBits_spec hr hr3
  have hE_monic := monic_shoupTrinomialPoly s hr hr3
  have hiter (i : ℕ) : (step^[i] f0).length = r ∧ (∀ c ∈ step^[i] f0, c < 2 ^ p.seedLen) ∧
      polyOfTrinomialCodes s (step^[i] f0) =
        pvLift (shoupTrinomialPoly s r) p.powerBase
          (Polynomial.ofCoeffList (List.ofFn (pvCoeffs s r p.inLen x))) i := by
    induction i with
    | zero =>
      refine ⟨by simp [f0, bitListToCodes], fun c hc => ?_, ?_⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
        exact (BitString.lsbValue_lt _).trans_le
          (Nat.pow_le_pow_right two_pos (List.length_take_le _ _))
      · dsimp only [Function.iterate_zero, id_eq, f0]
        rw [← polyOfTrinomialCodes_bitListToCodes, pvLift_zero,
          (Polynomial.modByMonic_eq_self_iff hE_monic).mpr (by
            rw [Polynomial.degree_eq_natDegree hE_monic.ne_zero,
              natDegree_shoupTrinomialPoly s hr hr3]
            simpa [f0, bitListToCodes] using degree_polyOfTrinomialCodes_lt s f0)]
    | succ i ih =>
      obtain ⟨hl, hlt, hp⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hl', hlt', hp'⟩ := trinomialPolyIterSqMod_spec s r hspec.2.1 p.powerBits hl hlt
      exact ⟨hl', hlt', hp'.trans (hp ▸ rfl)⟩
  have haCode_eq : aCode = (BitString.equivFin p.seedLen y).val := by
    simpa [aCode, List.take_of_length_le] using BitString.lsbValue_ofFn y
  have ha_mk : AdjoinRoot.mk (trinomial s) (polyOfCode aCode) =
      (TrinomialField.equivBits s).symm y := by
    rw [haCode_eq, ← TrinomialField.equivFin_symm_eq_mk_polyOfCode]
    simp [TrinomialField.equivFin, PVTrinomialParams.seedLen, s]
  intro k i
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pvCondenserBitsAux, List.range_succ_eq_map, List.map_cons, List.flatten_cons,
      ← Function.iterate_succ_apply' step i f0, ih (i + 1)]
    congr 1
    · obtain ⟨_, hlt_i, hpoly_i⟩ := hiter i
      have hval := TrinomialField.val_equivFin_mk_polyOfCode s
        (trinomialHorner_lt s (step^[i] f0) aCode hlt_i
          (haCode_eq ▸ (BitString.equivFin p.seedLen y).isLt))
      rw [← eval_polyOfTrinomialCodes, ha_mk, hpoly_i] at hval
      rw [← hval, BitString.lowBits_eq_ofFn_equivFin_symm]
      simp [TrinomialField.equivFin]
    · simp [List.map_map, Function.comp_def, add_assoc, Nat.add_comm 1]

/-- **Bit-for-bit correctness of `pvCondenserBits`**: for every odd prime `p.polyDeg`, the
executable bit-level Parvaresh-Vardy condenser agrees identically with `pvCondenserBitString`. -/
theorem pvCondenserBits_eq_pvCondenserBitString (p : PVTrinomialParams)
    (hr : p.polyDeg.Prime) (hr3 : 3 ≤ p.polyDeg)
    (x : BitString p.inLen) (y : BitString p.seedLen) :
    pvCondenserBits p (List.ofFn x) (List.ofFn y) =
      List.ofFn (pvCondenserBitString p x y) := by
  dsimp only [pvCondenserBits]
  rw [← Function.iterate_zero_apply _ (bitListToCodes p.seedLen p.polyDeg (List.ofFn x)),
    pvCondenserBitsAux_eq_flatten p hr hr3 x y p.outCoords 0]
  refine List.ext_getElem ?_ fun idx _ hidx' => ?_
  · simp [PVTrinomialParams.outBitLen, List.length_flatten, List.map_map, Function.comp_def]
  have hlt : idx < p.outCoords * p.seedLen := by simpa [PVTrinomialParams.outBitLen] using hidx'
  rcases hpair : finProdFinEquiv.symm ⟨idx, hlt⟩ with ⟨i, j⟩
  have hij : finProdFinEquiv (i, j) = ⟨idx, hlt⟩ := by
    rw [← hpair, finProdFinEquiv.apply_symm_apply]
  obtain ⟨_, _, hget⟩ := Cslib.ForMathlib.List.getElem_flatten_of_finSigmaFinEquiv
    (d := fun _ : Fin p.outCoords => p.seedLen)
    ((List.range p.outCoords).map fun j => List.ofFn (TrinomialField.equivBits p.fieldLevel
      ((pvLift (shoupTrinomialPoly p.fieldLevel p.polyDeg) p.powerBase
        (Polynomial.ofCoeffList (List.ofFn (pvCoeffs p.fieldLevel p.polyDeg p.inLen x)))
        (0 + j)).eval ((TrinomialField.equivBits p.fieldLevel).symm y))))
    (by simp) (fun _ => by simp) (⟨i, j⟩ : (t : Fin p.outCoords) × Fin p.seedLen)
  have hσ : (finSigmaFinEquiv (⟨i, j⟩ : (t : Fin p.outCoords) × Fin p.seedLen) : ℕ) = idx := by
    simpa [finSigmaFinEquiv_apply, Finset.sum_const, smul_eq_mul, add_comm, mul_comm] using
      congrArg Fin.val hij
  simp only [hσ] at hget
  rw [hget, List.getElem_ofFn, ← hij, pvCondenserBitString_apply]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, zero_add, pvCondenser_apply]
  rfl

/-! ### Non-vacuity and failure boundary witnesses -/

/-- Non-vacuity witness: concrete Parvaresh-Vardy condenser over `TrinomialField 1` (`|F| = 64`),
degree `r = 5`, `h = 2`, `m = 2`, proving strong lossless `(2, 1/8)`-condensing (`ε = 1/8 < 1/2`)
and exact bit-level agreement with `pvCondenserBits`. -/
private example :
    let p : PVTrinomialParams := ⟨30, 1, 5, 1, 2⟩
    IsStrongLosslessCondenser (pvCondenserBitString p) 2 (1 / 8 : ℝ≥0) ∧
      ∀ (x : BitString p.inLen) (y : BitString p.seedLen),
        pvCondenserBits p (List.ofFn x) (List.ofFn y) =
          List.ofFn (pvCondenserBitString p x y) := by
  refine ⟨isStrongLosslessCondenser_pvCondenserBitString ⟨30, 1, 5, 1, 2⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_,
    pvCondenserBits_eq_pvCondenserBitString ⟨30, 1, 5, 1, 2⟩ (by decide) (by decide)⟩
  norm_num [PVTrinomialParams.powerBase, PVTrinomialParams.seedLen]

/-- Non-vacuity witness for `pvParamsFor_isStrongLosslessCondenser` at `α = 1`,
`n = 16`, `k = 8`, `ε = 1 / 4`. -/
private example :
    ∃ p : PVTrinomialParams, p.inLen = 16 ∧ p.polyDeg ≤ 40 ∧ p.powerBits ≤ p.seedLen ∧
      p.outCoords ≤ 17 ∧
      (∀ k' : ℕ, k' ≤ 8 → IsStrongLosslessCondenser (pvCondenserBitString p) k' (1 / 4 : ℝ≥0)) ∧
      (p.outBitLen : ℝ) ≤ 2 * 8 + (p.seedLen : ℝ) := by
  obtain ⟨hin, _, _, hdeg, hpb, hm, hcond, _, hout⟩ :=
    pvParamsFor_isStrongLosslessCondenser (α := 1) one_pos (n := 16) (k := 8)
      (by decide) (by decide) (ε := (1 / 4 : ℝ≥0)) (by norm_num)
      (NNReal.coe_le_coe.mp (by norm_num))
  exact ⟨pvParamsFor 1 16 8 (1 / 4), hin, hdeg, hpb, hm, hcond, by linarith⟩

/-- Failure witness when `K > h ^ m` (at `m = 0`, `K = 2 > 2 ^ 0 = 1`): `pvCondenser` maps all
inputs to the unique `0`-tuple, so a `2`-element set has only `|F| = 4 < 3 * 2 = 6` neighbors in
`strongCondenserGraph`. -/
private example :
    ¬ Cslib.Bipartite.IsVertexExpander
      (strongCondenserGraph (pvCondenser (shoupTrinomialPoly 0 5) 5 2 0)) 2 (3 : ℝ) := by
  intro hV
  let G := strongCondenserGraph (pvCondenser (shoupTrinomialPoly 0 5) 5 2 0)
  set c₀ : Fin 5 → TrinomialField 0 := fun _ => 0
  set c₁ : Fin 5 → TrinomialField 0 := fun _ => 1
  have hcard : #({c₀, c₁} : Finset (Fin 5 → TrinomialField 0)) = 2 :=
    Finset.card_pair fun h => zero_ne_one (congrFun h ⟨0, by decide⟩)
  have hle : 6 ≤ #(Cslib.Bipartite.neighbors G {c₀, c₁}) := by
    have := hV {c₀, c₁} hcard.le
    rw [hcard] at this
    norm_num at this
    exact this
  have hN : #(Cslib.Bipartite.neighbors G {c₀, c₁}) ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (by simp [TrinomialField.card])
  omega

end Cslib.Probability
