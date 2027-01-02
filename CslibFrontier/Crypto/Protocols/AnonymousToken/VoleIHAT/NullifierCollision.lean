/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleLayout
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal-Permutation Nullifier Collision Bound for VOLE-IHAT

In Jonathan Katz's December 2026 MOLE security definitions and proofs draft (with comments from
Chris Patton; cf. [VOLEIHAT2026], [VoleMole2026]), the VOLE-IHAT construction defines the key space
`K = {0, 1}^κ` (with `κ ≥ 128`) and the nullifier space `N = {0, 1}^{192}`, modeling
`Keccak-p[800, 12]` as an ideal permutation and targeting
`Pr_{key, key' ← K}[F_key(ctx_red, ctr) = F_{key'}(ctx_red, ctr)] ≤ 2^{-191}`.

This module proves the exact ideal-permutation collision formula and establishes the exact key-size
threshold (`κ ≥ 192`, matching `vole-mole-rs`'s `R_BYTES = 24`):

* **Exact distinct-input collision probability (`idealPermNullifierCollision_distinct`):** For any
  distinct states `x₁ ≠ x₂` under `stateEquiv : State ≃ Digest × Tail`,
  `Pr_π[(stateEquiv (π x₁)).1 = (stateEquiv (π x₂)).1] = (|Tail| - 1) / (|State| - 1)`.
* **Exact generic formula (`idealPermNullifierCollision_eq`):** For any finite nonempty key space
  `Key`, state decomposition `stateEquiv : State ≃ Digest × Tail` (`2 ≤ |State|`), and injective
  encoding `encode : Key → State`, sampling `π ← uniform (Equiv.Perm State)` and independent
  `k₁, k₂ ← uniform Key` satisfies
  `Pr[(stateEquiv (π (encode k₁))).1 = (stateEquiv (π (encode k₂))).1]`
  `= |Key|⁻¹ + (1 - |Key|⁻¹) * (|Tail| - 1) / (|State| - 1)`.
* **General upper bound (`idealPermNullifierCollision_le`):** Always bounded above by
  `|Key|⁻¹ + |Digest|⁻¹`.
* **VOLE-IHAT specialization (`voleIhatNullifierCollision_exact`,
  `voleIhatNullifierCollision_le_general`, `voleIhatNullifierCollision_le_of_ge_192`,
  `voleIhatNullifierCollision_gt_inv_pow_191`, `voleIhatNullifierCollision_128_gt`):**
  For `State = FixedBytes 100` (`2^800`), `Digest = FixedBytes 24` (`2^192`),
  `Tail = FixedBytes 76` (`2^608`), and `κ`-bit keys (`|Key| = 2^κ`):
  1. Exact probability is `(2^κ)⁻¹ + (1 - (2^κ)⁻¹) * (2^608 - 1) / (2^800 - 1)`.
  2. General upper bound is `(2^κ)⁻¹ + (2^192)⁻¹`.
  3. When `192 ≤ κ` (matching `vole-mole-rs`'s `R_BYTES = 24`, `κ = 192`), the bound `≤ 2^{-191}`
     holds.
  4. When `κ ≤ 191` (in particular `κ = 128`), the exact probability strictly exceeds
     `2^{-191}`; at `κ = 128` it strictly exceeds `2^{-128}` (`2^63` times larger than `2^{-191}`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.idealPermNullifierCollisionGame`: nullifier-collision
  experiment for independent keys under a uniform ideal permutation.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.idealPermNullifierCollisionFormula`: closed-form rational
  expression `|Key|⁻¹ + (1 - |Key|⁻¹) * (|Tail| - 1) / (|State| - 1)`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatNullifierCollisionProb`: exact VOLE-IHAT
  nullifier-collision probability as a function of key bit-length `κ`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.idealPermNullifierCollision_distinct`: exact
  distinct-input truncated-permutation collision probability `(|Tail| - 1) / (|State| - 1)`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.idealPermNullifierCollision_eq`: exact collision
  probability over `Equiv.Perm State`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.idealPermNullifierCollision_le`: general bound
  `|Key|⁻¹ + |Digest|⁻¹`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatNullifierCollision_exact`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatNullifierCollision_le_general`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatNullifierCollision_le_of_ge_192`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatNullifierCollision_gt_inv_pow_191`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatNullifierCollision_128_gt`: concrete `KP800`
  bounds and `κ ≤ 191` refutation.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomPermutation
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open scoped ENNReal NNReal BigOperators

section GenericIdealPerm

variable {Key Digest Tail State : Type}
variable [Fintype Key] [Nonempty Key]
variable [DecidableEq Digest]
variable [Fintype Tail]
variable [Fintype State] [DecidableEq State]

/-- Nullifier-collision experiment in the ideal-permutation model: draws a uniform permutation
`π : Equiv.Perm State` and two independent uniform keys `k₁, k₂ : Key`, and accepts iff their
truncated permutation outputs `(stateEquiv (π (encode k₁))).1` and
`(stateEquiv (π (encode k₂))).1` coincide. -/
@[expose] noncomputable def idealPermNullifierCollisionGame
    (stateEquiv : State ≃ Digest × Tail) (encode : Key → State) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm State)
  let k₁ ← PMF.uniformOfFintype Key
  let k₂ ← PMF.uniformOfFintype Key
  return decide ((stateEquiv (π (encode k₁))).1 = (stateEquiv (π (encode k₂))).1)

/-- Closed-form ideal-permutation nullifier-collision probability in `ℝ`:
`|Key|⁻¹ + (1 - |Key|⁻¹) * (|Tail| - 1) / (|State| - 1)`. -/
@[expose] noncomputable def idealPermNullifierCollisionFormula
    (cardKey cardTail cardState : ℕ) : ℝ :=
  (cardKey : ℝ)⁻¹ + (1 - (cardKey : ℝ)⁻¹) * ((cardTail - 1 : ℕ) : ℝ) / ((cardState - 1 : ℕ) : ℝ)

private def twoFwdCheckProg (stateEquiv : State ≃ Digest × Tail) (x₁ x₂ : State) :
    OracleComp (PermOracleSpec State) Bool := do
  let y₁ ← OracleComp.query (.forward x₁)
  let y₂ ← OracleComp.query (.forward x₂)
  return decide ((stateEquiv y₁).1 = (stateEquiv y₂).1)

private lemma card_fiber_erase (stateEquiv : State ≃ Digest × Tail) (y₁ : State) :
    ((Finset.univ.erase y₁).filter fun y₂ => (stateEquiv y₁).1 = (stateEquiv y₂).1).card =
      Fintype.card Tail - 1 := by
  have hmem : y₁ ∈ Finset.univ.filter fun y₂ => (stateEquiv y₂).1 = (stateEquiv y₁).1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hset :
      ((Finset.univ.erase y₁).filter fun y₂ => (stateEquiv y₁).1 = (stateEquiv y₂).1) =
        (Finset.univ.filter fun y₂ => (stateEquiv y₂).1 = (stateEquiv y₁).1).erase y₁ := by
    ext y₂
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, eq_comm]
    tauto
  rw [hset, Finset.card_erase_of_mem hmem, card_digest_fiber stateEquiv (stateEquiv y₁).1]

private lemma freshAnswers_singleton_forward {x₁ x₂ y₁ : State} :
    freshAnswers [(x₁, y₁)] (.forward x₂) = Finset.univ.erase y₁ := by
  ext y
  simp only [freshAnswers, unusedRange, invLookup, Finset.mem_univ, Finset.mem_erase]
  by_cases hy : y = y₁
  · subst hy
    simp
  · simp [hy]

/-- For two distinct inputs `x₁ ≠ x₂` to a uniform ideal permutation `π : Equiv.Perm State`,
the truncated digests `(stateEquiv (π x₁)).1` and `(stateEquiv (π x₂)).1` collide with exact
probability `(|Tail| - 1) / (|State| - 1)`. -/
theorem idealPermNullifierCollision_distinct
    (stateEquiv : State ≃ Digest × Tail) {x₁ x₂ : State} (hne : x₁ ≠ x₂) :
    Game.succProbability ((PMF.uniformOfFintype (Equiv.Perm State)).map fun π =>
        decide ((stateEquiv (π x₁)).1 = (stateEquiv (π x₂)).1)) =
      ((Fintype.card Tail - 1 : ℕ) : ℝ≥0) * ((Fintype.card State - 1 : ℕ) : ℝ≥0)⁻¹ := by
  have : Nonempty State := ⟨x₁⟩
  have hState_sub : ((Fintype.card State - 1 : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨x₁, x₂, hne⟩)).ne'
  apply ENNReal.coe_injective
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ENNReal.coe_mul,
    ENNReal.coe_inv hState_sub, ENNReal.coe_natCast, ENNReal.coe_natCast]
  have hEq :
      ((PMF.uniformOfFintype (Equiv.Perm State)).map fun π =>
          decide ((stateEquiv (π x₁)).1 = (stateEquiv (π x₂)).1)) =
        (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
          OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
            (twoFwdCheckProg stateEquiv x₁ x₂) := by
    simp only [twoFwdCheckProg, interp_norm, pmf_norm, evalPerm_forward, PMF.map]
  have hlazy := uniform_interpret_eq_lazy (twoFwdCheckProg stateEquiv x₁ x₂)
  simp only [PMF.monad_bind_eq_bind] at hlazy
  rw [hEq, hlazy]
  have hca₁ : cachedAnswer ([] : Cache State) (.forward x₁) = none := rfl
  have hne₁ : (freshAnswers ([] : Cache State) (.forward x₁)).Nonempty :=
    isPartialBijection_nil.freshAnswers_nonempty hca₁
  have hfresh₁ : freshAnswers ([] : Cache State) (.forward x₁) = Finset.univ := by
    ext y
    simp [freshAnswers, unusedRange, invLookup]
  simp only [twoFwdCheckProg, interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm]
  dsimp only [StateT.run]
  rw [answer_of_cachedAnswer_eq_none hca₁ hne₁]
  simp only [PMF.bind_map, Function.comp_def, PermQuery.toCacheEntry_forward]
  rw [PMF.bind_apply]
  have hinner (y₁ : State) :
      ((answer (.forward x₂) [(x₁, y₁)]).bind fun r =>
          PMF.pure (decide ((stateEquiv y₁).1 = (stateEquiv r.1).1))) true =
        ((Fintype.card Tail - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card State - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hca₂ : cachedAnswer [(x₁, y₁)] (.forward x₂) = none := by
      have hbeq : (x₂ == x₁) = false := beq_false_of_ne hne.symm
      simp [cachedAnswer, List.lookup, hbeq]
    have hmem₁ : y₁ ∈ freshAnswers ([] : Cache State) (.forward x₁) := by
      rw [hfresh₁]
      exact Finset.mem_univ y₁
    have hpb₁ : IsPartialBijection [(x₁, y₁)] :=
      isPartialBijection_nil.cons_toCacheEntry hca₁ hmem₁
    have hne₂ : (freshAnswers [(x₁, y₁)] (.forward x₂)).Nonempty :=
      hpb₁.freshAnswers_nonempty hca₂
    rw [answer_of_cachedAnswer_eq_none hca₂ hne₂, PMF.bind_map, Function.comp_def]
    change ((PMF.uniformOfFinset _ hne₂).map fun y₂ =>
        decide ((stateEquiv y₁).1 = (stateEquiv y₂).1)) true = _
    rw [PMF.map_apply, tsum_fintype]
    refine (Finset.sum_congr
      (g := fun y₂ =>
        if y₂ ∈ (Finset.univ.erase y₁).filter (fun y => (stateEquiv y₁).1 = (stateEquiv y).1)
        then ((Fintype.card State - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
      rfl fun y₂ _ => ?_).trans ?_
    · rw [PMF.uniformOfFinset_apply, freshAnswers_singleton_forward,
        Finset.card_erase_of_mem (Finset.mem_univ y₁), Finset.card_univ]
      by_cases h1 : y₂ ∈ Finset.univ.erase y₁ <;>
        by_cases h2 : (stateEquiv y₁).1 = (stateEquiv y₂).1 <;>
        simp [h1, h2]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        card_fiber_erase stateEquiv y₁]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Exact ideal-permutation nullifier-collision probability**: for any finite nonempty `Key`
with injective `encode : Key → State` and `stateEquiv : State ≃ Digest × Tail` (`2 ≤ |State|`),
`Pr[collide] = |Key|⁻¹ + (1 - |Key|⁻¹) * (|Tail| - 1) / (|State| - 1)`. -/
theorem idealPermNullifierCollision_eq
    (stateEquiv : State ≃ Digest × Tail) (encode : Key → State)
    (henc : Function.Injective encode) (hState : 2 ≤ Fintype.card State) :
    (Game.succProbability (idealPermNullifierCollisionGame stateEquiv encode) : ℝ) =
      idealPermNullifierCollisionFormula
        (Fintype.card Key) (Fintype.card Tail) (Fintype.card State) := by
  classical
  have : Nonempty State := Fintype.card_pos_iff.mp (by omega)
  let hit (k₁ k₂ : Key) : PMF Bool :=
    (PMF.uniformOfFintype (Equiv.Perm State)).map fun π =>
      decide ((stateEquiv (π (encode k₁))).1 = (stateEquiv (π (encode k₂))).1)
  have hswap :
      idealPermNullifierCollisionGame stateEquiv encode =
        (PMF.uniformOfFintype Key).bind fun k₁ => (PMF.uniformOfFintype Key).bind (hit k₁) := by
    unfold idealPermNullifierCollisionGame
    dsimp only [hit]
    pmf_swap
  let qTail : ℝ≥0∞ :=
    ((Fintype.card Tail - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card State - 1 : ℕ) : ℝ≥0∞)⁻¹
  have hinner (k₁ : Key) :
      ((PMF.uniformOfFintype Key).bind (hit k₁)) true =
        (Fintype.card Key : ℝ≥0∞)⁻¹ +
          (((Fintype.card Key - 1 : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹) * qTail := by
    rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
    have hdiag : PMF.uniformOfFintype Key k₁ * hit k₁ k₁ true = (Fintype.card Key : ℝ≥0∞)⁻¹ := by
      have hconst : hit k₁ k₁ = PMF.pure true := by
        simp only [hit, decide_true]
        exact PMF.map_const _ _
      rw [hconst, PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply]
    have hterm (k₂ : Key) (hk₂ : k₂ ∈ Finset.univ.erase k₁) :
        PMF.uniformOfFintype Key k₂ * hit k₁ k₂ true = (Fintype.card Key : ℝ≥0∞)⁻¹ * qTail := by
      have hne := henc.ne (Finset.ne_of_mem_erase hk₂).symm
      have hden : ((Fintype.card State - 1 : ℕ) : ℝ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩)).ne'
      have hdist := congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
        (idealPermNullifierCollision_distinct stateEquiv hne)
      rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ENNReal.coe_mul,
        ENNReal.coe_inv hden, ENNReal.coe_natCast, ENNReal.coe_natCast] at hdist
      rw [PMF.uniformOfFintype_apply, hdist]
    rw [hdiag, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have htrue :
      (idealPermNullifierCollisionGame stateEquiv encode) true =
        (Fintype.card Key : ℝ≥0∞)⁻¹ +
          (((Fintype.card Key - 1 : ℕ) : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹) * qTail := by
    rw [hswap, PMF.bind_apply]
    simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, htrue]
  have hKey_pos : (0 : ℝ) < (Fintype.card Key : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hState_sub_ne : ((Fintype.card State - 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hKey_ne : (Fintype.card Key : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  dsimp only [qTail]
  ennreal_to_real
  unfold idealPermNullifierCollisionFormula
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  field_simp [hKey_pos.ne']

omit [Fintype Tail] in
/-- **General upper bound (`|Key|⁻¹ + |Digest|⁻¹`)**: for any `stateEquiv : State ≃ Digest × Tail`
and injective `encode : Key → State`, the ideal-permutation nullifier-collision probability is at
most `|Key|⁻¹ + |Digest|⁻¹`. -/
theorem idealPermNullifierCollision_le [Fintype Digest]
    (stateEquiv : State ≃ Digest × Tail) (encode : Key → State)
    (henc : Function.Injective encode) :
    (Game.succProbability (idealPermNullifierCollisionGame stateEquiv encode) : ℝ) ≤
      (Fintype.card Key : ℝ)⁻¹ + (Fintype.card Digest : ℝ)⁻¹ := by
  by_cases hState : 2 ≤ Fintype.card State
  · have : Nonempty State := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty Digest := ⟨(stateEquiv (Classical.arbitrary State)).1⟩
    have : Finite Tail := Finite.of_injective
      (fun t : Tail => stateEquiv.symm (Classical.arbitrary Digest, t))
      fun _ _ h => (Prod.mk.inj (stateEquiv.symm.injective h)).2
    let : Fintype Tail := Fintype.ofFinite Tail
    rw [idealPermNullifierCollision_eq stateEquiv encode henc hState]
    unfold idealPermNullifierCollisionFormula
    have hcard : Fintype.card State = Fintype.card Digest * Fintype.card Tail := by
      simpa [Fintype.card_prod] using Fintype.card_congr stateEquiv
    have hD_pos : (0 : ℝ) < Fintype.card Digest := Nat.cast_pos.mpr Fintype.card_pos
    have hS_sub_pos : (0 : ℝ) < ((Fintype.card State - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hK_le : 1 - (Fintype.card Key : ℝ)⁻¹ ≤ 1 := by
      have : (0 : ℝ) ≤ (Fintype.card Key : ℝ)⁻¹ := by positivity
      linarith
    have hfrac :
        ((Fintype.card Tail - 1 : ℕ) : ℝ) / ((Fintype.card State - 1 : ℕ) : ℝ) ≤
          (Fintype.card Digest : ℝ)⁻¹ := by
      rw [div_le_iff₀ hS_sub_pos]
      have hmul :
          (Fintype.card Digest : ℝ) * ((Fintype.card Tail - 1 : ℕ) : ℝ) ≤
            ((Fintype.card State - 1 : ℕ) : ℝ) := by
        have hnat : Fintype.card Digest * (Fintype.card Tail - 1) ≤ Fintype.card State - 1 := by
          rw [hcard, Nat.mul_sub_left_distrib, mul_one]
          exact Nat.sub_le_sub_left Fintype.card_pos _
        exact_mod_cast hnat
      calc
        ((Fintype.card Tail - 1 : ℕ) : ℝ)
            = (Fintype.card Digest : ℝ)⁻¹ *
                ((Fintype.card Digest : ℝ) * ((Fintype.card Tail - 1 : ℕ) : ℝ)) := by
              field_simp [hD_pos.ne']
        _ ≤ (Fintype.card Digest : ℝ)⁻¹ * ((Fintype.card State - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
    have hnonneg :
        (0 : ℝ) ≤ ((Fintype.card Tail - 1 : ℕ) : ℝ) / ((Fintype.card State - 1 : ℕ) : ℝ) := by
      positivity
    have hprod :
        (1 - (Fintype.card Key : ℝ)⁻¹) *
          ((Fintype.card Tail - 1 : ℕ) : ℝ) / ((Fintype.card State - 1 : ℕ) : ℝ) ≤
          (Fintype.card Digest : ℝ)⁻¹ := by
      rw [mul_div_assoc]
      exact (mul_le_of_le_one_left hnonneg hK_le).trans hfrac
    linarith
  · have hKey_le_State : Fintype.card Key ≤ Fintype.card State :=
      Fintype.card_le_of_injective encode henc
    have hKey_pos : 1 ≤ Fintype.card Key := Fintype.card_pos
    have hKey_eq : Fintype.card Key = 1 := by omega
    have hprob :
        (Game.succProbability (idealPermNullifierCollisionGame stateEquiv encode) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have hD_nonneg : (0 : ℝ) ≤ (Fintype.card Digest : ℝ)⁻¹ := by positivity
    rw [hKey_eq, Nat.cast_one, inv_one]
    linarith

end GenericIdealPerm

/-! ### VOLE-IHAT `Keccak-p[800, 12]` specialization (`24`-byte nullifiers, `κ`-bit keys) -/

section VoleIhatKP800

/-- Exact VOLE-IHAT ideal-permutation nullifier-collision probability for key length `κ` bits
under `Keccak-p[800, 12]` truncated to `192` bits (`608`-bit tail):
`2^{-κ} + (1 - 2^{-κ}) * (2^608 - 1) / (2^800 - 1)`. -/
@[expose] noncomputable def voleIhatNullifierCollisionProb (κ : ℕ) : ℝ :=
  idealPermNullifierCollisionFormula (2 ^ κ) (2 ^ 608) (2 ^ 800)

private lemma one_lt_two_pow_pos {n : ℕ} (hn : 0 < n) : 1 < 2 ^ n :=
  Nat.one_lt_pow hn.ne' (by decide)

private lemma two_pow_sub_div_le (a b c : ℕ) (hc : a + b = c) (hb : 0 < b) :
    ((2 ^ b - 1 : ℕ) : ℝ) / ((2 ^ c - 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ a)⁻¹ := by
  subst hc
  have hden : (0 : ℝ) < ((2 ^ (a + b) - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (one_lt_two_pow_pos (Nat.add_pos_right a hb)))
  rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  have hnat : 2 ^ a * (2 ^ b - 1) ≤ 2 ^ (a + b) - 1 := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
    exact Nat.sub_le_sub_left (Nat.one_le_pow a 2 (by decide)) (2 ^ (a + b))
  exact_mod_cast hnat

/-- Exact VOLE-IHAT nullifier-collision probability for any injective `κ`-bit key encoding into
`FixedBytes 100` (`Keccak-p[800, 12]`) with `24`-byte (`192`-bit) nullifier output
(`ihatDeriveOutputEquiv`). -/
theorem voleIhatNullifierCollision_exact (κ : ℕ)
    (encode : (Fin κ → Bool) → FixedBytes 100) (henc : Function.Injective encode) :
    (Game.succProbability
        (idealPermNullifierCollisionGame ihatDeriveOutputEquiv encode) : ℝ) =
      voleIhatNullifierCollisionProb κ := by
  have h2 : 2 ≤ Fintype.card (FixedBytes 100) := by
    rw [FixedBytes.card]
    simpa only [pow_one] using
      Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 8 * 100 by decide)
  rw [idealPermNullifierCollision_eq ihatDeriveOutputEquiv encode henc h2,
    voleIhatNullifierCollisionProb]
  have hK : Fintype.card (Fin κ → Bool) = 2 ^ κ := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hT : Fintype.card (FixedBytes 76) = 2 ^ 608 := by
    rw [FixedBytes.card, show 8 * 76 = 608 by decide]
  have hS : Fintype.card (FixedBytes 100) = 2 ^ 800 := by
    rw [FixedBytes.card, show 8 * 100 = 800 by decide]
  rw [hK, hT, hS]

/-- General VOLE-IHAT upper bound (`2^{-κ} + 2^{-192}`) for any key bit-length `κ`. -/
theorem voleIhatNullifierCollision_le_general (κ : ℕ) :
    voleIhatNullifierCollisionProb κ ≤ ((2 : ℝ) ^ κ)⁻¹ + ((2 : ℝ) ^ 192)⁻¹ := by
  unfold voleIhatNullifierCollisionProb idealPermNullifierCollisionFormula
  have hK : 1 - ((2 : ℝ) ^ κ)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ κ)⁻¹ := by positivity
    linarith
  have hfrac : ((2 ^ 608 - 1 : ℕ) : ℝ) / ((2 ^ 800 - 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 192)⁻¹ :=
    two_pow_sub_div_le 192 608 800 rfl (by decide)
  have hnonneg : (0 : ℝ) ≤ ((2 ^ 608 - 1 : ℕ) : ℝ) / ((2 ^ 800 - 1 : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod :
      (1 - ((2 : ℝ) ^ κ)⁻¹) * ((2 ^ 608 - 1 : ℕ) : ℝ) / ((2 ^ 800 - 1 : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ 192)⁻¹ := by
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_left hnonneg hK).trans hfrac
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact add_le_add le_rfl hprod

/-- **Sufficiency of `192 ≤ κ` (matching `vole-mole-rs`'s `R_BYTES = 24`):**
whenever `192 ≤ κ`, the VOLE-IHAT nullifier-collision probability is at most `2^{-191}`. -/
theorem voleIhatNullifierCollision_le_of_ge_192 {κ : ℕ} (hκ : 192 ≤ κ) :
    voleIhatNullifierCollisionProb κ ≤ ((2 : ℝ) ^ 191)⁻¹ := by
  refine (voleIhatNullifierCollision_le_general κ).trans ?_
  have hmono : ((2 : ℝ) ^ κ)⁻¹ ≤ ((2 : ℝ) ^ 192)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hκ)
  have hsum : ((2 : ℝ) ^ 192)⁻¹ + ((2 : ℝ) ^ 192)⁻¹ = ((2 : ℝ) ^ 191)⁻¹ := by
    rw [show (192 : ℕ) = 191 + 1 by rfl, pow_succ]
    field_simp
    ring
  linarith

/-- **Refutation for `κ ≤ 191` (in particular `κ = 128`):**
for every `κ ≤ 191`, the exact ideal-permutation nullifier-collision probability strictly exceeds
`2^{-191}`. -/
theorem voleIhatNullifierCollision_gt_inv_pow_191 {κ : ℕ} (hhi : κ ≤ 191) :
    ((2 : ℝ) ^ 191)⁻¹ < voleIhatNullifierCollisionProb κ := by
  rcases Nat.eq_zero_or_pos κ with rfl | hlo
  · unfold voleIhatNullifierCollisionProb idealPermNullifierCollisionFormula
    simp only [pow_zero, Nat.cast_one, inv_one, sub_self, zero_mul, zero_div, add_zero]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by decide))
  · unfold voleIhatNullifierCollisionProb idealPermNullifierCollisionFormula
    have hge : ((2 : ℝ) ^ 191)⁻¹ ≤ ((2 : ℝ) ^ κ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hhi)
    have hlt1 : ((2 : ℝ) ^ κ)⁻¹ < 1 := by
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ κ := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ κ := pow_le_pow_right₀ (by norm_num) hlo
        linarith
      exact inv_lt_one_of_one_lt₀ hgt1
    have hterm_pos :
        0 < (1 - ((2 : ℝ) ^ κ)⁻¹) * ((2 ^ 608 - 1 : ℕ) : ℝ) / ((2 ^ 800 - 1 : ℕ) : ℝ) := by
      have h1 : 0 < 1 - ((2 : ℝ) ^ κ)⁻¹ := sub_pos.mpr hlt1
      have h2 : (0 : ℝ) < ((2 ^ 608 - 1 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (one_lt_two_pow_pos (by decide)))
      have h3 : (0 : ℝ) < ((2 ^ 800 - 1 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (one_lt_two_pow_pos (by decide)))
      positivity
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith

/-- Concrete `κ = 128` witness: the exact nullifier-collision probability strictly exceeds
`2^{-128} = 2^{63} * 2^{-191}`. -/
theorem voleIhatNullifierCollision_128_gt :
    ((2 : ℝ) ^ 128)⁻¹ < voleIhatNullifierCollisionProb 128 ∧
      ((2 : ℝ) ^ 128)⁻¹ = (2 : ℝ) ^ 63 * ((2 : ℝ) ^ 191)⁻¹ := by
  refine ⟨?_, ?_⟩
  · unfold voleIhatNullifierCollisionProb idealPermNullifierCollisionFormula
    have hlt1 : ((2 : ℝ) ^ 128)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by decide))
    have h1 : 0 < 1 - ((2 : ℝ) ^ 128)⁻¹ := sub_pos.mpr hlt1
    have h2 : (0 : ℝ) < ((2 ^ 608 - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (one_lt_two_pow_pos (by decide)))
    have h3 : (0 : ℝ) < ((2 ^ 800 - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (one_lt_two_pow_pos (by decide)))
    have hterm : 0 < (1 - ((2 : ℝ) ^ 128)⁻¹) * ((2 ^ 608 - 1 : ℕ) : ℝ) /
        ((2 ^ 800 - 1 : ℕ) : ℝ) := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  · rw [show (191 : ℕ) = 128 + 63 by rfl, pow_add]
    field_simp

end VoleIhatKP800

end Cslib.Crypto.AnonymousToken.VoleIHAT
