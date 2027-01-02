/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PietrzakVDF
public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import Init.Data.Nat.PowMod
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Wesolowski VDF: Algebraic Completeness, Root Combination, and Finite-Challenge Bounds

This module formalizes deterministic group-algebraic completeness, discrepancy-root extraction and
combination, small-order forgery witnesses, and finite-challenge `PMF` acceptance bounds as
intermediate steps toward Wesolowski's verifiable delay function (VDF) proof protocol over an
arbitrary commutative group `[CommGroup G]`:

* `prove x T ℓ := x ^ (2 ^ T / ℓ)` and `verify x y π T ℓ := π ^ ℓ * x ^ (2 ^ T % ℓ) = y` (with a
  computable `Decidable` instance backed by `Nat.powMod`).
* Completeness (`verify_prove`), exact discrepancy-root equivalence (`verify_iff`), coprime
  proof uniqueness in finite groups (`eq_prove_of_verify_of_coprime`), two-challenge Bézout root
  combination (`extractCombinedRoot_of_two_verifies`), small-order / order-2 (`-1`) subgroup forgery
  (`forge_of_order_dvd`, `forge_of_sq_eq_one`), and finite-challenge `PMF` verifier bounds
  (`probVerify`, `probVerify_true_eq`, `probVerify_eq_pure_true_of_eval`,
  `probVerify_eq_pure_false_of_no_root`, `probVerify_true_le_inv_card_of_coprime_no_combine`).

It reuses `Cslib.Crypto.Protocols.PietrzakVDF.{eval, iterSquare, iterSquare_eq_eval}` for the
underlying sequential squaring specification `x ^ (2 ^ T)` and `T`-step computation.

## Main definitions

* `Cslib.Crypto.Protocols.WesolowskiVDF.prove`, `Cslib.Crypto.Protocols.WesolowskiVDF.verify`:
  prover output and verifier predicate (with computable `instDecidableVerify`).
* `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify`: random-challenge verifier over a nonempty
  finite set `P : Finset ℕ`.

## Main results

Deterministic algebraic steps and finite-`PMF` acceptance bounds in a fixed commutative group `G`
(without PPT efficiency bounds, interactive/Fiat–Shamir challenge hashing, or hardness assumptions):

* `Cslib.Crypto.Protocols.WesolowskiVDF.verify_prove`: exact completeness of `prove` under
  `verify`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.verify_iff`: `verify x y π T ℓ` holds if and only if
  `π * (prove x T ℓ)⁻¹` is an `ℓ`-th root of `y * (eval x T)⁻¹`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.extractRoot_of_verify`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.eq_eval_of_verify_of_card_dvd`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.orderOf_extractRoot_of_verify`: discrepancy-root
  extraction and group-order obstructions.
* `Cslib.Crypto.Protocols.WesolowskiVDF.eq_of_verify_of_coprime`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.eq_prove_of_verify_of_coprime`: uniqueness of accepting
  proofs for any claim `(x, y, T)` (and for `eval x T`) when `ℓ` is coprime to `Fintype.card G`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.card_verify_le_one_of_lt_orderOf`: at most one challenge
  `c` with `2 ^ T < lOf c` (and `lOf c < orderOf π` when `π ≠ 1`) verifies a fixed false claim.
* `Cslib.Crypto.Protocols.WesolowskiVDF.extractCombinedRoot_of_two_verifies`: combining two
  accepting proofs under coprime challenges `ℓ₁, ℓ₂` into an `(ℓ₁ * ℓ₂)`-th root of
  `y * (eval x T)⁻¹`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.forge_of_order_dvd`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.forge_of_sq_eq_one`: forging against small-order
  discrepancies (in particular order-2 elements like `-1` under odd challenges).
* `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_true_eq`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_eq_pure_true_of_eval`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_eq_pure_false_of_no_root`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_true_le_inv_card_of_coprime_no_combine`:
  challenge-set acceptance probability, pure-`true`/`false` extremes, and `|P|⁻¹` acceptance
  bound when `y * (eval x T)⁻¹` has no combined `(ℓ₁ * ℓ₂)`-th root.

## Scope

* Only deterministic group-algebraic identities and finite-`PMF` acceptance bounds over a fixed
  commutative group `G` are formalized; computational PPT models, time-lock / sequentiality
  hardness, the Adaptive Root Assumption, Fiat–Shamir random-oracle challenge hashing, and
  quotient-group reductions (`G / {±1}`) are out of scope.
* `probVerify_true_le_inv_card_of_coprime_no_combine` assumes `y * (eval x T)⁻¹` admits no
  `(ℓ₁ * ℓ₂)`-th root in `G` for distinct `ℓ₁, ℓ₂ ∈ P`, which only applies to groups/discrepancies
  lacking combined roots (not to finite groups with `gcd(ℓ, |G|) = 1` where Adaptive Root hardness
  is required).
## References

[Wesolowski2019], §4 (printed pp. 388–390; locator not verified), gives the public-coin proof
exponent, the verification equation, and the discrepancy-root identity formalized by `prove`,
`verify`, and `verify_iff`. The paper draws a prime challenge from an interval. Here the algebraic
identities hold for any natural challenge, including zero. Remark 4 (locator not verified)
describes the order-two case. The two-challenge Bézout identity and the conditional counting bound
for a supplied finite set are derived here from the discrepancy-root identity.
-/

public section

namespace Cslib.Crypto.Protocols.WesolowskiVDF

open Cslib.Crypto.Protocols.PietrzakVDF (eval)
open Cslib.Probability
open scoped ENNReal

section Core

variable {G : Type*} [CommGroup G]

/-- Wesolowski prover output `π = x ^ ⌊2 ^ T / ℓ⌋`. -/
@[expose] def prove (x : G) (T ℓ : ℕ) : G :=
  x ^ (2 ^ T / ℓ)

/-- Propositional Wesolowski verifier: `π ^ ℓ * x ^ (2 ^ T % ℓ) = y`. -/
@[expose] def verify (x y π : G) (T ℓ : ℕ) : Prop :=
  π ^ ℓ * x ^ (2 ^ T % ℓ) = y

/-- Computable `Decidable` instance for `verify`. For positive `ℓ`, `Nat.powMod` computes the
remainder without materializing `2 ^ T`. -/
instance instDecidableVerify [DecidableEq G] (x y π : G) (T ℓ : ℕ) :
    Decidable (verify x y π T ℓ) :=
  decidable_of_iff (π ^ ℓ * x ^ Nat.powMod 2 T ℓ = y) (by simp only [verify, Nat.powMod_def])

/-- Honest completeness: `prove x T ℓ` always satisfies `verify x (eval x T) (prove x T ℓ) T ℓ`. -/
theorem verify_prove (x : G) (T ℓ : ℕ) : verify x (eval x T) (prove x T ℓ) T ℓ := by
  simp only [verify, prove, eval, ← pow_mul, ← pow_add]
  rw [mul_comm (2 ^ T / ℓ) ℓ, Nat.div_add_mod (2 ^ T) ℓ]

end Core

section Extraction

variable {G : Type*} [CommGroup G]

/-- Discrepancy root characterization: `verify x y π T ℓ` holds if and only if
`π * (prove x T ℓ)⁻¹` is an `ℓ`-th root of `y * (eval x T)⁻¹`. -/
theorem verify_iff {x y π : G} {T ℓ : ℕ} :
    verify x y π T ℓ ↔ (π * (prove x T ℓ)⁻¹) ^ ℓ = y * (eval x T)⁻¹ := by
  have hcomp : (prove x T ℓ) ^ ℓ * x ^ (2 ^ T % ℓ) = eval x T := verify_prove x T ℓ
  rw [verify, mul_pow, inv_pow, ← hcomp, mul_inv_rev, mul_comm (x ^ (2 ^ T % ℓ))⁻¹, ← mul_assoc,
    mul_right_comm y, mul_right_cancel_iff, eq_mul_inv_iff_mul_eq]

/-- Discrepancy root extraction: if `y ≠ eval x T` and `verify x y π T ℓ`, then
`u = y * (eval x T)⁻¹ ≠ 1`, `w = π * (prove x T ℓ)⁻¹ ≠ 1`, `ℓ ≠ 0`, and `w ^ ℓ = u`. -/
theorem extractRoot_of_verify {x y π : G} {T ℓ : ℕ}
    (hne : y ≠ eval x T) (hver : verify x y π T ℓ) :
    let u := y * (eval x T)⁻¹
    let w := π * (prove x T ℓ)⁻¹
    u ≠ 1 ∧ w ≠ 1 ∧ ℓ ≠ 0 ∧ w ^ ℓ = u := by
  intro u w
  have hu : u ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  have hpow : w ^ ℓ = u := verify_iff.mp hver
  have hw : w ≠ 1 := fun h => hu (by rw [← hpow, h, one_pow])
  have hl : ℓ ≠ 0 := fun h => hu (by rw [← hpow, h, pow_zero])
  exact ⟨hu, hw, hl, hpow⟩

/-- If `Fintype.card G ∣ ℓ`, every `ℓ`-th power in `G` is `1`, so verification forces
`y = eval x T`. -/
theorem eq_eval_of_verify_of_card_dvd [Fintype G] {x y π : G} {T ℓ : ℕ}
    (hdvd : Fintype.card G ∣ ℓ) (hver : verify x y π T ℓ) :
    y = eval x T := by
  by_contra hne
  obtain ⟨hu, _, _, hpow⟩ := extractRoot_of_verify hne hver
  obtain ⟨k, rfl⟩ := hdvd
  rw [pow_mul, pow_card_eq_one, one_pow] at hpow
  exact hu hpow.symm

/-- Order properties of the extracted root `w = π * (prove x T ℓ)⁻¹` and discrepancy
`u = y * (eval x T)⁻¹`: `¬ (orderOf w ∣ ℓ)` and `orderOf u ∣ orderOf w`. -/
theorem orderOf_extractRoot_of_verify {x y π : G} {T ℓ : ℕ}
    (hne : y ≠ eval x T) (hver : verify x y π T ℓ) :
    let u := y * (eval x T)⁻¹
    let w := π * (prove x T ℓ)⁻¹
    ¬ (orderOf w ∣ ℓ) ∧ orderOf u ∣ orderOf w := by
  intro u w
  obtain ⟨hu, _, _, hpow⟩ := extractRoot_of_verify hne hver
  refine ⟨fun hdvd => hu (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdvd)), ?_⟩
  change orderOf (y * (eval x T)⁻¹) ∣ orderOf (π * (prove x T ℓ)⁻¹)
  rw [← hpow]
  exact orderOf_pow_dvd ℓ

/-- Uniqueness of valid proofs for any claim `(x, y, T)` when `ℓ` is coprime to
`Fintype.card G`: at most one proof `π` satisfies `verify x y π T ℓ`. -/
theorem eq_of_verify_of_coprime [Fintype G] {x y π₁ π₂ : G} {T ℓ : ℕ}
    (hcop : Nat.Coprime ℓ (Fintype.card G))
    (h₁ : verify x y π₁ T ℓ) (h₂ : verify x y π₂ T ℓ) :
    π₁ = π₂ := by
  have hcard : (Nat.card G).Coprime ℓ := by rw [Nat.card_eq_fintype_card]; exact hcop.symm
  have hpow : π₁ ^ ℓ = π₂ ^ ℓ := by
    have hmul := (verify_iff.mp h₁).trans (verify_iff.mp h₂).symm
    rw [mul_pow, mul_pow] at hmul
    exact mul_right_cancel hmul
  exact (powCoprime hcard).injective hpow

/-- Uniqueness of valid proofs when `ℓ` is coprime to the group order `Fintype.card G`: if `π`
passes verification for `y = eval x T`, then `π = prove x T ℓ`. -/
theorem eq_prove_of_verify_of_coprime [Fintype G] {x π : G} {T ℓ : ℕ}
    (hver : verify x (eval x T) π T ℓ) (hcop : Nat.Coprime ℓ (Fintype.card G)) :
    π = prove x T ℓ :=
  eq_of_verify_of_coprime hcop hver (verify_prove x T ℓ)

/-- Fixed-claim pre-challenge collision bound: if `2 ^ T < lOf c` for every challenge `c`,
`π ≠ 1 → ∀ c : Chall, lOf c < orderOf π`, and `lOf` is injective, then any fixed cheating claim
`(x, y, T, π)` with `y ≠ eval x T` satisfies `verify x y π T (lOf c)` for at most one challenge
`c`. -/
theorem card_verify_le_one_of_lt_orderOf {Chall : Type*} [DecidableEq G] [Fintype Chall]
    (lOf : Chall → ℕ) (hinj : Function.Injective lOf)
    {x y π : G} {T : ℕ} (hne : y ≠ eval x T)
    (hgt : ∀ c : Chall, 2 ^ T < lOf c)
    (hlt : π ≠ 1 → ∀ c : Chall, lOf c < orderOf π) :
    (Finset.univ.filter fun c : Chall => verify x y π T (lOf c)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
  have hv₁ : verify x y π T (lOf c₁) := (Finset.mem_filter.mp hc₁).2
  have hv₂ : verify x y π T (lOf c₂) := (Finset.mem_filter.mp hc₂).2
  have hq (c : Chall) : prove x T (lOf c) = 1 := by
    simp [prove, Nat.div_eq_of_lt (hgt c)]
  have hp₁ : π ^ lOf c₁ = y * (eval x T)⁻¹ := by
    simpa [hq c₁] using verify_iff.mp hv₁
  have hp₂ : π ^ lOf c₂ = y * (eval x T)⁻¹ := by
    simpa [hq c₂] using verify_iff.mp hv₂
  have hπ : π ≠ 1 := fun h => by
    have ⟨hu, _, _, _⟩ := extractRoot_of_verify hne hv₁
    rw [h, one_pow] at hp₁
    exact hu hp₁.symm
  have hord_lt (a b : Chall) (hab : lOf a < lOf b) (ha : π ^ lOf a = y * (eval x T)⁻¹)
      (hb : π ^ lOf b = y * (eval x T)⁻¹) : False := by
    have hdiff : π ^ (lOf b - lOf a) = 1 := by
      have heq : π ^ (lOf b - lOf a) * π ^ lOf a = 1 * π ^ lOf a := by
        rw [← pow_add, Nat.sub_add_cancel hab.le, one_mul, hb, ha]
      exact mul_right_cancel heq
    have hdvd : orderOf π ∣ (lOf b - lOf a) := orderOf_dvd_of_pow_eq_one hdiff
    have hle : orderOf π ≤ lOf b - lOf a := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdvd
    have hltb : lOf b < orderOf π := hlt hπ b
    omega
  by_contra hne_c
  rcases lt_or_gt_of_ne (fun h => hne_c (hinj h)) with hlt12 | hgt12
  · exact hord_lt c₁ c₂ hlt12 hp₁ hp₂
  · exact hord_lt c₂ c₁ hgt12 hp₂ hp₁

private def combineRoots (w₁ w₂ : G) (ℓ₁ ℓ₂ : ℕ) : G :=
  w₂ ^ Nat.gcdA ℓ₁ ℓ₂ * w₁ ^ Nat.gcdB ℓ₁ ℓ₂

private theorem combineRoots_pow {w₁ w₂ u : G} {ℓ₁ ℓ₂ : ℕ} (hcop : Nat.Coprime ℓ₁ ℓ₂)
    (h₁ : w₁ ^ ℓ₁ = u) (h₂ : w₂ ^ ℓ₂ = u) :
    combineRoots w₁ w₂ ℓ₁ ℓ₂ ^ (ℓ₁ * ℓ₂) = u := by
  have hbez : (ℓ₁ : ℤ) * Nat.gcdA ℓ₁ ℓ₂ + (ℓ₂ : ℤ) * Nat.gcdB ℓ₁ ℓ₂ = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  have heq : w₁ ^ (ℓ₁ : ℤ) = w₂ ^ (ℓ₂ : ℤ) := by
    rw [zpow_natCast, zpow_natCast, h₁, h₂]
  have hpow₁ : (combineRoots w₁ w₂ ℓ₁ ℓ₂) ^ (ℓ₁ : ℤ) = w₂ :=
    (Commute.all w₁ w₂).zpow_mul_zpow_zpow_eq_right hbez heq
  rw [pow_mul, ← zpow_natCast (combineRoots w₁ w₂ ℓ₁ ℓ₂) ℓ₁, hpow₁, h₂]

/-- Two forged Wesolowski proofs for the same `(x, y, T)` under coprime challenges `ℓ₁, ℓ₂`
combine via Bézout coefficients into an explicit `(ℓ₁ * ℓ₂)`-th root of `y * (eval x T)⁻¹`. -/
theorem extractCombinedRoot_of_two_verifies {x y π₁ π₂ : G} {T ℓ₁ ℓ₂ : ℕ}
    (hcop : Nat.Coprime ℓ₁ ℓ₂) (h₁ : verify x y π₁ T ℓ₁) (h₂ : verify x y π₂ T ℓ₂) :
    ((π₂ * (prove x T ℓ₂)⁻¹) ^ Nat.gcdA ℓ₁ ℓ₂ *
        (π₁ * (prove x T ℓ₁)⁻¹) ^ Nat.gcdB ℓ₁ ℓ₂) ^ (ℓ₁ * ℓ₂) = y * (eval x T)⁻¹ :=
  combineRoots_pow hcop (verify_iff.mp h₁) (verify_iff.mp h₂)

/-- Forgery using a discrepancy `u` whose order divides `d` whenever `Nat.Coprime ℓ d`:
`π := u ^ Nat.gcdA ℓ d * prove x T ℓ` makes `verify x (u * eval x T) π T ℓ` hold. -/
theorem forge_of_order_dvd {x u : G} {T ℓ d : ℕ} (hud : u ^ d = 1) (hcop : Nat.Coprime ℓ d) :
    verify x (u * eval x T) (u ^ Nat.gcdA ℓ d * prove x T ℓ) T ℓ := by
  rw [verify_iff, mul_inv_cancel_right, mul_inv_cancel_right, ← zpow_natCast]
  have hbez : (ℓ : ℤ) * Nat.gcdA ℓ d + (d : ℤ) * Nat.gcdB ℓ d = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  have heq : (1 : G) ^ (ℓ : ℤ) = u ^ (d : ℤ) := by
    rw [one_zpow, zpow_natCast, hud]
  simpa only [one_zpow, mul_one] using
    (Commute.all (1 : G) u).zpow_mul_zpow_zpow_eq_right hbez heq

/-- Forgery against order-2 discrepancy elements (`u ^ 2 = 1`, e.g. `u = -1` in `(ZMod N)ˣ`): for
every odd challenge `ℓ`, `π := u * prove x T ℓ` is accepted for `y = u * eval x T`. -/
theorem forge_of_sq_eq_one {x u : G} {T ℓ : ℕ} (hu : u ^ 2 = 1) (hodd : ℓ % 2 = 1) :
    verify x (u * eval x T) (u * prove x T ℓ) T ℓ := by
  rw [verify_iff, mul_inv_cancel_right, mul_inv_cancel_right]
  calc u ^ ℓ = u ^ (2 * (ℓ / 2) + ℓ % 2) := by rw [Nat.div_add_mod ℓ 2]
    _ = (u ^ 2) ^ (ℓ / 2) * u ^ (ℓ % 2) := by rw [pow_add, pow_mul]
    _ = u := by rw [hu, one_pow, one_mul, hodd, pow_one]

end Extraction

section Probabilistic

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Random-challenge Wesolowski verifier: draws `ℓ` uniformly from nonempty finite challenge set
`P` and decides `verify x y (π ℓ) T ℓ`. -/
@[expose] noncomputable def probVerify (P : Finset ℕ) (hP : P.Nonempty) (x y : G)
    (π : ℕ → G) (T : ℕ) : PMF Bool :=
  (PMF.uniformOfFinset P hP).map fun ℓ => decide (verify x y (π ℓ) T ℓ)

/-- Exact acceptance probability of `probVerify`: the fraction of challenges in `P` whose proof
`π ℓ` passes `verify`. -/
theorem probVerify_true_eq (P : Finset ℕ) (hP : P.Nonempty) (x y : G) (π : ℕ → G) (T : ℕ) :
    probVerify P hP x y π T true =
      (P.filter fun ℓ => verify x y (π ℓ) T ℓ).card * (P.card : ℝ≥0∞)⁻¹ := by
  rw [probVerify, Cslib.Probability.PMF.map_decide_apply_true,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
  rfl

/-- Completeness of `probVerify`: honest proofs on `P` are accepted with probability `1`. -/
theorem probVerify_eq_pure_true_of_eval (P : Finset ℕ) (hP : P.Nonempty) (x : G) (π : ℕ → G)
    (T : ℕ) (hπ : ∀ ℓ ∈ P, π ℓ = prove x T ℓ) :
    probVerify P hP x (eval x T) π T = PMF.pure true := by
  rw [probVerify, Cslib.Probability.PMF.map_eq_pure_iff]
  intro ℓ hℓ
  rw [PMF.mem_support_uniformOfFinset_iff] at hℓ
  rw [hπ ℓ hℓ, decide_eq_true_eq]
  exact verify_prove x T ℓ

/-- If no challenge `ℓ ∈ P` admits an `ℓ`-th root of `y * (eval x T)⁻¹` in `G`, then `probVerify`
rejects with probability `1`. -/
theorem probVerify_eq_pure_false_of_no_root (P : Finset ℕ) (hP : P.Nonempty) (x y : G)
    (π : ℕ → G) (T : ℕ) (hno : ∀ ℓ ∈ P, ¬ ∃ w : G, w ^ ℓ = y * (eval x T)⁻¹) :
    probVerify P hP x y π T = PMF.pure false := by
  rw [probVerify, Cslib.Probability.PMF.map_eq_pure_iff]
  intro ℓ hℓ
  rw [PMF.mem_support_uniformOfFinset_iff] at hℓ
  rw [decide_eq_false_iff_not]
  exact fun hver => hno ℓ hℓ ⟨_, verify_iff.mp hver⟩

/-- `1 / |P|` finite-challenge acceptance bound: for a nonempty challenge set `P` of pairwise
coprime exponents, if `y * (eval x T)⁻¹` has no `(ℓ₁ * ℓ₂)`-th root in `G` for any distinct
`ℓ₁, ℓ₂ ∈ P`, then `probVerify` accepts with probability at most `|P|⁻¹`. This algebraic bound
applies only to groups and discrepancies lacking combined roots, not to finite groups where
`gcd(ℓ, |G|) = 1` and computational Adaptive Root security is required. -/
theorem probVerify_true_le_inv_card_of_coprime_no_combine (P : Finset ℕ) (hP : P.Nonempty)
    (x y : G) (π : ℕ → G) (T : ℕ)
    (hcop : ∀ ℓ₁ ∈ P, ∀ ℓ₂ ∈ P, ℓ₁ ≠ ℓ₂ → Nat.Coprime ℓ₁ ℓ₂)
    (hnoprod : ∀ ℓ₁ ∈ P, ∀ ℓ₂ ∈ P, ℓ₁ ≠ ℓ₂ → ¬ ∃ w : G, w ^ (ℓ₁ * ℓ₂) = y * (eval x T)⁻¹) :
    probVerify P hP x y π T true ≤ (P.card : ℝ≥0∞)⁻¹ := by
  rw [probVerify_true_eq]
  have hcard : (P.filter fun ℓ => verify x y (π ℓ) T ℓ).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ => ?_
    rw [Finset.mem_filter] at h₁ h₂
    by_contra hne
    exact hnoprod ℓ₁ h₁.left ℓ₂ h₂.left hne
      ⟨_, extractCombinedRoot_of_two_verifies (hcop ℓ₁ h₁.left ℓ₂ h₂.left hne) h₁.right h₂.right⟩
  calc ((P.filter fun ℓ => verify x y (π ℓ) T ℓ).card : ℝ≥0∞) * (P.card : ℝ≥0∞)⁻¹
      ≤ (1 : ℝ≥0∞) * (P.card : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
    _ = (P.card : ℝ≥0∞)⁻¹ := one_mul _

end Probabilistic

end Cslib.Crypto.Protocols.WesolowskiVDF
