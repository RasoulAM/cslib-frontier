/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.AuthenticatedTriple
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete soundness and simulation privacy bounds for `ProductRelation` and `AuthenticatedTriple`

This module lifts the corrupt-dealer soundness bounds and exact simulation privacy results of
`CslibFrontier/Crypto/Protocols/MPC/ProductRelation.lean`,
`CslibFrontier/Crypto/Protocols/MPC/ProductRelation/AuthenticatedTriple.lean`, and
`CslibFrontier/Crypto/Protocols/MPC/ProductRelation/Privacy.lean` to `Cslib.Crypto.Game.SuccWithin`
and `Cslib.Crypto.Game.IndistinguishableWithin`:

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelationSoundnessGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.macVerifyOpeningGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTripleSoundnessGame`: guarded cheating-and-
  acceptance soundness games against randomized `ProbComp` adversaries for corrupt-dealer triple
  checking and single-element MAC verification.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelationP1RealGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelationP1IdealGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelationP2RealGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelationP2IdealGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTripleP1RealGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTripleP1IdealGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTripleP2RealGame`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTripleP2IdealGame`: real and simulated
  privacy games for corrupt `P₁` and `P₂`.

## Main results

* `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelation_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.macVerifyOpening_succWithin`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTriple_succWithin`: unconditional corrupt-dealer
  and MAC-forgery soundness bounds (`(2 * m n) / (q n - m n - 1)`, `(q n : ℝ≥0)⁻¹`, and
  `14 / (q n - 8)`) over arbitrary `{Resource, Within}` (including `Within := fun _ _ _ => True`)
  under prime `q n` with `2 * m n < q n` / `14 < q n`.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelationP1_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelationP2_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTripleP1_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.authTripleP2_indistinguishableWithin`: exact
  `0`-error simulation privacy over arbitrary `{Resource, Within}` on valid input supports.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ProductRelation

open Cslib Cslib.Crypto
open scoped ENNReal NNReal

/-! ### 1. Guarded corrupt-dealer soundness and MAC forgery -/

/-- Guarded corrupt-dealer soundness game for `honestPartiesRun`: samples a randomized dealer
output `dd ← d n`, runs `honestPartiesRun` on `(dd.1, dd.2)`, and outputs `true` iff `(dd.1, dd.2)`
violates `ProductRelations` and either honest party accepts (`res.1 || res.2`). -/
@[expose] noncomputable def productRelationSoundnessGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n)
    (d : (n : ℕ) → ProbComp (PartyDeal (q n) (m n) × PartyDeal (q n) (m n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let dd ← d n
    let res ← honestPartiesRun (q n) (m n) (hm n) dd.1 dd.2
    return !decide (ProductRelations dd.1.triples dd.2.triples) && (res.1 || res.2)

/-- **Unconditional corrupt-dealer soundness (`Game.SuccWithin`)**: for prime `q n > 2 * m n`, every
randomized corrupt-dealer class `{Resource, Within}` (including `Within := fun _ _ _ => True`)
satisfies `Game.SuccWithin` on `productRelationSoundnessGame` at error
`(2 * m n : ℝ≥0) / ((q n - m n - 1 : ℕ) : ℝ≥0)`. -/
theorem productRelation_succWithin {Resource : Type*} (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n)
    (Within : ℕ → Resource →
      ((n : ℕ) → ProbComp (PartyDeal (q n) (m n) × PartyDeal (q n) (m n))) → Prop) :
    Game.SuccWithin (productRelationSoundnessGame q m hm) Within
      (fun n _ => (2 * m n : ℝ≥0) / ((q n - m n - 1 : ℕ) : ℝ≥0)) := by
  intro n _ d _
  have := (Fact.out (p := Nat.Prime (q n))).two_le
  have := hm n
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [PMF.toOuterMeasure_apply_singleton, productRelationSoundnessGame, ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun dd _ => ?_
  rw [bind_pure_comp, ProbComp.eval_map]
  by_cases hrel : ProductRelations dd.1.triples dd.2.triples
  · simp [hrel]
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : (fun res : Bool × Bool =>
        !decide (ProductRelations dd.1.triples dd.2.triples) && (res.1 || res.2)) ⁻¹' {true} =
        { res : Bool × Bool | res.1 = true ∨ res.2 = true } := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hrel, decide_false,
        Bool.not_false, Bool.true_and, Bool.or_eq_true]
    rw [hpre]
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (by omega : q n - m n - 1 ≠ 0)),
      ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast] using
      eval_honestPartiesRun_accept_le (hm n) hrel

/-- Guarded single-element MAC forgery game over uniform key `key : ZMod (q n)`: samples a
randomized adversary opening `c ← claimed n` before sampling `key`, and outputs `true` iff
`c ≠ (trueVal n, trueMac n)` and `verifyOpening` accepts. -/
@[expose] noncomputable def macVerifyOpeningGame (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (trueVal trueMac honestVal : (n : ℕ) → ZMod (q n))
    (claimed : (n : ℕ) → ProbComp (ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval do
    let c ← claimed n
    let key ← ProbComp.uniform (ZMod (q n))
    return decide (c ≠ (trueVal n, trueMac n)) &&
      decide (verifyOpening key (honestVal n) (key * (trueVal n + honestVal n) - trueMac n)
        c.1 c.2)

/-- **Unconditional single-element MAC forgery bound (`Game.SuccWithin`, `1 / q`)**: for prime
`q n`, every randomized adversary class `{Resource, Within}` (including
`Within := fun _ _ _ => True`) satisfies `Game.SuccWithin` on `macVerifyOpeningGame` at error
`(q n : ℝ≥0)⁻¹`. -/
theorem macVerifyOpening_succWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (trueVal trueMac honestVal : (n : ℕ) → ZMod (q n))
    (Within : ℕ → Resource → ((n : ℕ) → ProbComp (ZMod (q n) × ZMod (q n))) → Prop) :
    Game.SuccWithin (macVerifyOpeningGame q trueVal trueMac honestVal) Within
      (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n _ claimed _
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [PMF.toOuterMeasure_apply_singleton, macVerifyOpeningGame, ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun c _ => ?_
  rw [bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]
  by_cases hc : c = (trueVal n, trueMac n)
  · simp [hc]
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)), ENNReal.coe_natCast]
    have hpre : (fun key : ZMod (q n) => decide (c ≠ (trueVal n, trueMac n)) &&
        decide (verifyOpening key (honestVal n) (key * (trueVal n + honestVal n) - trueMac n)
          c.1 c.2)) ⁻¹' {true} =
        { key : ZMod (q n) | verifyOpening key (honestVal n)
          (key * (trueVal n + honestVal n) - trueMac n) c.1 c.2 } := by
      ext key
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hc, ne_eq,
        not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq]
    rw [hpre]
    exact toOuterMeasure_verifyOpening_le (q := q n) (trueVal := trueVal n) (trueMac := trueMac n)
      (honestVal := honestVal n) (claimedVal := c.1) (claimedMac := c.2)
      (by simpa only [Prod.mk.eta] using hc)

/-- Guarded corrupt-dealer soundness game for `honestAuthPartiesRun`: samples a randomized dealer
output `dd ← d n`, runs `honestAuthPartiesRun` on `(dd.1, dd.2)`, and outputs `true` iff the
extracted triple shares fail `PartyAuthTriple.Valid` under `(k1₁ n + k1₂ n, k2₁ n + k2₂ n)` and
either honest party accepts (`res.1 || res.2`). -/
@[expose] noncomputable def authTripleSoundnessGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n)
    (k1₁ k2₁ k1₂ k2₂ : (n : ℕ) → ZMod (q n))
    (d : (n : ℕ) → ProbComp (PartyDeal (q n) 7 × PartyDeal (q n) 7)) (n : ℕ) : Game :=
  ProbComp.eval do
    let dd ← d n
    let res ← honestAuthPartiesRun (q n) (hq n) (k1₁ n) (k2₁ n) (k1₂ n) (k2₂ n) dd.1 dd.2
    return !decide (PartyAuthTriple.Valid (k1₁ n + k1₂ n) (k2₁ n + k2₂ n)
      (extractTriple dd.1.triples) (extractTriple dd.2.triples)) && (res.1 || res.2)

/-- **Unconditional corrupt-dealer soundness for authenticated triples (`Game.SuccWithin`,
`14 / (q - 8)`)**: for prime `q n > 14`, every randomized corrupt-dealer class `{Resource, Within}`
(including `Within := fun _ _ _ => True`) satisfies `Game.SuccWithin` on `authTripleSoundnessGame`
at error `(14 : ℝ≥0) / ((q n - 8 : ℕ) : ℝ≥0)`. -/
theorem authTriple_succWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n)
    (k1₁ k2₁ k1₂ k2₂ : (n : ℕ) → ZMod (q n))
    (Within : ℕ → Resource → ((n : ℕ) → ProbComp (PartyDeal (q n) 7 × PartyDeal (q n) 7)) → Prop) :
    Game.SuccWithin (authTripleSoundnessGame q hq k1₁ k2₁ k1₂ k2₂) Within
      (fun n _ => (14 : ℝ≥0) / ((q n - 8 : ℕ) : ℝ≥0)) := by
  intro n _ d _
  have hlt : q n - 8 ≠ 0 := by have := hq n; omega
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [PMF.toOuterMeasure_apply_singleton, authTripleSoundnessGame, ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_le_on_support _ fun dd _ => ?_
  rw [bind_pure_comp, ProbComp.eval_map]
  by_cases hval : PartyAuthTriple.Valid (k1₁ n + k1₂ n) (k2₁ n + k2₂ n)
      (extractTriple dd.1.triples) (extractTriple dd.2.triples)
  · simp [hval]
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hpre : (fun res : Bool × Bool =>
        !decide (PartyAuthTriple.Valid (k1₁ n + k1₂ n) (k2₁ n + k2₂ n)
          (extractTriple dd.1.triples) (extractTriple dd.2.triples)) && (res.1 || res.2)) ⁻¹'
          {true} =
        { res : Bool × Bool | res.1 = true ∨ res.2 = true } := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hval, decide_false,
        Bool.not_false, Bool.true_and, Bool.or_eq_true]
    rw [hpre]
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr hlt), ENNReal.coe_ofNat,
      ENNReal.coe_natCast] using
      eval_honestAuthPartiesRun_accept_le (hq n) (k1₁ := k1₁ n) (k2₁ := k2₁ n)
        (k1₂ := k1₂ n) (k2₂ := k2₂ n) hval

/-! ### 2. Exact `0`-error simulation privacy -/

/-- Real experiment game against corrupt `P₁` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP1RealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP1Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P1 (q n) (m n) (A n))

/-- Simulated experiment game against corrupt `P₁` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP1IdealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP1Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P1 (q n) (m n) (A n))

/-- **Exact `P₁` simulation privacy (`Game.IndistinguishableWithin`, `0` error)**: under
`2 * m n < q n`, any corrupt-`P₁` adversary class whose `chooseInputs` support satisfies
`ProductRelations` has advantage `0`. -/
theorem productRelationP1_indistinguishableWithin {Resource : Type*} (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → CorruptP1Adversary (q n) (m n) (σ n)) → Prop)
    (hrel : ∀ n r A, Within n r A → ∀ t₁ t₂ st,
      (t₁, t₂, st) ∈ (ProbComp.eval (A n).chooseInputs).support → ProductRelations t₁ t₂) :
    Game.IndistinguishableWithin (productRelationP1RealGame q m σ)
      (productRelationP1IdealGame q m σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [productRelationP1RealGame, productRelationP1IdealGame,
    eval_experiment0P1_eq_experiment1P1 (hm n) (A n) (hrel n r A hW), Game.advantage_self]

/-- Real experiment game against corrupt `P₂` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP2RealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP2Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P2 (q n) (m n) (hm n) (A n))

/-- Simulated experiment game against corrupt `P₂` in `ProductRelation`. -/
@[expose] noncomputable def productRelationP2IdealGame (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → CorruptP2Adversary (q n) (m n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P2 (q n) (m n) (hm n) (A n))

/-- **Exact `P₂` simulation privacy (`Game.IndistinguishableWithin`, `0` error)**: under
`2 * m n < q n`, any corrupt-`P₂` adversary class whose `chooseInputs` support satisfies
`ProductRelations` has advantage `0`. -/
theorem productRelationP2_indistinguishableWithin {Resource : Type*} (q m : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hm : ∀ n, 2 * m n < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → CorruptP2Adversary (q n) (m n) (σ n)) → Prop)
    (hrel : ∀ n r A, Within n r A → ∀ t₁ t₂ st,
      (t₁, t₂, st) ∈ (ProbComp.eval (A n).chooseInputs).support → ProductRelations t₁ t₂) :
    Game.IndistinguishableWithin (productRelationP2RealGame q m hm σ)
      (productRelationP2IdealGame q m hm σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [productRelationP2RealGame, productRelationP2IdealGame,
    eval_experiment0P2_eq_experiment1P2 (hm n) (A n) (hrel n r A hW), Game.advantage_self]

/-- Real experiment game against corrupt `P₁` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP1RealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP1Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P1 (q n) 7 (A n).toProductAdversary)

/-- Simulated experiment game against corrupt `P₁` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP1IdealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP1Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P1 (q n) 7 (A n).toProductAdversary)

/-- **Exact `P₁` authenticated-triple privacy (`Game.IndistinguishableWithin`, `0` error)**: under
prime `q n > 14` and `AuthTripleInstance.Valid` on `chooseInputs` support, advantage is `0`. -/
theorem authTripleP1_indistinguishableWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → AuthCorruptP1Adversary (q n) (σ n)) → Prop)
    (hvalid : ∀ n r A, Within n r A → ∀ inst st,
      (inst, st) ∈ (ProbComp.eval (A n).chooseInputs).support → inst.Valid) :
    Game.IndistinguishableWithin (authTripleP1RealGame q σ)
      (authTripleP1IdealGame q σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [authTripleP1RealGame, authTripleP1IdealGame,
    eval_authExperiment0P1_eq_experiment1P1 (hq n) (A n) (hvalid n r A hW), Game.advantage_self]

/-- Real experiment game against corrupt `P₂` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP2RealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP2Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment0P2 (q n) 7 (hq n) (A n).toProductAdversary)

/-- Simulated experiment game against corrupt `P₂` in `AuthenticatedTriple`. -/
@[expose] noncomputable def authTripleP2IdealGame (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (A : (n : ℕ) → AuthCorruptP2Adversary (q n) (σ n)) (n : ℕ) : Game :=
  ProbComp.eval (experiment1P2 (q n) 7 (hq n) (A n).toProductAdversary)

/-- **Exact `P₂` authenticated-triple privacy (`Game.IndistinguishableWithin`, `0` error)**: under
prime `q n > 14` and `AuthTripleInstance.Valid` on `chooseInputs` support, advantage is `0`. -/
theorem authTripleP2_indistinguishableWithin {Resource : Type*} (q : ℕ → ℕ)
    [∀ n, Fact (Nat.Prime (q n))] (hq : ∀ n, 14 < q n) (σ : ℕ → Type)
    (Within : ℕ → Resource → ((n : ℕ) → AuthCorruptP2Adversary (q n) (σ n)) → Prop)
    (hvalid : ∀ n r A, Within n r A → ∀ inst st,
      (inst, st) ∈ (ProbComp.eval (A n).chooseInputs).support → inst.Valid) :
    Game.IndistinguishableWithin (authTripleP2RealGame q hq σ)
      (authTripleP2IdealGame q hq σ) Within (fun _ _ => 0) := by
  intro n r A hW
  rw [authTripleP2RealGame, authTripleP2IdealGame,
    eval_authExperiment0P2_eq_experiment1P2 (hq n) (A n) (hvalid n r A hW), Game.advantage_self]

end Cslib.Crypto.Protocols.MPC.ProductRelation
