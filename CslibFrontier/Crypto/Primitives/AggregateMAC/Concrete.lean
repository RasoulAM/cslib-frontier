/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AggregateMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete Aggregate MAC Games and Exponent-Two Attacks

Packages `Cslib.Crypto.Primitives.AggregateMAC` into resource-indexed `Game.SuccWithin` security
bounds and exponent-two cancellation refutations over arbitrary resource predicates `{Within}`:

1. **Random-oracle `(Fintype.card (T n) : ℝ≥0)⁻¹` upper bounds (`aggMacStaticRO_succWithin`,
   `aggMacCondRO_succWithin`):** enforce unqueried witness freshness and coprime multiplicity inside
   `aggMacStaticROGame` and `aggMacCondROGame`, giving `(Fintype.card (T n) : ℝ≥0)⁻¹`
   `Game.SuccWithin` upper bounds over arbitrary `{Within}` via `eval_aggVerify_randomOracle_eq`
   and `eval_aggVerify_cond_randomOracle_eq`.
2. **Exponent-two cancellation refutations:**
   - `aggMacDupROAttacker`: in a monoid with `∀ x : T n, x + x = 0`, an adversary making zero
     queries forges `[e, e]` with tag `0` in `aggMacROUnconstrainedGame` (which requires unqueried
     in-batch membership `0 < entryCount attempt.entries eStar` without coprime multiplicity) with
     probability `1` (`eval_aggVerify_dup_eq_one`), while
     `succProbability_aggMacROUnconstrainedGame_eq_zero` captures rejection of empty batches or
     queried witnesses.
   - `aggMacCancelMiddleAttacker`: querying `lhs ++ shared` and `shared ++ rhs` lets an adversary
     forge `lhs ++ rhs` with tag `τ₁ + τ₂` in `aggMacCancelMiddleGame` with probability `1`
     (`aggVerify_cancel_middle`) when shared-sub-batch cancellation is unguarded.

## Main definitions

* `Cslib.Crypto.Primitives.AggregateMAC.StaticROAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacStaticROGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.CondROAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCondROGame`: ideal random-oracle games.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMacROUnconstrainedGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacDupROAttacker`,
  `Cslib.Crypto.Primitives.AggregateMAC.CancelMiddleInstance`,
  `Cslib.Crypto.Primitives.AggregateMAC.BatchCancelAdversary`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCancelMiddleGame`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCancelMiddleAttacker`: exponent-two attack games.

## Main results

* `Cslib.Crypto.Primitives.AggregateMAC.aggMacStaticRO_succWithin`,
  `Cslib.Crypto.Primitives.AggregateMAC.aggMacCondRO_succWithin`: `(card T)⁻¹` RO `SuccWithin`
  upper bounds over arbitrary `{Within}`.
* `Cslib.Crypto.Primitives.AggregateMAC.not_aggMacROUnconstrained_succWithin_of_admits`,
  `Cslib.Crypto.Primitives.AggregateMAC.succProbability_aggMacROUnconstrainedGame_eq_zero`,
  `Cslib.Crypto.Primitives.AggregateMAC.not_aggMacCancelMiddle_succWithin_of_admits`:
  probability-`1` exponent-two refutations over admitting `{Within}` and witness-failure boundary.

## Scope

This module packages only the ideal random-oracle bounds and exponent-two negative boundaries of
`Cslib.Crypto.Primitives.AggregateMAC` into `Game.SuccWithin`. Computational reductions to
pseudorandom functions or base MACs (`Katz–Lindell 2008`, Theorem 1) are out of scope here.

## References

* Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*, in *Topics in
  Cryptology – CT-RSA 2008*, LNCS vol. 4964, Springer, 2008.
-/

public section

namespace Cslib.Crypto.Primitives.AggregateMAC

open Cslib.Probability
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)
open scoped NNReal ENNReal

/-! ### Ideal random-oracle concrete `Game.SuccWithin` bounds -/

/-- Static-query deterministic aggregate-MAC adversary picking a forgery attempt together with a
candidate witness entry. -/
structure StaticROAdversary (K M T : ℕ → Type) (queries : ∀ n, Finset (Entry (K n) (M n))) where
  /-- Forgery output as a function of the oracle transcript on `queries n`. -/
  forge : ∀ n, ((q : queries n) → T n) → Forgery (K n) (M n) (T n)
  /-- Candidate unqueried witness entry; `aggMacStaticROGame` checks `eStar ∉ queries n` and
  `Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n))` (which forces batch
  membership whenever `2 ≤ Fintype.card (T n)`). -/
  pickFresh : ∀ n, ((q : queries n) → T n) → Entry (K n) (M n)

/-- Static-query random-oracle aggregate-MAC game: draws a uniform random function `f : Entry → T`
and checks freshness, coprime multiplicity, and `aggVerify`. -/
@[expose] noncomputable def aggMacStaticROGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ) : Game :=
  (uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
    let v := (queries n).restrict f
    let attempt := A.forge n v
    let eStar := A.pickFresh n v
    decide (eStar ∉ queries n ∧
      Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n)) ∧
      aggVerify f attempt.entries attempt.tag)

/-- Random-oracle `(Fintype.card (T n) : ℝ≥0)⁻¹` `Game.SuccWithin` upper bound for static
adversaries over arbitrary `{Within}`; unqueried coprime freshness is enforced inside
`aggMacStaticROGame`. -/
theorem aggMacStaticRO_succWithin (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    {Resource : Type*} (Within : ℕ → Resource → StaticROAdversary K M T queries → Prop) :
    Game.SuccWithin (aggMacStaticROGame K M T queries) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  intro n _ A _
  by_cases hne : ∃ e₀, e₀ ∉ queries n
  · obtain ⟨e₀, he₀⟩ := hne
    let good : ((q : queries n) → T n) → Prop := fun v =>
      A.pickFresh n v ∉ queries n ∧
        Nat.Coprime (entryCount (A.forge n v).entries (A.pickFresh n v)) (Fintype.card (T n))
    let forge' : ((q : queries n) → T n) → Forgery (K n) (M n) (T n) := fun v =>
      if good v then A.forge n v else ⟨1, fun _ => e₀, 0⟩
    let pickFresh' : ((q : queries n) → T n) → Entry (K n) (M n) := fun v =>
      if good v then A.pickFresh n v else e₀
    have hfresh' : ∀ v, pickFresh' v ∉ queries n := fun v => by
      by_cases hv : good v
      · simp [pickFresh', hv, hv.1]
      · simp [pickFresh', hv, he₀]
    have hcop' : ∀ v, Nat.Coprime (entryCount (forge' v).entries (pickFresh' v))
        (Fintype.card (T n)) := fun v => by
      by_cases hv : good v
      · have hfg : forge' v = A.forge n v := by simp [forge', hv]
        have hpf : pickFresh' v = A.pickFresh n v := by simp [pickFresh', hv]
        rw [hfg, hpf]
        exact hv.2
      · have hfg : forge' v = ⟨1, fun _ => e₀, 0⟩ := by simp [forge', hv]
        have hpf : pickFresh' v = e₀ := by simp [pickFresh', hv]
        rw [hfg, hpf]
        simp [entryCount]
    have hmono : (aggMacStaticROGame K M T queries A n) true ≤
        ((uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
          decide (aggVerify f (forge' ((queries n).restrict f)).entries
            (forge' ((queries n).restrict f)).tag)) true := by
      refine Cslib.Probability.PMF.map_true_mono _ fun f _ hf => ?_
      rw [decide_eq_true_eq] at hf ⊢
      rcases hf with ⟨hf1, hf2, hf3⟩
      have hv : good ((queries n).restrict f) := ⟨hf1, hf2⟩
      have hfg : forge' ((queries n).restrict f) = A.forge n ((queries n).restrict f) := by
        simp [forge', hv]
      rw [hfg]
      exact hf3
    have heq : ((uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
          decide (aggVerify f (forge' ((queries n).restrict f)).entries
            (forge' ((queries n).restrict f)).tag)) true =
        (Fintype.card (T n) : ℝ≥0∞)⁻¹ := by
      rw [Cslib.Probability.PMF.map_decide_apply_true]
      exact eval_aggVerify_randomOracle_eq (queries n) forge' pickFresh' hfresh' hcop'
    ennreal_to_nnreal [Game.succProbability] using hmono.trans_eq heq
  · rw [Game.succProbability_eq_zero_of_support fun _ hb => by
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
      exact decide_eq_false fun h => hne ⟨_, h.1⟩]
    exact zero_le

/-- Fixed-transcript forgery attempt paired with a candidate witness entry. -/
structure CondROAdversary (K M T : ℕ → Type) where
  /-- Attempted batch and candidate tag. -/
  attempt : ∀ n, Forgery (K n) (M n) (T n)
  /-- Candidate witness entry outside `S n`; `aggMacCondROGame` checks `eStar ∉ S n` and
  `Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n))` (which forces batch
  membership whenever `2 ≤ Fintype.card (T n)`). -/
  eStar : ∀ n, Entry (K n) (M n)

/-- Transcript-conditioned aggregate-MAC random-oracle game over `consistentFuns (S n) (v n)`
enforcing witness freshness `eStar ∉ S n`, coprime multiplicity, and `aggVerify`. -/
@[expose] noncomputable def aggMacCondROGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (S : ∀ n, Finset (Entry (K n) (M n))) (v : ∀ n, (q : S n) → T n)
    (A : CondROAdversary K M T) (n : ℕ) : Game :=
  (uniformOfFinset (consistentFuns (S n) (v n)) (consistentFuns_nonempty (S n) (v n))).map
    fun f =>
      let attempt := A.attempt n
      let eStar := A.eStar n
      decide (eStar ∉ S n ∧
        Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card (T n)) ∧
        aggVerify f attempt.entries attempt.tag)

/-- Transcript-conditioned `(Fintype.card (T n) : ℝ≥0)⁻¹` `Game.SuccWithin` upper bound over
arbitrary `{Within}`; freshness and coprime multiplicity are enforced inside
`aggMacCondROGame`. -/
theorem aggMacCondRO_succWithin (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (S : ∀ n, Finset (Entry (K n) (M n))) (v : ∀ n, (q : S n) → T n)
    {Resource : Type*} (Within : ℕ → Resource → CondROAdversary K M T → Prop) :
    Game.SuccWithin (aggMacCondROGame K M T S v) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  intro n _ A _
  by_cases hok : A.eStar n ∉ S n ∧
      Nat.Coprime (entryCount (A.attempt n).entries (A.eStar n)) (Fintype.card (T n))
  · have hpred : ∀ f : Entry (K n) (M n) → T n,
        decide (A.eStar n ∉ S n ∧
          Nat.Coprime (entryCount (A.attempt n).entries (A.eStar n)) (Fintype.card (T n)) ∧
          aggVerify f (A.attempt n).entries (A.attempt n).tag) =
        decide (aggVerify f (A.attempt n).entries (A.attempt n).tag) := fun f => by
      rw [decide_eq_decide]
      exact ⟨fun h => h.2.2, fun h => ⟨hok.1, hok.2, h⟩⟩
    have htrue : aggMacCondROGame K M T S v A n true = (Fintype.card (T n) : ℝ≥0∞)⁻¹ := by
      rw [aggMacCondROGame]
      simp_rw [hpred]
      rw [Cslib.Probability.PMF.map_decide_apply_true]
      exact eval_aggVerify_cond_randomOracle_eq (S n) (v n) (A.attempt n) (A.eStar n)
        hok.1 hok.2
    ennreal_to_nnreal [Game.succProbability] using htrue.le
  · rw [Game.succProbability_eq_zero_of_support fun _ hb => by
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
      exact decide_eq_false fun h => hok ⟨h.1, h.2.1⟩]
    exact zero_le

/-! ### Exponent-two duplicate & middle-cancellation attacks (`succProbability = 1`) -/

/-- Unconstrained static-query random-oracle game (omitting coprime multiplicity while requiring
unqueried batch membership `0 < entryCount attempt.entries eStar`): rejects empty batches and
queried replays paired with an unqueried witness, while permitting even-multiplicity cancellation
in exponent-two monoids. -/
@[expose] noncomputable def aggMacROUnconstrainedGame (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ) : Game :=
  (uniformOfFintype (Entry (K n) (M n) → T n)).map fun f =>
    let v := (queries n).restrict f
    let attempt := A.forge n v
    let eStar := A.pickFresh n v
    decide (eStar ∉ queries n ∧ 0 < entryCount attempt.entries eStar ∧
      aggVerify f attempt.entries attempt.tag)

/-- If every oracle transcript causes `A.pickFresh n v` to be queried or to have multiplicity `0` in
`(A.forge n v).entries`, then `aggMacROUnconstrainedGame` rejects with probability `0`. -/
theorem succProbability_aggMacROUnconstrainedGame_eq_zero (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (A : StaticROAdversary K M T queries) (n : ℕ)
    (hfail : ∀ v, A.pickFresh n v ∈ queries n ∨
      entryCount (A.forge n v).entries (A.pickFresh n v) = 0) :
    Game.succProbability (aggMacROUnconstrainedGame K M T queries A n) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun _ hb => ?_
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  exact decide_eq_false fun ⟨hf1, hf2, _⟩ => (hfail _).elim hf1 (fun hz => hf2.ne' hz)

/-- Zero-query duplicate-entry attacker `[e, e]` with tag `0` for monoids of exponent two. -/
@[expose] def aggMacDupROAttacker (K M T : ℕ → Type)
    [∀ n, Zero (T n)] (queries : ∀ n, Finset (Entry (K n) (M n)))
    (eChoice : ∀ n, Entry (K n) (M n)) : StaticROAdversary K M T queries where
  forge := fun n _ => ⟨2, fun _ : Fin 2 => eChoice n, 0⟩
  pickFresh := fun n _ => eChoice n

/-- In any additive commutative monoid with `∀ x : T n, x + x = 0`, `aggMacDupROAttacker` (with
`eChoice n ∉ queries n`) wins `aggMacROUnconstrainedGame` with probability `1`, refuting sub-`1`
`Game.SuccWithin` over arbitrary admitting `{Within}` when coprime multiplicity is omitted. -/
theorem not_aggMacROUnconstrained_succWithin_of_admits (K M T : ℕ → Type)
    [∀ n, Fintype (K n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (M n)]
    [∀ n, AddCommMonoid (T n)] [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (queries : ∀ n, Finset (Entry (K n) (M n)))
    (eChoice : ∀ n, Entry (K n) (M n))
    {Resource : Type*} (Within : ℕ → Resource → StaticROAdversary K M T queries → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (htwo : ∀ x : T n, x + x = 0)
    (hfresh : eChoice n ∉ queries n)
    (hA : Within n r (aggMacDupROAttacker K M T queries eChoice)) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin (aggMacROUnconstrainedGame K M T queries) Within ε := by
  refine Game.SuccWithin.not_of_lt n r _ hA ?_
  rw [Game.succProbability_eq_one_of_support fun _ hb => by
    obtain ⟨_, hf, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact decide_eq_true ⟨hfresh,
      show 0 < entryCount (fun _ : Fin 2 => eChoice n) (eChoice n) by simp [entryCount],
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mp (eval_aggVerify_dup_eq_one htwo _) hf⟩]
  exact hlt

/-- Instance sampled by `aggMacCancelMiddleGame`: a tag evaluation map together with left, shared
middle, and right sub-batches of lengths `m`, `k`, and `r`. -/
structure CancelMiddleInstance (K M T : Type) (m k r : ℕ) where
  /-- Underlying tag-evaluation function. -/
  eval : Entry K M → T
  /-- Left non-shared sub-batch. -/
  lhs : Fin m → Entry K M
  /-- Shared middle sub-batch canceled by addition in exponent-two monoids. -/
  shared : Fin k → Entry K M
  /-- Right non-shared sub-batch. -/
  rhs : Fin r → Entry K M

/-- Adversary type for overlapping-batch aggregate MAC forgery: given valid tags `τ₁` for
`lhs ++ shared` and `τ₂` for `shared ++ rhs`, outputs a forged aggregate tag for `lhs ++ rhs`. -/
abbrev BatchCancelAdversary (K M T : ℕ → Type) (m k r : ℕ → ℕ) : Type :=
  ∀ n, (Fin (m n) → Entry (K n) (M n)) → (Fin (k n) → Entry (K n) (M n)) →
    (Fin (r n) → Entry (K n) (M n)) → T n → T n → ProbComp (T n)

/-- Concrete overlapping-batch cancellation game: given valid tags `τ₁` for `lhs ++ shared` and
`τ₂` for `shared ++ rhs`, adversary outputs `τStar` and wins iff `aggVerify eval (Fin.addCases lhs
rhs) τStar`. Enforces no freshness or `0 < k n` constraint on `(lhs, shared, rhs)` (when `k n = 0`,
`τ₁ + τ₂` verifies in every additive commutative monoid). -/
@[expose] noncomputable def aggMacCancelMiddleGame (K M T : ℕ → Type) (m k r : ℕ → ℕ)
    [∀ n, AddCommMonoid (T n)] [∀ n, DecidableEq (T n)]
    (instDist : ∀ n, PMF (CancelMiddleInstance (K n) (M n) (T n) (m n) (k n) (r n)))
    (A : BatchCancelAdversary K M T m k r) (n : ℕ) : Game :=
  (instDist n).bind fun inst =>
    let τ₁ := aggMac inst.eval (Fin.addCases inst.lhs inst.shared)
    let τ₂ := aggMac inst.eval (Fin.addCases inst.shared inst.rhs)
    ProbComp.eval do
      let τStar ← A n inst.lhs inst.shared inst.rhs τ₁ τ₂
      return decide (aggVerify inst.eval (Fin.addCases inst.lhs inst.rhs) τStar)

/-- Explicit exponent-two middle-cancellation attacker returning `τ₁ + τ₂`. -/
@[expose] def aggMacCancelMiddleAttacker (K M T : ℕ → Type) (m k r : ℕ → ℕ) [∀ n, Add (T n)] :
    BatchCancelAdversary K M T m k r :=
  fun _ _ _ _ τ₁ τ₂ => pure (τ₁ + τ₂)

/-- In any additive commutative monoid with `∀ x : T n, x + x = 0`, `aggMacCancelMiddleAttacker`
wins `aggMacCancelMiddleGame` with probability `1` via `aggVerify_cancel_middle`, refuting sub-`1`
`Game.SuccWithin` over arbitrary admitting `{Within}`. -/
theorem not_aggMacCancelMiddle_succWithin_of_admits (K M T : ℕ → Type) (m k r : ℕ → ℕ)
    [∀ n, AddCommMonoid (T n)] [∀ n, DecidableEq (T n)]
    (instDist : ∀ n, PMF (CancelMiddleInstance (K n) (M n) (T n) (m n) (k n) (r n)))
    {Resource : Type*} (Within : ℕ → Resource → BatchCancelAdversary K M T m k r → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (htwo : ∀ x : T n, x + x = 0)
    (hA : Within n res (aggMacCancelMiddleAttacker K M T m k r)) (hlt : ε n res < 1) :
    ¬ Game.SuccWithin (aggMacCancelMiddleGame K M T m k r instDist) Within ε := by
  refine Game.SuccWithin.not_of_lt n res _ hA ?_
  rw [Game.succProbability_eq_one_of_support fun _ hb => by
    obtain ⟨inst, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
    simpa [aggMacCancelMiddleAttacker,
      aggVerify_cancel_middle htwo inst.eval inst.lhs inst.shared inst.rhs rfl rfl] using hb]
  exact hlt

end Cslib.Crypto.Primitives.AggregateMAC
