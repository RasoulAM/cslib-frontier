/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFABasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFAWeight

import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.UniformExtend
import Mathlib.Data.Nat.Choose.Cast

/-!
# HAIFA Query-Bounded Indifferentiability

This module proves query-bounded indifferentiability upper bounds for the HAIFA salted,
block-counter-indexed Merkle-Damgard construction (background: Biham and Dunkelman 2007) against
an eagerly sampled uniformly random compression function `f : HAIFAQuery H B S K -> H` and the
explicit `noncomputable` simulator `simHAIFA iv finalBlock` (`QueryBounded 1`):

* `indiffAdvantage_haifa_le`: for total compression-call budget `Q`, the distinguishing advantage
  is at most `Q * (Q - 1) / (2 * |H|)`.
* `indiffAdvantage_haifa_perSalt_le`: for per-salt compression-call budgets `qSalt : S -> Nat`,
  the distinguishing advantage is at most `(sum s, qSalt s * (qSalt s - 1)) / (2 * |H|)`.
* `indiffAdvantage_haifa_queryLen_le`: for at most `qH` hash queries of payload length at most `L`
  and at most `qP` direct compression queries (`Q = qH * (L + 1) + qP`), the advantage is at most
  `Q * (Q - 1) / (2 * |H|)`.

Internal coupling state, invariants, and weighted consistency lemmas from
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFASim`, `HAIFAInv`, and
`HAIFAWeight` are imported privately so they are not re-exported.

## Scope

* **Information-theoretic / query-bounded model:** All distinguishers `D` and the simulator
  `simHAIFA` are arbitrary probabilistic oracle programs (`ProbOracleComp`) with no computational
  runtime bounds.
* **Bounded message length `K`:** Payloads range over `HAIFAMsg B K` (`m.length <= K`), including
  the empty message `[]` and prefixes of other messages, without requiring prefix-free encoding.
* **Exact birthday factor:** Because `simHAIFA` indexes its tree by `(salt, cv, count)` and checks
  collisions only against prior `(salt, block i)` outputs and `(salt, i + 1)` chaining values, the
  bad-event bound achieves the exact `Q * (Q - 1) / (2 * |H|)` birthday factor globally and
  separates across distinct salts.
* **Citation status:** Biham and Dunkelman (2007) is cited as background only; no primary-source
  PDF was audited here, and no section, theorem, or page locators are claimed.

## Main results

* `Cslib.Crypto.indiffAdvantage_haifa_le`: global HAIFA indifferentiability bound
  `Q * (Q - 1) / (2 * |H|)`.
* `Cslib.Crypto.indiffAdvantage_haifa_perSalt_le`: per-salt HAIFA indifferentiability bound
  `(sum s, qSalt s * (qSalt s - 1)) / (2 * |H|)`.
* `Cslib.Crypto.indiffAdvantage_haifa_queryLen_le`: query-count and payload-length corollary with
  `Q = qH * (L + 1) + qP`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Coupled advantage helper -/

private theorem indiffAdvantage_haifa_of_bad {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H)
    {M : ℕ}
    (hbad : (haifaCoupledRun iv finalBlock D).toOuterMeasure {x | x.2.bad = true} ≤
      (M : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹) :
    indiffAdvantage (haifaConstruction iv finalBlock)
      (indiffEagerUniformFunc (HAIFAQuery H B S K) H)
      (indiffLazyUniformRO (S × HAIFAMsg B K) H)
      (simHAIFA iv finalBlock) D ≤ (M : ℝ) / Fintype.card H := by
  have hB : ((M : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have h := indiffAdvantage_le_of_coupled_bound (haifaConstruction iv finalBlock)
    (PMF.uniformOfFintype (HAIFAQuery H B S K → H)) (fun f p => f p)
    (indiffLazyUniformRO (S × HAIFAMsg B K) H) (simHAIFA iv finalBlock) D
    (haifaCoupledRun iv finalBlock D) (fun s => s.bad = true)
    (fun f s => ∀ p ∈ s.table, f p.1 = p.2) (fun f s => haifaConsistent iv finalBlock f s)
    (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length) hB
    (haifaCoupledRun_map_fst iv finalBlock D)
    (fun _ s hsupp hgood => by
      have hinv := (haifaCoupledRun_good_inv_and_done D hsupp (Bool.eq_false_iff.mpr hgood)).1
      rw [toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))])
    (fun _ s f hsupp hgood =>
      (haifaCoupledRun_good_inv_and_done D hsupp (Bool.eq_false_iff.mpr hgood)).2 f)
    (haifaCoupled_weighted_init iv finalBlock D) hbad
  simpa [indiffEagerUniformFunc, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv] using h

/-! ### Main HAIFA indifferentiability bounds -/

/-- **Global query-bounded HAIFA indifferentiability**: against an eagerly sampled uniformly
random compression function `f : HAIFAQuery H B S K -> H` and the `noncomputable` simulator
`simHAIFA iv finalBlock` (`QueryBounded 1`), every distinguisher of total compression-call cost
at most `Q` has distinguishing advantage at most `Q * (Q - 1) / (2 * |H|)`. -/
theorem indiffAdvantage_haifa_le {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) (Q : ℕ)
    (hQ : D.CostBounded haifaIndiffCost Q) :
    indiffAdvantage (haifaConstruction iv finalBlock)
      (indiffEagerUniformFunc (HAIFAQuery H B S K) H)
      (indiffLazyUniformRO (S × HAIFAMsg B K) H)
      (simHAIFA iv finalBlock) D ≤
      (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card H) := by
  refine (indiffAdvantage_haifa_of_bad iv finalBlock D
    (haifaCoupledRun_bad_le iv finalBlock hQ)).trans_eq ?_
  rw [Nat.cast_choose_two ℝ Q]
  ring

/-- **Per-salt query-bounded HAIFA indifferentiability**: if `D` makes at most `qSalt s`
compression calls under each salt `s : S`, the distinguishing advantage against
`simHAIFA iv finalBlock` is at most `(sum s : S, qSalt s * (qSalt s - 1)) / (2 * |H|)`. -/
theorem indiffAdvantage_haifa_perSalt_le {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) (qSalt : S → ℕ)
    (hQ : ∀ s, D.CostBounded (haifaSaltCost s) (qSalt s)) :
    indiffAdvantage (haifaConstruction iv finalBlock)
      (indiffEagerUniformFunc (HAIFAQuery H B S K) H)
      (indiffLazyUniformRO (S × HAIFAMsg B K) H)
      (simHAIFA iv finalBlock) D ≤
      (∑ s : S, (qSalt s : ℝ) * ((qSalt s : ℝ) - 1)) / (2 * Fintype.card H) := by
  have hbad : (haifaCoupledRun iv finalBlock D).toOuterMeasure {x | x.2.bad = true} ≤
      ((∑ s : S, (qSalt s).choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card H : ℝ≥0∞)⁻¹ :=
    (haifaCoupledRun_bad_le_sum_salts iv finalBlock D).trans
      ((Finset.sum_le_sum fun s _ => haifaCoupledRun_bad_salt_le iv finalBlock s (hQ s)).trans_eq
        (by rw [← Finset.sum_mul, ← Nat.cast_sum]))
  refine (indiffAdvantage_haifa_of_bad iv finalBlock D hbad).trans_eq ?_
  rw [Nat.cast_sum, Finset.sum_div]
  simp_rw [Nat.cast_choose_two ℝ]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- Query-count and payload-length corollary of `indiffAdvantage_haifa_le`: for at most `qH`
hash queries of payload length at most `L` and at most `qP` compression queries
(`Q = qH * (L + 1) + qP`), the advantage is at most `Q * (Q - 1) / (2 * |H|)`. -/
theorem indiffAdvantage_haifa_queryLen_le {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H)
    (qH L qP : ℕ)
    (hH : D.CostBounded indiffCountH qH)
    (hLen : ProbOracleComp.QueriesSatisfy (haifaIndiffPayloadLenLe L) D)
    (hP : D.CostBounded indiffCountP qP) :
    indiffAdvantage (haifaConstruction iv finalBlock)
      (indiffEagerUniformFunc (HAIFAQuery H B S K) H)
      (indiffLazyUniformRO (S × HAIFAMsg B K) H)
      (simHAIFA iv finalBlock) D ≤
      ((qH * (L + 1) + qP : ℕ) : ℝ) * (((qH * (L + 1) + qP : ℕ) : ℝ) - 1) /
        (2 * Fintype.card H) := by
  have hcostH : D.CostBounded
      (fun | .inl (_, (m : HAIFAMsg B K)) => m.val.length + 1 | .inr _ => 0) (qH * (L + 1)) :=
    hH.mul_of_le_of_queriesSatisfy hLen fun
      | .inl _, _ | .inr (.inr _), _ => Nat.zero_le _
      | .inr (.inl (_, m)), hlen => by
        simpa [haifaIndiffPayloadLenLe, indiffCountH] using Nat.succ_le_succ hlen
  have hQ : D.CostBounded haifaIndiffCost (qH * (L + 1) + qP) :=
    (hcostH.add hP).of_le fun q => by
      rcases q with _ | (_ | _) <;> simp [haifaIndiffCost, indiffCountP]
  exact indiffAdvantage_haifa_le iv finalBlock D (qH * (L + 1) + qP) hQ

/-! ### Closed non-vacuity witnesses -/

private abbrev SampleHAIFASpec :=
  IndiffSpec (Bool × HAIFAMsg Bool 2) (Fin 16) (HAIFAQuery (Fin 16) Bool Bool 2) (Fin 16)

private def sampleHAIFADist : ProbOracleComp SampleHAIFASpec Bool := do
  let h0 ← indiffQueryH (false, ⟨[], by decide⟩)
  let h1 ← indiffQueryH (true, ⟨[true], by decide⟩)
  let h2 ← indiffQueryP ⟨h0, false, false, .block ⟨0, by decide⟩⟩
  return decide (h1 = h2)

private theorem sampleHAIFADist_costBounded
    (cost : (Bool × HAIFAMsg Bool 2) ⊕ HAIFAQuery (Fin 16) Bool Bool 2 → ℕ)
    (c0 c1 c2 Q : ℕ) (h0 : cost (.inl (false, ⟨[], by decide⟩)) ≤ c0)
    (h1 : cost (.inl (true, ⟨[true], by decide⟩)) ≤ c1)
    (h2 : ∀ h, cost (.inr ⟨h, false, false, .block ⟨0, by decide⟩⟩) ≤ c2)
    (hsum : c0 + c1 + c2 ≤ Q) :
    IndiffDistinguisher.CostBounded cost sampleHAIFADist Q := by
  unfold sampleHAIFADist indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  exact (((ProbOracleComp.isCostBounded_query (spec := SampleHAIFASpec) cost _).mono h0).bind
    fun a => ((ProbOracleComp.isCostBounded_query (spec := SampleHAIFASpec) cost _).mono h1).bind
      fun b => ((ProbOracleComp.isCostBounded_query (spec := SampleHAIFASpec) cost _).mono
        (h2 a)).bind fun c => .pure (decide (b = c)) 0).mono (by omega)

private example :
    (simHAIFA (H := Fin 16) (B := Bool) (S := Bool) (K := 2) 0 false).QueryBounded 1 :=
  simHAIFA_queryBounded 0 false

private example :
    indiffAdvantage (haifaConstruction (H := Fin 16) (B := Bool) (S := Bool) (K := 2) 0 false)
      (indiffEagerUniformFunc (HAIFAQuery (Fin 16) Bool Bool 2) (Fin 16))
      (indiffLazyUniformRO (Bool × HAIFAMsg Bool 2) (Fin 16))
      (simHAIFA 0 false) sampleHAIFADist ≤ 3 / 8 := by
  refine (indiffAdvantage_haifa_le 0 false sampleHAIFADist 4
    (sampleHAIFADist_costBounded haifaIndiffCost 1 2 1 4
      (by decide) (by decide) (fun _ => by simp [haifaIndiffCost]) (by decide))).trans_eq ?_
  norm_num

private example :
    indiffAdvantage (haifaConstruction (H := Fin 16) (B := Bool) (S := Bool) (K := 2) 0 false)
      (indiffEagerUniformFunc (HAIFAQuery (Fin 16) Bool Bool 2) (Fin 16))
      (indiffLazyUniformRO (Bool × HAIFAMsg Bool 2) (Fin 16))
      (simHAIFA 0 false) sampleHAIFADist ≤ 1 / 8 := by
  refine (indiffAdvantage_haifa_perSalt_le 0 false sampleHAIFADist (fun _ => 2) fun s => by
    cases s
    · exact sampleHAIFADist_costBounded (haifaSaltCost false) 1 0 1 2
        (by decide) (by decide) (fun _ => by simp [haifaSaltCost]) (by decide)
    · exact sampleHAIFADist_costBounded (haifaSaltCost true) 0 2 0 2
        (by decide) (by decide) (fun _ => by simp [haifaSaltCost]) (by decide)).trans_eq ?_
  norm_num

private example :
    indiffAdvantage (haifaConstruction (H := Fin 16) (B := Bool) (S := Bool) (K := 2) 0 false)
      (indiffEagerUniformFunc (HAIFAQuery (Fin 16) Bool Bool 2) (Fin 16))
      (indiffLazyUniformRO (Bool × HAIFAMsg Bool 2) (Fin 16))
      (simHAIFA 0 false) sampleHAIFADist ≤ 5 / 8 := by
  refine (indiffAdvantage_haifa_queryLen_le 0 false sampleHAIFADist 2 1 1
    (sampleHAIFADist_costBounded indiffCountH 1 1 0 2
      (by decide) (by decide) (fun _ => by simp [indiffCountH]) (by decide))
    (by
      unfold sampleHAIFADist indiffQueryH indiffQueryP
      exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by simp [haifaIndiffPayloadLenLe],
        fun _ => OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by simp [haifaIndiffPayloadLenLe],
          fun _ => OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial,
            fun _ => OracleComp.QueriesSatisfy.pure _⟩⟩⟩)
    (sampleHAIFADist_costBounded indiffCountP 0 0 1 1
      (by decide) (by decide) (fun _ => by simp [indiffCountP]) (by decide))).trans_eq ?_
  norm_num

end Cslib.Crypto
