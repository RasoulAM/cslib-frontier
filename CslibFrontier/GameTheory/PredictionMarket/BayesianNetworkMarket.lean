/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.PredictionMarket.ScoringRules
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Span.Defs
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bayesian-Network-Structured Compact Prediction Markets

This module formalizes Bayesian-network-structured compact prediction markets and their
operational completeness for constant-absolute-risk-aversion (CARA) traders from
[PennockSami2007, §26.3, pp. 657-658; §26.3.2, pp. 661-662] (based on Pennock & Wellman 2000, 2005).

## Mathematical Overview

Over `m` binary base events `X_0, …, X_{m-1}` (state space `BNState m := Fin m → Bool`, of size
`2 ^ m`), any complete Arrow-Debreu market must contain at least `2 ^ m` securities
(`complete_market_card_ge`, [PennockSami2007, §26.3, pp. 657-658]).

Given a directed acyclic graph `G : BayesNetDAG m` in topological order
(`∀ j ∈ G.parents k, j < k`), a conditional probability table `cpt : BNCPT G` defines the
factorized joint probability `cpt.jointProb ω = ∏ k, Pr(X_k = ω k | pa(X_k) = ω|_{pa(k)})`, which
always sums to `1` (`BNCPT.sum_jointProb_eq_one`) and recovers each table entry upon conditioning
(`BNCPT.sum_jointProb_event_eq`).

Restricting trading to the BN-structured conditional securities `S_{X_k | pa(X_k) = d}` uses
`∑ k, 2 ^ (G.parents k).card ≤ m * 2 ^ D` securities (where `D = max_k |pa(X_k)|`), and the
moralized family-clique securities `S_{X_k = b, pa(X_k) = d}` use `2 * ∑ k, 2 ^ (G.parents k).card`
securities (`card_bnCondSecurity`, `card_bnFamilySecurity`, [PennockSami2007, §26.3.2, p. 662]).

For any finite nonempty collection of CARA traders (`u_i(w) = -exp(-w / τ_i)` with risk tolerances
`τ_i > 0`), the complete-market Arrow–Debreu equilibrium has state prices equal to the normalized
weighted geometric mean (`caraEqStatePrice`), achieves exact budget balance and market clearing, is
strictly optimal for every trader (proved directly via `1 + x ≤ exp x`), and is Pareto optimal
(`caraEqAllocation_paretoOptimal`). When all traders' strictly positive beliefs factorize over `G`:

* At the compact family-clique equilibrium prices `bnFamilyEqPrice` induced by `caraEqStatePrice`,
  there exists a self-financing portfolio profile `θ : ι → BNFamilySecurity G → ℝ` clearing every
  security (`∑ i, θ i s = 0`), maximizing every trader's expected CARA utility over all
  self-financing compact portfolios (`IsCARAMarketEquilibrium`), and replicating the Pareto-optimal
  complete-market allocation `caraEqAllocation`; conversely, every compact family-market CARA
  equilibrium has unique prices `bnFamilyEqPrice`, replicates `caraEqAllocation`, and is Pareto
  optimal (`cara_bnFamily_operationallyComplete`, [PennockSami2007, §26.3.2, p. 662]).
* Whenever `G` is **moral** (`∀ k, ∀ i j ∈ pa(k), i < j → i ∈ pa(j)` — in particular for every
  tree, forest, or Markov chain with `|pa(k)| ≤ 1`), risk-free cash plus the `∑ k, 2 ^ |pa(k)|`
  pure conditional securities `S_{X_k | pa(X_k) = d}` already span all family indicators
  (`bnFamilySpan_le_bnCondSpan_of_isMoral`), and at the `π`-fair conditional equilibrium prices
  `bnCondEqPrice` (`π(X_k = true ∧ pa_k = d) / π(pa_k = d)`), a self-financing conditional-security
  portfolio profile clears every security, forms a compact-market CARA equilibrium replicating
  `caraEqAllocation` without unpriced free cash, and every compact conditional-market CARA
  equilibrium has unique prices `bnCondEqPrice`, replicates `caraEqAllocation`, and is Pareto
  optimal (`cara_bnCond_operationallyComplete_of_isMoral`).
* **Sharpness (collider counterexample):** on the non-moral 3-node collider `X_0 → X_2 ← X_1`,
  neither the parent interaction `1_{X_0 ∧ X_1}` nor a 3-trader CARA Pareto-optimal equilibrium
  allocation lies in the span of `{1} ∪ {S_{X_k | pa(X_k) = d}}` at *any* price vector
  (`collider_parentInteraction_notMem_bnCondSpan`, `collider_caraEq_notMem_bnCondSpan`), showing
  why Markov (moralized) independencies are essential.

## Main definitions

* `Cslib.GameTheory.PredictionMarket.BayesNetDAG`,
  `Cslib.GameTheory.PredictionMarket.BNState`,
  `Cslib.GameTheory.PredictionMarket.ParentConfig`,
  `Cslib.GameTheory.PredictionMarket.BNCPT`,
  `Cslib.GameTheory.PredictionMarket.BNCPT.jointProb`: Bayesian network DAGs and factorized joint
  distributions [PennockSami2007, §26.3.2, p. 662].
* `Cslib.GameTheory.PredictionMarket.BNCondSecurity`,
  `Cslib.GameTheory.PredictionMarket.BNFamilySecurity`,
  `Cslib.GameTheory.PredictionMarket.bnCondSecurityPayoff`,
  `Cslib.GameTheory.PredictionMarket.bnFamilyIndicator`,
  `Cslib.GameTheory.PredictionMarket.bnFamilyNetPayoff`,
  `Cslib.GameTheory.PredictionMarket.bnFamilyEqPrice`,
  `Cslib.GameTheory.PredictionMarket.bnCondEqPrice`,
  `Cslib.GameTheory.PredictionMarket.bnCondSpan`,
  `Cslib.GameTheory.PredictionMarket.bnFamilySpan`: compact BN conditional and family-clique
  securities, their equilibrium prices, net payoffs, and payoff spans.
* `Cslib.GameTheory.PredictionMarket.caraUtility`,
  `Cslib.GameTheory.PredictionMarket.caraExpectedUtility`,
  `Cslib.GameTheory.PredictionMarket.IsCARAParetoOptimal`,
  `Cslib.GameTheory.PredictionMarket.IsCARAMarketEquilibrium`,
  `Cslib.GameTheory.PredictionMarket.caraEqStatePrice`,
  `Cslib.GameTheory.PredictionMarket.caraEqAllocation`: CARA preferences, Pareto optimality,
  self-financing securities-market equilibria, and complete-market Arrow-Debreu equilibrium.

## Main results

* `Cslib.GameTheory.PredictionMarket.complete_market_card_ge`: any complete securities market over
  `m` binary base events requires at least `2 ^ m` securities
  [PennockSami2007, §26.3, pp. 657-658].
* `Cslib.GameTheory.PredictionMarket.BNCPT.sum_jointProb_eq_one`,
  `Cslib.GameTheory.PredictionMarket.BNCPT.sum_jointProb_event_eq`: normalization and conditional
  probability consistency of Bayesian-network factorizations [PennockSami2007, §26.3.2, p. 662].
* `Cslib.GameTheory.PredictionMarket.card_bnCondSecurity`,
  `Cslib.GameTheory.PredictionMarket.card_bnCondSecurity_le`,
  `Cslib.GameTheory.PredictionMarket.card_bnFamilySecurity`: exact compact security counts and
  `O(m · 2 ^ max |pa|)` compression bound [PennockSami2007, §26.3.2, p. 662].
* `Cslib.GameTheory.PredictionMarket.caraEqAllocation_budget`,
  `Cslib.GameTheory.PredictionMarket.caraEqAllocation_clearing`,
  `Cslib.GameTheory.PredictionMarket.caraEqAllocation_optimal`,
  `Cslib.GameTheory.PredictionMarket.caraEqAllocation_paretoOptimal`: CARA Arrow–Debreu
  equilibrium optimality and Pareto optimality.
* `Cslib.GameTheory.PredictionMarket.sum_mul_bnFamilyNetPayoff_eq_zero`,
  `Cslib.GameTheory.PredictionMarket.sum_mul_bnCondSecurityPayoff_eq_zero`,
  `Cslib.GameTheory.PredictionMarket.IsCARAMarketEquilibrium.sum_marginal_mul_eq_zero`,
  `Cslib.GameTheory.PredictionMarket.IsCARAMarketEquilibrium.marginal_eq_caraEqStatePrice`,
  `Cslib.GameTheory.PredictionMarket.IsCARAMarketEquilibrium.eq_caraEqAllocation`,
  `Cslib.GameTheory.PredictionMarket.cara_bnFamily_operationallyComplete`,
  `Cslib.GameTheory.PredictionMarket.bnFamilySpan_le_bnCondSpan_of_isMoral`,
  `Cslib.GameTheory.PredictionMarket.cara_bnCond_operationallyComplete_of_isMoral`:
  zero-expected-net pricing, CARA first-order optimality, uniqueness and Pareto optimality of all
  compact-market CARA equilibria, and full operational completeness of Markov/family-clique
  markets and moral-DAG conditional markets for CARA traders [PennockSami2007, §26.3.2, p. 662].
* `Cslib.GameTheory.PredictionMarket.collider_parentInteraction_notMem_bnCondSpan`,
  `Cslib.GameTheory.PredictionMarket.collider_caraEq_notMem_bnCondSpan`: sharpness counterexample
  on the 3-node collider `X_0 → X_2 ← X_1`.

## References

* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.3, pp. 657-658, and §26.3.2, pp. 661-662][PennockSami2007]
-/

public section

open Finset

namespace Cslib.GameTheory.PredictionMarket

section CompleteMarketLowerBound

/-- State space `{0, 1}^m` generated by `m` binary base events
[PennockSami2007, §26.3, pp. 657-658]. -/
abbrev BNState (m : ℕ) : Type := Fin m → Bool

/-- **Complete market size lower bound** [PennockSami2007, §26.3, pp. 657-658]: any finite family
of securities on `BNState m` whose payoff vectors span `BNState m → ℝ` has cardinality at least
`2 ^ m`. -/
theorem complete_market_card_ge {m : ℕ} {I : Type*} [Fintype I]
    {payoff : I → BNState m → ℝ} (hspan : Submodule.span ℝ (Set.range payoff) = ⊤) :
    2 ^ m ≤ Fintype.card I := by
  classical
  have h1 : Module.finrank ℝ (BNState m → ℝ) = 2 ^ m := by
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2 : Module.finrank ℝ (BNState m → ℝ) ≤ Fintype.card I := by
    rw [← finrank_top (R := ℝ) (M := BNState m → ℝ), ← hspan]
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range payoff))
        ≤ (Set.range payoff).toFinset.card := finrank_span_le_card (Set.range payoff)
      _ = Fintype.card (Set.range payoff) := Set.toFinset_card (Set.range payoff)
      _ ≤ Fintype.card I := Fintype.card_range_le payoff
  omega

end CompleteMarketLowerBound

section BayesNet

/-- A Bayesian network directed acyclic graph on `m` binary base events in topological order:
every parent of `k` has strictly smaller index `j < k` [PennockSami2007, §26.3.2, p. 662]. -/
@[ext]
structure BayesNetDAG (m : ℕ) where
  /-- Parent set `pa(X_k)` of base event `k`. -/
  parents : Fin m → Finset (Fin m)
  /-- Topological acyclicity: every parent of `k` has index `< k`. -/
  acyclic : ∀ k : Fin m, ∀ j ∈ parents k, j < k

/-- A Bayesian network DAG is **moral** if every two distinct parents of any node are joined by a
directed edge (automatically satisfied by trees, forests, and Markov chains with `|pa(k)| ≤ 1`). -/
@[expose] def BayesNetDAG.IsMoral {m : ℕ} (G : BayesNetDAG m) : Prop :=
  ∀ k : Fin m, ∀ i ∈ G.parents k, ∀ j ∈ G.parents k, i < j → i ∈ G.parents j

/-- Every DAG with in-degree at most `1` (tree, forest, or Markov chain) is moral. -/
theorem BayesNetDAG.isMoral_of_card_parents_le_one {m : ℕ} {G : BayesNetDAG m}
    (h : ∀ k, (G.parents k).card ≤ 1) : G.IsMoral := by
  intro k i hi j hj hij
  have heq : i = j := Finset.card_le_one.mp (h k) i hi j hj
  exact absurd heq hij.ne

/-- Assignment of truth values to the parent events `pa(X_k)` of node `k`. -/
abbrev ParentConfig {m : ℕ} (G : BayesNetDAG m) (k : Fin m) : Type :=
  {j : Fin m // j ∈ G.parents k} → Bool

/-- Restriction of a full state `ω : BNState m` to the parents of node `k`. -/
@[expose] def restrictParents {m : ℕ} (G : BayesNetDAG m) (k : Fin m) (ω : BNState m) :
    ParentConfig G k :=
  fun j => ω j.val

/-- Conditional probability table (CPT) on a Bayesian network DAG `G`: `prob k d` is the
conditional probability `Pr(X_k = true | pa(X_k) = d)` [PennockSami2007, §26.3.2, p. 662]. -/
@[ext]
structure BNCPT {m : ℕ} (G : BayesNetDAG m) where
  /-- Conditional probability `Pr(X_k = true | pa(X_k) = d)`. -/
  prob : (k : Fin m) → ParentConfig G k → ℝ

namespace BNCPT

variable {m : ℕ} {G : BayesNetDAG m}

/-- A CPT is valid if every conditional probability lies in `[0, 1]`. -/
@[expose] def IsValid (cpt : BNCPT G) : Prop :=
  ∀ k d, 0 ≤ cpt.prob k d ∧ cpt.prob k d ≤ 1

/-- A CPT is strictly positive if every conditional probability lies strictly in `(0, 1)`. -/
@[expose] def IsPos (cpt : BNCPT G) : Prop :=
  ∀ k d, 0 < cpt.prob k d ∧ cpt.prob k d < 1

theorem IsPos.isValid {cpt : BNCPT G} (h : cpt.IsPos) : cpt.IsValid :=
  fun k d => ⟨(h k d).1.le, (h k d).2.le⟩

/-- Single-node conditional factor `Pr(X_k = ω k | pa(X_k) = ω|_{pa(k)})`. -/
@[expose] def factorProb (cpt : BNCPT G) (k : Fin m) (ω : BNState m) : ℝ :=
  if ω k then cpt.prob k (restrictParents G k ω) else 1 - cpt.prob k (restrictParents G k ω)

/-- Factorized joint probability `Pr(ω) = ∏ k, Pr(X_k = ω k | pa(X_k) = ω|_{pa(k)})`
[PennockSami2007, §26.3.2, p. 662]. -/
@[expose] def jointProb (cpt : BNCPT G) (ω : BNState m) : ℝ :=
  ∏ k : Fin m, cpt.factorProb k ω

theorem factorProb_nonneg {cpt : BNCPT G} (h : cpt.IsValid) (k : Fin m) (ω : BNState m) :
    0 ≤ cpt.factorProb k ω := by
  have hk := h k (restrictParents G k ω)
  simp only [factorProb]
  split_ifs
  · exact hk.1
  · linarith [hk.2]

theorem factorProb_pos {cpt : BNCPT G} (h : cpt.IsPos) (k : Fin m) (ω : BNState m) :
    0 < cpt.factorProb k ω := by
  have hk := h k (restrictParents G k ω)
  simp only [factorProb]
  split_ifs
  · exact hk.1
  · linarith [hk.2]

theorem jointProb_nonneg {cpt : BNCPT G} (h : cpt.IsValid) (ω : BNState m) :
    0 ≤ cpt.jointProb ω :=
  prod_nonneg fun k _ => factorProb_nonneg h k ω

theorem jointProb_pos {cpt : BNCPT G} (h : cpt.IsPos) (ω : BNState m) :
    0 < cpt.jointProb ω :=
  prod_pos fun k _ => factorProb_pos h k ω

private theorem factorProb_congr (cpt : BNCPT G) (k : Fin m) {ω₁ ω₂ : BNState m}
    (hk : ω₁ k = ω₂ k) (hpa : ∀ j ∈ G.parents k, ω₁ j = ω₂ j) :
    cpt.factorProb k ω₁ = cpt.factorProb k ω₂ := by
  have hr : restrictParents G k ω₁ = restrictParents G k ω₂ :=
    funext fun j => hpa j.val j.property
  simp only [factorProb, hk, hr]

/-- Prefix marginalization: summing `cpt.jointProb ω` over all states matching a fixed prefix
`α : Fin n → Bool` on coordinates `< n` yields the product of the first `n` factors. -/
private theorem sum_jointProb_prefix (cpt : BNCPT G) (n : ℕ) (hn : n ≤ m) (α : Fin n → Bool)
    (ext : BNState m) (hext : ∀ i : Fin n, ext (Fin.castLE hn i) = α i) :
    ∑ ω ∈ univ.filter (fun ω : BNState m => ∀ i : Fin n, ω (Fin.castLE hn i) = α i),
        cpt.jointProb ω =
      ∏ i : Fin n, cpt.factorProb (Fin.castLE hn i) ext := by
  induction hd : m - n generalizing n α ext with
  | zero =>
    have hnm : n = m := by omega
    subst hnm
    have hfilt : univ.filter (fun ω : BNState n => ∀ i : Fin n, ω (Fin.castLE hn i) = α i) =
        {α} := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.castLE_refl]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [hfilt, sum_singleton]
    have hαext : ext = α := funext fun i => by simpa only [Fin.castLE_refl] using hext i
    simp only [hαext, jointProb, Fin.castLE_refl]
  | succ r ih =>
    have hlt : n < m := by omega
    let kn : Fin m := ⟨n, hlt⟩
    let S : Finset (BNState m) :=
      univ.filter fun ω : BNState m => ∀ i : Fin n, ω (Fin.castLE hn i) = α i
    let αStep (b : Bool) : Fin (n + 1) → Bool := fun i =>
      if h : i.val < n then α ⟨i.val, h⟩ else b
    let SStep (b : Bool) : Finset (BNState m) :=
      univ.filter fun ω : BNState m => ∀ i : Fin (n + 1), ω (Fin.castLE hlt i) = αStep b i
    have hSStep (b : Bool) : SStep b = S.filter (fun ω => ω kn = b) := by
      ext ω
      simp only [SStep, S, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have hi := h i.castSucc
          simpa only [αStep, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.castLE_castSucc] using hi
        · have hkn := h (Fin.last n)
          simpa only [αStep, Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.castLE, kn] using hkn
      · rintro ⟨hpref, hkn⟩ i
        by_cases hi : i.val < n
        · simp only [αStep, hi, ↓reduceDIte]
          exact hpref ⟨i.val, hi⟩
        · have hin : i.val = n := by omega
          simp only [αStep, hi, ↓reduceDIte]
          have hfin : Fin.castLE hlt i = kn := Fin.ext hin
          rw [hfin, hkn]
    have hSF_eq : SStep false = S.filter (fun ω => ¬ ω kn = true) := by
      rw [hSStep false]
      ext ω
      simp only [mem_filter, Bool.not_eq_true]
    change ∑ ω ∈ S, cpt.jointProb ω = _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun ω => ω kn = true), ← hSStep true, ← hSF_eq]
    have hextUpd (b : Bool) :
        ∀ i : Fin (n + 1), Function.update ext kn b (Fin.castLE hlt i) = αStep b i := fun i => by
      by_cases hi : i.val < n
      · have hne : Fin.castLE hlt i ≠ kn := fun heq => by
          have := congrArg Fin.val heq; simp [kn] at this; omega
        simp only [Function.update_of_ne hne, αStep, hi, ↓reduceDIte]
        exact hext ⟨i.val, hi⟩
      · have hin : i.val = n := by omega
        have heq : Fin.castLE hlt i = kn := Fin.ext hin
        simp only [heq, Function.update_self, αStep, hi, ↓reduceDIte]
    have hprodUpd (b : Bool) :
        ∏ i : Fin n, cpt.factorProb (Fin.castLE hlt i.castSucc) (Function.update ext kn b) =
          ∏ i : Fin n, cpt.factorProb (Fin.castLE hn i) ext := by
      refine prod_congr rfl fun i _ => factorProb_congr cpt _ ?_ fun j hj => ?_
      · have hne : Fin.castLE hn i ≠ kn := fun heq => by
          have := congrArg Fin.val heq; simp [kn] at this; omega
        exact Function.update_of_ne hne b ext
      · have hjlt : j.val < i.val := G.acyclic _ j hj
        have hne : j ≠ kn := fun heq => by
          have := congrArg Fin.val heq; simp [kn] at this; omega
        exact Function.update_of_ne hne b ext
    have hpaUpd (b : Bool) :
        restrictParents G kn (Function.update ext kn b) = restrictParents G kn ext := by
      funext j
      have hne : j.val ≠ kn := (G.acyclic kn j.val j.property).ne
      exact Function.update_of_ne hne b ext
    rw [ih (n + 1) hlt (αStep true) (Function.update ext kn true) (hextUpd true) (by omega),
      ih (n + 1) hlt (αStep false) (Function.update ext kn false) (hextUpd false) (by omega)]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hprodUpd true, hprodUpd false]
    have hlast_eq : Fin.castLE hlt (Fin.last n) = kn := Fin.ext rfl
    have hlastT : cpt.factorProb (Fin.castLE hlt (Fin.last n)) (Function.update ext kn true) =
        cpt.prob kn (restrictParents G kn ext) := by
      rw [hlast_eq, factorProb, Function.update_self, hpaUpd true]
      simp only [↓reduceIte]
    have hlastF : cpt.factorProb (Fin.castLE hlt (Fin.last n)) (Function.update ext kn false) =
        1 - cpt.prob kn (restrictParents G kn ext) := by
      rw [hlast_eq, factorProb, Function.update_self, hpaUpd false]
      simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlastT, hlastF]
    ring

/-- **Normalization of Bayesian-network joint distributions** [PennockSami2007, §26.3.2, p. 662]:
the factorized product `∏ k, Pr(X_k | pa(X_k))` sums to `1` over all `2 ^ m` states. -/
theorem sum_jointProb_eq_one (cpt : BNCPT G) : ∑ ω : BNState m, cpt.jointProb ω = 1 := by
  have h := sum_jointProb_prefix cpt 0 (Nat.zero_le m) Fin.elim0 (fun _ => false) fun i => i.elim0
  have hfilt : univ.filter (fun ω : BNState m =>
      ∀ i : Fin 0, ω (Fin.castLE (Nat.zero_le m) i) = Fin.elim0 i) = univ := by
    ext ω; simp
  rw [hfilt] at h
  simpa only [Fin.prod_univ_zero] using h

/-- Every valid CPT defines a probability distribution in `probSimplex (BNState m)`. -/
theorem jointProb_mem_probSimplex {cpt : BNCPT G} (h : cpt.IsValid) :
    cpt.jointProb ∈ probSimplex (BNState m) :=
  isMixedStrategy_iff.2 ⟨jointProb_nonneg h, sum_jointProb_eq_one cpt⟩

/-- Every strictly positive CPT defines a strictly positive distribution in
`openProbSimplex (BNState m)`. -/
theorem jointProb_mem_openProbSimplex {cpt : BNCPT G} (h : cpt.IsPos) :
    cpt.jointProb ∈ openProbSimplex (BNState m) :=
  ⟨jointProb_mem_probSimplex h.isValid, jointProb_pos h⟩

/-- **CPT conditional-probability consistency** [PennockSami2007, §26.3.2, p. 662]: for every node
`k` and parent configuration `d`, the joint probability of `(X_k = true ∧ pa(X_k) = d)` equals
`cpt.prob k d` times the marginal probability of `(pa(X_k) = d)`. -/
theorem sum_jointProb_event_eq (cpt : BNCPT G) (k : Fin m) (d : ParentConfig G k) :
    ∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d ∧ ω k = true),
        cpt.jointProb ω =
      cpt.prob k d *
        ∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d), cpt.jointProb ω := by
  classical
  let Pref : Type := Fin k.val → Bool
  let matchesD (α : Pref) : Prop :=
    ∀ j : {r : Fin m // r ∈ G.parents k}, α ⟨j.val.val, G.acyclic k j.val j.property⟩ = d j
  let extend (α : Pref) (b : Bool) : BNState m := fun r =>
    if hr : r.val < k.val then α ⟨r.val, hr⟩ else if r = k then b else false
  have hfiber (α : Pref) (b : Bool) :
      ∑ ω ∈ univ.filter (fun ω : BNState m =>
          (∀ i : Fin k.val, ω (Fin.castLE k.isLt.le i) = α i) ∧ ω k = b),
          cpt.jointProb ω =
        (∏ i : Fin k.val, cpt.factorProb (Fin.castLE k.isLt.le i) (extend α b)) *
          (if b then cpt.prob k (restrictParents G k (extend α b))
           else 1 - cpt.prob k (restrictParents G k (extend α b))) := by
    let α' : Fin (k.val + 1) → Bool := fun i => if hi : i.val < k.val then α ⟨i.val, hi⟩ else b
    have hfilt : univ.filter (fun ω : BNState m =>
        (∀ i : Fin k.val, ω (Fin.castLE k.isLt.le i) = α i) ∧ ω k = b) =
      univ.filter (fun ω : BNState m => ∀ i : Fin (k.val + 1), ω (Fin.castLE k.isLt i) = α' i) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.val < k.val
        · simp only [α', hi, ↓reduceDIte]
          exact h1 ⟨i.val, hi⟩
        · have hik : i.val = k.val := by omega
          have heq : Fin.castLE k.isLt i = k := Fin.ext hik
          simp only [α', hi, ↓reduceDIte, heq, h2]
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have hi := h i.castSucc
          simpa only [α', Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.castLE_castSucc] using hi
        · have hk := h (Fin.last k.val)
          have hfin : Fin.castLE k.isLt (Fin.last k.val) = k := Fin.ext rfl
          simpa only [α', Fin.val_last, lt_irrefl, ↓reduceDIte, hfin] using hk
    rw [hfilt]
    have hext' : ∀ i : Fin (k.val + 1), extend α b (Fin.castLE k.isLt i) = α' i := fun i => by
      by_cases hi : i.val < k.val
      · simp only [extend, α', Fin.val_castLE, hi, ↓reduceDIte]
      · have hik : i.val = k.val := by omega
        have heq : Fin.castLE k.isLt i = k := Fin.ext hik
        rw [heq]
        simp only [extend, α', lt_irrefl, ↓reduceDIte, ↓reduceIte, hi]
    rw [sum_jointProb_prefix cpt (k.val + 1) k.isLt α' (extend α b) hext', Fin.prod_univ_castSucc]
    have hlast : cpt.factorProb (Fin.castLE k.isLt (Fin.last k.val)) (extend α b) =
        if b then cpt.prob k (restrictParents G k (extend α b))
        else 1 - cpt.prob k (restrictParents G k (extend α b)) := by
      have hk_eq : Fin.castLE k.isLt (Fin.last k.val) = k := Fin.ext rfl
      rw [hk_eq, factorProb]
      have hkb : extend α b k = b := by simp [extend]
      rw [hkb]
    rw [hlast]
    rfl
  have hprefix_eq (α : Pref) :
      ∏ i : Fin k.val, cpt.factorProb (Fin.castLE k.isLt.le i) (extend α true) =
        ∏ i : Fin k.val, cpt.factorProb (Fin.castLE k.isLt.le i) (extend α false) := by
    refine prod_congr rfl fun i _ => factorProb_congr cpt _ ?_ fun j hj => ?_
    · simp only [extend, Fin.val_castLE, i.isLt, ↓reduceDIte]
    · have hjlt : j.val < k.val := (G.acyclic _ j hj).trans i.isLt
      simp only [extend, hjlt, ↓reduceDIte]
  have hpa_eq (α : Pref) (hα : matchesD α) (b : Bool) :
      restrictParents G k (extend α b) = d := by
    funext j
    have hjlt : j.val.val < k.val := G.acyclic k j.val j.property
    simp only [restrictParents, extend, hjlt, ↓reduceDIte]
    exact hα j
  have hpart (P : BNState m → Prop) [DecidablePred P] :
      ∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d ∧ P ω), cpt.jointProb ω =
        ∑ α ∈ univ.filter matchesD,
          ∑ ω ∈ univ.filter (fun ω : BNState m =>
            (∀ i : Fin k.val, ω (Fin.castLE k.isLt.le i) = α i) ∧ P ω),
            cpt.jointProb ω := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · rintro ⟨hd, hP⟩
        refine ⟨fun i => ω (Fin.castLE k.isLt.le i), ?_, fun _ => rfl, hP⟩
        intro j
        exact congrFun hd j
      · rintro ⟨α, hα, hpref, hP⟩
        refine ⟨funext fun j => ?_, hP⟩
        have hjlt : j.val.val < k.val := G.acyclic k j.val j.property
        have hfin : j.val = Fin.castLE k.isLt.le ⟨j.val.val, hjlt⟩ := Fin.ext rfl
        rw [restrictParents, hfin, hpref ⟨j.val.val, hjlt⟩, hα j]
    · intro α₁ _ α₂ _ hne
      exact Finset.disjoint_left.mpr fun ω h1 h2 => by
        rw [mem_filter] at h1 h2
        exact hne (funext fun i => (h1.2.1 i).symm.trans (h2.2.1 i))
  have hlhs : ∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d ∧ ω k = true),
      cpt.jointProb ω =
      cpt.prob k d * ∑ α ∈ univ.filter matchesD,
        ∏ i : Fin k.val, cpt.factorProb (Fin.castLE k.isLt.le i) (extend α true) := by
    rw [hpart (fun ω => ω k = true), mul_sum]
    refine sum_congr rfl fun α hα => ?_
    rw [hfiber α true, hpa_eq α (mem_filter.mp hα).2 true]
    simp only [↓reduceIte, mul_comm]
  have hrhs : ∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d), cpt.jointProb ω =
      ∑ α ∈ univ.filter matchesD,
        ∏ i : Fin k.val, cpt.factorProb (Fin.castLE k.isLt.le i) (extend α true) := by
    have hrew : univ.filter (fun ω : BNState m => restrictParents G k ω = d) =
        univ.filter (fun ω : BNState m => restrictParents G k ω = d ∧ True) := by
      ext ω; simp
    rw [hrew, hpart (fun _ => True)]
    refine sum_congr rfl fun α hα => ?_
    have hαm := (mem_filter.mp hα).2
    let Sα : Finset (BNState m) :=
      univ.filter fun ω : BNState m =>
        (∀ i : Fin k.val, ω (Fin.castLE k.isLt.le i) = α i) ∧ True
    have hsplit : ∑ ω ∈ Sα, cpt.jointProb ω =
        (∑ ω ∈ Sα.filter (fun ω => ω k = true), cpt.jointProb ω) +
          ∑ ω ∈ Sα.filter (fun ω => ¬ ω k = true), cpt.jointProb ω :=
      (Finset.sum_filter_add_sum_filter_not Sα (fun ω => ω k = true) cpt.jointProb).symm
    change ∑ ω ∈ Sα, cpt.jointProb ω = _
    rw [hsplit]
    have hT : Sα.filter (fun ω => ω k = true) =
        univ.filter (fun ω : BNState m =>
          (∀ i : Fin k.val, ω (Fin.castLE k.isLt.le i) = α i) ∧ ω k = true) := by
      ext ω; simp [Sα]
    have hF : Sα.filter (fun ω => ¬ ω k = true) =
        univ.filter (fun ω : BNState m =>
          (∀ i : Fin k.val, ω (Fin.castLE k.isLt.le i) = α i) ∧ ω k = false) := by
      ext ω; simp [Sα]
    rw [hT, hF, hfiber α true, hfiber α false,
      hpa_eq α hαm true, hpa_eq α hαm false, ← hprefix_eq α]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [hlhs, hrhs]

end BNCPT

/-! ### Compact BN-Structured Conditional and Family-Clique Securities (§26.3.2, p. 662) -/

/-- Index type of BN-structured conditional securities `S_{X_k | pa(X_k) = d}`
[PennockSami2007, §26.3.2, p. 662]. -/
abbrev BNCondSecurity {m : ℕ} (G : BayesNetDAG m) : Type :=
  (k : Fin m) × ParentConfig G k

/-- Index type of moralized family-clique indicator securities `S_{X_k = b, pa(X_k) = d}`
[PennockSami2007, §26.3.2, p. 662]. -/
abbrev BNFamilySecurity {m : ℕ} (G : BayesNetDAG m) : Type :=
  (k : Fin m) × ParentConfig G k × Bool

/-- Exact number of BN-structured conditional securities: `∑ k, 2 ^ |pa(X_k)|`
[PennockSami2007, §26.3.2, p. 662]. -/
theorem card_bnCondSecurity {m : ℕ} (G : BayesNetDAG m) :
    Fintype.card (BNCondSecurity G) = ∑ k : Fin m, 2 ^ (G.parents k).card := by
  simp only [BNCondSecurity, Fintype.card_sigma, ParentConfig, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

/-- **Exponential compression bound for BN-structured markets** [PennockSami2007, §26.3.2, p. 662]:
if every node has at most `D` parents, the BN-structured market contains at most `m * 2 ^ D`
conditional securities. -/
theorem card_bnCondSecurity_le {m D : ℕ} (G : BayesNetDAG m) (hD : ∀ k, (G.parents k).card ≤ D) :
    Fintype.card (BNCondSecurity G) ≤ m * 2 ^ D := by
  rw [card_bnCondSecurity]
  calc ∑ k : Fin m, 2 ^ (G.parents k).card
      ≤ ∑ _k : Fin m, 2 ^ D := sum_le_sum fun k _ => Nat.pow_le_pow_right (by omega) (hD k)
    _ = m * 2 ^ D := by simp

/-- Exact number of moralized family-clique securities: `2 * ∑ k, 2 ^ |pa(X_k)| ≤ 2 * m * 2 ^ D`
[PennockSami2007, §26.3.2, p. 662]. -/
theorem card_bnFamilySecurity {m : ℕ} (G : BayesNetDAG m) :
    Fintype.card (BNFamilySecurity G) = 2 * ∑ k : Fin m, 2 ^ (G.parents k).card := by
  simp only [BNFamilySecurity, Fintype.card_sigma, Fintype.card_prod, ParentConfig,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, mul_sum]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- Payoff vector of conditional security `S_{X_k | pa(X_k) = d}` traded at unit price `price c`:
pays `1 - price c` when `pa(X_k) = d ∧ X_k = true`, `-price c` when `pa(X_k) = d ∧ X_k = false`,
and `0` (cancelled and refunded) when `pa(X_k) ≠ d` [PennockSami2007, §26.3.1–§26.3.2]. -/
def bnCondSecurityPayoff {m : ℕ} (G : BayesNetDAG m) (price : BNCondSecurity G → ℝ) :
    BNCondSecurity G → BNState m → ℝ
  | ⟨k, d⟩, ω =>
    if restrictParents G k ω = d then
      (if ω k then (1 : ℝ) else 0) - price ⟨k, d⟩
    else 0

/-- Evaluation of `bnCondSecurityPayoff` on a conditional security `⟨k, d⟩` at state `ω`. -/
@[simp]
theorem bnCondSecurityPayoff_apply {m : ℕ} (G : BayesNetDAG m) (price : BNCondSecurity G → ℝ)
    (k : Fin m) (d : ParentConfig G k) (ω : BNState m) :
    bnCondSecurityPayoff G price ⟨k, d⟩ ω =
      if restrictParents G k ω = d then
        (if ω k then (1 : ℝ) else 0) - price ⟨k, d⟩
      else 0 := by
  rfl

/-- Payoff indicator vector of family-clique security `S_{X_k = b, pa(X_k) = d}`: pays `$1` iff
`pa(X_k) = d` and `X_k = b`, and `$0` otherwise. -/
def bnFamilyIndicator {m : ℕ} (G : BayesNetDAG m) : BNFamilySecurity G → BNState m → ℝ
  | ⟨k, d, b⟩, ω => if restrictParents G k ω = d ∧ ω k = b then 1 else 0

/-- Evaluation of `bnFamilyIndicator` on a family-clique security `⟨k, d, b⟩` at state `ω`. -/
@[simp]
theorem bnFamilyIndicator_apply {m : ℕ} (G : BayesNetDAG m) (k : Fin m) (d : ParentConfig G k)
    (b : Bool) (ω : BNState m) :
    bnFamilyIndicator G ⟨k, d, b⟩ ω =
      if restrictParents G k ω = d ∧ ω k = b then 1 else 0 := by
  rfl

/-- Net (price-subtracted) payoff of family-clique security `s` traded at unit price `price s`:
pays `1 - price s` when `s` holds and `-price s` otherwise. -/
def bnFamilyNetPayoff {m : ℕ} (G : BayesNetDAG m) (price : BNFamilySecurity G → ℝ)
    (s : BNFamilySecurity G) (ω : BNState m) : ℝ :=
  bnFamilyIndicator G s ω - price s

/-- Evaluation of `bnFamilyNetPayoff` at security `s` and state `ω`. -/
@[simp]
theorem bnFamilyNetPayoff_apply {m : ℕ} (G : BayesNetDAG m) (price : BNFamilySecurity G → ℝ)
    (s : BNFamilySecurity G) (ω : BNState m) :
    bnFamilyNetPayoff G price s ω = bnFamilyIndicator G s ω - price s := by
  rfl

/-- The `π`-fair equilibrium unit price `π(X_k = b ∧ pa(X_k) = d)` of family-clique security `s`
under state-price distribution `π` [PennockSami2007, §26.3.2, p. 662]. -/
noncomputable def bnFamilyEqPrice {m : ℕ} (G : BayesNetDAG m) (π : BNState m → ℝ)
    (s : BNFamilySecurity G) : ℝ :=
  ∑ ω, π ω * bnFamilyIndicator G s ω

/-- Evaluation of `bnFamilyEqPrice` at family-clique security `s`. -/
theorem bnFamilyEqPrice_apply {m : ℕ} (G : BayesNetDAG m) (π : BNState m → ℝ)
    (s : BNFamilySecurity G) :
    bnFamilyEqPrice G π s = ∑ ω, π ω * bnFamilyIndicator G s ω := by
  rfl

/-- The `π`-fair conditional equilibrium price `π(X_k = true ∧ pa(X_k) = d) / π(pa(X_k) = d)` of
conditional security `S_{X_k | pa(X_k) = d}` under state-price distribution `π`
[PennockSami2007, §26.3.2, p. 662]. -/
noncomputable def bnCondEqPrice {m : ℕ} (G : BayesNetDAG m) (π : BNState m → ℝ) :
    BNCondSecurity G → ℝ
  | ⟨k, d⟩ =>
    (∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d ∧ ω k = true), π ω) /
      (∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d), π ω)

/-- Evaluation of `bnCondEqPrice` at conditional security `⟨k, d⟩`. -/
theorem bnCondEqPrice_apply {m : ℕ} (G : BayesNetDAG m) (π : BNState m → ℝ)
    (k : Fin m) (d : ParentConfig G k) :
    bnCondEqPrice G π ⟨k, d⟩ =
      (∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d ∧ ω k = true), π ω) /
        (∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d), π ω) := by
  rfl

private theorem sum_parentEvent_pos {m : ℕ} (G : BayesNetDAG m) {π : BNState m → ℝ}
    (hπ : ∀ ω, 0 < π ω) (k : Fin m) (d : ParentConfig G k) :
    0 < ∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d), π ω := by
  let ω₀ : BNState m := fun r => if h : r ∈ G.parents k then d ⟨r, h⟩ else false
  have hmem : ω₀ ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d) := by
    rw [mem_filter]
    exact ⟨mem_univ _, funext fun j => by simp [restrictParents, ω₀, j.property]⟩
  exact sum_pos (fun ω _ => hπ ω) ⟨ω₀, hmem⟩

private theorem sum_mul_bnCondSecurityPayoff {m : ℕ} (G : BayesNetDAG m) (π : BNState m → ℝ)
    (price : BNCondSecurity G → ℝ) (k : Fin m) (d : ParentConfig G k) :
    ∑ ω, π ω * bnCondSecurityPayoff G price ⟨k, d⟩ ω =
      (∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d ∧ ω k = true), π ω) -
        price ⟨k, d⟩ *
          (∑ ω ∈ univ.filter (fun ω : BNState m => restrictParents G k ω = d), π ω) := by
  have hterm (ω : BNState m) :
      π ω * bnCondSecurityPayoff G price ⟨k, d⟩ ω =
        if restrictParents G k ω = d then
          (if ω k = true then π ω else 0) - π ω * price ⟨k, d⟩
        else 0 := by
    simp only [bnCondSecurityPayoff_apply]
    split_ifs <;> ring
  simp only [hterm, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.filter_filter,
    ← Finset.sum_mul, mul_comm (price ⟨k, d⟩)]

/-- At `bnFamilyEqPrice G π`, every family-clique security has zero expected net payoff under `π`.
-/
theorem sum_mul_bnFamilyNetPayoff_eq_zero {m : ℕ} (G : BayesNetDAG m) {π : BNState m → ℝ}
    (hsum : ∑ ω, π ω = 1) (s : BNFamilySecurity G) :
    ∑ ω, π ω * bnFamilyNetPayoff G (bnFamilyEqPrice G π) s ω = 0 := by
  simp only [bnFamilyNetPayoff_apply, bnFamilyEqPrice_apply, mul_sub, sum_sub_distrib, ← sum_mul,
    hsum, one_mul, sub_self]

/-- At `bnCondEqPrice G π`, every BN conditional security has zero expected net payoff under any
strictly positive state-price distribution `π` [PennockSami2007, §26.3.2, p. 662]. -/
theorem sum_mul_bnCondSecurityPayoff_eq_zero {m : ℕ} (G : BayesNetDAG m) {π : BNState m → ℝ}
    (hπ : ∀ ω, 0 < π ω) (s : BNCondSecurity G) :
    ∑ ω, π ω * bnCondSecurityPayoff G (bnCondEqPrice G π) s ω = 0 := by
  rcases s with ⟨k, d⟩
  rw [sum_mul_bnCondSecurityPayoff, bnCondEqPrice_apply,
    div_mul_cancel₀ _ (sum_parentEvent_pos G hπ k d).ne', sub_self]

/-- Payoff subspace spanned by risk-free cash `{1}` and the BN-structured conditional securities
`{S_{X_k | pa(X_k) = d}}` at price vector `price`. -/
def bnCondSpan {m : ℕ} (G : BayesNetDAG m) (price : BNCondSecurity G → ℝ) :
    Submodule ℝ (BNState m → ℝ) :=
  Submodule.span ℝ
    (insert (fun _ : BNState m => (1 : ℝ)) (Set.range (bnCondSecurityPayoff G price)))

/-- Payoff subspace spanned by risk-free cash `{1}` and the moralized family-clique securities
`{S_{X_k = b, pa(X_k) = d}}` (for `m > 0`, `{1}` is already spanned by the family indicators). -/
def bnFamilySpan {m : ℕ} (G : BayesNetDAG m) : Submodule ℝ (BNState m → ℝ) :=
  Submodule.span ℝ (insert (fun _ : BNState m => (1 : ℝ)) (Set.range (bnFamilyIndicator G)))

/-- For `0 < m`, constant risk-free cash already lies in the span of `bnFamilyIndicator G` alone. -/
theorem const_one_mem_span_bnFamilyIndicator {m : ℕ} (hm : 0 < m) (G : BayesNetDAG m) :
    (fun _ : BNState m => (1 : ℝ)) ∈ Submodule.span ℝ (Set.range (bnFamilyIndicator G)) := by
  let k0 : Fin m := ⟨0, hm⟩
  have hpa0 : ∀ j, j ∉ G.parents k0 := fun j hj => Nat.not_lt_zero j.val (G.acyclic k0 j hj)
  let d0 : ParentConfig G k0 := fun j => False.elim (hpa0 j.val j.property)
  have hT : bnFamilyIndicator G ⟨k0, d0, true⟩ ∈
      Submodule.span ℝ (Set.range (bnFamilyIndicator G)) :=
    Submodule.subset_span ⟨⟨k0, d0, true⟩, rfl⟩
  have hF : bnFamilyIndicator G ⟨k0, d0, false⟩ ∈
      Submodule.span ℝ (Set.range (bnFamilyIndicator G)) :=
    Submodule.subset_span ⟨⟨k0, d0, false⟩, rfl⟩
  have hsum : bnFamilyIndicator G ⟨k0, d0, true⟩ + bnFamilyIndicator G ⟨k0, d0, false⟩ =
      fun _ => (1 : ℝ) := by
    funext ω
    have hrest : restrictParents G k0 ω = d0 := funext fun j => False.elim (hpa0 j.val j.property)
    simp only [Pi.add_apply, bnFamilyIndicator, hrest, true_and]
    cases ω k0 <;> simp
  rw [← hsum]
  exact Submodule.add_mem _ hT hF

/-- For any **moral** Bayesian network DAG `G` (including all trees, forests, and Markov chains),
every family-clique indicator lies in the linear span of risk-free cash plus the pure conditional
securities `S_{X_k | pa(X_k) = d}` at *any* price vector `price`. -/
theorem bnFamilySpan_le_bnCondSpan_of_isMoral {m : ℕ} {G : BayesNetDAG m} (hmoral : G.IsMoral)
    (price : BNCondSecurity G → ℝ) :
    bnFamilySpan G ≤ bnCondSpan G price := by
  classical
  have hparent_mem : ∀ (n : ℕ) (k : Fin m), k.val = n → ∀ d : ParentConfig G k,
      (fun ω : BNState m => if restrictParents G k ω = d then (1 : ℝ) else 0) ∈
        bnCondSpan G price := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hk d
      by_cases hemp : (G.parents k).Nonempty
      · let j : Fin m := (G.parents k).max' hemp
        have hj_mem : j ∈ G.parents k := Finset.max'_mem (G.parents k) hemp
        have hj_lt : j.val < n := hk ▸ G.acyclic k j hj_mem
        have hsub : ∀ i ∈ G.parents k, i ≠ j → i ∈ G.parents j := fun i hi hij => by
          have hle : i ≤ j := Finset.le_max' (G.parents k) i hi
          exact hmoral k i hi j hj_mem (lt_of_le_of_ne hle hij)
        let b : Bool := d ⟨j, hj_mem⟩
        let compat (d' : ParentConfig G j) : Prop :=
          ∀ i : {r : Fin m // r ∈ G.parents k}, (h : i.val ≠ j) →
            d' ⟨i.val, hsub i.val i.property h⟩ = d i
        have hterm (d' : ParentConfig G j) :
            (fun ω : BNState m =>
              if restrictParents G j ω = d' ∧ ω j = b then (1 : ℝ) else 0) ∈
              bnCondSpan G price := by
          have hpj : (fun ω : BNState m => if restrictParents G j ω = d' then (1 : ℝ) else 0) ∈
              bnCondSpan G price := ih j.val hj_lt j rfl d'
          have hcond : bnCondSecurityPayoff G price ⟨j, d'⟩ ∈ bnCondSpan G price :=
            Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨j, d'⟩, rfl⟩)
          have htrue : (fun ω : BNState m =>
              if restrictParents G j ω = d' ∧ ω j = true then (1 : ℝ) else 0) =
              bnCondSecurityPayoff G price ⟨j, d'⟩ +
                price ⟨j, d'⟩ • (fun ω : BNState m =>
                  if restrictParents G j ω = d' then (1 : ℝ) else 0) := by
            funext ω
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bnCondSecurityPayoff]
            by_cases h1 : restrictParents G j ω = d' <;> by_cases h2 : ω j = true <;>
              simp [h1, h2]
          have htrue_mem : (fun ω : BNState m =>
              if restrictParents G j ω = d' ∧ ω j = true then (1 : ℝ) else 0) ∈
              bnCondSpan G price := by
            rw [htrue]
            exact Submodule.add_mem _ hcond (Submodule.smul_mem _ _ hpj)
          cases hb : b
          · have hfalse : (fun ω : BNState m =>
                if restrictParents G j ω = d' ∧ ω j = false then (1 : ℝ) else 0) =
                (fun ω : BNState m => if restrictParents G j ω = d' then (1 : ℝ) else 0) -
                  (fun ω : BNState m =>
                    if restrictParents G j ω = d' ∧ ω j = true then (1 : ℝ) else 0) := by
              funext ω
              simp only [Pi.sub_apply]
              by_cases h1 : restrictParents G j ω = d' <;> cases h2 : ω j <;> simp [h1]
            rw [hfalse]
            exact Submodule.sub_mem _ hpj htrue_mem
          · exact htrue_mem
        have hsum_eq : (fun ω : BNState m => if restrictParents G k ω = d then (1 : ℝ) else 0) =
            ∑ d' ∈ univ.filter compat,
              (fun ω : BNState m =>
                if restrictParents G j ω = d' ∧ ω j = b then (1 : ℝ) else 0) := by
          funext ω
          rw [Finset.sum_apply]
          by_cases hmatch : restrictParents G k ω = d
          · simp only [hmatch, ↓reduceIte]
            have hmem : restrictParents G j ω ∈ univ.filter compat := by
              rw [mem_filter]
              refine ⟨mem_univ _, fun i _ => ?_⟩
              exact congrFun hmatch i
            have hωj : ω j = b := congrFun hmatch ⟨j, hj_mem⟩
            rw [Finset.sum_eq_single (restrictParents G j ω)]
            · simp [hωj]
            · intro d' _ hne
              simp [hne.symm]
            · intro hnot; exact absurd hmem hnot
          · simp only [hmatch, ↓reduceIte]
            symm
            refine sum_eq_zero fun d' hd' => ?_
            have hnot : ¬ (restrictParents G j ω = d' ∧ ω j = b) := by
              rintro ⟨h1, h2⟩
              apply hmatch
              funext i
              by_cases hij : i.val = j
              · have hi_eq : i = ⟨j, hj_mem⟩ := Subtype.ext hij
                rw [hi_eq]; exact h2
              · have hc := (mem_filter.mp hd').2 i hij
                have h1i := congrFun h1 ⟨i.val, hsub i.val i.property hij⟩
                exact h1i.trans hc
            simp only [hnot, ↓reduceIte]
        rw [hsum_eq]
        exact Submodule.sum_mem _ fun d' _ => hterm d'
      · have hconst : (fun ω : BNState m => if restrictParents G k ω = d then (1 : ℝ) else 0) =
            fun _ => (1 : ℝ) := by
          funext ω
          have heq : restrictParents G k ω = d :=
            funext fun j => False.elim (hemp ⟨j.val, j.property⟩)
          simp only [heq, ↓reduceIte]
        rw [hconst]
        exact Submodule.subset_span (Set.mem_insert_self _ _)
  rw [bnFamilySpan, Submodule.span_le]
  rintro v (rfl | ⟨⟨k, d, b⟩, rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert_self _ _)
  · have hpa := hparent_mem k.val k rfl d
    have hcond : bnCondSecurityPayoff G price ⟨k, d⟩ ∈ bnCondSpan G price :=
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨k, d⟩, rfl⟩)
    have htrue : bnFamilyIndicator G ⟨k, d, true⟩ =
        bnCondSecurityPayoff G price ⟨k, d⟩ +
          price ⟨k, d⟩ •
            (fun ω : BNState m => if restrictParents G k ω = d then (1 : ℝ) else 0) := by
      funext ω
      simp only [bnFamilyIndicator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bnCondSecurityPayoff]
      by_cases h1 : restrictParents G k ω = d <;> by_cases h2 : ω k = true <;> simp [h1, h2]
    have htrue_mem : bnFamilyIndicator G ⟨k, d, true⟩ ∈ bnCondSpan G price := by
      rw [htrue]
      exact Submodule.add_mem _ hcond (Submodule.smul_mem _ _ hpa)
    cases b
    · have hfalse : bnFamilyIndicator G ⟨k, d, false⟩ =
          (fun ω : BNState m => if restrictParents G k ω = d then (1 : ℝ) else 0) -
            bnFamilyIndicator G ⟨k, d, true⟩ := by
        funext ω
        simp only [bnFamilyIndicator, Pi.sub_apply]
        by_cases h1 : restrictParents G k ω = d <;> cases h2 : ω k <;> simp [h1]
      rw [hfalse]
      exact Submodule.sub_mem _ hpa htrue_mem
    · exact htrue_mem

end BayesNet

/-! ### CARA Arrow–Debreu Equilibrium and Operational Completeness (§26.3.2, p. 662) -/

section CARAEquilibrium

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Negative exponential (Constant Absolute Risk Aversion, CARA) utility `u_τ(w) = -exp(-w / τ)`
with risk tolerance `τ > 0` [PennockSami2007, §26.3.2, p. 662]. -/
noncomputable def caraUtility (τ w : ℝ) : ℝ :=
  -Real.exp (-w / τ)

/-- Expected CARA utility of state-contingent wealth allocation `w : Ω → ℝ` under belief `P`. -/
noncomputable def caraExpectedUtility (P : Ω → ℝ) (τ : ℝ) (w : Ω → ℝ) : ℝ :=
  ∑ ω, P ω * caraUtility τ (w ω)

/-- Pareto optimality of a feasible wealth allocation `w : ι → Ω → ℝ` with aggregate endowment
`∑ i, w₀ i` across states [PennockSami2007, §26.3.2, p. 662]. -/
@[expose] def IsCARAParetoOptimal (P : ι → Ω → ℝ) (τ w₀ : ι → ℝ) (w : ι → Ω → ℝ) : Prop :=
  (∀ ω, ∑ i, w i ω = ∑ i, w₀ i) ∧
    ∀ w' : ι → Ω → ℝ, (∀ ω, ∑ i, w' i ω = ∑ i, w₀ i) →
      (∀ i, caraExpectedUtility (P i) (τ i) (w i) ≤ caraExpectedUtility (P i) (τ i) (w' i)) →
      ∀ i, caraExpectedUtility (P i) (τ i) (w' i) = caraExpectedUtility (P i) (τ i) (w i)

/-- Complete-market CARA Arrow–Debreu equilibrium state prices: the normalized
risk-tolerance-weighted geometric mean `π(ω) ∝ ∏ i, P_i(ω)^{τ_i / ∑_j τ_j}`. -/
noncomputable def caraEqStatePrice (P : ι → Ω → ℝ) (τ : ι → ℝ) (ω : Ω) : ℝ :=
  (∏ i, (P i ω) ^ (τ i / ∑ j, τ j)) / ∑ ω', ∏ i, (P i ω') ^ (τ i / ∑ j, τ j)

/-- Complete-market CARA Arrow–Debreu equilibrium allocation for trader `i`. -/
noncomputable def caraEqAllocation (P : ι → Ω → ℝ) (τ w₀ : ι → ℝ) (i : ι) (ω : Ω) : ℝ :=
  w₀ i + τ i * Real.log (P i ω / caraEqStatePrice P τ ω) -
    τ i * ∑ ω', caraEqStatePrice P τ ω' * Real.log (P i ω' / caraEqStatePrice P τ ω')

/-- Unfolding formula for `caraEqStatePrice`. -/
theorem caraEqStatePrice_apply (P : ι → Ω → ℝ) (τ : ι → ℝ) (ω : Ω) :
    caraEqStatePrice P τ ω =
      (∏ i, (P i ω) ^ (τ i / ∑ j, τ j)) / ∑ ω', ∏ i, (P i ω') ^ (τ i / ∑ j, τ j) := by
  rfl

/-- Unfolding formula for `caraEqAllocation`. -/
theorem caraEqAllocation_apply (P : ι → Ω → ℝ) (τ w₀ : ι → ℝ) (i : ι) (ω : Ω) :
    caraEqAllocation P τ w₀ i ω =
      w₀ i + τ i * Real.log (P i ω / caraEqStatePrice P τ ω) -
        τ i * ∑ ω', caraEqStatePrice P τ ω' * Real.log (P i ω' / caraEqStatePrice P τ ω') := by
  rfl

@[simp]
theorem caraUtility_apply (τ w : ℝ) : caraUtility τ w = -Real.exp (-w / τ) := by
  rfl

@[simp]
theorem caraExpectedUtility_apply (P : Ω → ℝ) (τ : ℝ) (w : Ω → ℝ) :
    caraExpectedUtility P τ w = ∑ ω, P ω * caraUtility τ (w ω) := by
  rfl

omit [Fintype Ω] in
private theorem geomPool_pos {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω) (τ : ι → ℝ) (ω : Ω) :
    0 < ∏ i, (P i ω) ^ (τ i / ∑ j, τ j) :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (hP i ω) _

private theorem sum_geomPool_pos [Nonempty Ω] {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω)
    (τ : ι → ℝ) :
    0 < ∑ ω : Ω, ∏ i, (P i ω) ^ (τ i / ∑ j, τ j) :=
  sum_pos (fun ω _ => geomPool_pos hP τ ω) univ_nonempty

/-- Equilibrium CARA state prices lie in `openProbSimplex Ω`. -/
theorem caraEqStatePrice_mem_openProbSimplex [Nonempty Ω] {P : ι → Ω → ℝ}
    (hP : ∀ i ω, 0 < P i ω) (τ : ι → ℝ) :
    caraEqStatePrice P τ ∈ openProbSimplex Ω := by
  have hZ := sum_geomPool_pos hP τ
  have hpos (ω : Ω) : 0 < caraEqStatePrice P τ ω := div_pos (geomPool_pos hP τ ω) hZ
  refine ⟨isMixedStrategy_iff.2 ⟨fun ω => (hpos ω).le, ?_⟩, hpos⟩
  simp only [caraEqStatePrice, ← sum_div]
  exact div_self hZ.ne'

/-- Every trader's CARA equilibrium allocation satisfies exact budget balance under `π`. -/
theorem caraEqAllocation_budget [Nonempty Ω] {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω)
    (τ w₀ : ι → ℝ) (i : ι) :
    ∑ ω, caraEqStatePrice P τ ω * caraEqAllocation P τ w₀ i ω = w₀ i := by
  have hsum1 : ∑ ω, caraEqStatePrice P τ ω = 1 :=
    (caraEqStatePrice_mem_openProbSimplex hP τ).1.sum_eq_one
  simp only [caraEqAllocation, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    hsum1, one_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
  sum_ring

private theorem log_caraEqStatePrice {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω)
    (τ : ι → ℝ) (ω : Ω) :
    Real.log (caraEqStatePrice P τ ω) =
      (∑ j, (τ j / ∑ k, τ k) * Real.log (P j ω)) -
        Real.log (∑ ω', ∏ j, (P j ω') ^ (τ j / ∑ k, τ k)) := by
  have : Nonempty Ω := ⟨ω⟩
  rw [caraEqStatePrice, Real.log_div (geomPool_pos hP τ ω).ne' (sum_geomPool_pos hP τ).ne',
    Real.log_prod fun j _ => (Real.rpow_pos_of_pos (hP j ω) _).ne']
  congr 1
  exact sum_congr rfl fun j _ => Real.log_rpow (hP j ω) _

/-- **Market clearing for CARA equilibrium allocations**: aggregate wealth across all traders
equals aggregate initial wealth in every state `ω`. -/
theorem caraEqAllocation_clearing [Nonempty Ω] [Nonempty ι] {P : ι → Ω → ℝ}
    (hP : ∀ i ω, 0 < P i ω) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (w₀ : ι → ℝ) (ω : Ω) :
    ∑ i, caraEqAllocation P τ w₀ i ω = ∑ i, w₀ i := by
  have hT : 0 < ∑ j, τ j := sum_pos (fun j _ => hτ j) univ_nonempty
  have hsum_log (ω' : Ω) :
      ∑ i, τ i * Real.log (P i ω' / caraEqStatePrice P τ ω') =
        (∑ j, τ j) * Real.log (∑ ω'', ∏ j, (P j ω'') ^ (τ j / ∑ k, τ k)) := by
    have hπpos := (caraEqStatePrice_mem_openProbSimplex hP τ).2 ω'
    have hrew (i : ι) : τ i * Real.log (P i ω' / caraEqStatePrice P τ ω') =
        τ i * Real.log (P i ω') - τ i * Real.log (caraEqStatePrice P τ ω') := by
      rw [Real.log_div (hP i ω').ne' hπpos.ne']
      ring
    simp only [hrew, sum_sub_distrib, ← sum_mul, log_caraEqStatePrice hP τ, mul_sub]
    have hcancel : (∑ i, τ i) * ∑ j, (τ j / ∑ k, τ k) * Real.log (P j ω') =
        ∑ j, τ j * Real.log (P j ω') := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by field_simp [hT.ne']
    linarith
  have hsum1 : ∑ ω', caraEqStatePrice P τ ω' = 1 :=
    (caraEqStatePrice_mem_openProbSimplex hP τ).1.sum_eq_one
  simp only [caraEqAllocation, sum_sub_distrib, sum_add_distrib, hsum_log]
  have hswap : ∑ i, τ i * ∑ ω', caraEqStatePrice P τ ω' *
      Real.log (P i ω' / caraEqStatePrice P τ ω') =
      ∑ ω', caraEqStatePrice P τ ω' *
        ∑ i, τ i * Real.log (P i ω' / caraEqStatePrice P τ ω') := by sum_ring
  rw [hswap]
  simp only [hsum_log, ← sum_mul, hsum1, one_mul]
  ring

/-- **Strict individual optimality of CARA equilibrium allocations**: at state prices `π`, every
budget-feasible wealth profile `w` yields expected CARA utility at most that of
`caraEqAllocation`, with strict inequality whenever `w ≠ caraEqAllocation P τ w₀ i`. -/
theorem caraEqAllocation_optimal [Nonempty Ω] {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (w₀ : ι → ℝ) (i : ι) {w : Ω → ℝ}
    (hbud : ∑ ω, caraEqStatePrice P τ ω * w ω ≤ w₀ i) :
    caraExpectedUtility (P i) (τ i) w ≤
      caraExpectedUtility (P i) (τ i) (caraEqAllocation P τ w₀ i) ∧
      (w ≠ caraEqAllocation P τ w₀ i →
        caraExpectedUtility (P i) (τ i) w <
          caraExpectedUtility (P i) (τ i) (caraEqAllocation P τ w₀ i)) := by
  have hπ := caraEqStatePrice_mem_openProbSimplex hP τ
  set π := caraEqStatePrice P τ
  set wstar := caraEqAllocation P τ w₀ i
  set c : ℝ := w₀ i - τ i * ∑ ω', π ω' * Real.log (P i ω' / π ω')
  have hfactor (ω : Ω) : P i ω * Real.exp (-wstar ω / τ i) = π ω * Real.exp (-c / τ i) := by
    have hlog : -wstar ω / τ i = -c / τ i - Real.log (P i ω / π ω) := by
      simp only [wstar, caraEqAllocation, c]
      field_simp [(hτ i).ne']
      ring
    rw [hlog, Real.exp_sub, Real.exp_log (div_pos (hP i ω) (hπ.2 ω))]
    field_simp [(hP i ω).ne', (hπ.2 ω).ne']
  have hdiff_term (ω : Ω) :
      P i ω * caraUtility (τ i) (w ω) - P i ω * caraUtility (τ i) (wstar ω) =
        Real.exp (-c / τ i) * π ω * (1 - Real.exp (-(w ω - wstar ω) / τ i)) := by
    simp only [caraUtility_apply]
    have hexp : Real.exp (-w ω / τ i) =
        Real.exp (-wstar ω / τ i) * Real.exp (-(w ω - wstar ω) / τ i) := by real_log
    rw [hexp]
    have hf := hfactor ω
    calc P i ω * -(Real.exp (-wstar ω / τ i) * Real.exp (-(w ω - wstar ω) / τ i)) -
          P i ω * -Real.exp (-wstar ω / τ i)
        = (P i ω * Real.exp (-wstar ω / τ i)) * (1 - Real.exp (-(w ω - wstar ω) / τ i)) := by ring
      _ = (π ω * Real.exp (-c / τ i)) * (1 - Real.exp (-(w ω - wstar ω) / τ i)) := by rw [hf]
      _ = Real.exp (-c / τ i) * π ω * (1 - Real.exp (-(w ω - wstar ω) / τ i)) := by ring
  have hterm_le (ω : Ω) :
      P i ω * caraUtility (τ i) (w ω) - P i ω * caraUtility (τ i) (wstar ω) ≤
        Real.exp (-c / τ i) * π ω * ((w ω - wstar ω) / τ i) := by
    rw [hdiff_term ω]
    have h1 := Real.add_one_le_exp (-(w ω - wstar ω) / τ i)
    have hpos : 0 ≤ Real.exp (-c / τ i) * π ω := mul_nonneg (Real.exp_pos _).le (hπ.2 ω).le
    have hineq : 1 - Real.exp (-(w ω - wstar ω) / τ i) ≤ (w ω - wstar ω) / τ i := by
      have : -(w ω - wstar ω) / τ i = -((w ω - wstar ω) / τ i) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left hineq hpos
  have hrhs_le : ∑ ω, Real.exp (-c / τ i) * π ω * ((w ω - wstar ω) / τ i) ≤ 0 := by
    have hrew : ∑ ω, Real.exp (-c / τ i) * π ω * ((w ω - wstar ω) / τ i) =
        (Real.exp (-c / τ i) / τ i) * (∑ ω, π ω * w ω - ∑ ω, π ω * wstar ω) := by sum_ring
    rw [hrew, caraEqAllocation_budget hP τ w₀ i]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (hτ i).le)
      (sub_nonpos.mpr hbud)
  refine ⟨?_, fun hne => ?_⟩
  · have hsum_le := sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hterm_le ω
    simp only [caraExpectedUtility_apply, sum_sub_distrib] at hsum_le ⊢
    linarith
  · obtain ⟨ω₀, hω₀⟩ := Function.ne_iff.mp hne
    have hstrict :
        P i ω₀ * caraUtility (τ i) (w ω₀) - P i ω₀ * caraUtility (τ i) (wstar ω₀) <
          Real.exp (-c / τ i) * π ω₀ * ((w ω₀ - wstar ω₀) / τ i) := by
      rw [hdiff_term ω₀]
      have hz : -(w ω₀ - wstar ω₀) / τ i ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hω₀)) (hτ i).ne'
      have h1 := Real.add_one_lt_exp hz
      have hpos : 0 < Real.exp (-c / τ i) * π ω₀ := mul_pos (Real.exp_pos _) (hπ.2 ω₀)
      have hineq : 1 - Real.exp (-(w ω₀ - wstar ω₀) / τ i) < (w ω₀ - wstar ω₀) / τ i := by
        have : -(w ω₀ - wstar ω₀) / τ i = -((w ω₀ - wstar ω₀) / τ i) := by ring
        linarith
      exact mul_lt_mul_of_pos_left hineq hpos
    have hsum_lt := sum_lt_sum (fun ω _ => hterm_le ω) ⟨ω₀, mem_univ ω₀, hstrict⟩
    simp only [caraExpectedUtility_apply, sum_sub_distrib] at hsum_lt ⊢
    linarith

/-- **First Welfare Theorem for CARA prediction markets**: the complete-market CARA Arrow–Debreu
equilibrium allocation is Pareto optimal [PennockSami2007, §26.3.2, p. 662]. -/
theorem caraEqAllocation_paretoOptimal [Nonempty Ω] [Nonempty ι] {P : ι → Ω → ℝ}
    (hP : ∀ i ω, 0 < P i ω) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (w₀ : ι → ℝ) :
    IsCARAParetoOptimal P τ w₀ (caraEqAllocation P τ w₀) := by
  refine ⟨caraEqAllocation_clearing hP hτ w₀, fun w' hfeas hge => ?_⟩
  have hsum1 : ∑ ω, caraEqStatePrice P τ ω = 1 :=
    (caraEqStatePrice_mem_openProbSimplex hP τ).1.sum_eq_one
  have hbud_ge (i : ι) : w₀ i ≤ ∑ ω, caraEqStatePrice P τ ω * w' i ω := by
    by_contra hlt
    push Not at hlt
    have hopt := caraEqAllocation_optimal hP hτ w₀ i hlt.le
    have heq_w : w' i = caraEqAllocation P τ w₀ i := by
      by_contra hne
      exact absurd (hge i) (not_le.mpr (hopt.2 hne))
    have := caraEqAllocation_budget hP τ w₀ i
    rw [heq_w] at hlt
    linarith
  have hbud_sum : ∑ i, ∑ ω, caraEqStatePrice P τ ω * w' i ω = ∑ i, w₀ i := by
    rw [sum_comm]
    have hinner (ω : Ω) : ∑ i, caraEqStatePrice P τ ω * w' i ω =
        caraEqStatePrice P τ ω * ∑ i, w₀ i := by
      rw [← mul_sum, hfeas ω]
    simp only [hinner, ← sum_mul, hsum1, one_mul]
  have hbud_eq (i : ι) : ∑ ω, caraEqStatePrice P τ ω * w' i ω = w₀ i := by
    have hdiff : ∑ j, ((∑ ω, caraEqStatePrice P τ ω * w' j ω) - w₀ j) = 0 := by
      rw [sum_sub_distrib, hbud_sum, sub_self]
    exact sub_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hbud_ge j)).mp hdiff i (mem_univ i))
  intro i
  exact le_antisymm (caraEqAllocation_optimal hP hτ w₀ i (hbud_eq i).le).1 (hge i)

/-! ### Self-Financing Compact-Market CARA Equilibrium and Operational Completeness -/

/-- A **self-financing CARA securities-market equilibrium** for traders with beliefs `P`, risk
tolerances `τ`, initial cash endowments `w₀`, and securities `S` having net (price-subtracted)
payoffs `netPayoff : S → Ω → ℝ`: a portfolio profile `θ : ι → S → ℝ` that clears every traded
security (`∀ s, ∑ i, θ i s = 0`) and maximizes every trader's expected CARA utility over all
self-financing portfolios `w₀ i + ∑ s, θ' s * netPayoff s ω` (with no unpriced free cash). -/
structure IsCARAMarketEquilibrium {Ω ι S : Type*} [Fintype Ω] [Fintype ι] [Fintype S]
    (P : ι → Ω → ℝ) (τ w₀ : ι → ℝ) (netPayoff : S → Ω → ℝ) (θ : ι → S → ℝ) : Prop where
  /-- Security-by-security market clearing: aggregate net trade in every security is zero. -/
  clearing : ∀ s, ∑ i, θ i s = 0
  /-- Individual optimality over all self-financing portfolios in the traded securities. -/
  optimal : ∀ (i : ι) (θ' : S → ℝ),
    caraExpectedUtility (P i) (τ i) (fun ω => w₀ i + ∑ s, θ' s * netPayoff s ω) ≤
      caraExpectedUtility (P i) (τ i) (fun ω => w₀ i + ∑ s, θ i s * netPayoff s ω)

/-- **First-order optimality condition (Euler equation)** for a CARA securities-market equilibrium:
each trader's marginal utility vector `ω ↦ P i ω * exp (-w i ω / τ i)` is orthogonal to every
traded security's net payoff `netPayoff s`. -/
theorem IsCARAMarketEquilibrium.sum_marginal_mul_eq_zero {S : Type*} [Fintype S]
    {P : ι → Ω → ℝ} {τ w₀ : ι → ℝ} {netPayoff : S → Ω → ℝ} {θ : ι → S → ℝ}
    (heq : IsCARAMarketEquilibrium P τ w₀ netPayoff θ) (i : ι) (hτ : τ i ≠ 0) (s : S) :
    ∑ ω, P i ω * Real.exp (-(w₀ i + ∑ s', θ i s' * netPayoff s' ω) / τ i) * netPayoff s ω = 0 := by
  classical
  let w : Ω → ℝ := fun ω => w₀ i + ∑ s', θ i s' * netPayoff s' ω
  let φ : ℝ → ℝ := fun t => ∑ ω, P i ω * (-Real.exp (-(w ω + t * netPayoff s ω) / τ i))
  have hmax : IsLocalMax φ 0 := Filter.Eventually.of_forall fun t => by
    let θ' : S → ℝ := fun s' => θ i s' + if s' = s then t else 0
    have hw' (ω : Ω) : w₀ i + ∑ s', θ' s' * netPayoff s' ω = w ω + t * netPayoff s ω := by
      simp only [w, θ', add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        ↓reduceIte]
      ring
    simpa only [φ, w, hw', caraExpectedUtility_apply, caraUtility_apply, zero_mul, add_zero] using
      heq.optimal i θ'
  have hderiv : HasDerivAt φ
      ((∑ ω, P i ω * Real.exp (-w ω / τ i) * netPayoff s ω) / τ i) 0 := by
    have hterm (ω : Ω) : HasDerivAt
        (fun t : ℝ => P i ω * (-Real.exp (-(w ω + t * netPayoff s ω) / τ i)))
        (P i ω * Real.exp (-w ω / τ i) * netPayoff s ω / τ i) 0 := by
      have hd := ((((((hasDerivAt_id' (0 : ℝ)).mul_const (netPayoff s ω)).const_add
        (w ω)).fun_neg.div_const (τ i)).exp).fun_neg).const_mul (P i ω)
      convert hd using 1
      simp only [zero_mul, add_zero, one_mul]
      ring
    simpa only [sum_div] using HasDerivAt.fun_sum (u := Finset.univ) fun ω _ => hterm ω
  exact (div_eq_zero_iff.mp (hmax.hasDerivAt_eq_zero hderiv)).resolve_right hτ

private theorem eq_of_sum_sub_mul_log_eq_zero {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (h : ∑ ω, (p ω - q ω) * (Real.log (p ω) - Real.log (q ω)) = 0) : p = q := by
  have hnn (ω : Ω) : 0 ≤ (p ω - q ω) * (Real.log (p ω) - Real.log (q ω)) := by
    rcases le_total (p ω) (q ω) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.log_le_log (hp ω) hle))
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.log_le_log (hq ω) hle))
  funext ω
  have hω := (sum_eq_zero_iff_of_nonneg fun ω' _ => hnn ω').mp h ω (mem_univ ω)
  rcases mul_eq_zero.mp hω with h1 | h2
  · exact sub_eq_zero.mp h1
  · exact Real.log_injOn_pos (hp ω) (hq ω) (sub_eq_zero.mp h2)

private theorem log_marginal_eq {p w τ Z : ℝ} (hp : 0 < p) (hZ : 0 < Z) :
    Real.log (p * Real.exp (-w / τ) / Z) = Real.log p - w / τ - Real.log Z := by
  rw [Real.log_div (mul_pos hp (Real.exp_pos _)).ne' hZ.ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div]
  ring

private theorem eq_caraEqStatePrice_of_marginal_eq [Nonempty ι] {P : ι → Ω → ℝ}
    (hP : ∀ i ω, 0 < P i ω) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {w₀ : ι → ℝ} {w : ι → Ω → ℝ}
    (hclear : ∀ ω, ∑ i, w i ω = ∑ i, w₀ i) {μ : Ω → ℝ} (hμ_pos : ∀ ω, 0 < μ ω)
    (hμ_sum1 : ∑ ω, μ ω = 1) {Z : ι → ℝ} (hZ_pos : ∀ i, 0 < Z i)
    (hμ_eq : ∀ i ω, μ ω = P i ω * Real.exp (-w i ω / τ i) / Z i) :
    μ = caraEqStatePrice P τ := by
  have : Nonempty Ω := not_isEmpty_iff.mp fun _ => by simp at hμ_sum1
  have hT : 0 < ∑ j, τ j := sum_pos (fun j _ => hτ j) univ_nonempty
  have hπ := caraEqStatePrice_mem_openProbSimplex hP τ
  let C : ℝ := Real.log (∑ ω', ∏ j, (P j ω') ^ (τ j / ∑ k, τ k)) -
    (∑ i, w₀ i + ∑ i, τ i * Real.log (Z i)) / ∑ j, τ j
  have hratio (ω : Ω) : μ ω = Real.exp C * caraEqStatePrice P τ ω := by
    have hsum : (∑ j, τ j) * (Real.log (μ ω) - Real.log (caraEqStatePrice P τ ω) - C) = 0 := by
      rw [mul_sub, mul_sub, sum_mul, Finset.sum_congr rfl fun i _ =>
          show τ i * Real.log (μ ω) = τ i * Real.log (P i ω) - w i ω - τ i * Real.log (Z i) by
            rw [hμ_eq i ω, log_marginal_eq (hP i ω) (hZ_pos i), mul_sub, mul_sub,
              mul_div_cancel₀ _ (hτ i).ne'],
        sum_sub_distrib, sum_sub_distrib, hclear ω, log_caraEqStatePrice hP τ ω,
        show ∑ j, (τ j / ∑ k, τ k) * Real.log (P j ω) =
          (∑ j, τ j * Real.log (P j ω)) / ∑ k, τ k by sum_ring]
      simp only [C]
      field_simp [hT.ne']
      linarith
    rw [← Real.exp_log (hμ_pos ω), show Real.log (μ ω) = C + Real.log (caraEqStatePrice P τ ω) by
      linarith [(mul_eq_zero.mp hsum).resolve_left hT.ne'], Real.exp_add, Real.exp_log (hπ.2 ω)]
  exact funext fun ω => by
    rw [hratio ω, show Real.exp C = 1 by
      simpa only [hratio, ← mul_sum, hπ.1.sum_eq_one, mul_one] using hμ_sum1, one_mul]

/-- **State-price equalization in operationally complete CARA markets**: if every trader's
log-belief lies in the affine payoff span of `netPayoff`, then in any `IsCARAMarketEquilibrium`
every trader's normalized marginal-utility state-price distribution equals `caraEqStatePrice P τ`.
-/
theorem IsCARAMarketEquilibrium.marginal_eq_caraEqStatePrice {S : Type*} [Fintype S]
    {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {w₀ : ι → ℝ} {netPayoff : S → Ω → ℝ} {θ : ι → S → ℝ}
    (hlog : ∀ i, (fun ω => Real.log (P i ω)) ∈
      Submodule.span ℝ (insert (fun _ : Ω => (1 : ℝ)) (Set.range netPayoff)))
    (heq : IsCARAMarketEquilibrium P τ w₀ netPayoff θ) (i : ι) (ω : Ω) :
    (P i ω * Real.exp (-(w₀ i + ∑ s, θ i s * netPayoff s ω) / τ i)) /
      (∑ ω', P i ω' * Real.exp (-(w₀ i + ∑ s, θ i s * netPayoff s ω') / τ i)) =
      caraEqStatePrice P τ ω := by
  have : Nonempty Ω := ⟨ω⟩
  have : Nonempty ι := ⟨i⟩
  let w (j : ι) (ω' : Ω) : ℝ := w₀ j + ∑ s, θ j s * netPayoff s ω'
  let Z (j : ι) : ℝ := ∑ ω', P j ω' * Real.exp (-w j ω' / τ j)
  let μ (j : ι) (ω' : Ω) : ℝ := P j ω' * Real.exp (-w j ω' / τ j) / Z j
  have hZ_pos j : 0 < Z j := sum_pos (fun ω' _ => mul_pos (hP j ω') (Real.exp_pos _)) univ_nonempty
  have hμ_pos j ω' : 0 < μ j ω' := div_pos (mul_pos (hP j ω') (Real.exp_pos _)) (hZ_pos j)
  have hμ_sum1 j : ∑ ω', μ j ω' = 1 := (sum_div _ _ _).symm.trans (div_self (hZ_pos j).ne')
  have hμ_orth j s : ∑ ω', μ j ω' * netPayoff s ω' = 0 := by
    simp only [μ, w, div_mul_eq_mul_div, ← sum_div, heq.sum_marginal_mul_eq_zero j (hτ j).ne' s,
      zero_div]
  have hlog_μ (j : ι) : (fun ω' => Real.log (μ j ω')) ∈
      Submodule.span ℝ (insert (fun _ : Ω => (1 : ℝ)) (Set.range netPayoff)) := by
    rw [show (fun ω' => Real.log (μ j ω')) = (fun ω' => Real.log (P j ω')) -
        ((w₀ j / τ j + Real.log (Z j)) • (fun _ : Ω => (1 : ℝ))) -
        ∑ s, (θ j s / τ j) • netPayoff s from funext fun ω' => by
      simp only [μ, w, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_one,
        log_marginal_eq (hP j ω') (hZ_pos j)]
      sum_ring]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (hlog j)
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_self _ _))))
      (Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩)))
  have hμ_eq (j₁ j₂ : ι) : μ j₁ = μ j₂ :=
    eq_of_sum_sub_mul_log_eq_zero (hμ_pos j₁) (hμ_pos j₂)
      (Submodule.span_induction (motive := fun v _ => ∑ ω', (μ j₁ ω' - μ j₂ ω') * v ω' = 0)
        (fun v hv => by rcases hv with rfl | ⟨s, rfl⟩
                        · simp only [mul_one, sum_sub_distrib, hμ_sum1, sub_self]
                        · simp only [sub_mul, sum_sub_distrib, hμ_orth, sub_self])
        (by simp)
        (fun _ _ _ _ h1 h2 => by simp [Pi.add_apply, mul_add, sum_add_distrib, h1, h2])
        (fun r x _ h1 => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← mul_sum, h1, mul_zero])
        (Submodule.sub_mem _ (hlog_μ j₁) (hlog_μ j₂)))
  exact congrFun (eq_caraEqStatePrice_of_marginal_eq hP hτ (w₀ := w₀) (fun ω' => by
      rw [show ∑ j, w j ω' = (∑ j, w₀ j) + ∑ s, (∑ j, θ j s) * netPayoff s ω' by sum_ring [w]]
      simp [heq.clearing])
    (hμ_pos i) (hμ_sum1 i) hZ_pos fun j ω' => congrFun (hμ_eq i j) ω') ω

/-- **Uniqueness and First Welfare Theorem for operationally complete CARA securities markets**:
if every trader's log-belief lies in the affine payoff span of `netPayoff`, then every
self-financing CARA market equilibrium `θ` uniquely replicates the complete-market Arrow-Debreu
allocation `caraEqAllocation P τ w₀`, prices every security at zero expected net payoff under
`caraEqStatePrice P τ`, and is Pareto optimal (`IsCARAParetoOptimal`). -/
theorem IsCARAMarketEquilibrium.eq_caraEqAllocation [Nonempty ι] {S : Type*} [Fintype S]
    {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {w₀ : ι → ℝ} {netPayoff : S → Ω → ℝ} {θ : ι → S → ℝ}
    (hlog : ∀ i, (fun ω => Real.log (P i ω)) ∈
      Submodule.span ℝ (insert (fun _ : Ω => (1 : ℝ)) (Set.range netPayoff)))
    (heq : IsCARAMarketEquilibrium P τ w₀ netPayoff θ) :
    (∀ i, (fun ω => w₀ i + ∑ s, θ i s * netPayoff s ω) = caraEqAllocation P τ w₀ i) ∧
      (∀ s, ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω = 0) ∧
      IsCARAParetoOptimal P τ w₀ (fun i ω => w₀ i + ∑ s, θ i s * netPayoff s ω) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨fun i => funext isEmptyElim, fun s => by simp,
      fun ω => isEmptyElim ω, fun w' _ _ i => by simp [caraExpectedUtility]⟩
  let w (i : ι) (ω : Ω) : ℝ := w₀ i + ∑ s, θ i s * netPayoff s ω
  let Z (i : ι) : ℝ := ∑ ω, P i ω * Real.exp (-w i ω / τ i)
  have hZ_pos (i : ι) : 0 < Z i :=
    sum_pos (fun ω _ => mul_pos (hP i ω) (Real.exp_pos _)) univ_nonempty
  have hπ := caraEqStatePrice_mem_openProbSimplex hP τ
  have hpi_eq (i : ι) (ω : Ω) :
      P i ω * Real.exp (-w i ω / τ i) / Z i = caraEqStatePrice P τ ω :=
    heq.marginal_eq_caraEqStatePrice hP hτ hlog i ω
  have hpi_orth (s : S) : ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω = 0 := by
    let i₀ : ι := Classical.arbitrary ι
    have hrew : ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω =
        (∑ ω, P i₀ ω * Real.exp (-w i₀ ω / τ i₀) * netPayoff s ω) / Z i₀ := by
      rw [sum_div]
      refine sum_congr rfl fun ω _ => ?_
      rw [← hpi_eq i₀ ω, div_mul_eq_mul_div]
    rw [hrew, heq.sum_marginal_mul_eq_zero i₀ (hτ i₀).ne' s, zero_div]
  have hw_eq (i : ι) : w i = caraEqAllocation P τ w₀ i := by
    have hw_log (ω : Ω) :
        w i ω = τ i * Real.log (P i ω / caraEqStatePrice P τ ω) - τ i * Real.log (Z i) := by
      have hlog_eq : Real.log (P i ω / caraEqStatePrice P τ ω) = w i ω / τ i + Real.log (Z i) := by
        rw [Real.log_div (hP i ω).ne' (hπ.2 ω).ne', ← hpi_eq i ω,
          log_marginal_eq (hP i ω) (hZ_pos i)]
        ring
      rw [hlog_eq]
      field_simp [(hτ i).ne']
      ring
    have hbud : ∑ ω, caraEqStatePrice P τ ω * w i ω = w₀ i := by
      have hrew : ∑ ω, caraEqStatePrice P τ ω * w i ω =
          (∑ ω, caraEqStatePrice P τ ω) * w₀ i +
            ∑ s, θ i s * ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω := by sum_ring [w]
      have hzero : ∑ s, θ i s * ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω = 0 :=
        sum_eq_zero fun s _ => by rw [hpi_orth s, mul_zero]
      rw [hrew, hπ.1.sum_eq_one, one_mul, hzero, add_zero]
    have hZeq : τ i * Real.log (Z i) =
        τ i * ∑ ω', caraEqStatePrice P τ ω' * Real.log (P i ω' / caraEqStatePrice P τ ω') -
          w₀ i := by
      have h1 : ∑ ω', caraEqStatePrice P τ ω' * w i ω' =
          τ i * ∑ ω', caraEqStatePrice P τ ω' * Real.log (P i ω' / caraEqStatePrice P τ ω') -
            (∑ ω', caraEqStatePrice P τ ω') * (τ i * Real.log (Z i)) := by
        simp only [hw_log]
        sum_ring
      rw [hbud, hπ.1.sum_eq_one, one_mul] at h1
      linarith
    funext ω
    rw [hw_log ω, hZeq, caraEqAllocation_apply]
    ring
  refine ⟨hw_eq, hpi_orth, ?_⟩
  rw [show (fun i ω => w₀ i + ∑ s, θ i s * netPayoff s ω) = caraEqAllocation P τ w₀ from
    funext hw_eq]
  exact caraEqAllocation_paretoOptimal hP hτ w₀

private theorem caraExpectedUtility_le_of_sum_mul_eq_zero {S : Type*} [Fintype S]
    {P : ι → Ω → ℝ} (hP : ∀ i ω, 0 < P i ω) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (w₀ : ι → ℝ)
    {netPayoff : S → Ω → ℝ} (horth : ∀ s, ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω = 0)
    (i : ι) (θ' : S → ℝ) :
    caraExpectedUtility (P i) (τ i) (fun ω => w₀ i + ∑ s, θ' s * netPayoff s ω) ≤
      caraExpectedUtility (P i) (τ i) (caraEqAllocation P τ w₀ i) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [caraExpectedUtility]
  have hbud : ∑ ω, caraEqStatePrice P τ ω * (w₀ i + ∑ s, θ' s * netPayoff s ω) = w₀ i := by
    have hrew : ∑ ω, caraEqStatePrice P τ ω * (w₀ i + ∑ s, θ' s * netPayoff s ω) =
        (∑ ω, caraEqStatePrice P τ ω) * w₀ i +
          ∑ s, θ' s * ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω := by sum_ring
    have hzero : ∑ s, θ' s * ∑ ω, caraEqStatePrice P τ ω * netPayoff s ω = 0 :=
      sum_eq_zero fun s _ => by rw [horth s, mul_zero]
    rw [hrew, (caraEqStatePrice_mem_openProbSimplex hP τ).1.sum_eq_one, one_mul, hzero, add_zero]
  exact (caraEqAllocation_optimal hP hτ w₀ i hbud.le).1

/-! ### Operational Completeness of BN-Structured Markets (§26.3.2, p. 662) -/

private theorem familyLocal_eq_sum_bnFamilyIndicator {m : ℕ} (G : BayesNetDAG m) (k : Fin m)
    (f : ParentConfig G k → Bool → ℝ) (ω : BNState m) :
    f (restrictParents G k ω) (ω k) =
      ∑ d : ParentConfig G k, ∑ b : Bool, f d b * bnFamilyIndicator G ⟨k, d, b⟩ ω := by
  rw [Finset.sum_eq_single (restrictParents G k ω)]
  · rw [Finset.sum_eq_single (ω k)]
    · simp [bnFamilyIndicator_apply]
    · intro b _ hne
      simp [bnFamilyIndicator_apply, hne.symm]
    · intro hnot
      exact absurd (mem_univ _) hnot
  · intro d _ hne
    exact sum_eq_zero fun b _ => by simp [bnFamilyIndicator_apply, hne.symm]
  · intro hnot
    exact absurd (mem_univ _) hnot

/-- Any function `ω ↦ f (restrictParents G k ω, ω k)` depending only on node `k` and its parents
lies in `bnFamilySpan G`. -/
private theorem familyLocal_mem_bnFamilySpan {m : ℕ} (G : BayesNetDAG m) (k : Fin m)
    (f : ParentConfig G k → Bool → ℝ) :
    (fun ω : BNState m => f (restrictParents G k ω) (ω k)) ∈ bnFamilySpan G := by
  have hrep : (fun ω : BNState m => f (restrictParents G k ω) (ω k)) =
      ∑ d : ParentConfig G k, ∑ b : Bool, f d b • bnFamilyIndicator G ⟨k, d, b⟩ := by
    funext ω
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      familyLocal_eq_sum_bnFamilyIndicator G k f ω
  rw [hrep]
  refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨k, d, b⟩, rfl⟩))

/-- The log-probability of any strictly positive BN-factorized distribution lies in
`bnFamilySpan G`. -/
theorem log_jointProb_mem_bnFamilySpan {m : ℕ} {G : BayesNetDAG m} {cpt : BNCPT G}
    (hpos : cpt.IsPos) :
    (fun ω : BNState m => Real.log (cpt.jointProb ω)) ∈ bnFamilySpan G := by
  have hlog : (fun ω : BNState m => Real.log (cpt.jointProb ω)) =
      ∑ k : Fin m, fun ω : BNState m => Real.log (cpt.factorProb k ω) := by
    funext ω
    rw [Finset.sum_apply, BNCPT.jointProb,
      Real.log_prod fun k _ => (BNCPT.factorProb_pos hpos k ω).ne']
  rw [hlog]
  refine Submodule.sum_mem _ fun k _ => ?_
  exact familyLocal_mem_bnFamilySpan G k fun d b =>
    Real.log (if b then cpt.prob k d else 1 - cpt.prob k d)

private theorem span_bnFamilyNetPayoff_eq {m : ℕ} (G : BayesNetDAG m)
    (q : BNFamilySecurity G → ℝ) :
    Submodule.span ℝ (insert (fun _ : BNState m => (1 : ℝ)) (Set.range (bnFamilyNetPayoff G q))) =
      bnFamilySpan G := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv => ?_) (Submodule.span_le.mpr fun v hv => ?_)
  · rcases hv with rfl | ⟨s, rfl⟩
    · exact Submodule.subset_span (Set.mem_insert_self _ _)
    · rw [show bnFamilyNetPayoff G q s = bnFamilyIndicator G s - q s • (fun _ => (1 : ℝ)) from
        funext fun ω => by simp [bnFamilyNetPayoff_apply]]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_self _ _)))
  · rcases hv with rfl | ⟨s, rfl⟩
    · exact Submodule.subset_span (Set.mem_insert_self _ _)
    · rw [show bnFamilyIndicator G s = bnFamilyNetPayoff G q s + q s • (fun _ => (1 : ℝ)) from
        funext fun ω => by simp [bnFamilyNetPayoff_apply]]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_self _ _)))

private theorem cara_bnFamily_equilibrium_exists {m : ℕ} {G : BayesNetDAG m}
    {cpts : ι → BNCPT G} (hpos : ∀ i, (cpts i).IsPos) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    (w₀ : ι → ℝ) :
    let P : ι → BNState m → ℝ := fun i => (cpts i).jointProb
    let qStar : BNFamilySecurity G → ℝ := bnFamilyEqPrice G (caraEqStatePrice P τ)
    ∃ θ : ι → BNFamilySecurity G → ℝ,
      IsCARAMarketEquilibrium P τ w₀ (bnFamilyNetPayoff G qStar) θ ∧
      (∀ i ω, w₀ i + ∑ s, θ i s * bnFamilyNetPayoff G qStar s ω =
        caraEqAllocation P τ w₀ i ω) := by
  intro P qStar
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨isEmptyElim, ⟨fun _ => by simp, fun i => isEmptyElim i⟩, fun i => isEmptyElim i⟩
  have hP : ∀ i ω, 0 < P i ω := fun i ω => BNCPT.jointProb_pos (hpos i) ω
  have hπ := caraEqStatePrice_mem_openProbSimplex hP τ
  have hT : 0 < ∑ r, τ r := sum_pos (fun j _ => hτ j) univ_nonempty
  let cptVal (i : ι) : BNFamilySecurity G → ℝ
    | ⟨k, d, b⟩ => if b then (cpts i).prob k d else 1 - (cpts i).prob k d
  let θ (i : ι) (s : BNFamilySecurity G) : ℝ :=
    τ i * (Real.log (cptVal i s) - ∑ j, (τ j / ∑ r, τ r) * Real.log (cptVal j s))
  have hlog_exp (i : ι) (ω : BNState m) :
      Real.log (P i ω) = ∑ s, Real.log (cptVal i s) * bnFamilyIndicator G s ω := by
    rw [show P i ω = ∏ k : Fin m, (cpts i).factorProb k ω from rfl,
      Real.log_prod fun k _ => (BNCPT.factorProb_pos (hpos i) k ω).ne', Fintype.sum_sigma]
    exact sum_congr rfl fun k _ => by
      simpa only [Fintype.sum_prod_type, BNCPT.factorProb, cptVal] using
        familyLocal_eq_sum_bnFamilyIndicator G k (fun d b => Real.log (cptVal i ⟨k, d, b⟩)) ω
  have hclear (s : BNFamilySecurity G) : ∑ i, θ i s = 0 := by
    simp only [θ, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_sum, show ∑ j, (∑ i, τ i) * ((τ j / ∑ r, τ r) * Real.log (cptVal j s)) =
      ∑ j, τ j * Real.log (cptVal j s) from sum_congr rfl fun j _ => by field_simp [hT.ne'],
      sub_self]
  have hrep (i : ι) (ω : BNState m) :
      w₀ i + ∑ s, θ i s * bnFamilyNetPayoff G qStar s ω = caraEqAllocation P τ w₀ i ω := by
    let g (ω' : BNState m) : ℝ := ∑ s, θ i s * bnFamilyIndicator G s ω'
    have hlog_diff (ω' : BNState m) :
        τ i * Real.log (P i ω' / caraEqStatePrice P τ ω') =
          τ i * Real.log (∑ ω'', ∏ j, (P j ω'') ^ (τ j / ∑ r, τ r)) + g ω' := by
      rw [Real.log_div (hP i ω').ne' (hπ.2 ω').ne', log_caraEqStatePrice hP τ ω']
      have hg : g ω' = τ i * Real.log (P i ω') -
          τ i * ∑ j, (τ j / ∑ r, τ r) * Real.log (P j ω') := by
        simp only [g, θ, hlog_exp]
        sum_ring
      linarith
    have hsum_log : τ i * ∑ ω', caraEqStatePrice P τ ω' *
        Real.log (P i ω' / caraEqStatePrice P τ ω') =
        τ i * Real.log (∑ ω'', ∏ j, (P j ω'') ^ (τ j / ∑ r, τ r)) + ∑ s, θ i s * qStar s := by
      rw [show τ i * ∑ ω', caraEqStatePrice P τ ω' * Real.log (P i ω' / caraEqStatePrice P τ ω') =
        ∑ ω', caraEqStatePrice P τ ω' * (τ i * Real.log (P i ω' / caraEqStatePrice P τ ω')) by
          sum_ring]
      have hsum_g : ∑ ω', caraEqStatePrice P τ ω' * g ω' = ∑ s, θ i s * qStar s := by
        simp only [g, qStar, bnFamilyEqPrice_apply]
        sum_ring
      simp only [hlog_diff, mul_add, sum_add_distrib, ← sum_mul, hπ.1.sum_eq_one, one_mul, hsum_g]
    have hnet : ∑ s, θ i s * bnFamilyNetPayoff G qStar s ω = g ω - ∑ s, θ i s * qStar s := by
      simp only [g, bnFamilyNetPayoff_apply]
      sum_ring
    rw [caraEqAllocation_apply, hlog_diff ω, hsum_log, hnet]
    ring
  refine ⟨θ, ⟨hclear, fun i θ' => ?_⟩, hrep⟩
  rw [show (fun ω => w₀ i + ∑ s, θ i s * bnFamilyNetPayoff G qStar s ω) =
    caraEqAllocation P τ w₀ i from funext (hrep i)]
  exact caraExpectedUtility_le_of_sum_mul_eq_zero hP hτ w₀
    (sum_mul_bnFamilyNetPayoff_eq_zero G hπ.1.sum_eq_one) i θ'

/-- **Operational completeness of Markov / family-clique BN markets for CARA traders**
[PennockSami2007, §26.3.2, p. 662]: if all CARA traders' strictly positive beliefs factorize over
the same Bayesian network DAG `G`, let `P i := (cpts i).jointProb`, `π := caraEqStatePrice P τ`,
and `q* := bnFamilyEqPrice G π`. Then:
1. There exists a self-financing portfolio profile `θ : ι → BNFamilySecurity G → ℝ` forming a
   compact-market CARA equilibrium (`IsCARAMarketEquilibrium`) at prices `q*` that clears every
   security (`∑ i, θ i s = 0`) and replicates every trader's Pareto-optimal complete-market
   allocation `caraEqAllocation P τ w₀`;
2. Conversely, every compact family-market CARA equilibrium `(q, θ')` has unique prices `q = q*`,
   replicates `caraEqAllocation P τ w₀`, and is Pareto optimal (`IsCARAParetoOptimal`). -/
theorem cara_bnFamily_operationallyComplete {m : ℕ} {G : BayesNetDAG m} [Nonempty ι]
    {cpts : ι → BNCPT G} (hpos : ∀ i, (cpts i).IsPos) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    (w₀ : ι → ℝ) :
    let P : ι → BNState m → ℝ := fun i => (cpts i).jointProb
    let π : BNState m → ℝ := caraEqStatePrice P τ
    let qStar : BNFamilySecurity G → ℝ := bnFamilyEqPrice G π
    (∃ θ : ι → BNFamilySecurity G → ℝ,
      IsCARAMarketEquilibrium P τ w₀ (bnFamilyNetPayoff G qStar) θ ∧
      (∀ i ω, w₀ i + ∑ s, θ i s * bnFamilyNetPayoff G qStar s ω =
        caraEqAllocation P τ w₀ i ω)) ∧
    (∀ (q : BNFamilySecurity G → ℝ) (θ' : ι → BNFamilySecurity G → ℝ),
      IsCARAMarketEquilibrium P τ w₀ (bnFamilyNetPayoff G q) θ' →
        q = qStar ∧
        (∀ i ω, w₀ i + ∑ s, θ' i s * bnFamilyNetPayoff G q s ω =
          caraEqAllocation P τ w₀ i ω) ∧
        IsCARAParetoOptimal P τ w₀
          (fun i ω => w₀ i + ∑ s, θ' i s * bnFamilyNetPayoff G q s ω)) := by
  intro P π qStar
  have hP : ∀ i ω, 0 < P i ω := fun i ω => BNCPT.jointProb_pos (hpos i) ω
  have hπ := caraEqStatePrice_mem_openProbSimplex hP τ
  refine ⟨cara_bnFamily_equilibrium_exists hpos hτ w₀, fun q θ' heq => ?_⟩
  obtain ⟨hw, horth, hpo⟩ := heq.eq_caraEqAllocation hP hτ fun i => by
    rw [span_bnFamilyNetPayoff_eq G q]
    exact log_jointProb_mem_bnFamilySpan (hpos i)
  have hq : q = qStar := funext fun s => by
    have hs := horth s
    simp only [bnFamilyNetPayoff_apply, mul_sub, sum_sub_distrib, ← sum_mul, hπ.1.sum_eq_one,
      one_mul, sub_eq_zero] at hs
    dsimp only [qStar, π]
    rw [← hs, bnFamilyEqPrice_apply]
  exact ⟨hq, fun i ω => congrFun (hw i) ω, hpo⟩

private theorem exists_bnCond_rep_bnFamilyNetPayoff_of_isMoral {m : ℕ} {G : BayesNetDAG m}
    (hmoral : G.IsMoral) {π : BNState m → ℝ} (hπ_pos : ∀ ω, 0 < π ω) (hπ_sum : ∑ ω, π ω = 1)
    (f : BNFamilySecurity G) :
    ∃ M : BNCondSecurity G → ℝ, ∀ ω,
      bnFamilyNetPayoff G (bnFamilyEqPrice G π) f ω =
        ∑ s, M s * bnCondSecurityPayoff G (bnCondEqPrice G π) s ω := by
  let pStar := bnCondEqPrice G π
  have hmem := bnFamilySpan_le_bnCondSpan_of_isMoral hmoral pStar
    (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩))
  obtain ⟨c, u, hu, hfu⟩ := Submodule.mem_span_insert.mp hmem
  obtain ⟨M, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hpt (ω : BNState m) :
      bnFamilyIndicator G f ω = c + ∑ s, M s * bnCondSecurityPayoff G pStar s ω := by
    simpa only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_one] using
      congrFun hfu ω
  have hc : c = bnFamilyEqPrice G π f := by
    have hsum : ∑ ω, π ω * bnFamilyIndicator G f ω = c * (∑ ω, π ω) +
        ∑ s, M s * ∑ ω, π ω * bnCondSecurityPayoff G pStar s ω := by
      simp only [hpt]
      sum_ring
    rw [hπ_sum, mul_one, show ∑ s, M s * ∑ ω, π ω * bnCondSecurityPayoff G pStar s ω = 0 from
      sum_eq_zero fun s _ => by rw [sum_mul_bnCondSecurityPayoff_eq_zero G hπ_pos s, mul_zero],
      add_zero] at hsum
    rw [bnFamilyEqPrice_apply, hsum]
  refine ⟨M, fun ω => ?_⟩
  rw [bnFamilyNetPayoff_apply, hpt ω, ← hc]
  ring

/-- **Operational completeness of pure conditional BN markets on moral DAGs**
[PennockSami2007, §26.3.2, p. 662]: whenever `G` is moral (including all trees, forests, and
Markov chains) and all CARA traders' strictly positive beliefs factorize over `G`, let
`P i := (cpts i).jointProb`, `π := caraEqStatePrice P τ`, and `p* := bnCondEqPrice G π`. Then:
1. There exists a self-financing conditional-security portfolio profile
   `φ : ι → BNCondSecurity G → ℝ` forming a compact-market CARA equilibrium
   (`IsCARAMarketEquilibrium`) at prices `p*` that clears every conditional security
   (`∑ i, φ i s = 0`) and replicates every trader's Pareto-optimal complete-market allocation
   `caraEqAllocation P τ w₀` without unpriced free cash;
2. Conversely, every compact conditional-market CARA equilibrium `(p, φ')` has unique prices
   `p = p*`, replicates `caraEqAllocation P τ w₀`, and is Pareto optimal (`IsCARAParetoOptimal`).
-/
theorem cara_bnCond_operationallyComplete_of_isMoral {m : ℕ} {G : BayesNetDAG m}
    (hmoral : G.IsMoral) [Nonempty ι] {cpts : ι → BNCPT G} (hpos : ∀ i, (cpts i).IsPos)
    {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) (w₀ : ι → ℝ) :
    let P : ι → BNState m → ℝ := fun i => (cpts i).jointProb
    let π : BNState m → ℝ := caraEqStatePrice P τ
    let pStar : BNCondSecurity G → ℝ := bnCondEqPrice G π
    (∃ φ : ι → BNCondSecurity G → ℝ,
      IsCARAMarketEquilibrium P τ w₀ (bnCondSecurityPayoff G pStar) φ ∧
      (∀ i ω, w₀ i + ∑ s, φ i s * bnCondSecurityPayoff G pStar s ω =
        caraEqAllocation P τ w₀ i ω)) ∧
    (∀ (p : BNCondSecurity G → ℝ) (φ' : ι → BNCondSecurity G → ℝ),
      IsCARAMarketEquilibrium P τ w₀ (bnCondSecurityPayoff G p) φ' →
        p = pStar ∧
        (∀ i ω, w₀ i + ∑ s, φ' i s * bnCondSecurityPayoff G p s ω =
          caraEqAllocation P τ w₀ i ω) ∧
        IsCARAParetoOptimal P τ w₀
          (fun i ω => w₀ i + ∑ s, φ' i s * bnCondSecurityPayoff G p s ω)) := by
  intro P π pStar
  have hP : ∀ i ω, 0 < P i ω := fun i ω => BNCPT.jointProb_pos (hpos i) ω
  have hπ := caraEqStatePrice_mem_openProbSimplex hP τ
  obtain ⟨θ, hθ_eq, hθ_rep⟩ := cara_bnFamily_equilibrium_exists hpos hτ w₀
  let hM f := exists_bnCond_rep_bnFamilyNetPayoff_of_isMoral hmoral hπ.2 hπ.1.sum_eq_one f
  let M f := Classical.choose (hM f)
  have hM_spec (f : BNFamilySecurity G) (ω : BNState m) :
      bnFamilyNetPayoff G (bnFamilyEqPrice G π) f ω =
        ∑ s, M f s * bnCondSecurityPayoff G pStar s ω :=
    Classical.choose_spec (hM f) ω
  let φ (i : ι) (s : BNCondSecurity G) : ℝ := ∑ f, θ i f * M f s
  have hclear (s : BNCondSecurity G) : ∑ i, φ i s = 0 := by
    rw [show ∑ i, φ i s = ∑ f, (∑ i, θ i f) * M f s by sum_ring [φ],
      sum_eq_zero fun f _ => by rw [hθ_eq.clearing f, zero_mul]]
  have hrep (i : ι) (ω : BNState m) :
      w₀ i + ∑ s, φ i s * bnCondSecurityPayoff G pStar s ω = caraEqAllocation P τ w₀ i ω := by
    rw [show ∑ s, φ i s * bnCondSecurityPayoff G pStar s ω =
      ∑ f, θ i f * ∑ s, M f s * bnCondSecurityPayoff G pStar s ω by sum_ring [φ]]
    simpa only [← hM_spec] using hθ_rep i ω
  refine ⟨⟨φ, ⟨hclear, fun i φ' => ?_⟩, hrep⟩, fun p φ' heq => ?_⟩
  · rw [show (fun ω => w₀ i + ∑ s, φ i s * bnCondSecurityPayoff G pStar s ω) =
      caraEqAllocation P τ w₀ i from funext (hrep i)]
    exact caraExpectedUtility_le_of_sum_mul_eq_zero hP hτ w₀
      (sum_mul_bnCondSecurityPayoff_eq_zero G hπ.2) i φ'
  · obtain ⟨hw, horth, hpo⟩ := heq.eq_caraEqAllocation hP hτ fun i =>
      bnFamilySpan_le_bnCondSpan_of_isMoral hmoral p (log_jointProb_mem_bnFamilySpan (hpos i))
    have hp : p = pStar := funext fun ⟨k, d⟩ => by
      have hs := horth ⟨k, d⟩
      rw [sum_mul_bnCondSecurityPayoff, sub_eq_zero] at hs
      rw [show pStar ⟨k, d⟩ = bnCondEqPrice G π ⟨k, d⟩ from rfl, bnCondEqPrice_apply,
        eq_div_iff (sum_parentEvent_pos G hπ.2 k d).ne', ← hs]
    exact ⟨hp, fun i ω => congrFun (hw i) ω, hpo⟩

end CARAEquilibrium

/-! ### Sharpness: 3-Node Collider Counterexample -/

section ColliderCounterexample

/-- The 3-node collider DAG `X_0 → X_2 ← X_1`: `pa(0) = ∅`, `pa(1) = ∅`, `pa(2) = {0, 1}`. -/
@[expose] def colliderDAG : BayesNetDAG 3 where
  parents k := match k with
    | 0 => ∅
    | 1 => ∅
    | 2 => {0, 1}
  acyclic k j hj := by
    match k with
    | 0 => simp at hj
    | 1 => simp at hj
    | 2 =>
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> decide

private def colliderState (a b c : Bool) : BNState 3 :=
  fun k => match k with | 0 => a | 1 => b | 2 => c

/-- Separating linear functional annihilating all 7 generators of `bnCondSpan colliderDAG price`. -/
private def colliderWitness (price : BNCondSecurity colliderDAG → ℝ) (f : BNState 3 → ℝ) : ℝ :=
  let L (a b : Bool) : ℝ :=
    let d : ParentConfig colliderDAG 2 := fun j => if j.val = 0 then a else b
    let p := price ⟨2, d⟩
    p * f (colliderState a b true) + (1 - p) * f (colliderState a b false)
  L true true - L true false - L false true + L false false

private theorem colliderWitness_eq_zero_of_mem {price : BNCondSecurity colliderDAG → ℝ}
    {f : BNState 3 → ℝ} (hf : f ∈ bnCondSpan colliderDAG price) :
    colliderWitness price f = 0 := by
  let φ : (BNState 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := colliderWitness price
      map_add' := fun f g => by simp only [colliderWitness, Pi.add_apply]; ring
      map_smul' := fun r f => by
        simp only [colliderWitness, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  change φ f = 0
  have hle : bnCondSpan colliderDAG price ≤ LinearMap.ker φ := by
    rw [bnCondSpan, Submodule.span_le]
    rintro v (rfl | ⟨⟨k, d⟩, rfl⟩)
    · change colliderWitness price (fun _ : BNState 3 => (1 : ℝ)) = 0
      simp only [colliderWitness]
      ring
    · change colliderWitness price (bnCondSecurityPayoff colliderDAG price ⟨k, d⟩) = 0
      have hroot {k' : Fin 3} (hemp : ∀ r, r ∉ colliderDAG.parents k')
          (d' : ParentConfig colliderDAG k') (a b c : Bool) :
          bnCondSecurityPayoff colliderDAG price ⟨k', d'⟩ (colliderState a b c) =
            (if colliderState a b c k' then (1 : ℝ) else 0) - price ⟨k', d'⟩ := by
        have hr : restrictParents colliderDAG k' (colliderState a b c) = d' :=
          funext fun j => False.elim (hemp j.val j.property)
        simp only [bnCondSecurityPayoff, hr, ↓reduceIte]
      match k with
      | 0 =>
        simp only [colliderWitness, hroot (k' := 0) (fun r hr => by simp [colliderDAG] at hr) d,
          colliderState, ↓reduceIte, Bool.false_eq_true]
        ring
      | 1 =>
        simp only [colliderWitness, hroot (k' := 1) (fun r hr => by simp [colliderDAG] at hr) d,
          colliderState, ↓reduceIte, Bool.false_eq_true]
        ring
      | 2 =>
        have hvanish (a b : Bool) :
            let d' : ParentConfig colliderDAG 2 := fun j => if j.val = 0 then a else b
            price ⟨2, d'⟩ * bnCondSecurityPayoff colliderDAG price ⟨2, d⟩ (colliderState a b true) +
              (1 - price ⟨2, d'⟩) *
                bnCondSecurityPayoff colliderDAG price ⟨2, d⟩ (colliderState a b false) = 0 := by
          intro d'
          have hr (c : Bool) : restrictParents colliderDAG 2 (colliderState a b c) = d' := by
            funext j
            have hj := j.property
            simp only [colliderDAG, mem_insert, mem_singleton] at hj
            rcases hj with h0 | h1
            · simp [restrictParents, colliderState, d', h0]
            · simp [restrictParents, colliderState, d', h1]
          simp only [bnCondSecurityPayoff, hr, colliderState, ↓reduceIte, Bool.false_eq_true]
          by_cases hdd : d' = d
          · rw [hdd]; simp only [↓reduceIte]; ring
          · simp only [hdd, ↓reduceIte, mul_zero, add_zero]
        dsimp only [colliderWitness]
        linarith [hvanish true true, hvanish true false, hvanish false true, hvanish false false]
  exact LinearMap.mem_ker.mp (hle hf)

/-- **Sharpness of moralization (indicator form)**: on the non-moral collider `X_0 → X_2 ← X_1`,
the parent-interaction indicator `1_{X_0 ∧ X_1}` does not lie in `bnCondSpan colliderDAG price`
for *any* price vector `price`. -/
theorem collider_parentInteraction_notMem_bnCondSpan (price : BNCondSecurity colliderDAG → ℝ) :
    (fun ω : BNState 3 => if ω 0 && ω 1 then (1 : ℝ) else 0) ∉
      bnCondSpan colliderDAG price := by
  intro hmem
  have h0 := colliderWitness_eq_zero_of_mem hmem
  have h1 : colliderWitness price (fun ω : BNState 3 => if ω 0 && ω 1 then (1 : ℝ) else 0) = 1 := by
    simp only [colliderWitness, colliderState, Bool.and_true, Bool.and_false, ↓reduceIte,
      Bool.false_eq_true]
    ring
  linarith

/-- **Sharpness of moralization (3-trader CARA equilibrium form)**: on the collider
`X_0 → X_2 ← X_1`, there exist 3 strictly positive BN CPTs (with unit risk tolerances `τ = 1`)
whose Pareto-optimal CARA Arrow–Debreu equilibrium allocation for trader 1 is not spanned by
risk-free cash plus the 6 conditional securities `S_{X_k | pa(X_k) = d}` at *any* price vector. -/
theorem collider_caraEq_notMem_bnCondSpan :
    ∃ (cpts : Fin 3 → BNCPT colliderDAG), (∀ i, (cpts i).IsPos) ∧
      ∀ price : BNCondSecurity colliderDAG → ℝ,
        caraEqAllocation (fun i => (cpts i).jointProb) (fun _ => (1 : ℝ)) (fun _ => 0) 1 ∉
          bnCondSpan colliderDAG price := by
  let isTT (d : ParentConfig colliderDAG 2) : Bool :=
    d ⟨0, by simp [colliderDAG]⟩ && d ⟨1, by simp [colliderDAG]⟩
  let θ : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
  let cpts : Fin 3 → BNCPT colliderDAG := fun i =>
    { prob := fun k d =>
        match k with
        | 0 => 1 / 2
        | 1 => 1 / 2
        | 2 => if isTT d then θ i else 1 / 2 }
  have hpos : ∀ i, (cpts i).IsPos := fun i k d => by
    fin_cases k
    · norm_num [cpts]
    · norm_num [cpts]
    · simp only [cpts]
      split_ifs
      · fin_cases i <;> norm_num [θ]
      · norm_num
  refine ⟨cpts, hpos, fun price hmem => ?_⟩
  let P : Fin 3 → BNState 3 → ℝ := fun i => (cpts i).jointProb
  have hP : ∀ i ω, 0 < P i ω := fun i ω => BNCPT.jointProb_pos (hpos i) ω
  have h0 := colliderWitness_eq_zero_of_mem hmem
  have hT : ∑ _j : Fin 3, (1 : ℝ) = 3 := by norm_num
  have hZ := sum_geomPool_pos hP (fun _ : Fin 3 => (1 : ℝ))
  have hπpos := (caraEqStatePrice_mem_openProbSimplex hP (fun _ : Fin 3 => (1 : ℝ))).2
  let Z : ℝ := ∑ ω', ∏ j : Fin 3, (P j ω') ^ ((1 : ℝ) / 3)
  have hZ_eq : (∑ ω', ∏ j : Fin 3, (P j ω') ^ ((1 : ℝ) / ∑ _k : Fin 3, (1 : ℝ))) = Z := by
    simp only [Z, hT]
  have hval (a b c : Bool) :
      caraEqAllocation P (fun _ => (1 : ℝ)) (fun _ => 0) 1 (colliderState a b c) =
        (Real.log (P 1 (colliderState a b c)) -
          (Real.log (P 0 (colliderState a b c)) + Real.log (P 1 (colliderState a b c)) +
            Real.log (P 2 (colliderState a b c))) / 3) +
        (Real.log Z - ∑ ω', caraEqStatePrice P (fun _ => 1) ω' *
          Real.log (P 1 ω' / caraEqStatePrice P (fun _ => 1) ω')) := by
    simp only [caraEqAllocation, zero_add, one_mul]
    have hlog_pi : Real.log (caraEqStatePrice P (fun _ => (1 : ℝ)) (colliderState a b c)) =
        (Real.log (P 0 (colliderState a b c)) + Real.log (P 1 (colliderState a b c)) +
          Real.log (P 2 (colliderState a b c))) / 3 - Real.log Z := by
      rw [caraEqStatePrice, Real.log_div (geomPool_pos hP _ _).ne' hZ.ne',
        Real.log_prod fun j _ => (Real.rpow_pos_of_pos (hP j _) _).ne', hZ_eq]
      simp only [Fin.sum_univ_three, hT, Real.log_rpow (hP _ _)]
      ring
    rw [Real.log_div (hP 1 _).ne' (hπpos _).ne', hlog_pi]
    ring
  have hP_eval (i : Fin 3) (a b c : Bool) :
      P i (colliderState a b c) =
        (1 / 4 : ℝ) *
          (if a && b then (if c then θ i else 1 - θ i) else 1 / 2) := by
    simp only [P, BNCPT.jointProb, Fin.prod_univ_three, BNCPT.factorProb, colliderState, cpts]
    have hisTT : isTT (restrictParents colliderDAG 2 (colliderState a b c)) = (a && b) := by
      simp [isTT, restrictParents, colliderState]
    rw [hisTT]
    cases a <;> cases b <;> cases c <;> norm_num
  have hgap_notTT (a b c : Bool) (hab : (a && b) = false) :
      Real.log (P 1 (colliderState a b c)) -
        (Real.log (P 0 (colliderState a b c)) + Real.log (P 1 (colliderState a b c)) +
          Real.log (P 2 (colliderState a b c))) / 3 = 0 := by
    have h0e := hP_eval 0 a b c
    have h1e := hP_eval 1 a b c
    have h2e := hP_eval 2 a b c
    simp only [hab, Bool.false_eq_true, ↓reduceIte] at h0e h1e h2e
    rw [h0e, h1e, h2e]
    ring
  have hgap_TT (c : Bool) :
      Real.log (P 1 (colliderState true true c)) -
        (Real.log (P 0 (colliderState true true c)) + Real.log (P 1 (colliderState true true c)) +
          Real.log (P 2 (colliderState true true c))) / 3 = Real.log (4 / 3) / 3 := by
    have h0e := hP_eval 0 true true c
    have h1e := hP_eval 1 true true c
    have h2e := hP_eval 2 true true c
    simp only [Bool.and_self, ↓reduceIte] at h0e h1e h2e
    rw [h0e, h1e, h2e]
    cases c
    · norm_num [θ]
      real_log
    · norm_num [θ]
      real_log
  have hw_eval :
      colliderWitness price
          (caraEqAllocation P (fun _ => (1 : ℝ)) (fun _ => 0) 1) =
        Real.log (4 / 3) / 3 := by
    simp only [colliderWitness, hval, hgap_TT, hgap_notTT true false _ rfl,
      hgap_notTT false true _ rfl, hgap_notTT false false _ rfl]
    ring
  have hlog_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  linarith

end ColliderCounterexample

end Cslib.GameTheory.PredictionMarket
