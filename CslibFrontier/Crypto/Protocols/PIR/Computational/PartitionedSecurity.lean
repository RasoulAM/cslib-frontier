/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned

import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-Hop Adaptive cPIR Composition and LWE Partitioned Instantiation

Stateless two-round adaptive sequential composition of single-server cPIR schemes (`twoHopRun`,
`twoHopServerView`): the client retrieves `D₁ i₁` with `P₁`, then uses the answer to choose the
second index `nextIdx (D₁ i₁)` and retrieves from `D₂` with `P₂`. The composition is specialized to
two `PartitionedCPIR` hops and instantiated with `lweBlockMatrixCPIR` (SimplePIR,
[HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023]) under `DecisionLWE` ([Regev2009])
(relates to #12909).

All results here are **original** compositions and instantiations built on
`CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned` and
`CslibFrontier.Crypto.Protocols.PIR.Computational.LWE`; none is a numbered theorem of the cited
papers.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.twoHopRun`,
  `Cslib.Crypto.Protocols.PIR.Computational.twoHopServerView`: stateless two-hop adaptive execution
  and server query view (zero persistent server state, fresh independent client randomness per hop).
* `Cslib.Crypto.Protocols.PIR.Computational.twoHopHop1Dist`,
  `Cslib.Crypto.Protocols.PIR.Computational.twoHopHop2Dist`: the two single-hop hybrid reductions.
* `Cslib.Crypto.Protocols.PIR.Computational.lwePartitionedCPIR`: concrete `P`-color instantiation
  with `lweBlockMatrixCPIR` (SimplePIR).

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.twoHopRun_correct_on`,
  `Cslib.Crypto.Protocols.PIR.Computational.twoHopRun_statCorrect_on`: exact and `δ₁ n + δ₂ n`
  statistical two-hop adaptive correctness on fixed databases.
* `Cslib.Crypto.Protocols.PIR.Computational.eval_twoHopServerView_eq_prod_of_correctOn`,
  `Cslib.Crypto.Protocols.PIR.Computational.eval_twoHopServerView_closeTo_prod_of_statCorrectOn`:
  exact product-law factorization (and `δ₁ n` `CloseTo` approximation) of the adaptive two-hop
  server view.
* `Cslib.Crypto.Protocols.PIR.Computational.twoHop_advantage_le_of_correctOn`,
  `Cslib.Crypto.Protocols.PIR.Computational.twoHop_advantage_le_of_statCorrectOn`: concrete
  advantage bounds `Adv₁ + Adv₂` (plus `δ₁ n + δ₁ n` under statistical correctness) in terms of the
  explicit reductions `twoHopHop1Dist` and `twoHopHop2Dist`.
* `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_twoHop_of_statCorrectOn`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_twoHop_of_correctOn`: uniform strict-PPT
  two-hop server-view indistinguishability from `IsCompPrivate` of both hops.
* `Cslib.Crypto.Protocols.PIR.Computational.twoHopRun_partitionedCPIR_correct`,
  `Cslib.Crypto.Protocols.PIR.Computational.twoHop_partitionedCPIR_advantage_le_sum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_twoHop_partitionedCPIR`: specializations
  to two-hop `PartitionedCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_serverQuery_lweBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_lwePartitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_lwePartitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_lwePartitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.twoHop_lwePartitionedCPIR_correct_private`: concrete
  LWE / SimplePIR instantiation theorems under `DecisionLWE`.

## Scope and modeling boundaries

* **Honest-but-curious server, static pairwise indices**: privacy is against a passive server
  that answers hop 1 honestly (`P₁.answer n D₁ q₁`) and sees the pair of queries `(q₁, q₂)`; the
  two candidate first indices `i₁, i₁'` and the database `D₁` are fixed outside the security
  parameter. "Adaptive" refers to the client choosing its hop-2 index `nextIdx (D₁ i₁)` from the
  hop-1 answer, not to a malicious server or an adaptive chosen-index adversary.
* **Stateless per-hop server**: `twoHopServerView` models fresh independent client randomness and
  zero persistent server state across hops; hop-1 correctness (`IsCorrectOn` / `IsStatCorrectOn`)
  decouples the adaptive second-hop query `q₂` from the first-hop randomness, reducing the joint
  view to an independent product law. Without hop-1 correctness the composition can leak `i₁`.
* **Shared LWE parameters in `twoHop_lwePartitionedCPIR_correct_private`**: both hops share
  `(n, w, η)` while allowing distinct partition counts `(P₁, P₂)`, matrix shapes `(r₁, col₁)` and
  `(r₂, col₂)`, and block bit-widths `(B₁, B₂)`.

## References

* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023,
  pp. 3889–3905.
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], JACM 56(6) (2009), Article 34, pp. 1–40.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Two-Round Adaptive Sequential Composition -/

section TwoHop

variable {ι₁ β₁ ι₂ β₂ : Type}

/-- Two-hop adaptive execution (zero persistent server state, fresh independent randomness per
hop): runs `P₁` on `(D₁, i₁)` to obtain `out₁`, then runs `P₂` on `(D₂, nextIdx out₁)`. -/
@[expose] def twoHopRun (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) (n : ℕ) (D₁ : ι₁ → β₁) (D₂ : ι₂ → β₂) (i₁ : ι₁) : ProbComp β₂ := do
  let (st₁, q₁) ← P₁.query n i₁
  let out₁ := P₁.reconstruct n i₁ st₁ (P₁.answer n D₁ q₁)
  P₂.run n D₂ (nextIdx out₁)

/-- Server view of the two-hop adaptive protocol: outputs the pair of server queries `(q₁, q₂)`
where `q₂` is generated for `nextIdx out₁` with fresh independent randomness. -/
@[expose] def twoHopServerView (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) (n : ℕ) (D₁ : ι₁ → β₁) (i₁ : ι₁) :
    ProbComp (List Bool × List Bool) := do
  let (st₁, q₁) ← P₁.query n i₁
  let out₁ := P₁.reconstruct n i₁ st₁ (P₁.answer n D₁ q₁)
  let q₂ ← P₂.serverQuery n (nextIdx out₁)
  return (q₁, q₂)

/-- Hop-1 distinguisher for the two-hop hybrid reduction: pairs the challenge query `q₁` with a
fresh independent hop-2 query for `i₂`. -/
@[expose] def twoHopHop1Dist (P₂ : SingleServerCPIR ι₂ β₂) (i₂ : ι₂)
    (D : List Bool × List Bool → Experiment) (n : ℕ) (q₁ : List Bool) : Experiment := do
  let q₂ ← P₂.serverQuery n i₂
  D (q₁, q₂)

/-- Hop-2 distinguisher for the two-hop hybrid reduction: pairs a fresh independent hop-1 query
for `i₁'` with the challenge query `q₂`. -/
@[expose] def twoHopHop2Dist (P₁ : SingleServerCPIR ι₁ β₁) (i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) (n : ℕ) (q₂ : List Bool) : Experiment := do
  let q₁ ← P₁.serverQuery n i₁'
  D (q₁, q₂)

private theorem reconstruct_eq_of_eval_run_pure {P : SingleServerCPIR ι₁ β₁} {n : ℕ}
    {D₁ : ι₁ → β₁} {i₁ : ι₁} (h : ProbComp.eval (P.run n D₁ i₁) = PMF.pure (D₁ i₁))
    {rq : List Bool × List Bool} (hrq : rq ∈ (ProbComp.eval (P.query n i₁)).support) :
    P.reconstruct n i₁ rq.1 (P.answer n D₁ rq.2) = D₁ i₁ := by
  have hmem : P.reconstruct n i₁ rq.1 (P.answer n D₁ rq.2) ∈
      (ProbComp.eval (P.run n D₁ i₁)).support := by
    simp only [SingleServerCPIR.run_eq, pmf_norm, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨rq, hrq, rfl⟩
  rw [h, PMF.support_pure, Set.mem_singleton_iff] at hmem
  exact hmem

/-- **Per-database two-hop adaptive correctness**: if `P₁` is correct on `D₁` and `P₂` is correct
on `D₂`, `twoHopRun` deterministically outputs `D₂ (nextIdx (D₁ i₁))`. -/
theorem twoHopRun_correct_on (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {D₂ : ι₂ → β₂}
    (h₁ : P₁.IsCorrectOn D₁) (h₂ : P₂.IsCorrectOn D₂) (n : ℕ) (i₁ : ι₁) :
    ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁) =
      PMF.pure (D₂ (nextIdx (D₁ i₁))) := by
  simp only [twoHopRun, ProbComp.eval_bind]
  refine (Probability.PMF.bind_congr_on_support (ProbComp.eval (P₁.query n i₁)) _
    (fun _ => PMF.pure (D₂ (nextIdx (D₁ i₁)))) fun rq hrq => ?_).trans (PMF.bind_const _ _)
  rw [reconstruct_eq_of_eval_run_pure (h₁ n i₁) hrq, h₂ n (nextIdx (D₁ i₁))]

/-- **Statistical two-hop adaptive correctness**: if `P₁` is `δ₁`-statistically correct on `D₁`
and `P₂` is `δ₂`-statistically correct on `D₂`, `twoHopRun` is `(δ₁ n + δ₂ n)`-close to
`PMF.pure (D₂ (nextIdx (D₁ i₁)))`. -/
theorem twoHopRun_statCorrect_on (P₁ : SingleServerCPIR ι₁ β₁) (P₂ : SingleServerCPIR ι₂ β₂)
    (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {D₂ : ι₂ → β₂} {δ₁ δ₂ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (h₂ : P₂.IsStatCorrectOn D₂ δ₂) (n : ℕ) (i₁ : ι₁) :
    CloseTo (ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁))
      (PMF.pure (D₂ (nextIdx (D₁ i₁)))) ((δ₁ n + δ₂ n : ℝ≥0) : ℝ≥0∞) := by
  have heq : ProbComp.eval (twoHopRun P₁ P₂ nextIdx n D₁ D₂ i₁) =
      (ProbComp.eval (P₁.run n D₁ i₁)).bind fun out₁ =>
        ProbComp.eval (P₂.run n D₂ (nextIdx out₁)) := by
    simp only [twoHopRun, SingleServerCPIR.run_eq, pmf_norm]
  rw [heq, ENNReal.coe_add]
  have hbind := (h₁ n i₁).bind
    (f := fun out₁ => ProbComp.eval (P₂.run n D₂ (nextIdx out₁)))
    (g := fun out₁ => PMF.pure (D₂ (nextIdx out₁)))
    fun a ha => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at ha
      subst ha
      exact h₂ n (nextIdx (D₁ i₁))
  simpa only [PMF.pure_bind] using hbind

/-- **Exact product-law factorization (per-database)**: if `P₁` is correct on `D₁`, the adaptive
two-hop server view factors into the independent product of `P₁.serverQuery n i₁` and
`P₂.serverQuery n (nextIdx (D₁ i₁))`. -/
theorem eval_twoHopServerView_eq_prod_of_correctOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁}
    (h₁ : P₁.IsCorrectOn D₁) (n : ℕ) (i₁ : ι₁) :
    ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁) =
      (ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
        (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))).map (q₁, ·) := by
  simp only [twoHopServerView, SingleServerCPIR.serverQuery_eq, pmf_norm, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun rq hrq => ?_
  rw [reconstruct_eq_of_eval_run_pure (h₁ n i₁) hrq]
  exact PMF.bind_pure_comp (fun x : List Bool × List Bool => (rq.2, x.2)) _

/-- **Statistical product-law factorization (per-database)**: if `P₁` is `δ₁`-statistically
correct on `D₁`, the adaptive two-hop server view is within statistical distance `δ₁ n` of the
independent product of `P₁.serverQuery n i₁` and `P₂.serverQuery n (nextIdx (D₁ i₁))`. -/
theorem eval_twoHopServerView_closeTo_prod_of_statCorrectOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (n : ℕ) (i₁ : ι₁) :
    CloseTo (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁))
      ((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
        (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))).map (q₁, ·))
      (δ₁ n) := by
  classical
  let out : List Bool × List Bool → β₁ := fun rq => P₁.reconstruct n i₁ rq.1 (P₁.answer n D₁ rq.2)
  simp only [twoHopServerView, SingleServerCPIR.serverQuery_eq, pmf_norm, PMF.bind_map]
  refine (Cslib.Interactive.CloseTo.bind_of_eq_on _ _ _ {rq | out rq ≠ D₁ i₁}
    fun rq _ hok => ?_).mono ?_
  · rw [show P₁.reconstruct n i₁ rq.1 (P₁.answer n D₁ rq.2) = D₁ i₁ from not_not.mp hok]
    exact PMF.bind_pure_comp (fun x : List Bool × List Bool => (rq.2, x.2)) _
  · have hrun : ProbComp.eval (P₁.run n D₁ i₁) = (ProbComp.eval (P₁.query n i₁)).map out := by
      simp only [SingleServerCPIR.run_eq, out, pmf_norm]
      exact PMF.bind_pure_comp _ _
    rw [show {rq | out rq ≠ D₁ i₁} = out ⁻¹' {D₁ i₁}ᶜ from rfl, ← PMF.toOuterMeasure_map_apply,
      ← hrun]
    exact closeTo_pure_iff.mp (h₁ n i₁)

private theorem advantage_twoHop_prod_le (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (n : ℕ) (i₁ i₁' : ι₁) (i₂ i₂' : ι₂)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage
        (((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
            (ProbComp.eval (P₂.serverQuery n i₂)).map (q₁, ·)).bind fun p => ProbComp.eval (D p))
        (((ProbComp.eval (P₁.serverQuery n i₁')).bind fun q₁ =>
            (ProbComp.eval (P₂.serverQuery n i₂')).map (q₁, ·)).bind fun p => ProbComp.eval (D p)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ i₂ D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ i₂ D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n i₂ >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n i₂' >>= twoHopHop2Dist P₁ i₁' D n)) := by
  let mid : Game := ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ i₂ D n)
  have hL :
      (((ProbComp.eval (P₁.serverQuery n i₁)).bind fun q₁ =>
          (ProbComp.eval (P₂.serverQuery n i₂)).map (q₁, ·)).bind fun p => ProbComp.eval (D p)) =
        ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ i₂ D n) := by
    simp only [twoHopHop1Dist, pmf_norm, PMF.bind_map]
  have hM : mid = ProbComp.eval (P₂.serverQuery n i₂ >>= twoHopHop2Dist P₁ i₁' D n) := by
    simp only [mid, twoHopHop1Dist, twoHopHop2Dist, pmf_norm]
    pmf_swap
  have hR :
      (((ProbComp.eval (P₁.serverQuery n i₁')).bind fun q₁ =>
          (ProbComp.eval (P₂.serverQuery n i₂')).map (q₁, ·)).bind fun p => ProbComp.eval (D p)) =
        ProbComp.eval (P₂.serverQuery n i₂' >>= twoHopHop2Dist P₁ i₁' D n) := by
    simp only [twoHopHop2Dist, pmf_norm, PMF.bind_map]
    pmf_swap
  rw [hL, hR]
  simpa only [← hM] using Game.advantage_triangle
    (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ i₂ D n))
    mid
    (ProbComp.eval (P₂.serverQuery n i₂' >>= twoHopHop2Dist P₁ i₁' D n))

/-- **Concrete two-hop adaptive advantage bound (per-database)**: when `P₁` is correct on `D₁`,
the adaptive two-hop distinguishing advantage is at most
`Adv_hop1(i₁, i₁') + Adv_hop2(nextIdx (D₁ i₁), nextIdx (D₁ i₁'))`. -/
theorem twoHop_advantage_le_of_correctOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁}
    (h₁ : P₁.IsCorrectOn D₁) (n : ℕ) (i₁ i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
        (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)) >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')) >>= twoHopHop2Dist P₁ i₁' D n)) := by
  conv_lhs =>
    simp only [ProbComp.eval_bind,
      eval_twoHopServerView_eq_prod_of_correctOn P₁ P₂ nextIdx h₁ n i₁,
      eval_twoHopServerView_eq_prod_of_correctOn P₁ P₂ nextIdx h₁ n i₁']
  exact advantage_twoHop_prod_le P₁ P₂ n i₁ i₁' (nextIdx (D₁ i₁)) (nextIdx (D₁ i₁')) D

/-- **Statistical-correctness two-hop adaptive advantage bound (per-database)**: when `P₁` is
`δ₁`-statistically correct on `D₁`, the adaptive two-hop advantage gains at most `δ₁ n + δ₁ n`
over `Adv_hop1 + Adv_hop2`. -/
theorem twoHop_advantage_le_of_statCorrectOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (n : ℕ) (i₁ i₁' : ι₁)
    (D : List Bool × List Bool → Experiment) :
    Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
        (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤
      Game.advantage
          (ProbComp.eval (P₁.serverQuery n i₁ >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n))
          (ProbComp.eval (P₁.serverQuery n i₁' >>= twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) D n)) +
        Game.advantage
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)) >>= twoHopHop2Dist P₁ i₁' D n))
          (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')) >>= twoHopHop2Dist P₁ i₁' D n)) +
        δ₁ n + δ₁ n := by
  let prod (i : ι₁) : PMF (List Bool × List Bool) :=
    (ProbComp.eval (P₁.serverQuery n i)).bind fun q₁ =>
      (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i)))).map (q₁, ·)
  let test : List Bool × List Bool → Game := fun p => ProbComp.eval (D p)
  have hleft : Game.advantage (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁ >>= D))
      ((prod i₁).bind test) ≤ δ₁ n := by
    rw [ProbComp.eval_bind]
    exact Game.advantage_bind_le_of_closeTo
      (eval_twoHopServerView_closeTo_prod_of_statCorrectOn P₁ P₂ nextIdx h₁ n i₁) test
  have hright : Game.advantage ((prod i₁').bind test)
      (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁' >>= D)) ≤ δ₁ n := by
    rw [ProbComp.eval_bind, Game.advantage_comm]
    exact Game.advantage_bind_le_of_closeTo
      (eval_twoHopServerView_closeTo_prod_of_statCorrectOn P₁ P₂ nextIdx h₁ n i₁') test
  have hmid := advantage_twoHop_prod_le P₁ P₂ n i₁ i₁' (nextIdx (D₁ i₁)) (nextIdx (D₁ i₁')) D
  game_trans ((prod i₁).bind test), ((prod i₁').bind test) using [hleft, hmid, hright]

private theorem isPPT_twoHopHop1Dist (P₂ : SingleServerCPIR ι₂ β₂) (i₂ : ι₂) {D : Distinguisher}
    (hD : IsPPT encBool D) (hppt₂ : IsPPTOn encUnary encBits (fun n => P₂.serverQuery n i₂)) :
    IsPPT encBool fun n q₁ =>
      twoHopHop1Dist P₂ i₂ (fun p => D n (encProd encBits encBits p)) n q₁ := by
  change IsPPT encBool fun n q₁ => do
    let q₂ ← P₂.serverQuery n i₂
    D n (encProd encBits encBits (q₁, q₂))
  realize_ppt

private theorem isPPT_twoHopHop2Dist (P₁ : SingleServerCPIR ι₁ β₁) (i₁' : ι₁) {D : Distinguisher}
    (hD : IsPPT encBool D) (hppt₁ : IsPPTOn encUnary encBits (fun n => P₁.serverQuery n i₁')) :
    IsPPT encBool fun n q₂ =>
      twoHopHop2Dist P₁ i₁' (fun p => D n (encProd encBits encBits p)) n q₂ := by
  change IsPPT encBool fun n q₂ => do
    let q₁ ← P₁.serverQuery n i₁'
    D n (encProd encBits encBits (q₁, q₂))
  realize_ppt

/-- Two-hop server-view indistinguishability from `IsCompPrivate` of both hops, against an
honest-but-curious server and for fixed `D₁`, `i₁`, `i₁'`: if `P₁` is `δ₁`-statistically correct
on `D₁` with `Negligible δ₁`, both hops are `IsCompPrivate`,
and the simulated hop-1 (`i₁'`) and hop-2 (`nextIdx (D₁ i₁)`) query samplers are uniform
strict-PPT, then the framed two-hop server views for `i₁` and `i₁'` are
`ComputationallyIndistinguishable`. -/
theorem isCompPrivate_twoHop_of_statCorrectOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁} {δ₁ : ℕ → ℝ≥0}
    (h₁ : P₁.IsStatCorrectOn D₁ δ₁) (hδ₁ : Negligible δ₁)
    (hpriv₁ : P₁.IsCompPrivate) (hpriv₂ : P₂.IsCompPrivate) (i₁ i₁' : ι₁)
    (hppt₁ : IsPPTOn encUnary encBits (fun n => P₁.serverQuery n i₁'))
    (hppt₂ : IsPPTOn encUnary encBits (fun n => P₂.serverQuery n (nextIdx (D₁ i₁)))) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁)).map
        (encProd encBits encBits))
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁')).map
        (encProd encBits encBits)) := by
  intro D hD
  let Dhop1 : Distinguisher := fun n q₁ =>
    twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) (fun p => D n (encProd encBits encBits p)) n q₁
  let Dhop2 : Distinguisher := fun n q₂ =>
    twoHopHop2Dist P₁ i₁' (fun p => D n (encProd encBits encBits p)) n q₂
  have hneg₁ := hpriv₁ i₁ i₁' Dhop1 (isPPT_twoHopHop1Dist P₂ (nextIdx (D₁ i₁)) hD hppt₂)
  have hneg₂ := hpriv₂ (nextIdx (D₁ i₁)) (nextIdx (D₁ i₁')) Dhop2
    (isPPT_twoHopHop2Dist P₁ i₁' hD hppt₁)
  have hle : ∀ n : ℕ,
      Game.advantage
        (distinguishingGame
          ((ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁)).map (encProd encBits encBits))
          (D n))
        (distinguishingGame
          ((ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁')).map (encProd encBits encBits))
          (D n)) ≤
      Game.advantage
          (distinguishingGame (ProbComp.eval (P₁.serverQuery n i₁)) (Dhop1 n))
          (distinguishingGame (ProbComp.eval (P₁.serverQuery n i₁')) (Dhop1 n)) +
        Game.advantage
          (distinguishingGame (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁)))) (Dhop2 n))
          (distinguishingGame (ProbComp.eval (P₂.serverQuery n (nextIdx (D₁ i₁')))) (Dhop2 n)) +
        δ₁ n + δ₁ n := fun n => by
    simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
      ProbComp.eval_bind, Function.comp_def, Dhop1, Dhop2] using
      twoHop_advantage_le_of_statCorrectOn P₁ P₂ nextIdx h₁ n i₁ i₁'
        (fun p => D n (encProd encBits encBits p))
  negligible using hle

/-- Two-hop server-view indistinguishability from `IsCompPrivate` of both hops, against an
honest-but-curious server and for fixed `D₁`, `i₁`, `i₁'`: if `P₁` is correct on `D₁`, both `P₁`
and `P₂` are `IsCompPrivate`, and the simulated hop-1 and hop-2 query samplers
are uniform strict-PPT, then the framed two-hop server views for `i₁` and `i₁'` are
`ComputationallyIndistinguishable`. -/
theorem isCompPrivate_twoHop_of_correctOn (P₁ : SingleServerCPIR ι₁ β₁)
    (P₂ : SingleServerCPIR ι₂ β₂) (nextIdx : β₁ → ι₂) {D₁ : ι₁ → β₁}
    (h₁ : P₁.IsCorrectOn D₁) (hpriv₁ : P₁.IsCompPrivate) (hpriv₂ : P₂.IsCompPrivate)
    (i₁ i₁' : ι₁)
    (hppt₁ : IsPPTOn encUnary encBits (fun n => P₁.serverQuery n i₁'))
    (hppt₂ : IsPPTOn encUnary encBits (fun n => P₂.serverQuery n (nextIdx (D₁ i₁)))) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁)).map
        (encProd encBits encBits))
      (fun n => (ProbComp.eval (twoHopServerView P₁ P₂ nextIdx n D₁ i₁')).map
        (encProd encBits encBits)) :=
  isCompPrivate_twoHop_of_statCorrectOn P₁ P₂ nextIdx
    (fun n i => by rw [h₁ n i]; exact CloseTo.refl _) negligible_zero hpriv₁ hpriv₂ i₁ i₁'
    hppt₁ hppt₂

/-! #### Specialization to Two-Hop `PartitionedCPIR` -/

section PartitionedTwoHop

variable {P₁ P₂ : ℕ} {ι₁ : Fin P₁ → Type} {ι₂ : Fin P₂ → Type} {β₁ β₂ : Type}

/-- Exact two-hop correctness for two-hop `PartitionedCPIR` (`S₁.toSingleServerCPIR` followed by
`S₂.toSingleServerCPIR`) on partitioned databases `D₁, D₂`. -/
theorem twoHopRun_partitionedCPIR_correct (S₁ : PartitionedCPIR P₁ ι₁ β₁)
    (S₂ : PartitionedCPIR P₂ ι₂ β₂)
    (nextIdx : (Fin P₁ → β₁) → (c : Fin P₂) → ι₂ c)
    (h₁ : ∀ c, (S₁.proto c).IsCorrect) (h₂ : ∀ c, (S₂.proto c).IsCorrect)
    (n : ℕ) (D₁ : PartitionedDB P₁ ι₁ β₁) (D₂ : PartitionedDB P₂ ι₂ β₂)
    (i₁ : (c : Fin P₁) → ι₁ c) :
    ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx n
        D₁.toBatchFn D₂.toBatchFn i₁) =
      PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c)) :=
  twoHopRun_correct_on S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx
    (isCorrectOn_toSingleServerCPIR S₁ h₁ D₁) (isCorrectOn_toSingleServerCPIR S₂ h₂ D₂) n i₁

/-- Concrete sum-of-slots adaptive advantage bound for two-hop `PartitionedCPIR`. -/
theorem twoHop_partitionedCPIR_advantage_le_sum (S₁ : PartitionedCPIR P₁ ι₁ β₁)
    (S₂ : PartitionedCPIR P₂ ι₂ β₂)
    (nextIdx : (Fin P₁ → β₁) → (c : Fin P₂) → ι₂ c)
    (h₁ : ∀ c, (S₁.proto c).IsCorrect) (n : ℕ) (D₁ : PartitionedDB P₁ ι₁ β₁)
    (i₁ i₁' : (c : Fin P₁) → ι₁ c) (D : List Bool × List Bool → Experiment) :
    let i₂ := nextIdx (D₁.toBatchFn i₁)
    let i₂' := nextIdx (D₁.toBatchFn i₁')
    let Dhop1 : ((c : Fin P₁) → List Bool) → Experiment :=
      fun qs₁ => twoHopHop1Dist S₂.toSingleServerCPIR i₂ D n (encFinFn P₁ encBits qs₁)
    let Dhop2 : ((c : Fin P₂) → List Bool) → Experiment :=
      fun qs₂ => twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n (encFinFn P₂ encBits qs₂)
    Game.advantage
        (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx n D₁.toBatchFn i₁ >>= D))
        (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx n D₁.toBatchFn i₁' >>= D)) ≤
      (∑ c : Fin P₁,
        Game.advantage
          (ProbComp.eval ((S₁.proto c).serverQuery n (i₁ c) >>=
            slotDistinguisher S₁ i₁ i₁' Dhop1 n c))
          (ProbComp.eval ((S₁.proto c).serverQuery n (i₁' c) >>=
            slotDistinguisher S₁ i₁ i₁' Dhop1 n c))) +
      (∑ c : Fin P₂,
        Game.advantage
          (ProbComp.eval ((S₂.proto c).serverQuery n (i₂ c) >>=
            slotDistinguisher S₂ i₂ i₂' Dhop2 n c))
          (ProbComp.eval ((S₂.proto c).serverQuery n (i₂' c) >>=
            slotDistinguisher S₂ i₂ i₂' Dhop2 n c))) := by
  dsimp only
  have hmain := twoHop_advantage_le_of_correctOn
    S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx
    (isCorrectOn_toSingleServerCPIR S₁ h₁ D₁) n i₁ i₁' D
  refine hmain.trans (add_le_add ?_ ?_)
  · have hq₁ : ∀ i,
        ProbComp.eval (S₁.toSingleServerCPIR.serverQuery n i >>=
            twoHopHop1Dist S₂.toSingleServerCPIR (nextIdx (D₁.toBatchFn i₁)) D n) =
          ProbComp.eval (batchServerQuery S₁ n i >>=
            fun qs₁ => twoHopHop1Dist S₂.toSingleServerCPIR (nextIdx (D₁.toBatchFn i₁)) D n
              (encFinFn P₁ encBits qs₁)) := fun i => by
      simp only [ProbComp.eval_bind, eval_serverQuery_toSingleServerCPIR, batchServerQueryWord_eq,
        ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rw [hq₁ i₁, hq₁ i₁']
    exact partitionedCPIR_parallel_advantage_le_sum S₁ i₁ i₁' n _
  · have hq₂ : ∀ j,
        ProbComp.eval (S₂.toSingleServerCPIR.serverQuery n j >>=
            twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n) =
          ProbComp.eval (batchServerQuery S₂ n j >>=
            fun qs₂ => twoHopHop2Dist S₁.toSingleServerCPIR i₁' D n (encFinFn P₂ encBits qs₂)) :=
      fun j => by
        simp only [ProbComp.eval_bind, eval_serverQuery_toSingleServerCPIR, batchServerQueryWord_eq,
          ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    rw [hq₂ _, hq₂ _]
    exact partitionedCPIR_parallel_advantage_le_sum S₂
      (nextIdx (D₁.toBatchFn i₁)) (nextIdx (D₁.toBatchFn i₁')) n _

/-- Two-hop server-view indistinguishability for two `PartitionedCPIR` hops from `IsCompPrivate` of
every per-color protocol, against an honest-but-curious server and for fixed `D₁`, `i₁`, `i₁'`. -/
theorem isCompPrivate_twoHop_partitionedCPIR (S₁ : PartitionedCPIR P₁ ι₁ β₁)
    (S₂ : PartitionedCPIR P₂ ι₂ β₂)
    (nextIdx : (Fin P₁ → β₁) → (c : Fin P₂) → ι₂ c)
    (h₁ : ∀ c, (S₁.proto c).IsCorrect)
    (hpriv₁ : ∀ c, (S₁.proto c).IsCompPrivate)
    (hpriv₂ : ∀ c, (S₂.proto c).IsCompPrivate)
    (hppt₁ : ∀ c i, IsPPTOn encUnary encBits (fun n => (S₁.proto c).serverQuery n i))
    (hppt₂ : ∀ c i, IsPPTOn encUnary encBits (fun n => (S₂.proto c).serverQuery n i))
    (D₁ : PartitionedDB P₁ ι₁ β₁) (i₁ i₁' : (c : Fin P₁) → ι₁ c) :
    ComputationallyIndistinguishable
      (fun n => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
        nextIdx n D₁.toBatchFn i₁)).map (encProd encBits encBits))
      (fun n => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
        nextIdx n D₁.toBatchFn i₁')).map (encProd encBits encBits)) :=
  isCompPrivate_twoHop_of_correctOn S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx
    (isCorrectOn_toSingleServerCPIR S₁ h₁ D₁)
    (isCompPrivate_toSingleServerCPIR S₁ hpriv₁ hppt₁)
    (isCompPrivate_toSingleServerCPIR S₂ hpriv₂ hppt₂)
    i₁ i₁'
    ((isPPTOn_batchServerQueryWord S₁ i₁' fun c => hppt₁ c (i₁' c)).congr fun n =>
      (eval_serverQuery_toSingleServerCPIR S₁ n i₁').symm)
    ((isPPTOn_batchServerQueryWord S₂ (nextIdx (D₁.toBatchFn i₁)) fun c =>
        hppt₂ c (nextIdx (D₁.toBatchFn i₁) c)).congr fun n =>
      (eval_serverQuery_toSingleServerCPIR S₂ n (nextIdx (D₁.toBatchFn i₁))).symm)

end PartitionedTwoHop

end TwoHop

/-! ### 2. Concrete `lweBlockMatrixCPIR` (SimplePIR) Instantiation -/

section LWEInstantiation

/-- Concrete `P`-color partitioned batch cPIR scheme instantiated with stateless
`lweBlockMatrixCPIR` (SimplePIR) on per-color `r c × col c` matrices of `B`-bit blocks
(`Fin (2 ^ B)`). -/
@[expose] noncomputable def lwePartitionedCPIR {P : ℕ} (n w η : ℕ → ℕ)
    (r col : Fin P → ℕ) (B : ℕ) :
    PartitionedCPIR P (fun c => Fin (r c) × Fin (col c)) (Fin (2 ^ B)) where
  proto c := lweBlockMatrixCPIR n w η (r c) (col c) B

/-- Uniform strict-PPT server query sampling for `lweBlockMatrixCPIR` at any fixed index `idx`,
realized via `LWE.samplePairSerialized` and `addScaleToCol0`. -/
theorem isPPTOn_serverQuery_lweBlockMatrixCPIR {n w η : ℕ → ℕ} {r c B : ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary) (idx : Fin r × Fin c) :
    IsPPTOn encUnary encBits (fun κ => (lweBlockMatrixCPIR n w η r c B).serverQuery κ idx) := by
  let sampler : ℕ → ProbComp (List Bool) := fun κ => do
    let keys ← LWE.samplePairSerialized (n κ) c (w κ) (η κ)
    return addScaleToCol0 (n κ) c (w κ) B idx.2.val keys.1
  have hkey : IsPPTOn encUnary (encProd encBits encBits)
      (fun κ => LWE.samplePairSerialized (n κ) c (w κ) (η κ)) :=
    LWE.isPPTOn_samplePairSerialized hn (ComputableInPolyTime.const c) hw hη
  have hpost : ComputableInPolyTime
      (fun q : ℕ × (List Bool × List Bool) =>
        addScaleToCol0 (n q.1) c (w q.1) B idx.2.val q.2.1)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    computableInPolyTime_addScaleToCol0 (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hsampler : IsPPTOn encUnary encBits sampler := by
    dsimp only [sampler]
    realize_ppt
  refine hsampler.congr fun κ => ?_
  symm
  rw [SingleServerCPIR.serverQuery_eq, ProbComp.eval_map,
    eval_query_lweBlockMatrixCPIR_eq_samplePairSerialized]
  simp only [sampler, pmf_norm]

/-- **Zero-error correctness of `lwePartitionedCPIR`**: whenever each color's column count satisfies
the deterministic centered-binomial noise margin, `batchRun` always retrieves the exact `P`-tuple
of `B`-bit blocks. -/
theorem isCorrect_lwePartitionedCPIR {P : ℕ} {n w η : ℕ → ℕ} {r col : Fin P → ℕ} {B : ℕ}
    (h : ∀ c κ, B < w κ ∧ 2 ^ (B + 1) * (col c * (2 ^ B - 1) * η κ) < 2 ^ w κ) :
    ∀ κ D idx,
      ProbComp.eval (batchRun (lwePartitionedCPIR n w η r col B) κ D idx) =
        PMF.pure (fun c => D c (idx c)) :=
  isCorrect_partitionedCPIR (lwePartitionedCPIR n w η r col B) fun c =>
    isCorrect_lweBlockMatrixCPIR (h c)

private def encFinPair (r c : ℕ) : Fin r × Fin c ↪ List Bool :=
  encProd ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩
    ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

/-- **Uniform strict-PPT parallel privacy of `lwePartitionedCPIR`** under per-color `DecisionLWE`
with `col c` samples and unary-polynomial-time `n, w, η`. -/
theorem isCompPrivate_lwePartitionedCPIR {P : ℕ} {n w η : ℕ → ℕ} {r col : Fin P → ℕ} {B : ℕ}
    (hLWE : ∀ c : Fin P, DecisionLWE n (fun _ => col c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (idx₀ idx₁ : (c : Fin P) → Fin (r c) × Fin (col c)) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (batchServerQueryWord (lwePartitionedCPIR n w η r col B) κ idx₀))
      (fun κ => ProbComp.eval (batchServerQueryWord (lwePartitionedCPIR n w η r col B) κ idx₁)) :=
  isCompPrivate_partitionedCPIR (lwePartitionedCPIR n w η r col B)
    (fun c => (isChosenIndexPrivate_lweBlockMatrixCPIR (encFinPair (r c) (col c))
      (hLWE c) hn hw).isCompPrivate)
    idx₀ idx₁
    (fun c => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη (idx₀ c))
    (fun c => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη (idx₁ c))

/-- **Exact additive communication bound for `lwePartitionedCPIR`**: across all `P` colors, total
unframed query plus answer length is at most `∑ c, (col c + r c) * (n κ + 1) * w κ` bits. -/
theorem hasCommBound_lwePartitionedCPIR {P : ℕ} (n w η : ℕ → ℕ) (r col : Fin P → ℕ) (B : ℕ)
    (κ : ℕ) (D : PartitionedDB P (fun c => Fin (r c) × Fin (col c)) (Fin (2 ^ B)))
    (idx : (c : Fin P) → Fin (r c) × Fin (col c)) (st qs : (c : Fin P) → List Bool)
    (hsupp : (st, qs) ∈ (ProbComp.eval
      (batchQuery (lwePartitionedCPIR n w η r col B) κ idx)).support) :
    ∑ c : Fin P,
        ((qs c).length + (batchAnswer (lwePartitionedCPIR n w η r col B) κ D qs c).length) ≤
      ∑ c : Fin P, (col c + r c) * (n κ + 1) * w κ :=
  hasCommBound_partitionedCPIR (lwePartitionedCPIR n w η r col B)
    (fun c => hasCommBound_lweBlockMatrixCPIR n w η (r c) (col c) B) κ D idx st qs hsupp

/-- **End-to-end two-hop theorem for `lwePartitionedCPIR`**: exact zero-error two-hop adaptive
retrieval and uniform strict-PPT server-view indistinguishability from `DecisionLWE`, against an
honest-but-curious server and for fixed `D₁`, `i₁`, `i₁'`. -/
theorem twoHop_lwePartitionedCPIR_correct_private {P₁ P₂ : ℕ} {n w η : ℕ → ℕ}
    {r₁ col₁ : Fin P₁ → ℕ} {r₂ col₂ : Fin P₂ → ℕ} {B₁ B₂ : ℕ}
    (nextIdx : (Fin P₁ → Fin (2 ^ B₁)) → (c : Fin P₂) → Fin (r₂ c) × Fin (col₂ c))
    (hcorr₁ : ∀ c κ, B₁ < w κ ∧ 2 ^ (B₁ + 1) * (col₁ c * (2 ^ B₁ - 1) * η κ) < 2 ^ w κ)
    (hcorr₂ : ∀ c κ, B₂ < w κ ∧ 2 ^ (B₂ + 1) * (col₂ c * (2 ^ B₂ - 1) * η κ) < 2 ^ w κ)
    (hLWE₁ : ∀ c : Fin P₁, DecisionLWE n (fun _ => col₁ c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hLWE₂ : ∀ c : Fin P₂, DecisionLWE n (fun _ => col₂ c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary) :
    let S₁ := lwePartitionedCPIR n w η r₁ col₁ B₁
    let S₂ := lwePartitionedCPIR n w η r₂ col₂ B₂
    (∀ (κ : ℕ)
      (D₁ : PartitionedDB P₁ (fun c => Fin (r₁ c) × Fin (col₁ c)) (Fin (2 ^ B₁)))
      (D₂ : PartitionedDB P₂ (fun c => Fin (r₂ c) × Fin (col₂ c)) (Fin (2 ^ B₂)))
      (i₁ : (c : Fin P₁) → Fin (r₁ c) × Fin (col₁ c)),
      ProbComp.eval (twoHopRun S₁.toSingleServerCPIR S₂.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
    (∀ (D₁ : PartitionedDB P₁ (fun c => Fin (r₁ c) × Fin (col₁ c)) (Fin (2 ^ B₁)))
      (i₁ i₁' : (c : Fin P₁) → Fin (r₁ c) × Fin (col₁ c)),
      ComputationallyIndistinguishable
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁)).map (encProd encBits encBits))
        (fun κ => (ProbComp.eval (twoHopServerView S₁.toSingleServerCPIR S₂.toSingleServerCPIR
          nextIdx κ D₁.toBatchFn i₁')).map (encProd encBits encBits))) :=
  ⟨fun κ D₁ D₂ i₁ =>
      twoHopRun_partitionedCPIR_correct (lwePartitionedCPIR n w η r₁ col₁ B₁)
        (lwePartitionedCPIR n w η r₂ col₂ B₂) nextIdx
        (fun c => isCorrect_lweBlockMatrixCPIR (hcorr₁ c))
        (fun c => isCorrect_lweBlockMatrixCPIR (hcorr₂ c)) κ D₁ D₂ i₁,
    fun D₁ i₁ i₁' =>
      isCompPrivate_twoHop_partitionedCPIR (lwePartitionedCPIR n w η r₁ col₁ B₁)
        (lwePartitionedCPIR n w η r₂ col₂ B₂) nextIdx
        (fun c => isCorrect_lweBlockMatrixCPIR (hcorr₁ c))
        (fun c => (isChosenIndexPrivate_lweBlockMatrixCPIR (encFinPair (r₁ c) (col₁ c))
          (hLWE₁ c) hn hw).isCompPrivate)
        (fun c => (isChosenIndexPrivate_lweBlockMatrixCPIR (encFinPair (r₂ c) (col₂ c))
          (hLWE₂ c) hn hw).isCompPrivate)
        (fun _ i => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη i)
        (fun _ i => isPPTOn_serverQuery_lweBlockMatrixCPIR hn hw hη i)
        D₁ i₁ i₁'⟩

end LWEInstantiation

end Cslib.Crypto.Protocols.PIR.Computational
