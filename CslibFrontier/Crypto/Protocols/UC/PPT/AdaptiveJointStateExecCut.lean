/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStatePPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveMultiSessionPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped computational adaptive joint-state UC composition

Original library infrastructure (no cited theorem), lifting
`CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState` into `Computational.AdaptiveProfile.execCut`
(`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut`), mirroring `JointStateExecCut` in this
library's fixed-party (`n ≥ 1`), fixed-session (`m ≥ 1` where `Fin m` sub-session ports are decoded;
all `m : ℕ` including `m = 0` for `adaptiveProtocolCap_composeMultiAdaptive_of_erasing`), pull-only,
untagged-output, uniform strict-PPT, snapshot adaptive-corruption word-port UC model.

## Model boundaries and tracked restrictions

* **No ITM JUC/UC equivalence:** steps toward [CanettiRabin2003] Theorem 1 under adaptive
  corruptions in this library's snapshot word-port model, **not** [CanettiRabin2003] Theorem 1 or
  [Canetti2020] Theorem 3 / Section 7.1.1 write-once non-erasing storage and coin exposure.
* **`AdaptiveProfile.execCut` vs `Realizes` / `BoundedEmulation` / `AdaptiveBoundedEmulation`:**
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers (not non-uniform
  advice). `AdaptiveProfile.execCut` requires polynomial-time `A.initial` (exposed via
  `AdaptivePartyQ.status`) and `AdaptiveExecCap` on both links. Composition produces
  `AdaptiveWitness` / `AdaptiveEmulatesOn`, not static `Realizes` / `BoundedEmulation` and not
  `AdaptiveBoundedEmulation` (standalone `AdaptiveProtocol.IsPPT` certificates for `composeAdaptive`
  and `composeMultiAdaptive` are not built here); closed untruncated `IsPPT encBool` laws follow
  directly via absorbed-environment regrouping and `AdaptiveIdealFunctionality.multiSession_isPPT`.
* **Steadiness and `CorruptSync`:** outer-adversary composition uses
  `AdaptiveProfile.steadyExecCut` (`AdaptiveAdversary.IsSteady`) because `adaptiveHybridSim` tracks
  `Finset (Fin n)` (so `adaptiveEmulatesOn_execCut_of_dummy_subsingleton` does not apply for
  `n ≥ 1`; removing steadiness is tracked in #5293). Bidirectional relabelling requires **no**
  steadiness and **no** hypotheses on `ρ` or `F`. Computational composition uses
  `AdaptiveAdversary.CorruptSync`; `adaptiveCompose_toJoint_execCut_within_of_calls`
  drops `CorruptSync` using a statistical `AdaptiveEnvWithin` premise and
  `absorbAdaptiveCheckBound`. Chain with an outer emulation via `AdaptiveEmulatesOn.trans`.
* **Concrete budgets (`#5285`):** `adaptiveCompose_toJoint_execCut_sampled_of_corruptSync`
  gives an exact factor-`1` (no `m` factor) pointwise `Game.advantage` equality on
  `Computational.sampled` for each fixed `execCut`-admitted `Z₀` (with explicit `execCut`-admitted
  reduction `adaptiveInnerTester mode ρ.toJoint A Z₀`) and every `Sampler` and `κ` (subsuming
  `WithinAuxLen`). `adaptiveCompose_toJoint_execCut_within_of_calls` pairs `execCut` simulator
  eligibility, call budget, and tester carry with the explicitly information-theoretic
  (query-bounded) `AdaptiveEnvWithin` transfer from `AdaptiveJointState` (without `CorruptSync`).
  We intentionally do **not** intersect `AdaptiveEnvWithin` with `execCut.Tests` inside a
  fixed-`κ` `Game.IndistinguishableWithin` bound, because quantifying `IsPPT` without a concrete
  time/control-size budget collapses to unbounded-control query-bounded security (`#5285`);
  dedicated adaptive `RuntimeBudget` / `PPTEnvBudget` profiles are not introduced here.

Sharp echo-doubling separations and inline witnesses live in
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStateExecCut.Separations`.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.adaptiveProtocolCap_compose_toJoint_multiSession_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveExecCap_compose_toJoint_multiSession_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveProtocolCap_composeMultiAdaptive_of_erasing`.
* `Cslib.Crypto.Protocols.UC.Computational.adaptiveEmulatesOn_execCut_toJoint_multiSession`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveEmulatesOn_execCut_multiSession_toJoint`.
* `Cslib.Crypto.Protocols.UC.Computational.adaptiveComposeDummy_toJoint_execCut_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveComposeDummy_toJoint_execCut_of_erasing`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveCompose_toJoint_steady_execCut_of_erasing`.
* `Cslib.Crypto.Protocols.UC.Computational.adaptiveCompose_toJoint_execCut_sampled_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveCompose_toJoint_execCut_within_of_calls`.
* `Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_compose_toJoint_multiSession_of_cuts`,
  `Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_composeMultiAdaptive_sim_of_cuts`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729, §3 and Theorem 1: model context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 2.3, 4.3, and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Exact `AdaptiveProtocolCap` / `AdaptiveExecCap` transport and relabelling -/

section InternalTransport

variable {n : ℕ} {In Out : Type}

private def reindexAdaptiveRouter {Q₁ Q₂ R : Type} (f : Q₁ → Q₂)
    (M : Machine OracleSpec.empty (adaptivePartySpec n In Out ⊕ₒ netSpec Q₂ R)) :
    Machine OracleSpec.empty (adaptivePartySpec n In Out ⊕ₒ netSpec Q₁ R) :=
  ⟨M.State, M.init, fun | .inl p => M.handle (.inl p) | .inr q => M.handle (.inr (f q))⟩

private theorem link_liftAdaptive_mapNet {Q₁ Q₂ R AdvQ AdvR α : Type} (f : Q₁ → Q₂)
    (M : Machine (netSpec Q₁ R) (netSpec AdvQ AdvR))
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) :
    (liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (mapNetMachine f M)).link prog =
      ProbOracleComp.simulate (mapRightHandler f)
        ((liftAdaptiveAdversary (n := n) (In := In) (Out := Out) M).link prog) := by
  refine Machine.link_simulate (liftAdaptiveAdversary (n := n) (In := In) (Out := Out)
      (mapNetMachine f M)) (liftAdaptiveAdversary (n := n) (In := In) (Out := Out) M)
    _root_.id (mapRightHandler f) (id_map M.init).symm (fun q s => ?_) prog
  dsimp only [liftAdaptiveAdversary, Machine.liftRight, mapNetMachine] at s ⊢
  simp only [Prod.map_id, id_map, id_eq]
  rcases q with _ | _
  · simp only [StateT.run_lift, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, mapRightHandler]
  · dsimp only [StateT.run]
    rw [Machine.liftRightProgram_eq_simulate, Machine.liftRightProgram_eq_simulate,
      ProbOracleComp.simulate_simulate]
    simp only [mapRightHandler, ProbOracleComp.simulate,
      OracleComp.substitute_eq_interpret, ProbOracleComp.sample_unifFin,
      OracleComp.interpret_interpret, OracleComp.interpret_sumHandler, ProbOracleComp.query,
      OracleComp.interpret_query, OracleComp.sumHandler]

private theorem run_reindexAdaptiveRouter {Q₁ Q₂ R α : Type} (f : Q₁ → Q₂)
    (M : Machine OracleSpec.empty (adaptivePartySpec n In Out ⊕ₒ netSpec Q₂ R))
    (prog : ProbOracleComp (adaptivePartySpec n In Out ⊕ₒ netSpec Q₁ R) α) :
    (reindexAdaptiveRouter f M).run prog =
      M.run (ProbOracleComp.simulate (mapRightHandler f) prog) := by
  refine congrArg Machine.closeProgram ((Machine.link_simulate_left M (reindexAdaptiveRouter f M)
    _root_.id _ ProbOracleComp.query (id_map _).symm (fun q _ => ?_) prog).trans
    (ProbOracleComp.simulate_query_self _)).symm
  rcases q with _ | _ <;>
    · simp only [mapRightHandler, reindexAdaptiveRouter, Machine.runFrom_query,
        ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
      rfl

private theorem repliesFitOn_reindexAdaptive_iff {b L : ℕ} {Q₁ Q₂ R α St : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net₁ : WordPort Q₁ R) (net₂ : WordPort Q₂ R)
    (hrep : net₁.reply = net₂.reply) (f : Q₁ → Q₂)
    (M : Machine OracleSpec.empty (adaptivePartySpec n In Out ⊕ₒ netSpec Q₂ R))
    (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool))
    (prog : ProbOracleComp (adaptivePartySpec n In Out ⊕ₒ netSpec Q₁ R) α)
    (s : M.State) (sO : St) :
    RepliesFitOn (reindexAdaptiveRouter f M) WordInterface.empty
        (WordInterface.adaptiveExec party net₁) b L o prog s sO ↔
      RepliesFitOn M WordInterface.empty (WordInterface.adaptiveExec party net₂) b L o
        (ProbOracleComp.simulate (mapRightHandler f) prog) s sO := by
  let M' := reindexAdaptiveRouter f M
  induction prog using ProbOracleComp.induction generalizing s sO with
  | pure a => exact ⟨fun _ => .pure (m := M) a s sO, fun _ => .pure (m := M') a s sO⟩
  | sample_bind _ _ ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    exact (RepliesFitOn.bind_sample_iff (m := M')).trans
      ((forall₂_congr fun a _ => ih a s sO).trans (RepliesFitOn.bind_sample_iff (m := M)).symm)
  | query_bind q _ ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rcases q with _ | _ <;> dsimp only [mapRightHandler] <;>
      refine (repliesFitOn_query_iff (m := M')).trans
        (Iff.trans ?_ (repliesFitOn_query_iff (m := M)).symm)
    · exact forall₃_congr fun r s₁ t => imp_congr_right fun _ => and_congr_right fun _ => ih r s₁ t
    · refine forall₃_congr fun r s₁ t => imp_congr_right fun _ => and_congr ?_ (ih r s₁ t)
      simp only [WordInterface.adaptiveExec, WordInterface.sum, WordInterface.net, hrep]

end InternalTransport

section Transport

variable {m n : ℕ} [NeZero m] [NeZero n]
  {In Out NetQ NetR SubIn SubOut BackQ BackR Viewρ View AdvQ AdvR : Type}
  (mode : CorruptionMode) (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR)
  {encVH : AdaptiveHybridView Viewρ (Fin m → Option View) ↪ List Bool} (dVH : Decoder encVH)
  (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
  (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View)

/-- Exact `AdaptiveProtocolCap` equivalence between
`composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` with `A` and
`composeMultiAdaptive ρ F` with `adaptiveJointDemux A` (no hypotheses on `ρ`, `F`, `A`, or `Z`). -/
theorem adaptiveProtocolCap_compose_toJoint_multiSession_iff
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) :
    AdaptiveProtocolCap mode party (jointHybridNetPort m n raw subIn back) dVH
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) A Z ↔
      AdaptiveProtocolCap mode party (jointMultiNetPort m n raw subIn back) dVH
        (composeMultiAdaptive ρ F) (adaptiveJointDemux A) Z := by
  let nJ := WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH
  let nM := WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH
  have habs (κ : ℕ) (z : List Bool) : absorbAdaptiveAdversary (adaptiveJointDemux A) Z κ z =
      ProbOracleComp.simulate (mapRightHandler adaptiveDemuxNetQ)
        (absorbAdaptiveAdversary A Z κ z) :=
    link_liftAdaptive_mapNet adaptiveDemuxNetQ (A.machine κ) (Z κ z)
  have hRun (κ : ℕ) (p : ProbOracleComp _ Bool) :
      ((adaptiveRouter mode (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) κ
          (A.initial κ)).run p).eval =
        ((reindexAdaptiveRouter adaptiveDemuxNetQ
          (adaptiveRouter mode (composeMultiAdaptive ρ F) κ (A.initial κ))).run p).eval := by
    rw [run_reindexAdaptiveRouter]
    exact eval_run_adaptiveRouter_compose_toJoint_multiSession mode ρ F κ (A.initial κ) p
  constructor <;> rintro ⟨cap, hcap, hfit⟩ <;> refine ⟨cap, hcap, fun e St o sO s₀ hs₀ => ?_⟩
  · rw [habs]
    exact (repliesFitOn_reindexAdaptive_iff party nJ nM rfl adaptiveDemuxNetQ
      (adaptiveRouter mode (composeMultiAdaptive ρ F) e.secParam (A.initial e.secParam))
      o _ s₀ sO).mp (RepliesFitOn.of_eval_run_eq (fun p => (hRun e.secParam p).symm) hs₀
        (hfit e St o sO))
  · exact RepliesFitOn.of_eval_run_eq (hRun e.secParam) hs₀ fun s₁ hs₁ =>
      (repliesFitOn_reindexAdaptive_iff party nJ nM rfl adaptiveDemuxNetQ
        (adaptiveRouter mode (composeMultiAdaptive ρ F) e.secParam (A.initial e.secParam))
        o _ s₁ sO).mpr (habs e.secParam e.aux ▸ hfit e St o sO s₁ hs₁)

/-- Exact `AdaptiveExecCap` equivalence between
`composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` with `A` and
`composeMultiAdaptive ρ F` with `adaptiveJointDemux A` (zero hypotheses on `ρ`, `F`, `A`, or `Z`).
The `adaptiveJointMux` direction follows via `adaptiveJointDemux_adaptiveJointMux`. -/
theorem adaptiveExecCap_compose_toJoint_multiSession_iff (control : WordPort AdvQ AdvR)
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) :
    AdaptiveExecCap mode party (jointHybridNetPort m n raw subIn back) dVH control
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) A Z ↔
      AdaptiveExecCap mode party (jointMultiNetPort m n raw subIn back) dVH control
        (composeMultiAdaptive ρ F) (adaptiveJointDemux A) Z :=
  and_congr (adaptiveAdversaryCap_adaptiveJointDemux_iff A Z)
    (adaptiveProtocolCap_compose_toJoint_multiSession_iff mode party raw subIn back dVH ρ F A Z)

private theorem adaptiveWitness_execCut_toJoint_multiSession (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut mode party (jointHybridNetPort m n raw subIn back) dVH control
      (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)).Eligible control A) :
    AdaptiveWitness mode party control
      (AdaptiveProfile.execCut mode party (jointHybridNetPort m n raw subIn back) dVH control
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol))
      (AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back) dVH control
        (composeMultiAdaptive ρ F))
      (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
      (composeMultiAdaptive ρ F) A (adaptiveJointDemux A) :=
  ⟨⟨hA.1.adaptiveJointDemux, hA.2⟩,
    fun Z ⟨hZ, hcap⟩ => ⟨hZ, (adaptiveExecCap_compose_toJoint_multiSession_iff mode party raw subIn
      back dVH ρ F control A Z).mp hcap⟩,
    fun Z _ => Close.of_eval_eq (eval_adaptiveExec_compose_toJoint_multiSession mode ρ F A Z)⟩

/-- Library theorem (no cited result): matched `AdaptiveProfile.execCut` relabelling from
`composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` to `composeMultiAdaptive ρ F`
(witnessed by `adaptiveJointDemux A`), with no steadiness and zero hypotheses on `ρ` or `F`. -/
theorem adaptiveEmulatesOn_execCut_toJoint_multiSession (control : WordPort AdvQ AdvR) :
    AdaptiveEmulatesOn mode party control
      (AdaptiveProfile.execCut mode party (jointHybridNetPort m n raw subIn back) dVH control
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol))
      (AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back) dVH control
        (composeMultiAdaptive ρ F))
      (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
      (composeMultiAdaptive ρ F) := fun A hA =>
  ⟨adaptiveJointDemux A,
    adaptiveWitness_execCut_toJoint_multiSession mode party raw subIn back dVH ρ F control hA⟩

/-- Library theorem (no cited result): reverse matched `AdaptiveProfile.execCut` relabelling from
`composeMultiAdaptive ρ F` to `composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol`
(witnessed by `adaptiveJointMux A`), with no steadiness and zero hypotheses on `ρ` or `F`. -/
theorem adaptiveEmulatesOn_execCut_multiSession_toJoint (control : WordPort AdvQ AdvR) :
    AdaptiveEmulatesOn mode party control
      (AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back) dVH control
        (composeMultiAdaptive ρ F))
      (AdaptiveProfile.execCut mode party (jointHybridNetPort m n raw subIn back) dVH control
        (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol))
      (composeMultiAdaptive ρ F)
      (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) := fun A hA =>
  ⟨adaptiveJointMux A, ⟨hA.1.adaptiveJointMux, hA.2⟩,
    fun Z ⟨hZ, hcap⟩ => ⟨hZ, (adaptiveExecCap_compose_toJoint_multiSession_iff mode party raw subIn
      back dVH ρ F control (adaptiveJointMux A) Z).mpr
      (by rwa [adaptiveJointDemux_adaptiveJointMux])⟩,
    fun Z _ => Close.of_eval_eq (eval_adaptiveExec_composeMultiAdaptive_toJoint mode ρ F A Z)⟩

end Transport

private theorem support_runFrom_multiSub_zero {n : ℕ} {SubIn SubOut BackQ BackR View α : Type}
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (κ b : ℕ)
    (prog : ProbOracleComp (multiPartySpec 0 n SubIn SubOut) α)
    (sSub : (multiSubPartyMachine 0 F κ).State) {a : α}
    {sSub' : (multiSubPartyMachine 0 F κ).State}
    (hx : (a, sSub') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      ((multiSubPartyMachine 0 F κ).runFrom prog sSub))) :
    a ∈ OracleComp.support (ProbOracleComp.lowerWith
      (hetMultiPartyInterface fun _ : Fin 0 => subParty) b prog) := by
  induction prog using ProbOracleComp.induction with
  | pure _ =>
    rw [Machine.runFrom_pure, ProbOracleComp.lowerWith_pure] at hx
    rcases Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx) with ⟨rfl, _⟩
    exact ProbOracleComp.lowerWith_pure _ b _ ▸ Set.mem_singleton_self _
  | sample_bind _ _ ih =>
    supp_cases hx [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] with ⟨u, hu, hrest⟩
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨u, ?_, ih u hrest⟩
    change u ∈ OracleComp.support _ at hu ⊢
    simpa only [ProbOracleComp.support_sample] using hu
  | query_bind c _ _ => exact c.session.elim0

/-- Library theorem (no cited result): unconditional `AdaptiveProtocolCap` for
`composeMultiAdaptive ρ F` from `.erasing` reachable reply bounds on `ρ` and `F.toProtocol`, for
every fixed session count `m : ℕ` (including `m = 0`) and every `mode`, `A`, and `Z`. -/
theorem adaptiveProtocolCap_composeMultiAdaptive_of_erasing
    {m n : ℕ} [NeZero n] {In Out NetQ NetR SubIn SubOut BackQ BackR Viewρ View AdvQ AdvR : Type}
    (mode : CorruptionMode) {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
    {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR}
    {encVρ : Viewρ ↪ List Bool} (dVρ : Decoder encVρ) {encV : View ↪ List Bool} (dV : Decoder encV)
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
    (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw (WordPort.party (n := n) subIn) encVρ)
    (hFR : F.toProtocol.IsReachableReplyBounded (WordPort.party (n := n) subIn) back encV)
    (A : AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) :
    AdaptiveProtocolCap mode party (jointMultiNetPort m n raw subIn back)
      (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV))
      (composeMultiAdaptive ρ F) A Z := by
  cases m with
  | zero =>
    obtain ⟨b, inv, hb, hinit, hcor, hview, hstep⟩ := hρR
    have hR0 : (composeMultiAdaptive ρ F).IsReachableReplyBounded party
        (jointMultiNetPort 0 n raw subIn back) (encAdaptiveHybridView Viewρ (Fin 0 → Option View)
          encVρ (encAdaptiveMultiView 0 encV)) := by
      refine ⟨fun p => 4 * b p + 10, fun p s => inv p s.outer.inner, by growth_poly [hb],
        fun p s hs => ?_, fun p i s hs => ?_, fun p i s hs => ?_, fun p q s hs ⟨_, _⟩ hx => ?_⟩
      · supp_cases hs [composeMultiAdaptive, ProbComp.eval_bind, ProbComp.eval_pure] with
          ⟨_, _, sρ, hsρ, rfl⟩
        exact hinit p sρ hsρ
      · dsimp only [composeMultiAdaptive]
        split_ifs <;> first | exact hs | exact hcor p i s.outer.inner hs
      · have hv := hview p i s.outer.inner hs
        dsimp only [composeMultiAdaptive, AdaptiveMultiHybridProtocol.corruptionReport]
        rw [ite_eq_right (by simp [hρE])]
        change (encProd (encProd encVρ (encSilentOption (encList encVρ)))
          (encProd (encAdaptiveMultiView 0 encV)
            (encSilentOption (encList (encAdaptiveMultiView 0 encV))))
          ((ρ.view p.secParam i s.outer.inner, none), (_, none))).length ≤ _
        have h0 : ∀ v : Fin 0 → Option View, (encAdaptiveMultiView 0 encV v).length = 0 :=
          fun _ => rfl
        enc_len [h0]
      · rcases q with ⟨i, x⟩ | (qO | ⟨j, _⟩)
        · obtain ⟨⟨y, _⟩, hy, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
          rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret) with ⟨rfl, rfl⟩
          obtain ⟨hl, hi⟩ := hstep p (.inl (i, x)) s.outer.inner hs y
            (support_runFrom_multiSub_zero F (WordPort.party subIn) p.secParam p.replyBound _ _ hy)
          exact ⟨hl.trans (show b p ≤ 4 * b p + 10 by omega), hi⟩
        · obtain ⟨⟨y, _⟩, hy, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
          rcases Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hret) with ⟨rfl, rfl⟩
          obtain ⟨hl, hi⟩ := hstep p (.inr qO) s.outer.inner hs y
            (support_runFrom_multiSub_zero F (WordPort.party subIn) p.secParam p.replyBound _ _ hy)
          exact ⟨(Nat.add_le_add_right hl 1).trans (show b p + 1 ≤ 4 * b p + 10 by omega), hi⟩
        · exact j.elim0
    exact hR0.replyCapOn_router _ rfl mode A.initial _
  | succ m' =>
    have hJ := adaptiveProtocolCap_composeAdaptive mode (.of_erasing hρE)
      (F.multiSession (Fin (m' + 1))).toProtocol_viewStable (A := adaptiveJointMux A)
      (hρR.toJoint.replyCapOn_absorb dVρ (jointSubBackPort (m' + 1) back)
        (adaptiveMultiViewDecoder (m' + 1) dV) hρE mode (adaptiveJointMux A).initial
        (absorbAdaptiveAdversary (adaptiveJointMux A) Z))
      ((AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded hFR).replyCapOn_router
        (adaptiveMultiViewDecoder (m' + 1) dV) rfl mode (adaptiveJointMux A).initial _)
    simpa only [adaptiveJointDemux_adaptiveJointMux] using
      (adaptiveProtocolCap_compose_toJoint_multiSession_iff mode party raw subIn back
        (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder (m' + 1) dV)) ρ F
        (adaptiveJointMux A) Z).mp hJ

/-! ### 2. Asymptotic and concrete `AdaptiveProfile.execCut` adaptive JUC composition -/

section Compose

variable {m n : ℕ} [NeZero m] [NeZero n]
  {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR Viewρ View ViewHat AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
  {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR} {subNet : WordPort NQ NR}
  {control : WordPort AdvQ AdvR}
  {encVρ : Viewρ ↪ List Bool} {dVρ : Decoder encVρ}
  {encV : View ↪ List Bool} {dV : Decoder encV}
  {encVHat : ViewHat ↪ List Bool} {dVHat : Decoder encVHat}
  {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
  {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
  {ρHat : AdaptiveProtocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
  {S_D : AdaptiveAdversary n (SubSessionInput (Fin m) SubIn) SubOut
    (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
    (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
  {A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
    (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ ViewHat) AdvQ AdvR}
  {Z : AdaptiveEnvironment n In Out AdvQ AdvR}

/-- Execution-capped dummy-adversary adaptive JUC composition under `CorruptSync` and five explicit
reachable reply cuts (not [CanettiRabin2003] Theorem 1). Covers both `.erasing` and `.nonErasing`
`ρ`, `ρHat` under `ViewStableOnCorrupt`, any `dVM`, and any `tSub` with matching `network` (no
`child.carry` obligation). -/
theorem adaptiveComposeDummy_toJoint_execCut_of_cuts (mode : CorruptionMode)
    {C₀ : ℕ → Finset (Fin n)} (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {encVM : (Fin m → Option View) ↪ List Bool} {dVM : Decoder encVM}
    (hρ_view : ρ.ViewStableOnCorrupt) (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw (WordPort.party (n := n) subIn) dVρ)
    (hSync : S_D.CorruptSync mode C₀ (F.multiSession (Fin m)).toProtocol)
    {tSub : AdaptiveProfile n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    (child : AdaptiveWitness mode (jointSubPartyPort m n subIn)
      (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat)
      (AdaptiveProfile.execCut mode (jointSubPartyPort m n subIn) subNet dVHat
        (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat) ρHat)
      tSub ρHat (F.multiSession (Fin m)).toProtocol (adaptiveDummyAdversary C₀ NQ NR) S_D)
    (htnet : tSub.network =
      WordPort.adaptiveNet (jointSubPartyPort m n subIn) (jointSubBackPort m back) dVM)
    (hcuts : ∀ Z₀, (AdaptiveProfile.execCut mode party (jointRealNetPort m n raw subIn subNet)
        (adaptiveHybridViewDecoder dVρ dVHat)
        (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat)
        (composeAdaptive ρ.toJoint ρHat)).Tests party
        (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat)
        (adaptiveDummyAdversary C₀ _ _) Z₀ →
      AdaptiveParentCap mode C₀ ρ.toJoint party raw (jointSubPartyPort m n subIn) subNet
        dVρ dVHat Z₀ ∧
      AdaptiveProtocolCap mode (jointSubPartyPort m n subIn) subNet dVHat ρHat
        (adaptiveDummyAdversary C₀ NQ NR) (absorbAdaptiveHybrid mode C₀ ρ.toJoint Z₀) ∧
      AdaptiveAdversaryCap party (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn)
          (jointSubBackPort m back) dVρ dVM)
        (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat)
        (adaptiveHybridSim mode C₀ S_D) Z₀ ∧
      AdaptiveParentCap mode C₀ ρ.toJoint party raw (jointSubPartyPort m n subIn)
        (jointSubBackPort m back) dVρ dVM
        (absorbAdaptiveAdversary (adaptiveHybridSim mode C₀ S_D) Z₀) ∧
      AdaptiveProtocolCap mode (jointSubPartyPort m n subIn) (jointSubBackPort m back) dVM
        (F.multiSession (Fin m)).toProtocol (adaptiveDummyAdversary C₀ _ _)
        (absorbAdaptiveHybrid mode C₀ ρ.toJoint
          (absorbAdaptiveAdversary (adaptiveHybridSim mode C₀ S_D) Z₀))) :
    let oNet := adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat
    AdaptiveWitness mode party oNet
      (AdaptiveProfile.execCut mode party (jointRealNetPort m n raw subIn subNet)
        (adaptiveHybridViewDecoder dVρ dVHat) oNet (composeAdaptive ρ.toJoint ρHat))
      (AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back)
        (adaptiveHybridViewDecoder dVρ dVM) oNet (composeMultiAdaptive ρ F))
      (composeAdaptive ρ.toJoint ρHat) (composeMultiAdaptive ρ F)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveJointDemux (adaptiveHybridSim mode C₀ S_D)) := by
  have w₁ := adaptiveComposeDummy_execCut_of_cuts mode hC₀ hρ_view.toJoint hρHat_view
    (F.multiSession (Fin m)).toProtocol_viewStable hparty hρ.toJoint hSync child htnet hcuts
  exact w₁.trans (adaptiveWitness_execCut_toJoint_multiSession mode party raw subIn back
    (adaptiveHybridViewDecoder dVρ dVM) ρ F _ w₁.eligible)

omit [NeZero m] [NeZero n] in
private theorem eval_adaptiveExec_composeMulti_simOut (mode : CorruptionMode)
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode (composeMultiAdaptive ρ F)
        (compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A)
        Z κ z).eval =
      (adaptiveExec mode (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
        (compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A) Z κ z).eval := by
  rw [adaptiveExec_compAdaptiveSim, ← eval_adaptiveExec_compose_toJoint_multiSession,
    ← adaptiveExec_compAdaptiveSim]

section ErasingIdeal

variable (mode : CorruptionMode) (hρE : ρ.memory = .erasing)
  (hρR : ρ.IsReachableReplyBounded party raw (WordPort.party (n := n) subIn) encVρ)
  (hFR : F.toProtocol.IsReachableReplyBounded (WordPort.party (n := n) subIn) back encV)
include hρE hρR hFR

section ErasingReal

variable (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hρ : ρ.IsPPT party raw (WordPort.party (n := n) subIn) dVρ)
  (hρHatE : ρHat.memory = .erasing)
  (hρHatR : ρHat.IsReachableReplyBounded (jointSubPartyPort m n subIn) subNet encVHat)
include hparty hρ hρHatE hρHatR

/-- Library theorem (no cited result; not [CanettiRabin2003] Theorem 1): execution-capped
dummy-adversary adaptive JUC composition for `.erasing`, reachably reply-bounded `ρ`, `ρHat`, and
`F.toProtocol`, and a `CorruptSync`, reachably reply-bounded `S_D`, with no `Machine.IsReplyBounded`
and any target profile `tSub` of matching `network`. -/
theorem adaptiveComposeDummy_toJoint_execCut_of_erasing {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet (jointSubPartyPort m n subIn)
        (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV))
      (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat))
    (hSync : S_D.CorruptSync mode C₀ (F.multiSession (Fin m)).toProtocol)
    {tSub : AdaptiveProfile n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    (child : AdaptiveWitness mode (jointSubPartyPort m n subIn)
      (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat)
      (AdaptiveProfile.execCut mode (jointSubPartyPort m n subIn) subNet dVHat
        (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat) ρHat)
      tSub ρHat (F.multiSession (Fin m)).toProtocol (adaptiveDummyAdversary C₀ NQ NR) S_D)
    (htnet : tSub.network = WordPort.adaptiveNet (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV)) :
    let oNet := adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat
    AdaptiveWitness mode party oNet
      (AdaptiveProfile.execCut mode party (jointRealNetPort m n raw subIn subNet)
        (adaptiveHybridViewDecoder dVρ dVHat) oNet (composeAdaptive ρ.toJoint ρHat))
      (AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back)
        (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV)) oNet
        (composeMultiAdaptive ρ F))
      (composeAdaptive ρ.toJoint ρHat) (composeMultiAdaptive ρ F)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveJointDemux (adaptiveHybridSim mode C₀ S_D)) :=
  adaptiveComposeDummy_toJoint_execCut_of_cuts mode hC₀ (.of_erasing hρE) (.of_erasing hρHatE)
    hparty hρ hSync child htnet fun Z₀ _ =>
      ⟨hρR.toJoint.replyCapOn_absorb dVρ subNet dVHat hρE mode C₀ Z₀,
        hρHatR.replyCapOn_router dVHat hρHatE mode C₀ _,
        ((hSR.adaptiveHybridSim mode C₀ party raw dVρ).liftRight
          (WordInterface.adaptiveParty party)).replyCapOn Z₀ ∅,
        hρR.toJoint.replyCapOn_absorb dVρ (jointSubBackPort m back)
          (adaptiveMultiViewDecoder m dV) hρE mode C₀ _,
        (AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded hFR).replyCapOn_router
          (adaptiveMultiViewDecoder m dV) rfl mode C₀ _⟩

/-- Library theorem (no cited result; not [CanettiRabin2003] Theorem 1): asymptotic
execution-capped adaptive JUC composition against every `AdaptiveProfile.steadyExecCut`-eligible
outer adversary over any control port `ctrl`, for `.erasing`, reachably reply-bounded `ρ`, `ρHat`,
`F.toProtocol`, and per-schedule `CorruptSync`, reachably reply-bounded dummy simulators (any
`tSub` with matching `network`, e.g. `AdaptiveProfile.execCut` or `AdaptiveProfile.all`). -/
theorem adaptiveCompose_toJoint_steady_execCut_of_erasing (ctrl : WordPort AdvQ AdvR)
    {tSub : AdaptiveProfile n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (Fin m → Option View)
      (AdaptiveNetQ n (SubSessionInput (Fin m) SubIn) NQ) (AdaptiveNetR SubOut NR ViewHat)}
    (htnet : tSub.network = WordPort.adaptiveNet (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV))
    (hdum : ∀ C₀ : ℕ → Finset (Fin n),
      ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))) →
      ∃ S₀, S₀.IsReachableReplyBounded (WordPort.adaptiveNet (jointSubPartyPort m n subIn)
            (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV))
          (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat) ∧
        S₀.CorruptSync mode C₀ (F.multiSession (Fin m)).toProtocol ∧
        AdaptiveWitness mode (jointSubPartyPort m n subIn)
          (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat)
          (AdaptiveProfile.execCut mode (jointSubPartyPort m n subIn) subNet dVHat
            (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat) ρHat)
          tSub ρHat (F.multiSession (Fin m)).toProtocol (adaptiveDummyAdversary C₀ NQ NR) S₀) :
    AdaptiveEmulatesOn mode party ctrl
      (AdaptiveProfile.steadyExecCut mode party (jointRealNetPort m n raw subIn subNet)
        (adaptiveHybridViewDecoder dVρ dVHat) ctrl (composeAdaptive ρ.toJoint ρHat))
      (AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back)
        (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV)) ctrl
        (composeMultiAdaptive ρ F))
      (composeAdaptive ρ.toJoint ρHat) (composeMultiAdaptive ρ F) :=
  (adaptiveEmulatesOn_steady_execCut_iff_dummy mode party (jointRealNetPort m n raw subIn subNet)
    (adaptiveHybridViewDecoder dVρ dVHat) (jointMultiNetPort m n raw subIn back)
    (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV))
    (composeAdaptive ρ.toJoint ρHat) (composeMultiAdaptive ρ F)).mpr
    (fun _ hC₀ => let ⟨S₀, hSR, hSync, w⟩ := hdum _ hC₀
      ⟨adaptiveJointDemux (adaptiveHybridSim mode _ S₀),
        adaptiveComposeDummy_toJoint_execCut_of_erasing mode hρE hρR hFR hparty hρ hρHatE hρHatR
          hC₀ hSR hSync w htnet⟩) AdvQ AdvR ctrl

end ErasingReal

section ConcreteSim

variable (hSD : S_D.IsPPT (WordPort.adaptiveNet (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV))
    (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat))
  (hSR : S_D.IsReachableReplyBounded (WordPort.adaptiveNet (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) (adaptiveMultiViewDecoder m dV))
    (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat))
  (hA : (AdaptiveProfile.steadyExecCut mode party (jointRealNetPort m n raw subIn subNet)
    (adaptiveHybridViewDecoder dVρ dVHat) control (composeAdaptive ρ.toJoint ρHat)).Eligible
    control A)
include hSD hSR hA

private theorem simOut_eligible_and_carry :
    let S_out := compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A
    let t := AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back)
      (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV)) control
      (composeMultiAdaptive ρ F)
    t.Eligible control S_out ∧ ∀ Z₀, (AdaptiveProfile.execCut mode party
        (jointRealNetPort m n raw subIn subNet) (adaptiveHybridViewDecoder dVρ dVHat) control
        (composeAdaptive ρ.toJoint ρHat)).Tests party control A Z₀ →
      t.Tests party control S_out Z₀ := by
  obtain ⟨_, hAinit, hAsteady⟩ := hA
  have hSj := (hSD.adaptiveHybridSim mode hAinit party raw dVρ).adaptiveJointDemux
  have hSjR := (hSR.adaptiveHybridSim mode A.initial party raw dVρ).adaptiveJointDemux
  exact ⟨⟨SteadyAdversaryAdmissible.isPPT_compSim hAsteady hSj, hAinit⟩,
    fun Z₀ ⟨hZ, capA, _⟩ => ⟨hZ, adaptiveAdversaryCap_compAdaptiveSim capA
      ((hSjR.liftRight (WordInterface.adaptiveParty party)).replyCapOn _ ∅),
      adaptiveProtocolCap_composeMultiAdaptive_of_erasing mode dVρ dV hρE hρR hFR _ Z₀⟩⟩

/-- Library theorem (no cited result; not [CanettiRabin2003] Theorem 1): exact factor-`1` concrete
computational `AdaptiveProfile.execCut` reduction on `Computational.sampled` under `CorruptSync`
(no call-budget hypotheses, no `m` factor). Certifies `execCut` eligibility and tester carry for
`S_out`, `execCut` admission of `adaptiveInnerTester mode ρ.toJoint A Z₀`, and exact
`Game.advantage` equality on `sampled` for every `Sampler` and `κ` (subsuming `WithinAuxLen`). -/
theorem adaptiveCompose_toJoint_execCut_sampled_of_corruptSync
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw (WordPort.party (n := n) subIn) dVρ)
    (hρHatE : ρHat.memory = .erasing)
    (hρHatR : ρHat.IsReachableReplyBounded (jointSubPartyPort m n subIn) subNet encVHat)
    (hSync : S_D.CorruptSync mode A.initial (F.multiSession (Fin m)).toProtocol) :
    let sub := jointSubPartyPort m n subIn
    let subCtrl := WordPort.adaptiveNet sub subNet dVHat
    let p := AdaptiveProfile.execCut mode party (jointRealNetPort m n raw subIn subNet)
      (adaptiveHybridViewDecoder dVρ dVHat) control (composeAdaptive ρ.toJoint ρHat)
    let t := AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back)
      (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV)) control
      (composeMultiAdaptive ρ F)
    let S_out := compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A
    t.Eligible control S_out ∧ ∀ Z₀, p.Tests party control A Z₀ →
      t.Tests party control S_out Z₀ ∧
      (AdaptiveProfile.execCut mode sub subNet dVHat subCtrl ρHat).Tests sub subCtrl
        (adaptiveDummyAdversary A.initial NQ NR) (adaptiveInnerTester mode ρ.toJoint A Z₀) ∧
      ∀ (draw : Sampler) (κ : ℕ),
        Game.advantage (sampled (adaptiveExec mode (composeAdaptive ρ.toJoint ρHat) A Z₀) draw κ)
            (sampled (adaptiveExec mode (composeMultiAdaptive ρ F) S_out Z₀) draw κ) =
          Game.advantage
            (sampled (adaptiveExec mode ρHat (adaptiveDummyAdversary A.initial NQ NR)
              (adaptiveInnerTester mode ρ.toJoint A Z₀)) draw κ)
            (sampled (adaptiveExec mode (F.multiSession (Fin m)).toProtocol S_D
              (adaptiveInnerTester mode ρ.toJoint A Z₀)) draw κ) := by
  obtain ⟨helig, hcarry⟩ := simOut_eligible_and_carry mode hρE hρR hFR hSD hSR hA
  obtain ⟨hAppt, hAinit, _⟩ := hA
  refine ⟨helig, fun Z₀ hz => ⟨hcarry Z₀ hz, ?_, fun draw κ => ?_⟩⟩
  · obtain ⟨hZ, capA, _⟩ := hz
    exact ⟨adaptiveInnerTester_ppt_of_cuts mode dVHat hρ.toJoint hparty hAppt hAinit hZ capA
        (hρR.toJoint.replyCapOn_absorb dVρ subNet dVHat hρE mode A.initial _),
      adaptiveAdversaryCap_dummy _ _ A.initial _,
      hρHatR.replyCapOn_router dVHat hρHatE mode A.initial _⟩
  · have hL (z : List Bool) :
        (adaptiveExec mode (composeAdaptive ρ.toJoint ρHat) A Z₀ κ z).eval =
          (adaptiveExec mode ρHat (adaptiveDummyAdversary A.initial NQ NR)
            (adaptiveInnerTester mode ρ.toJoint A Z₀) κ z).eval := by
      rw [adaptiveExec_eq_adaptiveExec_dummy, adaptiveExec_compose_dummy mode A.initial ρ.toJoint
        ρHat (.of_erasing hρE) (.of_erasing hρHatE)]
    have hR (z : List Bool) : (adaptiveExec mode (composeMultiAdaptive ρ F)
          (compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A)
          Z₀ κ z).eval = (adaptiveExec mode (F.multiSession (Fin m)).toProtocol S_D
            (adaptiveInnerTester mode ρ.toJoint A Z₀) κ z).eval := by
      rw [eval_adaptiveExec_composeMulti_simOut, adaptiveExec_compAdaptiveSim,
        eval_adaptiveExec_compose_sim_of_corruptSync mode A.initial ρ.toJoint
          (F.multiSession (Fin m)).toProtocol (.of_erasing hρE)
          (F.multiSession (Fin m)).toProtocol_viewStable S_D hSync]
    simp only [sampled, hL, hR]

/-- Library theorem (no cited result; not [CanettiRabin2003] Theorem 1): concrete factor-`1`
information-theoretic (query-bounded) adaptive JUC composition **without `CorruptSync`**, pairing
the statistical `AdaptiveEnvWithin` realization `hReal` (via
`composeAdaptive_toJoint_indistinguishableWithin`, not a computational `IndistinguishableWithin`
bound; `#5285`) with `AdaptiveProfile.execCut` eligibility, call budget
`adaptiveCompSimBound (qD κ + 1) (qA κ)`, and tester carry for `S_out`. Needs neither `ρ.IsPPT`,
party-index decoding, nor `ρHat` erasure/reply-boundedness. -/
theorem adaptiveCompose_toJoint_execCut_within_of_calls
    {qρ qD qA : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0} (hρHat_view : ρHat.ViewStableOnCorrupt)
    (hρB : ∀ κ, (ρ.machine κ).IsBounded (qρ κ)) (hSD_B : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hAB : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode ρHat (adaptiveDummyAdversary A.initial NQ NR))
      (adaptiveWorld mode (F.multiSession (Fin m)).toProtocol S_D) AdaptiveEnvWithin ε_joint) :
    let p := AdaptiveProfile.execCut mode party (jointRealNetPort m n raw subIn subNet)
      (adaptiveHybridViewDecoder dVρ dVHat) control (composeAdaptive ρ.toJoint ρHat)
    let t := AdaptiveProfile.execCut mode party (jointMultiNetPort m n raw subIn back)
      (adaptiveHybridViewDecoder dVρ (adaptiveMultiViewDecoder m dV)) control
      (composeMultiAdaptive ρ F)
    let S_out := compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A
    t.Eligible control S_out ∧
      (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      (∀ Z₀, p.Tests party control A Z₀ → t.Tests party control S_out Z₀) ∧
      Game.IndistinguishableWithin (adaptiveWorld mode (composeAdaptive ρ.toJoint ρHat) A)
        (adaptiveWorld mode (composeMultiAdaptive ρ F) S_out) AdaptiveEnvWithin
        (fun κ qZ =>
          ε_joint κ (absorbAdaptiveCheckBound (adaptiveAbsorbBound qZ (qA κ)) (qρ κ))) :=
  let ⟨helig, hcarry⟩ := simOut_eligible_and_carry mode hρE hρR hFR hSD hSR hA
  let ⟨hSB, hInd⟩ := composeAdaptive_toJoint_indistinguishableWithin A (.of_erasing hρE)
    hρHat_view hρB hSD_B hAB hReal
  ⟨helig, hSB, hcarry, hInd⟩

end ConcreteSim
end ErasingIdeal

/-! ### 3. Closed untruncated `IsPPT encBool` execution laws -/

/-- Library theorem (no cited result): closed untruncated `IsPPT encBool` output laws for both
`composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol` (with `A₀`) and
`composeMultiAdaptive ρ F` (with `adaptiveJointDemux A₀`) from reachable reply cuts, via
`AdaptiveIdealFunctionality.multiSession_isPPT` (no `Machine.comp` certificate, no steadiness on
`ρ` or `A₀`, no global reply bound on `F`; substitute `adaptiveJointMux B` with
`adaptiveJointDemux_adaptiveJointMux` for arbitrary `composeMultiAdaptive` adversaries). -/
theorem isPPT_adaptiveExec_compose_toJoint_multiSession_of_cuts (mode : CorruptionMode)
    {A₀ : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR}
    (hρ_view : ρ.ViewStableOnCorrupt)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw (WordPort.party (n := n) subIn) dVρ)
    (hF : F.toProtocol.IsPPT (WordPort.party (n := n) subIn) back dV)
    (hA : A₀.IsPPT (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) dVρ (adaptiveMultiViewDecoder m dV)) control)
    (hAinit : ComputableInPolyTime A₀.initial encUnary (encFinite (Finset (Fin n))))
    (hZ : Z.IsPPT party control)
    (capA : AdaptiveAdversaryCap party (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) dVρ (adaptiveMultiViewDecoder m dV)) control A₀ Z)
    (capρ : AdaptiveParentCap mode A₀.initial ρ.toJoint party raw (jointSubPartyPort m n subIn)
      (jointSubBackPort m back) dVρ (adaptiveMultiViewDecoder m dV)
      (absorbAdaptiveAdversary A₀ Z))
    (capF : AdaptiveProtocolCap mode (jointSubPartyPort m n subIn) (jointSubBackPort m back)
      (adaptiveMultiViewDecoder m dV) (F.multiSession (Fin m)).toProtocol
      (adaptiveDummyAdversary A₀.initial _ _) (adaptiveInnerTester mode ρ.toJoint A₀ Z)) :
    IsPPT encBool (fun κ z =>
        adaptiveExec mode (composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol)
          A₀ Z κ z) ∧
      IsPPT encBool (fun κ z =>
        adaptiveExec mode (composeMultiAdaptive ρ F) (adaptiveJointDemux A₀) Z κ z) := by
  have hJ := isPPT_adaptiveExec_composeAdaptive_of_cuts mode hρ_view.toJoint
    (F.multiSession (Fin m)).toProtocol_viewStable hparty
    (WordPort.computable_partyIndex (subSessionInputPort (WordPort.finDecoder m) subIn))
    hρ.toJoint (AdaptiveIdealFunctionality.multiSession_isPPT hF) hA hAinit hZ capA capρ capF
  exact ⟨hJ, hJ.congr (eval_adaptiveExec_compose_toJoint_multiSession mode ρ F A₀ Z)⟩

/-- Library theorem (no cited result): closed untruncated `IsPPT encBool` output law for the
composed ideal execution `composeMultiAdaptive ρ F` against
`compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A` under `CorruptSync`
and reachable reply cuts, with no `Machine.comp` certificate and no steadiness on `ρ` or `A`. -/
theorem isPPT_adaptiveExec_composeMultiAdaptive_sim_of_cuts (mode : CorruptionMode)
    (hρ_view : ρ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial (F.multiSession (Fin m)).toProtocol)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party raw (WordPort.party (n := n) subIn) dVρ)
    (hF : F.toProtocol.IsPPT (WordPort.party (n := n) subIn) back dV)
    (hS : S_D.IsPPT (WordPort.adaptiveNet (jointSubPartyPort m n subIn) (jointSubBackPort m back)
        (adaptiveMultiViewDecoder m dV))
      (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat))
    (hA : A.IsPPT (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat)
      control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hZ : Z.IsPPT party control)
    (capA : AdaptiveAdversaryCap party
      (adaptiveOuterNetPort party raw (jointSubPartyPort m n subIn) subNet dVρ dVHat) control A Z)
    (capρ : AdaptiveParentCap mode A.initial ρ.toJoint party raw (jointSubPartyPort m n subIn)
      subNet dVρ dVHat (absorbAdaptiveAdversary A Z))
    (capS : AdaptiveExecCap mode (jointSubPartyPort m n subIn) (jointSubBackPort m back)
      (adaptiveMultiViewDecoder m dV)
      (WordPort.adaptiveNet (jointSubPartyPort m n subIn) subNet dVHat)
      (F.multiSession (Fin m)).toProtocol S_D (adaptiveInnerTester mode ρ.toJoint A Z)) :
    IsPPT encBool (fun κ z => adaptiveExec mode (composeMultiAdaptive ρ F)
      (compAdaptiveSim (adaptiveJointDemux (adaptiveHybridSim mode A.initial S_D)) A) Z κ z) :=
  (isPPT_adaptiveExec_composeAdaptive_sim_of_cuts mode hρ_view.toJoint
    (F.multiSession (Fin m)).toProtocol_viewStable hSync hparty
    (WordPort.computable_partyIndex (subSessionInputPort (WordPort.finDecoder m) subIn))
    hρ.toJoint (AdaptiveIdealFunctionality.multiSession_isPPT hF) hS hA hAinit hZ capA capρ
    capS).congr fun κ z => (eval_adaptiveExec_composeMulti_simOut mode κ z).symm

end Compose

end Cslib.Crypto.Protocols.UC.Computational
