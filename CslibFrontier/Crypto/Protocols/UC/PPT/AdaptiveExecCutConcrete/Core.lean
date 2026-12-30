/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReplyCaps
public import CslibFrontier.Crypto.Protocols.UC.RuntimeRunFits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveHybridSim
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Core runtime-budget and concrete profile layer for execution-capped adaptive UC

Original library infrastructure (no cited theorem),
providing the shared concrete profiles, reachable reply-bound closures, bounded-state strict-PPT
simulator wrapper, and finite-control `RuntimeBudget` bridge underlying
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCutConcrete`.

## Model and scope

Lives in this library's fixed-`n`-party, single-session, pull-only, word-port snapshot
adaptive-corruption UC model (`adaptiveExec`, `adaptiveRouter`, `CorruptionMode`, `PartyMemory`).
No equivalence is claimed to Canetti's ITM UC model or Section 7.1.1 write-once non-erasing storage
and coin exposure ([Canetti2020]). `WithinAdaptiveRuntime` and `AdaptiveConcreteProfile.ofRuntime`
reuse `RuntimeBudget` and bound only `(Z, draw)` (not `A`), matching `ConcreteProfile.ofRuntime`.

## Main definitions

All definitions live in `Cslib.Crypto.Protocols.UC` (and `.Computational`):
* `AdaptiveAdversary.HasBoundedStatePPT`: strict-PPT certificate with poly-bounded state capacity.
* `AdaptiveProfile.withAdversary`, `AdaptiveExecReplyBoundedOn`: profile refinement and reply bound.
* `AdaptiveConcreteProfile`, `AdaptiveConcreteWitness`, `AdaptiveConcreteEmulates`: machine-
  polymorphic concrete adaptive UC profiles, designated witnesses, and emulation.
* `WithinAdaptiveEnvControlTime`, `WithinAdaptiveRuntime`, `AdaptiveConcreteProfile.ofRuntime`,
  `.execCutRuntime`: finite-control `RuntimeBudget` admissibility and runtime-indexed profile lifts.

## Main results

* `AdaptiveAdversary.IsReachableReplyBounded.compAdaptiveSim`,
  `AdaptiveHybridProtocol.IsReachableReplyBounded.composeAdaptive`: reachable reply-bound closure
  under `compAdaptiveSim` and `composeAdaptive`.
* `AdaptiveExecReplyBoundedOn.of_erasing_reachable`, `.of_erasing_repliesWithin`: polynomial
  execution-boundary reply schedules from reachable bounds and `Machine.RepliesWithin`.
* `AdaptiveConcreteWitness.refl`, `.mono`, `.trans`, `.not_of_lt`, `.toAdaptiveWitness`,
  `AdaptiveConcreteEmulates.refl`, `.mono`, `.trans`, `AdaptiveBoundedEmulation.refl`, `.trans`:
  concrete algebra and asymptotic recovery.
* `exists_adaptivePolyRuntimeSchedule`, `adaptiveExec_eq_queryBounded_of_withinEnv`,
  `close_of_adaptiveExecCap_ind`, `AdaptiveConcreteWitness.of_adaptiveEnvWithin_runtime`,
  `adaptiveWitness_execCut_of_adaptiveEnvWithin`, `AdaptiveBoundedEmulation.of_runtime`:
  finite-control `RuntimeBudget` extraction and call-bounded-to-`execCut` bridges.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 4.3 and 7.1.1: model context only.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security reductions and resource mapping.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Reachable reply-bound closure and bounded-state adaptive simulators -/

section ReachableClosure

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ NQ NR V Q R : Type}

private theorem mem_supportWith_runFrom_of_inv {ιI ιJ α : Type} {I : ιI → Type}
    {J : ιJ → Type} (D : Machine I J) (iI : WordInterface I) (iJ : WordInterface J)
    {bI bJ : ℕ} (inv : D.State → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ OracleComp.support (ProbOracleComp.lowerWith iI bI
        ((D.handle q).run s)), (iJ.reply q x.1).length ≤ bJ ∧ inv x.2)
    (prog : ProbOracleComp J α) {s : D.State} (hs : inv s) {y : α × D.State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI bI (D.runFrom prog s))) :
    y.1 ∈ OracleComp.supportWith (iJ.fittingReplies bJ) prog ∧ inv y.2 := by
  induction prog using ProbOracleComp.induction generalizing s y with
  | pure a =>
    supp_cases hy [Machine.runFrom_pure, ProbOracleComp.lowerWith_pure]
    exact ⟨rfl, hs⟩
  | sample_bind k cont ih =>
    supp_cases hy [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] with ⟨u, _, hrest⟩
    obtain ⟨ha, hs'⟩ := ih u hs hrest
    refine ⟨OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨u, ?_, ha⟩, hs'⟩
    change u ∈ OracleComp.supportWith (iJ.fittingReplies bJ) (OracleComp.query (Sum.inl k))
    rw [OracleComp.supportWith_query]
    trivial
  | query_bind q cont ih =>
    supp_cases hy [Machine.runFrom_bind, Machine.runFrom_query,
      ProbOracleComp.lowerWith_bind] with ⟨⟨r, s₁⟩, hr, hrest⟩
    obtain ⟨hlen, hs₁⟩ := hstep q s hs (r, s₁) hr
    obtain ⟨ha, hs'⟩ := ih r hs₁ hrest
    refine ⟨OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨r, ?_, ha⟩, hs'⟩
    rw [ProbOracleComp.supportWith_query]
    exact hlen

private theorem mem_support_lowerWith_runFrom_of_inv {ιI ιJ α : Type} {I : ιI → Type}
    {J : ιJ → Type} (D : Machine I J) (iI : WordInterface I) (iJ : WordInterface J)
    {bI bJ : ℕ} (inv : D.State → Prop)
    (hstep : ∀ q s, inv s → ∀ x ∈ OracleComp.support (ProbOracleComp.lowerWith iI bI
        ((D.handle q).run s)), (iJ.reply q x.1).length ≤ bJ ∧ inv x.2)
    (prog : ProbOracleComp J α) {s : D.State} (hs : inv s) {y : α × D.State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI bI (D.runFrom prog s))) :
    y.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ bJ prog) ∧ inv y.2 := by
  obtain ⟨ha, hs'⟩ := mem_supportWith_runFrom_of_inv D iI iJ inv hstep prog hs hy
  refine ⟨?_, hs'⟩
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.support,
    OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun
    | .inl _ => fun _ _ => by simp [ProbOracleComp.support_sample, PMF.uniformOfFintype_apply]
    | .inr q => fun r hr => by
      simpa only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query] using
        iJ.mem_support_lowerWith_query q r bJ hr) _ ha

private theorem polyBounded_withCap {n : ℕ} {b : PPTParam n → ℕ}
    (hb : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam n p).length) b) :
    Turing.MultiTapeTM.PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => (encPPTParam n (p.withCap (b p))).length) := by
  have hsec : Turing.MultiTapeTM.PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => p.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun p : PPTParam n => p.secParam)
        (encPPTParam n) encUnary).polyBounded_length
  refine (show Turing.MultiTapeTM.PolyBounded (fun p : PPTParam n => (encPPTParam n p).length)
      (fun p => 2 * p.secParam + 2 * b p + Nat.card (Finset (Fin n)) + 2) by
    growth_poly [hsec, hb]).mono fun p => ?_
  have hcor := length_encFinite_lt p.corrupted
  enc_len [encPPTParam_apply, encPPTParamFields, PPTParam.withCap]

/-- Sequential composition of two `Machine.IsReachableReplyBounded` families preserves
`Machine.IsReachableReplyBounded` by feeding the callee's bound into the caller's reply cap. -/
private theorem Machine.IsReachableReplyBounded.comp {n : ℕ} {ιI ιJ ιE : Type} {I : ιI → Type}
    {J : ιJ → Type} {E : ιE → Type} {iI : WordInterface I} {iJ : WordInterface J}
    {iE : WordInterface E} {A : ℕ → Finset (Fin n) → Machine J E}
    {D : ℕ → Finset (Fin n) → Machine I J}
    (hA : Machine.IsReachableReplyBounded A iJ iE)
    (hD : Machine.IsReachableReplyBounded D iI iJ) :
    Machine.IsReachableReplyBounded (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  obtain ⟨bA, invA, hbA, hinitA, hstepA⟩ := hA
  obtain ⟨bD, invD, hbD, hinitD, hstepD⟩ := hD
  refine ⟨fun p => bA (p.withCap (bD p)), fun p s => invA (p.withCap (bD p)) s.1 ∧ invD p s.2,
    hbA.comp (polyBounded_withCap hbD), fun p s hs => ?_, fun p q ⟨sA, sD⟩ ⟨hsA, hsD⟩ x hx => ?_⟩
  · supp_cases hs [Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with
      ⟨sD, hsD, sA, hsA, rfl⟩
    exact ⟨hinitA (p.withCap (bD p)) sA hsA, hinitD p sD hsD⟩
  · change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
      (Equiv.prodAssoc _ _ _ <$> (D p.secParam p.corrupted).runFrom
        (((A p.secParam p.corrupted).handle q).run sA) sD)) at hx
    rw [ProbOracleComp.lowerWith_map] at hx
    obtain ⟨⟨⟨r, sA'⟩, sD'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    obtain ⟨hr, hsD'⟩ := mem_support_lowerWith_runFrom_of_inv (D p.secParam p.corrupted) iI iJ
      (invD p) (hstepD p) _ hsD hy
    obtain ⟨hlen, hsA'⟩ := hstepA (p.withCap (bD p)) q sA hsA (r, sA') hr
    exact ⟨hlen, hsA', hsD'⟩

/-- `compAdaptiveSim` preserves `AdaptiveAdversary.IsReachableReplyBounded`. -/
theorem AdaptiveAdversary.IsReachableReplyBounded.compAdaptiveSim
    {net₁ : WordPort (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    {net₂ : WordPort (AdaptiveNetQ n I N₂) (AdaptiveNetR O R₂ V₂)} {control : WordPort Q R}
    {S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    {A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R}
    (hS : S_D.IsReachableReplyBounded net₂ net₁) (hA : A.IsReachableReplyBounded net₁ control) :
    (UC.compAdaptiveSim S_D A).IsReachableReplyBounded net₂ control :=
  Machine.IsReachableReplyBounded.comp hA hS

private theorem subPartyMachine_step_inv {n κ b bσ : ℕ} {SubIn SubOut NQ NR View₁ : Type}
    {sub : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {σ : AdaptiveProtocol n SubIn SubOut NQ NR View₁} {invσ : (σ.machine κ).State → Prop}
    (hstep : ∀ q s, invσ s → ∀ x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty
        b (((σ.machine κ).handle q).run s)),
      ((WordInterface.protocol sub nq).reply q x.1).length ≤ bσ ∧ invσ x.2)
    (q : Fin n × SubIn) (s : (subPartyMachine σ κ).State) (hs : invσ s.inner)
    {x : Option SubOut × (subPartyMachine σ κ).State}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((subPartyMachine σ κ).handle q).run s))) :
    ((WordInterface.net sub).reply q x.1).length ≤ max bσ (sub.reply none).length ∧
      invσ x.2.inner := by
  dsimp only [subPartyMachine, StateT.run] at hx
  split_ifs at hx
  · supp_cases hx [ProbOracleComp.lowerWith_pure]
    exact ⟨le_max_right _ _, hs⟩
  · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
      ⟨y, hy, rfl, rfl⟩
    obtain ⟨hl, hi⟩ := hstep (.inl (q.1, q.2)) s.inner hs y hy
    exact ⟨hl.trans (le_max_left _ _), hi⟩

private theorem length_hybridView_erasing_le {Vρ V₁ : Type} {encVρ : Vρ ↪ List Bool}
    {encV₁ : V₁ ↪ List Bool} {vρ : Vρ} {v₁ : V₁} {bρ b₁ : ℕ}
    (hρ : (encVρ vρ).length ≤ bρ) (h₁ : (encV₁ v₁).length ≤ b₁) :
    (encAdaptiveHybridView Vρ V₁ encVρ encV₁ ⟨⟨vρ, none⟩, ⟨v₁, none⟩⟩).length ≤
      4 * bρ + 2 * b₁ + 8 := by
  have r₁ := length_erasing_corruptionReport_le vρ hρ
  have r₂ := length_erasing_corruptionReport_le v₁ h₁
  change (encProd (encCorruptionReport Vρ encVρ) (encCorruptionReport V₁ encV₁)
    (⟨vρ, none⟩, ⟨v₁, none⟩)).length ≤ _
  enc_len

/-- Composing two `.erasing`, reachably reply-bounded adaptive components preserves
`AdaptiveProtocol.IsReachableReplyBounded`. -/
theorem AdaptiveHybridProtocol.IsReachableReplyBounded.composeAdaptive {n : ℕ}
    {I O N B J K Vρ NQ NR V₁ : Type}
    {ρ : AdaptiveHybridProtocol n I O N B J K Vρ} {σ : AdaptiveProtocol n J K NQ NR V₁}
    {party : WordPort (Fin n × I) (Option O)} {raw : WordPort N B}
    {sub : WordPort (Fin n × J) (Option K)} {nq : WordPort NQ NR}
    {encVρ : Vρ ↪ List Bool} {encV₁ : V₁ ↪ List Bool}
    (hρ : ρ.IsReachableReplyBounded party raw sub encVρ) (hρE : ρ.memory = .erasing)
    (hσ : σ.IsReachableReplyBounded sub nq encV₁) (hσE : σ.memory = .erasing) :
    (UC.composeAdaptive ρ σ).IsReachableReplyBounded party
      (WordPort.sum raw (WordPort.sum sub nq)) (encAdaptiveHybridView Vρ V₁ encVρ encV₁) := by
  obtain ⟨bρ, invρ, hbρ, hinitρ, hcorρ, hviewρ, hstepρ⟩ := hρ
  obtain ⟨bσ, invσ, hbσ, hinitσ, hcorσ, hviewσ, hstepσ⟩ := hσ
  let capS (p : PPTParam 0) := max (bσ p) (sub.reply none).length
  let qP (p : PPTParam 0) := p.withCap (capS p)
  have hcapS : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam 0 p).length) capS :=
    (hbσ.add (.const _)).mono fun p => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hqP : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam 0 p).length)
      (fun p => bρ (qP p)) := hbρ.comp (polyBounded_withCap hcapS)
  refine ⟨fun p => 4 * bρ (qP p) + 2 * bσ p + (sub.reply none).length + 10,
    fun p s => invρ (qP p) s.outer.inner ∧ invσ p s.sub.inner, by growth_poly [hqP, hbσ],
    fun p s hs => ?_, fun p i s ⟨ho, hu⟩ => ?_, fun p i s ⟨ho, hu⟩ => ?_,
    fun p q s ⟨ho, hu⟩ x hx => ?_⟩
  · supp_cases hs [UC.composeAdaptive, ProbComp.eval_bind, ProbComp.eval_pure] with
      ⟨sσ, hsσ, sρ, hsρ, rfl⟩
    exact ⟨hinitρ (qP p) sρ hsρ, hinitσ p sσ hsσ⟩
  · dsimp only [UC.composeAdaptive]
    constructor <;> split_ifs
    · exact ho
    · exact hcorρ (qP p) i s.outer.inner ho
    · exact hu
    · exact hcorσ p i s.sub.inner hu
  · dsimp only [UC.composeAdaptive, AdaptiveHybridProtocol.corruptionReport,
      AdaptiveProtocol.corruptionReport]
    rw [ite_eq_right (by simp [hρE]), ite_eq_right (by simp [hσE])]
    exact (length_hybridView_erasing_le (hviewρ (qP p) i _ ho) (hviewσ p i _ hu)).trans (by omega)
  · have hrun (q' : (Fin n × I) ⊕ N) {r} {so su}
        (hy : ((r, so), su) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty
          p.replyBound ((subPartyMachine σ p.secParam).runFrom
            (((ρ.machine p.secParam).handle q').run s.outer.inner) s.sub))) :
        ((WordInterface.protocol party raw).reply q' r).length ≤ bρ (qP p) ∧
          invρ (qP p) so ∧ invσ p su.inner :=
      let ⟨hr, hs'⟩ := mem_support_lowerWith_runFrom_of_inv (subPartyMachine σ p.secParam)
        WordInterface.empty (WordInterface.net sub) (fun t => invσ p t.inner)
        (fun qs st hst _ h => subPartyMachine_step_inv (hstepσ p) qs st hst h) _ hu hy
      let ⟨hl, ho'⟩ := hstepρ (qP p) q' s.outer.inner ho (r, so) hr
      ⟨hl, ho', hs'⟩
    dsimp only
    rcases q with ⟨i, ix⟩ | (qO | (⟨j, jx⟩ | sq)) <;>
      dsimp only [UC.composeAdaptive, StateT.run] at hx
    · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨⟨⟨r, so⟩, su⟩, hy, rfl, rfl⟩
      obtain ⟨hl, ho', hu'⟩ := hrun (.inl (i, ix)) hy
      exact ⟨hl.trans (by omega), ho', hu'⟩
    · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨⟨⟨r, so⟩, su⟩, hy, rfl, rfl⟩
      obtain ⟨hl, ho', hu'⟩ := hrun (.inr qO) hy
      exact ⟨(Nat.add_le_add_right hl 1).trans (by omega), ho', hu'⟩
    · split_ifs at hx
      · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
          ⟨y, hy, rfl, rfl⟩
        obtain ⟨hl, hu'⟩ := hstepσ p (.inl (j, jx)) s.sub.inner hu y hy
        exact ⟨(Nat.add_le_add_right hl 2).trans (by omega), ho, hu'⟩
      · supp_cases hx [ProbOracleComp.lowerWith_pure]
        exact ⟨show (sub.reply none).length + 2 ≤ _ by omega, ho, hu⟩
    · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨y, hy, rfl, rfl⟩
      obtain ⟨hl, hu'⟩ := hstepσ p (.inr sq) s.sub.inner hu y hy
      exact ⟨(Nat.add_le_add_right hl 2).trans (by omega), ho, hu'⟩

/-- An `AdaptiveAdversary` admits a strict-PPT certificate whose encoded-state length stays within
a polynomially bounded capacity `B p` across every `replyBound`-lowered activation. -/
@[expose] def AdaptiveAdversary.HasBoundedStatePPT (S : AdaptiveAdversary n I O NQ NR V Q R)
    (net : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR V)) (adv : WordPort Q R) : Prop :=
  ∃ (cert : PPTCertificate (n := 0) (fun κ _ => S.machine κ)
      (WordInterface.net net) (WordInterface.net adv)) (B : PPTParam 0 → ℕ),
    Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam 0 p).length) B ∧
    ∀ (p : PPTParam 0) q s (y : R × (S.machine p.secParam).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net net) p.replyBound
        (((S.machine p.secParam).handle q).run s)) →
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((cert.codec p.secParam p.corrupted).enc s).length

/-- Every bounded-state strict-PPT adaptive adversary is strict PPT. -/
theorem AdaptiveAdversary.HasBoundedStatePPT.isPPT {S : AdaptiveAdversary n I O NQ NR V Q R}
    {net : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR V)} {adv : WordPort Q R}
    (h : S.HasBoundedStatePPT net adv) : S.IsPPT net adv :=
  let ⟨cert, _⟩ := h
  ⟨cert⟩

/-- Every strict-PPT adaptive adversary with subsingleton state has bounded state capacity `0`. -/
theorem AdaptiveAdversary.HasBoundedStatePPT.of_subsingleton
    {S : AdaptiveAdversary n I O NQ NR V Q R}
    {net : WordPort (AdaptiveNetQ n I NQ) (AdaptiveNetR O NR V)} {adv : WordPort Q R}
    (hS : S.IsPPT net adv) (hsub : ∀ κ, Subsingleton (S.machine κ).State) :
    S.HasBoundedStatePPT net adv :=
  let ⟨cert⟩ := hS
  ⟨cert, fun _ => 0, .const 0, fun p _ s y _ => by
    rw [(hsub p.secParam).elim y.2 s]
    exact le_max_right _ _⟩

/-- `adaptiveHybridSim` preserves `AdaptiveAdversary.HasBoundedStatePPT` for every polynomial-time
computable initial corruption schedule `C₀`. -/
theorem AdaptiveAdversary.HasBoundedStatePPT.adaptiveHybridSim {N B J K Vρ : Type}
    {encVρ : Vρ ↪ List Bool} {encV₁ : V₁ ↪ List Bool} {encV₂ : V₂ ↪ List Bool}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (party : WordPort (Fin n × I) (Option O)) (raw : WordPort N B)
    {sub : WordPort (Fin n × J) (Option K)} {nq₁ : WordPort N₁ R₁} {nq₂ : WordPort N₂ R₂}
    (dVρ : Decoder encVρ) (dV₁ : Decoder encV₁) (dV₂ : Decoder encV₂)
    {S_D : AdaptiveAdversary n J K N₂ R₂ V₂ (AdaptiveNetQ n J N₁) (AdaptiveNetR K R₁ V₁)}
    (hS : S_D.HasBoundedStatePPT (WordPort.adaptiveNet sub nq₂ dV₂)
      (WordPort.adaptiveNet sub nq₁ dV₁)) :
    (UC.adaptiveHybridSim (In := I) (Out := O) (NetQ := N) (NetR := B) (Viewρ := Vρ)
      mode C₀ S_D).HasBoundedStatePPT
      (adaptiveOuterNetPort party raw sub nq₂ dVρ dV₂)
      (adaptiveOuterNetPort party raw sub nq₁ dVρ dV₁) :=
  let ⟨cert, B, hB, hst⟩ := hS
  exists_adaptiveHybridSim_cert_boundedState mode party raw hC₀ cert B hB hst

/-- Composing any strict-PPT outer adversary `A` on top of a globally reply-bounded, bounded-state
strict-PPT simulator `S_D` yields a strict-PPT simulator without steadiness on `A`. -/
theorem AdaptiveAdversary.HasBoundedStatePPT.isPPT_compAdaptiveSim
    {net₁ : WordPort (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    {net₂ : WordPort (AdaptiveNetQ n I N₂) (AdaptiveNetR O R₂ V₂)} {control : WordPort Q R}
    {S_D : AdaptiveAdversary n I O N₂ R₂ V₂ (AdaptiveNetQ n I N₁) (AdaptiveNetR O R₁ V₁)}
    {A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R}
    (hS : S_D.HasBoundedStatePPT net₂ net₁)
    (hSR : Machine.IsReplyBounded (n := 0) (fun κ _ => S_D.machine κ)
      (WordInterface.net net₂) (WordInterface.net net₁))
    (hA : A.IsPPT net₁ control) :
    (UC.compAdaptiveSim S_D A).IsPPT net₂ control :=
  let ⟨a⟩ := hA
  let ⟨d, B, hB, hst⟩ := hS
  a.isPPT_comp_of_replyBounded_boundedState d hSR B hB hst

end ReachableClosure

namespace Computational

/-- Refine an `AdaptiveProfile` by conjoining an extra adversary predicate. -/
@[expose] def AdaptiveProfile.withAdversary {n : ℕ} {I O NQ NR V Q R : Type}
    (p : AdaptiveProfile n I O NQ NR V Q R)
    (P : AdaptiveAdversary n I O NQ NR V Q R → Prop) : AdaptiveProfile n I O NQ NR V Q R :=
  { p with adversary := fun A => p.adversary A ∧ P A }

/-! ### 2. Execution-boundary reply bounds and concrete adaptive UC core -/

section ConcreteCore

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ N₃ R₃ V₃ NQ NR V Q R : Type}
  {Res₁ Res₂ Res₃ Res₁' Res₂' : Type*}
  {mode : CorruptionMode} {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {net₁ : WordPort N₁ R₁} {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {net₂ : WordPort N₂ R₂} {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {net₃ : WordPort N₃ R₃} {encV₃ : V₃ ↪ List Bool} {dV₃ : Decoder encV₃}
  {X : AdaptiveProtocol n I O N₁ R₁ V₁} {F : AdaptiveProtocol n I O N₂ R₂ V₂}
  {G : AdaptiveProtocol n I O N₃ R₃ V₃}
  {A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R} {S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R}
  {T : AdaptiveAdversary n I O N₃ R₃ V₃ Q R}

/-- Invariant-guarded encoded reply-length bound `≤ rc` on `adaptiveExecMachine mode X A κ` at
`WordInterface.adaptiveExec party control` (mirroring `ExecReplyBoundedOn`). -/
@[expose] def AdaptiveExecReplyBoundedOn (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
    (κ rc : ℕ) : Prop :=
  ∃ inv : (adaptiveExecMachine mode X A κ).State → Prop,
    (∀ s ∈ (adaptiveExecMachine mode X A κ).init.eval.support, inv s) ∧
    ∀ q s x, inv s →
      x ∈ (Machine.closeEval (((adaptiveExecMachine mode X A κ).handle q).run s)).support →
      ((WordInterface.adaptiveExec party control).reply q x.1).length ≤ rc ∧ inv x.2

/-- Monotonicity of `AdaptiveExecReplyBoundedOn` in the reply cap. -/
theorem AdaptiveExecReplyBoundedOn.mono {κ rc₁ rc₂ : ℕ}
    (h : AdaptiveExecReplyBoundedOn mode party control X A κ rc₁) (hle : rc₁ ≤ rc₂) :
    AdaptiveExecReplyBoundedOn mode party control X A κ rc₂ :=
  let ⟨inv, hi, hs⟩ := h
  ⟨inv, hi, fun q s x hinv hx => ⟨(hs q s x hinv hx).1.trans hle, (hs q s x hinv hx).2⟩⟩

private theorem polyBounded_eval_zero {b : PPTParam 0 → ℕ}
    (hb : Turing.MultiTapeTM.PolyBounded (fun p => (encPPTParam 0 p).length) b) :
    PolynomiallyBounded fun κ => b ⟨κ, 0, ∅⟩ := by
  have hp0 : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, ∅⟩ : PPTParam 0))
      encUnary (encPPTParam 0) := by realize_ppt
  obtain ⟨c, d, h⟩ := (hb.comp hp0.polyBounded_length).exists_le
  exact Cslib.polynomiallyBounded_iff_le.mpr ⟨c, d, fun κ => by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using h κ⟩

/-- Assemble a polynomially bounded `AdaptiveExecReplyBoundedOn` schedule from an `.erasing`,
reachably reply-bounded protocol and a reachably reply-bounded adversary. -/
theorem AdaptiveExecReplyBoundedOn.of_erasing_reachable (dV₁ : Decoder encV₁)
    (hX : X.IsReachableReplyBounded party net₁ encV₁) (herasing : X.memory = .erasing)
    (hA : A.IsReachableReplyBounded (WordPort.adaptiveNet party net₁ dV₁) control) :
    ∃ cap : ℕ → ℕ, PolynomiallyBounded cap ∧
      ∀ mode κ, AdaptiveExecReplyBoundedOn mode party control X A κ (cap κ) := by
  obtain ⟨bR, hbR, hR⟩ := AdaptiveProtocol.IsReachableReplyBounded.adaptiveRouter dV₁ hX herasing
  obtain ⟨bA, invA, hbA, hinitA, hstepA⟩ := hA.liftRight (WordInterface.adaptiveParty party)
  refine ⟨fun κ => bA (PPTParam.withCap ⟨κ, 0, ∅⟩ (bR ⟨κ, 0, ∅⟩)),
    polyBounded_eval_zero (hbA.comp (polyBounded_withCap hbR)), fun mode κ => ?_⟩
  obtain ⟨invR, hinitR, hstepR⟩ := hR mode A.initial
  refine ⟨fun s => invA (PPTParam.withCap ⟨κ, 0, ∅⟩ (bR ⟨κ, 0, ∅⟩)) s.1 ∧ invR ⟨κ, 0, ∅⟩ s.2,
    fun s hs => ?_, fun q ⟨sA, sR⟩ x ⟨hsA, hsR⟩ hx => ?_⟩
  · supp_cases hs [adaptiveExecMachine, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with
      ⟨sR, hsR, sA, hsA, rfl⟩
    exact ⟨hinitA (PPTParam.withCap ⟨κ, 0, ∅⟩ (bR ⟨κ, 0, ∅⟩)) sA hsA, hinitR ⟨κ, 0, ∅⟩ sR hsR⟩
  · have hx' := mem_support_lowerWith_empty_of_mem_closeProgram 0 _ hx
    change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode X κ (A.initial κ)).runFrom
        (((liftAdaptiveAdversary (A.machine κ)).handle q).run sA) sR)) at hx'
    rw [ProbOracleComp.lowerWith_map] at hx'
    obtain ⟨⟨⟨r, sA'⟩, sR'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx'
    obtain ⟨hr, hsR'⟩ :=
      mem_support_lowerWith_runFrom_of_inv (adaptiveRouter mode X κ (A.initial κ))
        WordInterface.empty (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net₁ dV₁))
        (invR ⟨κ, 0, ∅⟩) (hstepR ⟨κ, 0, ∅⟩) _ hsR hy
    obtain ⟨hlen, hsA'⟩ :=
      hstepA (PPTParam.withCap ⟨κ, 0, ∅⟩ (bR ⟨κ, 0, ∅⟩)) q sA hsA (r, sA') hr
    exact ⟨hlen, hsA', hsR'⟩

/-- Derive a uniform `A`-independent `AdaptiveExecReplyBoundedOn` schedule from an `.erasing`,
reachably reply-bounded protocol `X` paired with any `Machine.RepliesWithin` adversary. -/
theorem AdaptiveExecReplyBoundedOn.of_erasing_repliesWithin (dV₁ : Decoder encV₁)
    (hX : X.IsReachableReplyBounded party net₁ encV₁) (herasing : X.memory = .erasing) :
    ∃ netCap : ℕ → ℕ, PolynomiallyBounded netCap ∧
      ∀ (mode : CorruptionMode) {AdvQ AdvR : Type} (ctrl : WordPort AdvQ AdvR)
        (A₀ : AdaptiveAdversary n I O N₁ R₁ V₁ AdvQ AdvR) {outCap : ℕ → ℕ},
        (∀ κ, netCap κ ≤ outCap κ) →
        Machine.RepliesWithin (n := 0) (fun κ _ => A₀.machine κ)
          (WordInterface.net (WordPort.adaptiveNet party net₁ dV₁))
          (WordInterface.net ctrl) netCap outCap →
        ∀ κ, AdaptiveExecReplyBoundedOn mode party ctrl X A₀ κ (outCap κ) := by
  obtain ⟨bR, hbR, hR⟩ := AdaptiveProtocol.IsReachableReplyBounded.adaptiveRouter dV₁ hX herasing
  refine ⟨fun κ => bR ⟨κ, 0, ∅⟩, polyBounded_eval_zero hbR,
    fun mode {AdvQ AdvR} ctrl A₀ {outCap} hle hAR κ => ?_⟩
  obtain ⟨invR, hinitR, hstepR⟩ := hR mode A₀.initial
  refine ⟨fun s => invR ⟨κ, 0, ∅⟩ s.2, fun s hs => ?_, fun q ⟨sA, sR⟩ x hsR hx => ?_⟩
  · supp_cases hs [adaptiveExecMachine, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with
      ⟨sR, hsR, _, _, rfl⟩
    exact hinitR ⟨κ, 0, ∅⟩ sR hsR
  · have hx' := mem_support_lowerWith_empty_of_mem_closeProgram 0 _ hx
    change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode X κ (A₀.initial κ)).runFrom
        (((liftAdaptiveAdversary (A₀.machine κ)).handle q).run sA) sR)) at hx'
    rw [ProbOracleComp.lowerWith_map] at hx'
    obtain ⟨⟨⟨ry, sA'⟩, sR'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx'
    obtain ⟨hr, hsR'⟩ := mem_supportWith_runFrom_of_inv (adaptiveRouter mode X κ (A₀.initial κ))
      WordInterface.empty (WordInterface.adaptiveExec party (WordPort.adaptiveNet party net₁ dV₁))
      (invR ⟨κ, 0, ∅⟩) (hstepR ⟨κ, 0, ∅⟩) _ hsR hy
    rcases q with pq | aq
    · obtain ⟨r, hrr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp (by exact hr)
      rw [ProbOracleComp.supportWith_query] at hrr
      obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hret)
      exact ⟨hrr.trans (hle κ), hsR'⟩
    · refine ⟨hAR κ ∅ aq sA (ry, sA')
        (mem_supportWith_fittingReplies_of_interpret (fun _ _ hrr => ?_) hr), hsR'⟩
      rwa [ProbOracleComp.supportWith_query] at hrr

/-- Machine-model-polymorphic concrete adaptive UC profile indexed by `Res`. -/
structure AdaptiveConcreteProfile (n : ℕ) (I O NQ NR V Q R : Type) (Res : Type*) where
  /-- Admission condition on adaptive adversary/simulator families. -/
  adversary : AdaptiveAdversary n I O NQ NR V Q R → Prop
  /-- Resource-indexed admission condition on `(A, Z, draw)` at `(κ, r)`. -/
  tester : ℕ → Res → AdaptiveAdversary n I O NQ NR V Q R →
    AdaptiveEnvironment n I O Q R → Sampler → Prop

/-- Concrete designated adaptive simulation witness from `(X, A)` to `(F, S)` under `mode` with
cost transformer `Φ` and error `ε` (mirroring `ConcreteWitness`). -/
structure AdaptiveConcreteWitness (mode : CorruptionMode)
    (p : AdaptiveConcreteProfile n I O N₁ R₁ V₁ Q R Res₁)
    (t : AdaptiveConcreteProfile n I O N₂ R₂ V₂ Q R Res₂)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (F : AdaptiveProtocol n I O N₂ R₂ V₂)
    (A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R) (S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R)
    (Φ : ℕ → Res₁ → Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop where
  /-- The simulator is admitted by the ideal profile. -/
  eligible : t.adversary S
  /-- Every source test admitted at `(κ, r)` carries to `(κ, Φ κ r)`. -/
  carry : ∀ κ r Z draw, p.tester κ r A Z draw → t.tester κ (Φ κ r) S Z draw
  /-- Every source test admitted at `(κ, r)` has sampled advantage `≤ ε κ r`. -/
  bound : ∀ κ r Z draw, p.tester κ r A Z draw →
    Game.advantage (sampled (adaptiveExec mode X A Z) draw κ)
      (sampled (adaptiveExec mode F S Z) draw κ) ≤ ε κ r

/-- Concrete adaptive UC emulation with uniform cost transformer `Φ` and error surface `ε`. -/
@[expose] def AdaptiveConcreteEmulates (mode : CorruptionMode)
    (p : AdaptiveConcreteProfile n I O N₁ R₁ V₁ Q R Res₁)
    (t : AdaptiveConcreteProfile n I O N₂ R₂ V₂ Q R Res₂)
    (X : AdaptiveProtocol n I O N₁ R₁ V₁) (F : AdaptiveProtocol n I O N₂ R₂ V₂)
    (Φ : ℕ → Res₁ → Res₂) (ε : ℕ → Res₁ → ℝ≥0) : Prop :=
  ∀ A, p.adversary A → ∃ S, AdaptiveConcreteWitness mode p t X F A S Φ ε

section Algebra
variable {p : AdaptiveConcreteProfile n I O N₁ R₁ V₁ Q R Res₁}
  {t : AdaptiveConcreteProfile n I O N₂ R₂ V₂ Q R Res₂}
  {u : AdaptiveConcreteProfile n I O N₃ R₃ V₃ Q R Res₃}
  {p' : AdaptiveConcreteProfile n I O N₁ R₁ V₁ Q R Res₁'}
  {t' : AdaptiveConcreteProfile n I O N₂ R₂ V₂ Q R Res₂'}
  {Φ Φ₁ : ℕ → Res₁ → Res₂} {Φ₂ : ℕ → Res₂ → Res₃}
  {ε ε₁ : ℕ → Res₁ → ℝ≥0} {ε₂ : ℕ → Res₂ → ℝ≥0}

/-- Reflexivity of `AdaptiveConcreteWitness`. -/
theorem AdaptiveConcreteWitness.refl (hA : p.adversary A) :
    AdaptiveConcreteWitness mode p p X X A A (fun _ r => r) (fun _ _ => 0) :=
  ⟨hA, fun _ _ _ _ h => h, fun _ _ _ _ _ => by simp⟩

/-- Contravariant/covariant monotonicity of `AdaptiveConcreteWitness`. -/
theorem AdaptiveConcreteWitness.mono (w : AdaptiveConcreteWitness mode p t X F A S Φ ε)
    (mapIn : ℕ → Res₁' → Res₁) (Φ' : ℕ → Res₁' → Res₂') (ε' : ℕ → Res₁' → ℝ≥0)
    (htA : t.adversary S → t'.adversary S)
    (hpT : ∀ κ r Z draw, p'.tester κ r A Z draw → p.tester κ (mapIn κ r) A Z draw)
    (htT : ∀ κ r Z draw, p'.tester κ r A Z draw →
      t.tester κ (Φ κ (mapIn κ r)) S Z draw → t'.tester κ (Φ' κ r) S Z draw)
    (hε : ∀ κ r, ε κ (mapIn κ r) ≤ ε' κ r) :
    AdaptiveConcreteWitness mode p' t' X F A S Φ' ε' :=
  ⟨htA w.eligible,
    fun κ r Z draw h => htT κ r Z draw h (w.carry κ (mapIn κ r) Z draw (hpT κ r Z draw h)),
    fun κ r Z draw h => (w.bound κ (mapIn κ r) Z draw (hpT κ r Z draw h)).trans (hε κ r)⟩

/-- Transitivity of `AdaptiveConcreteWitness`, composing transformers and adding errors. -/
theorem AdaptiveConcreteWitness.trans
    (first : AdaptiveConcreteWitness mode p t X F A S Φ₁ ε₁)
    (second : AdaptiveConcreteWitness mode t u F G S T Φ₂ ε₂) :
    AdaptiveConcreteWitness mode p u X G A T
      (fun κ r => Φ₂ κ (Φ₁ κ r)) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) :=
  ⟨second.eligible,
    fun κ r Z draw h => second.carry κ (Φ₁ κ r) Z draw (first.carry κ r Z draw h),
    fun κ r Z draw h => (Game.advantage_triangle _ _ _).trans
      (add_le_add (first.bound κ r Z draw h)
        (second.bound κ (Φ₁ κ r) Z draw (first.carry κ r Z draw h)))⟩

/-- Refute an `AdaptiveConcreteWitness` from one admitted test exceeding `ε κ r`. -/
theorem AdaptiveConcreteWitness.not_of_lt (κ : ℕ) (r : Res₁)
    (Z : AdaptiveEnvironment n I O Q R) (draw : Sampler) (ht : p.tester κ r A Z draw)
    (hlt : ε κ r < Game.advantage (sampled (adaptiveExec mode X A Z) draw κ)
      (sampled (adaptiveExec mode F S Z) draw κ)) :
    ¬ AdaptiveConcreteWitness mode p t X F A S Φ ε :=
  fun w => not_le_of_gt hlt (w.bound κ r Z draw ht)

/-- Reflexivity of `AdaptiveConcreteEmulates`. -/
theorem AdaptiveConcreteEmulates.refl (mode : CorruptionMode)
    (p : AdaptiveConcreteProfile n I O N₁ R₁ V₁ Q R Res₁) (X : AdaptiveProtocol n I O N₁ R₁ V₁) :
    AdaptiveConcreteEmulates mode p p X X (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, AdaptiveConcreteWitness.refl hA⟩

/-- Monotonicity of `AdaptiveConcreteEmulates`. -/
theorem AdaptiveConcreteEmulates.mono (h : AdaptiveConcreteEmulates mode p t X F Φ ε)
    (mapIn : ℕ → Res₁' → Res₁) (Φ' : ℕ → Res₁' → Res₂') (ε' : ℕ → Res₁' → ℝ≥0)
    (hpA : ∀ A, p'.adversary A → p.adversary A) (htA : ∀ S, t.adversary S → t'.adversary S)
    (hpT : ∀ A, p'.adversary A → ∀ κ r Z draw,
      p'.tester κ r A Z draw → p.tester κ (mapIn κ r) A Z draw)
    (htT : ∀ A S, p'.adversary A → t.adversary S → ∀ κ r Z draw,
      p'.tester κ r A Z draw → t.tester κ (Φ κ (mapIn κ r)) S Z draw →
      t'.tester κ (Φ' κ r) S Z draw)
    (hε : ∀ κ r, ε κ (mapIn κ r) ≤ ε' κ r) :
    AdaptiveConcreteEmulates mode p' t' X F Φ' ε' := fun A hA =>
  let ⟨S, w⟩ := h A (hpA A hA)
  ⟨S, w.mono mapIn Φ' ε' (htA S) (hpT A hA) (htT A S hA w.eligible) hε⟩

/-- Transitivity of `AdaptiveConcreteEmulates`, composing transformers and adding errors. -/
theorem AdaptiveConcreteEmulates.trans (first : AdaptiveConcreteEmulates mode p t X F Φ₁ ε₁)
    (second : AdaptiveConcreteEmulates mode t u F G Φ₂ ε₂) :
    AdaptiveConcreteEmulates mode p u X G
      (fun κ r => Φ₂ κ (Φ₁ κ r)) (fun κ r => ε₁ κ r + ε₂ κ (Φ₁ κ r)) := fun A hA =>
  let ⟨S, w₁⟩ := first A hA
  let ⟨T, w₂⟩ := second S w₁.eligible
  ⟨T, w₁.trans w₂⟩

/-- Abstract concrete-to-asymptotic recovery from `AdaptiveConcreteWitness` to `AdaptiveWitness`. -/
theorem AdaptiveConcreteWitness.toAdaptiveWitness
    {pA : AdaptiveProfile n I O N₁ R₁ V₁ Q R} {tA : AdaptiveProfile n I O N₂ R₂ V₂ Q R}
    (IsPoly : (ℕ → Res₁) → Prop) (w : AdaptiveConcreteWitness mode p t X F A S Φ ε)
    (hsim : t.adversary S → tA.Eligible control S)
    (hcarry : ∀ Z, pA.Tests party control A Z →
      (∃ κ r draw, t.tester κ r S Z draw) → tA.Tests party control S Z)
    (hsched : ∀ Z, pA.Tests party control A Z → ∀ draw, IsPPTOn encUnary encBits draw →
      ∃ r : ℕ → Res₁, IsPoly r ∧ ∀ᶠ κ in Filter.atTop, p.tester κ (r κ) A Z draw)
    (hneg : ∀ r : ℕ → Res₁, IsPoly r → Negligible (fun κ => ε κ (r κ))) :
    AdaptiveWitness mode party control pA tA X F A S := by
  refine ⟨hsim w.eligible, fun Z hz => ?_, fun Z hz =>
    Game.IndistinguishableWithin.indistinguishable
      (Within := fun κ r draw => p.tester κ r A Z draw) (ε := ε) IsPoly
      (fun κ r draw h => w.bound κ r Z draw h) (hsched Z hz) hneg⟩
  obtain ⟨r, _, hEv⟩ := hsched Z hz _ (ComputableInPolyTime.const []).isPPTOn
  obtain ⟨κ, hκ⟩ := hEv.exists
  exact hcarry Z hz ⟨κ, Φ κ (r κ), _, w.carry κ (r κ) Z _ hκ⟩

end Algebra

/-- Reflexivity of `AdaptiveBoundedEmulation`. -/
theorem AdaptiveBoundedEmulation.refl
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hX : X.IsPPT party net₁ dV₁) :
    AdaptiveBoundedEmulation mode party control net₁ dV₁ net₁ dV₁ X X :=
  ⟨hrouting, hX, hX, fun A hA => ⟨A, hA, fun _ hz => hz, fun _ _ => .of_eval_eq fun _ _ => rfl⟩⟩

/-- Transitivity of `AdaptiveBoundedEmulation`. -/
theorem AdaptiveBoundedEmulation.trans
    (first : AdaptiveBoundedEmulation mode party control net₁ dV₁ net₂ dV₂ X F)
    (second : AdaptiveBoundedEmulation mode party control net₂ dV₂ net₃ dV₃ F G) :
    AdaptiveBoundedEmulation mode party control net₁ dV₁ net₃ dV₃ X G :=
  ⟨first.routing, first.real, second.ideal, first.emulates.trans second.emulates⟩

end ConcreteCore

/-! ### 3. Finite-control `RuntimeBudget` bridge for adaptive UC -/

section RuntimeBridge

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ NQ NR V Q R : Type}
  {mode : CorruptionMode} {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {net₁ : WordPort N₁ R₁} {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {net₂ : WordPort N₂ R₂} {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {X : AdaptiveProtocol n I O N₁ R₁ V₁} {F : AdaptiveProtocol n I O N₂ R₂ V₂}
  {A : AdaptiveAdversary n I O N₁ R₁ V₁ Q R} {S : AdaptiveAdversary n I O N₂ R₂ V₂ Q R}

/-- Finite-control halting-time admissibility for an `AdaptiveEnvironment` at
`(κ, replyCap, auxLen, b)` over `WordInterface.adaptiveExec party control`. -/
@[expose] def WithinAdaptiveEnvControlTime (party : WordPort (Fin n × I) (Option O))
    (control : WordPort Q R) (κ replyCap auxLen : ℕ) (b : StageControlBudget)
    (Z : AdaptiveEnvironment n I O Q R) : Prop :=
  ∃ (T : EnvParam → ℕ) (k : ℕ) (Control : Type) (_ : Finite Control)
    (M : Turing.MultiTapePTM k Bool Control (WordInterface.adaptiveExec party control).Channel),
    k ≤ b.tapes ∧ Nat.card Control ≤ b.states ∧
    (∀ rc ≤ replyCap, ∀ z : List Bool, z.length ≤ auxLen → T ⟨κ, rc, z⟩ ≤ b.steps) ∧
    ∀ e (State : Type)
      (oracle : (WordInterface.adaptiveExec party control).Channel × List Bool →
        StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle
        (encBool <$> ProbOracleComp.lowerWith (WordInterface.adaptiveExec party control)
          e.replyBound (Z e.secParam e.aux)) s =
        ProbOracleComp.runWith oracle (M.runOracle (T e) (encEnvParam e)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (M.runOracleConfigFrom (T e) (M.initialConfig (encEnvParam e))) s).support,
        final.1.tapes.state = none

/-- Zero control states cannot satisfy `WithinAdaptiveEnvControlTime`. -/
theorem not_withinAdaptiveEnvControlTime_zero_states {κ replyCap auxLen tapes steps : ℕ}
    {Z : AdaptiveEnvironment n I O Q R} :
    ¬ WithinAdaptiveEnvControlTime party control κ replyCap auxLen ⟨tapes, 0, steps⟩ Z := by
  rintro ⟨_, _, Control, _, M, _, hcard, _, _⟩
  have : Nonempty Control := ⟨M.initial⟩
  have hpos : 0 < Nat.card Control := Nat.card_pos
  dsimp only at hcard
  omega

/-- Monotonicity of `WithinAdaptiveEnvControlTime` in `(tapes, states, steps)` and antitonicity in
`(replyCap, auxLen)`. -/
theorem WithinAdaptiveEnvControlTime.mono {κ rc₁ rc₂ a₁ a₂ : ℕ} {b₁ b₂ : StageControlBudget}
    {Z : AdaptiveEnvironment n I O Q R}
    (h : WithinAdaptiveEnvControlTime party control κ rc₁ a₁ b₁ Z)
    (hrc : rc₂ ≤ rc₁) (ha : a₂ ≤ a₁) (ht : b₁.tapes ≤ b₂.tapes)
    (hs : b₁.states ≤ b₂.states) (hst : b₁.steps ≤ b₂.steps) :
    WithinAdaptiveEnvControlTime party control κ rc₂ a₂ b₂ Z :=
  let ⟨T, k, C, hfin, M, hk, hc, hT, hM⟩ := h
  ⟨T, k, C, hfin, M, hk.trans ht, hc.trans hs,
    fun rc h1 z h2 => (hT rc (h1.trans hrc) z (h2.trans ha)).trans hst, hM⟩

/-- Joint concrete finite-control `RuntimeBudget` admissibility for `(Z, draw)` at `(κ, b)`. -/
@[expose] def WithinAdaptiveRuntime (party : WordPort (Fin n × I) (Option O))
    (control : WordPort Q R) (κ : ℕ) (b : RuntimeBudget)
    (Z : AdaptiveEnvironment n I O Q R) (draw : Sampler) : Prop :=
  WithinAdaptiveEnvControlTime party control κ b.replyCap b.auxLen b.env Z ∧
    WithinSamplerControlTime κ b.sampler draw ∧ WithinAuxLen κ b.auxLen draw

/-- Budget monotonicity of `WithinAdaptiveRuntime`. -/
theorem WithinAdaptiveRuntime.mono {κ : ℕ} {b₁ b₂ : RuntimeBudget}
    {Z : AdaptiveEnvironment n I O Q R} {draw : Sampler}
    (h : WithinAdaptiveRuntime party control κ b₁ Z draw)
    (het : b₁.env.tapes ≤ b₂.env.tapes) (hes : b₁.env.states ≤ b₂.env.states)
    (hest : b₁.env.steps ≤ b₂.env.steps) (hst : b₁.sampler.tapes ≤ b₂.sampler.tapes)
    (hss : b₁.sampler.states ≤ b₂.sampler.states) (hsst : b₁.sampler.steps ≤ b₂.sampler.steps)
    (hrc : b₂.replyCap ≤ b₁.replyCap) (haux : b₁.auxLen = b₂.auxLen) :
    WithinAdaptiveRuntime party control κ b₂ Z draw := by
  obtain ⟨hE, ⟨TS, hTS, kS, CS, hfS, MS, hkS, hcS, hMS⟩, hA⟩ := h
  exact ⟨hE.mono hrc haux.symm.le het hes hest,
    ⟨TS, hTS.trans hsst, kS, CS, hfS, MS, hkS.trans hst, hcS.trans hss, hMS⟩, haux ▸ hA⟩

/-- Uniform strict-PPT runtime schedule extraction for an `AdaptiveEnvironment` and sampler paired
with any polynomially bounded reply-cap floor `cap`. -/
theorem exists_adaptivePolyRuntimeSchedule {Z : AdaptiveEnvironment n I O Q R} {draw : Sampler}
    (hZ : Z.IsPPT party control) (hdraw : IsPPTOn encUnary encBits draw)
    (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → RuntimeBudget,
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinAdaptiveRuntime party control κ (budget κ) Z draw) := by
  obtain ⟨tS, htS, kS, StateS, hfinS, MS, hMS⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdraw
  obtain ⟨cS, dS, hleS⟩ := htS.exists_le
  let TS (κ : ℕ) := cS * (κ + 1) ^ dS
  have hTS_poly : PolynomiallyBounded TS := by fun_prop
  have hS_ctrl : ComputesInControlTimeOn encUnary encBits kS (Nat.card StateS) tS draw :=
    ⟨kS, StateS, hfinS, MS, le_rfl, le_rfl, hMS⟩
  obtain ⟨tZ, htZ, _, kZ, ControlZ, hfinZ, MZ, hMZ⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hZ
  obtain ⟨cZ, dZ, hleZ⟩ := htZ.exists_le
  let TZ (κ : ℕ) := cZ * (2 * κ + 2 * cap κ + TS κ + 3) ^ dZ
  have hTZ_poly : PolynomiallyBounded TZ := by fun_prop
  refine ⟨fun κ => ⟨⟨kZ, Nat.card ControlZ, TZ κ⟩, ⟨kS, Nat.card StateS, TS κ⟩, cap κ, TS κ⟩,
    ⟨⟨fun _ => rfl, fun _ => rfl, hTZ_poly⟩, ⟨fun _ => rfl, fun _ => rfl, hTS_poly⟩, hcap,
      hTS_poly⟩, fun _ => le_rfl, fun κ => ?_⟩
  have htS_le : tS κ ≤ TS κ := by
    simpa only [TS, encUnary_apply, List.length_replicate] using hleS κ
  refine ⟨⟨tZ, kZ, ControlZ, hfinZ, MZ, le_rfl, le_rfl, fun rc hrc z hz => ?_, hMZ⟩,
    ⟨tS, htS_le, hS_ctrl⟩, fun z hz => (hS_ctrl.computesInTimeOn.length_le κ hz).trans htS_le⟩
  have hrc' : rc ≤ cap κ := hrc
  have hz' : z.length ≤ TS κ := hz
  have hlen : (encEnvParam ⟨κ, rc, z⟩).length + 1 ≤ 2 * κ + 2 * cap κ + TS κ + 3 := by
    enc_len [encEnvParam_apply, encEnvParamFields]
  exact (hleZ ⟨κ, rc, z⟩).trans (Nat.mul_le_mul_left cZ (Nat.pow_le_pow_left hlen dZ))

/-- Extract a `(2 * b.steps)`-call-bounded adaptive environment program matching `(M_cl.run (Z κ
z)).eval` for every closed machine `M_cl` satisfying `RunFits` at `rc ≤ rcMax`. -/
theorem adaptiveExec_eq_queryBounded_of_withinEnv {κ rcMax auxLen rc : ℕ} {b : StageControlBudget}
    {Z : AdaptiveEnvironment n I O Q R}
    (hEnv : WithinAdaptiveEnvControlTime party control κ rcMax auxLen b Z)
    (hrc : rc ≤ rcMax) {z : List Bool} (hz : z.length ≤ auxLen) :
    ∃ Zq : ProbOracleComp (adaptiveExecSpec n I O Q R) Bool,
      OracleComp.IsQueryBounded Zq (2 * b.steps) ∧
      ∀ M_cl : Machine OracleSpec.empty (adaptiveExecSpec n I O Q R),
        (∀ s ∈ M_cl.init.eval.support,
          RunFits (WordInterface.adaptiveExec party control)
            (fun q st => Machine.closeEval ((M_cl.handle q).run st)) rc (Z κ z) s) →
        (M_cl.run (Z κ z)).eval = (M_cl.run Zq).eval := by
  obtain ⟨T, k, Control, _, M, _, _, hTle, hM⟩ := hEnv
  let iface := WordInterface.adaptiveExec party control
  let lift (cw : iface.Channel × List Bool) :=
    iface.reply (iface.decodeQuery cw.1 cw.2) <$> ProbOracleComp.query (iface.decodeQuery cw.1 cw.2)
  let Zq : ProbOracleComp (adaptiveExecSpec n I O Q R) Bool := Decoder.bool.decode <$>
    ProbOracleComp.simulate lift (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))
  refine ⟨Zq, (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isQueryBounded_simulate_withSamples
        (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
        (Turing.MultiTapePTM.isQueryBounded_ptm_runFrom M _ _)),
    fun M_cl hfits => ?_⟩
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  let o_cl q st := Machine.closeEval ((M_cl.handle q).run st)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  obtain ⟨hlaw, hhalt⟩ := hM ⟨κ, rc, z⟩ _ (iface.encodeOracle o_cl) s
  have hpad := Turing.MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted M
    (iface.encodeOracle o_cl) (M.initialConfig _) (hTle rc hrc z hz) s hhalt
  have hdec : PMF.map (Decoder.bool.decode ∘ Prod.fst)
      (ProbOracleComp.runWith (iface.encodeOracle o_cl)
        (encBool <$> ProbOracleComp.lowerWith iface rc (Z κ z)) s) =
      PMF.map Prod.fst (ProbOracleComp.runWith o_cl (Z κ z) s) := by
    uc_norm [ProbOracleComp.runWith_map, Decoder.decode_enc]
    rw [(hfits s hs).runWith_lowerWith]
  have hsim : PMF.map Prod.fst (ProbOracleComp.runWith o_cl Zq s) =
      PMF.map (Decoder.bool.decode ∘ Prod.fst)
        (ProbOracleComp.runWith (iface.encodeOracle o_cl)
          (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s) := by
    uc_norm [Zq, ProbOracleComp.runWith_map, runWith_norm]
    exact congrArg (PMF.map _) (congrArg (fun f => ProbOracleComp.runWith f _ s)
      (funext fun ⟨ch, w⟩ => funext fun t => (iface.encodeOracle_apply o_cl ch w t).symm))
  change PMF.map Prod.fst (ProbOracleComp.runWith o_cl (Z κ z) s) =
    PMF.map Prod.fst (ProbOracleComp.runWith o_cl Zq s)
  rw [← hdec, hlaw, Turing.MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, ← hpad,
    ← ProbOracleComp.runWith_map, ← Turing.MultiTapePTM.runOracle_eq_map, ← hsim]

private theorem runFits_of_adaptiveExecReplyBoundedOn {κ rc : ℕ}
    (h : AdaptiveExecReplyBoundedOn mode party control X A κ rc)
    (prog : ProbOracleComp (adaptiveExecSpec n I O Q R) Bool) :
    ∀ s ∈ (adaptiveExecMachine mode X A κ).init.eval.support,
      RunFits (WordInterface.adaptiveExec party control)
        (fun q st => Machine.closeEval (((adaptiveExecMachine mode X A κ).handle q).run st))
        rc prog s := by
  obtain ⟨inv, hinit, hstep⟩ := h
  have go : ∀ (p : ProbOracleComp (adaptiveExecSpec n I O Q R) Bool) s, inv s →
      RunFits (WordInterface.adaptiveExec party control)
      (fun q st => Machine.closeEval (((adaptiveExecMachine mode X A κ).handle q).run st))
      rc p s := by
    intro p
    induction p using ProbOracleComp.induction with
    | pure a => exact fun s _ => .pure a s
    | sample_bind _ _ ih => exact fun s hs => .coin fun a => ih a s hs
    | query_bind q _ ih =>
      intro s hs
      exact .query (fun x hx => (hstep q s x hs hx).1)
        (fun x hx => ih x.1 x.2 (hstep q s x hs hx).2)
  exact fun s hs => go prog s (hinit s hs)

private theorem adaptiveExecCap_exists_runFits {Z : AdaptiveEnvironment n I O Q R} {draw : Sampler}
    (hdraw : IsPPTOn encUnary encBits draw)
    (hcap : AdaptiveExecCap mode party net₁ dV₁ control X A Z) :
    ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧ ∀ κ rc, L κ ≤ rc → ∀ z ∈ (draw κ).eval.support,
      ∀ s ∈ (adaptiveExecMachine mode X A κ).init.eval.support,
        RunFits (WordInterface.adaptiveExec party control)
          (fun q st => Machine.closeEval (((adaptiveExecMachine mode X A κ).handle q).run st))
          rc (Z κ z) s := by
  obtain ⟨cD, dD, hD⟩ := hdraw.length_le
  obtain ⟨⟨capA, hcapA, hfitA⟩, ⟨capP, hcapP, hfitP⟩⟩ := hcap
  obtain ⟨cP, dP, hP⟩ := hcapP.polyBounded.exists_le
  obtain ⟨cA, dA, hA⟩ := hcapA.polyBounded.exists_le
  let Lz (κ : ℕ) := cD * (κ + 1) ^ dD
  let LP (κ : ℕ) := cP * (2 * κ + Lz κ + 3) ^ dP
  refine ⟨fun κ => cA * (2 * κ + 2 * LP κ + Lz κ + 3) ^ dA, by fun_prop,
    fun κ rc hrc z hz s hs => ?_⟩
  have hz' : z.length ≤ Lz κ := by
    simpa only [Lz, encUnary_apply, List.length_replicate, encBits_apply] using hD κ z hz
  have hPe : capP ⟨κ, 0, z⟩ ≤ LP κ := (hP ⟨κ, 0, z⟩).trans (Nat.mul_le_mul_left cP
    (Nat.pow_le_pow_left (by enc_len [encEnvParam_apply, encEnvParamFields]) dP))
  have hAe : capA ⟨κ, capP ⟨κ, 0, z⟩, z⟩ ≤ rc := ((hA ⟨κ, capP ⟨κ, 0, z⟩, z⟩).trans
    (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left
      (by enc_len [encEnvParam_apply, encEnvParamFields]) dA))).trans hrc
  supp_cases hs [adaptiveExecMachine, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with
    ⟨sR, hsR, sA, hsA, rfl⟩
  have hrf := RunFits.of_sample_bind (RunFits.of_repliesFitOn_empty
    (hfitP ⟨κ, 0, z⟩ PUnit (fun _ => pure []) PUnit.unit sR hsR)) sA hsA
  rw [map_eq_bind_pure_comp] at hrf
  exact RunFits.of_comp_reachable
    ((hfitA ⟨κ, capP ⟨κ, 0, z⟩, z⟩ _ _ sR sA hsA).mono_cap hAe) (RunFits.of_bind hrf).1

/-- Lift a call-bounded `AdaptiveEnvWithin` bound to `Computational.Close` whenever `Z` is strict
PPT, both endpoints satisfy `AdaptiveExecCap`, and `ε` is negligible on polynomial schedules. -/
theorem close_of_adaptiveExecCap_ind {Z : AdaptiveEnvironment n I O Q R} {ε : ℕ → ℕ → ℝ≥0}
    (hZ : Z.IsPPT party control)
    (hcapX : AdaptiveExecCap mode party net₁ dV₁ control X A Z)
    (hcapF : AdaptiveExecCap mode party net₂ dV₂ control F S Z)
    (hInd : Game.IndistinguishableWithin (adaptiveWorld mode X A) (adaptiveWorld mode F S)
      AdaptiveEnvWithin ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    Close (adaptiveExec mode X A Z) (adaptiveExec mode F S Z) := by
  intro draw hdraw
  obtain ⟨LX, hLX, hfitX⟩ := adaptiveExecCap_exists_runFits hdraw hcapX
  obtain ⟨LF, hLF, hfitF⟩ := adaptiveExecCap_exists_runFits hdraw hcapF
  obtain ⟨budget, hbp, hrc, hwr⟩ :=
    exists_adaptivePolyRuntimeSchedule hZ hdraw (fun κ => LX κ + LF κ) (hLX.add hLF)
  refine negligible_of_le (hneg _ ((PolynomiallyBounded.const 2).mul hbp.env_poly.steps_poly))
    fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  obtain ⟨hEnv, _, haux⟩ := hwr κ
  obtain ⟨Zq, hZq, heq⟩ := adaptiveExec_eq_queryBounded_of_withinEnv hEnv (hrc κ) (haux z hz)
  change Game.advantage ((adaptiveExecMachine mode X A κ).run (Z κ z)).eval
    ((adaptiveExecMachine mode F S κ).run (Z κ z)).eval ≤ _
  rw [heq _ (hfitX κ _ (Nat.le_add_right _ _) z hz), heq _ (hfitF κ _ (Nat.le_add_left _ _) z hz)]
  exact hInd κ (2 * (budget κ).env.steps) ⟨fun _ _ => Zq, z⟩ hZq

/-- Lift an asymptotic `AdaptiveProfile` and reply-cap floor `minCap` into a
`RuntimeBudget`-indexed `AdaptiveConcreteProfile`. -/
@[expose] def AdaptiveConcreteProfile.ofRuntime (party : WordPort (Fin n × I) (Option O))
    (control : WordPort Q R) (p : AdaptiveProfile n I O NQ NR V Q R) (minCap : ℕ → ℕ) :
    AdaptiveConcreteProfile n I O NQ NR V Q R RuntimeBudget where
  adversary := p.Eligible control
  tester κ b A Z draw :=
    p.tester A Z ∧ minCap κ ≤ b.replyCap ∧ WithinAdaptiveRuntime party control κ b Z draw

/-- Shorthand for `AdaptiveConcreteProfile.ofRuntime` over `AdaptiveProfile.execCut`. -/
noncomputable abbrev AdaptiveConcreteProfile.execCutRuntime (mode : CorruptionMode)
    (party : WordPort (Fin n × I) (Option O)) (net : WordPort NQ NR)
    {encV : V ↪ List Bool} (dV : Decoder encV) (control : WordPort Q R)
    (P : AdaptiveProtocol n I O NQ NR V) (minCap : ℕ → ℕ) :
    AdaptiveConcreteProfile n I O NQ NR V Q R RuntimeBudget :=
  ofRuntime party control (AdaptiveProfile.execCut mode party net dV control P) minCap

/-- Recover an asymptotic `AdaptiveWitness` from a `RuntimeBudget` `AdaptiveConcreteWitness`. -/
theorem AdaptiveConcreteWitness.toAdaptiveWitness_runtime
    {p : AdaptiveProfile n I O N₁ R₁ V₁ Q R} {t : AdaptiveProfile n I O N₂ R₂ V₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ} {Φ : ℕ → RuntimeBudget → RuntimeBudget}
    {ε : ℕ → RuntimeBudget → ℝ≥0} (hcap : PolynomiallyBounded minCap₁)
    (w : AdaptiveConcreteWitness mode (AdaptiveConcreteProfile.ofRuntime party control p minCap₁)
      (AdaptiveConcreteProfile.ofRuntime party control t minCap₂) X F A S Φ ε)
    (hneg : ∀ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    AdaptiveWitness mode party control p t X F A S :=
  w.toAdaptiveWitness RuntimeBudget.IsPolynomial id
    (fun _ hz ⟨_, _, _, ht⟩ => ⟨hz.1, ht.1⟩)
    (fun _ hz _ hdraw =>
      let ⟨budget, hpoly, hle, hrun⟩ := exists_adaptivePolyRuntimeSchedule hz.1 hdraw minCap₁ hcap
      ⟨budget, hpoly, Filter.Eventually.of_forall fun κ => ⟨hz.2, hle κ, hrun κ⟩⟩)
    hneg

/-- Recover full `AdaptiveBoundedEmulation` from a `RuntimeBudget` `AdaptiveConcreteEmulates` over
matched `AdaptiveProfile.execCut` profiles (for `A`-independent negligible `ε`). -/
theorem AdaptiveBoundedEmulation.of_runtime {minCap₁ minCap₂ : ℕ → ℕ}
    {Φ : ℕ → RuntimeBudget → RuntimeBudget} {ε : ℕ → RuntimeBudget → ℝ≥0}
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party net₁ dV₁) (hF : F.IsPPT party net₂ dV₂)
    (hcap : PolynomiallyBounded minCap₁)
    (h : AdaptiveConcreteEmulates mode
      (AdaptiveConcreteProfile.execCutRuntime mode party net₁ dV₁ control X minCap₁)
      (AdaptiveConcreteProfile.execCutRuntime mode party net₂ dV₂ control F minCap₂) X F Φ ε)
    (hneg : ∀ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    AdaptiveBoundedEmulation mode party control net₁ dV₁ net₂ dV₂ X F :=
  ⟨hrouting, hX, hF, fun A hA =>
    let ⟨S, w⟩ := h A hA
    ⟨S, w.toAdaptiveWitness_runtime hcap hneg⟩⟩

/-- Bridge a call-bounded `AdaptiveEnvWithin` bound into a `RuntimeBudget` `AdaptiveConcreteWitness`
with error `fun κ b => ε κ (2 * b.env.steps)` under `AdaptiveExecReplyBoundedOn ... (minCap₁ κ)`. -/
theorem AdaptiveConcreteWitness.of_adaptiveEnvWithin_runtime
    {p : AdaptiveProfile n I O N₁ R₁ V₁ Q R} {t : AdaptiveProfile n I O N₂ R₂ V₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hInd : Game.IndistinguishableWithin (adaptiveWorld mode X A) (adaptiveWorld mode F S)
      AdaptiveEnvWithin ε)
    (hsim : t.Eligible control S) (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hcarry : ∀ Z, p.tester A Z → t.tester S Z)
    (hbdX : ∀ κ Z, p.tester A Z → AdaptiveExecReplyBoundedOn mode party control X A κ (minCap₁ κ))
    (hbdF : ∀ κ Z, p.tester A Z → AdaptiveExecReplyBoundedOn mode party control F S κ (minCap₁ κ)) :
    AdaptiveConcreteWitness mode (AdaptiveConcreteProfile.ofRuntime party control p minCap₁)
      (AdaptiveConcreteProfile.ofRuntime party control t minCap₂) X F A S
      (fun _ b => b) (fun κ b => ε κ (2 * b.env.steps)) := by
  refine ⟨hsim, fun κ b Z draw ⟨hpT, hcap, hRun⟩ => ⟨hcarry Z hpT, (hmin κ).trans hcap, hRun⟩,
    fun κ b Z draw ⟨hpT, hcap, hEnv, _, hAux⟩ => ?_⟩
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  obtain ⟨Zq, hZq, heq⟩ := adaptiveExec_eq_queryBounded_of_withinEnv hEnv hcap (hAux z hz)
  change Game.advantage ((adaptiveExecMachine mode X A κ).run (Z κ z)).eval
    ((adaptiveExecMachine mode F S κ).run (Z κ z)).eval ≤ _
  rw [heq _ (runFits_of_adaptiveExecReplyBoundedOn (hbdX κ Z hpT) (Z κ z)),
    heq _ (runFits_of_adaptiveExecReplyBoundedOn (hbdF κ Z hpT) (Z κ z))]
  exact hInd κ (2 * b.env.steps) ⟨fun _ _ => Zq, z⟩ hZq

/-- Lift a call-bounded `AdaptiveEnvWithin` bound directly into an execution-capped
`AdaptiveWitness` with no `IsBounded` hypothesis on `Z` and no uniform `minCap`. -/
theorem adaptiveWitness_execCut_of_adaptiveEnvWithin {ε : ℕ → ℕ → ℝ≥0}
    (hsim : (AdaptiveProfile.execCut mode party net₂ dV₂ control F).Eligible control S)
    (hcarry : ∀ Z, AdaptiveExecCap mode party net₁ dV₁ control X A Z →
      AdaptiveExecCap mode party net₂ dV₂ control F S Z)
    (hInd : Game.IndistinguishableWithin (adaptiveWorld mode X A) (adaptiveWorld mode F S)
      AdaptiveEnvWithin ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    AdaptiveWitness mode party control
      (AdaptiveProfile.execCut mode party net₁ dV₁ control X)
      (AdaptiveProfile.execCut mode party net₂ dV₂ control F) X F A S :=
  ⟨hsim, fun Z ⟨hZ, hcap⟩ => ⟨hZ, hcarry Z hcap⟩, fun Z ⟨hZ, hcap⟩ =>
    close_of_adaptiveExecCap_ind hZ hcap (hcarry Z hcap) hInd hneg⟩

end RuntimeBridge

end Computational

end Cslib.Crypto.Protocols.UC
