/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridgeConcrete
import CslibFrontier.Tactic.SuppCases

/-!
# Write-Once Tape Monotonicity and Zero-Overhead Sampling Budgets in `UC.TypedPush.Adaptive`

This module lifts per-party write-once tape prefix monotonicity and sampling call budgets from
`CslibFrontier/Crypto/Protocols/UC/AdaptiveStorage.lean` into `adaptiveTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/PullBridge.lean`):

1. `support_runFrom_adaptiveProtoComp_withWriteOnce_tapePrefix`: multi-step per-party write-once
   tape prefix monotonicity against arbitrary native push adversaries and environments.
2. `isQueryBounded_run_adaptiveTypedPushSystem_withWriteOnce`: zero-overhead reachable-run
   sampling budgets for `adaptiveTypedPushSystem` over `P.withWriteOnce mem` (delegating
   pointwise `Machine.IsBounded` preservation to `UC.isBounded_withWriteOnce`).

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
wrapper-only, fixed-`n`-party, snapshot adaptive-corruption, single-token push runtime
(`adaptiveTypedPushSystem`). Per-party append-only logs `WriteOnceState.tapes` are supplied by
`UC.AdaptiveProtocol.withWriteOnce` rather than enforced on unwrapped protocols; shared
`(P.machine κ).init` draws are not attributed to per-party tapes, and under `.nonErasing` the outer
`UC.adaptiveRouter` still populates `CorruptionReport.history` after every global inner
activation. `support_runFrom_adaptiveProtoComp_withWriteOnce_tapePrefix` quantifies over arbitrary
native push adversaries and environments; the `adaptiveTypedPushSystem` theorems apply to the
embedded pull-model wrappers (`adaptiveAdvComp`, `adaptiveEnvComp`). No PPT or Word-RAM claim is
made.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFrom_adaptiveProtoComp_withWriteOnce_tapePrefix`:
  arbitrary-native multi-step write-once tape prefix monotonicity.
* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_adaptiveTypedPushSystem_withWriteOnce`:
  zero-overhead reachable-run sampling budgets for `adaptiveTypedPushSystem` over
  `P.withWriteOnce mem`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

private theorem support_adaptiveRouter_query_tapePrefix
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (mem : UC.PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n))
    (q : UC.AdaptivePartyQ n In ⊕ UC.AdaptiveNetQ n In NetQ)
    (rs : UC.AdaptiveRouterState
      (UC.WriteOnceState (P.machine κ).State In Out View n) (UC.WriteOnceView In Out View) n)
    {r : UC.adaptiveProtocolSpec n In Out NetQ NetR (UC.WriteOnceView In Out View) q}
    {rs' : UC.AdaptiveRouterState
      (UC.WriteOnceState (P.machine κ).State In Out View n) (UC.WriteOnceView In Out View) n}
    (hy : (r, rs') ∈ (Machine.closeEval
      (((UC.adaptiveRouter mode (P.withWriteOnce mem) κ C₀).handle q).run rs)).support) :
    rs.inner.TapePrefix rs'.inner := by
  have hrf := congrArg (fun p => (Machine.closeEval p).support)
    (Machine.runFrom_query (UC.adaptiveRouter mode (P.withWriteOnce mem) κ C₀) q rs)
  exact (UC.mem_support_closeEval_adaptiveRouter_withWriteOnce_tapePrefix mode P mem κ C₀
    (ProbOracleComp.query q) rs (hrf.symm ▸ hy)).1

private theorem support_adaptiveProtoComp_withWriteOnce_step
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (mem : UC.PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n))
    (inp : PortInput (adaptiveProtoSig n In Out NetQ NetR (UC.WriteOnceView In Out View)))
    (rs : UC.AdaptiveRouterState
      (UC.WriteOnceState (P.machine κ).State In Out View n) (UC.WriteOnceView In Out View) n)
    {out : PushOutcome (adaptiveProtoSig n In Out NetQ NetR (UC.WriteOnceView In Out View))}
    {rs' : UC.AdaptiveRouterState
      (UC.WriteOnceState (P.machine κ).State In Out View n) (UC.WriteOnceView In Out View) n}
    (hmem : (out, rs') ∈
      ((adaptiveProtoComp mode (P.withWriteOnce mem) κ C₀).handle inp rs).eval.support) :
    rs.inner.TapePrefix rs'.inner := by
  rcases inp with ⟨_ | _, q⟩ <;> dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp] at hmem
  · supp_cases hmem with ⟨_, hy, _, rfl⟩
    exact support_adaptiveRouter_query_tapePrefix mode P mem κ C₀ (.inl q) rs hy
  · supp_cases hmem with ⟨_, hy, _, rfl⟩
    exact support_adaptiveRouter_query_tapePrefix mode P mem κ C₀ (.inr q) rs hy

/-- **Multi-step write-once tape monotonicity:** for *arbitrary* native push adversaries `A` and
environments `Z`, every `runFrom` execution of
`execSystem (adaptiveProtoComp mode (P.withWriteOnce mem) κ C₀) A Z` preserves per-party write-once
tape prefixes (`UC.WriteOnceState.TapePrefix`), enlarges `corrupted`, appends to each party's
snapshot `trace`, and freezes `corrupted` in `.static` mode. -/
theorem support_runFrom_adaptiveProtoComp_withWriteOnce_tapePrefix
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (mem : UC.PartyMemory) (κ : ℕ) (C₀ : Finset (Fin n))
    (A : PushComponent (adaptiveAdvSig n In Out NetQ NetR
      (UC.WriteOnceView In Out View) AdvQ AdvR))
    (Z : EnvComponent (adaptiveEnvSig n In Out AdvQ AdvR)) (fuel : ℕ)
    {ts ts' : SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR (UC.WriteOnceView In Out View) AdvQ AdvR)}
    {st st' : SystemState (execSystem (adaptiveProtoComp mode (P.withWriteOnce mem) κ C₀) A Z)}
    (hmem : (ts', st') ∈
      (runFrom (execSystem (adaptiveProtoComp mode (P.withWriteOnce mem) κ C₀) A Z)
        fuel ts st).eval.support) :
    (st.node .proto).inner.TapePrefix (st'.node .proto).inner ∧
      (st.node .proto).corrupted ⊆ (st'.node .proto).corrupted ∧
      (∀ j, (st.node .proto).trace j <+: (st'.node .proto).trace j) ∧
      (mode = .static → (st'.node .proto).corrupted = (st.node .proto).corrupted) := by
  refine ⟨?_, support_runFrom_adaptiveProtoComp_mono mode (P.withWriteOnce mem) κ C₀ A Z fuel hmem⟩
  induction fuel generalizing ts st with
  | zero =>
    supp_cases hmem [runFrom_zero]
    exact UC.WriteOnceState.TapePrefix.refl _
  | succ fuel ih =>
    rw [runFrom_succ] at hmem
    supp_cases hmem with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
    have hstep : (st.node .proto).inner.TapePrefix (st₁.node .proto).inner := by
      cases ho : ts.output with
      | some _ =>
        supp_cases h₁ [step, ho]
        exact UC.WriteOnceState.TapePrefix.refl _
      | none =>
        cases ht : ts.token with
        | env d =>
          supp_cases h₁ [step, ho, ht] with ⟨⟨_, _⟩, _, rfl, rfl⟩
          exact UC.WriteOnceState.TapePrefix.refl _
        | node r inp =>
          by_cases hh : r ∈ ts.halted
          · supp_cases h₁ [step, ho, ht, hh, ↓reduceIte]
            exact UC.WriteOnceState.TapePrefix.refl _
          · supp_cases h₁ [step, ho, ht, hh, ↓reduceIte] with ⟨⟨_, _⟩, hs, rfl, rfl⟩
            cases r with
            | adv =>
              rw [SystemState.updateNode_node_ne st (by decide : PushRole.proto ≠ .adv)]
              exact UC.WriteOnceState.TapePrefix.refl _
            | proto =>
              rw [SystemState.updateNode_node_self]
              exact support_adaptiveProtoComp_withWriteOnce_step mode P mem κ C₀ inp _ hs
    exact hstep.trans (ih h₂)

/-- Reachable-run sampling budget for `adaptiveTypedPushSystem` over `P.withWriteOnce mem`, with
zero overhead relative to `P`. -/
theorem isQueryBounded_run_adaptiveTypedPushSystem_withWriteOnce
    {P : UC.AdaptiveProtocol n In Out NetQ NetR View} (mem : UC.PartyMemory)
    {A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.WriteOnceView In Out View) AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ} {z : List Bool}
    (mode : UC.CorruptionMode)
    (hP : (P.machine κ).IsBounded tP) (hA : (A.machine κ).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode (P.withWriteOnce mem) A Z κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max tZ (max tA tP)) :=
  isQueryBounded_run_adaptiveTypedPushSystem mode (UC.isBounded_withWriteOnce P mem hP) hA hZ fuel

end Cslib.Crypto.Protocols.UC.TypedPush
