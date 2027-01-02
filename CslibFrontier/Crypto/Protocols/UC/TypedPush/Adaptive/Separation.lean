/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.NativeBridge
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Dummy
import CslibFrontier.Tactic.SuppCases

/-!
# Separations and Exact Fuel for Adaptive Push Emulation

This module shows that adaptive push emulation is strictly stronger than static push emulation, and
that the scheduler fuel in the emulation definitions cannot be lowered.

* `UC.staticVsAdaptReal` push-emulates `UC.staticVsAdaptIdeal` under static corruption for every
  initial corruption schedule. Under adaptive corruption, one explicit native environment has
  advantage exactly `1 / 2` against every native push simulator.
* For every adaptive protocol with a nonempty network-query type (given a query
  `q₀ : UC.AdaptiveNetQ n In NetQ`) and all budgets `m` and `t`, a deterministic adversary and
  environment meet those budgets and need exactly `pushExecFuel m t` scheduler steps. With less
  fuel the run times out with probability `1`.

## Model and scope

All results are original library infrastructure (no cited theorem) in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime and the snapshot
adaptive-corruption model of `UC.Adaptive`. Fuel counts
scheduler activations, not Turing-machine or Word-RAM time.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.pushAdvantage_sepAdapt_eq_half`: exact advantage `1 / 2`
  against every native push simulator.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulates_static_and_not_adaptive_sepAdapt`: static push
  emulation without adaptive push emulation.
* `Cslib.Crypto.Protocols.UC.TypedPush.exists_eval_run_none_eq_ite_pushExecFuel`: `pushExecFuel`
  is the exact fuel threshold for every adaptive protocol with a nonempty network-query type
  (given `q₀ : UC.AdaptiveNetQ n In NetQ`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §7.1 (adaptive corruption), as
  background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

/-! ### Static-secure protocols that are adaptively insecure in the push runtime -/

section StaticVsAdaptive

/-- **Every native push simulator fails by exactly `1 / 2`.** The native run of `UC.sepAdaptEnv`
distinguishes the dummy adversary on `UC.staticVsAdaptReal` from any call-bounded native simulator
on `UC.staticVsAdaptIdeal` with advantage exactly `1 / 2` under adaptive corruption. -/
theorem pushAdvantage_sepAdapt_eq_half
    {S : PushAdversary (UC.AdaptiveNetQ 1 Unit Unit) (UC.AdaptiveNetR Unit Unit Bool)
      (UC.AdaptiveNetQ 1 Unit Unit) (UC.AdaptiveNetR Unit Unit Bool)} {pS : Polynomial ℕ}
    (hS : S.PolyBounded pS) (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hf : pushExecFuel 3 (pS.eval κ) ≤ fuel) :
    pushAdvantage (adaptivePushProtocol .adaptive UC.staticVsAdaptReal fun _ => ∅)
      (adaptivePushProtocol .adaptive UC.staticVsAdaptIdeal fun _ => ∅) (pushDummyAdversary _ _) S
      (pullToPushEnv UC.sepAdaptEnv (.party none) fun _ => 3) κ aux fuel = 1 / 2 := by
  have h := adaptiveAdvantage_pushToPullAdv .adaptive UC.staticVsAdaptReal UC.staticVsAdaptIdeal
    (fun _ => ∅) hS UC.sepAdaptEnv_polyBounded (.party none) κ aux (by simpa using hf)
  simp only [Polynomial.eval_C] at h
  exact h.symm.trans (UC.adaptiveAdvantage_sepAdapt_eq_half _ κ aux)

/-- **Static push emulation does not imply adaptive push emulation**, even when no party is
corrupted at the start. -/
theorem pushEmulates_static_and_not_adaptive_sepAdapt :
    (∀ C₀, PushEmulates (adaptivePushProtocol .static UC.staticVsAdaptReal C₀)
      (adaptivePushProtocol .static UC.staticVsAdaptIdeal C₀)) ∧
      ¬ PushEmulates (adaptivePushProtocol .adaptive UC.staticVsAdaptReal fun _ => ∅)
        (adaptivePushProtocol .adaptive UC.staticVsAdaptIdeal fun _ => ∅) := by
  refine ⟨pushEmulates_of_adaptiveEmulates UC.adaptiveEmulates_static_sep, fun h => ?_⟩
  obtain ⟨S, pS, hS, hadv⟩ := (pushEmulates_iff_pushEmulatesDummy _ _).mp h
  obtain ⟨ν, hν, hb⟩ := hadv (Polynomial.C 3)
  have hZ := pullToPushEnv_polyBounded UC.sepAdaptEnv_polyBounded (.party none)
  simp only [Polynomial.eval_C] at hZ
  refine Cslib.Crypto.not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le hν fun κ => ?_)
  exact (pushAdvantage_sepAdapt_eq_half hS κ [] le_rfl).symm.le.trans
    (hb _ hZ κ [] _ (by rw [Polynomial.eval_C]))

end StaticVsAdaptive

/-! ### Exactness of the scheduler fuel -/

section Fuel

variable {n : ℕ} {In Out NetQ NetR View : Type}

private def maxCascadeAdv (q₀ : UC.AdaptiveNetQ n In NetQ) (t : ℕ) :
    PushComponent (adaptiveAdvSig n In Out NetQ NetR View Unit Unit) :=
  PushComponent.ofPure ℕ 0 fun inp j => match inp, j with
    | ⟨.advQuery, _⟩, _ => (.emit .netQuery q₀, t)
    | ⟨.netReply, _⟩, j + 1 => (.emit .netQuery q₀, j)
    | ⟨.netReply, _⟩, 0 => (.emit .advReply (), 0)

private def maxEmitEnv (m : ℕ) : EnvComponent (adaptiveEnvSig n In Out Unit Unit) :=
  EnvComponent.ofPure ℕ m fun _ k => match k with
    | k + 1 => (.emit .advQuery (), k)
    | 0 => (.decide true, 0)

/-- `StepsLeft t N ts k j`: from scheduler state `ts`, with `k` emissions left to the environment
and `j` replies left to the adversary, the decision comes after exactly `N` more steps. -/
private def StepsLeft (t N : ℕ)
    (ts : SchedulerState (adaptiveEnvSig n In Out Unit Unit)
      (adaptiveNodeSig n In Out NetQ NetR View Unit Unit)) (k j : ℕ) : Prop :=
  ts.output = none ∧ ts.halted = ∅ ∧ match ts.token with
    | .env _ => N = k * (2 * t + 4) + 1
    | .node .adv ⟨.advQuery, _⟩ => N = k * (2 * t + 4) + 1 + (2 * t + 3)
    | .node .proto ⟨.netQuery, _⟩ => N = k * (2 * t + 4) + 1 + (2 * j + 2)
    | .node .adv ⟨.netReply, _⟩ => N = k * (2 * t + 4) + 1 + (2 * j + 1)
    | .node .proto ⟨.partyQuery, _⟩ => False

private theorem stepsLeft_emit {N k t : ℕ} (h : N + 1 = (k + 1) * (2 * t + 4) + 1) :
    N = k * (2 * t + 4) + 1 + (2 * t + 3) := by
  rw [Nat.succ_mul] at h
  omega

private theorem maxEmitEnv_step {m k e' : ℕ} {d : EnvDelivery (adaptiveEnvSig n In Out Unit Unit)}
    {o : EnvOutcome (adaptiveEnvSig n In Out Unit Unit)}
    (h : (o, e') ∈ ((maxEmitEnv m).handle d k).eval.support) :
    (k = 0 ∧ ∃ b, o = .decide b) ∨ (k = e' + 1 ∧ o = .emit .advQuery ()) := by
  rcases k with _ | k <;> cases (PMF.mem_support_pure_iff _ _).mp h
  · exact Or.inl ⟨rfl, _, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem maxCascadeAdv_reply {q₀ : UC.AdaptiveNetQ n In NetQ} {t j a' : ℕ}
    {r : UC.AdaptiveNetR Out NetR View}
    {o : PushOutcome (adaptiveAdvSig n In Out NetQ NetR View Unit Unit)}
    (h : (o, a') ∈ ((maxCascadeAdv q₀ t).handle ⟨.netReply, r⟩ j).eval.support) :
    (j = 0 ∧ a' = 0 ∧ o = .emit .advReply ()) ∨ (j = a' + 1 ∧ o = .emit .netQuery q₀) := by
  rcases j with _ | j <;> cases (PMF.mem_support_pure_iff _ _).mp h
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem adaptiveProtoComp_net_emit {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NetQ NetR View} {κ : ℕ} {C : Finset (Fin n)}
    {q : UC.AdaptiveNetQ n In NetQ} {s s'}
    {o : PushOutcome (adaptiveProtoSig n In Out NetQ NetR View)}
    (h : (o, s') ∈ ((adaptiveProtoComp mode P κ C).handle ⟨.netQuery, q⟩ s).eval.support) :
    ∃ r, o = .emit .netReply r := by
  supp_cases h [adaptiveProtoComp, adaptiveClosedProtoComp] with ⟨y, _, heq⟩
  cases heq
  exact ⟨_, rfl⟩

private theorem stepsLeft_step (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C : Finset (Fin n))
    (q₀ : UC.AdaptiveNetQ n In NetQ) (m t : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {ts ts'} {st st' : SystemState (execSystem (adaptiveProtoComp mode P κ C)
      (maxCascadeAdv q₀ t) (maxEmitEnv m))}
    (h : StepsLeft t (N + 1) ts st.env (st.node .adv))
    (hm : (ts', st') ∈ (step (execSystem (adaptiveProtoComp mode P κ C)
      (maxCascadeAdv q₀ t) (maxEmitEnv m)) ts st).eval.support) :
    StepsLeft t N ts' st'.env (st'.node .adv) := by
  obtain ⟨ho, hh, htok⟩ := h
  rcases ht : ts.token with d | ⟨_ | _, ⟨_ | _, x⟩⟩ <;> rw [ht] at htok <;> dsimp only at htok
  · supp_cases hm [step, ho, ht] with ⟨⟨o, e'⟩, hs, rfl, rfl⟩
    rcases maxEmitEnv_step hs with ⟨hk, _⟩ | ⟨hk, rfl⟩ <;> rw [hk] at htok
    · omega
    · exact ⟨ho, hh, stepsLeft_emit htok⟩
  · supp_cases hm [step, ho, ht, hh, Finset.notMem_empty, ↓reduceIte] with ⟨⟨o, a'⟩, hs, rfl, rfl⟩
    cases (PMF.mem_support_pure_iff _ _).mp hs
    refine ⟨ho, hh, ?_⟩
    rw [SystemState.updateNode_node_self]
    exact Nat.succ_injective htok
  · supp_cases hm [step, ho, ht, hh, Finset.notMem_empty, ↓reduceIte] with ⟨⟨o, a'⟩, hs, rfl, rfl⟩
    rcases maxCascadeAdv_reply hs with ⟨hj, _, rfl⟩ | ⟨hj, rfl⟩ <;> rw [hj] at htok
    · exact ⟨ho, hh, Nat.succ_injective htok⟩
    · refine ⟨ho, hh, ?_⟩
      rw [SystemState.updateNode_node_self]
      exact Nat.succ_injective htok
  · supp_cases hm [step, ho, ht, hh, Finset.notMem_empty, ↓reduceIte] with ⟨⟨o, p'⟩, hs, rfl, rfl⟩
    obtain ⟨r, rfl⟩ := adaptiveProtoComp_net_emit hs
    refine ⟨ho, hh, ?_⟩
    rw [SystemState.updateNode_node_ne st (by decide : PushRole.adv ≠ .proto)]
    exact Nat.succ_injective htok

private theorem output_none_of_stepsLeft (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C : Finset (Fin n))
    (q₀ : UC.AdaptiveNetQ n In NetQ) (m t : ℕ) (f : ℕ) :
    ∀ {N ts ts'} {st st' : SystemState (execSystem (adaptiveProtoComp mode P κ C)
      (maxCascadeAdv q₀ t) (maxEmitEnv m))}, f < N → StepsLeft t N ts st.env (st.node .adv) →
      (ts', st') ∈ (runFrom (execSystem (adaptiveProtoComp mode P κ C)
        (maxCascadeAdv q₀ t) (maxEmitEnv m)) f ts st).eval.support → ts'.output = none := by
  induction f with
  | zero =>
    intro N ts ts' st st' _ h hm
    supp_cases hm [runFrom_zero]
    exact h.1
  | succ f ih =>
    intro N ts ts' st st' hN h hm
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [runFrom_succ] at hm
    supp_cases hm with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
    exact ih (by omega) (stepsLeft_step mode P κ C q₀ m t (by omega) h h₁) h₂

/-- **`pushExecFuel` is exact for every adaptive protocol with a nonempty network-query type.**
Given a network query `q₀ : UC.AdaptiveNetQ n In NetQ`, for all budgets `m` and `t`, some
deterministic native adversary with at most `t` reply rounds and some environment with at most `m`
emissions time out with probability `1` below fuel `pushExecFuel m t` and with probability `0` from
there on. -/
theorem exists_eval_run_none_eq_ite_pushExecFuel (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (C₀ : ℕ → Finset (Fin n)) (κ : ℕ)
    (q₀ : UC.AdaptiveNetQ n In NetQ) (m t : ℕ) :
    ∃ (A : PushComponent (adaptiveAdvSig n In Out NetQ NetR View Unit Unit))
      (Z : EnvComponent (adaptiveEnvSig n In Out Unit Unit)),
      A.IsBounded 0 ∧ A.CascadeBounded (pushAdvCascadeSpec ..) t ∧ Z.IsBounded 0 ∧
        Z.EmitBounded m ∧ ∀ aux fuel,
          (run (execSystem (adaptivePushProtocol mode P C₀ κ) A Z) aux fuel).eval none =
            if fuel < pushExecFuel m t then 1 else 0 := by
  have hA : (maxCascadeAdv (Out := Out) (NetR := NetR) (View := View) q₀ t).CascadeBounded
      (pushAdvCascadeSpec ..) t := by
    refine ⟨fun k (j : ℕ) => j ≤ k, fun s hs => ?_, fun {k j inp o s'} hj hm => ?_⟩
    · cases (PMF.mem_support_pure_iff _ _).mp hs
      exact Nat.zero_le t
    · rcases inp with ⟨_ | _, _⟩
      · cases (PMF.mem_support_pure_iff _ _).mp hm
        exact le_rfl
      · rcases maxCascadeAdv_reply hm with ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Nat.zero_le t
        · exact ⟨(Nat.le_add_left 1 _).trans hj, Nat.le_sub_one_of_lt hj⟩
  have hZ : (maxEmitEnv (n := n) (In := In) (Out := Out) m).EmitBounded m := by
    refine ⟨fun k (j : ℕ) => j ≤ k, fun s hs => ?_, fun {k j d o s'} hj hm => ?_⟩
    · cases (PMF.mem_support_pure_iff _ _).mp hs
      exact le_rfl
    · rcases maxEmitEnv_step hm with ⟨_, _, rfl⟩ | ⟨rfl, rfl⟩
      · trivial
      · exact ⟨(Nat.le_add_left 1 _).trans hj, Nat.le_sub_one_of_lt hj⟩
  refine ⟨maxCascadeAdv q₀ t, maxEmitEnv m, PushComponent.isBounded_ofPure _ _ _, hA,
    EnvComponent.isBounded_ofPure _ _ _, hZ, fun aux fuel => ?_⟩
  split_ifs with hf
  · refine (PMF.apply_eq_one_iff _ _).mpr (Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨PMF.support_nonempty _, fun o ho => ?_⟩)
    rw [eval_run, eval_initSystem_execSystem] at ho
    supp_cases ho with ⟨_, ⟨e, he, a, ha, p, _, rfl⟩, ⟨ts, st⟩, hr, rfl⟩
    cases (PMF.mem_support_pure_iff _ _).mp he
    cases (PMF.mem_support_pure_iff _ _).mp ha
    exact output_none_of_stepsLeft mode P κ (C₀ κ) q₀ m t fuel hf ⟨rfl, rfl, rfl⟩ hr
  · exact eval_run_execSystem_none_eq_zero _ _ _ hZ hA (not_lt.mp hf) aux

end Fuel

end Cslib.Crypto.Protocols.UC.TypedPush
