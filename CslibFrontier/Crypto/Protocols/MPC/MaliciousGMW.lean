/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.HybridModel

import CslibFrontier.Tactic.PRHL

/-!
# Idealized `(F_CT, F_Com, F_ZK^Ω)`-Hybrid Compiler Step

This module proves Phase-3 commutation, honest correctness, and coalition-local malicious-with-abort
security for `realHybridExec` (`CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.HybridModel`), as an
intermediate idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid step motivated by
[GoldreichMicaliWigderson1987] and [Goldreich2004] toward `#1212`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.gmwMaliciousSim`: explicit ideal `AbortSimulator` built
  from any semi-honest coalition simulator `S_shC` and hybrid adversary `A` (extracting `x'_C` from
  Phase 1, programming Phase-2 `F_CT` coins via `S_shC`, emulating `F_ZK^Ω` locally against
  `(x'_C, r_C, recv_C)`, and issuing a unanimous abort iff `A` aborts or fails any check).

## Main results

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_correct_delivered`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_correct_empty`: honest execution of
  `realHybridExec proto W C (honestAdversary proto C) x` always delivers `proto`'s outputs, and any
  execution with `C = ∅` likewise delivers outputs without aborting.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_malicious_secure_stat_at`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_malicious_secure_at`: coalition-local
  `ε_sh`-statistical and exact equality malicious-with-abort security in the idealized
  `(F_CT, F_Com, F_ZK^Ω)`-hybrid model.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_statisticallyMaliciousSecure`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_perfectMaliciousSecure`: packaged
  `MPC.Malicious.StatisticallyMaliciousSecure .withAbort` and `PerfectMaliciousSecure .withAbort`
  statements over `idealHybridRealModel`.

## Scope

* Operates strictly in the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid model with hardcoded
  unanimous abort, transcript- and oracle-authenticated `F_ZK^Ω`, and unrestricted `noncomputable`
  simulation; compiling hybrid functionalities down to oblivious transfer and certifying `IsPPT`
  simulators remain open under `#1212`.
* Citations to [GoldreichMicaliWigderson1987] rest on DOI bibliographic metadata only; internal
  section or theorem numbers of the conference proceedings are not claimed.

## References

* O. Goldreich, S. Micali, and A. Wigderson, *How to play ANY mental game*, Proceedings of the
  19th Annual ACM Symposium on Theory of Computing (STOC '87), pp. 218–229, ACM (1987),
  doi:10.1145/28395.28420 [GoldreichMicaliWigderson1987].
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press (2004), Chapter 7, doi:10.1017/CBO9780511721656 [Goldreich2004].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.MaliciousGMW

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Probability
open scoped ENNReal

/-! ### Private Simulator-Side Phase-3 Emulation (`simSteps`) and `gmwMaliciousSim` -/

private noncomputable def simSteps {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (steps : Steps State Out sc)
    (x'C : (i : C) → In i.val) (rC : (i : C) → Coins i.val)
    (reconC : (i : C) → In i.val → Coins i.val → State i.val)
    (recvC : (i : C) → sc.Received i.val)
    (strat : ActiveStrategy (fun i => In i × Coins i) C AdvOut sc StA) (stA : StA) :
    PMF (Bool × AdvOut) :=
  match steps, strat with
  | .done _, .done finish =>
    (finish stA).map fun ⟨finOk, a⟩ => (allCorruptTrue C finOk, a)
  | .message (sender := sender) (receiver := receiver) send next,
      .message act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      if allCorruptTrue C cont = true ∧
          guardChecksOk (sender ∈ C) cand (fun val p =>
            decide (∀ hs : sender ∈ C,
              fZKProveVerify (x'C ⟨sender, hs⟩) (rC ⟨sender, hs⟩)
                (reconC ⟨sender, hs⟩) send val p.1 p.2 = true)) then
        (recvA stMid (fun i => (recvC i).1)).bind fun stNext =>
          simSteps next x'C rC (fun i xi ri => (reconC i xi ri, (recvC i).1))
            (fun i => (recvC i).2) nextStrat stNext
      else
        (onAbort stMid).map (false, ·)
  | .oracle (op := op) (parties := parties) query next, .oracle act onAbort recvA nextStrat =>
    (act stA).bind fun ⟨cont, cand, stMid⟩ =>
      if allCorruptTrue C cont = true ∧ ∀ s : Fin (spec.arity op),
          guardChecksOk (parties s ∈ C) (cand s) (fun q p =>
            decide (∀ hs : parties s ∈ C,
              fZKProveVerify (x'C ⟨parties s, hs⟩) (rC ⟨parties s, hs⟩)
                (reconC ⟨parties s, hs⟩) (query s) q p.1 p.2 = true)) then
        (recvA stMid (fun i => (recvC i).1)).bind fun stNext =>
          simSteps next x'C rC (fun i xi ri => (reconC i xi ri, (recvC i).1))
            (fun i => (recvC i).2) nextStrat stNext
      else
        (onAbort stMid).map (false, ·)

private theorem simSteps_ok_of_empty {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec} {AdvOut StA : Type}
    (steps : Steps State Out sc)
    (x'C : (i : (∅ : Finset (Fin m))) → In i.val)
    (rC : (i : (∅ : Finset (Fin m))) → Coins i.val)
    (reconC : (i : (∅ : Finset (Fin m))) → In i.val → Coins i.val → State i.val)
    (recvC : (i : (∅ : Finset (Fin m))) → sc.Received i.val)
    (strat : ActiveStrategy (fun i => In i × Coins i) (∅ : Finset (Fin m)) AdvOut sc StA)
    (stA : StA) {p : Bool × AdvOut}
    (hp : p ∈ (simSteps steps x'C rC reconC recvC strat stA).support) : p.1 = true := by
  induction steps generalizing StA with
  | done output =>
    cases strat with
    | done finish =>
      simp only [simSteps, PMF.mem_support_map_iff] at hp
      rcases hp with ⟨⟨_, a⟩, _, rfl⟩
      simp
  | message send next ih =>
    cases strat with
    | message act onAbort recvA nextStrat =>
      simp only [simSteps, PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨⟨cont, cand, stMid⟩, _, hp⟩
      split_ifs at hp with hcond
      · rw [PMF.mem_support_bind_iff] at hp
        rcases hp with ⟨stNext, _, hp⟩
        exact ih _ _ nextStrat stNext hp
      · exfalso
        exact hcond ⟨by simp,
          guardChecksOk_eq_true_iff.mpr fun h => absurd h (Finset.notMem_empty _)⟩
  | oracle query next ih =>
    cases strat with
    | oracle act onAbort recvA nextStrat =>
      simp only [simSteps, PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨⟨cont, cand, stMid⟩, _, hp⟩
      split_ifs at hp with hcond
      · rw [PMF.mem_support_bind_iff] at hp
        rcases hp with ⟨stNext, _, hp⟩
        exact ih _ _ nextStrat stNext hp
      · exfalso
        exact hcond ⟨by simp,
          fun _ => guardChecksOk_eq_true_iff.mpr fun h => absurd h (Finset.notMem_empty _)⟩

private noncomputable def simPhase23 {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (st1 : A.State1) (x'C : (i : C) → In i.val)
    (vC : (i : C) → PartyView In Coins sc i.val) : PMF (Bool × AdvOut) :=
  (A.phase2CoinToss st1 (fun i => (vC i).coins)).bind fun ⟨ok2, st2⟩ =>
    if allCorruptTrue C ok2 then
      simSteps proto.steps x'C (fun i => (vC i).coins) (fun _ xi ri => (xi, ri))
        (fun i => (vC i).received) A.phase3 st2
    else
      (A.onAbort2 st2).map (false, ·)

private theorem simPhase23_ok_of_empty {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    {AdvOut : Type} (A : ActiveAdversary proto (∅ : Finset (Fin m)) AdvOut)
    (st1 : A.State1) (x'C : (i : (∅ : Finset (Fin m))) → In i.val)
    (vC : (i : (∅ : Finset (Fin m))) → PartyView In Coins sc i.val)
    {p : Bool × AdvOut} (hp : p ∈ (simPhase23 proto ∅ A st1 x'C vC).support) : p.1 = true := by
  simp only [simPhase23, PMF.mem_support_bind_iff, allCorruptTrue_empty, ↓reduceIte] at hp
  rcases hp with ⟨⟨_, st2⟩, _, hp⟩
  exact simSteps_ok_of_empty proto.steps x'C _ _ _ A.phase3 st2 hp

private inductive GmwSimState {m : ℕ} {In : Fin m → Type} (C : Finset (Fin m)) (State1 : Type) where
  | aborted1 (st1 : State1)
  | committed (x'C : (i : C) → In i.val) (st1 : State1)

/-- Explicit ideal `AbortSimulator` for `realHybridExec` built from a coalition semi-honest
simulator `S_shC : CoalitionSimulator sc In Coins Out C` and hybrid adversary `A`. -/
noncomputable def gmwMaliciousSim {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    {C : Finset (Fin m)} (S_shC : CoalitionSimulator sc In Coins Out C)
    {AdvOut : Type} (A : ActiveAdversary proto C AdvOut) :
    AbortSimulator (Fin m) In Out C AdvOut where
  State := GmwSimState C A.State1
  chooseInput xC :=
    (A.phase1Commit xC).map fun ⟨comC, st1⟩ =>
      if hcom : ∀ i : C, (comC i).isSome then
        let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
        (fun i => some (x'C i), .committed x'C st1)
      else
        (fun _ => none, .aborted1 st1)
  decideDelivery st yC :=
    match st with
    | .aborted1 st1 => (A.onAbort1 st1).map fun a => (fun _ _ => false, a)
    | .committed x'C st1 =>
      (ProbComp.eval (S_shC x'C yC)).bind fun vC =>
        (simPhase23 proto C A st1 x'C vC).map fun ⟨ok, a⟩ => (fun _ _ => ok, a)

/-! ### Phase-3 Commutation and Factorization -/

private theorem guardChecksOk_verify_eq {m : ℕ} {In Coins : Fin m → Type} {StateI Val : Type}
    {C : Finset (Fin m)} {p : Prop} [Decidable p] {i : Fin m} (hp : p → i ∈ C)
    (comX : (j : Fin m) → In j) (comR : (j : Fin m) → Coins j)
    (recon : In i → Coins i → StateI) (nextFn : StateI → Val)
    (cand : p → Option (Val × In i × Coins i)) :
    (resolveGuard p (nextFn (recon (comX i) (comR i))) cand
        (verifyHybrid In Coins i (comX i) (comR i) recon nextFn)).isSome =
      guardChecksOk p cand (fun val p =>
        decide (∀ hs : i ∈ C,
          fZKProveVerify (C.restrict comX ⟨i, hs⟩) (C.restrict comR ⟨i, hs⟩)
            recon nextFn val p.1 p.2 = true)) := by
  rw [resolveGuard_isSome_eq_guardChecksOk, Bool.eq_iff_iff]
  simp only [guardChecksOk_eq_true_iff, verifyHybrid_apply]
  exact ⟨fun h hm => let ⟨v, p, hc, hv⟩ := h hm; ⟨v, p, hc, decide_eq_true fun _ => hv⟩,
    fun h hm => let ⟨v, p, hc, hv⟩ := h hm; ⟨v, p, hc, of_decide_eq_true hv (hp hm)⟩⟩

private theorem message_round_comm {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sender receiver : Fin m} {Msg : Type}
    {sc : Schedule m spec} {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (send : State sender → Msg)
    (next : Steps
      (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i) Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA → PMF (((i : C) → Bool) ×
      ((sender ∈ C) → Option (Msg × In sender × Coins sender)) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid →
      ((i : C) → (Round.message (spec := spec) sender receiver Msg).Received i.val) → PMF StNext)
    (nextStrat : ActiveStrategy (fun i => In i × Coins i) C AdvOut sc StNext) (stA : StA)
    (ih : ∀ recon' stNext,
      execSteps true (verifyHybrid In Coins) next W comX comR recon' nextStrat stNext =
        (next.evalWith W (fun i => recon' i (comX i) (comR i))).bind fun r_tail =>
          (simSteps next (C.restrict comX) (C.restrict comR) (fun i => recon' i.val)
              (fun i => r_tail i.val) nextStrat stNext).map fun ⟨ok, a⟩ =>
            ⟨fun i _ =>
              if ok then some (next.outputAt i (recon' i (comX i) (comR i)) (r_tail i)) else none,
              a⟩) :
    execSteps true (verifyHybrid In Coins) (Steps.message send next) W comX comR recon
        (ActiveStrategy.message act onAbort recvA nextStrat) stA =
      ((Steps.message send next).evalWith W (fun i => recon i (comX i) (comR i))).bind fun recv =>
        (simSteps (Steps.message send next) (C.restrict comX) (C.restrict comR)
            (fun i => recon i.val) (fun i => recv i.val)
            (ActiveStrategy.message act onAbort recvA nextStrat) stA).map fun ⟨ok, a⟩ =>
          ⟨fun i _ => if ok then some ((Steps.message send next).outputAt i
            (recon i (comX i) (comR i)) (recv i)) else none, a⟩ := by
  let mHon := send (recon sender (comX sender) (comR sender))
  simp only [execSteps_message, Steps.evalWith_message, simSteps, rhl_inline]
  rhl_swap right a to_front
  refine congrArg (PMF.bind (act stA)) (funext fun ⟨cont, cand, stMid⟩ => ?_)
  dsimp only
  rw [Bool.true_or, ite_eq_left rfl]
  rw [← guardChecksOk_verify_eq id comX comR (recon sender) send cand]
  split_ifs with hcond
  · have hm : (resolveGuard (sender ∈ C) mHon cand
        (verifyHybrid In Coins sender (comX sender) (comR sender) (recon sender) send)).get
          hcond.2 = mHon :=
      resolveGuard_sound
        (fun _ _ hv => fZKProveVerify_sound (by simpa [verifyHybrid_apply] using hv))
    rw [hm]
    simp only [PMF.map_bind]
    rhl_swap right a to_front
    exact congrArg (PMF.bind _) (funext fun stNext => ih _ stNext)
  · simp [PMF.map_comp, Function.comp_def, PMF.bind_const]

private theorem oracle_round_comm {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA StMid StNext : Type}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (act : StA → PMF (((i : C) → Bool) ×
      ((s : Fin (spec.arity op)) → (parties s ∈ C) →
        Option (spec.Query op s × In (parties s) × Coins (parties s))) × StMid))
    (onAbort : StMid → PMF AdvOut)
    (recvA : StMid → ((i : C) → (Round.oracle op parties).Received i.val) → PMF StNext)
    (nextStrat : ActiveStrategy (fun i => In i × Coins i) C AdvOut sc StNext) (stA : StA)
    (ih : ∀ recon' stNext,
      execSteps true (verifyHybrid In Coins) next W comX comR recon' nextStrat stNext =
        (next.evalWith W (fun i => recon' i (comX i) (comR i))).bind fun r_tail =>
          (simSteps next (C.restrict comX) (C.restrict comR) (fun i => recon' i.val)
              (fun i => r_tail i.val) nextStrat stNext).map fun ⟨ok, a⟩ =>
            ⟨fun i _ =>
              if ok then some (next.outputAt i (recon' i (comX i) (comR i)) (r_tail i)) else none,
              a⟩) :
    execSteps true (verifyHybrid In Coins) (Steps.oracle query next) W comX comR recon
        (ActiveStrategy.oracle act onAbort recvA nextStrat) stA =
      ((Steps.oracle query next).evalWith W (fun i => recon i (comX i) (comR i))).bind fun recv =>
        (simSteps (Steps.oracle query next) (C.restrict comX) (C.restrict comR)
            (fun i => recon i.val) (fun i => recv i.val)
            (ActiveStrategy.oracle act onAbort recvA nextStrat) stA).map fun ⟨ok, a⟩ =>
          ⟨fun i _ => if ok then some ((Steps.oracle query next).outputAt i
            (recon i (comX i) (comR i)) (recv i)) else none, a⟩ := by
  let qHon := fun s => query s (recon (parties s) (comX (parties s)) (comR (parties s)))
  rw [execSteps_oracle, Steps.evalWith_oracle]
  simp only [simSteps, PMF.bind_map, PMF.map_bind, Function.comp_def,
    Cslib.Tactic.PRHL.pmfBindBindNamed]
  rhl_swap right a to_front
  refine congrArg (PMF.bind (act stA)) (funext fun ⟨cont, cand, stMid⟩ => ?_)
  dsimp only
  rw [Bool.true_or, ite_eq_left rfl]
  have hslot : ∀ s, (resolveGuard (parties s ∈ C) (qHon s) (cand s)
        (verifyHybrid In Coins (parties s) (comX (parties s)) (comR (parties s))
          (recon (parties s)) (query s))).isSome =
      guardChecksOk (parties s ∈ C) (cand s) (fun q p =>
        decide (∀ hs : parties s ∈ C,
          fZKProveVerify (C.restrict comX ⟨parties s, hs⟩) (C.restrict comR ⟨parties s, hs⟩)
            (recon (parties s)) (query s) q p.1 p.2 = true)) := fun s =>
    guardChecksOk_verify_eq id comX comR (recon (parties s)) (query s) (cand s)
  simp_rw [← hslot]
  split_ifs with hcond
  · have hq : (fun s => (resolveGuard _ (qHon s) (cand s) _).get (hcond.2 s)) = qHon :=
      funext fun s =>
        resolveGuard_sound
          (fun _ _ hv => fZKProveVerify_sound (by simpa [verifyHybrid_apply] using hv))
    rw [hq]
    refine congrArg (PMF.bind (ProbComp.eval (W op qHon))) (funext fun ans => ?_)
    simp only [PMF.map_bind]
    rhl_swap right a to_front
    exact congrArg (PMF.bind _) (funext fun stNext => ih _ stNext)
  · simp [PMF.map_comp, Function.comp_def, PMF.bind_const]

private theorem realSteps_eq_evalWith_bind_simSteps {m : ℕ} {spec : MultiOracleSpec}
    {In Coins State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (steps : Steps State Out sc) (W : MultiOracleWorld spec)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (strat : ActiveStrategy (fun i => In i × Coins i) C AdvOut sc StA) (stA : StA) :
    execSteps true (verifyHybrid In Coins) steps W comX comR recon strat stA =
      (steps.evalWith W (fun i => recon i (comX i) (comR i))).bind fun recv =>
        (simSteps steps (C.restrict comX) (C.restrict comR) (fun i => recon i.val)
            (fun i => recv i.val) strat stA).map fun ⟨ok, a⟩ =>
          ⟨fun i _ =>
            if ok then some (steps.outputAt i (recon i (comX i) (comR i)) (recv i)) else none,
            a⟩ := by
  induction steps generalizing StA with
  | done output =>
    cases strat with
    | done finish =>
      rw [execSteps_done]
      simp [simSteps, Steps.outputAt, PMF.map_comp, Function.comp_def]
  | message send next ih =>
    cases strat with
    | message act onAbort recvA nextStrat =>
      exact message_round_comm send next W comX comR recon act onAbort recvA nextStrat stA
        (fun recon' stNext => ih recon' nextStrat stNext)
  | oracle query next ih =>
    cases strat with
    | oracle act onAbort recvA nextStrat =>
      exact oracle_round_comm query next W comX comR recon act onAbort recvA nextStrat stA
        (fun recon' stNext => ih recon' nextStrat stNext)

/-! ### Phase 1–3 Factorization Helpers -/

private noncomputable def phase23Kernel {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (st1 : A.State1) (x'C : (i : C) → In i.val)
    (p : ((i : C) → PartyView In Coins sc i.val) × ((i : Fin m) → Out i)) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (simPhase23 proto C A st1 x'C p.1).map fun ⟨ok, a⟩ =>
    ⟨fun i _ => if ok then some (p.2 i) else none, a⟩

private theorem realHybridExec_eq_bind_realJoint {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) :
    realHybridExec proto W C A x =
      (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
        if hcom : ∀ i : C, (comC i).isSome then
          let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
          (proto.realJoint W C (patchInput C x x'C)).bind (phase23Kernel proto C A st1 x'C)
        else
          (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩ := by
  rw [realHybridExec_eq]
  refine congrArg (PMF.bind _) (funext fun ⟨comC, st1⟩ => ?_)
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom]
    let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
    let x' := patchInput C x x'C
    simp only [Protocol.realJoint, Protocol.evalWith_eq, phase23Kernel, simPhase23, Prod.map,
      Finset.restrict, rhl_inline]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rhl_swap right a to_front
    refine congrArg (PMF.bind _) (funext fun ⟨ok2, st2⟩ => ?_)
    dsimp only
    by_cases hok2 : allCorruptTrue C ok2 = true
    · simp only [hok2, ↓reduceIte, realSteps_eq_evalWith_bind_simSteps, Protocol.outputOfView]
      refine congrArg (PMF.bind _) (funext fun recv => ?_)
      simp only [restrict_patchInput]; rfl
    · simp only [hok2, Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def,
        PMF.bind_const]
  · rw [dite_eq_right hcom, dite_eq_right hcom]

private theorem idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f) {C : Finset (Fin m)}
    (S_shC : CoalitionSimulator sc In Coins Out C) {AdvOut : Type}
    (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) :
    idealWithAbort fOpt C (gmwMaliciousSim proto S_shC A) x =
      (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
        if hcom : ∀ i : C, (comC i).isSome then
          let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
          (ProbComp.eval (idealJoint f C S_shC (patchInput C x x'C))).bind
            (phase23Kernel proto C A st1 x'C)
        else
          (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩ := by
  dsimp only [idealWithAbort, gmwMaliciousSim]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨comC, st1⟩ => ?_)
  dsimp only [Function.comp_def]
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom]
    let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
    dsimp only
    rw [patchOptInput_some_patchInput, hfOpt _, eval_idealJoint, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    rw [PMF.bind_map, PMF.map_bind, restrict_patchInput]
    refine congrArg (PMF.bind _) (funext fun vC => ?_)
    dsimp only [phase23Kernel, Function.comp_def]
    rw [PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun ⟨ok, a⟩ hp => ?_
    refine ExecutionOutcome.ext (funext fun i => funext fun hi => ?_) rfl
    by_cases hne : C.Nonempty
    · simp [hne]
    · have hC : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hC
      have hok : ok = true := simPhase23_ok_of_empty proto A st1 _ vC hp
      simp [hne, hok]
  · rw [dite_eq_right hcom, dite_eq_right hcom]
    dsimp only
    have hne : C.Nonempty := by
      by_contra h
      exact hcom fun i =>
        (Finset.notMem_empty i.val (Finset.not_nonempty_iff_eq_empty.mp h ▸ i.property)).elim
    simp only [PMF.map_comp, Function.comp_def, hne, ↓reduceIte, Bool.false_eq_true, PMF.bind_const]

/-! ### Correctness and Idealized `(F_CT, F_Com, F_ZK^Ω)`-Hybrid Security Theorems -/

/-- Honest execution (`honestAdversary`) never aborts and delivers `proto`'s outputs. -/
theorem idealHybrid_correct_delivered {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) (x : (i : Fin m) → In i)
    {o : ExecutionOutcome (Fin m) Out C Unit}
    (ho : o ∈ (realHybridExec proto W C (honestAdversary proto C) x).support) :
    o.Delivered := by
  rw [realHybridExec_honestAdversary, PMF.mem_support_map_iff] at ho
  rcases ho with ⟨_, _, rfl⟩
  exact fun _ _ => rfl

/-- When `C = ∅` (all parties honest), every supported outcome of `realHybridExec` delivers
outputs (`o.Delivered`) for any active adversary. -/
theorem idealHybrid_correct_empty {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) {AdvOut : Type}
    (A : ActiveAdversary proto (∅ : Finset (Fin m)) AdvOut)
    (x : (i : Fin m) → In i) {o : ExecutionOutcome (Fin m) Out (∅ : Finset (Fin m)) AdvOut}
    (ho : o ∈ (realHybridExec proto W ∅ A x).support) : o.Delivered := by
  rw [realHybridExec_eq_bind_realJoint, PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨⟨comC, st1⟩, _, ho⟩
  have hcom : ∀ i : (∅ : Finset (Fin m)), (comC i).isSome := fun i =>
    (Finset.notMem_empty i.val i.property).elim
  dsimp only at ho
  rw [dite_eq_left hcom, PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨⟨vC, _⟩, _, ho⟩
  simp only [phase23Kernel, PMF.mem_support_map_iff] at ho
  rcases ho with ⟨⟨ok, _⟩, hp, rfl⟩
  have hok : ok = true := simPhase23_ok_of_empty proto A st1 _ _ hp
  simp only [hok, ↓reduceIte]
  exact fun _ _ => rfl

/-- **Coalition-Local Idealized Hybrid Malicious Security (Statistical Regime)**: intermediate
`(F_CT, F_Com, F_ZK^Ω)`-hybrid compilation step motivated by [GoldreichMicaliWigderson1987] and
[Goldreich2004] toward `#1212`. If `proto` satisfies `ε_sh`-statistical semi-honest privacy for
coalition `C`, then `realHybridExec proto` achieves `ε_sh`-statistical malicious-with-abort
indistinguishability against every adversary `A` controlling `C`, with hardcoded unanimous abort
and unrestricted simulation. -/
theorem idealHybrid_malicious_secure_stat_at {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (fOpt : OptFunctionality (Fin m) In Out) (hfOpt : OptAgreesOnSome fOpt f)
    {C : Finset (Fin m)} (S_shC : CoalitionSimulator sc In Coins Out C) {ε_sh : ℝ≥0∞}
    (hsh : ∀ x' : (i : Fin m) → In i,
      CloseTo (ProbComp.eval (idealJoint f C S_shC x')) (proto.realJoint W C x') ε_sh)
    {AdvOut : Type} (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    CloseTo (realHybridExec proto W C A x)
      (idealWithAbort fOpt C (gmwMaliciousSim proto S_shC A) x) ε_sh := by
  rw [realHybridExec_eq_bind_realJoint,
    idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint proto f fOpt hfOpt S_shC A x]
  refine CloseTo.bind_right (A.phase1Commit (C.restrict x)) fun ⟨comC, st1⟩ _ => ?_
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom]
    exact (hsh (patchInput C x fun i => (comC i).get (hcom i))).symm.bind_left _
  · rw [dite_eq_right hcom, dite_eq_right hcom]
    exact (CloseTo.refl _).mono bot_le

/-- **Coalition-Local Idealized Hybrid Malicious Security (Exact Regime)**: intermediate
`(F_CT, F_Com, F_ZK^Ω)`-hybrid compilation step with exact distributional equality. -/
theorem idealHybrid_malicious_secure_at {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (fOpt : OptFunctionality (Fin m) In Out) (hfOpt : OptAgreesOnSome fOpt f)
    {C : Finset (Fin m)} (S_shC : CoalitionSimulator sc In Coins Out C)
    (hsh : ∀ x' : (i : Fin m) → In i,
      ProbComp.eval (idealJoint f C S_shC x') = proto.realJoint W C x')
    {AdvOut : Type} (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    realHybridExec proto W C A x =
      idealWithAbort fOpt C (gmwMaliciousSim proto S_shC A) x := by
  rw [realHybridExec_eq_bind_realJoint,
    idealWithAbort_gmwMaliciousSim_eq_bind_idealJoint proto f fOpt hfOpt S_shC A x]
  refine congrArg (PMF.bind _) (funext fun ⟨comC, st1⟩ => ?_)
  dsimp only
  by_cases hcom : ∀ i : C, (comC i).isSome
  · rw [dite_eq_left hcom, dite_eq_left hcom, ← hsh]
  · rw [dite_eq_right hcom, dite_eq_right hcom]

/-- Packaged `MPC.Malicious.StatisticallyMaliciousSecure .withAbort` statement over
`idealHybridRealModel` from threshold statistical semi-honest privacy. -/
theorem idealHybrid_statisticallyMaliciousSecure {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} {k : ℕ}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) {ε_sh : ℝ≥0∞}
    (hsh : StatisticallySemiHonestPrivateLe k proto W f S_sh ε_sh) :
    StatisticallyMaliciousSecure .withAbort k ε_sh (idealHybridRealModel proto W) fOpt :=
  fun C hC ⟨_, A⟩ => ⟨gmwMaliciousSim proto (S_sh C) A,
    idealHybrid_malicious_secure_stat_at proto W f fOpt hfOpt (S_sh C) (hsh C hC) A⟩

/-- Packaged `MPC.Malicious.PerfectMaliciousSecure .withAbort` statement over
`idealHybridRealModel` from threshold perfect semi-honest privacy. -/
theorem idealHybrid_perfectMaliciousSecure {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} {k : ℕ}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (fOpt : OptFunctionality (Fin m) In Out)
    (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (hsh : PerfectSemiHonestPrivateLe k proto W f S_sh) :
    PerfectMaliciousSecure .withAbort k (idealHybridRealModel proto W) fOpt :=
  fun C hC ⟨_, A⟩ => ⟨gmwMaliciousSim proto (S_sh C) A,
    idealHybrid_malicious_secure_at proto W f fOpt hfOpt (S_sh C) (hsh C hC) A⟩

end Cslib.Crypto.Protocols.MPC.MaliciousGMW
