/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Commitment
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
import CslibFrontier.Tactic.SuppCases

/-!
# Native Push Environments and Simulator Adapter for Commitment Impossibility

This module defines the native four-emission push environments `pushCorruptReceiverEnv` (`C = {1}`)
and `pushCorruptCommitterEnv` (`C = {0}`), the bounded cascade-unrolling adapter `pullOfPushSim`
converting any cascade-bounded native `PushCommitmentSim` (including yielding or halting
simulators) into a pull-model `PlainCommitmentSim`, and their polynomial call/cascade/emission
budgets.

It is consumed by
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentStep.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentLaws.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentBinding.lean`, and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/Commitment.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.PushCommitmentSim`: native push simulator facing
  `ucPushProtocol fcom.toProtocol C` with the dummy-adversary interface of a plain-model
  commitment scheme.
* `Cslib.Crypto.Protocols.UC.TypedPush.pullOfPushAdvLoop?`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pullOfPushSim`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushSimToPullPoly`: bounded cascade-unrolling adapter and
  its polynomial call-budget overhead `(pS + 2) * (pS + 1)`.
* `Cslib.Crypto.Protocols.UC.TypedPush.RecEnvState`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushCorruptReceiverEnv`: native four-emission
  corrupted-receiver environment (`C = {1}`).
* `Cslib.Crypto.Protocols.UC.TypedPush.CommEnvState`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushCorruptCommitterEnv`: native four-emission
  corrupted-committer equivocation environment (`C = {0}`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.pullOfPushSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushCorruptReceiverEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushCorruptCommitterEnv_polyBounded`: polynomial
  call/cascade/emission budget certificates.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2
  and Theorem 6 (background inspiration for this statistical, call-bounded adaptation).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and single-token push
  activation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Native push simulator adapter and environments -/

section NativeDefs

private theorem mem_support_eval_pure {α : Type} {a b : α}
    (h : b ∈ (ProbComp.eval (PFunctor.FreeM.pure a)).support) : b = a := by
  change b ∈ (ProbComp.eval (pure a)).support at h
  rw [ProbComp.eval_pure] at h
  simpa using h

variable {CommitMsg OpenMsg : Type}

/-- Native `UC.TypedPush` simulator facing `ucPushProtocol fcom.toProtocol C` with the
dummy-adversary interface of a plain-model commitment scheme. -/
abbrev PushCommitmentSim (CommitMsg OpenMsg : Type) : Type 1 :=
  PushAdversary
    (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
    (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))
    (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput))

/-- Unroll at most `k` activations of a native push adversary against a pull-model network oracle,
returning `none` when the adversary yields, halts, or exhausts `k`. -/
@[expose] def pullOfPushAdvLoop? {AdvQ AdvR NetQ NetR : Type}
    (C : PushComponent (pushAdvSig AdvQ AdvR NetQ NetR)) :
    ℕ → PortInput (pushAdvSig AdvQ AdvR NetQ NetR) → C.State →
      ProbOracleComp (UC.netSpec NetQ NetR) (Option AdvR × C.State)
  | 0, _, s => pure (none, s)
  | k + 1, inp, s =>
    ProbOracleComp.sample (C.handle inp s) >>= fun x =>
      match x.1 with
      | .emit .advReply r => pure (some r, x.2)
      | .emit .netQuery nq =>
        ProbOracleComp.query (spec := UC.netSpec NetQ NetR) nq >>= fun nr =>
          pullOfPushAdvLoop? C k ⟨.netReply, nr⟩ x.2
      | .yield | .halt => pure (none, x.2)

/-- Convert a native `PushCommitmentSim` with cascade budget `t` into a pull-model
`PlainCommitmentSim`, mapping `.yield`/`.halt` to `.inl none` (which terminates both
`corruptReceiverEnv` and `simulatedTranscriptGame` with `false`). -/
@[expose] def pullOfPushSim (S : PushCommitmentSim CommitMsg OpenMsg) (t : ℕ → ℕ) :
    PlainCommitmentSim CommitMsg OpenMsg :=
  fun κ _ => {
    State := (S κ).State
    init := (S κ).init
    handle q s := (fun x => (x.1.getD (.inl none), x.2)) <$>
      pullOfPushAdvLoop? (S κ) (t κ + 2) ⟨.advQuery, q⟩ s
  }

/-- Polynomial call-budget overhead `(pS + 2) * (pS + 1)` of `pullOfPushSim S pS.eval`. -/
@[expose] noncomputable def pushSimToPullPoly (pS : Polynomial ℕ) : Polynomial ℕ :=
  (pS + 2) * (pS + 1)

private theorem isQueryBounded_pullOfPushAdvLoop? {AdvQ AdvR NetQ NetR : Type}
    {C : PushComponent (pushAdvSig AdvQ AdvR NetQ NetR)} {t : ℕ} (hC : C.IsBounded t) :
    ∀ k inp s, OracleComp.IsQueryBounded (pullOfPushAdvLoop? C k inp s) (k * (t + 1))
  | 0, _, _ => by
    rw [Nat.zero_mul]
    exact .pure _ 0
  | k + 1, inp, s => by
    rw [show (k + 1) * (t + 1) = t + (1 + k * (t + 1)) by ring]
    refine (Machine.isQueryBounded_sample (hC.2 inp s)).bind (m := 1 + k * (t + 1))
      fun ⟨out, s'⟩ => ?_
    rcases out with ⟨_ | _, _⟩ | _ | _
    · exact .pure _ _
    · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun nr =>
        isQueryBounded_pullOfPushAdvLoop? hC k ⟨.netReply, nr⟩ s'
    · exact .pure _ _
    · exact .pure _ _

/-- If a native `PushCommitmentSim` has polynomial call-and-cascade budget `pS`, then
`pullOfPushSim S pS.eval` has polynomial call budget `pushSimToPullPoly pS`. -/
theorem pullOfPushSim_polyBounded {S : PushCommitmentSim CommitMsg OpenMsg} {pS : Polynomial ℕ}
    (hS : S.PolyBounded pS) :
    (pullOfPushSim S pS.eval).PolyBounded (pushSimToPullPoly pS) := fun κ _ => by
  have hB : (S κ).IsBounded (pS.eval κ) := (hS κ).1
  simp only [pushSimToPullPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  refine ⟨hB.1.mono (by nlinarith), fun q s => ?_⟩
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_pullOfPushAdvLoop? hB (pS.eval κ + 2) ⟨.advQuery, q⟩ s)

/-- Local state of the native four-emission corrupted-receiver environment
`pushCorruptReceiverEnv`. -/
inductive RecEnvState (CommitMsg : Type) : Type
  /-- Waiting for `.start`. -/
  | start
  /-- Sent `commit b` to party `0`, awaiting reply. -/
  | afterCommit
  /-- Sent `readCommit` to adversary, awaiting commit message. -/
  | afterReadCommit
  /-- Sent `openCom` to party `0`, remembering commit message `c`. -/
  | afterOpen (c : CommitMsg)
  /-- Sent `readOpen` to adversary, remembering commit message `c`. -/
  | afterReadOpen (c : CommitMsg)
  /-- Finished deciding. -/
  | done
  deriving DecidableEq, Repr

/-- Native four-emission corrupted-receiver environment (`C = {1}`) for `UC.TypedPush`: follows
`corruptReceiverEnv scheme b` and immediately decides `false` on `.resume` or any unexpected
delivery. -/
@[expose] def pushCorruptReceiverEnv (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (b : Bool) :
    PushEnvironment (Fin 2 × CommitmentInput) (Option CommitmentOutput)
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) := fun κ => {
  State := RecEnvState CommitMsg
  init := pure .start
  handle d s := match d, s with
    | .start _, .start => pure (.emit .partyQuery (0, .commit b), .afterCommit)
    | .deliver ⟨.partyReply, _⟩, .afterCommit =>
      pure (.emit .advQuery (.inr .readCommit), .afterReadCommit)
    | .deliver ⟨.advReply, .inr (.commitMsg (some c))⟩, .afterReadCommit =>
      pure (.emit .partyQuery (0, .openCom), .afterOpen c)
    | .deliver ⟨.partyReply, _⟩, .afterOpen c =>
      pure (.emit .advQuery (.inr .readOpen), .afterReadOpen c)
    | .deliver ⟨.advReply, .inr (.openMsg (some o))⟩, .afterReadOpen c => do
      let res ← scheme.verify κ c o
      return (.decide (decide (res = some b)), .done)
    | _, _ => pure (.decide false, .done)
}

private def recEnvBudget : RecEnvState CommitMsg → ℕ
  | .start => 4
  | .afterCommit => 3
  | .afterReadCommit => 2
  | .afterOpen _ => 1
  | .afterReadOpen _ => 0
  | .done => 0

/-- If `scheme.verify` has polynomial call budget `pV`, then `pushCorruptReceiverEnv scheme b` has
polynomial sampling-and-emission budget `pV + 4`. -/
theorem pushCorruptReceiverEnv_polyBounded {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pV : Polynomial ℕ} (hV : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ))
    (b : Bool) :
    (pushCorruptReceiverEnv scheme b).PolyBounded (pV + 4) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
  refine ⟨⟨.pure _ _, fun d s => ?_⟩, fun k s => recEnvBudget s ≤ k, fun _ hs => ?_, ?_⟩
  · rcases d with _ | ⟨p, r⟩ | _ <;> [skip; cases p; skip] <;> cases s <;>
      dsimp only [pushCorruptReceiverEnv]
    any_goals exact .pure _ _
    all_goals rcases r with _ | ⟨(_ | _) | (_ | _) | _⟩ <;> try exact .pure _ _
    refine ((hV κ _ _).bind (m := 0) fun _ => .pure _ 0).mono ?_
    omega
  · supp_cases hs [pushCorruptReceiverEnv]
    simp only [recEnvBudget]
    omega
  · rintro k s d out s' hk hmem
    dsimp only [pushCorruptReceiverEnv] at s s' hmem
    rcases d with _ | ⟨p, r⟩ | _ <;> [skip; cases p; skip] <;> cases s <;>
      dsimp only [pushCorruptReceiverEnv] at hmem
    all_goals
      first
      | (rcases Prod.mk.inj (mem_support_eval_pure hmem) with ⟨rfl, rfl⟩
         first
         | trivial
         | (simp only [recEnvBudget] at hk ⊢
            omega))
      | (rcases r with _ | ⟨(_ | c) | (_ | o) | _⟩ <;>
           first
           | (rcases Prod.mk.inj (mem_support_eval_pure hmem) with ⟨rfl, rfl⟩
              first
              | trivial
              | (simp only [recEnvBudget] at hk ⊢
                 omega))
           | (supp_cases hmem
              trivial))

/-- Local state of the native four-emission corrupted-committer equivocation environment
`pushCorruptCommitterEnv`. -/
inductive CommEnvState (SimState : Type) : Type
  /-- Waiting for `.start`. -/
  | start
  /-- Sent `deliverCommit c` to adversary, carrying `simCommit` post-state `(st₁, recDel₁)`. -/
  | afterDeliverCommit (st₁ : SimState) (recDel₁ : Bool)
  /-- Queried receiver `1` for receipt, carrying `simCommit` post-state `(st₁, recDel₁)`. -/
  | afterRecQuery (st₁ : SimState) (recDel₁ : Bool)
  /-- Sent `deliverOpen o` to adversary. -/
  | afterDeliverOpen
  /-- Queried receiver `1` for opening. -/
  | afterOpenQuery
  /-- Finished deciding. -/
  | done

/-- Native four-emission corrupted-committer equivocation environment (`C = {0}`) for
`UC.TypedPush`: runs `simCommit S₁ κ` and `simOpen S₁ b κ`, and immediately decides `false` on
`.resume` or any unexpected delivery. -/
@[expose] def pushCorruptCommitterEnv (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (b : Bool) :
    PushEnvironment (Fin 2 × CommitmentInput) (Option CommitmentOutput)
      (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) := fun κ => {
  State := CommEnvState (S₁ κ {1}).State
  init := pure .start
  handle d s := match d, s with
    | .start _, .start => do
      let ((r₁, st₁), recDel₁) ← simCommit S₁ κ
      match r₁ with
      | .inr (.commitMsg (some c)) =>
        return (.emit .advQuery (.inr (.deliverCommit c)), .afterDeliverCommit st₁ recDel₁)
      | _ => return (.decide false, .done)
    | .deliver ⟨.advReply, _⟩, .afterDeliverCommit st₁ recDel₁ =>
      pure (.emit .partyQuery (1, .query), .afterRecQuery st₁ recDel₁)
    | .deliver ⟨.partyReply, some .receipt⟩, .afterRecQuery st₁ recDel₁ => do
      let r₂ ← simOpen S₁ b κ st₁ recDel₁
      match r₂ with
      | .inr (.openMsg (some o)) =>
        return (.emit .advQuery (.inr (.deliverOpen o)), .afterDeliverOpen)
      | _ => return (.decide false, .done)
    | .deliver ⟨.advReply, _⟩, .afterDeliverOpen =>
      pure (.emit .partyQuery (1, .query), .afterOpenQuery)
    | .deliver ⟨.partyReply, openOut⟩, .afterOpenQuery =>
      pure (.decide (decide (openOut = some (.opened b))), .done)
    | _, _ => pure (.decide false, .done)
}

private def commEnvBudget {SimState : Type} : CommEnvState SimState → ℕ
  | .start => 4
  | .afterDeliverCommit _ _ => 3
  | .afterRecQuery _ _ => 2
  | .afterDeliverOpen => 1
  | .afterOpenQuery => 0
  | .done => 0

/-- If `S₁` at `C = {1}` has polynomial call budget `pS₁`, then `pushCorruptCommitterEnv S₁ b` has
polynomial sampling-and-emission budget `2 * pS₁ + 4`. -/
theorem pushCorruptCommitterEnv_polyBounded {S₁ : PlainCommitmentSim CommitMsg OpenMsg}
    {pS₁ : Polynomial ℕ} (hS₁ : ∀ κ, (S₁ κ {1}).IsBounded (pS₁.eval κ)) (b : Bool) :
    (pushCorruptCommitterEnv S₁ b).PolyBounded (2 * pS₁ + 4) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  refine ⟨⟨.pure _ _, fun d s => ?_⟩, fun k s => commEnvBudget s ≤ k, fun _ hs => ?_, ?_⟩
  · rcases d with _ | ⟨p, r⟩ | _ <;> [skip; cases p; skip] <;> cases s <;>
      dsimp only [pushCorruptCommitterEnv]
    all_goals try exact .pure _ _
    all_goals try (rcases r with _ | (_ | _) <;> exact .pure _ _)
    · refine ((isQueryBounded_simCommit (hS₁ κ)).bind (m := 0) fun ⟨⟨r₁, _⟩, _⟩ => ?_).mono
        (by omega)
      rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> exact .pure _ 0
    · rcases r with _ | (_ | _) <;> try exact .pure _ _
      refine ((isQueryBounded_simOpen (hS₁ κ) b _ _).bind (m := 0) fun r₂ => ?_).mono (by omega)
      rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> exact .pure _ 0
  · supp_cases hs [pushCorruptCommitterEnv]
    simp only [commEnvBudget]
    omega
  · rintro k s d out s' hk hmem
    dsimp only [pushCorruptCommitterEnv] at s s' hmem
    rcases d with _ | ⟨p, r⟩ | _ <;> [skip; cases p; skip] <;> cases s <;>
      dsimp only [pushCorruptCommitterEnv] at hmem
    all_goals
      first
      | (rcases Prod.mk.inj (mem_support_eval_pure hmem) with ⟨rfl, rfl⟩
         first
         | trivial
         | (simp only [commEnvBudget] at hk ⊢
            omega))
      | (rcases r with _ | (_ | _) <;>
           first
           | (rcases Prod.mk.inj (mem_support_eval_pure hmem) with ⟨rfl, rfl⟩
              trivial)
           | (supp_cases hmem with ⟨r₂, _, hEq⟩
              rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;>
                (rcases Prod.mk.inj (mem_support_eval_pure hEq) with ⟨rfl, rfl⟩
                 first
                 | trivial
                 | (simp only [commEnvBudget] at hk ⊢
                    omega))))
      | (supp_cases hmem with ⟨⟨⟨r₁, _⟩, _⟩, _, hEq⟩
         rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;>
           (rcases Prod.mk.inj (mem_support_eval_pure hEq) with ⟨rfl, rfl⟩
            first
            | trivial
            | (simp only [commEnvBudget] at hk ⊢
               omega)))

end NativeDefs

end Cslib.Crypto.Protocols.UC.TypedPush
