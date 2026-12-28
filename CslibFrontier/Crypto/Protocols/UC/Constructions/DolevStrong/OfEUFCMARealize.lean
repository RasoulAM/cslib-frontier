/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BoundedTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FinFnLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for the EUF-CMA Dolev–Strong Simulator

Intermediate step toward `#1212`, advancing `#10521` (still subject to `#5293`). Proves that the
composed straight-line simulator `dsWordSimOfEUFCMA S n sender t` (from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/OfEUFCMA.lean`, adapted from
[DolevStrong1983], §4, Theorem 3, pp. 662–663, over `fSyncNet`) is uniform strict PPT, together
with `compSim` closure for `SteadyAdversaryAdmissible` adversaries. Ideal-side
`Computational.ExecCap`, the closed ideal `IsPPT` output law (without `SteadyAdversaryAdmissible`),
and `Computational.Profile.execCut`-hardened `Computational.Witness` and `Computational.EmulatesOn`
into `dsWordExecCutTarget` live in the companion leaf module
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/OfEUFCMAExecCut.lean`.

## Proof structure

`dsWordSimOfEUFCMA` equals `compSim (dsWordSim n sender t) (hybridSim (syncSigSim S n sender
(t + 1)))`. Because `syncSigSim` flushes all buffered injections on `advanceRound` and signs stored
outboxes lazily, it is not `SteadyAdversaryAdmissible`, so `isPPT_compSim_dsWordSim` does not apply.
Instead, a private joint `WordCodec` pairs `encSyncSigSimRaw` for `SyncSigSimState` with the opaque
`PPTCertificate` codec from `dsWordSim_exists_stepBound` for `DSWordSimState`, padded to
`F ^ syncNetStepsLeft (t + 1) sA.net` times a base potential holding three reserves:

1. **Per-packet signing reserve.** Sums `cS * (2 * K(κ) + 3 * |msg| + 2) ^ dS` over all four
   buffered signed-chain sets of `sA.net`. For `currentRound > 0`, `pickPrefixChain?` injects
   `validSendChains` into `sA.net.prevInbox i` preserving `msg`, keeping lazy signing strictly
   linear in the base potential (unlike `length_syncSigBatch_le`, whose `syncSigBatchExtra` is
   superlinear in the stored outbox length).
2. **Round-`0` sender-outbox reserve.** Extracted from `dsWordSim`'s `inspectParty sender` reply
   length before and after one empty-oracle `stepParty sender` probe via
   `IsOraclePPTOn.isPPTOn_runEmptyOracle` and `computable_of_isPPTOn_pure`, covering
   `sA.net.currentRound = 0` even on unreachable states where `sD.syncSig.currentRound > 0`.
3. **Off-support key-length guard token.** Stores `r = 0` when `L = |encSyncSigKeys sA.keys| ≤ K(κ)`
   and `r = 2 ^ L` when `L > K(κ)`, where `K(κ)` bounds every supported output of
   `sampleHonestKeys`. Because `sA.keys` is immutable after `init`, every reachable state has
   `r = 0`. On unreachable states with `L > K(κ)`, unpacking checks `r = 2 ^ L` in binary via
   `ComputableInPolyTime.binary_two_pow` (falling back to an empty-key default otherwise) and copies
   `r` in unary across `handle` and `normalize`, covering the at most `2 ^ L * (n + 1) ^ n` valid
   chains with `|msg| < L` (while `|msg| ≥ L` is absorbed by `3 * |msg|`).

On `advanceRound`, summing the encoded lengths of `syncSigVerifiedInjections` directly bounds
`dsWordSim`'s state growth linearly in `SyncSigSimState.injectedSize`, and invoking
`dsWordSim_exists_stepBound` at `replyBound = 0` avoids multiplying the injection count by
`p.replyBound`. Every amplifying step (`publishKey`, lazy `inspectParty`, and `advanceRound`)
strictly decreases `syncNetStepsLeft`. The subroutine-branch handler reuses
`isOraclePPTOn_syncSigSim_handle` via
`IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth` and
`runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit`.

## Scope and model boundary

* **Unconditional efficiency only.** Neither theorem assumes `WordSignatureScheme.EUFCMA`, and
  neither proves `Computational.EmulatesOn` by itself (see `OfEUFCMAExecCut.lean`). All statements
  live in this library's fixed-party, static-corruption, pull-based, uniform strict-PPT word-port
  UC model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed.
* **Fixed `(n, t)` and padding constants.** `n ≥ 1`, `sender : Fin n`, and `t : ℕ` are fixed
  constants, not functions of `κ`. The private padding factor is exponential in `n * (t + 1)` (on
  top of `dsGrowthConst n t`). The off-support `2 ^ L` token lives solely inside the private
  noncomputable `PPTCertificate` codec and is `0` on every state reachable from `init`;
  `dsWordSimOfEUFCMA` itself is unchanged and computable.
* **Adversary composition (`#5293`).** `isPPT_compSim_dsWordSimOfEUFCMA` restricts `A` to
  `SteadyAdversaryAdmissible`; `Protocol.IsPPT` for `dsWordProtocolOfEUFCMA` is not proved here.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA_isPPT`: uniform strict-PPT certificate
  for `dsWordSimOfEUFCMA S n sender t`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_compSim_dsWordSimOfEUFCMA`: uniform strict-PPT
  closure of `compSim (dsWordSimOfEUFCMA S n sender t) A` for `SteadyAdversaryAdmissible` `A`.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3, pp. 662–663.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Private abbreviations and subroutine-branch reduction -/

private abbrev DSIdealQ (n : ℕ) : Type :=
  RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool))

private abbrev DSIdealR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))

private abbrev DSSigQ (n : ℕ) : Type :=
  RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n)

private abbrev DSSigR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)

private abbrev idealIface (n : ℕ) [NeZero n] :
    WordInterface (netSpec (DSIdealQ n) (DSIdealR n)) :=
  WordInterface.net (broadcastRoutedNetPort n)

private abbrev subIface (n : ℕ) [NeZero n] :
    WordInterface (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) :=
  WordInterface.net (syncSigIdealNetPort n)

private def dsSubMachine (n : ℕ) (sender : Fin n) (t : ℕ) :
    Adversary n (SyncSigIdealQ n) (SyncSigIdealR n) (DSIdealQ n) (DSIdealR n) := fun _ C =>
  { State := DSWordSimState n
    init := pure { syncSig := { corrupt := C } }
    handle := fun iq sD =>
      let res := dsSyncSigStepRouted sender (t + 1) C iq sD.syncSig
      pure (res.1, { sD with syncSig := res.2 }) }

private theorem runFrom_liftSubNet_eq {n : ℕ} {α : Type} (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (prog : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α)
    (sD : DSWordSimState n) :
    (dsWordSim n sender t κ C).runFrom
        (liftSubNet (In := BroadcastInput (List Bool)) (Out := BroadcastOutput (List Bool))
          (NetQ := DSNetQ n) (NetR := DSNetR) prog) sD =
      (dsSubMachine n sender t κ C).runFrom prog sD := by
  let M := dsWordSim n sender t κ C
  let N := dsSubMachine n sender t κ C
  induction prog using ProbOracleComp.induction generalizing sD with
  | pure _ => rfl
  | sample_bind k cont ih =>
    have hL : M.runFrom (OracleComp.query (Sum.inl k) >>= fun u => liftSubNet (cont u)) sD =
        OracleComp.query (Sum.inl k) >>= fun u => M.runFrom (liftSubNet (cont u)) sD := by
      refine (Machine.runFrom_bind M (OracleComp.query (Sum.inl k)) _ sD).trans ?_
      rw [runFrom_query_sample M k sD, bind_map_left]
    have hR : N.runFrom (OracleComp.query (Sum.inl k) >>= cont) sD =
        OracleComp.query (Sum.inl k) >>= fun u => N.runFrom (cont u) sD := by
      refine (Machine.runFrom_bind N (OracleComp.query (Sum.inl k)) _ sD).trans ?_
      rw [runFrom_query_sample N k sD, bind_map_left]
    exact hL.trans ((bind_congr fun u => ih u sD).trans hR.symm)
  | query_bind q cont ih =>
    have hq := (Machine.runFrom_map M (subReply (Out := BroadcastOutput (List Bool))
      (NetR := DSNetR) (SubOut := SyncSigOut n (List Bool))
      (NR := SyncSigBackR n (List Bool))) (queryNet (.inr (.inr q))) sD).trans
        (congrArg (_ <$> ·) (Machine.runFrom_query M (.inr (.inr q)) sD))
    have hL := (Machine.runFrom_bind M (subReply <$> queryNet (.inr (.inr q)))
      (fun r => liftSubNet (cont r)) sD).trans
        ((congrArg (· >>= _) hq).trans (bind_map_left _ _ _))
    have hR := (Machine.runFrom_bind N (ProbOracleComp.query q) cont sD).trans
      (congrArg (· >>= _) (Machine.runFrom_query N q sD))
    exact hL.trans ((ih _ _).trans hR.symm)

private theorem handle_inl_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (pq : Fin n × BroadcastInput (List Bool))
    (s : SyncSigSimState n × DSWordSimState n) :
    ((dsWordSimOfEUFCMA S n sender t κ C).handle (.inl pq)).run s = pure (.inl none, s) := by
  let M := dsWordSim n sender t κ C
  have h := (Machine.runFrom_map M (fun r => (outerReply (OuterR₁ := SyncSigRealR n) r, s.1))
    (ProbOracleComp.query (.inl pq)) s.2).trans
      (congrArg (_ <$> ·) (Machine.runFrom_query M (.inl pq) s.2))
  exact congrArg (Equiv.prodAssoc _ _ _ <$> ·) h

private theorem handle_step_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (dq : DSNetQ n) (s : SyncSigSimState n × DSWordSimState n) :
    ((dsWordSimOfEUFCMA S n sender t κ C).handle (.inr (.inl dq))).run s =
      (fun y => (outerReply y.1, (s.1, y.2))) <$>
        ((dsWordSim n sender t κ C).handle (.inr (.inl dq))).run s.2 := by
  let M := dsWordSim n sender t κ C
  have h := (Machine.runFrom_map M (fun r => (outerReply (OuterR₁ := SyncSigRealR n) r, s.1))
    (ProbOracleComp.query (.inr (.inl dq))) s.2).trans
      (congrArg (_ <$> ·) (Machine.runFrom_query M (.inr (.inl dq)) s.2))
  exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) h).trans (Functor.map_map _ _ _)

private theorem handle_sub_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (sq : SyncSigRealQ n) (s : SyncSigSimState n × DSWordSimState n) :
    ((dsWordSimOfEUFCMA S n sender t κ C).handle (.inr (.inr sq))).run s =
      (fun x => (.inr (.inr x.1.1), (x.1.2, x.2))) <$>
        (dsSubMachine n sender t κ C).runFrom
          (((syncSigSim S n sender (t + 1) κ C).handle sq).run s.1) s.2 := by
  let prog := ((syncSigSim S n sender (t + 1) κ C).handle sq).run s.1
  let f : SyncSigRealR n × SyncSigSimState n → DSSigR n × SyncSigSimState n :=
    fun y => (.inr (.inr y.1), y.2)
  have hsm : (((fun r => (Sum.inr (Sum.inr r) : DSSigR n)) <$>
      (syncSigSim S n sender (t + 1) κ C).handle sq).run s.1) = f <$> prog :=
    StateT.run_map _ _ _
  have h := (runFrom_liftSubNet_eq sender t κ C _ s.2).trans
    ((congrArg (fun p => (dsSubMachine n sender t κ C).runFrom p s.2) hsm).trans
      (Machine.runFrom_map (dsSubMachine n sender t κ C) f prog s.2))
  exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) h).trans (Functor.map_map _ _ _)

private def applyInjects {n : ℕ} (sender : Fin n) (rounds : ℕ)
    (injs : List (Fin n × SyncSigChain n (List Bool))) (w : SyncSigWordState n) :
    SyncSigWordState n :=
  injs.foldl (fun acc p => (acc.onBackdoor sender rounds (.inject p.1 p.2)).2) w

private def dsViews {n : ℕ} (sD : DSWordSimState n) : Fin n → SyncSigPartyView n :=
  fun i => ⟨sD.syncSig.ready i, sD.syncSig.outbox i⟩

private abbrev pksWithHonest {n : ℕ} (C : Finset (Fin n)) (sA : SyncSigSimState n) :
    Fin n → Option (List Bool) :=
  fun j => if j ∉ C then some (sA.keys j).pk else sA.net.pks j

private abbrev advSyncSig {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    (C : Finset (Fin n)) (sA : SyncSigSimState n) (w : SyncSigWordState n) : SyncSigWordState n :=
  ((applyInjects sender (t + 1)
    (syncSigVerifiedInjections S sender (pksWithHonest C sA) sA.net.currentRound sA.net.injected)
    w).onBackdoor sender (t + 1) .advanceRound).2

/-- Exact state-transition summary for one `syncSigSim` activation executed against `dsSubMachine`.
Shared across handler reply-fitting, key immutability, and padded-state growth. -/
private inductive SubStepPost {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    (C : Finset (Fin n)) (sq : SyncSigRealQ n) (sA : SyncSigSimState n) (sD : DSWordSimState n) :
    SyncSigSimState n → DSWordSimState n → Prop
  | same : SubStepPost S sender t C sq sA sD sA sD
  | pub (i : Fin n) :
      SubStepPost S sender t C sq sA sD
        { sA with net := sA.net.registerKey i (sA.keys i).pk } sD
  | reg (i : Fin n) (pk : List Bool) (hsq : sq = .inr (.inr (.inl (i, .registerKey pk)))) :
      SubStepPost S sender t C sq sA sD { sA with net := sA.net.registerKey i pk } sD
  | inj (j : Fin n) (pkt : SyncSignedChain n) (hsq : sq = .inr (.inr (.inr (.inject j pkt)))) :
      SubStepPost S sender t C sq sA sD
        { sA with net := (sA.net.onBackdoor (t + 1) (.inject j pkt)).2 } sD
  | cache (i : Fin n) (pkts : Finset (SyncSignedChain n))
      (hlt : sA.net.currentRound < t + 1) (hrdy : sA.net.ready i = false)
      (hpkts : pkts ∈ (signRoundBatch S sender i (sA.keys i).sk sA.net.currentRound
        sA.net.pks (sA.net.prevInbox i) (sD.syncSig.outbox i)).eval.support) :
      SubStepPost S sender t C sq sA sD (sA.cacheOutbox i pkts) sD
  | adv (fullOut : Fin n → Finset (SyncSignedChain n)) (hlt : sA.net.currentRound < t + 1)
      (hfo : fullOut ∈ (sampleMissingOutboxes S sender C sA (dsViews sD)).eval.support) :
      SubStepPost S sender t C sq sA sD (sA.advance C (pksWithHonest C sA) fullOut)
        { sD with syncSig := advSyncSig S sender t C sA sD.syncSig }

private theorem inject_mapM_fits {n : ℕ} [NeZero n] (sender : Fin n) (t κ b L : ℕ)
    (C : Finset (Fin n)) (hL : 4 ≤ L) :
    ∀ (injs : List (Fin n × SyncSigChain n (List Bool))) (sD : DSWordSimState n),
      RepliesFitPost (dsSubMachine n sender t κ C) (idealIface n) (subIface n) b L
        (injs.mapM fun p => queryNet (.inr (.inject p.1 p.2))) sD
        fun _ s' => s' = { sD with syncSig := applyInjects sender (t + 1) injs sD.syncSig }
  | [], _ => .pure rfl
  | p :: rest, sD => by
    rw [List.mapM_cons]
    refine (RepliesFitPost.query
      (post := fun _ s₁ => s₁ = { sD with
        syncSig := (sD.syncSig.onBackdoor sender (t + 1) (.inject p.1 p.2)).2 })
      fun y hy => ?_).bind fun _ s₁ hs₁ =>
        (inject_mapM_fits sender t κ b L C hL rest s₁).bind fun _ s₂ hs₂ =>
          .pure (hs₂.trans (congrArg (fun u : DSWordSimState n =>
            { u with syncSig := applyInjects sender (t + 1) rest u.syncSig }) hs₁))
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    refine ⟨?_, rfl⟩
    change ((syncSigBackPort n).reply
      (sD.syncSig.onBackdoor sender (t + 1) (.inject p.1 p.2)).1).length + 1 ≤ L
    dsimp only [SyncSigWordState.onBackdoor]
    split_ifs <;> rw [length_syncSigBackPort_reply] <;> exact hL

private theorem syncSigSim_sub_fits {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (sender : Fin n) (t κ b L : ℕ) (C : Finset (Fin n)) (sq : SyncSigRealQ n)
    (sA : SyncSigSimState n) (sD : DSWordSimState n) (h4 : 4 ≤ L)
    (hinsp : ∀ i : Fin n, ((syncSigIdealNetPort n).reply
      (.inr (.partyView sD.syncSig.currentRound (sD.syncSig.ready i)
        (sD.syncSig.outbox i)))).length ≤ L) :
    RepliesFitPost (dsSubMachine n sender t κ C) (idealIface n) (subIface n) b L
      (((syncSigSim S n sender (t + 1) κ C).handle sq).run sA) sD
      fun y sD' => SubStepPost S sender t C sq sA sD y.2 sD' := by
  have hq (i : Fin n) : RepliesFitPost (dsSubMachine n sender t κ C) (idealIface n) (subIface n)
      b L (queryNet (.inr (.inspectParty i))) sD
      fun r s' => extractSyncSigPartyView r = dsViews sD i ∧ s' = sD :=
    .query fun y hy => by
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨hinsp i, rfl, rfl⟩
  have hpoll : RepliesFitPost (dsSubMachine n sender t κ C) (idealIface n) (subIface n) b L
      (pollSyncSigParties n) sD fun v s' => v = dsViews sD ∧ s' = sD :=
    RepliesFitPost.pi_const fun i => RepliesFitPost.map (hq i)
  rcases sq with _ | ⟨⟨i⟩⟩ | ⟨i, pk | _ | _⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run]
  · exact .pure .same
  · split_ifs <;> first | exact .pure .same | exact .pure (.pub i)
  · split_ifs <;> first | exact .pure (.reg i pk rfl) | exact .pure .same
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · exact hpoll.bind fun _ s' ⟨_, hs⟩ => by
        subst s'
        exact RepliesFitPost.pure SubStepPost.same
    · exact RepliesFitPost.pure SubStepPost.same
  · split_ifs <;> exact .pure SubStepPost.same
  · split_ifs
    · exact .pure SubStepPost.same
    · exact (hq i).bind fun _ s' ⟨_, hs⟩ => by
        subst s'
        exact RepliesFitPost.pure SubStepPost.same
  · split_ifs with hc
    · refine (hq i).bind fun r s' ⟨hr, hs⟩ => ?_
      subst s'
      split_ifs
      · exact .sample_bind fun pkts hp => .pure (.cache i pkts hc.2.1 hc.2.2 (by rwa [hr] at hp))
      · exact .pure SubStepPost.same
    · exact .pure SubStepPost.same
  · exact .pure (.inj j pkt rfl)
  · split_ifs with hlt
    · refine hpoll.bind fun v s' ⟨hv, hs⟩ => ?_
      subst s'
      split_ifs
      · refine (inject_mapM_fits sender t κ b L C h4 _ sD).bind fun _ s₁ hs₁ =>
          .sample_bind fun fo hfo =>
            (RepliesFitPost.query (post := fun _ s₂ => s₂ = { s₁ with
                syncSig := (s₁.syncSig.onBackdoor sender (t + 1) .advanceRound).2 })
              fun y hy => ?_).bind fun _ s₂ hs₂ =>
                .pure (by
                  subst s₂
                  subst s₁
                  exact SubStepPost.adv fo hlt (hv ▸ hfo))
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
        refine ⟨?_, rfl⟩
        change ((syncSigBackPort n).reply
          (s₁.syncSig.onBackdoor sender (t + 1) .advanceRound).1).length + 1 ≤ L
        dsimp only [SyncSigWordState.onBackdoor]
        split_ifs <;> rw [length_syncSigBackPort_reply] <;> exact h4
      · exact .pure .same
    · exact .pure .same

private theorem sum_verifiedInjections_le {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (curR : ℕ) (sA : SyncSigSimState n) :
    ((syncSigVerifiedInjections S sender pks curR sA.net.injected).map
        fun p => (encSyncSigChain n p.2).length + 2 * n + 7).sum ≤
      (2 * n + 7) * ∑ j : Fin n, (encSignedChainSet n (sA.net.injected j)).length := by
  rw [syncSigVerifiedInjections, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, List.map_map]
  refine (List.sum_le_sum
    (g := fun j => (2 * n + 7) * (encSignedChainSet n (sA.net.injected j)).length)
    fun j _ => ?_).trans_eq ?_
  · set flt := (sA.net.injected j).filter fun sc => sc.verify S sender pks curR = true
    dsimp only [Function.comp_apply]
    rw [List.map_map, ← List.sum_toFinset _ (nodup_sortedFinsetList _ flt),
      show (sortedFinsetList (encSyncSignedChain n) flt).toFinset = flt from
        Finset.ext fun _ => by simp]
    refine sum_le_mul_encSortedFinset (encSyncSignedChain n) (Finset.filter_subset _ _) _ _
      fun sc _ => ?_
    have hl := length_encSyncSigChain_toChain_le sc
    dsimp only [Function.comp_apply]
    nlinarith
  · rw [← List.sum_toFinset _ (List.nodup_finRange n),
      show (List.finRange n).toFinset = Finset.univ from Finset.ext fun _ => by simp,
      ← Finset.mul_sum]

/-! ### Opaque `dsWordSim` certificate probes and round-`0` sender-outbox reserve -/

private noncomputable def dsCert (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    PPTCertificate (dsWordSim n sender t) (idealIface n) (WordInterface.net (dsRoutedNetPort n)) :=
  (dsWordSim_exists_stepBound n sender t).choose

private noncomputable def dsCod {n : ℕ} [NeZero n] (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) : WordCodec (DSWordSimState n) :=
  (dsCert n sender t).codec κ C

private theorem dsCert_step {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ)
    (p : PPTParam n) (q) (s : DSWordSimState n) (y)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) p.replyBound
      (((dsWordSim n sender t p.secParam p.corrupted).handle q).run s))) :
    ((dsRoutedNetPort n).reply y.1).length ≤
        ((dsCod sender t p.secParam p.corrupted).enc s).length +
          (n + 8) * (((dsRoutedNetPort n).query q).length + 1) ∧
      ((dsCod sender t p.secParam p.corrupted).enc y.2).length ≤
        ((dsCod sender t p.secParam p.corrupted).enc s).length +
          dsGrowthConst n t * (((dsRoutedNetPort n).query q).length + p.replyBound + 1) :=
  (dsWordSim_exists_stepBound n sender t).choose_spec p q s y hy

private theorem dsCert_sub_le {n : ℕ} [NeZero n] (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (subQ : SyncSigIdealQ n) (sD : DSWordSimState n) :
    let res := dsSyncSigStepRouted sender (t + 1) C subQ sD.syncSig
    ((syncSigIdealNetPort n).reply res.1).length ≤
        ((dsCod sender t κ C).enc sD).length +
          (n + 8) * (((syncSigIdealNetPort n).query subQ).length + 3) ∧
      ((dsCod sender t κ C).enc { sD with syncSig := res.2 }).length ≤
        ((dsCod sender t κ C).enc sD).length +
          dsGrowthConst n t * (((syncSigIdealNetPort n).query subQ).length + 3) := by
  intro res
  let y : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) × DSWordSimState n :=
    (.inr (.inr res.1), { sD with syncSig := res.2 })
  have hm : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) 0 (pure y)) := by
    rw [ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton y
  obtain ⟨hr, hs⟩ := dsCert_step sender t ⟨κ, 0, C⟩ (.inr (.inr subQ)) sD y hm
  have hq : ((dsRoutedNetPort n).query (.inr (.inr subQ))).length =
      ((syncSigIdealNetPort n).query subQ).length + 2 := rfl
  have hrep : ((dsRoutedNetPort n).reply (.inr (.inr res.1))).length =
      ((syncSigIdealNetPort n).reply res.1).length + 2 := rfl
  dsimp only [y] at hr hs
  rw [hq, hrep] at hr
  rw [hq, Nat.add_zero] at hs
  exact ⟨(Nat.le_add_right _ 2).trans hr, hs⟩

private theorem sub_fits_cert {n : ℕ} [NeZero n] (S : WordSignatureScheme) (sender : Fin n)
    (t : ℕ) (p : PPTParam n) (sq : SyncSigRealQ n) (sA : SyncSigSimState n)
    (sD : DSWordSimState n) :
    RepliesFitPost (dsSubMachine n sender t p.secParam p.corrupted) (idealIface n) (subIface n)
      p.replyBound (((dsCod sender t p.secParam p.corrupted).enc sD).length +
        (n + 8) * (n + 6) + 4)
      (((syncSigSim S n sender (t + 1) p.secParam p.corrupted).handle sq).run sA) sD
      fun y sD' => SubStepPost S sender t p.corrupted sq sA sD y.2 sD' :=
  syncSigSim_sub_fits S sender t p.secParam p.replyBound _ p.corrupted sq sA sD (by omega) fun i =>
    ((dsCert_sub_le sender t p.secParam p.corrupted (.inr (.inspectParty i)) sD).1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (n + 8)
        (Nat.add_le_add_right (length_syncSigIdeal_inspectParty_le i) 3)) _)).trans
        (Nat.le_add_right _ 4)

private theorem wordHandle_dsCert_enc {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ)
    (p : PPTParam n) (q : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
    (wD : List Bool) :
    wordHandle (dsWordSim n sender t) (idealIface n) (WordInterface.net (dsRoutedNetPort n))
        (dsCert n sender t).codec p ((), (dsRoutedNetPort n).query q) wD =
      (fun r => ((dsRoutedNetPort n).reply r.1,
          (dsCod sender t p.secParam p.corrupted).enc r.2)) <$>
        ProbOracleComp.lowerWith (idealIface n) p.replyBound
          (((dsWordSim n sender t p.secParam p.corrupted).handle q).run
            ((dsCod sender t p.secParam p.corrupted).decode wD)) :=
  let g : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)) →
      FunctionOracleComp Unit (List Bool × List Bool) := fun q' =>
    (fun r : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) ×
        DSWordSimState n =>
      ((dsRoutedNetPort n).reply r.1, (dsCod sender t p.secParam p.corrupted).enc r.2)) <$>
      ProbOracleComp.lowerWith (idealIface n) p.replyBound
        (((dsWordSim n sender t p.secParam p.corrupted).handle q').run
          ((dsCod sender t p.secParam p.corrupted).decode wD))
  congrArg g ((dsRoutedNetPort n).queryDecoder.decode_enc q)

private noncomputable def dsCertSubWord {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ)
    (p : PPTParam n) (subW wD : List Bool) : List Bool × List Bool :=
  let sD := (dsCod sender t p.secParam p.corrupted).decode wD
  let iq := (syncSigIdealNetPort n).queryDecoder.decode subW
  let res := dsSyncSigStepRouted sender (t + 1) p.corrupted iq sD.syncSig
  ((syncSigIdealNetPort n).reply res.1,
    (dsCod sender t p.secParam p.corrupted).enc { sD with syncSig := res.2 })

private theorem cpt_dsCertSubWord {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ) :
    ComputableInPolyTime (fun x : PPTParam n × List Bool × List Bool =>
        dsCertSubWord sender t x.1 x.2.1 x.2.2)
      (encProd (encPPTParam n) (encProd encBits encBits)) (encProd encBits encBits) := by
  let eIn := encProd (encPPTParam n) (encProd encBits encBits)
  have _ := (syncSigIdealNetPort n).queryDecoder.computableInPolyTime.encoding_comp
  have hprep : ComputableInPolyTime (fun x : PPTParam n × List Bool × List Bool =>
      ((⟨x.1.secParam, 0, x.1.corrupted⟩ : PPTParam n),
        ((), true :: true :: (syncSigIdealNetPort n).query
          ((syncSigIdealNetPort n).queryDecoder.decode x.2.1)), x.2.2))
      eIn (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) := by
    realize_ppt [eIn, encHandlerCall]
  have hrun := (((dsCert n sender t).handle.preprocess hprep).isPPTOn_runEmptyOracle).map
    (f := fun r : List Bool × List Bool => (r.1.tail.tail, r.2)) (by realize_ppt)
  refine computable_of_isPPTOn_pure (hrun.congr fun ⟨p, subW, wD⟩ => ?_)
  have hw := wordHandle_dsCert_enc sender t ⟨p.secParam, 0, p.corrupted⟩
    (.inr (.inr ((syncSigIdealNetPort n).queryDecoder.decode subW))) wD
  refine (congrArg (fun u => ((fun r : List Bool × List Bool => (r.1.tail.tail, r.2)) <$>
    ProbOracleComp.run u (fun _ => pure [])).eval) hw).trans ?_
  dsimp only [dsWordSim, StateT.run, dsCertSubWord]
  rw [ProbOracleComp.lowerWith_pure, map_pure, ProbOracleComp.run_pure, map_pure]
  rfl

private def inspLen {n : ℕ} [NeZero n] (sender : Fin n) (sD : DSWordSimState n) : ℕ :=
  ((syncSigIdealNetPort n).reply
    (.inr (.partyView sD.syncSig.currentRound (sD.syncSig.ready sender)
      (sD.syncSig.outbox sender)))).length

private theorem length_outbox_le_inspLen {n : ℕ} [NeZero n] (i : Fin n) (sD : DSWordSimState n) :
    (encChainSet n (sD.syncSig.outbox i)).length ≤ inspLen i sD := by
  change _ ≤ ((syncSigBackPort n).reply _).length + 1
  rw [length_syncSigBackPort_reply]
  dsimp only
  omega

private def midStep {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (sD : DSWordSimState n) : DSWordSimState n :=
  if sender ∈ C ∨ sD.syncSig.currentRound = 0 then sD
  else
    let res := stepHonestPartyWord sender t sender sD.hybrid sD.syncSig
    ⟨res.1, res.2⟩

private def r0Len {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (sD : DSWordSimState n) : ℕ :=
  max (inspLen sender sD) (inspLen sender (midStep sender t C sD))

private theorem cpt_r0Len {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ) :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
        r0Len sender t x.1.corrupted ((dsCod sender t x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam n) encBits) encUnary := by
  let eIn := encProd (encPPTParam n) encBits
  let qInsp := (syncSigIdealNetPort n).query (.inr (.inspectParty sender))
  let qStep := (dsRoutedNetPort n).query (.inr (.inl (.stepParty sender)))
  have hprep : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      ((⟨x.1.secParam, 0, x.1.corrupted⟩ : PPTParam n), ((), qStep), x.2))
      eIn (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) := by
    realize_ppt [eIn, encHandlerCall]
  have hstepP := (((dsCert n sender t).handle.preprocess hprep).isPPTOn_runEmptyOracle).map
    (ComputableInPolyTime.snd encBits encBits)
  have hstep : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      (dsCod sender t x.1.secParam x.1.corrupted).enc
        (midStep sender t x.1.corrupted
          ((dsCod sender t x.1.secParam x.1.corrupted).decode x.2))) eIn encBits := by
    refine computable_of_isPPTOn_pure (hstepP.congr fun ⟨p, wD⟩ => ?_)
    have hw := wordHandle_dsCert_enc sender t ⟨p.secParam, 0, p.corrupted⟩
      (.inr (.inl (.stepParty sender))) wD
    refine (congrArg (fun u => (Prod.snd <$>
      ProbOracleComp.run u (fun _ => pure [])).eval) hw).trans ?_
    refine (congrArg (fun v : ProbComp (List Bool × List Bool) => (Prod.snd <$> v).eval)
      (ProbOracleComp.run_map _ _ _)).trans ?_
    dsimp only [dsWordSim, StateT.run, midStep]
    set sD := (dsCod sender t p.secParam p.corrupted).decode wD
    by_cases hs : sender ∈ p.corrupted
    · simp [hs]
    by_cases hr0 : sD.syncSig.currentRound = 0
    · simp only [hs, hr0, or_true, ↓reduceIte, true_and, and_true,
        show (0 : ℕ) ≠ t + 1 from (Nat.succ_ne_zero t).symm, false_and]
      split_ifs with hnr
      · have hnil : (broadcastRoutedNetPort n).replyDecoder.decode [] = .inl none := rfl
        simp [queryNet, ProbOracleComp.lowerWith, WordInterface.lowerQuery, idealIface,
          WordInterface.net, map_eq_bind_pure_comp, hnil]
      · simp [stepHonestPartyWord, dsRoundCompute, hr0, hnr]
    · simp only [hs, hr0, or_self, false_and, ↓reduceIte]
      split_ifs <;> simp [queryNet, ProbOracleComp.lowerWith, WordInterface.lowerQuery,
        idealIface, WordInterface.net, map_eq_bind_pure_comp]
  have hi (g : PPTParam n × List Bool → List Bool) (hg : ComputableInPolyTime g eIn encBits) :
      ComputableInPolyTime (fun x => (dsCertSubWord sender t x.1 qInsp (g x)).1.length)
        eIn encUnary :=
    ComputableInPolyTime.length_bits.comp (((cpt_dsCertSubWord sender t).comp
      ((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.const qInsp).prod hg))).fst')
  have _ := hi Prod.snd (.snd _ _)
  have _ := hi _ hstep
  refine (show ComputableInPolyTime (fun x => max (dsCertSubWord sender t x.1 qInsp x.2).1.length
      (dsCertSubWord sender t x.1 qInsp ((dsCod sender t x.1.secParam x.1.corrupted).enc
        (midStep sender t x.1.corrupted
          ((dsCod sender t x.1.secParam x.1.corrupted).decode x.2)))).1.length)
      eIn encUnary by realize_ppt).of_enc_eq fun ⟨p, wD⟩ => ?_
  simp only [dsCertSubWord, qInsp, Decoder.decode_enc, WordCodec.decode_enc,
    dsSyncSigStepRouted, routedPure_inr, SyncSigWordState.onBackdoor, r0Len, inspLen]

private theorem stepHonest_idem {n : ℕ} (sender : Fin n) (t : ℕ) (sD : DSWordSimState n)
    (hr0 : sD.syncSig.currentRound ≠ 0) :
    let r1 := stepHonestPartyWord sender t sender sD.hybrid sD.syncSig
    r1.2.currentRound = sD.syncSig.currentRound ∧
      stepHonestPartyWord sender t sender r1.1 r1.2 = r1 := by
  intro r1
  by_cases hnoop : sD.hybrid.nextRound sender ≠ sD.syncSig.currentRound ∨
      t + 1 < sD.syncSig.currentRound
  · simp [r1, stepHonestPartyWord, dsRoundCompute, hnoop]
  push Not at hnoop
  have hpost : r1.2.currentRound = sD.syncSig.currentRound ∧
      r1.1.nextRound sender ≠ sD.syncSig.currentRound := by
    simp only [r1, stepHonestPartyWord, dsRoundCompute, hnoop.1, Nat.not_lt.mpr hnoop.2, hr0,
      ne_eq, not_true_eq_false, or_self, ↓reduceIte]
    split_ifs
    · simp only [SyncSigWordState.onInput, Function.update_self]
      split_ifs <;> exact ⟨rfl, Nat.succ_ne_self _⟩
    · simp only [Function.update_self]
      exact ⟨trivial, by omega⟩
  refine ⟨hpost.1, ?_⟩
  dsimp only [stepHonestPartyWord, dsRoundCompute]
  rw [ite_eq_left (.inl (hpost.1.symm ▸ hpost.2))]

private theorem stepHonest_other_insp {n : ℕ} [NeZero n] (sender i : Fin n) (t : ℕ)
    (C : Finset (Fin n)) (sD : DSWordSimState n) (hne : i ≠ sender) :
    let r1 := stepHonestPartyWord sender t i sD.hybrid sD.syncSig
    r0Len sender t C ⟨r1.1, r1.2⟩ = r0Len sender t C sD := by
  have hne' : sender ≠ i := hne.symm
  have hcongr (s' : DSWordSimState n)
      (hcur : s'.syncSig.currentRound = sD.syncSig.currentRound)
      (hcor : s'.syncSig.corrupt = sD.syncSig.corrupt)
      (hrdy : s'.syncSig.ready sender = sD.syncSig.ready sender)
      (hob : s'.syncSig.outbox sender = sD.syncSig.outbox sender)
      (hpi : s'.syncSig.prevInbox sender = sD.syncSig.prevInbox sender)
      (hnr : s'.hybrid.nextRound sender = sD.hybrid.nextRound sender)
      (hex : s'.hybrid.extracted sender = sD.hybrid.extracted sender) :
      r0Len sender t C s' = r0Len sender t C sD := by
    have hi0 : inspLen sender s' = inspLen sender sD := by simp only [inspLen, hcur, hrdy, hob]
    refine congrArg₂ max hi0 ?_
    by_cases h0 : sender ∈ C ∨ sD.syncSig.currentRound = 0
    · simp only [midStep, hcur, h0, ↓reduceIte, hi0]
    push Not at h0
    simp only [midStep, hcur, h0.1, h0.2, or_self, ↓reduceIte, stepHonestPartyWord, dsRoundCompute,
      hnr, hex, hpi, SyncSigWordState.onInput, hcor, hrdy, SyncSigWordState.canSendChain]
    split_ifs <;> simp only [inspLen, hcur, hrdy, hob, Function.update_self]
  simp only [stepHonestPartyWord, dsRoundCompute, hne, ↓reduceIte, SyncSigWordState.onInput]
  split_ifs <;> exact hcongr _ rfl rfl (by simp [hne']) (by simp [hne']) rfl
    (by simp [hne']) (by simp [hne'])

private theorem r0Len_stepParty_le {n : ℕ} [NeZero n] (sender i : Fin n) (t : ℕ)
    (p : PPTParam n) (sD : DSWordSimState n) (y)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) p.replyBound
      (((dsWordSim n sender t p.secParam p.corrupted).handle (.inr (.inl (.stepParty i)))).run
        sD))) :
    y.1 = .inr (.inl .ack) ∧
      r0Len sender t p.corrupted y.2 ≤
        max (r0Len sender t p.corrupted sD) (4 * p.replyBound + 4 * n + 20) := by
  have hstep_le (hi : i ∉ p.corrupted)
      (hnot0 : ¬ (sD.syncSig.currentRound = 0 ∧ sD.hybrid.nextRound i = 0 ∧ i = sender)) :
      let r1 := stepHonestPartyWord sender t i sD.hybrid sD.syncSig
      r0Len sender t p.corrupted ⟨r1.1, r1.2⟩ ≤
        max (r0Len sender t p.corrupted sD) (4 * p.replyBound + 4 * n + 20) := by
    refine le_trans ?_ (le_max_left _ _)
    by_cases hne : i = sender
    · subst hne
      by_cases hr0 : sD.syncSig.currentRound = 0
      · simp [stepHonestPartyWord, dsRoundCompute, hr0,
          show sD.hybrid.nextRound i ≠ 0 from fun h => hnot0 ⟨hr0, h, rfl⟩]
      · obtain ⟨hcur, hid⟩ := stepHonest_idem i t sD hr0
        simp only [r0Len, midStep, hi, hr0, hcur, or_self, ↓reduceIte, hid, max_self]
        exact le_max_right _ _
    · exact (stepHonest_other_insp sender i t p.corrupted sD hne).le
  dsimp only [dsWordSim, StateT.run] at hy
  split_ifs at hy with hi hr0
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ ⟨rfl, le_max_left _ _⟩
  · obtain ⟨rPoll, hrPoll, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    match rPoll with
    | .inr (.status (some msg) _ _) =>
      obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
      obtain ⟨u, hu, hdec⟩ := (idealIface n).exists_word_of_mem_support_lowerWith_query
        p.replyBound (.inr .poll) hrPoll
      obtain ⟨u₁, hu₁, hback⟩ := Decoder.decode_sum_eq_inr hdec
      have hml := length_broadcastBackPort_decode_status_le hback
      rw [hu₁, List.length_cons] at hu
      rcases hr0 with ⟨hc0, hn0, rfl⟩
      refine ⟨rfl, ?_⟩
      simp only [stepHonestPartyWord, dsRoundCompute, hc0, hn0, Nat.not_lt_zero, ne_eq,
        not_true_eq_false, or_self, ↓reduceIte, SyncSigWordState.onInput, Nat.zero_lt_succ,
        true_and]
      split_ifs
      · refine le_trans ?_ (le_max_right _ _)
        simp only [r0Len, midStep, or_true, ↓reduceIte, max_self, inspLen, Function.update_self]
        change ((syncSigBackPort n).reply _).length + 1 ≤ _
        rw [length_syncSigBackPort_reply]
        have hsub := length_encSortedFinset_subset (encSyncSigChain n)
          (Finset.filter_subset (fun ch => sD.syncSig.canSendChain i i ch = true)
            ({⟨msg, [i]⟩} : Finset (SyncSigChain n (List Bool))))
        rw [length_encSortedFinset (encSyncSigChain n) {⟨msg, [i]⟩}, Finset.sum_singleton,
          length_encSyncSigChain] at hsub
        have hls : (encList (encFinEnum (Fin n)) [i]).length = 2 * i.val + 1 := by
          enc_len [encFinEnum_fin_apply]
        have h0 := length_encNat_le_self 0
        have hi' := i.isLt
        dsimp only [encChainSet] at hsub ⊢
        omega
      · exact (by simp [r0Len, midStep, inspLen, hc0] : _ ≤ r0Len i t p.corrupted sD).trans
          (le_max_left _ _)
    | .inl _ | .inr (.status none _ _) | .inr .ack =>
      exact WordInterface.eq_of_mem_lowerWith_pure hcont ▸ ⟨rfl, le_max_left _ _⟩
  · obtain ⟨_, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨_, -, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
    exact WordInterface.eq_of_mem_lowerWith_pure h2 ▸ ⟨rfl, hstep_le hi hr0⟩
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ ⟨rfl, hstep_le hi hr0⟩

/-! ### Per-message signing potential and key-guarded joint state codec -/

private structure SigBounds where
  cK : ℕ
  dK : ℕ
  cS : ℕ
  dS : ℕ

private abbrev SignBounded (S : WordSignatureScheme) (B : SigBounds) : Prop :=
  ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
    sig.length ≤ B.cS * ((encProd encBits encBits x).length + 1) ^ B.dS

private def emptyKeys (n : ℕ) : Fin n → SyncSigKeyPair := fun _ => ⟨[], []⟩

private noncomputable def keyCap (n : ℕ) (B : SigBounds) (κ : ℕ) : ℕ :=
  B.cK * (2 * κ + Nat.card (Finset (Fin n)) + 2) ^ B.dK + (encSyncSigKeys n (emptyKeys n)).length

private noncomputable def msgWeight (n : ℕ) (B : SigBounds) (κ l : ℕ) : ℕ :=
  B.cS * (2 * keyCap n B κ + 3 * l + 2) ^ B.dS

private theorem msgWeight_mono (n : ℕ) (B : SigBounds) (κ : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    msgWeight n B κ l₁ ≤ msgWeight n B κ l₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private noncomputable def offKeyPow (n : ℕ) (B : SigBounds) (κ : ℕ)
    (keys : Fin n → SyncSigKeyPair) : ℕ :=
  let L := (encSyncSigKeys n keys).length
  if L ≤ keyCap n B κ then 0 else 2 ^ L

private def offKeyReserve (n : ℕ) (B : SigBounds) (L r : ℕ) : ℕ :=
  (n + 1) ^ n * B.cS * (3 * L + 2) ^ B.dS * r

private def setPot {n : ℕ} (w : ℕ → ℕ) (P : Finset (SyncSignedChain n)) : ℕ :=
  ∑ sc ∈ P, w sc.msg.length

private def netPot {n : ℕ} (w : ℕ → ℕ) (net : SyncNetState n (SyncSignedChain n)) : ℕ :=
  (∑ j : Fin n, setPot w (net.outbox j)) + (∑ j : Fin n, setPot w (net.injected j)) +
    setPot w net.prevHonest + ∑ j : Fin n, setPot w (net.prevInjected j)

private noncomputable def r0Pot {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin n)) (curR : ℕ) (sD : DSWordSimState n) : ℕ :=
  if curR = 0 then r0Len sender t C sD * msgWeight n B κ (r0Len sender t C sD) else 0

private def batchFactor (n : ℕ) : ℕ :=
  (8 * n + 9) * (2 + (n + 8) * (n + 6)) + 8

private def jointFactor (n t : ℕ) : ℕ :=
  64 * (n + 1) * batchFactor n + 16 * dsGrowthConst n t * (n + 10) + 256 * (n + 1)

private theorem jointFactor_pos (n t : ℕ) : 0 < jointFactor n t := by
  dsimp only [jointFactor]
  omega

private theorem netPot_registerKey {n : ℕ} (w : ℕ → ℕ) (net : SyncNetState n (SyncSignedChain n))
    (i : Fin n) (pk : List Bool) : netPot w (net.registerKey i pk) = netPot w net := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

private theorem sum_setPot_update_le {n : ℕ} (w : ℕ → ℕ)
    (f : Fin n → Finset (SyncSignedChain n)) (j : Fin n) (P : Finset (SyncSignedChain n)) {d : ℕ}
    (h : setPot w P ≤ setPot w (f j) + d) :
    ∑ k : Fin n, setPot w (Function.update f j P k) ≤ (∑ k : Fin n, setPot w (f k)) + d := by
  rw [Finset.sum_congr rfl fun k _ => Function.apply_update (fun _ Q => setPot w Q) f j P k,
    Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) fun k => setPot w (f k)]
  omega

private theorem card_short_nodup_chains_le {n L : ℕ} (vc : Finset (SyncSigChain n (List Bool)))
    (hnd : ∀ ch ∈ vc, ch.signers.Nodup) :
    (vc.filter fun ch => ch.msg.length < L).card ≤ 2 ^ L * (n + 1) ^ n := by
  let f : SyncSigChain n (List Bool) → (Fin L → Bool) × (Fin n → Option (Fin n)) :=
    fun ch => (fun k => (ch.msg ++ [true])[k.val]?.getD false, fun k => ch.signers[k.val]?)
  have hle_msg {a b : List Bool} (hb : b.length < L)
      (heq : ∀ k : Fin L, (a ++ [true])[k.val]?.getD false = (b ++ [true])[k.val]?.getD false) :
      b.length ≤ a.length := Nat.not_lt.mp fun hlt => by
    have hk := heq ⟨b.length, hb⟩
    rw [List.getElem?_eq_none (by simpa using hlt), List.getElem?_append_right le_rfl,
      Nat.sub_self] at hk
    simp at hk
  refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_).trans_eq (by simp)
  rintro ⟨m₁, l₁⟩ h₁ ⟨m₂, l₂⟩ h₂ hf
  obtain ⟨hv₁, hm₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hv₂, hm₂⟩ := Finset.mem_filter.mp h₂
  have hf₁ := congrFun (congrArg Prod.fst hf)
  have hlen := le_antisymm (hle_msg hm₁ fun k => (hf₁ k).symm) (hle_msg hm₂ hf₁)
  refine congrArg₂ SyncSigChain.mk (List.ext_getElem hlen fun j hj₁ hj₂ => by
    simpa [f, List.getElem?_append_left hj₁, List.getElem?_append_left hj₂,
      List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using hf₁ ⟨j, hj₁.trans hm₁⟩)
    (List.ext_getElem? fun j => if hj : j < n then congrFun (congrArg Prod.snd hf) ⟨j, hj⟩ else by
      rw [List.getElem?_eq_none (((hnd _ hv₁).length_le_card.trans_eq (Fintype.card_fin n)).trans
          (Nat.le_of_not_lt hj)),
        List.getElem?_eq_none (((hnd _ hv₂).length_le_card.trans_eq (Fintype.card_fin n)).trans
          (Nat.le_of_not_lt hj))])

private theorem sum_signRoundBatch_le {n : ℕ} {S : WordSignatureScheme}
    {sender i : Fin n} {sk : List Bool} {curR : ℕ} {pks : Fin n → Option (List Bool)}
    {prev : Finset (SyncSignedChain n)} {chains : Finset (SyncSigChain n (List Bool))}
    {pkts : Finset (SyncSignedChain n)}
    (hpkts : pkts ∈ (signRoundBatch S sender i sk curR pks prev chains).eval.support)
    (f : SyncSignedChain n → ℕ) (g : SyncSigChain n (List Bool) → ℕ)
    (hfg : ∀ ch sig, sig ∈ (S.sign sk ch.msg).eval.support →
      f (extendSignedChain i curR (verifiedInbox S sender pks curR prev) ch sig) ≤ g ch) :
    ∑ sc ∈ pkts, f sc ≤ ∑ ch ∈ validSendChains S sender i curR pks prev chains, g ch := by
  set vc := validSendChains S sender i curR pks prev chains
  set items := validSendList S sender i curR pks prev chains
  rw [signRoundBatch, signRoundBatchM, ProbComp.eval_map, PMF.mem_support_map_iff] at hpkts
  obtain ⟨sigs, hsigs, rfl⟩ := hpkts
  rw [ProbComp.mem_support_mapM_iff, List.forall₂_map_left_iff] at hsigs
  rw [assembleSignedBatch, ← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup _)]
  refine (((List.dedup_sublist _).map f).sum_le_sum fun _ _ => Nat.zero_le _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_sum (g := fun p => g p.1) fun p hp => ?_).trans ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hki : k < items.length := lt_of_lt_of_le (by simpa using hk) (Nat.min_le_left _ _)
    have hks : k < sigs.length := lt_of_lt_of_le (by simpa using hk) (Nat.min_le_right _ _)
    simpa only [Function.comp_apply, List.getElem_zip] using
      hfg items[k] sigs[k] ((List.forall₂_iff_get.mp hsigs).2 k hki hks)
  · change ((items.zip sigs).map (g ∘ Prod.fst)).sum ≤ _
    rw [← List.map_map, List.map_fst_zip hsigs.length_eq.le,
      show validSendList S sender i curR pks prev chains =
        sortedFinsetList (encSyncSigChain n) vc from rfl,
      ← List.sum_toFinset _ (nodup_sortedFinsetList _ vc),
      show (sortedFinsetList (encSyncSigChain n) vc).toFinset = vc from
        Finset.ext fun _ => by simp]

private theorem validSend_zero_ne {n : ℕ} (S : WordSignatureScheme) {sender i : Fin n}
    (hne : i ≠ sender) (pks : Fin n → Option (List Bool)) (prev : Finset (SyncSignedChain n))
    (chains : Finset (SyncSigChain n (List Bool))) :
    validSendChains S sender i 0 pks prev chains = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hch => by
    have hc := (Finset.mem_filter.mp hch).2
    simp [canSendFrom, hne] at hc

private theorem sum_validSend_weight_le {m t κ : ℕ} (S : WordSignatureScheme) (B : SigBounds)
    (sender i : Fin (m + 1)) (C : Finset (Fin (m + 1)))
    (sA : SyncSigSimState (m + 1)) (sD : DSWordSimState (m + 1)) :
    ∑ ch ∈ validSendChains S sender i sA.net.currentRound sA.net.pks (sA.net.prevInbox i)
        (sD.syncSig.outbox i), msgWeight (m + 1) B κ ch.msg.length ≤
      netPot (msgWeight (m + 1) B κ) sA.net +
        r0Pot sender t B κ C sA.net.currentRound sD := by
  set w := msgWeight (m + 1) B κ
  by_cases hr : sA.net.currentRound = 0
  · rw [hr]
    by_cases his : i = sender
    · subst his
      have hr0 : (encChainSet (m + 1) (sD.syncSig.outbox i)).length ≤ r0Len i t C sD :=
        (length_outbox_le_inspLen i sD).trans (le_max_left _ _)
      refine ((sum_le_mul_encSortedFinset (encSyncSigChain (m + 1)) (Finset.filter_subset _ _)
        (fun ch => w ch.msg.length) (w (r0Len i t C sD)) fun ch hch => ?_).trans ?_).trans
          (Nat.le_add_left _ _)
      · have hs := Finset.single_le_sum (f := fun c => 2 * (encSyncSigChain (m + 1) c).length + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_of_mem_filter ch hch)
        rw [← length_encSortedFinset, length_encSyncSigChain] at hs
        dsimp only [encChainSet] at hr0
        exact (msgWeight_mono (m + 1) B κ (by omega)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      · simp only [r0Pot, ↓reduceIte, Nat.mul_comm (r0Len i t C sD)]
        exact Nat.mul_le_mul_left _ hr0
    · simp [validSend_zero_ne S his]
  · refine ((Finset.sum_le_sum fun ch hch => ?_).trans
      (sum_validSend_pos_le S sender i hr sA.net.pks (sA.net.prevInbox i) _
        fun sc => w sc.msg.length)).trans ?_
    · obtain ⟨sc₀, -, hp, ht, -⟩ :=
        (validSend_nodup_and_prefix S sender i _ sA.net.pks _ hch).2 hr
      have hm : sc₀.msg = ch.msg := congrArg SyncSigChain.msg ht
      simp only [hp, Option.elim_some, hm, le_rfl]
    · have hu : setPot w (sA.net.prevHonest ∪ sA.net.prevInjected i) ≤
          setPot w sA.net.prevHonest + setPot w (sA.net.prevInjected i) :=
        Finset.sum_union_le_of_nonneg fun _ _ => Nat.zero_le _
      have hi := Finset.single_le_sum (f := fun j => setPot w (sA.net.prevInjected j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [SyncNetState.prevInbox, netPot, setPot] at hu hi ⊢
      omega

private theorem setPot_signRoundBatch_le {m t κ : ℕ} {S : WordSignatureScheme} (B : SigBounds)
    (sender i : Fin (m + 1)) (C : Finset (Fin (m + 1)))
    (sA : SyncSigSimState (m + 1)) (sD : DSWordSimState (m + 1))
    {pkts : Finset (SyncSignedChain (m + 1))}
    (hpkts : pkts ∈ (signRoundBatch S sender i (sA.keys i).sk sA.net.currentRound
      sA.net.pks (sA.net.prevInbox i) (sD.syncSig.outbox i)).eval.support) :
    setPot (msgWeight (m + 1) B κ) pkts ≤
      netPot (msgWeight (m + 1) B κ) sA.net + r0Pot sender t B κ C sA.net.currentRound sD :=
  (sum_signRoundBatch_le hpkts _ _ fun _ _ _ => le_rfl).trans
    (sum_validSend_weight_le S B sender i C sA sD)

/-! ### Joint padded `WordCodec` and polynomial-time pack/unpack -/

private structure JointParts (m : ℕ) where
  sA : SyncSigSimState (m + 1)
  wD : List Bool
  r : ℕ

private structure JointCtx (m : ℕ) where
  param : PPTParam (m + 1)
  sA : SyncSigSimState (m + 1)
  wD : List Bool

noncomputable section

private enc_structure encJointParts (m : ℕ) : JointParts m where
  sA : (encSyncSigSimRaw m), wD : encBits, r : encUnary

private enc_structure encJointCtx (m : ℕ) : JointCtx m where
  param : (encPPTParam (m + 1)), sA : (encSyncSigSimRaw m), wD : encBits

private def jointBase {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (sA : SyncSigSimState (m + 1)) (wD : List Bool)
    (r : ℕ) : ℕ :=
  let rawLen := (encProd (encSyncSigSimRaw m) encBits (sA, wD)).length
  4 * rawLen + 2 * r + 3 + netPot (msgWeight (m + 1) B κ) sA.net +
    r0Pot sender t B κ C sA.net.currentRound ((dsCod sender t κ C).decode wD) +
    offKeyReserve (m + 1) B (encSyncSigKeys (m + 1) sA.keys).length r

private abbrev jBase {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (sA : SyncSigSimState (m + 1))
    (sD : DSWordSimState (m + 1)) : ℕ :=
  jointBase sender t B κ C sA ((dsCod sender t κ C).enc sD) (offKeyPow (m + 1) B κ sA.keys)

private theorem jBase_eq {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (sA : SyncSigSimState (m + 1))
    (sD : DSWordSimState (m + 1)) :
    jBase sender t B κ C sA sD =
      16 * (encSyncSigKeys (m + 1) sA.keys).length + 8 * (encSyncNetState m sA.net).length +
        4 * ((dsCod sender t κ C).enc sD).length + 2 * offKeyPow (m + 1) B κ sA.keys + 15 +
        netPot (msgWeight (m + 1) B κ) sA.net + r0Pot sender t B κ C sA.net.currentRound sD +
        offKeyReserve (m + 1) B (encSyncSigKeys (m + 1) sA.keys).length
          (offKeyPow (m + 1) B κ sA.keys) := by
  dsimp only [jBase, jointBase]
  rw [WordCodec.decode_enc]
  enc_len [encSyncSigSimRaw_apply, encSyncSigSimRawFields, encSyncSigKeys]

private theorem jBase_net_le {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (sA : SyncSigSimState (m + 1))
    (net' : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (sD : DSWordSimState (m + 1))
    {a b : ℕ} (hcur : net'.currentRound = sA.net.currentRound)
    (hlen : (encSyncNetState m net').length ≤ (encSyncNetState m sA.net).length + a)
    (hnp : netPot (msgWeight (m + 1) B κ) net' ≤ netPot (msgWeight (m + 1) B κ) sA.net + b) :
    jBase sender t B κ C { sA with net := net' } sD ≤ jBase sender t B κ C sA sD + 8 * a + b := by
  rw [jBase_eq, jBase_eq]
  dsimp only
  rw [hcur]
  omega

private theorem sum_validSend_raw_le {m t κ : ℕ} (S : WordSignatureScheme)
    (sender i : Fin (m + 1)) (C : Finset (Fin (m + 1)))
    (sA : SyncSigSimState (m + 1)) (sD : DSWordSimState (m + 1)) :
    let curR := sA.net.currentRound
    let prev := sA.net.prevInbox i
    let vp := verifiedInbox S sender sA.net.pks curR prev
    ∑ ch ∈ validSendChains S sender i curR sA.net.pks prev (sD.syncSig.outbox i),
        (4 * ch.msg.length + 2 * (encList (encSyncSignedEntry (m + 1))
          (if curR = 0 then [] else pickPrefixEntries vp ch)).length + (8 * (m + 1) + 9)) ≤
      (8 * (m + 1) + 9) * ((encSyncNetState m sA.net).length +
        ((dsCod sender t κ C).enc sD).length + (m + 1 + 8) * (m + 1 + 6)) := by
  intro curR prev vp
  by_cases hr : curR = 0
  · by_cases his : i = sender
    · subst his
      have hi := Nat.add_le_add_right (length_syncSigIdeal_inspectParty_le i) 3
      have hob := (length_outbox_le_inspLen i sD).trans ((dsCert_sub_le i t κ C
        (.inr (.inspectParty i)) sD).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _))
      exact (sum_le_mul_encSortedFinset (encSyncSigChain (m + 1)) (Finset.filter_subset _ _)
        _ (8 * (m + 1) + 9) fun ch _ => by
          simp only [hr, ↓reduceIte, encList_nil, List.length_nil, length_encSyncSigChain]
          nlinarith).trans (Nat.mul_le_mul_left _
            (hob.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)))
    · simp [hr, validSend_zero_ne S his]
  · refine ((Finset.sum_le_sum fun ch hch => ?_).trans
      (sum_validSend_pos_le S sender i hr sA.net.pks prev _
        fun sc => (8 * (m + 1) + 9) * (2 * (encSyncSignedChain (m + 1) sc).length + 1))).trans ?_
    · obtain ⟨sc₀, -, hp, ht, -⟩ :=
        (validSend_nodup_and_prefix S sender i curR sA.net.pks prev hch).2 hr
      have hm : sc₀.msg = ch.msg := congrArg SyncSigChain.msg ht
      simp only [hr, ↓reduceIte, pickPrefixEntries, vp, hp, Option.elim_some,
        length_encSyncSignedChain, ← hm]
      nlinarith
    · rw [← Finset.mul_sum, ← length_encSortedFinset]
      exact Nat.mul_le_mul_left _ ((length_syncNet_prevInbox_le sA.net i).trans (by omega))

private theorem length_signRoundBatch_le {m t κ : ℕ} {S : WordSignatureScheme} {B : SigBounds}
    (hsign : SignBounded S B) (sender i : Fin (m + 1)) (C : Finset (Fin (m + 1)))
    (sA : SyncSigSimState (m + 1)) (sD : DSWordSimState (m + 1))
    {pkts : Finset (SyncSignedChain (m + 1))}
    (hpkts : pkts ∈ (signRoundBatch S sender i (sA.keys i).sk sA.net.currentRound
      sA.net.pks (sA.net.prevInbox i) (sD.syncSig.outbox i)).eval.support) :
    (encSignedChainSet (m + 1) pkts).length ≤ batchFactor (m + 1) * jBase sender t B κ C sA sD := by
  set curR := sA.net.currentRound
  set prev := sA.net.prevInbox i
  set vp := verifiedInbox S sender sA.net.pks curR prev
  set vc := validSendChains S sender i curR sA.net.pks prev (sD.syncSig.outbox i)
  set L := (encSyncSigKeys (m + 1) sA.keys).length
  set w := msgWeight (m + 1) B κ
  let short (ch : SyncSigChain (m + 1) (List Bool)) : ℕ :=
    if L ≤ keyCap (m + 1) B κ ∨ L ≤ ch.msg.length then 0 else B.cS * (3 * L + 2) ^ B.dS
  let rawC (ch : SyncSigChain (m + 1) (List Bool)) : ℕ :=
    4 * ch.msg.length + 2 * (encList (encSyncSignedEntry (m + 1))
      (if curR = 0 then [] else pickPrefixEntries vp ch)).length + (8 * (m + 1) + 9)
  have hlen : (encSignedChainSet (m + 1) pkts).length ≤
      (∑ ch ∈ vc, rawC ch) + 4 * (∑ ch ∈ vc, w ch.msg.length) + 4 * (∑ ch ∈ vc, short ch) := by
    rw [encSignedChainSet, length_encSortedFinset]
    refine (sum_signRoundBatch_le hpkts _
      (fun ch => rawC ch + 4 * w ch.msg.length + 4 * short ch) fun ch sig hs => ?_).trans_eq
      (by simp only [vc, Finset.sum_add_distrib, ← Finset.mul_sum])
    have hsk := (length_syncSigKey_pk_sk_le sA.keys i).2
    have h1 : sig.length ≤ B.cS * (2 * L + ch.msg.length + 2) ^ B.dS :=
      (hsign ((sA.keys i).sk, ch.msg) sig hs).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _))
    have hsl : sig.length ≤ w ch.msg.length + short ch := by
      dsimp only [short, w, msgWeight]
      split_ifs with hc
      · rcases hc with hc | hc <;> exact (h1.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by omega) _))).trans (Nat.le_add_right _ _)
      · exact (h1.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by omega) _))).trans (Nat.le_add_left _ _)
    dsimp only [extendSignedChain, rawC, vp]
    rw [length_encSyncSignedChain, length_encList_append_singleton, length_encSyncSignedEntry]
    dsimp only
    omega
  have hshort : ∑ ch ∈ vc, short ch ≤
      offKeyReserve (m + 1) B L (offKeyPow (m + 1) B κ sA.keys) := by
    change _ ≤ offKeyReserve (m + 1) B L (if L ≤ keyCap (m + 1) B κ then 0 else 2 ^ L)
    by_cases hL : L ≤ keyCap (m + 1) B κ
    · simp [short, offKeyReserve, hL]
    · simp only [short, offKeyReserve, hL, false_or, ↓reduceIte, ← not_lt, ite_not, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      exact Nat.not_lt.mpr ((Nat.mul_le_mul_right (B.cS * (3 * L + 2) ^ B.dS)
        (card_short_nodup_chains_le (L := L) vc fun _ hch =>
          (validSend_nodup_and_prefix S sender i curR sA.net.pks prev hch).1)).trans_eq (by ring))
  have hraw : ∑ ch ∈ vc, rawC ch ≤ _ := sum_validSend_raw_le (t := t) (κ := κ) S sender i C sA sD
  have hw := sum_validSend_weight_le (t := t) (κ := κ) S B sender i C sA sD
  have hbe := jBase_eq sender t B κ C sA sD
  have hrm := hraw.trans (Nat.mul_le_mul_left _ ((Nat.add_le_add
    (show _ ≤ 2 * jBase sender t B κ C sA sD by omega)
    (Nat.le_mul_of_pos_right _ (show 0 < jBase sender t B κ C sA sD by omega))).trans_eq
    (Nat.add_mul 2 _ _).symm))
  dsimp only [batchFactor, w, L, vc, curR, prev] at hlen hshort hrm ⊢
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

private def jointPack {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (u : JointParts m) : List Bool :=
  let raw := encProd (encSyncSigSimRaw m) encBits (u.sA, u.wD)
  let k := jointFactor (m + 1) t ^ syncNetStepsLeft (t + 1) u.sA.net
  let tail := k * jointBase sender t B κ C u.sA u.wD u.r - (4 * raw.length + 2 * u.r + 3)
  encProd (encProd encBits encUnary) encUnary ((raw, u.r), tail)

private def jointUnpack {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (stateW : List Bool) : JointParts m :=
  let inner := (((Decoder.bits.pair Decoder.unary).pair Decoder.unary).decode stateW).1
  let sA₀ := (syncSigSimRawDecoder m).decode (undelimit inner.1)
  let cod := dsCod sender t κ C
  let L := (encSyncSigKeys (m + 1) sA₀.keys).length
  let good : JointParts m := ⟨sA₀, cod.enc (cod.decode (dropDelimited inner.1)), inner.2⟩
  let bad : JointParts m :=
    ⟨{ keys := emptyKeys (m + 1), net := { corrupt := ∅ } }, cod.enc (cod.decode []), 0⟩
  if L ≤ keyCap (m + 1) B κ then (if inner.2 = 0 then good else bad)
  else (if inner.2 = 2 ^ L then good else bad)

private def jointEnc {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1)))
    (s : SyncSigSimState (m + 1) × DSWordSimState (m + 1)) : List Bool :=
  jointPack sender t B κ C
    ⟨s.1, (dsCod sender t κ C).enc s.2, offKeyPow (m + 1) B κ s.1.keys⟩

private def jointDec {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (stateW : List Bool) :
    SyncSigSimState (m + 1) × DSWordSimState (m + 1) :=
  let u := jointUnpack sender t B κ C stateW
  (u.sA, (dsCod sender t κ C).decode u.wD)

private theorem jointUnpack_spec {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) (stateW : List Bool) :
    let u := jointUnpack sender t B κ C stateW
    let s := jointDec sender t B κ C stateW
    u.wD = (dsCod sender t κ C).enc s.2 ∧ u.r = offKeyPow (m + 1) B κ s.1.keys := by
  have he : (encSyncSigKeys (m + 1) (emptyKeys (m + 1))).length ≤ keyCap (m + 1) B κ :=
    Nat.le_add_left _ _
  dsimp only [jointDec, jointUnpack]
  split_ifs with hL hr hr
  · exact ⟨(WordCodec.decode_enc _ _).symm ▸ rfl, by simp only [offKeyPow, hL, hr, ↓reduceIte]⟩
  · exact ⟨(WordCodec.decode_enc _ _).symm ▸ rfl, by simp only [offKeyPow, he, ↓reduceIte]⟩
  · exact ⟨(WordCodec.decode_enc _ _).symm ▸ rfl, by simp only [offKeyPow, hL, hr, ↓reduceIte]⟩
  · exact ⟨(WordCodec.decode_enc _ _).symm ▸ rfl, by simp only [offKeyPow, he, ↓reduceIte]⟩

private theorem jointDec_enc {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1)))
    (s : SyncSigSimState (m + 1) × DSWordSimState (m + 1)) :
    jointDec sender t B κ C (jointEnc sender t B κ C s) = s := by
  rcases s with ⟨sA, sD⟩
  dsimp only [jointDec, jointUnpack, jointEnc, jointPack]
  rw [Decoder.decode_enc]
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    Decoder.decode_enc, offKeyPow]
  by_cases hL : (encSyncSigKeys (m + 1) sA.keys).length ≤ keyCap (m + 1) B κ <;>
    simp only [hL, ↓reduceIte, WordCodec.decode_enc]

private def jointCodec {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1)) (t : ℕ)
    (B : SigBounds) : StateCodec (dsWordSimOfEUFCMA S (m + 1) sender t) := fun κ C =>
  { enc := ⟨jointEnc sender t B κ C, Function.LeftInverse.injective (jointDec_enc sender t B κ C)⟩
    decode := jointDec sender t B κ C
    decode_enc := jointDec_enc sender t B κ C }

private theorem jointPack_eq_codec_enc {m : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (t : ℕ) (B : SigBounds) (κ : ℕ) (C : Finset (Fin (m + 1))) (u : JointParts m)
    (s : SyncSigSimState (m + 1) × DSWordSimState (m + 1))
    (hsA : u.sA = s.1) (hwD : u.wD = (dsCod sender t κ C).enc s.2)
    (hr : u.r = offKeyPow (m + 1) B κ s.1.keys) :
    jointPack sender t B κ C u = (jointCodec S sender t B κ C).enc s := by
  cases u
  dsimp only at hsA hwD hr
  subst hsA hwD hr
  rfl

private theorem length_jointEnc {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1)))
    (s : SyncSigSimState (m + 1) × DSWordSimState (m + 1)) :
    (jointEnc sender t B κ C s).length =
      jointFactor (m + 1) t ^ syncNetStepsLeft (t + 1) s.1.net *
        jBase sender t B κ C s.1 s.2 := by
  dsimp only [jointEnc, jointPack, jBase]
  set raw := encProd (encSyncSigSimRaw m) encBits (s.1, (dsCod sender t κ C).enc s.2)
  set r := offKeyPow (m + 1) B κ s.1.keys
  set k := jointFactor (m + 1) t ^ syncNetStepsLeft (t + 1) s.1.net
  set base := jointBase sender t B κ C s.1 ((dsCod sender t κ C).enc s.2) r
  have hb0 : 4 * raw.length + 2 * r + 3 ≤ base := by
    dsimp only [base, jointBase, raw, r]
    omega
  have hle : 4 * raw.length + 2 * r + 3 ≤ k * base :=
    hb0.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (jointFactor_pos (m + 1) t)))
  enc_len

private theorem cpt_setPot {n : ℕ} (B : SigBounds) {γ : Type} {eg : γ ↪ List Bool}
    {fκ : γ → ℕ} {fP : γ → Finset (SyncSignedChain n)}
    (hκ : ComputableInPolyTime fκ eg encUnary)
    (hP : ComputableInPolyTime fP eg (encSignedChainSet n)) :
    ComputableInPolyTime (fun x => setPot (msgWeight n B (fκ x)) (fP x)) eg encUnary := by
  have hlist : ComputableInPolyTime (fun x => sortedFinsetList (encSyncSignedChain n) (fP x))
      eg (encList (encSyncSignedChain n)) := hP.of_enc_eq fun _ => rfl
  have hcb : ComputableInPolyTime
      (fun z : γ × SyncSignedChain n => msgWeight n B (fκ z.1) z.2.msg.length)
      (encProd eg (encSyncSignedChain n)) encUnary := by
    have _ := hκ.comp (ComputableInPolyTime.fst eg (encSyncSignedChain n))
    realize_ppt [msgWeight, keyCap]
  refine (ComputableInPolyTime.unary_sum.comp (ComputableInPolyTime.mapWithInput
    (f := fun x sc => msgWeight n B (fκ x) sc.msg.length) hlist hcb)).of_enc_eq
    fun x => congrArg encUnary ?_
  dsimp only [Function.comp_apply, setPot]
  rw [← List.sum_toFinset _ (nodup_sortedFinsetList _ (fP x)),
    show (sortedFinsetList (encSyncSignedChain n) (fP x)).toFinset = fP x from
      Finset.ext fun _ => by simp]

private theorem cpt_jointPack {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds) :
    ComputableInPolyTime (fun x : PPTParam (m + 1) × JointParts m =>
        jointPack sender t B x.1.secParam x.1.corrupted x.2)
      (encProd (encPPTParam (m + 1)) (encJointParts m)) encBits := by
  let X := PPTParam (m + 1) × JointParts m
  let eIn := encProd (encPPTParam (m + 1)) (encJointParts m)
  have hκ : ComputableInPolyTime (fun x : X => x.1.secParam) eIn encUnary := by realize_ppt
  have hfn {g : X → Fin (m + 1) → Finset (SyncSignedChain (m + 1))}
      (hg : ComputableInPolyTime g eIn (encFinFn (m + 1) (encSignedChainSet (m + 1)))) :
      ComputableInPolyTime (fun x => ∑ j, setPot (msgWeight (m + 1) B x.1.secParam) (g x j))
        eIn encUnary :=
    ComputableInPolyTime.unary_finSum fun j =>
      cpt_setPot B hκ ((ComputableInPolyTime.finFn_apply _ j).comp hg)
  have _ : ComputableInPolyTime (fun x : X =>
      netPot (msgWeight (m + 1) B x.1.secParam) x.2.sA.net) eIn encUnary := by
    have _ := hfn (g := fun x => x.2.sA.net.outbox) (by realize_ppt)
    have _ := hfn (g := fun x => x.2.sA.net.injected) (by realize_ppt)
    have _ := cpt_setPot B hκ (fP := fun x => x.2.sA.net.prevHonest) (by realize_ppt)
    have _ := hfn (g := fun x => x.2.sA.net.prevInjected) (by realize_ppt)
    realize_ppt [netPot]
  have hst : ComputableInPolyTime (fun x : X => syncNetStepsLeft (t + 1) x.2.sA.net) eIn
      encUnary :=
    (computable_syncNetStepsLeft m (t + 1)).comp (by realize_ppt)
  have _ : ComputableInPolyTime (fun x : X =>
      jointFactor (m + 1) t ^ syncNetStepsLeft (t + 1) x.2.sA.net) eIn encUnary :=
    ((ComputableInPolyTime.binary_boundedTable (fun k => jointFactor (m + 1) t ^ k)
      (syncNetMaxSteps (m + 1) (t + 1))).comp
        (ComputableInPolyTime.unary_to_binary.comp hst)).of_enc_eq fun x => by
      simp [Function.comp_apply, syncNetStepsLeft_le (t + 1) x.2.sA.net]
  have _ := (cpt_r0Len sender t).comp (encIn := eIn) (g := fun x => (x.1, x.2.wD)) (by realize_ppt)
  have hraw : ComputableInPolyTime (fun x : X =>
      encProd (encSyncSigSimRaw m) encBits (x.2.sA, x.2.wD)) eIn encBits :=
    ComputableInPolyTime.encoding_comp (by realize_ppt)
  have _ := (ComputableInPolyTime.encoding_length (encSyncSigKeys (m + 1))).comp (encIn := eIn)
    (g := fun x => x.2.sA.keys) (by realize_ppt)
  have _ := ComputableInPolyTime.length_bits.comp hraw
  dsimp only [jointPack]
  exact ComputableInPolyTime.encoding_comp
    (by realize_ppt [jointBase, r0Pot, msgWeight, keyCap, offKeyReserve])

private theorem cpt_jointUnpack {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds) :
    ComputableInPolyTime (fun x : PPTParam (m + 1) × List Bool =>
        jointUnpack sender t B x.1.secParam x.1.corrupted x.2)
      (encProd (encPPTParam (m + 1)) encBits) (encJointParts m) := by
  let eIn := encProd (encPPTParam (m + 1)) encBits
  let dOut := (Decoder.bits.pair Decoder.unary).pair Decoder.unary
  let inner (x : PPTParam (m + 1) × List Bool) := (dOut.decode x.2).1
  have hin : ComputableInPolyTime inner eIn (encProd encBits encUnary) :=
    (dOut.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)).fst'
  have hraw : ComputableInPolyTime (fun x => (inner x).1) eIn encBits := hin.fst'
  have hr : ComputableInPolyTime (fun x => (inner x).2) eIn encUnary := hin.snd'
  have _ : ComputableInPolyTime (fun x => (syncSigSimRawDecoder m).decode (undelimit (inner x).1))
      eIn (encSyncSigSimRaw m) :=
    (syncSigSimRawDecoder m).computableInPolyTime.comp (by realize_ppt)
  have hL : ComputableInPolyTime (fun x => (encSyncSigKeys (m + 1)
      ((syncSigSimRawDecoder m).decode (undelimit (inner x).1)).keys).length) eIn encUnary :=
    (ComputableInPolyTime.encoding_length (encSyncSigKeys (m + 1))).comp (by realize_ppt)
  have hnorm0 : ComputableInPolyTime (fun x => (dsCod sender t x.1.secParam x.1.corrupted).enc
      ((dsCod sender t x.1.secParam x.1.corrupted).decode (dropDelimited (inner x).1)))
      eIn encBits :=
    (dsCert (m + 1) sender t).normalize.comp ((ComputableInPolyTime.fst _ _).prod
      (show ComputableInPolyTime (fun x => dropDelimited (inner x).1) eIn encBits by realize_ppt))
  have hnormE : ComputableInPolyTime (fun x => (dsCod sender t x.1.secParam x.1.corrupted).enc
      ((dsCod sender t x.1.secParam x.1.corrupted).decode [])) eIn encBits :=
    (dsCert (m + 1) sender t).normalize.comp
      ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const ([] : List Bool)))
  have hgood : ComputableInPolyTime (fun x => (⟨(syncSigSimRawDecoder m).decode
      (undelimit (inner x).1), (dsCod sender t x.1.secParam x.1.corrupted).enc
        ((dsCod sender t x.1.secParam x.1.corrupted).decode (dropDelimited (inner x).1)),
      (inner x).2⟩ : JointParts m)) eIn (encJointParts m) := by realize_ppt
  have hbad : ComputableInPolyTime (fun x =>
      (⟨{ keys := emptyKeys (m + 1), net := { corrupt := ∅ } },
      (dsCod sender t x.1.secParam x.1.corrupted).enc
        ((dsCod sender t x.1.secParam x.1.corrupted).decode []), 0⟩ : JointParts m))
      eIn (encJointParts m) := by realize_ppt
  exact ComputableInPolyTime.ite_decide (by realize_ppt [keyCap])
    (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hr (.const 0)) hgood hbad)
    (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp hr)
      (ComputableInPolyTime.binary_two_pow.comp hL)) hgood hbad)

/-! ### Additive padded-state growth and strict-PPT certificate for `dsWordSimOfEUFCMA` -/

private def jointDelta (n t : ℕ) (B : SigBounds) (κ b qlen : ℕ) : ℕ :=
  let rb := 4 * b + 4 * n + 20
  4 * dsGrowthConst n t * (qlen + b + 1) + 64 * qlen + 32 * (n + 1) +
    msgWeight n B κ qlen + rb * msgWeight n B κ rb

private theorem jointEnc_le_of_step {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (B : SigBounds)
    (κ : ℕ) (C : Finset (Fin (m + 1))) {δ : ℕ}
    {s s' : SyncSigSimState (m + 1) × DSWordSimState (m + 1)}
    (h : (syncNetStepsLeft (t + 1) s'.1.net ≤ syncNetStepsLeft (t + 1) s.1.net ∧
        jBase sender t B κ C s'.1 s'.2 ≤ jBase sender t B κ C s.1 s.2 + δ) ∨
      (syncNetStepsLeft (t + 1) s'.1.net + 1 ≤ syncNetStepsLeft (t + 1) s.1.net ∧
        jBase sender t B κ C s'.1 s'.2 ≤
          jointFactor (m + 1) t * jBase sender t B κ C s.1 s.2)) :
    (jointEnc sender t B κ C s').length ≤ (jointEnc sender t B κ C s).length +
      jointFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) * δ := by
  have hpos := jointFactor_pos (m + 1) t
  rw [length_jointEnc, length_jointEnc]
  rcases h with ⟨hst, hb⟩ | ⟨hst, hb⟩
  · exact ((Nat.mul_le_mul (Nat.pow_le_pow_right hpos hst) hb).trans_eq (Nat.mul_add _ _ _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hpos (syncNetStepsLeft_le (t + 1) s.1.net))) _)
  · refine ((Nat.mul_le_mul_left _ hb).trans ?_).trans (Nat.le_add_right _ _)
    rw [← Nat.mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos hst)

private theorem dsCod_applyInjects_le {n : ℕ} [NeZero n] (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (stH : DSHybridState n (List Bool)) :
    ∀ (l : List (Fin n × SyncSigChain n (List Bool))) (w : SyncSigWordState n),
      ((dsCod sender t κ C).enc ⟨stH, applyInjects sender (t + 1) l w⟩).length ≤
        ((dsCod sender t κ C).enc ⟨stH, w⟩).length +
          dsGrowthConst n t * (l.map fun p => (encSyncSigChain n p.2).length + 2 * n + 7).sum
  | [], _ => Nat.le_add_right _ _
  | p :: rest, w => by
    have hq := length_syncSigIdeal_inject_le p.1 p.2
    have hs := (dsCert_sub_le sender t κ C (.inr (.inject p.1 p.2)) ⟨stH, w⟩).2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq 3)) _)
    refine (dsCod_applyInjects_le sender t κ C stH rest _).trans ?_
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_assoc, dsSyncSigStepRouted,
      routedPure_inr] at hs ⊢
    omega

private theorem dsCod_advSyncSig_le {n : ℕ} [NeZero n] (S : WordSignatureScheme) (sender : Fin n)
    (t κ : ℕ) (C : Finset (Fin n)) (sA : SyncSigSimState n) (sD : DSWordSimState n) {K : ℕ}
    (hinj : ∑ j, (encSignedChainSet n (sA.net.injected j)).length ≤ K) :
    ((dsCod sender t κ C).enc { sD with syncSig := advSyncSig S sender t C sA sD.syncSig }).length ≤
      ((dsCod sender t κ C).enc sD).length +
        dsGrowthConst n t * ((2 * n + 7) * K) + 4 * dsGrowthConst n t := by
  let injs := syncSigVerifiedInjections S sender (pksWithHonest C sA)
    sA.net.currentRound sA.net.injected
  have hd1 : ((dsCod sender t κ C).enc ⟨sD.hybrid, applyInjects sender (t + 1) injs
      sD.syncSig⟩).length ≤ ((dsCod sender t κ C).enc sD).length +
        dsGrowthConst n t * ((2 * n + 7) * K) :=
    (dsCod_applyInjects_le sender t κ C sD.hybrid injs sD.syncSig).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _
        ((sum_verifiedInjections_le S sender _ _ sA).trans (Nat.mul_le_mul_left _ hinj))) _)
  have hd2 := (dsCert_sub_le sender t κ C (.inr .advanceRound)
    ⟨sD.hybrid, applyInjects sender (t + 1) injs sD.syncSig⟩).2
  rw [show ((syncSigIdealNetPort n).query (.inr .advanceRound)).length = 1 from rfl] at hd2
  dsimp only [advSyncSig, dsSyncSigStepRouted, routedPure_inr] at hd2 ⊢
  exact hd2.trans (by omega)

private theorem jBase_advance_le {m t κ : ℕ} {S : WordSignatureScheme} {B : SigBounds}
    (hsign : SignBounded S B) (sender : Fin (m + 1)) (C : Finset (Fin (m + 1)))
    (sA : SyncSigSimState (m + 1)) (sD : DSWordSimState (m + 1))
    {fullOut : Fin (m + 1) → Finset (SyncSignedChain (m + 1))}
    (hfo : fullOut ∈ (sampleMissingOutboxes S sender C sA (dsViews sD)).eval.support) :
    jBase sender t B κ C (sA.advance C (pksWithHonest C sA) fullOut)
        { sD with syncSig := advSyncSig S sender t C sA sD.syncSig } ≤
      jointFactor (m + 1) t * jBase sender t B κ C sA sD := by
  set base := jBase sender t B κ C sA sD
  have hbe : base = _ := jBase_eq sender t B κ C sA sD
  have hnl := length_encSyncNetState sA.net
  have hfi : ∀ i : Fin (m + 1), setPot (msgWeight (m + 1) B κ) (fullOut i) ≤ base ∧
      (encSignedChainSet (m + 1) (fullOut i)).length ≤ batchFactor (m + 1) * base := fun i => by
    rw [ProbComp.support_eval] at hfo
    have hi := (OracleComp.mem_supportWith_pi_iff _ _ _).mp hfo i
    split_ifs at hi
    · have hi' : fullOut i ∈ (signRoundBatch S sender i (sA.keys i).sk sA.net.currentRound
          sA.net.pks (sA.net.prevInbox i) (sD.syncSig.outbox i)).eval.support :=
        (ProbComp.support_eval _).symm ▸ hi
      exact ⟨(setPot_signRoundBatch_le (t := t) B sender i C sA sD hi').trans (by omega),
        length_signRoundBatch_le hsign sender i C sA sD hi'⟩
    · rw [OracleComp.eq_of_mem_supportWith_pure hi]
      have hsp := Finset.single_le_sum (f := fun j => setPot (msgWeight (m + 1) B κ)
        (sA.net.outbox j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hob := length_encFinFn_entry_le (encSignedChainSet (m + 1)) sA.net.outbox i
      dsimp only [netPot] at hbe
      exact ⟨by omega, (by omega : _ ≤ base).trans (Nat.le_mul_of_pos_left base (Nat.succ_pos _))⟩
  have hho_len : (encSignedChainSet (m + 1) (honestOutboxPkts C fullOut)).length ≤
      (m + 1) * (batchFactor (m + 1) * base) :=
    (length_honestOutboxPkts_le C fullOut).trans
      ((Finset.sum_le_sum fun i _ => (hfi i).2).trans_eq (by simp))
  have hho_pot : setPot (msgWeight (m + 1) B κ) (honestOutboxPkts C fullOut) ≤ (m + 1) * base :=
    ((Finset.sum_biUnion_le_of_nonneg _ fullOut fun _ _ => Nat.zero_le _).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans
      ((Finset.sum_le_sum fun i _ => (hfi i).1).trans_eq (by simp))
  have hnet' := length_advance_net_le C sA fullOut hho_len
  change (encSyncNetState m (sA.advance C (pksWithHonest C sA) fullOut).net).length ≤ _ at hnet'
  have hd := dsCod_advSyncSig_le S sender t κ C sA sD
    ((sum_length_le_encFinFn (encSignedChainSet (m + 1)) sA.net.injected).trans
      (show _ ≤ base by omega))
  have hnp' : netPot (msgWeight (m + 1) B κ) (sA.advance C (pksWithHonest C sA) fullOut).net ≤
      (m + 1) * base + netPot (msgWeight (m + 1) B κ) sA.net := by
    simp only [netPot, SyncSigSimState.advance, setPot, Finset.sum_empty, Finset.sum_const_zero,
      zero_add] at hho_pot ⊢
    omega
  have hB1 : 16 * ((m + 1) * (batchFactor (m + 1) * base)) ≤
      64 * (m + 1 + 1) * batchFactor (m + 1) * base := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right base (Nat.mul_le_mul_right _ (by omega))
  have hG1 : 4 * (dsGrowthConst (m + 1) t * ((2 * (m + 1) + 7) * base)) +
      16 * dsGrowthConst (m + 1) t ≤ 16 * dsGrowthConst (m + 1) t * (m + 1 + 10) * base := by
    refine (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (show 0 < base by omega)) _).trans ?_
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right base (by nlinarith)
  have hC1 : 80 * (m + 1) + 80 + (m + 1) * base + 3 * base ≤ 256 * (m + 1 + 1) * base := by
    have h1 := Nat.le_mul_of_pos_right (80 * (m + 1 + 1)) (show 0 < base by omega)
    have h2 := Nat.mul_le_mul_right base
      (show 80 * (m + 1 + 1) + (m + 1) + 3 ≤ 256 * (m + 1 + 1) by omega)
    rw [Nat.add_mul, Nat.add_mul] at h2
    omega
  rw [jBase_eq, show (sA.advance C (pksWithHonest C sA) fullOut).keys = sA.keys from rfl,
    show r0Pot sender t B κ C (sA.advance C (pksWithHonest C sA) fullOut).net.currentRound
      { sD with syncSig := advSyncSig S sender t C sA sD.syncSig } = 0 from
      ite_eq_right (Nat.succ_ne_zero sA.net.currentRound), add_zero]
  dsimp only [jointFactor]
  rw [Nat.add_mul, Nat.add_mul]
  omega

private theorem jBase_inject_le {m t κ : ℕ} (sender : Fin (m + 1)) (B : SigBounds)
    (C : Finset (Fin (m + 1))) (sA : SyncSigSimState (m + 1)) (sD : DSWordSimState (m + 1))
    (j : Fin (m + 1)) (pkt : SyncSignedChain (m + 1)) (b : ℕ) :
    let net' := (sA.net.onBackdoor (t + 1) (.inject j pkt)).2
    let qlen := ((dsSigRoutedNetPort (m + 1)).query
      (.inr (.inr (.inr (.inr (.inr (.inject j pkt))))))).length
    syncNetStepsLeft (t + 1) net' ≤ syncNetStepsLeft (t + 1) sA.net ∧
      jBase sender t B κ C { sA with net := net' } sD ≤
        jBase sender t B κ C sA sD + jointDelta (m + 1) t B κ b qlen := by
  intro net' qlen
  obtain ⟨hst, hlen⟩ := length_syncNet_onBackdoor_le (t + 1) (.inject j pkt) sA.net
  have hq : ((syncNetBackPort (m + 1)).query (.inject j pkt)).length + 5 = qlen := rfl
  have h1 := length_syncNetBack_inject_le j pkt
  rw [length_encSyncSignedChain] at h1
  have hcur : net'.currentRound = sA.net.currentRound := by
    dsimp only [net', SyncNetState.onBackdoor]
    split_ifs <;> rfl
  have hnp : netPot (msgWeight (m + 1) B κ) net' ≤
      netPot (msgWeight (m + 1) B κ) sA.net + msgWeight (m + 1) B κ qlen := by
    dsimp only [net', SyncNetState.onBackdoor]
    split_ifs
    · have hwm := msgWeight_mono (m + 1) B κ (show pkt.msg.length ≤ qlen by omega)
      have hins : setPot (msgWeight (m + 1) B κ) (insert pkt (sA.net.injected j)) ≤
          setPot (msgWeight (m + 1) B κ) (sA.net.injected j) + msgWeight (m + 1) B κ qlen := by
        by_cases hm : pkt ∈ sA.net.injected j
        · simp [hm]
        · simp only [setPot, Finset.sum_insert hm]
          omega
      have hu := sum_setPot_update_le (msgWeight (m + 1) B κ) sA.net.injected j _ hins
      dsimp only [netPot]
      omega
    · exact Nat.le_add_right _ _
  exact ⟨hst, (jBase_net_le sender t B κ C sA net' sD hcur hlen hnp).trans (by
    dsimp only [jointDelta]
    omega)⟩

private theorem jBase_sub_le {m t : ℕ} {S : WordSignatureScheme} {B : SigBounds}
    (hsign : SignBounded S B) (sender : Fin (m + 1)) (p : PPTParam (m + 1))
    (sq : SyncSigRealQ (m + 1)) (sA sA' : SyncSigSimState (m + 1))
    (sD sD' : DSWordSimState (m + 1))
    (hpost : SubStepPost S sender t p.corrupted sq sA sD sA' sD') :
    let δ := jointDelta (m + 1) t B p.secParam p.replyBound
      ((dsSigRoutedNetPort (m + 1)).query (.inr (.inr sq))).length
    (syncNetStepsLeft (t + 1) sA'.net ≤ syncNetStepsLeft (t + 1) sA.net ∧
        jBase sender t B p.secParam p.corrupted sA' sD' ≤
          jBase sender t B p.secParam p.corrupted sA sD + δ) ∨
      (syncNetStepsLeft (t + 1) sA'.net + 1 ≤ syncNetStepsLeft (t + 1) sA.net ∧
        jBase sender t B p.secParam p.corrupted sA' sD' ≤
          jointFactor (m + 1) t * jBase sender t B p.secParam p.corrupted sA sD) := by
  have hbe := jBase_eq sender t B p.secParam p.corrupted sA sD
  cases hpost with
  | same => exact .inl ⟨le_rfl, Nat.le_add_right _ _⟩
  | pub i =>
    by_cases hc : sA.net.currentRound = 0 ∧ sA.net.pks i = none
    · have hpk := (length_syncSigKey_pk_sk_le sA.keys i).1
      have hjb := jBase_net_le sender t B p.secParam p.corrupted sA _ sD (b := 0)
        (SyncNetState.registerKey_currentRound ..)
        ((length_syncNet_registerKey_le sA.net i (sA.keys i).pk).trans_eq (Nat.add_assoc _ _ _))
        (netPot_registerKey _ _ _ _).le
      refine .inr ⟨syncNetStepsLeft_registerKey_lt (t + 1) _ hc, ?_⟩
      have hm := Nat.mul_le_mul_right (jBase sender t B p.secParam p.corrupted sA sD)
        (show 6 ≤ jointFactor (m + 1) t from
          (by omega : 6 ≤ 256 * (m + 1 + 1)).trans (Nat.le_add_left _ _))
      omega
    · simp only [SyncNetState.registerKey, hc, ↓reduceIte]
      exact .inl ⟨le_rfl, Nat.le_add_right _ _⟩
  | reg i pk hsq =>
    subst hsq
    obtain ⟨hst, hlen⟩ := length_syncNet_onInput_le (t + 1) i (.registerKey pk) sA.net
    have hq : ((syncNetPartyPort (m + 1)).query (i, .registerKey pk)).length + 5 =
        ((dsSigRoutedNetPort (m + 1)).query
          (.inr (.inr (.inr (.inr (.inl (i, .registerKey pk))))))).length := rfl
    have hjb := jBase_net_le sender t B p.secParam p.corrupted sA _ sD (b := 0)
      (SyncNetState.registerKey_currentRound ..) hlen (netPot_registerKey _ _ _ _).le
    exact .inl ⟨hst, hjb.trans (by
      dsimp only [jointDelta]
      omega)⟩
  | inj j pkt hsq => exact hsq ▸ .inl (jBase_inject_le sender B p.corrupted sA sD j pkt _)
  | cache i pkts hlt hrdy hpkts =>
    have hpk := (length_syncSigKey_pk_sk_le sA.keys i).1
    have hp := setPot_signRoundBatch_le (t := t) (κ := p.secParam) B sender i p.corrupted sA sD
      hpkts
    have hl := length_signRoundBatch_le (t := t) (κ := p.secParam) hsign sender i p.corrupted sA sD
      hpkts
    have hr := length_syncNet_registerKey_le sA.net i (sA.keys i).pk
    have ho := length_syncNet_setOutbox_le (sA.net.registerKey i (sA.keys i).pk) i pkts
    have hu := sum_setPot_update_le (msgWeight (m + 1) B p.secParam)
      (sA.net.registerKey i (sA.keys i).pk).outbox i pkts (Nat.le_add_left _ _)
    have hnr := netPot_registerKey (msgWeight (m + 1) B p.secParam) sA.net i (sA.keys i).pk
    have hjb := jBase_net_le sender t B p.secParam p.corrupted sA (sA.cacheOutbox i pkts).net sD
      (SyncNetState.registerKey_currentRound ..)
      (a := 4 * (sA.keys i).pk.length + 4 + 4 * (encSignedChainSet (m + 1) pkts).length)
      (b := setPot (msgWeight (m + 1) B p.secParam) pkts)
      ((ho.trans (Nat.add_le_add_right hr _)).trans_eq (by omega))
      (by
        dsimp only [SyncSigSimState.cacheOutbox, netPot] at hnr ⊢
        omega)
    refine .inr ⟨syncNetStepsLeft_setOutbox_lt (t + 1) _ pkts hlt hrdy, ?_⟩
    have hm := Nat.mul_le_mul_right (jBase sender t B p.secParam p.corrupted sA sD)
      (show 32 * batchFactor (m + 1) + 7 ≤ jointFactor (m + 1) t from Nat.add_le_add
        ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)) (by omega))
    rw [Nat.add_mul, Nat.mul_assoc] at hm
    exact hjb.trans (by omega)
  | adv fullOut hlt hfo =>
    refine .inr ⟨syncNetStepsLeft_advance_lt hlt rfl (Finset.sum_le_sum fun j _ => ?_),
      jBase_advance_le hsign sender p.corrupted sA sD hfo⟩
    by_cases hj : j ∈ p.corrupted <;> simp [SyncSigSimState.advance, pksWithHonest, hj]

private theorem mem_lowerWith_step {n : ℕ} [NeZero n] {S : WordSignatureScheme} {sender : Fin n}
    {t : ℕ} {p : PPTParam n} {dq : DSNetQ n} {s : SyncSigSimState n × DSWordSimState n}
    {y : DSSigR n × (SyncSigSimState n × DSWordSimState n)}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) p.replyBound
      (((dsWordSimOfEUFCMA S n sender t p.secParam p.corrupted).handle (.inr (.inl dq))).run s))) :
    ∃ z ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) p.replyBound
        (((dsWordSim n sender t p.secParam p.corrupted).handle (.inr (.inl dq))).run s.2)),
      y = (outerReply z.1, (s.1, z.2)) := by
  have hy' : y ∈ OracleComp.support ((fun z => (outerReply z.1, (s.1, z.2))) <$>
      ProbOracleComp.lowerWith (idealIface n) p.replyBound
        (((dsWordSim n sender t p.secParam p.corrupted).handle (.inr (.inl dq))).run s.2)) :=
    (ProbOracleComp.lowerWith_map _ _ _ _) ▸
      (handle_step_eq S sender t p.secParam p.corrupted dq s ▸ hy)
  obtain ⟨z, hz, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
  exact ⟨z, hz, heq.symm⟩

private theorem mem_lowerWith_sub {n : ℕ} [NeZero n] {S : WordSignatureScheme} {sender : Fin n}
    {t : ℕ} {p : PPTParam n} {sq : SyncSigRealQ n} {s : SyncSigSimState n × DSWordSimState n}
    {y : DSSigR n × (SyncSigSimState n × DSWordSimState n)}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) p.replyBound
      (((dsWordSimOfEUFCMA S n sender t p.secParam p.corrupted).handle (.inr (.inr sq))).run s))) :
    SubStepPost S sender t p.corrupted sq s.1 s.2 y.2.1 y.2.2 := by
  have hy' : y ∈ OracleComp.support ((fun x => (.inr (.inr x.1.1), (x.1.2, x.2))) <$>
      ProbOracleComp.lowerWith (idealIface n) p.replyBound
        ((dsSubMachine n sender t p.secParam p.corrupted).runFrom
          (((syncSigSim S n sender (t + 1) p.secParam p.corrupted).handle sq).run s.1) s.2)) :=
    (ProbOracleComp.lowerWith_map _ _ _ _) ▸
      (handle_sub_eq S sender t p.secParam p.corrupted sq s ▸ hy)
  obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
  exact (sub_fits_cert S sender t p sq s.1 s.2).2 x hx

private theorem jointEnc_preserve {m t : ℕ} {S : WordSignatureScheme} {B : SigBounds}
    (hsign : SignBounded S B) (sender : Fin (m + 1)) (p : PPTParam (m + 1)) (q : DSSigQ (m + 1))
    (s : SyncSigSimState (m + 1) × DSWordSimState (m + 1))
    (y : DSSigR (m + 1) × (SyncSigSimState (m + 1) × DSWordSimState (m + 1)))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface (m + 1)) p.replyBound
      (((dsWordSimOfEUFCMA S (m + 1) sender t p.secParam p.corrupted).handle q).run s))) :
    (jointEnc sender t B p.secParam p.corrupted y.2).length ≤
      (jointEnc sender t B p.secParam p.corrupted s).length +
        jointFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) *
          jointDelta (m + 1) t B p.secParam p.replyBound
            ((dsSigRoutedNetPort (m + 1)).query q).length := by
  refine jointEnc_le_of_step sender t B p.secParam p.corrupted ?_
  rcases q with pq | ⟨⟨i⟩⟩ | sq
  · rw [handle_inl_eq] at hy
    exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ .inl ⟨le_rfl, Nat.le_add_right _ _⟩
  · obtain ⟨z, hz, rfl⟩ := mem_lowerWith_step hy
    have hbe := jBase_eq sender t B p.secParam p.corrupted s.1 s.2
    have hd := (dsCert_step sender t p (.inr (.inl (.stepParty i))) s.2 z hz).2
    have hr0 := (r0Len_stepParty_le sender i t p s.2 z hz).2
    rw [show ((dsRoutedNetPort (m + 1)).query (.inr (.inl (.stepParty i)))).length =
      ((dsSigRoutedNetPort (m + 1)).query (.inr (.inl (.stepParty i)))).length from rfl] at hd
    let rb := 4 * p.replyBound + 4 * (m + 1) + 20
    have hr0p : r0Pot sender t B p.secParam p.corrupted s.1.net.currentRound z.2 ≤
        r0Pot sender t B p.secParam p.corrupted s.1.net.currentRound s.2 +
          rb * msgWeight (m + 1) B p.secParam rb := by
      dsimp only [r0Pot]
      split_ifs
      · rcases le_max_iff.mp hr0 with h | h
        · exact (Nat.mul_le_mul h (msgWeight_mono _ B _ h)).trans (Nat.le_add_right _ _)
        · exact (Nat.mul_le_mul h (msgWeight_mono _ B _ h)).trans (Nat.le_add_left _ _)
      · exact Nat.zero_le _
    refine .inl ⟨le_rfl, ?_⟩
    rw [jBase_eq]
    dsimp only [jointDelta, rb] at hr0p ⊢
    rw [Nat.mul_assoc 4]
    omega
  · exact jBase_sub_le hsign sender p sq s.1 y.2.1 s.2 y.2.2 (mem_lowerWith_sub hy)

private theorem runWith_map_map {Op α β γ σ : Type}
    (o : Op × List Bool → StateT σ PMF (List Bool)) (f : α → β) (g : β → γ)
    (p : FunctionOracleComp Op α) (sO : σ) :
    ProbOracleComp.runWith o (g <$> (f <$> p)) sO =
      PMF.map (Prod.map (g ∘ f) id) (ProbOracleComp.runWith o p sO) :=
  (congrArg (fun u => ProbOracleComp.runWith o u sO) (Functor.map_map f g p)).trans
    (ProbOracleComp.runWith_map o (g ∘ f) p sO)

private abbrev rawOutOf {m : ℕ} (sender : Fin (m + 1)) (t : ℕ) (p : PPTParam (m + 1))
    (y : DSSigR (m + 1) × (SyncSigSimState (m + 1) × DSWordSimState (m + 1))) :
    List Bool × SyncSigSimState (m + 1) × List Bool :=
  ((dsSigRoutedNetPort (m + 1)).reply y.1, y.2.1,
    (dsCod sender t p.secParam p.corrupted).enc y.2.2)

private abbrev dsCodNorm {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ) (p : PPTParam n)
    (w : List Bool) : List Bool :=
  (dsCod sender t p.secParam p.corrupted).enc ((dsCod sender t p.secParam p.corrupted).decode w)

private theorem oppt_raw_sub {m t : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1)) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encJointCtx m) (syncSigRealNetPort (m + 1)).query)
      (encProd encBits (encProd (encSyncSigSimRaw m) encBits)) fun x =>
        rawOutOf sender t x.1.param <$>
          ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound
            (((dsWordSimOfEUFCMA S (m + 1) sender t x.1.param.secParam x.1.param.corrupted).handle
              (.inr (.inr x.2))).run
              (x.1.sA, (dsCod sender t x.1.param.secParam x.1.param.corrupted).decode x.1.wD)) := by
  let eIn := encProd (encJointCtx m) (syncSigRealNetPort (m + 1)).query
  let subCod : StateCodec (dsSubMachine (m + 1) sender t) := fun κ C => dsCod sender t κ C
  let lim (x : JointCtx m × SyncSigRealQ (m + 1)) :=
    (dsCodNorm sender t x.1.param x.1.wD).length + (m + 1 + 8) * (m + 1 + 6) + 4
  have hinit : ComputableInPolyTime (fun x => dsCodNorm sender t x.1.param x.1.wD) eIn encBits :=
    (dsCert (m + 1) sender t).normalize.comp (encIn := eIn)
      (g := fun x => (x.1.param, x.1.wD)) (by realize_ppt)
  have _ := ComputableInPolyTime.length_bits.comp hinit
  have hprep : ComputableInPolyTime (fun x : JointCtx m × SyncSigRealQ (m + 1) =>
      ((⟨x.1.param.secParam, lim x, x.1.param.corrupted⟩, x.1.sA), x.2))
      eIn (encProd (encSyncSigSimCtx m) (syncSigRealNetPort (m + 1)).query) := by
    realize_ppt [encSyncSigSimCtx, lim]
  have hhand : IsOraclePPTOn (Operation := Unit)
      (encHandlerCall eIn (encFinite Unit) encBits) (encProd encBits encBits)
      (fun z => wordHandle (dsSubMachine (m + 1) sender t) (idealIface (m + 1)) (subIface (m + 1))
        subCod z.1.1.param z.2.1 z.2.2) :=
    ((cpt_dsCertSubWord sender t).comp (encIn := encHandlerCall eIn (encFinite Unit) encBits)
      (g := fun z => (z.1.1.param, z.2.1.2, z.2.2)) (by
        realize_ppt [encHandlerCall])).isOraclePPTOn.of_eq fun _ => by
      simp only [Function.comp_apply, wordHandle, dsSubMachine, StateT.run, dsCertSubWord, subIface,
        WordInterface.net, subCod, ProbOracleComp.lowerWith_pure, map_pure]
      rfl
  have hqP := (syncSigIdealNetPort (m + 1)).polyBounded_decodeQuery eIn
  have hsim := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (isOraclePPTOn_syncSigSim_handle S sender (t + 1)) (External := Unit)
    (operationEncoding := encFinite Unit) (stateEncoding := encBits)
    (handler := fun x => wordHandle (dsSubMachine (m + 1) sender t) (idealIface (m + 1))
      (subIface (m + 1)) subCod x.1.param) hprep hhand hinit
    (fun x w => w ∈ Set.range (dsCod sender t x.1.param.secParam x.1.param.corrupted).enc)
    (fun _ => ⟨_, rfl⟩)
    (growth := fun _ w => dsGrowthConst (m + 1) t * (((syncSigIdealNetPort (m + 1)).query
      ((syncSigIdealNetPort (m + 1)).queryDecoder.decode w)).length + 3))
    (by growth_poly [hqP]) fun x _ _ ⟨sD, hsD⟩ _ hres => by
      subst hsD
      simp only [wordHandle, dsSubMachine, StateT.run, subCod, WordCodec.decode_enc,
        ProbOracleComp.lowerWith_pure, map_pure, subIface, WordInterface.net] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact ⟨⟨_, rfl⟩, (dsCert_sub_le sender t x.1.param.secParam x.1.param.corrupted _ sD).2⟩
  have hfin : ComputableInPolyTime
      (fun z : (SyncSigRealR (m + 1) × SyncSigSimState (m + 1)) × List Bool =>
        (true :: true :: (syncSigRealNetPort (m + 1)).reply z.1.1, z.1.2, z.2))
      (encProd (encProd (syncSigRealNetPort (m + 1)).reply (encSyncSigSimRaw m)) encBits)
      (encProd encBits (encProd (encSyncSigSimRaw m) encBits)) := by
    have _ := (ComputableInPolyTime.fst (syncSigRealNetPort (m + 1)).reply
      (encSyncSigSimRaw m)).encoding_comp
    realize_ppt
  refine (hsim.map hfin).congr fun x σ o sO => ?_
  set sD := (dsCod sender t x.1.param.secParam x.1.param.corrupted).decode x.1.wD
  have heq := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    (dsSubMachine (m + 1) sender t) (idealIface (m + 1)) (subIface (m + 1)) subCod x.1.param
    (lim x) (((syncSigSim S (m + 1) sender (t + 1) x.1.param.secParam
      x.1.param.corrupted).handle x.2).run x.1.sA) o sD sO
    ((sub_fits_cert S sender t x.1.param x.2 x.1.sA sD).1 σ o sO)
  have hs := (congrArg (ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound)
    (handle_sub_eq S sender t x.1.param.secParam x.1.param.corrupted x.2 (x.1.sA, sD))).trans
    (ProbOracleComp.lowerWith_map _ _ _ _)
  exact ((ProbOracleComp.runWith_map o _ _ sO).trans
    ((congrArg (PMF.map _) heq).trans (PMF.map_comp _ _ _))).trans
    ((congrArg (fun p => ProbOracleComp.runWith o (rawOutOf sender t x.1.param <$> p) sO) hs).trans
      (runWith_map_map o _ (rawOutOf sender t x.1.param) _ sO)).symm

private theorem oppt_raw_handle {m t : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1)) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encJointCtx m) (dsSigRoutedNetPort (m + 1)).query)
      (encProd encBits (encProd (encSyncSigSimRaw m) encBits)) fun x =>
        rawOutOf sender t x.1.param <$>
          ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound
            (((dsWordSimOfEUFCMA S (m + 1) sender t x.1.param.secParam x.1.param.corrupted).handle
              x.2).run (x.1.sA,
                (dsCod sender t x.1.param.secParam x.1.param.corrupted).decode x.1.wD)) := by
  let eRawOut := encProd encBits (encProd (encSyncSigSimRaw m) encBits)
  refine IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ (oppt_raw_sub S sender))
  · let eL := encProd (encJointCtx m) (broadcastPartyPort (m + 1) .bits).query
    have _ : ComputableInPolyTime (fun x => dsCodNorm sender t x.1.param x.1.wD) eL encBits :=
      (dsCert (m + 1) sender t).normalize.comp (encIn := eL)
        (g := fun x => (x.1.param, x.1.wD)) (by realize_ppt)
    exact (show ComputableInPolyTime (fun x => ((dsSigRoutedNetPort (m + 1)).reply (.inl none),
        x.1.sA, dsCodNorm sender t x.1.param x.1.wD)) eL eRawOut by
          realize_ppt).isOraclePPTOn.of_eq fun x => by
      have hi := handle_inl_eq S sender t x.1.param.secParam x.1.param.corrupted x.2
        (x.1.sA, (dsCod sender t x.1.param.secParam x.1.param.corrupted).decode x.1.wD)
      exact ((congrArg (fun p => rawOutOf sender t x.1.param <$>
        ProbOracleComp.lowerWith (idealIface (m + 1)) x.1.param.replyBound p) hi).trans
          ((congrArg (rawOutOf sender t x.1.param <$> ·)
            (ProbOracleComp.lowerWith_pure _ _ _)).trans (map_pure _ _))).symm
  · have _ := (ComputableInPolyTime.snd (encJointCtx m) (dsNetPort (m + 1)).query).encoding_comp
    have hcall := (dsCert (m + 1) sender t).handle.preprocess
      (input := encProd (encJointCtx m) (dsNetPort (m + 1)).query)
      (prepare := fun x =>
        (x.1.param, ((), true :: false :: (dsNetPort (m + 1)).query x.2), x.1.wD))
      (by realize_ppt [encHandlerCall])
    refine (hcall.map_with (f := fun x r =>
        ((dsSigRoutedNetPort (m + 1)).reply (.inr (.inl .ack)), x.1.sA, r.2))
      (by realize_ppt)).congr fun ⟨ctx, ⟨i⟩⟩ _ o sO => ?_
    have hw := wordHandle_dsCert_enc sender t ctx.param (.inr (.inl (.stepParty i))) ctx.wD
    have hs := (congrArg (ProbOracleComp.lowerWith (idealIface (m + 1)) ctx.param.replyBound)
      (handle_step_eq S sender t ctx.param.secParam ctx.param.corrupted (.stepParty i)
        (ctx.sA, (dsCod sender t ctx.param.secParam ctx.param.corrupted).decode ctx.wD))).trans
      (ProbOracleComp.lowerWith_map _ _ _ _)
    refine ((congrArg (fun p => ProbOracleComp.runWith o (_ <$> p) sO) hw).trans
      (runWith_map_map o _ _ _ sO)).trans
      ((PMF.map_congr_on_support _ _ _ fun u hu => ?_).trans
        ((congrArg (fun p => ProbOracleComp.runWith o (rawOutOf sender t ctx.param <$> p) sO)
          hs).trans (runWith_map_map o _ (rawOutOf sender t ctx.param) _ sO)).symm)
    have hack := (r0Len_stepParty_le sender i t ctx.param _ u.1
      (ProbOracleComp.mem_support_of_mem o hu)).1
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change _ = (dsSigRoutedNetPort (m + 1)).reply (outerReply u.1.1)
    rw [hack]
    rfl

private theorem oppt_joint_handle {m t : ℕ} (S : WordSignatureScheme) (sender : Fin (m + 1))
    (B : SigBounds) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam (m + 1))
        (encFinite (WordInterface.net (dsSigRoutedNetPort (m + 1))).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dsWordSimOfEUFCMA S (m + 1) sender t) (idealIface (m + 1))
        (WordInterface.net (dsSigRoutedNetPort (m + 1))) (jointCodec S sender t B)
        x.1 x.2.1 x.2.2) := by
  let eRawOut := encProd encBits (encProd (encSyncSigSimRaw m) encBits)
  let eCall := encProd (encPPTParam (m + 1)) (encProd (encProd (encFinite Unit) encBits) encBits)
  have hunp := (cpt_jointUnpack sender t B).comp (encIn := eCall)
    ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _).snd')
  have _ := (dsSigRoutedNetPort (m + 1)).queryDecoder.computableInPolyTime.comp (encIn := eCall)
    (ComputableInPolyTime.snd _ _).fst'.snd'
  have hrun := (oppt_raw_handle (t := t) S sender).preprocess (input := eCall) (prepare := fun x =>
      let u := jointUnpack sender t B x.1.secParam x.1.corrupted x.2.2
      (⟨x.1, u.sA, u.wD⟩, (dsSigRoutedNetPort (m + 1)).queryDecoder.decode x.2.1.2))
    (by realize_ppt [eCall])
  have hpack := (cpt_jointPack sender t B).comp (encIn := encProd eCall eRawOut)
    (g := fun z => (z.1.1, ⟨z.2.2.1, z.2.2.2,
      (jointUnpack sender t B z.1.1.secParam z.1.1.corrupted z.1.2.2).r⟩)) (by
      have _ := hunp.comp (ComputableInPolyTime.fst eCall eRawOut)
      realize_ppt [eCall])
  refine (hrun.map_with (f := fun x res => (res.1, jointPack sender t B x.1.secParam x.1.corrupted
      ⟨res.2.1, res.2.2, (jointUnpack sender t B x.1.secParam x.1.corrupted x.2.2).r⟩))
    ((ComputableInPolyTime.snd eCall eRawOut).fst'.prod hpack)).congr
    fun ⟨p, ⟨(), reqW⟩, sw⟩ _ o sO => ?_
  have hr := (jointUnpack_spec sender t B p.secParam p.corrupted sw).2
  set s := jointDec sender t B p.secParam p.corrupted sw
  set q := (dsSigRoutedNetPort (m + 1)).queryDecoder.decode reqW
  let prog : FunctionOracleComp Unit
      (DSSigR (m + 1) × (SyncSigSimState (m + 1) × DSWordSimState (m + 1))) :=
    ProbOracleComp.lowerWith (idealIface (m + 1)) p.replyBound
      (((dsWordSimOfEUFCMA S (m + 1) sender t p.secParam p.corrupted).handle q).run s)
  refine (runWith_map_map o _ _ prog sO).trans
    ((PMF.map_congr_on_support _ _ _ fun ⟨⟨yr, sA', sD'⟩, _⟩ hy => ?_).trans
      (ProbOracleComp.runWith_map o _ prog sO).symm)
  have hm : (yr, (sA', sD')) ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface (m + 1))
      p.replyBound
      (((dsWordSimOfEUFCMA S (m + 1) sender t p.secParam p.corrupted).handle q).run s)) :=
    ProbOracleComp.mem_support_of_mem o hy
  have hk : sA'.keys = s.1.keys := by
    rcases q with pq | dq | sq
    · rw [handle_inl_eq] at hm
      exact congrArg (fun z : DSSigR (m + 1) × (SyncSigSimState (m + 1) × DSWordSimState (m + 1)) =>
        z.2.1.keys) (WordInterface.eq_of_mem_lowerWith_pure hm)
    · obtain ⟨_, -, heq⟩ := mem_lowerWith_step hm
      cases heq
      rfl
    · cases mem_lowerWith_sub hm <;> rfl
  dsimp only [Prod.map, Function.comp_apply, id_eq, rawOutOf, WordInterface.net]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  exact jointPack_eq_codec_enc S sender t B p.secParam p.corrupted
    ⟨sA', (dsCod sender t p.secParam p.corrupted).enc sD',
      (jointUnpack sender t B p.secParam p.corrupted sw).r⟩
    (sA', sD') rfl rfl (hr.trans (congrArg (offKeyPow (m + 1) B p.secParam) hk.symm))

/-- For every stateless `WordSignatureScheme` `S`, fixed `n ≥ 1`, `sender : Fin n`, and `t : ℕ`, the
composed straight-line simulator `dsWordSimOfEUFCMA S n sender t` is uniform strict PPT over
`(broadcastRoutedNetPort n, dsSigRoutedNetPort n)` (no `S.EUFCMA` required; `#1212`). The private
state-codec padding constant is exponential in `n * (t + 1)` (on top of `dsGrowthConst n t`), and
uses an off-support `2 ^ L` key-guard token that is `0` on every state reachable from `init`. -/
theorem dsWordSimOfEUFCMA_isPPT (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (t : ℕ) :
    (dsWordSimOfEUFCMA S n sender t).IsPPT (broadcastRoutedNetPort n) (dsSigRoutedNetPort n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    obtain ⟨cK, dK, hkeys⟩ := (isPPTOn_sampleHonestKeys S (m + 1)).length_le
    obtain ⟨cS, dS, hsign⟩ := S.sign_ppt.length_le
    let B : SigBounds := ⟨cK, dK, cS, dS⟩
    let port := dsSigRoutedNetPort (m + 1)
    have _ := computable_syncSig_corrupt_sorted (m + 1)
    have hinitA : IsPPTOn (encPPTParam (m + 1)) (encSyncSigSimRaw m) fun p =>
        (fun keys => ({ keys := keys, net := { corrupt := p.corrupted } } :
          SyncSigSimState (m + 1))) <$> sampleHonestKeys S (m + 1) p.secParam p.corrupted :=
      ((isPPTOn_sampleHonestKeys S (m + 1)).preprocess
        (prepare := fun p : PPTParam (m + 1) => (p.secParam, p.corrupted))
        (by realize_ppt)).map_with (by realize_ppt)
    have hinitP := (((dsCert (m + 1) sender t).init.prod_indep hinitA).map_pair
      (right := encProd (encPPTParam (m + 1)) (encJointParts m))
      (second := fun x => (x.1, ⟨x.2.2, x.2.1, 0⟩)) (by realize_ppt)).map
        (cpt_jointPack sender t B)
    have hqP := port.polyBounded_decodeQuery (encPPTParam (m + 1))
    have hfP := (ComputableInPolyTime.fst (encPPTParam (m + 1)) encBits).polyBounded_length
    have hκP := hfP.mono (u := fun pair : PPTParam (m + 1) × List Bool => pair.1.secParam)
      fun _ => by enc_len [encPPTParam_apply, encPPTParamFields]
    have hbP := hfP.mono (u := fun pair : PPTParam (m + 1) × List Bool => pair.1.replyBound)
      fun _ => by enc_len [encPPTParam_apply, encPPTParamFields]
    refine ⟨{
      codec := jointCodec S sender t B
      init := hinitP.congr fun p => ?_
      handle := oppt_joint_handle S sender B
      normalize := ((cpt_jointPack sender t B).comp
        ((ComputableInPolyTime.fst _ _).prod (cpt_jointUnpack sender t B))).of_enc_eq
        fun ⟨p, sw⟩ => ?_
      growth := fun p w => jointFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) *
        jointDelta (m + 1) t B p.secParam p.replyBound
          (port.query (port.queryDecoder.decode w)).length
      growth_poly := by
        dsimp only [jointDelta, msgWeight, keyCap]
        growth_poly [hqP, hκP, hbP]
      preserve := fun p _ s _ hres => ?_ }⟩
    · simp only [dsWordSimOfEUFCMA, compSim, Machine.comp, hybridSim, hybridSimMachine, syncSigSim,
        dsWordSim, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun keys hk => congrArg PMF.pure ?_
      have hcor := length_encFinite_lt p.corrupted
      have hkl : (encSyncSigKeys (m + 1) keys).length ≤ keyCap (m + 1) B p.secParam :=
        ((hkeys (p.secParam, p.corrupted) keys hk).trans
          (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (by enc_len) dK))).trans
          (Nat.le_add_right _ _)
      apply jointPack_eq_codec_enc S sender t B p.secParam p.corrupted
      · rfl
      · rfl
      · exact (ite_eq_left hkl).symm
    · obtain ⟨hw, hr⟩ := jointUnpack_spec sender t B p.secParam p.corrupted sw
      simp only [Function.comp_apply, encBits_apply]
      exact (jointPack_eq_codec_enc S sender t B p.secParam p.corrupted
        (jointUnpack sender t B p.secParam p.corrupted sw)
        (jointDec sender t B p.secParam p.corrupted sw) rfl hw hr).symm
    · rw [wordHandle, WordCodec.decode_enc] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact jointEnc_preserve hsign sender p _ s y hy

end

/-- Composing `dsWordSimOfEUFCMA S n sender t` with any `SteadyAdversaryAdmissible` adversary `A`
yields a uniform strict-PPT ideal-world adversary over `(broadcastRoutedNetPort n, control)`
(no `S.EUFCMA` required; `#1212`, `#5293`). -/
theorem isPPT_compSim_dsWordSimOfEUFCMA (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (t : ℕ) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (dsSigRoutedNetPort n) control A) :
    (compSim (dsWordSimOfEUFCMA S n sender t) A).IsPPT (broadcastRoutedNetPort n) control :=
  hA.isPPT_compSim (dsWordSimOfEUFCMA_isPPT S n sender t)

end Cslib.Crypto.Protocols.UC.DolevStrong

end
