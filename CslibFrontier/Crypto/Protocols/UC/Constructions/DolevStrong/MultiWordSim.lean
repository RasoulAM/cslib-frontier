/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.WordRealize
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Multi-Session, Multi-Sender Word-State Dolev–Strong Simulator

Intermediate step toward `#1212` (adapting the single-session word-state simulator `dsWordSim` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/WordRealize.lean`, originally from
[DolevStrong1983], §4, Theorem 3, pp. 662–663): defines the computable straight-line simulator
`multiDSWordSim n t cap msgCap` over `MultiDSWordSimState n` for the multi-session, multi-sender,
bounded-payload protocol `multiDSWordProtocol n t cap msgCap` targeting
`fMultiBCWord n cap msgCap`, and proves exact `0`-error UC simulation for both arbitrary thresholds
`t` (`C.card ≤ t ∨ C = Finset.univ`) and the unconditional dishonest-majority `t = n - 1`
specialization across all static corruption sets `C : Finset (Fin n)`.

## Simulator design and payload-cap clamping

`MultiDSWordSimState n` is a computable association list `List (MultiBCSid n × DSWordSimState n)`
read via `List.lookup` and updated in place via `Cslib.ForMathlib.List.upsertAssoc`, mirroring
`MultiDSWordState n`. On a routed network query `.inr nq` passing `multiDSNetQFits`,
`multiDSWordSim` factors out `(k, iq) := multiDSFullNetQEquiv n nq` and runs
`dsWordSim n k.sender t` on session `k` through `ProbOracleComp.simulate (multiDSLiftSimQuery k
(msgCap κ))`. Rejected queries return `.inr (multiDSNetReject nq)` (and routed party queries `.inl
_` return `.inl none`) with no oracle call and no state mutation.

Because `dsWordSim` issues only `.inr` backdoor queries and inspects only the `submitted` component
of `BroadcastBackR.status`, `multiDSLiftSimQuery` drops `.inl _` to `pure (.inl none)`, answers
backdoor queries failing `bcBackQFits msgCap` locally with `pure (.inr .ack)`, and projects replies
through `multiDSClampReply msgCap` (retaining `status (some m)` as `status (some m) none ∅` only
when `m.length ≤ msgCap`, and returning `.inr .ack` otherwise). Against `fMultiBCWord n cap msgCap`,
every reachable `submitted` and decided payload fits in `msgCap κ` bits, so neither guard changes
execution; against an arbitrary oracle, both guards bound outgoing request cost and per-step state
growth independently of stored state and `PPTParam.replyBound` (used by
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordRealize.lean`).

## Pointwise per-session simulation proof

Rather than duplicating the single-session invariant of
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/Realize.lean`, the coupling maintains
for every key `k : MultiBCSid n`: (1) a single-session query prefix deterministically reaching
both the real session state in `corruptRouter C (dsWordProtocol n k.sender t κ C)` and the ideal
session pair in `execMachine (fbc n k.sender (List Bool)).toProtocol (dsWordSim n k.sender t) κ C`,
(2) `DSWordPayloadsBounded (msgCap κ)` on `DSWordSimState.equivWordState n` of the simulated
session, and (3) the `msgCap κ` bound on `submitted` in `fMultiBCWord`'s session `k`. Each
activation touches at most one key `k`; reply equality on `k` follows directly from
`eval_exec_dsWordProtocol_eq_ideal` applied to an environment that replays the prefix and tests the
next reply.

## Scope and model boundary

All results live in this library's static-corruption, pull-based, monolithic-state, fixed-`(n, t)`
word-port UC model. `multiDSWordProtocol n t cap msgCap` is program-level execution-equal to
`compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol`
(`exec_multiDSWordProtocol_eq_compose`), where `fMultiSyncSigWord` is a local (simulator-emulated,
not `GlobalSetup`) ideal synchronous-signature hybrid; realizing `fMultiSyncSigWord` from
cryptographic signatures/PKI is outside this module (`#1212`). `multiDSWordSim` takes no honest
secret inputs or private randomness (it learns an honest sender's broadcast value solely via
`fMultiBCWord`'s `.poll` backdoor). The simulation equalities here hold for every (possibly
unbounded) adversary `A`, environment `Z`, `κ`, and `z : List Bool`, with zero computational
hardness assumptions; strict-PPT certification, the `SteadyAdversaryAdmissible` gate (`#5293`), and
uncapped-target (`#10521`) emulation live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordRealize.lean`. The
unconditional `t = n - 1` theorems cover all static corruption sets `C : Finset (Fin n)` in `n`
rounds via `card_le_pred_or_eq_univ`. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.MultiDSWordSimState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSSimInitSession`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSSimGetSession`: computable association-list
  simulator state, fresh per-session state, and defaulting lookup.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSClampReply`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSLiftSimQuery`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSim`: bounded-payload reply projection,
  per-session backdoor query adapter, and computable straight-line multi-session simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSim_polyBounded`: every activation of
  `multiDSWordSim` makes at most `2` calls (and `0` private coin samples).
* `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_multiDSWordProtocol_eq_ideal`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_multiDSWordProtocol_eq_ideal_adv`: exact
  `0`-error dummy- and general-adversary UC simulation for `C.card ≤ t ∨ C = Finset.univ`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_multiDSWordProtocol_eq_ideal_all`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_multiDSWordProtocol_eq_ideal_adv_all`:
  unconditional dishonest-majority (`t = n - 1`, `n` rounds) exact `0`-error UC simulation across
  all static corruption sets.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)

/-! ### Computable multi-session word-state simulator -/

/-- Computable association-list state of `multiDSWordSim`, storing one `DSWordSimState n` per
touched `MultiBCSid n` key. -/
abbrev MultiDSWordSimState (n : ℕ) : Type := List (MultiBCSid n × DSWordSimState n)

/-- Fresh single-session `DSWordSimState n` under static corruption set `C`. -/
@[expose] def multiDSSimInitSession {n : ℕ} (C : Finset (Fin n)) : DSWordSimState n :=
  (DSWordSimState.equivWordState n).symm (multiDSInitSession C)

/-- Look up session `k` in `MultiDSWordSimState n`, defaulting to `multiDSSimInitSession C`. -/
@[expose] def multiDSSimGetSession {n : ℕ} (C : Finset (Fin n)) (tbl : MultiDSWordSimState n)
    (k : MultiBCSid n) : DSWordSimState n :=
  (tbl.lookup k).getD (multiDSSimInitSession C)

/-- Bounded-payload projection of a routed `fMultiBCWord` reply for `dsWordSim`: retains
`BroadcastBackR.status (some m)` (with the unused `outcome` and `delivered` fields cleared to
`none` and `∅`) only when `m.length ≤ msgCap`, and maps every other reply to `.inr .ack`. -/
@[expose] def multiDSClampReply {n : ℕ} (msgCap : ℕ) :
    RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)) →
      RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))
  | .inr (.status (some m) _ _) =>
    if m.length ≤ msgCap then .inr (.status (some m) none ∅) else .inr .ack
  | _ => .inr .ack

/-- Route a single-session `dsWordSim` oracle query for session `k` onto `fMultiBCWord`'s routed
network port at payload cap `msgCap`. Only `.inr` backdoor queries satisfying `bcBackQFits msgCap`
are forwarded (with replies projected by `multiDSClampReply msgCap`); oversized backdoor queries
and unused `.inl` party queries return canonical rejections locally without calling the oracle. -/
@[expose] def multiDSLiftSimQuery {n : ℕ} (k : MultiBCSid n) (msgCap : ℕ) :
    RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool)) →
      ProbOracleComp
        (netSpec (RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
          (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))))
        (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)))
  | .inl _ => pure (.inl none)
  | .inr bq =>
    if bcBackQFits msgCap bq = true then
      multiDSClampReply msgCap <$> queryNet (.inr (k, bq))
    else pure (.inr .ack)

/-- Computable straight-line dummy-adversary simulator for `multiDSWordProtocol n t cap msgCap`
against `fMultiBCWord n cap msgCap`, multiplexing `dsWordSim n k.sender t` across `MultiBCSid n`
keys via `multiDSLiftSimQuery`. Takes no honest secret inputs or private randomness. -/
@[expose] def multiDSWordSim (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    Adversary n
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))
      (RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))) := fun κ C =>
  { State := MultiDSWordSimState n
    init := pure []
    handle
      | .inl _ => fun tbl => pure (.inl none, tbl)
      | .inr nq => fun tbl =>
        if multiDSNetQFits C (cap κ) (msgCap κ) nq = true then
          let (k, iq) := multiDSFullNetQEquiv n nq
          (fun res => (res.1, upsertAssoc k res.2 tbl)) <$>
            ProbOracleComp.simulate (multiDSLiftSimQuery k (msgCap κ))
              (((dsWordSim n k.sender t κ C).handle (.inr iq)).run
                (multiDSSimGetSession C tbl k))
        else pure (.inr (multiDSNetReject nq), tbl) }

/-- Every activation of `multiDSWordSim` makes at most `2` calls (counting external queries to
`fMultiBCWord`'s routed network port and private samples combined). -/
theorem multiDSWordSim_polyBounded (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    (multiDSWordSim n t cap msgCap).PolyBounded 2 := fun κ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨.pure _ 2, fun q tbl => ?_⟩
  rcases q with _ | nq
  · exact .pure _ 2
  · dsimp only [multiDSWordSim, StateT.run]
    split_ifs
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      have hsub := (dsWordSim_polyBounded n (multiDSFullNetQEquiv n nq).1.sender t κ C).2
        (.inr (multiDSFullNetQEquiv n nq).2)
        (multiDSSimGetSession C tbl (multiDSFullNetQEquiv n nq).1)
      rw [Polynomial.eval_ofNat] at hsub
      refine ProbOracleComp.isQueryBounded_simulate_withSamples (fun sq => ?_) hsub
      rcases sq with _ | bq
      · exact .pure _ 1
      · dsimp only [multiDSLiftSimQuery]
        split_ifs
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (cost := fun _ => 1)
              (Sum.inr (Sum.inr ((multiDSFullNetQEquiv n nq).1, bq) :
                RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))))
        · exact .pure _ 1
    · exact .pure _ 2

/-! ### Pointwise per-session coupling and exact `0`-error simulation -/

private abbrev DSExecQ (n : ℕ) : Type :=
  (Fin n × BroadcastInput (List Bool)) ⊕
    RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool))

private abbrev DSSimR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))

private abbrev SingleBCSpec (n : ℕ) :=
  netSpec (RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool)))
    (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)))

private structure MultiBCMetaEq {n : ℕ} (c mc : ℕ) (C : Finset (Fin n))
    (stF : MultiBCState n) : Prop where
  cap : stF.cap = c
  msgCap : stF.msgCap = mc
  corrupt : stF.corrupt = C

private theorem MultiBCMetaEq.onBackdoor {n c mc : ℕ} {C : Finset (Fin n)} {stF : MultiBCState n}
    (h : MultiBCMetaEq c mc C stF) (q : MultiBCBackQ n) :
    MultiBCMetaEq c mc C (stF.onBackdoor q).2 := by
  rcases q with ⟨k, bq⟩
  dsimp only [MultiBCState.onBackdoor]
  split_ifs <;> exact ⟨h.cap, h.msgCap, h.corrupt⟩

private theorem getSession_onBackdoor_same {n c mc : ℕ} {C : Finset (Fin n)}
    {stF : MultiBCState n} (hm : MultiBCMetaEq c mc C stF) {k : MultiBCSid n}
    {bq : BroadcastBackQ n (List Bool)} (hk : k.sid < c) (hfit : bcBackQFits mc bq = true) :
    (stF.onBackdoor (k, bq)).2.getSession k = ((stF.getSession k).onBackdoor bq).2 := by
  rw [MultiBCState.getSession_onBackdoor, hm.cap, hm.msgCap, ite_eq_left ⟨hk, hfit, rfl⟩]

private theorem subBounded_onBackdoor {n c mc : ℕ} {C : Finset (Fin n)} {stF : MultiBCState n}
    (hm : MultiBCMetaEq c mc C stF) {k : MultiBCSid n} {bq : BroadcastBackQ n (List Bool)}
    (hk : k.sid < c) (hfit : bcBackQFits mc bq = true)
    (hsub : ∀ m ∈ (stF.getSession k).submitted, m.length ≤ mc) :
    ∀ m ∈ ((stF.onBackdoor (k, bq)).2.getSession k).submitted, m.length ≤ mc := by
  rwa [getSession_onBackdoor_same hm hk hfit, BroadcastState.onBackdoor_submitted_eq]

private theorem subBounded_onInput {n mc : ℕ} (sender i : Fin n)
    {st : BroadcastState n (List Bool)} {x : BroadcastInput (List Bool)}
    (hfit : bcInputFits mc x = true) (hsub : ∀ m ∈ st.submitted, m.length ≤ mc) :
    ∀ m ∈ (st.onInput sender i x).2.submitted, m.length ≤ mc := by
  cases x <;> dsimp only [BroadcastState.onInput] <;> split_ifs
  · exact fun _ hm' => Option.some.inj hm' ▸ of_decide_eq_true hfit
  all_goals exact hsub

private structure SessionCoupled {n : ℕ} (sender : Fin n) (t κ mc : ℕ) (C : Finset (Fin n))
    (stR : DSWordState n) (stSim : DSWordSimState n)
    (stBC : BroadcastState n (List Bool)) : Prop where
  trace : ∃ prog : ProbOracleComp (DSExecSpec n (List Bool)) Unit,
    (corruptRouter C (dsWordProtocol n sender t κ C)).runFrom prog (multiDSInitSession C) =
        pure ((), stR) ∧
      (execMachine (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) κ C).runFrom
        prog (multiDSSimInitSession C, MultiBCState.initSession C sender) =
        pure ((), (stSim, stBC))
  simBounded : DSWordPayloadsBounded mc (DSWordSimState.equivWordState n stSim)
  subBounded : ∀ m ∈ stBC.submitted, m.length ≤ mc

private structure MultiDSCoupled {n : ℕ} (t κ c mc : ℕ) (C : Finset (Fin n))
    (tblR : MultiDSWordState n) (tblSim : MultiDSWordSimState n)
    (stF : MultiBCState n) : Prop where
  metaEq : MultiBCMetaEq c mc C stF
  session : ∀ k : MultiBCSid n,
    SessionCoupled k.sender t κ mc C (multiDSGetSession C tblR k)
      (multiDSSimGetSession C tblSim k) (stF.getSession k)

private theorem MultiDSCoupled.init {n : ℕ} (t κ c mc : ℕ) (C : Finset (Fin n)) :
    MultiDSCoupled t κ c mc C [] [] (MultiBCState.init c mc C) :=
  ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨⟨pure (), Machine.runFrom_pure _ _ _, Machine.runFrom_pure _ _ _⟩,
    .init mc C, fun _ h => by
      simp [MultiBCState.getSession, MultiBCState.init, MultiBCState.initSession] at h⟩⟩

private theorem runFrom_dsExec_append {n : ℕ} {β : Type}
    (M : Machine OracleSpec.empty (DSExecSpec n (List Bool)))
    {prog : ProbOracleComp (DSExecSpec n (List Bool)) Unit} {s₀ s s' : M.State}
    {q : DSExecQ n} {r : DSExecSpec n (List Bool) q} (f : DSExecSpec n (List Bool) q → β)
    (hp : M.runFrom prog s₀ = pure ((), s)) (hq : (M.handle q).run s = pure (r, s')) :
    M.runFrom (prog >>= fun _ => ProbOracleComp.query q >>= fun a => pure (f a)) s₀ =
      pure (f r, s') := by
  rw [Machine.runFrom_bind, hp, pure_bind, Machine.runFrom_bind, Machine.runFrom_query, hq,
    pure_bind, Machine.runFrom_pure]

private theorem SessionCoupled.step {n t κ mc : ℕ} {sender : Fin n} {C : Finset (Fin n)}
    (hC : C.card ≤ t ∨ C = Finset.univ)
    {stR stR' : DSWordState n} {stSim stSim' : DSWordSimState n}
    {stBC stBC' : BroadcastState n (List Bool)}
    (hs : SessionCoupled sender t κ mc C stR stSim stBC) (q : DSExecQ n)
    {r₁ r₂ : DSExecSpec n (List Bool) q}
    (hR : ((corruptRouter C (dsWordProtocol n sender t κ C)).handle q).run stR = pure (r₁, stR'))
    (hI : ((execMachine (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) κ C).handle
      q).run (stSim, stBC) = pure (r₂, (stSim', stBC')))
    (hsim' : DSWordPayloadsBounded mc (DSWordSimState.equivWordState n stSim'))
    (hsub' : ∀ m ∈ stBC'.submitted, m.length ≤ mc) :
    r₁ = r₂ ∧ SessionCoupled sender t κ mc C stR' stSim' stBC' := by
  classical
  obtain ⟨prog, hpR, hpI⟩ := hs.trace
  let MR := corruptRouter C (dsWordProtocol n sender t κ C)
  let MI := execMachine (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) κ C
  let sR₀ : MR.State := multiDSInitSession C
  let sR' : MR.State := stR'
  let sI₀ : MI.State := (multiDSSimInitSession C, MultiBCState.initSession C sender)
  let sI' : MI.State := (stSim', stBC')
  let test : ProbOracleComp (DSExecSpec n (List Bool)) Bool :=
    prog >>= fun _ => ProbOracleComp.query q >>= fun r => pure (decide (r = r₁))
  have htR : MR.runFrom test sR₀ = pure (decide (r₁ = r₁), sR') :=
    runFrom_dsExec_append MR (fun r => decide (r = r₁)) hpR hR
  have htI : MI.runFrom test sI₀ = pure (decide (r₂ = r₁), sI') :=
    runFrom_dsExec_append MI (fun r => decide (r = r₁)) hpI hI
  have hiR : MR.init.eval = PMF.pure sR₀ := by
    simp only [MR, sR₀, multiDSInitSession, corruptRouter, dsWordProtocol, compose, Machine.comp,
      hybridWrap, dsHybrid, IdealFunctionality.toProtocol, fSyncSigWord, pure_bind,
      ProbComp.eval_pure]
  have hiI : MI.init.eval = PMF.pure sI₀ := by
    simp only [MI, sI₀, multiDSSimInitSession, multiDSInitSession, DSWordSimState.equivWordState,
      Equiv.coe_fn_symm_mk, MultiBCState.initSession, execMachine, Machine.comp,
      liftAdversary, Machine.liftRight, dsWordSim, corruptRouter, IdealFunctionality.toProtocol,
      fbc, pure_bind, ProbComp.eval_pure]
  have heq := eval_exec_dsWordProtocol_eq_ideal sender t C hC (fun _ _ => test) κ []
  rw [exec_dummyAdversary] at heq
  change (MR.run test).eval = (MI.run test).eval at heq
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hiR, hiI, PMF.pure_bind, PMF.pure_bind, htR, htI,
    Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map,
    decide_eq_true rfl] at heq
  have hr : r₂ = r₁ := by simpa [PMF.pure_apply] using congrFun (congrArg DFunLike.coe heq) true
  exact ⟨hr.symm,
    ⟨prog >>= fun _ => ProbOracleComp.query q >>= fun _ => pure (),
      runFrom_dsExec_append MR (fun _ => ()) hpR hR,
      runFrom_dsExec_append MI (fun _ => ()) hpI hI⟩, hsim', hsub'⟩

private def SimProgMatch {n : ℕ} (κ : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (k : MultiBCSid n) (progM progS : ProbOracleComp (SingleBCSpec n) (DSSimR n × DSWordSimState n))
    (stF : MultiBCState n) : Prop :=
  MultiBCMetaEq (cap κ) (msgCap κ) C stF →
  (∀ m ∈ (stF.getSession k).submitted, m.length ≤ msgCap κ) →
  ∃ (r : DSSimR n) (stSim' : DSWordSimState n) (stF' : MultiBCState n),
    (corruptRouter C ((fMultiBCWord n cap msgCap).toProtocol κ C)).runFrom
        (liftNet (ProbOracleComp.simulate (multiDSLiftSimQuery k (msgCap κ)) progM)) stF =
      pure ((r, stSim'), stF') ∧
    (corruptRouter C ((fbc n k.sender (List Bool)).toProtocol κ C)).runFrom
        (liftNet progS) (stF.getSession k) = pure ((r, stSim'), stF'.getSession k) ∧
    MultiBCMetaEq (cap κ) (msgCap κ) C stF' ∧
    (∀ k' : MultiBCSid n, k' ≠ k → stF'.getSession k' = stF.getSession k') ∧
    DSWordPayloadsBounded (msgCap κ) (DSWordSimState.equivWordState n stSim') ∧
    (∀ m ∈ (stF'.getSession k).submitted, m.length ≤ msgCap κ)

private theorem SimProgMatch.pure {n κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    {k : MultiBCSid n} {stF : MultiBCState n} {r : DSSimR n} {stSim' : DSWordSimState n}
    (hsim : DSWordPayloadsBounded (msgCap κ) (DSWordSimState.equivWordState n stSim')) :
    SimProgMatch κ cap msgCap C k (Pure.pure (r, stSim')) (Pure.pure (r, stSim')) stF :=
  fun hm hsub => ⟨r, stSim', stF, rfl, rfl, hm, fun _ _ => rfl, hsim, hsub⟩

private theorem SimProgMatch.backdoor {n κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    {k : MultiBCSid n} {stF : MultiBCState n} {bq : BroadcastBackQ n (List Bool)}
    {contM contS : RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)) →
      ProbOracleComp (SingleBCSpec n) (DSSimR n × DSWordSimState n)}
    (hk : k.sid < cap κ) (hfit : bcBackQFits (msgCap κ) bq = true)
    (hcont : (∀ m ∈ (stF.getSession k).submitted, m.length ≤ msgCap κ) →
      SimProgMatch κ cap msgCap C k
        (contM (multiDSClampReply (msgCap κ) (.inr ((stF.getSession k).onBackdoor bq).1)))
        (contS (.inr ((stF.getSession k).onBackdoor bq).1)) (stF.onBackdoor (k, bq)).2) :
    SimProgMatch κ cap msgCap C k (queryNet (.inr bq) >>= contM)
      (queryNet (.inr bq) >>= contS) stF := fun hm hsub => by
  obtain ⟨r, stSim', stF', hM, hS, hm', hoth, hsim', hsub'⟩ :=
    hcont hsub (hm.onBackdoor _) (subBounded_onBackdoor hm hk hfit hsub)
  let RM := corruptRouter C ((fMultiBCWord n cap msgCap).toProtocol κ C)
  let RS := corruptRouter C ((fbc n k.sender (List Bool)).toProtocol κ C)
  have hqM : RM.runFrom (liftNet (queryNet (.inr (k, bq)))) stF =
      Pure.pure (.inr ((stF.getSession k).onBackdoor bq).1, (stF.onBackdoor (k, bq)).2) := by
    refine (Machine.runFrom_query RM (.inr (.inr (k, bq))) stF).trans
      (((fMultiBCWord n cap msgCap).corruptRouter_handle_inr_run_pure κ C
        (onIn := MultiBCState.onInput) (onBack := MultiBCState.onBackdoor)
        (fun _ _ _ => rfl) (fun _ _ => rfl) (.inr (k, bq)) stF).trans ?_)
    have hfst : (stF.onBackdoor (k, bq)).1 = ((stF.getSession k).onBackdoor bq).1 := by
      simp only [MultiBCState.onBackdoor, hm.cap, hm.msgCap, hk, hfit, and_self, ↓reduceIte]
    exact congrArg Pure.pure
      ((routedPure_inr C MultiBCState.onInput MultiBCState.onBackdoor (k, bq) stF).trans
        (congrArg (fun r => (Sum.inr r, (stF.onBackdoor (k, bq)).2)) hfst))
  have hqS : RS.runFrom (liftNet (queryNet (.inr bq))) (stF.getSession k) =
      Pure.pure (.inr ((stF.getSession k).onBackdoor bq).1,
        ((stF.getSession k).onBackdoor bq).2) :=
    (Machine.runFrom_query RS (.inr (.inr bq)) (stF.getSession k)).trans
      (((fbc n k.sender (List Bool)).corruptRouter_handle_inr_run_pure κ C
        (onIn := BroadcastState.onInput k.sender) (onBack := BroadcastState.onBackdoor)
        (fun _ _ _ => rfl) (fun _ _ => rfl) (.inr bq) (stF.getSession k)).trans
        (congrArg Pure.pure (routedPure_inr C (BroadcastState.onInput k.sender)
          BroadcastState.onBackdoor bq (stF.getSession k))))
  have hsimEq : ProbOracleComp.simulate (multiDSLiftSimQuery k (msgCap κ))
        (queryNet (.inr bq) >>= contM) =
      queryNet (.inr (k, bq)) >>= fun rep =>
        ProbOracleComp.simulate (multiDSLiftSimQuery k (msgCap κ))
          (contM (multiDSClampReply (msgCap κ) rep)) := by
    rw [ProbOracleComp.simulate_bind, queryNet, ProbOracleComp.simulate_query]
    dsimp only [multiDSLiftSimQuery]
    rw [ite_eq_left hfit, bind_map_left]
  refine ⟨r, stSim', stF', ?_, ?_, hm', fun k' hne => (hoth k' hne).trans ?_, hsim', hsub'⟩
  · rw [hsimEq]
    exact (runFrom_liftNet_bind_of_pure RM _ hqM).trans hM
  · rw [getSession_onBackdoor_same hm hk hfit] at hS
    exact (runFrom_liftNet_bind_of_pure RS contS hqS).trans hS
  · rw [MultiBCState.getSession_onBackdoor, ite_eq_right fun h => hne h.2.2]

private theorem exists_simStepMatch {n t κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    {nq : MultiDSFullNetQ n} {stSim : DSWordSimState n} {stF : MultiBCState n}
    (hg : multiDSNetQFits C (cap κ) (msgCap κ) nq = true)
    (hsim : DSWordPayloadsBounded (msgCap κ) (DSWordSimState.equivWordState n stSim)) :
    let k := (multiDSFullNetQEquiv n nq).1
    let iq := (multiDSFullNetQEquiv n nq).2
    SimProgMatch κ cap msgCap C k
      (((dsWordSim n k.sender t κ C).handle (.inr iq)).run stSim)
      (((dsWordSim n k.sender t κ C).handle (.inr iq)).run stSim) stF := by
  rcases nq with ⟨k, ⟨i⟩⟩ | ⟨_, k, _⟩ | ⟨k, _⟩
  · obtain ⟨hk, hi⟩ := of_decide_eq_true hg
    dsimp only [multiDSFullNetQEquiv, Equiv.coe_fn_mk, dsWordSim, StateT.run]
    rw [ite_eq_right hi]
    split_ifs
    · refine .backdoor hk rfl fun hsub => ?_
      cases hs : (stF.getSession k).submitted with
      | none =>
        simp only [BroadcastState.onBackdoor, hs, multiDSClampReply]
        exact .pure hsim
      | some m =>
        have hmid : DSWordPayloadsBounded (msgCap κ)
            ({ stSim.hybrid with senderInput := some m }, stSim.syncSig) :=
          { hsim with senderInput := fun _ h => Option.some.inj h ▸ hsub m hs }
        simp only [BroadcastState.onBackdoor, hs, multiDSClampReply, hsub m hs, ↓reduceIte]
        exact .backdoor hk rfl fun _ => .pure (hmid.stepHonestPartyWord k.sender i)
    · have hres := hsim.stepHonestPartyWord (t := t) k.sender i
      refine .backdoor hk ?_ fun _ => .backdoor hk rfl fun _ => .pure hres
      rcases hd : (stepHonestPartyWord k.sender t i stSim.hybrid stSim.syncSig).1.decided t i with
        _ | _ | m
      exacts [rfl, rfl, decide_eq_true (hres.decided hd)]
    · exact .pure (hsim.stepHonestPartyWord k.sender i)
  · exact .pure (hsim.dsWordStep k.sender (.inr (.inr _)) (of_decide_eq_true hg).2.2)
  · exact .pure (hsim.dsWordStep k.sender (.inr (.inr _)) (of_decide_eq_true hg).2)

private theorem MultiDSCoupled.stepKey {n t κ c mc : ℕ} {C : Finset (Fin n)}
    (hC : C.card ≤ t ∨ C = Finset.univ) {tblR : MultiDSWordState n}
    {tblSim tblSim' : MultiDSWordSimState n} {stF stF' : MultiBCState n}
    (hc : MultiDSCoupled t κ c mc C tblR tblSim stF) (k : MultiBCSid n)
    (q : DSExecQ n) {r₁ r₂ : DSExecSpec n (List Bool) q} {stR' : DSWordState n}
    {stSim' : DSWordSimState n} {stBC' : BroadcastState n (List Bool)}
    (hsR : ((corruptRouter C (dsWordProtocol n k.sender t κ C)).handle q).run
      (multiDSGetSession C tblR k) = pure (r₁, stR'))
    (hsI : ((execMachine (fbc n k.sender (List Bool)).toProtocol
      (dsWordSim n k.sender t) κ C).handle q).run
      (multiDSSimGetSession C tblSim k, stF.getSession k) = pure (r₂, (stSim', stBC')))
    (hm' : MultiBCMetaEq c mc C stF')
    (hSk : multiDSSimGetSession C tblSim' k = stSim') (hFk : stF'.getSession k = stBC')
    (hS : ∀ k' ≠ k, multiDSSimGetSession C tblSim' k' = multiDSSimGetSession C tblSim k')
    (hF : ∀ k' ≠ k, stF'.getSession k' = stF.getSession k')
    (hsim' : DSWordPayloadsBounded mc (DSWordSimState.equivWordState n stSim'))
    (hsub' : ∀ m ∈ stBC'.submitted, m.length ≤ mc) :
    r₁ = r₂ ∧ MultiDSCoupled t κ c mc C (upsertAssoc k stR' tblR) tblSim' stF' := by
  obtain ⟨hr, hsk'⟩ := (hc.session k).step hC q hsR hsI hsim' hsub'
  refine ⟨hr, hm', fun k' => ?_⟩
  by_cases hkk : k' = k
  · subst hkk
    simpa only [multiDSGetSession, lookup_upsertAssoc, ↓reduceIte, Option.getD_some, hSk, hFk]
      using hsk'
  · have hR : multiDSGetSession C (upsertAssoc k stR' tblR) k' = multiDSGetSession C tblR k' := by
      simp [multiDSGetSession, lookup_upsertAssoc, hkk]
    rw [hR, hS k' hkk, hF k' hkk]
    exact hc.session k'

private theorem execMachine_bc_inl {n κ : ℕ} {In BackQ AdvQ AdvR : Type}
    (F : IdealFunctionality n In (BroadcastOutput (List Bool)) BackQ (BroadcastBackR n (List Bool)))
    (A : ExecAdversary n In (BroadcastOutput (List Bool)) BackQ (BroadcastBackR n (List Bool))
      AdvQ AdvR) {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (x : In)
    (sA : (A κ C).State) (sF : F.State) (y : Option (BroadcastOutput (List Bool)) × F.State)
    (hy : (F.onInput i x).run sF = pure y) :
    ((execMachine F.toProtocol A κ C).handle (.inl (i, x))).run (sA, sF) =
      pure (y.1, (sA, y.2)) := by
  let s : (execMachine F.toProtocol A κ C).State := (sA, sF)
  refine (execMachine_handle_inl_of_notMem F.toProtocol A κ C hi x s).trans ?_
  change (fun p : Option (BroadcastOutput (List Bool)) × F.State => (p.1, (sA, p.2))) <$>
    ProbOracleComp.sample ((F.onInput i x).run sF) = _
  rw [hy, ProbOracleComp.sample_pure, map_pure]

private theorem corruptRouter_ds_inr {n : ℕ} {In NetQ : Type} (C : Finset (Fin n))
    (P : Machine OracleSpec.empty
      (protocolSpec n In (BroadcastOutput (List Bool)) NetQ (DSFullNetR n (List Bool))))
    (q : NetQ) (s : P.State) (y : DSFullNetR n (List Bool) × P.State)
    (hy : (P.handle (.inr q)).run s = pure y) :
    ((corruptRouter C P).handle (.inr (.inr q))).run s = pure (.inr y.1, y.2) := by
  refine (congrFun (congrArg StateT.run (corruptRouter_handle_inr_inr C P q)) s).trans ?_
  refine (StateT.run_map Sum.inr (P.handle (.inr q)) s).trans ?_
  rw [hy, map_pure]

private def MultiDSStep {n : ℕ} (t κ : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiBCInput n) ⊕ RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
    (tblR : MultiDSWordState n) (tblSim : MultiDSWordSimState n) (stF : MultiBCState n) : Prop :=
  ∃ r tblR' tblSim' stF',
    ((corruptRouter C (multiDSWordProtocol n t cap msgCap κ C)).handle q).run tblR =
      pure (r, tblR') ∧
    ((execMachine (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap)
      κ C).handle q).run (tblSim, stF) = pure (r, (tblSim', stF')) ∧
    MultiDSCoupled t κ (cap κ) (msgCap κ) C tblR' tblSim' stF'

private theorem execMachine_multiDS_inr {n t κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    (nq : MultiDSFullNetQ n) (tblSim tblSim' : MultiDSWordSimState n)
    (stF stF' : MultiBCState n) (r : DSSimR n)
    {p : ProbOracleComp (netSpec (RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))))
      (DSSimR n × MultiDSWordSimState n)}
    (hh : ((multiDSWordSim n t cap msgCap κ C).handle (.inr nq)).run tblSim = p)
    (hp : (corruptRouter C ((fMultiBCWord n cap msgCap).toProtocol κ C)).runFrom
      (liftNet p) stF = pure ((r, tblSim'), stF')) :
    ((execMachine (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap)
      κ C).handle (.inr (.inr nq))).run (tblSim, stF) = pure (r, (tblSim', stF')) := by
  let RM := corruptRouter C ((fMultiBCWord n cap msgCap).toProtocol κ C)
  let sI : (execMachine (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap)
    κ C).State := (tblSim, stF)
  exact (execMachine_handle_inr _ _ κ C (.inr nq) sI).trans
    ((congrArg (fun u => _ <$> RM.runFrom (liftNet u) stF) hh).trans
      ((congrArg (_ <$> ·) hp).trans (map_pure _ _)))

private theorem multiDSCoupled_step_party {n t κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    (hC : C.card ≤ t ∨ C = Finset.univ) (i : Fin n) (k : MultiBCSid n)
    (x : BroadcastInput (List Bool)) {tblR : MultiDSWordState n} {tblSim : MultiDSWordSimState n}
    {stF : MultiBCState n} (hc : MultiDSCoupled t κ (cap κ) (msgCap κ) C tblR tblSim stF) :
    MultiDSStep t κ cap msgCap C (.inl (i, (k, x))) tblR tblSim stF := by
  let P := multiDSWordProtocol n t cap msgCap κ C
  let F := fMultiBCWord n cap msgCap
  let S := multiDSWordSim n t cap msgCap
  by_cases hi : i ∈ C
  · exact ⟨none, tblR, tblSim, stF,
      congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_mem C P hi (k, x))) tblR,
      congrFun (congrArg StateT.run (execMachine_handle_inl_of_mem F.toProtocol S κ C hi (k, x)))
        (tblSim, stF), hc⟩
  have hR := congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_notMem C P hi (k, x))) tblR
  by_cases hg : k.sid < cap κ ∧ bcInputFits (msgCap κ) x = true
  · let resI := (stF.getSession k).onInput k.sender i x
    let stF' : MultiBCState n := { stF with sessions := upsertAssoc k resI.2 stF.sessions }
    have hsR := (congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_notMem C
      (dsWordProtocol n k.sender t κ C) hi x)) (multiDSGetSession C tblR k)).trans
      (dsWordProtocol_handle_eq_pure k.sender t κ C (.inl (i, x)) _)
    have hsI := execMachine_bc_inl (fbc n k.sender (List Bool)) (dsWordSim n k.sender t)
      (κ := κ) hi x (multiDSSimGetSession C tblSim k) (stF.getSession k) resI rfl
    obtain ⟨hr, hc'⟩ := hc.stepKey hC k (.inl (i, x)) hsR hsI (stF' := stF')
      ⟨hc.metaEq.cap, hc.metaEq.msgCap, hc.metaEq.corrupt⟩ rfl
      (by simp [stF', MultiBCState.getSession, lookup_upsertAssoc]) (fun _ _ => rfl)
      (fun _ hne => by simp [stF', MultiBCState.getSession, lookup_upsertAssoc, hne])
      (hc.session k).simBounded (subBounded_onInput k.sender i hg.2 (hc.session k).subBounded)
    have hI := execMachine_bc_inl F S (κ := κ) hi (k, x) tblSim stF (resI.1, stF')
      (congrArg pure (ite_eq_left (by rwa [hc.metaEq.cap, hc.metaEq.msgCap])))
    exact ⟨_, _, tblSim, stF', hR.trans (congrArg pure (ite_eq_left ⟨hi, hg⟩)),
      hI.trans (congrArg (fun r => pure (r, (tblSim, stF'))) hr.symm), hc'⟩
  · exact ⟨none, tblR, tblSim, stF, hR.trans (congrArg pure (ite_eq_right fun h => hg h.2)),
      execMachine_bc_inl F S (κ := κ) hi (k, x) tblSim stF (none, stF)
        (congrArg pure (ite_eq_right (by rwa [hc.metaEq.cap, hc.metaEq.msgCap]))), hc⟩

private theorem multiDSCoupled_step_corruptParty {n t κ : ℕ} {cap msgCap : ℕ → ℕ}
    {C : Finset (Fin n)} (i : Fin n) (k : MultiBCSid n) (x : BroadcastInput (List Bool))
    {tblR : MultiDSWordState n} {tblSim : MultiDSWordSimState n} {stF : MultiBCState n}
    (hc : MultiDSCoupled t κ (cap κ) (msgCap κ) C tblR tblSim stF) :
    MultiDSStep t κ cap msgCap C (.inr (.inl (i, (k, x)))) tblR tblSim stF := by
  let P := multiDSWordProtocol n t cap msgCap κ C
  refine ⟨.inl none, tblR, tblSim, stF, ?_, rfl, hc⟩
  by_cases hi : i ∈ C
  · have hh : multiDSWordStep t (cap κ) (msgCap κ) C (.inl (i, (k, x))) tblR = (none, tblR) :=
      ite_eq_right fun h => h.1 hi
    exact (congrFun (congrArg StateT.run
      (corruptRouter_handle_inr_inl_of_mem C P hi (k, x))) tblR).trans
      ((StateT.run_map Sum.inl _ tblR).trans ((map_pure _ _).trans
        (congrArg (fun y => (pure (Sum.inl y.1, y.2) : ProbOracleComp OracleSpec.empty _)) hh)))
  · exact congrFun (congrArg StateT.run
      (corruptRouter_handle_inr_inl_of_notMem C P hi (k, x))) tblR

private theorem multiDSCoupled_step_net {n t κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    (hC : C.card ≤ t ∨ C = Finset.univ) (nq : MultiDSFullNetQ n)
    {tblR : MultiDSWordState n} {tblSim : MultiDSWordSimState n} {stF : MultiBCState n}
    (hc : MultiDSCoupled t κ (cap κ) (msgCap κ) C tblR tblSim stF) :
    MultiDSStep t κ cap msgCap C (.inr (.inr nq)) tblR tblSim stF := by
  let RM := corruptRouter C ((fMultiBCWord n cap msgCap).toProtocol κ C)
  by_cases hg : multiDSNetQFits C (cap κ) (msgCap κ) nq = true
  · set k := (multiDSFullNetQEquiv n nq).1
    set iq := (multiDSFullNetQEquiv n nq).2
    obtain ⟨r₂, stSim', stF', hM, hS, hm', hoth, hsim', hsub'⟩ :=
      exists_simStepMatch (t := t) hg (hc.session k).simBounded hc.metaEq (hc.session k).subBounded
    let resR := dsWordStep k.sender t C (.inr iq) (multiDSGetSession C tblR k)
    have hsR := corruptRouter_ds_inr C (dsWordProtocol n k.sender t κ C) iq _ resR
      (dsWordProtocol_handle_eq_pure k.sender t κ C (.inr iq) _)
    have hsI := (execMachine_handle_inr (fbc n k.sender (List Bool)).toProtocol
      (dsWordSim n k.sender t) κ C (.inr iq) (multiDSSimGetSession C tblSim k,
        stF.getSession k)).trans ((congrArg (_ <$> ·) hS).trans (map_pure _ _))
    obtain ⟨hr, hc'⟩ := hc.stepKey hC k (.inr (.inr iq)) hsR hsI hm'
      (tblSim' := upsertAssoc k stSim' tblSim) (by simp [multiDSSimGetSession, lookup_upsertAssoc])
      rfl (fun _ hne => by simp [multiDSSimGetSession, lookup_upsertAssoc, hne]) hoth hsim' hsub'
    have hR := (corruptRouter_ds_inr C (multiDSWordProtocol n t cap msgCap κ C) nq tblR
      (resR.1, upsertAssoc k resR.2 tblR) (congrArg pure (ite_eq_left hg))).trans
      (congrArg (fun r => pure (r, upsertAssoc k resR.2 tblR)) hr)
    exact ⟨r₂, _, _, stF', hR, execMachine_multiDS_inr nq tblSim _ stF stF' r₂ (ite_eq_left hg)
      ((congrArg (RM.runFrom · stF) (Machine.liftRightProgram_map _ _ _)).trans
        ((Machine.runFrom_map RM _ _ stF).trans ((congrArg (_ <$> ·) hM).trans (map_pure _ _)))),
      hc'⟩
  · exact ⟨.inr (multiDSNetReject nq), tblR, tblSim, stF,
      corruptRouter_ds_inr C (multiDSWordProtocol n t cap msgCap κ C) nq tblR
        (multiDSNetReject nq, tblR) (congrArg pure (ite_eq_right hg)),
      execMachine_multiDS_inr nq tblSim tblSim stF stF _ (ite_eq_right hg) rfl, hc⟩

/-- Exact `0`-error dummy-adversary UC simulation of `multiDSWordProtocol n t cap msgCap`
(execution-equal to `compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap
msgCap).toProtocol` by `exec_multiDSWordProtocol_eq_compose`, over the local ideal
`fMultiSyncSigWord` hybrid) against `fMultiBCWord n cap msgCap` using
`multiDSWordSim n t cap msgCap`, for every static corruption set `C` with
`C.card ≤ t ∨ C = Finset.univ` and every (possibly unbounded) environment `Z`, `κ`, and `z`.
Intermediate step toward `#1212` in the static-corruption, pull-based, fixed-`(n, t)` word-port UC
model (not ITM UC [Canetti2020]). -/
theorem eval_exec_multiDSWordProtocol_eq_ideal {n : ℕ} (t : ℕ) (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (κ : ℕ) (z : List Bool) :
    (exec (multiDSWordProtocol n t cap msgCap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap)
        C Z κ z).eval := by
  let MR := corruptRouter C (multiDSWordProtocol n t cap msgCap κ C)
  let MI := execMachine (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap) κ C
  have hrun := Machine.runFrom_intertwine MR MI (fun _ => True)
    (fun sR sI => MultiDSCoupled t κ (cap κ) (msgCap κ) C sR sI.1 sI.2) (Z κ z)
    (.of_forall (fun q => by cases q <;> trivial) _) [] ([], MultiBCState.init (cap κ) (msgCap κ) C)
    (.init t κ (cap κ) (msgCap κ) C) (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q sR sI k₁ k₂ _ hc hcont => by
      obtain ⟨r, r', s', f', hR, hI, hc'⟩ : MultiDSStep t κ cap msgCap C q sR sI.1 sI.2 := by
        rcases q with ⟨i, k, x⟩ | ⟨i, k, x⟩ | nq
        exacts [multiDSCoupled_step_party hC i k x hc,
          multiDSCoupled_step_corruptParty i k x hc, multiDSCoupled_step_net hC nq hc]
      exact (congrArg (· >>= k₁) hR).trans ((pure_bind _ _).trans ((hcont r r' (s', f') hc').trans
        ((pure_bind _ _).symm.trans (congrArg (· >>= k₂) hI).symm)))
  refine congrArg ProbComp.eval ((exec_dummyAdversary ..).trans (congrArg Machine.closeProgram ?_))
  dsimp only [Machine.link, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
    corruptRouter, multiDSWordProtocol, multiDSWordSim, IdealFunctionality.toProtocol, fMultiBCWord]
  simp only [pure_bind, ProbOracleComp.sample_pure]
  exact ((map_eq_pure_bind _ _).trans hrun).trans (map_eq_pure_bind _ _).symm

/-- Exact `0`-error general-adversary UC simulation of `multiDSWordProtocol n t cap msgCap` against
`fMultiBCWord n cap msgCap` using `compSim (multiDSWordSim n t cap msgCap) A`, for every static
corruption set `C` with `C.card ≤ t ∨ C = Finset.univ` and every (possibly unbounded) adversary `A`,
environment `Z`, `κ`, and `z` (static-corruption, pull-based, fixed-`(n, t)` word-port UC model over
the local ideal `fMultiSyncSigWord` hybrid; not ITM UC [Canetti2020]; `#1212`). -/
theorem eval_exec_multiDSWordProtocol_eq_ideal_adv {n : ℕ} {AdvQ AdvR : Type} (t : ℕ)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiDSWordProtocol n t cap msgCap) A C Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol (compSim (multiDSWordSim n t cap msgCap) A)
        C Z κ z).eval := by
  rw [exec_eq_exec_dummy (multiDSWordProtocol n t cap msgCap) A, exec_compSim]
  exact eval_exec_multiDSWordProtocol_eq_ideal t cap msgCap C hC (absorbAdversary C A Z) κ z

/-- Unconditional dishonest-majority (`t = n - 1`, `n` rounds) exact `0`-error dummy-adversary UC
simulation of `multiDSWordProtocol n (n - 1) cap msgCap` against `fMultiBCWord n cap msgCap`
using `multiDSWordSim n (n - 1) cap msgCap`, across all static corruption sets `C : Finset (Fin n)`
(`#1212`; not ITM UC [Canetti2020]). -/
theorem eval_exec_multiDSWordProtocol_eq_ideal_all {n : ℕ} (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (κ : ℕ) (z : List Bool) :
    (exec (multiDSWordProtocol n (n - 1) cap msgCap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n (n - 1) cap msgCap)
        C Z κ z).eval :=
  eval_exec_multiDSWordProtocol_eq_ideal (n - 1) cap msgCap C (card_le_pred_or_eq_univ C) Z κ z

/-- Unconditional dishonest-majority (`t = n - 1`, `n` rounds) exact `0`-error general-adversary
UC simulation of `multiDSWordProtocol n (n - 1) cap msgCap` against `fMultiBCWord n cap msgCap`
using `compSim (multiDSWordSim n (n - 1) cap msgCap) A`, across all static corruption sets
`C : Finset (Fin n)` (`#1212`; not ITM UC [Canetti2020]). -/
theorem eval_exec_multiDSWordProtocol_eq_ideal_adv_all {n : ℕ} {AdvQ AdvR : Type}
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiDSWordProtocol n (n - 1) cap msgCap) A C Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n (n - 1) cap msgCap) A) C Z κ z).eval :=
  eval_exec_multiDSWordProtocol_eq_ideal_adv (n - 1) cap msgCap A C
    (card_le_pred_or_eq_univ C) Z κ z

end Cslib.Crypto.Protocols.UC.DolevStrong

end
