/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordRealize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.PRHL

/-!
# Concrete Call Budgets, Unforgeability, and Separations for `multiSyncSigProtocol`

Original library characterizations (no cited theorem is claimed; `#10521`, `#1212`) of exact
query/call budgets, the `0`-error dichotomy, monitored per-session honest-sender unforgeability,
conditional EUF-CMA `Game.IndistinguishableWithin` transfer, and sharp key-only forgery
separations for `multiSyncSigProtocol` (over `fMultiSyncNet`) and `multiSyncSigSim` targeting
`DolevStrong.fMultiSyncSigWord`.

## Model and scope

Fixed-party, fixed-round, multi-session, static-corruption, pull-based, unbounded-local-computation
UC port model (`#1212`, `#5293`, `#6043`, `#10521`, `#11047`) over local `fMultiSyncNet`
(per-session barrier, round-`0` first-write-wins, rogue-key directory, `tagSyncSigMsg` keys); no
ITM UC equivalence [Canetti2020]. `ucWithinCalls`/`Machine.IsBounded` charge `1` per query/sample;
`ProbOracleComp.IsQueryBounded`/`Machine.IsExtQueryBounded` charge `0` per sample
(`fMultiSyncNet_polyBounded`, `DolevStrong.fMultiSyncSigWord_polyBounded` already give `0`).
Unlike fixed-sender `syncSigProtocol` (exact at `rounds = 1` if `sender ∈ C`), neither `rounds = 1`
nor `msgCap κ = 0` is exact when `∅ ⊂ C ⊂ Finset.univ` and `0 < cap κ` (pick honest `⟨0, s⟩`, `[]`).
`multiSyncSigForgeWatch` monitors honest-sender payload origin only (chains with
`signers = [k.sender]` in acked round-`0` calls by honest `k.sender`; `r ≥ 1` and malformed chains
are not whitelisted, though stale/repeated round-`0` calls record them), not relay signature
forgeries or corrupted-sender sessions.
`multiSyncSig_indistinguishableWithin_of_eufCma_of_reduction_within` is a conditional algebraic
transfer taking an explicit reduction-membership hypothesis on `multiSyncSigForger` (`#5285`,
`#5293`, `#10521`), not a standalone computational theorem (`multiSyncSig_emulatesOn_admissible`;
fixed-`C` loss: `advantage_multiSyncSigProtocol_le_eufCma`). With deterministic
`WordSignatureScheme.verify`, any `ε < 1` use must bound forgers computationally (not `IsOraclePPT`
or unbounded-control halting time, `#5285`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiSyncSigSimState.bufferedCount`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigSimZeroBound`: buffered count and inactive-regime bound.
* `Cslib.Crypto.Protocols.UC.IsExactMultiSyncSigRegime`,
  `Cslib.Crypto.Protocols.UC.instDecidableIsExactMultiSyncSigRegime`: exact regime and decidability.
* `Cslib.Crypto.Protocols.UC.MultiSyncSigWatchState`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigWatchState.step`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigForgeWatch`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigWatchEnv`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigForgeGame`: per-session honest-sender monitor and game.
* `Cslib.Crypto.Protocols.UC.multiSyncSigSenderForgeEnv`: `(n - C.card + 4)`-call distinguisher.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_sampleHonestKeysBounded`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigHybrid`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigHybrid_zero`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigHybrid_two`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigProtocol`: hybrid/protocol budgets.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigSim_of_inactive`,
  `Cslib.Crypto.Protocols.UC.isBounded_multiSyncSigSim_of_inactive`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigSim_zero_pred`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigSim_handle`,
  `Cslib.Crypto.Protocols.UC.exists_not_isQueryBounded_multiSyncSigSim_handle`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigSim`: simulator budgets/sharpness.
* `Cslib.Crypto.Protocols.UC.isExactMultiSyncSigRegime_of_le_one`,
  `Cslib.Crypto.Protocols.UC.eval_exec_multiSyncSigProtocol_of_exact`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_exact_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_realizes_of_inactive`: exact `0`-error and `Realizes`.
* `Cslib.Crypto.Protocols.UC.isCostBounded_multiSyncSigWatchEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fMultiSyncSigWord_multiSyncSigWatchEnv`,
  `Cslib.Crypto.Protocols.UC.succProbability_multiSyncSigForgeGame_le`,
  `Cslib.Crypto.Protocols.UC.eval_multiSyncSigForgeGame_of_exact`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_indistinguishableWithin_of_eufCma_of_reduction_within`:
  monitored unforgeability and conditional EUF-CMA transfer (no `cap` loss factor).
* `Cslib.Crypto.Protocols.UC.ucWithinCalls_multiSyncSigSenderForgeEnv`,
  `Cslib.Crypto.Protocols.UC.advantage_multiSyncSigSenderForgeEnv_eq`,
  `Cslib.Crypto.Protocols.UC.not_multiSyncSig_indistinguishableWithin_of_not_exact`,
  `Cslib.Crypto.Protocols.UC.not_multiSyncSig_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.not_multiSyncSig_realizes`: key-only forgery separations.

## References

* [R. Canetti][Canetti2004], Sections 2.2–2.3: UC signature realization context.
* [R. Canetti][Canetti2020], Sections 4 and 4.4: static corruption and statistical UC context.
* [D. Dolev, H. R. Strong][DolevStrong1983], §4 (pp. 661–663): synchronous signature-chain model.
* [S. Goldwasser, S. Micali, R. L. Rivest][GoldwasserMicaliRivest1988]: EUF-CMA game context.
* [D. Boneh, V. Shoup][BonehShoup2023], Section 13.1: concrete EUF-CMA attack-game accounting.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc assocWeightSum assocWeightSum_getD_le)
open DolevStrong (MultiSyncSigIn MultiSyncSigBackQ MultiSyncSigWordState fMultiSyncSigWord
  syncSigInFits)
open DolevStrong.MultiSyncSigWordState (getSession onInput onBackdoor)
open ProbOracleComp (runWith runWith_bind runWith_query runWith_pure runWith_map runWith_sample
  simulate_bind simulate_mapM simulate_sample simulate_pure simulate_query)
open Turing.MultiTapeTM (length_sortedFinsetList)
open scoped NNReal BigOperators

/-! ### 1. Exact concrete query and call budgets -/

private def emptyBoundedKeys (S : WordSignatureScheme) (n κ : ℕ) : SyncSigBoundedKeys S n κ :=
  ⟨fun _ => ⟨[], []⟩, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩

/-- Exact `(n - C.card) * qK` coin-call bound for `sampleHonestKeysBounded`. -/
theorem isQueryBounded_sampleHonestKeysBounded (S : WordSignatureScheme) (n κ qK : ℕ)
    (C : Finset (Fin n)) (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) :
    OracleComp.IsQueryBounded (sampleHonestKeysBounded S n κ C) ((n - C.card) * qK) := by
  refine (OracleComp.isCostBounded_map_iff SyncSigBoundedKeys.keys _ _).mp ?_
  rw [keys_map_sampleHonestKeysBounded]
  exact isQueryBounded_sampleHonestKeys S n κ qK C hK

/-- Total raw adversary-injected packets buffered across active sessions of `multiSyncSigSim`. -/
@[expose] def MultiSyncSigSimState.bufferedCount {S : WordSignatureScheme} {n κ : ℕ}
    (st : MultiSyncSigSimState S n κ) : ℕ :=
  (st.sessions.map fun e => ∑ j : Fin n, (e.2.injected j).card).sum

/-- Exact inactive-regime (`n = 0 ∨ c = 0 ∨ rounds = 0`) external-query bound of `multiSyncSigSim`:
`0` if `n = 0 ∨ c = 0`, `1` if `C = ∅` (honest `inspectKey`), else `n` (corrupted `readInbox`). -/
@[expose] def multiSyncSigSimZeroBound (n c : ℕ) (C : Finset (Fin n)) : ℕ :=
  if n = 0 ∨ c = 0 then 0 else if C = ∅ then 1 else n

section Budgets

variable (S : WordSignatureScheme) {n : ℕ} (rounds : ℕ) (cap msgCap : ℕ → ℕ) (κ qK : ℕ)
  (C : Finset (Fin n))

/-- Sharp `0`/`1`/`3` per-activation external-query budget for `multiSyncSigHybrid` over
`fMultiSyncNet` (private signing coins cost `0`). -/
theorem isExtQueryBounded_multiSyncSigHybrid :
    (multiSyncSigHybrid S n rounds msgCap κ C).IsExtQueryBounded
      (if C = Finset.univ then 0 else if rounds = 0 then 1 else 3) := by
  rintro (⟨i, k, x⟩ | ⟨k, ⟨i⟩⟩) bk <;> dsimp only [multiSyncSigHybrid, StateT.run]
  · by_cases hg : i ∉ C ∧ syncSigInFits (msgCap κ) x = true
    · simp only [hg, show C ≠ Finset.univ from fun h => hg.1 (h ▸ Finset.mem_univ i), ↓reduceIte]
      cases x with
      | readInbox =>
        refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => ?_).mono
          (by split_ifs <;> omega)
        rcases r with _ | (_ | _) <;> exact .pure _ 0
      | sendRound r _ =>
        refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := if rounds = 0 then 0 else 2)
          fun resp => ?_).mono (by split_ifs <;> omega)
        rcases resp with _ | (⟨curR, rdy, _, _⟩ | _) <;> try exact .pure _ _
        by_cases hc : r = curR ∧ curR < rounds ∧ rdy = false
        · simp only [hc, and_self, show rounds ≠ 0 by omega, ↓reduceIte]
          exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            ProbOracleComp.isCostBounded_sample_bind fun _ =>
              (ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (by omega)
        · simp [hc, OracleComp.IsCostBounded.pure]
    · simp [hg, OracleComp.IsCostBounded.pure]
  · by_cases hi : i ∈ C
    · simp [hi, OracleComp.IsCostBounded.pure]
    · simp only [hi, show C ≠ Finset.univ from fun h => hi (h ▸ Finset.mem_univ i), ↓reduceIte]
      exact (ProbOracleComp.IsQueryBounded.query _).bind_pure.mono (by split_ifs <;> omega)

/-- Sharpness of the `1`-query branch of `isExtQueryBounded_multiSyncSigHybrid` for every
`C ≠ Finset.univ`, `rounds`, and `msgCap`, via honest `publishKey`. -/
theorem not_isExtQueryBounded_multiSyncSigHybrid_zero {C : Finset (Fin n)} (hC : C ≠ Finset.univ) :
    ¬ (multiSyncSigHybrid S n rounds msgCap κ C).IsExtQueryBounded 0 := fun hb => by
  obtain ⟨i, hi⟩ := not_forall.mp fun h => hC (Finset.eq_univ_of_forall h)
  have hq := hb (.inr (⟨0, i⟩, .publishKey i)) (emptyBoundedKeys S n κ)
  simp only [multiSyncSigHybrid, StateT.run, hi, ↓reduceIte, ProbOracleComp.query] at hq
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp hq).1

/-- Sharpness of the `3`-query branch of `isExtQueryBounded_multiSyncSigHybrid` whenever
`1 ≤ rounds` and `C ≠ Finset.univ` (for any `msgCap`), via an empty round-`0` `sendRound`. -/
theorem not_isExtQueryBounded_multiSyncSigHybrid_two {rounds : ℕ} (hr : 1 ≤ rounds)
    {C : Finset (Fin n)} (hC : C ≠ Finset.univ) :
    ¬ (multiSyncSigHybrid S n rounds msgCap κ C).IsExtQueryBounded 2 := fun hb => by
  obtain ⟨i, hi⟩ := not_forall.mp fun h => hC (Finset.eq_univ_of_forall h)
  have hq := hb (.inl (i, (⟨0, i⟩, .sendRound 0 ∅))) (emptyBoundedKeys S n κ)
  simp only [multiSyncSigHybrid, StateT.run, hi, not_false_eq_true, syncSigInFits,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, decide_true, and_self, ↓reduceIte,
    ProbOracleComp.query] at hq
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp hq).2
    (some (.inbox 0 false (fun _ => none) ∅))
  dsimp only [Pure.pure, PFunctor.FreeM.bind, Sum.elim_inr] at h1
  simp only [show 0 < rounds from hr, and_self, ↓reduceIte, signRoundBatch_empty,
    ProbOracleComp.sample_pure, pure_bind] at h1
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (some .ack)
  dsimp only [Pure.pure, PFunctor.FreeM.bind, Sum.elim_inr] at h2
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp h2).1

/-- The composed real protocol `multiSyncSigProtocol` is closed and makes `0` external queries. -/
theorem isExtQueryBounded_multiSyncSigProtocol :
    (multiSyncSigProtocol S n rounds cap msgCap κ C).IsExtQueryBounded 0 := fun _ _ =>
  multiSyncSigProtocol_handle_eq .. ▸ ProbOracleComp.IsQueryBounded.sample _

private theorem isCostBounded_liftSim {b : ℕ} {α : Type} (k : MultiBCSid n) (cc : ℕ → ℕ)
    {p : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α}
    (hp : OracleComp.IsCostBounded (Sum.elim cc (fun _ => 1)) p b) :
    OracleComp.IsCostBounded (Sum.elim cc (fun _ => 1))
      (ProbOracleComp.simulate (multiSyncSigLiftQuery k) p) b :=
  ProbOracleComp.isCostBounded_simulate (coinCost := cc) (cost := fun _ => 1) (cost' := fun _ => 1)
    (fun iq => OracleComp.IsCostBounded.query (Sum.inr (multiSyncSigLiftIdealQ k iq))) hp

private theorem isCostBounded_multiSyncSigSim_inactive_handle (cc : ℕ → ℕ)
    (h : n = 0 ∨ cap κ = 0 ∨ rounds = 0) (q : MultiSyncSigRealQ n)
    (st : MultiSyncSigSimState S n κ) : OracleComp.IsCostBounded (Sum.elim cc (fun _ => 1))
      (((multiSyncSigSim S n rounds cap κ C).handle q).run st)
      (multiSyncSigSimZeroBound n (cap κ) C) := by
  rcases q with _ | nq <;> dsimp only [multiSyncSigSim, StateT.run] <;> try exact .pure _ _
  by_cases hfit : multiSyncSigNetQFits C (cap κ) nq = true
  · have hsid := multiSyncSigNetQFits_sid_lt hfit
    have hn : n ≠ 0 := Nat.ne_of_gt (multiSyncSigFullNetQEquiv n nq).1.sender.pos
    have hc : cap κ ≠ 0 := by omega
    have hr : rounds = 0 := (h.resolve_left hn).resolve_left hc
    subst hr
    simp only [hfit, ↓reduceIte, multiSyncSigSimZeroBound, hn, hc, or_self]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_liftSim _ cc ?_)
    rcases (multiSyncSigFullNetQEquiv n nq).2 with ⟨⟨_⟩⟩ | ⟨i, x⟩ | (i | _ | _ | _) <;>
      dsimp only [syncSigSim, StateT.run] <;> try exact .pure _ _
    · split_ifs <;> exact .pure _ _
    · by_cases hi : i ∈ C
      · simp only [hi, Finset.ne_empty_of_mem hi, ↓reduceIte]
        cases x <;> first | exact .pure _ _ |
          exact (isCostBounded_pollSyncSigParties n (Sum.elim cc fun _ => 1) (c := 1)
            fun _ => le_rfl).bind_pure.mono (mul_one n).le
      · simp [hi, OracleComp.IsCostBounded.pure]
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;> try exact .pure _ _
      exact (OracleComp.IsCostBounded.query (cost := Sum.elim cc (fun _ => 1))
        (Sum.inr _)).bind_pure.mono (show 1 ≤ _ by split_ifs <;> omega)
    · simp [OracleComp.IsCostBounded.pure]
  · simp [hfit, OracleComp.IsCostBounded.pure]

/-- Exact uniform external-query budget for `multiSyncSigSim` when `n = 0`, `cap κ = 0`, or
`rounds = 0`. -/
theorem isExtQueryBounded_multiSyncSigSim_of_inactive (h : n = 0 ∨ cap κ = 0 ∨ rounds = 0) :
    (multiSyncSigSim S n rounds cap κ C).IsExtQueryBounded (multiSyncSigSimZeroBound n (cap κ) C) :=
  fun q st => isCostBounded_multiSyncSigSim_inactive_handle S rounds cap κ C (fun _ => 0) h q st

/-- Uniform total-call bound for `multiSyncSigSim` when `n = 0`, `cap κ = 0`, or `rounds = 0`. -/
theorem isBounded_multiSyncSigSim_of_inactive (h : n = 0 ∨ cap κ = 0 ∨ rounds = 0)
    (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) :
    (multiSyncSigSim S n rounds cap κ C).IsBounded
      (max ((n - C.card) * qK) (multiSyncSigSimZeroBound n (cap κ) C)) :=
  ⟨((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_sampleHonestKeysBounded S n κ qK C hK)).mono (le_max_left _ _), fun q st =>
    ((isCostBounded_multiSyncSigSim_inactive_handle S rounds cap κ C (fun _ => 1) h q st).of_le
      fun x => by cases x <;> simp).mono (le_max_right _ _)⟩

/-- State-indexed per-activation external-query budget for `multiSyncSigSim`:
`multiSyncSigSimZeroBound` when inactive, else `n + 1 + st.bufferedCount`. -/
theorem isExtQueryBounded_multiSyncSigSim_handle (q : MultiSyncSigRealQ n)
    (st : MultiSyncSigSimState S n κ) :
    (((multiSyncSigSim S n rounds cap κ C).handle q).run st).IsQueryBounded
      (if n = 0 ∨ cap κ = 0 ∨ rounds = 0 then multiSyncSigSimZeroBound n (cap κ) C
       else n + 1 + st.bufferedCount) := by
  by_cases hin : n = 0 ∨ cap κ = 0 ∨ rounds = 0
  · simpa only [hin, ↓reduceIte] using
      isCostBounded_multiSyncSigSim_inactive_handle S rounds cap κ C (fun _ => 0) hin q st
  simp only [hin, ↓reduceIte]
  rcases q with _ | nq <;> dsimp only [multiSyncSigSim, StateT.run] <;> try exact .pure _ _
  split_ifs <;> try exact .pure _ _
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_liftSim _ (fun _ => 0) ?_)
  set kp := multiSyncSigFullNetQEquiv n nq
  have hbuf : ∑ j : Fin n, ((st.getSession C kp.1).injected j).card ≤ st.bufferedCount := by
    simpa [MultiSyncSigSimState.getSession, MultiSyncSigSimState.bufferedCount, assocWeightSum]
      using assocWeightSum_getD_le (fun _ (net : SyncNetState n (SyncSignedChain n)) =>
        ∑ j : Fin n, (net.injected j).card) st.sessions kp.1 { corrupt := C }
  have hpoll := isCostBounded_pollSyncSigParties n (Sum.elim (fun _ => 0) fun _ => 1) (c := 1)
    fun _ => le_rfl
  rcases kp.2 with ⟨⟨_⟩⟩ | ⟨i, x⟩ | (_ | _ | _ | _) <;>
    dsimp only [syncSigSim, StateT.run] <;> try exact .pure _ _
  · split_ifs <;> exact .pure _ _
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;> try exact .pure _ _
    cases x <;> first | exact .pure _ _ | exact hpoll.bind_pure.mono (by omega)
  · split_ifs <;> first | exact .pure _ _ |
      exact (ProbOracleComp.IsQueryBounded.query _).bind_pure.mono (by omega)
  · split_ifs <;> try exact .pure _ _
    refine ((ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun _ => ?_).mono (by omega)
    split_ifs <;> first | exact .pure _ 0 |
      exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · split_ifs <;> try exact .pure _ _
    refine (hpoll.bind (m := st.bufferedCount + 1) fun _ => ?_).mono (by omega)
    split_ifs <;> try exact .pure _ _
    refine ((OracleComp.IsCostBounded.mapM fun p _ => ProbOracleComp.IsQueryBounded.query
        (spec := netSpec (SyncSigIdealQ n) (SyncSigIdealR n))
        (.inr (.inject p.1 p.2))).mono ?_).bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure
    rw [mul_one, syncSigVerifiedInjections, List.length_flatMap]
    refine (List.sum_le_sum (g := fun j => ((st.getSession C kp.1).injected j).card) fun j _ => by
      rw [List.length_map, length_sortedFinsetList]
      exact Finset.card_filter_le _ _).trans ?_
    rwa [← List.sum_toFinset _ (List.nodup_finRange n),
      show (List.finRange n).toFinset = Finset.univ from Finset.ext fun _ => by simp]

private noncomputable def dummyMultiIdealOracle (n : ℕ) :
    (q : MultiSyncSigIdealQ n) → StateT Unit PMF (SyncSigIdealR n)
  | .inl _ => fun _ => PMF.pure (.inl none, ())
  | .inr (_, .inspectParty _) => fun _ => PMF.pure (.inr (.partyView 0 true ∅), ())
  | .inr (_, .inject _ _) => fun _ => PMF.pure (.inr (.injected true), ())
  | .inr (_, .advanceRound) => fun _ => PMF.pure (.inr (.advanced true), ())

private theorem exists_tr_liftPoll (k : MultiBCSid n) :
    ∃ tr, ((fun _ : Fin n => (⟨true, ∅⟩ : SyncSigPartyView n)), (), tr) ∈
        (runWith (OracleComp.withTranscript (dummyMultiIdealOracle n))
          (ProbOracleComp.simulate (multiSyncSigLiftQuery k) (pollSyncSigParties n))
          ((), [])).support ∧ tr.length = n := by
  have hp (m : ℕ) : ∀ (f : Fin m → Fin n) tr, ∃ tr',
      ((fun _ : Fin m => (⟨true, ∅⟩ : SyncSigPartyView n)), (), tr') ∈
        (runWith (OracleComp.withTranscript (dummyMultiIdealOracle n))
          (OracleComp.pi fun i => extractSyncSigPartyView <$> queryNet
            (NetQ := MultiSyncSigIdealQ n) (NetR := SyncSigIdealR n)
            (.inr (k, .inspectParty (f i)))) ((), tr)).support ∧ tr'.length = tr.length + m := by
    induction m with
    | zero => exact fun _ tr => ⟨tr, by simp [OracleComp.pi_zero, funext_iff], rfl⟩
    | succ m ih =>
      intro f tr
      obtain ⟨tr', h, hl⟩ := ih (fun i => f i.succ)
        (⟨.inr (k, .inspectParty (f 0)), .inr (.partyView 0 true ∅)⟩ :: tr)
      refine ⟨tr', ?_, by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hl⟩
      simp only [OracleComp.pi_succ, runWith_bind, runWith_map, runWith_query, queryNet,
        OracleComp.withTranscript, dummyMultiIdealOracle, PMF.pure_map, PMF.pure_bind,
        PMF.mem_support_map_iff, Prod.map_apply, id_eq]
      exact ⟨_, h, Prod.ext (funext (Fin.cases rfl fun _ => rfl)) rfl⟩
  rw [show ProbOracleComp.simulate (multiSyncSigLiftQuery k) (pollSyncSigParties n) =
      OracleComp.pi fun i => extractSyncSigPartyView <$> queryNet (.inr (k, .inspectParty i)) by
    simp [pollSyncSigParties, ProbOracleComp.simulate_pi, queryNet, multiSyncSigLiftQuery,
      multiSyncSigLiftIdealQ]]
  simpa using hp n id []

/-- Sharpness of `multiSyncSigSimZeroBound` for `1 ≤ n`, `1 ≤ cap κ` (any `rounds`). -/
theorem not_isExtQueryBounded_multiSyncSigSim_zero_pred (hn : 1 ≤ n) {cap : ℕ → ℕ} {κ : ℕ}
    (hc : 1 ≤ cap κ) : ¬ (multiSyncSigSim S n rounds cap κ C).IsExtQueryBounded
      (multiSyncSigSimZeroBound n (cap κ) C - 1) := fun hb => by
  have ⟨hn0, hc0, hlt⟩ : n ≠ 0 ∧ cap κ ≠ 0 ∧ 0 < cap κ := by omega
  let st : MultiSyncSigSimState S n κ := { keys := emptyBoundedKeys S n κ }
  by_cases hC : C = ∅
  · have hq := hb (.inr (.inr (.inr (⟨0, ⟨0, hn⟩⟩, .inspectKey ⟨0, hn⟩)))) st
    simp only [multiSyncSigSim, StateT.run, multiSyncSigNetQFits, hlt, decide_true, ↓reduceIte,
      multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk, syncSigSim, hC, Finset.notMem_empty,
      multiSyncSigSimZeroBound, hn0, hc0, or_self, Nat.sub_self, simulate_bind, queryNet,
      simulate_query, multiSyncSigLiftQuery, multiSyncSigLiftIdealQ, simulate_pure] at hq
    exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.isCostBounded_map_iff _ _ _).mp hq)).1
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hC
    have hq := hb (.inr (.inr (.inl (i, (⟨0, i⟩, .readInbox))))) st
    simp only [multiSyncSigSim, StateT.run, multiSyncSigNetQFits, hlt, hi, and_self, decide_true,
      ↓reduceIte, multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk, syncSigSim, multiSyncSigSimZeroBound,
      hn0, hc0, or_self, hC, simulate_bind, simulate_pure] at hq
    obtain ⟨tr, htr, hlen⟩ := exists_tr_liftPoll (⟨0, i⟩ : MultiBCSid n)
    have hle := ProbOracleComp.IsQueryBounded.length_transcript_le
      ((OracleComp.isCostBounded_map_iff _ _ _).mp hq) (dummyMultiIdealOracle n) (by
        simp only [runWith_bind, runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
        exact ⟨((fun _ => ⟨true, ∅⟩), (), tr), htr, rfl⟩)
    omega

private theorem exists_tr_mapM_inject (k : MultiBCSid n) :
    ∀ (xs : List (Fin n × SyncSigChain n (List Bool))) tr, ∃ rs tr',
      (rs, (), tr') ∈ (runWith (OracleComp.withTranscript (dummyMultiIdealOracle n))
        (xs.mapM fun p => queryNet (NetQ := MultiSyncSigIdealQ n) (NetR := SyncSigIdealR n)
          (.inr (k, .inject p.1 p.2))) ((), tr)).support ∧ tr'.length = tr.length + xs.length
  | [], tr => ⟨[], tr, by simp [runWith_pure], rfl⟩
  | p :: ps, tr => by
    obtain ⟨rs, tr', h, hl⟩ := exists_tr_mapM_inject k ps
      (⟨.inr (k, .inject p.1 p.2), .inr (.injected true)⟩ :: tr)
    refine ⟨.inr (.injected true) :: rs, tr', ?_,
      by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hl⟩
    simp only [List.mapM_cons, queryNet, runWith_bind, runWith_query, runWith_pure,
      OracleComp.withTranscript, dummyMultiIdealOracle, PMF.pure_map, PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨(rs, (), tr'), h, rfl⟩

/-- Exact sharpness of `isExtQueryBounded_multiSyncSigSim_handle` (`1 ≤ n`, `1 ≤ rounds`,
`1 ≤ cap κ`): some `st` with `st.bufferedCount = M` forces `n + 1 + M` queries on `advanceRound`
(unreachable if `C = ∅` and `0 < M`; `IsExtQueryBounded` spans all `st`). -/
theorem exists_not_isQueryBounded_multiSyncSigSim_handle (hn : 1 ≤ n) {rounds : ℕ}
    (hr : 1 ≤ rounds) {cap : ℕ → ℕ} {κ : ℕ} (hc : 1 ≤ cap κ) (M : ℕ) :
    ∃ (q : MultiSyncSigRealQ n) (st : MultiSyncSigSimState S n κ), st.bufferedCount = M ∧
      ¬ (((multiSyncSigSim S n rounds cap κ C).handle q).run st).IsQueryBounded (n + M) := by
  classical
  let s : Fin n := ⟨0, hn⟩
  let k : MultiBCSid n := ⟨0, s⟩
  obtain ⟨⟨pk, sk⟩, hkp⟩ := PMF.support_nonempty (S.keyGen κ).eval
  let pkt (m : Fin M) : SyncSignedChain n :=
    let msg := List.replicate m.val true
    ⟨msg, [⟨s, (PMF.support_nonempty (S.sign sk (tagSyncSigMsg k msg)).eval).choose⟩]⟩
  have hcard : (Finset.univ.image pkt).card = M := by
    rw [Finset.card_image_of_injective _ fun _ _ hab => Fin.ext <| by
      simpa [pkt] using congrArg (List.length ∘ SyncSignedChain.msg) hab,
      Finset.card_univ, Fintype.card_fin]
  let net : SyncNetState n (SyncSignedChain n) :=
    { corrupt := C, pks := fun _ => some pk
      injected := Function.update (fun _ => ∅) s (Finset.univ.image pkt) }
  let st : MultiSyncSigSimState S n κ :=
    ⟨⟨fun _ => ⟨pk, sk⟩, fun _ => syncSigKeyBound_ge S hkp⟩, [(k, net)]⟩
  have hbuf : st.bufferedCount = M := by
    simp [MultiSyncSigSimState.bufferedCount, st, net, Function.update_apply, apply_ite Finset.card,
      hcard]
  refine ⟨.inr (.inr (.inr (k, .advanceRound))), st, hbuf, fun hq => ?_⟩
  let pksNow : Fin n → Option (List Bool) := fun j => if j ∉ C then some pk else some pk
  let injs := syncSigVerifiedInjections (taggedWordSig S k) s pksNow 0 net.injected
  have hfilt : (Finset.univ.image pkt).filter (fun sc =>
      sc.verify (taggedWordSig S k) s (fun _ => some pk) 0 = true) = Finset.univ.image pkt :=
    Finset.filter_true_of_mem fun _ hsc => by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hsc
      simpa [SyncSignedChain.verify, taggedWordSig, pkt] using
        S.verify_sign κ pk sk hkp _ _ (PMF.support_nonempty _).choose_spec
  have hinjLen : M ≤ injs.length := by
    simpa only [injs, syncSigVerifiedInjections, List.length_flatMap] using
      List.single_le_sum (fun _ _ => Nat.zero_le _) M <| List.mem_map.mpr
        ⟨s, List.mem_finRange s, by simp [net, pksNow, hfilt, length_sortedFinsetList, hcard]⟩
  obtain ⟨tr1, htr1, hl1⟩ := exists_tr_liftPoll k
  obtain ⟨rs, tr2, htr2, hl2⟩ := exists_tr_mapM_inject k injs tr1
  let sst : SyncSigSimState n := ⟨fun _ => ⟨pk, sk⟩, net⟩
  obtain ⟨full, hfull⟩ := PMF.support_nonempty
    (sampleMissingOutboxes (taggedWordSig S k) s C sst fun _ => ⟨true, ∅⟩).eval
  simp only [multiSyncSigSim, StateT.run, multiSyncSigNetQFits, show k.sid < cap κ from hc,
    decide_true, ↓reduceIte, multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk,
    show st.getSession C k = net by simp [st, MultiSyncSigSimState.getSession, List.lookup],
    syncSigSim, show net.currentRound < rounds from hr, simulate_bind] at hq
  have hle := ProbOracleComp.IsQueryBounded.length_transcript_le
    ((OracleComp.isCostBounded_map_iff _ _ _).mp hq) (dummyMultiIdealOracle n) (show
      ((.inr (.inr (.inr (.advanced true))), sst.advance C pksNow full), (),
        ⟨.inr (k, .advanceRound), .inr (.advanced true)⟩ :: tr2) ∈ _ from by
      rw [runWith_bind]
      refine (PMF.mem_support_bind_iff ..).mpr ⟨((fun _ => ⟨true, ∅⟩), (), tr1), htr1, ?_⟩
      simp only [implies_true, ↓reduceIte, simulate_bind, simulate_mapM, simulate_sample,
        simulate_pure, queryNet, simulate_query, multiSyncSigLiftQuery, multiSyncSigLiftIdealQ,
        runWith_bind, runWith_sample, runWith_query, runWith_pure, OracleComp.withTranscript,
        dummyMultiIdealOracle, PMF.pure_map, PMF.pure_bind, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
      exact ⟨(rs, (), tr2), htr2, (full, (), tr2), ⟨full, hfull, rfl⟩, rfl⟩)
  simp only [List.length_cons] at hle
  omega

/-- No fixed `B` bounds `multiSyncSigSim`'s external queries over all states when `1 ≤ n`,
`1 ≤ rounds`, and `1 ≤ cap κ` (hence `¬ Machine.IsBounded B`). -/
theorem not_isExtQueryBounded_multiSyncSigSim (hn : 1 ≤ n) {rounds : ℕ} (hr : 1 ≤ rounds)
    {cap : ℕ → ℕ} {κ : ℕ} (hc : 1 ≤ cap κ) (B : ℕ) :
    ¬ (multiSyncSigSim S n rounds cap κ C).IsExtQueryBounded B := fun hb => by
  obtain ⟨q, st, -, hnot⟩ := exists_not_isQueryBounded_multiSyncSigSim_handle S C hn hr hc B
  exact hnot ((hb q st).mono (Nat.le_add_left B n))

end Budgets

/-! ### 2. Exact `0`-error regime and boundary realization -/

/-- Exact `0`-error parameter regime for `multiSyncSigProtocol` at session-index cap `c` (covers
`n ≤ 1`; neither `rounds = 1` nor `msgCap = 0` is exact when `∅ ⊂ C ⊂ Finset.univ`, `0 < c`). -/
@[expose] def IsExactMultiSyncSigRegime {n : ℕ} (rounds c : ℕ) (C : Finset (Fin n)) : Prop :=
  rounds = 0 ∨ c = 0 ∨ C = ∅ ∨ C = Finset.univ

/-- Computable decidability instance for `IsExactMultiSyncSigRegime` (exposed by default). -/
instance instDecidableIsExactMultiSyncSigRegime {n : ℕ} (rounds c : ℕ)
    (C : Finset (Fin n)) : Decidable (IsExactMultiSyncSigRegime rounds c C) :=
  inferInstanceAs (Decidable (rounds = 0 ∨ c = 0 ∨ C = ∅ ∨ C = Finset.univ))

/-- For `n ≤ 1` (`n = 0` or `n = 1`), `IsExactMultiSyncSigRegime` holds for every `C`. -/
theorem isExactMultiSyncSigRegime_of_le_one {n : ℕ} (hn : n ≤ 1) (rounds c : ℕ)
    (C : Finset (Fin n)) : IsExactMultiSyncSigRegime rounds c C :=
  (eq_or_ne C ∅).elim (Or.inr ∘ Or.inr ∘ Or.inl) fun hC =>
    match Finset.ne_empty_iff_nonempty.mp hC with
    | ⟨i, hi⟩ => Or.inr (Or.inr (Or.inr (Finset.eq_univ_of_forall fun j =>
        (show j = i from Fin.ext (by omega)) ▸ hi)))

section Security

variable {n : ℕ} {AdvQ AdvR : Type} (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ)
  (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
  (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)

/-- Unconditional `0`-error execution equality on `IsExactMultiSyncSigRegime rounds (cap κ) C`. -/
theorem eval_exec_multiSyncSigProtocol_of_exact {C : Finset (Fin n)} {κ : ℕ}
    (hex : IsExactMultiSyncSigRegime rounds (cap κ) C) (z : List Bool) :
    (exec (multiSyncSigProtocol S n rounds cap msgCap) A C Z κ z).eval =
      (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z κ z).eval := by
  by_cases h0 : rounds = 0 ∨ cap κ = 0
  · rw [exec_eq_exec_dummy, exec_compSim, eval_exec_multiSyncSigReal_eq_joint,
      eval_exec_multiSyncSigIdeal_eq_joint]
    refine PMF.bind_congr_on_support _ _ _ fun keys hk => eq_of_closeTo_zero <|
      (closeTo_multiSyncSigReal_ideal (syncSigKeysOk_of_mem_support hk) _).mono <| le_of_eq <|
        (PMF.toOuterMeasure_apply_eq_zero_iff ..).mpr <|
          Set.disjoint_left.mpr fun ⟨a, s⟩ hm hl => ?_
    have hi := ProbOracleComp.runWith_invariant
      (multiSyncSigFrozenStep S rounds (cap κ) (msgCap κ) C keys)
      (fun st => st.latch = none ∧ ∀ k, (st.sessions k).latch = none)
      (fun q st ⟨hln, hsl⟩ _ st' hs => ?_) _ (multiSyncSigJointInit C) ⟨rfl, fun _ => rfl⟩ a s hm
    · simp [hi.1] at hl
    simp only [multiSyncSigFrozenStep, hln, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      multiSyncSigRealStep, multiSyncSigLiftJointStep] at hs
    have hupd (k : MultiBCSid n) (sq : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
        (hkc : k.sid < cap κ) {y} (hy : y ∈ (syncSigRealStep (taggedWordSig S k) k.sender rounds C
          keys sq (st.sessions k)).support) :
        (st.updateSession k y.2).latch = none ∧
          ∀ k', ((st.updateSession k y.2).sessions k').latch = none := by
      have hr0 : rounds = 0 := h0.resolve_right (by omega)
      obtain ⟨_, -, he⟩ := (PMF.mem_support_map_iff ..).mp hy
      have hnl : y.2.latch = none := by
        rw [← (Prod.mk.inj he).2]
        rcases sq with _ | _ | _ | _ | (_ | _ | _ | _) <;> simp [syncSigNextLatch, hsl k, hr0]
      refine ⟨by simp [MultiSyncSigJointState.updateSession, hln, hnl], fun k' => ?_⟩
      rcases eq_or_ne k' k with rfl | hne <;> simp [MultiSyncSigJointState.updateSession, *]
    rcases q with ⟨_, k, _⟩ | _ | nq <;> dsimp only at hs <;> (try split_ifs at hs with hg) <;>
      try exact (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hs)).2 ▸ ⟨hln, hsl⟩
    · obtain ⟨y, hy, he⟩ := (PMF.mem_support_map_iff ..).mp hs
      exact (Prod.mk.inj he).2 ▸ hupd k _ hg.2.1 hy
    · obtain ⟨y, hy, he⟩ := (PMF.mem_support_map_iff ..).mp hs
      exact (Prod.mk.inj he).2 ▸ hupd _ _ (multiSyncSigNetQFits_sid_lt hg) hy
  · rcases hex with hr | hc | rfl | rfl
    · exact (h0 (.inl hr)).elim
    · exact (h0 (.inr hc)).elim
    · exact eval_exec_multiSyncSigProtocol_of_empty S rounds cap msgCap A Z κ z
    · exact eval_exec_multiSyncSigProtocol_of_univ S rounds cap msgCap A Z κ z

/-- Unconditional `0`-error `Game.IndistinguishableWithin` on `IsExactMultiSyncSigRegime`. -/
theorem multiSyncSig_exact_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → UCTest n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      AdvQ AdvR → Prop)
    (hC : ∀ κ r test, Within κ r test → IsExactMultiSyncSigRegime rounds (cap κ) test.corrupted) :
    Game.IndistinguishableWithin (ucGame (multiSyncSigProtocol S n rounds cap msgCap) A)
      (ucGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A)) Within (fun _ _ => 0) := fun κ r test hW => by
  simp only [ucGame, Game.advantage_self, le_rfl,
    eval_exec_multiSyncSigProtocol_of_exact S rounds cap msgCap A _ (hC κ r test hW)]

/-- Dummy-adversary `0`-error `Game.IndistinguishableWithin` on `IsExactMultiSyncSigRegime`. -/
theorem multiSyncSig_exact_dummy_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → UCTest n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) → Prop)
    (hC : ∀ κ r test, Within κ r test → IsExactMultiSyncSigRegime rounds (cap κ) test.corrupted) :
    Game.IndistinguishableWithin (ucDummyGame (multiSyncSigProtocol S n rounds cap msgCap))
      (ucGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol (multiSyncSigSim S n rounds cap))
      Within (fun _ _ => 0) := fun κ r test hW => by
  have heq := eval_exec_multiSyncSigProtocol_of_exact S rounds cap msgCap (dummyAdversary n _ _)
    test.env (hC κ r test hW) test.aux
  rw [exec_compSim, absorbAdversary_dummy] at heq
  simp only [ucDummyGame, ucGame, heq, Game.advantage_self, le_rfl]

/-- Statistical `UC.Realizes` for `n = 0`, `rounds = 0`, or `∀ κ, cap κ = 0` (no extra coin-call
bound on `S.keyGen`; `multiSyncSigSim` runs on a `1`-call seeded sampler from `S.keyGen_ppt`). -/
theorem multiSyncSig_realizes_of_inactive (h : n = 0 ∨ rounds = 0 ∨ ∀ κ, cap κ = 0) :
    Realizes (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap) := by
  obtain ⟨c, d, evalK, -, hlaw⟩ := S.keyGen_ppt.exists_seeded_evaluator
  let keyGen' (κ : ℕ) : ProbComp (List Bool × List Bool) :=
    evalK κ <$> BitString.uniformBits (c * (κ + 1) ^ d)
  have heval (κ : ℕ) : (keyGen' κ).eval = (S.keyGen κ).eval := by
    simpa [keyGen'] using (hlaw κ).symm
  let S' : WordSignatureScheme :=
    { S with
      keyGen := keyGen'
      keyGen_ppt := S.keyGen_ppt.congr fun κ => (heval κ).symm
      verify_sign := fun κ pk sk hkp => S.verify_sign κ pk sk (heval κ ▸ hkp) }
  have hSim : (multiSyncSigSim S' n rounds cap).PolyBounded (Polynomial.C n) := fun κ C => by
    have hin := h.elim Or.inl fun h' => h'.elim (Or.inr ∘ Or.inr) fun hc => Or.inr (Or.inl (hc κ))
    have hK : OracleComp.IsQueryBounded (S'.keyGen κ) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (BitString.uniformBits_isQueryBounded _)
    refine (isBounded_multiSyncSigSim_of_inactive S' rounds cap κ 1 C hin hK).mono ?_
    simp only [Polynomial.eval_C, mul_one, multiSyncSigSimZeroBound]
    split_ifs <;> omega
  intro _ _ A' _ hA'
  refine ⟨compSim (multiSyncSigSim S' n rounds cap) A', _, compSim_polyBounded hSim hA',
    fun _ => ⟨fun _ => 0, negligible_zero, fun C Z' _ κ z => ?_⟩⟩
  have hex : IsExactMultiSyncSigRegime rounds (cap κ) C := h.elim
    (fun hn => isExactMultiSyncSigRegime_of_le_one (by omega) _ _ C)
    fun h' => h'.elim Or.inl fun hc => Or.inr (Or.inl (hc κ))
  have hkeys : (sampleHonestKeys S n κ C).eval = (sampleHonestKeys S' n κ C).eval :=
    ProbComp.eval_pi_congr fun i => by by_cases hi : i ∈ C <;> simp [hi, S', heval κ]
  have hideal : (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A') C Z' κ z).eval =
      (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S' n rounds cap) A') C Z' κ z).eval := by
    rw [exec_compSim, exec_compSim, eval_exec_multiSyncSigIdeal_eq_joint,
      eval_exec_multiSyncSigIdeal_eq_joint, hkeys]
    rfl
  simp only [advantage, eval_exec_multiSyncSigProtocol_of_exact S rounds cap msgCap A' Z' hex z,
    hideal, Game.advantage_self, le_rfl]

/-! ### 3. Monitored honest-sender unforgeability and conditional EUF-CMA transfer -/

/-- State of the non-interfering per-session honest-sender outer-interface forgery monitor. -/
structure MultiSyncSigWatchState (n : ℕ) : Type where
  /-- Payloads with `signers = [k.sender]` from acked round-`0` `sendRound` by honest `k.sender`. -/
  sent : MultiBCSid n → Finset (List Bool) := fun _ => ∅
  /-- Sticky flag set when an honest `readInbox` sees an unsent honest-sender payload in `k`. -/
  forged : Bool := false

/-- Pure state transition of `multiSyncSigForgeWatch` on one outer query-reply pair `(q, r)`. -/
@[expose] def MultiSyncSigWatchState.step (C : Finset (Fin n))
    (q : (Fin n × MultiSyncSigIn n) ⊕ AdvQ)
    (r : execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR q)
    (w : MultiSyncSigWatchState n) : MultiSyncSigWatchState n := match q, r with
  | .inl (i, (k, .sendRound r chains)), some .ack =>
    if r = 0 ∧ i = k.sender ∧ i ∉ C then
      let ms := (chains.filter fun ch => ch.signers = [k.sender]).image SyncSigChain.msg
      { w with sent := Function.update w.sent k (ms ∪ w.sent k) } else w
  | .inl (i, (k, .readInbox)), some (.inbox _ prev) =>
    { w with forged := w.forged || decide (i ∉ C ∧ k.sender ∉ C ∧ ∃ ch ∈ prev, ch.msg ∉ w.sent k) }
  | _, _ => w

/-- Non-interfering outer-interface monitor forwarding queries/replies while tracking `forged`. -/
@[expose] def multiSyncSigForgeWatch (C : Finset (Fin n)) :
    Machine (execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)
      (execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR) where
  State := MultiSyncSigWatchState n
  init := pure {}
  handle q := fun w => do
    let r ← ProbOracleComp.query (spec := execSpec n _ _ AdvQ AdvR) q
    return (r, w.step C q r)

/-- Environment wrapper running `Z` on unmodified replies and returning the final `forged` bit. -/
@[expose] def multiSyncSigWatchEnv (C : Finset (Fin n)) :
    Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR :=
  fun κ z => (fun y => y.2.forged) <$> (multiSyncSigForgeWatch C).runFrom (Z κ z) {}

/-- Concrete sampled per-session honest-sender unforgeability game for `multiSyncSigProtocol`. -/
@[expose] noncomputable def multiSyncSigForgeGame (C : Finset (Fin n))
    (draw : Computational.Sampler) (κ : ℕ) : Game := Computational.sampled
      (exec (multiSyncSigProtocol S n rounds cap msgCap) A C (multiSyncSigWatchEnv Z C)) draw κ

/-- `multiSyncSigWatchEnv` preserves every `OracleComp.IsCostBounded` budget `1:1`. -/
theorem isCostBounded_multiSyncSigWatchEnv (C : Finset (Fin n))
    (cost : ℕ ⊕ ((Fin n × MultiSyncSigIn n) ⊕ AdvQ) → ℕ) {κ b : ℕ} {z : List Bool}
    (hZ : OracleComp.IsCostBounded cost (Z κ z) b) :
    OracleComp.IsCostBounded cost (multiSyncSigWatchEnv Z C κ z) b := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    OracleComp.IsCostBounded.run_interpret (fun op (w : MultiSyncSigWatchState n) => ?_) hZ {}
  rcases op with k | q
  · change OracleComp.IsCostBounded cost
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run w) (cost (.inl k))
    rw [StateT.run_lift, bind_pure_comp, ProbOracleComp.sample_eq_liftLeft, ProbComp.unifFin,
      OracleComp.liftLeft_query]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (cost := cost) (Sum.inl k))
  · exact (OracleComp.IsCostBounded.query (cost := cost) (.inr q)).bind_pure

private theorem runWith_multiSyncSigWatch_eq {σ α : Type} (C : Finset (Fin n))
    (o : (q : (Fin n × MultiSyncSigIn n) ⊕ AdvQ) →
      StateT σ PMF (execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR q))
    (prog : ProbOracleComp (execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR) α)
    (w : MultiSyncSigWatchState n) (s : σ) :
    runWith o ((multiSyncSigForgeWatch C).runFrom prog w) s =
      (runWith (fun q t => (o q t.2).map fun x => (x.1, t.1.step C q x.1, x.2)) prog (w, s)).map
        fun x => ((x.1, x.2.1), x.2.2) := by
  refine (ProbOracleComp.runWith_run_interpret (inner := (multiSyncSigForgeWatch (AdvQ := AdvQ)
      (AdvR := AdvR) C).handle) o prog w s).trans (congrArg (PMF.map _) (congrArg
      (fun h => runWith h prog (w, s)) ?_))
  funext q ⟨w₀, s₀⟩
  simp only [multiSyncSigForgeWatch, StateT.run, runWith_bind, runWith_query, runWith_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private def SessAuth (sd : Fin n) (C : Finset (Fin n)) (S0 : Finset (List Bool))
    (s : SyncSigWordState n) : Prop := s.corrupt = C ∧ (sd ∉ C → s.signed sd ⊆ S0 ∧
  (∀ i, i ∉ C → ∀ ch ∈ s.outbox i, ch.msg ∈ S0) ∧ (∀ j, ∀ ch ∈ s.injected j, ch.msg ∈ S0) ∧
  (∀ j, ∀ ch ∈ s.prevInbox j, ch.msg ∈ S0))

private theorem sessAuth_step {sd C S0 s} (h : SessAuth (n := n) sd C S0 s) q :
    SessAuth sd C (match q with
      | .inl (i, .sendRound r cs) => if r = 0 ∧ i = sd ∧ i ∉ C then
          (cs.filter fun ch => ch.signers = [sd]).image SyncSigChain.msg ∪ S0 else S0
      | _ => S0) (s.step sd rounds q) := by
  refine ⟨by rcases q with ⟨_, _ | _⟩ | (_ | _ | _) <;> dsimp only [SyncSigWordState.step,
    SyncSigWordState.onInput, SyncSigWordState.onBackdoor] <;> (try split_ifs) <;> exact h.1,
    fun hsd => ?_⟩
  obtain ⟨a, b, c, d⟩ := h.2 hsd
  rcases q with ⟨i, _ | ⟨r, cs⟩⟩ | (_ | ⟨j, ch⟩ | _) <;> dsimp only [SyncSigWordState.step,
    SyncSigWordState.onInput, SyncSigWordState.onBackdoor] <;> try exact ⟨a, b, c, d⟩
  · set S1 := if r = 0 ∧ i = sd ∧ i ∉ C then
      (cs.filter fun ch => ch.signers = [sd]).image SyncSigChain.msg ∪ S0 else S0
    have hm : S0 ⊆ S1 := fun _ hx => by
      by_cases h' : r = 0 ∧ i = sd ∧ i ∉ C <;> simp [S1, h', hsd, hx]
    split_ifs with hg <;> try exact ⟨a.trans hm, fun j hj x hx => hm (b j hj x hx),
      fun j x hx => hm (c j x hx), fun j x hx => hm (d j x hx)⟩
    have hok {x} (hx : x ∈ cs) (hc : s.canSendChain sd i x = true) : x.msg ∈ S1 := by
      by_cases hr0 : s.currentRound = 0 <;> simp only [SyncSigWordState.canSendChain, hr0,
        ↓reduceIte, decide_eq_true_eq] at hc
      · simp only [S1, hg.2.1, hr0, hc.1, hsd, not_false_eq_true, and_self, ↓reduceIte]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, by simp [hx, hc.2], rfl⟩)
      · exact hm (d i ⟨x.msg, x.signers.dropLast⟩ hc.2.2)
    refine ⟨fun m hm' => (eq_or_ne i sd).elim (fun e => (by simpa [e] using hm' : (∃ x, (x ∈ cs ∧
      s.canSendChain sd sd x = true) ∧ x.msg = m) ∨ m ∈ s.signed sd).elim (fun ⟨_, ⟨hx, hc⟩, he⟩ =>
      he ▸ hok hx (e ▸ hc)) (hm <| a ·)) (fun e => hm (a (by simpa [e.symm] using hm'))),
      fun j hj x hx => (eq_or_ne j i).elim (fun e => match (by simpa [e] using hx : x ∈ cs ∧ _)
      with | ⟨h1, h2⟩ => hok h1 h2) (fun e => hm (b j hj x (by simpa [e] using hx))),
      fun j x hx => hm (c j x hx), fun j x hx => hm (d j x hx)⟩
  · split_ifs with hc <;> try exact ⟨a, b, c, d⟩
    exact ⟨a, b, fun j' x hx => (eq_or_ne j' j).elim (fun e => (by simpa [e] using hx :
      x = ch ∨ x ∈ s.injected j).elim (fun hx' => (congrArg (·.msg ∈ S0) hx').mpr (a
      (SyncSigChain.sender_signed_of_isValid hc.2.2 (h.1 ▸ hsd)))) (c j x))
      (fun e => c j' x (by simpa [e] using hx)), d⟩
  · split_ifs <;> try exact ⟨a, b, c, d⟩
    exact ⟨a, fun _ _ _ hm => by simp at hm, fun _ _ hm => by simp at hm, fun j x hx =>
      (Finset.mem_union.mp hx).elim (fun hh => let ⟨p, hp, hxp⟩ := mem_honestOutboxChains_iff.mp hh
        b p (h.1 ▸ hp) x hxp) (c j x)⟩

/-- Against `DolevStrong.fMultiSyncSigWord`, `multiSyncSigWatchEnv` outputs `PMF.pure false` for
every `B` and `C` (no honest-sender hypothesis; covers all sessions and cross-session replay). -/
theorem eval_exec_fMultiSyncSigWord_multiSyncSigWatchEnv (B : ExecAdversary n (MultiSyncSigIn n)
    (SyncSigOut n (List Bool)) (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol B C
      (multiSyncSigWatchEnv Z C) κ z).eval = PMF.pure false := by
  let F := fMultiSyncSigWord n rounds cap msgCap
  let Auth (f : MultiBCSid n → _) s := ∀ k, SessAuth k.sender C (f k) (getSession s k)
  have hup {f s k S' v} (ha : Auth f s) (hv : SessAuth k.sender C S' v) :
      Auth (Function.update f k S') { s with sessions := upsertAssoc k v s.sessions } := fun k' =>
    (eq_or_ne k' k).elim (fun e => by simpa [e, getSession, lookup_upsertAssoc] using hv)
      (fun e => by simpa [e, getSession, lookup_upsertAssoc] using ha k')
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ =>
    Probability.PMF.map_eq_pure_iff.mpr fun ⟨b, _⟩ hm => ?_
  rw [multiSyncSigWatchEnv, Machine.closeEval_runFrom_map, Machine.closeEval_runFrom,
    runWith_multiSyncSigWatch_eq] at hm
  simp only [multiSyncSigForgeWatch, PMF.mem_support_map_iff] at hm
  obtain ⟨_, ⟨⟨a, w', st'⟩, hs, rfl⟩, he⟩ := hm
  refine (Prod.mk.inj he).1 ▸ (ProbOracleComp.runWith_invariant _
    (fun t : MultiSyncSigWatchState n × (execMachine F.toProtocol B κ C).State =>
      t.1.forged = false ∧ Auth t.1.sent t.2.2)
    (fun q ⟨w, _, sF⟩ ⟨hf, ha⟩ _ _ h => ?_) (Z κ z) ({}, st₀) ⟨rfl, fun _ => by simp [SessAuth,
      mem_support_execMachine_ideal_init_of_pure (F := F) rfl hst₀, MultiSyncSigWordState.init,
      getSession, SyncSigWordState.prevInbox]⟩ a (w', st') hs).1
  obtain ⟨⟨r0, st1⟩, h1, he1⟩ := (PMF.mem_support_map_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he1
  rcases q with ⟨i, k, x⟩ | _
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp h1)
      cases x <;> exact ⟨hf, ha⟩
    · let u := onInput rounds i (k, x) sF
      rw [execMachine_ideal_handle_inl_of_pure F B κ C hi _ _ (r := u.1) (s' := u.2) rfl] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp h1)
      dsimp only [u, onInput]
      split_ifs <;> try (cases x <;> exact ⟨hf, ha⟩)
      cases x with
      | readInbox =>
        simp only [SyncSigWordState.onInput, MultiSyncSigWatchState.step, show w.forged = false from
          hf, Bool.false_or, decide_eq_false_iff_not, not_and, not_exists]
        exact ⟨fun _ hsd ch hch => by split_ifs at hch <;>
          first | simp at hch | exact not_not.mpr (((ha k).2 hsd).2.2.2 i ch hch),
          by simpa using hup ha (ha k)⟩
      | sendRound r cs =>
        have t := hup ha (sessAuth_step rounds (ha k) (.inl (i, .sendRound r cs)))
        dsimp only [SyncSigWordState.step, SyncSigWordState.onInput] at t ⊢
        split_ifs at t ⊢ <;> dsimp only [MultiSyncSigWatchState.step] <;> split_ifs <;>
          exact ⟨hf, by simpa using t⟩
  · obtain ⟨_, hz, e2⟩ := (Machine.mem_support_closeEval_map ..).mp (execMachine_handle_inr .. ▸ h1)
    refine ⟨hf, (Prod.mk.inj e2).2 ▸ corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom
      F κ C (Auth w.sent) (fun i ⟨k, x⟩ s hi h _ hm => ?_) (fun ⟨k, bq⟩ s h _ hm => ?_) _ ha hz⟩
    all_goals cases (PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hm)
    all_goals dsimp only [F, fMultiSyncSigWord, onInput, onBackdoor]
    all_goals split_ifs <;> try exact h
    · have t := hup h (sessAuth_step rounds (h k) (.inl (i, x)))
      cases x <;> simpa [SyncSigWordState.step, hi] using t
    · simpa [SyncSigWordState.step] using hup h (sessAuth_step rounds (h k) (.inr bq))

private theorem runWith_multiSyncSigWatch_map_snd {σ : Type} (C : Finset (Fin n))
    (o : (q : (Fin n × MultiSyncSigIn n) ⊕ AdvQ) →
      StateT σ PMF (execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR q))
    (p : ProbOracleComp (execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR) Bool)
    (s : σ) : (runWith o ((fun y => y.2.forged) <$> (multiSyncSigForgeWatch C).runFrom p {})
      s).map Prod.snd = (runWith o p s).map Prod.snd := by
  have hws := congrArg (PMF.map Prod.snd) (ProbOracleComp.runWith_map_state
    (fun q (t : MultiSyncSigWatchState n × σ) =>
      (o q t.2).map fun x => (x.1, t.1.step C q x.1, x.2))
    o Prod.snd (fun q ⟨w, _⟩ => (PMF.map_comp _ _ _).trans <| by
      rw [show (fun x : _ × MultiSyncSigWatchState n × σ => (x.1, x.2.2)) ∘
          (fun x => (x.1, w.step C q x.1, x.2)) = id from rfl, PMF.map_id]) p ({}, s))
  rw [map_eq_pure_bind, runWith_bind o, PMF.map_bind]
  simp only [runWith_pure, PMF.pure_map]
  refine (congrArg (fun q => q.bind fun a => PMF.pure a.2)
    (runWith_multiSyncSigWatch_eq C o p {} s)).trans ?_
  exact (PMF.bind_map _ _ _).trans <| (PMF.bind_pure_comp _ _).trans <| by
    simpa only [PMF.map_comp, Function.comp_def] using hws

private theorem eval_eufCmaGame_multiSyncSigForger_watch (C : Finset (Fin n))
    (draw : Computational.Sampler) (κ : ℕ) :
    (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C
        (absorbAdversary C A (multiSyncSigWatchEnv Z C)) draw) κ).eval =
      (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C
        (absorbAdversary C A Z) draw) κ).eval := by
  have hat (target : Fin n) (sk : List Bool) (s0 : MultiSyncSigForgeState n) (z : List Bool) :
      let M := multiSyncSigForgeMachine S n rounds (cap κ) (msgCap κ) C target
      (runWith (signStep S sk) (M.runFrom (absorbAdversary C A (multiSyncSigWatchEnv Z C) κ z) s0)
          []).map (fun x => (x.1.2.latch, x.2)) =
        (runWith (signStep S sk) (M.runFrom (absorbAdversary C A Z κ z) s0) []).map
          (fun x => (x.1.2.latch, x.2)) := by
    intro M
    let L := liftAdversary (n := n) (In := MultiSyncSigIn n)
      (Out := SyncSigOut n (List Bool)) (A κ C)
    let F q (t : M.State × List (List Bool)) :=
      (runWith (signStep S sk) ((M.handle q).run t.1) t.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    let oA q (t : L.State × M.State × List (List Bool)) :=
      (runWith F ((L.handle q).run t.1) t.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    have hc (prog : ProbOracleComp _ Bool) :
        (runWith (signStep S sk) (M.runFrom (L.link prog) s0) []).map
          (fun x => (MultiSyncSigForgeState.latch x.1.2, x.2)) =
        (A κ C).init.eval.bind fun sA => ((runWith oA prog (sA, (s0, []))).map Prod.snd).map
          fun u => (MultiSyncSigForgeState.latch u.2.1, u.2.2) := by
      refine (congrArg (PMF.map fun x => (MultiSyncSigForgeState.latch x.1.2, x.2))
        (ProbOracleComp.runWith_run_interpret (inner := M.handle) (signStep S sk) (L.link prog)
          s0 [])).trans ?_
      rw [PMF.map_comp, Machine.link, runWith_bind F, runWith_sample, PMF.map_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun sA => ?_)
      dsimp only [Function.comp_def]
      rw [runWith_map, PMF.map_comp]
      exact (congrArg (PMF.map _) (ProbOracleComp.runWith_run_interpret (inner := L.handle) F prog
        sA (s0, []))).trans (by simp [PMF.map_comp, Function.comp_def, oA])
    rw [absorbAdversary, absorbAdversary, hc, hc]
    exact congrArg (PMF.bind _) (funext fun sA => congrArg (PMF.map _)
      (runWith_multiSyncSigWatch_map_snd C oA (Z κ z) (sA, (s0, []))))
  rw [eval_eufCmaGame_eq, eval_eufCmaGame_eq]
  refine congrArg (PMF.bind _) (funext fun kp => congrArg (PMF.map _) ?_)
  dsimp only [multiSyncSigForger]
  cases honestSignersList C with
  | nil => rfl
  | cons d tl =>
    simp only [multiSyncSigForgerAt, runWith_norm, rhl_inline]
    refine congrArg (PMF.bind _) (funext fun idx => congrArg (PMF.bind _) (funext fun z =>
      congrArg (PMF.bind _) (funext fun keys => ?_)))
    let tgt := (d :: tl).getD idx.val d
    have hmap := congrArg (PMF.map fun y : Option (MultiSyncSigLatch n) × List (List Bool) =>
      (match y.1 with
        | some l => if l.forgery.signer = tgt then
            (tagSyncSigMsg l.session l.forgery.msg, l.forgery.sig) else ([], [])
        | none => ([], []), y.2))
      (hat tgt kp.2 { keys := Function.update keys tgt ⟨kp.1, []⟩ } z)
    rwa [PMF.map_comp, PMF.map_comp] at hmap

/-- Concrete `(n - C.card)`-loss honest-sender unforgeability bound for `multiSyncSigProtocol` (no
`cap` factor), reducing to `multiSyncSigForger` on unmodified `Z`. -/
theorem succProbability_multiSyncSigForgeGame_le (C : Finset (Fin n))
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.succProbability (multiSyncSigForgeGame S rounds cap msgCap A Z C draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) * Game.succProbability
        (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C
          (absorbAdversary C A Z) draw) κ).eval := by
  have hideal : Computational.sampled (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (compSim (multiSyncSigSim S n rounds cap) A) C (multiSyncSigWatchEnv Z C)) draw κ =
      PMF.pure false := by
    simp only [Computational.sampled, eval_exec_fMultiSyncSigWord_multiSyncSigWatchEnv,
      PMF.bind_const]
  have hadv := advantage_multiSyncSigProtocol_le_eufCma S rounds cap msgCap A C
    (multiSyncSigWatchEnv Z C) draw κ
  rwa [hideal, eval_eufCmaGame_multiSyncSigForger_watch, Game.advantage_pure_false] at hadv

/-- Exact `PMF.pure false` law for `multiSyncSigForgeGame` on `IsExactMultiSyncSigRegime`. -/
theorem eval_multiSyncSigForgeGame_of_exact {C : Finset (Fin n)} {κ : ℕ}
    (hex : IsExactMultiSyncSigRegime rounds (cap κ) C) (draw : Computational.Sampler) :
    multiSyncSigForgeGame S rounds cap msgCap A Z C draw κ = PMF.pure false := by
  simp only [multiSyncSigForgeGame, Computational.sampled]
  exact (congrArg (PMF.bind _) (funext fun z =>
    (eval_exec_multiSyncSigProtocol_of_exact S rounds cap msgCap A _ hex z).trans
      (eval_exec_fMultiSyncSigWord_multiSyncSigWatchEnv rounds cap msgCap Z _ C κ z))).trans
    (PMF.bind_const _ _)

/-- **Conditional algebraic transfer helper (`#5285`, `#5293`, `#10521`, not a standalone
computational theorem):** lifts EUF-CMA `Game.SuccWithin` to `ucGame`
`Game.IndistinguishableWithin` across all `test.corrupted`, assuming explicit `hMap` outside
`IsExactMultiSyncSigRegime`. Error is `0` if `n ≤ 1 ∨ rounds = 0 ∨ cap κ = 0`, else
`(n - 1) * εF κ (mapRes κ r)` (`C = ∅` is exact; no `cap` factor; for fixed-`C` sampled
`(n - C.card)` loss see `advantage_multiSyncSigProtocol_le_eufCma`). For `εF < 1`, `WithinF` must
restrict forgers computationally and avoid asymptotic `IsOraclePPT` or unbounded halting time. -/
theorem multiSyncSig_indistinguishableWithin_of_eufCma_of_reduction_within {UCRes FRes : Type*}
    {WithinUC : ℕ → UCRes → UCTest n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      AdvQ AdvR → Prop}
    {WithinF : ℕ → FRes → Forger → Prop} {εF : ℕ → FRes → ℝ≥0} (mapRes : ℕ → UCRes → FRes)
    (hEUF : Game.SuccWithin (fun f κ => (S.eufCmaGame f κ).eval) WithinF εF)
    (hMap : ∀ κ r test, WithinUC κ r test →
      ¬ IsExactMultiSyncSigRegime rounds (cap κ) test.corrupted →
      WithinF κ (mapRes κ r) (multiSyncSigForger S n rounds cap msgCap test.corrupted
        (absorbAdversary test.corrupted A test.env) (fun _ => pure test.aux))) :
    Game.IndistinguishableWithin (ucGame (multiSyncSigProtocol S n rounds cap msgCap) A)
      (ucGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A)) WithinUC
      (fun κ r => if n ≤ 1 ∨ rounds = 0 ∨ cap κ = 0 then 0
        else ((n - 1 : ℕ) : ℝ≥0) * εF κ (mapRes κ r)) := fun κ r test hW => by
  dsimp only [ucGame]
  by_cases hex : IsExactMultiSyncSigRegime rounds (cap κ) test.corrupted
  · simp only [eval_exec_multiSyncSigProtocol_of_exact S rounds cap msgCap A test.env hex,
      Game.advantage_self, zero_le]
  · have hne := Finset.ne_empty_iff_nonempty.mp fun h => hex (Or.inr (Or.inr (Or.inl h)))
    have hnot : ¬ (n ≤ 1 ∨ rounds = 0 ∨ cap κ = 0) := fun h => hex (h.elim
      (fun hn => isExactMultiSyncSigRegime_of_le_one hn _ _ _)
      fun h' => h'.elim Or.inl (Or.inr ∘ Or.inl))
    simp only [hnot, ↓reduceIte]
    exact (ucAdvantage_multiSyncSigProtocol_le_eufCma S rounds cap msgCap A test.corrupted test.env
      κ test.aux).trans (mul_le_mul'
        (Nat.cast_le.mpr (Nat.sub_le_sub_left (Finset.one_le_card.mpr hne) n))
        (hEUF κ (mapRes κ r) _ (hMap κ r test hW hex)))

end Security

/-! ### 4. Sharp concrete separations for key-only forgery -/

/-- Deterministic `(n - C.card + 4)`-call, zero-coin key-only forgery distinguisher for `k`. -/
@[expose] def multiSyncSigSenderForgeEnv (n : ℕ) (k : MultiBCSid n) (C : Finset (Fin n))
    (forge : ℕ → List Bool → List Bool × List Bool) :
    Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) :=
  multiSyncSigWatchEnv (fun κ _ => do
    let _ ← (honestSignersList C).mapM fun i => queryParty i (k, .sendRound 0 ∅)
    let r ← queryAdv (.inr (.inr (.inr (k, .inspectKey k.sender))))
    match r with
    | .inr (.inr (.inr (.key (some pk)))) =>
      let p := forge κ pk
      let _ ← queryAdv (.inr (.inr (.inr (k, .inject k.sender ⟨p.1, [⟨k.sender, p.2⟩]⟩))))
      let _ ← queryAdv (.inr (.inr (.inr (k, .advanceRound))))
      let _ ← queryParty k.sender (k, .readInbox)
      return true
    | _ => return false) C

/-- Total-call budget `n - C.card + 4` for `multiSyncSigSenderForgeEnv` (zero private coins). -/
theorem ucWithinCalls_multiSyncSigSenderForgeEnv {n : ℕ} (k : MultiBCSid n) (C : Finset (Fin n))
    (forge : ℕ → List Bool → List Bool × List Bool) (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ (n - C.card + 4) ⟨C, multiSyncSigSenderForgeEnv n k C forge, z⟩ := by
  dsimp only [ucWithinCalls, multiSyncSigSenderForgeEnv]
  refine isCostBounded_multiSyncSigWatchEnv _ C (fun _ => 1) ?_
  have hmap : OracleComp.IsQueryBounded ((honestSignersList C).mapM fun i =>
      queryParty (Out := SyncSigOut n (List Bool)) (AdvQ := MultiSyncSigRealQ n)
        (AdvR := SyncSigRealR n) i (k, SyncSigIn.sendRound 0 ∅)) (n - C.card) :=
    (OracleComp.IsCostBounded.mapM fun i _ => OracleComp.IsCostBounded.query
      (spec := probOracleSpec (MultiSyncSigExecSpec n))
      (.inr (.inl (i, (k, .sendRound 0 ∅))))).mono (by rw [length_honestSignersList C, mul_one])
  refine (hmap.bind fun _ => (OracleComp.IsCostBounded.query _).bind (m := 3) fun r => ?_).mono
    (by omega)
  rcases r with _ | _ | _ | ((_ | _) | _ | _ | _) <;> try exact .pure _ _
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind_pure

section Separations

variable {n rounds : ℕ} (S : WordSignatureScheme) {cap : ℕ → ℕ} (msgCap : ℕ → ℕ)
  (Sim : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool)) (MultiSyncSigRealQ n) (SyncSigRealR n))

private theorem runWith_multi_sendEmpty {c : ℕ} (mc : ℕ) (hr : 1 ≤ rounds) {k : MultiBCSid n}
    (hk : k.sid < c) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) (l : List (Fin n)) :
    let mk (d : Finset (Fin n)) : SyncNetState n (SyncSignedChain n) :=
      { corrupt := C, pks := fun j => if j ∈ d then some (keys j).pk else none
        ready := fun j => decide (j ∈ d) }
    ∀ d (s : MultiSyncSigJointState n), l.Nodup → (∀ i ∈ l, i ∉ C ∧ i ∉ d) →
      (s.sessions k).net = mk d → ∃ s', (s'.sessions k).net = mk (d ∪ l.toFinset) ∧
        runWith (fun q (t : MultiSyncSigWatchState n × _) => (multiSyncSigRealStep S rounds c mc C
          keys q t.2).map fun x => (x.1, t.1.step C q x.1, x.2))
          (l.mapM fun i => queryParty i (k, .sendRound 0 ∅)) ({}, s) =
        PMF.pure (List.replicate l.length (some .ack), ({}, s')) := by
  induction l with
  | nil => exact fun d s _ _ hs => ⟨s, by simpa using hs, by simp [runWith_pure]⟩
  | cons i is ih =>
    intro mk d s hnd hall hs
    obtain ⟨⟨hni, hnd'⟩, hiC, hid⟩ := And.intro (List.nodup_cons.mp hnd) (hall i List.mem_cons_self)
    obtain ⟨s1, he1, hs1⟩ : ∃ s1, multiSyncSigRealStep S rounds c mc C keys
        (.inl (i, (k, .sendRound 0 ∅))) s = PMF.pure (some .ack, s1) ∧
        (s1.sessions k).net = mk (insert i d) := by
      simp only [multiSyncSigRealStep, multiSyncSigLiftJointStep, syncSigRealStep, syncSigInFits,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, decide_true, hiC, hk, hs, mk, hid,
        decide_false, show 0 < rounds from hr, not_false_eq_true, and_self, ↓reduceIte,
        syncSigRoutedProtoStep, syncSigProtocolStep, signRoundBatch_empty, map_pure,
        ProbComp.eval_pure, PMF.pure_map, Option.map_some, filterSyncSigOut]
      refine ⟨_, rfl, ?_⟩
      simp only [MultiSyncSigJointState.updateSession, Function.update_self, SyncNetState.onInput,
        SyncNetState.registerKey, hiC, hid, not_false_eq_true, ↓reduceIte, decide_false,
        show 0 < rounds from hr, and_self, Function.update_eq_self]
      congr 1 <;> exact funext fun j => by by_cases hji : j = i <;> simp [hji]
    obtain ⟨s', hs', hrun⟩ := ih (insert i d) s1 hnd' (fun j hj => ⟨(hall j (.tail _ hj)).1,
      by simp [show j ≠ i from fun e => hni (e ▸ hj), (hall j (.tail _ hj)).2]⟩) hs1
    refine ⟨s', by simpa [mk, Finset.insert_union, Finset.union_insert] using hs', ?_⟩
    simp only [List.mapM_cons, runWith_bind, runWith_pure, queryParty, runWith_query] at hrun ⊢
    simpa [he1, MultiSyncSigWatchState.step, List.replicate_succ] using
      congrArg (fun p => p.bind fun x => PMF.pure (some SyncSigOut.ack :: x.1, x.2)) hrun

/-- Exact key-only forgery advantage of `multiSyncSigSenderForgeEnv` in session `k` against every
simulator `Sim`, accounting for `tagSyncSigMsg k` and `msgCap κ` (`[]` passes at `msgCap κ = 0`). -/
theorem advantage_multiSyncSigSenderForgeEnv_eq {k : MultiBCSid n} (hr : 1 ≤ rounds) {κ : ℕ}
    (hk : k.sid < cap κ) {C : Finset (Fin n)} (hs : k.sender ∉ C) (hne : C.Nonempty)
    (forge : ℕ → List Bool → List Bool × List Bool) (z : List Bool) :
    Game.advantage (ucDummyGame (multiSyncSigProtocol S n rounds cap msgCap)
        ⟨C, multiSyncSigSenderForgeEnv n k C forge, z⟩ κ)
      (ucGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol Sim
        ⟨C, multiSyncSigSenderForgeEnv n k C forge, z⟩ κ) =
      Game.succProbability ((S.keyGen κ).eval.map fun kp =>
        decide ((forge κ kp.1).1.length ≤ msgCap κ) &&
          S.verify kp.1 (tagSyncSigMsg k (forge κ kp.1).1) (forge κ kp.1).2) := by
  simp only [ucDummyGame, ucGame, multiSyncSigSenderForgeEnv,
    eval_exec_fMultiSyncSigWord_multiSyncSigWatchEnv, Game.advantage_pure_false]
  let win (pk : List Bool) : Bool := decide ((forge κ pk).1.length ≤ msgCap κ) &&
    S.verify pk (tagSyncSigMsg k (forge κ pk).1) (forge κ pk).2
  have hres := ProbComp.eval_bind_pi_update (fun i : Fin n => if i ∈ C then pure ⟨[], []⟩
    else (fun p => (⟨p.1, p.2⟩ : SyncSigKeyPair)) <$> S.keyGen κ) k.sender
  have hkey : (sampleHonestKeys S n κ C).eval.bind (fun ks => PMF.pure (win (ks k.sender).pk)) =
      (S.keyGen κ).eval.map fun kp => win kp.1 := by
    rw [show (sampleHonestKeys S n κ C).eval = _ from hres.symm]
    simp [hs, PMF.bind_bind, Function.comp_def, PMF.bind_const, PMF.map]
  refine congrArg Game.succProbability ((eval_exec_multiSyncSigReal_eq_joint ..).trans <|
    (congrArg (PMF.bind _) (funext fun keys => ?_)).trans hkey)
  let step := multiSyncSigRealStep S rounds (cap κ) (msgCap κ) C keys
  let wstep q (t : MultiSyncSigWatchState n × MultiSyncSigJointState n) :=
    (step q t.2).map fun x => (x.1, t.1.step C q x.1, x.2)
  refine (congrArg (PMF.map Prod.fst) ((runWith_map ..).trans (congrArg (PMF.map _)
    (runWith_multiSyncSigWatch_eq C step _ {} (multiSyncSigJointInit C))))).trans <|
    (congrArg (PMF.map Prod.fst) (PMF.map_comp _ _ _)).trans <| (PMF.map_comp _ _ _).trans ?_
  have hb q (s : MultiSyncSigJointState n) r (h : ((s.sessions k).net.onBackdoor rounds q).1 = r) :
      ∃ s', step (.inr (.inr (.inr (.inr (k, q))))) s = PMF.pure (.inr (.inr (.inr r)), s') ∧
        (s'.sessions k).net = ((s.sessions k).net.onBackdoor rounds q).2 := by
    simp only [step, multiSyncSigRealStep, multiSyncSigLiftJointStep, multiSyncSigNetQFits, hk,
      decide_true, ↓reduceIte, multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk, syncSigRealStep, ← h,
      syncSigRoutedProtoStep, syncSigProtocolStep, routedPure, map_pure, ProbComp.eval_pure,
      PMF.pure_map]
    exact ⟨_, rfl, by simp [MultiSyncSigJointState.updateSession]⟩
  obtain ⟨s1, hs1, e1⟩ := runWith_multi_sendEmpty S (msgCap κ) hr hk C keys (honestSignersList C) ∅
    (multiSyncSigJointInit C) (nodup_honestSignersList C) (fun _ h =>
      ⟨mem_honestSignersList.mp h, by simp⟩) (by simp [multiSyncSigJointInit, syncSigJointInit])
  have hr0 : 0 < rounds := hr
  let p := forge κ (keys k.sender).pk
  obtain ⟨s2, e2, hs2⟩ := hb (.inspectKey k.sender) s1 (.key (some (keys k.sender).pk))
    (by simp [hs1, SyncNetState.onBackdoor, mem_honestSignersList, hs])
  obtain ⟨s3, e3, hs3⟩ := hb (.inject k.sender ⟨p.1, [⟨k.sender, p.2⟩]⟩) s2 (.injected true)
    (by simp [hs2, hs1, SyncNetState.onBackdoor, hne, hr0])
  obtain ⟨s4, e4, hs4⟩ := hb .advanceRound s3 (.advanced true)
    (by simp [hs3, hs2, hs1, SyncNetState.onBackdoor, hne, hr0, mem_honestSignersList])
  change (runWith wstep _ _).map _ = _
  rw [runWith_bind, e1, PMF.pure_bind]
  simp only [wstep, queryAdv, queryParty, runWith_bind, runWith_query, e2, e3, e4, PMF.pure_map,
    PMF.pure_bind, MultiSyncSigWatchState.step, p]
  simp only [step, multiSyncSigRealStep, multiSyncSigLiftJointStep, syncSigRealStep,
    syncSigRoutedProtoStep, syncSigProtocolStep, syncSigInFits, hs, not_false_eq_true, hk,
    and_self, ↓reduceIte, map_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    Option.map_some, runWith_pure, Function.comp_apply]
  refine congrArg PMF.pure ((Bool.eq_iff_iff.mpr ?_).trans (Bool.and_comm _ _))
  dsimp only [Function.comp, Prod.map]
  simp only [hs3, hs2, hs1, SyncNetState.onBackdoor, hne, hr0, and_self, ↓reduceIte,
    Finset.empty_union, List.mem_toFinset, mem_honestSignersList, decide_eq_true_eq, imp_self,
    implies_true] at hs4
  simp only [filterSyncSigOut, verifiedInbox, hs4, Bool.false_or, decide_eq_true_eq, Nat.zero_add,
    Nat.one_ne_zero, ↓reduceIte, Finset.mem_filter, Finset.mem_image]
  simp [SyncNetState.prevInbox, honestOutboxPkts, SyncSignedChain.verify, SyncSignedChain.toChain,
    taggedWordSig, p, hs]

/-- Fixed-`C` converse to `multiSyncSig_exact_dummy_indistinguishableWithin`: outside
`IsExactMultiSyncSigRegime`, no `Sim` achieves `ε κ q < 1` under `ucWithinCalls` at `C` and
`q ≥ n - C.card + 4`, for any `S` and `msgCap` (including `msgCap κ = 0`, forging `[]`). -/
theorem not_multiSyncSig_indistinguishableWithin_of_not_exact {C : Finset (Fin n)} {κ q : ℕ}
    (hnot : ¬ IsExactMultiSyncSigRegime rounds (cap κ) C)
    {ε : ℕ → ℕ → ℝ≥0} (hq : n - C.card + 4 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (multiSyncSigProtocol S n rounds cap msgCap))
        (ucGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol Sim)
        (fun κ' q' test => test.corrupted = C ∧ ucWithinCalls κ' q' test) ε := by
  classical
  have hr : 1 ≤ rounds := Nat.pos_of_ne_zero fun h => hnot (Or.inl h)
  have hc : 0 < cap κ := Nat.pos_of_ne_zero fun h => hnot (Or.inr (Or.inl h))
  have hne := Finset.ne_empty_iff_nonempty.mp fun h => hnot (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨s, hs⟩ := not_forall.mp fun h =>
    hnot (Or.inr (Or.inr (Or.inr (Finset.eq_univ_of_forall h))))
  let k : MultiBCSid n := ⟨0, s⟩
  let forge : ℕ → List Bool → List Bool × List Bool := fun _ pk =>
    ([], if h : ∃ sig, S.verify pk (tagSyncSigMsg k []) sig = true then h.choose else [])
  refine Game.IndistinguishableWithin.not_of_lt κ q
    ⟨C, multiSyncSigSenderForgeEnv n k C forge, []⟩
    ⟨rfl, (ucWithinCalls_multiSyncSigSenderForgeEnv k C forge κ []).mono hq⟩ ?_
  rw [advantage_multiSyncSigSenderForgeEnv_eq S msgCap Sim hr hc hs hne]
  refine hε.trans_eq (Game.succProbability_eq_one_iff.mpr <|
    Probability.PMF.map_eq_pure_iff.mpr fun ⟨pk, sk⟩ hkp => ?_).symm
  obtain ⟨sig, hsig⟩ := PMF.support_nonempty (S.sign sk (tagSyncSigMsg k [])).eval
  have hex : ∃ sg, S.verify pk (tagSyncSigMsg k []) sg = true :=
    ⟨sig, S.verify_sign κ pk sk hkp _ sig hsig⟩
  simpa [forge, hex] using hex.choose_spec

/-- Statistical impossibility under `ucWithinCalls` when `2 ≤ n`, `1 ≤ rounds`, and `1 ≤ cap κ`:
no `Sim` achieves `ε κ q < 1` at `q ≥ 5`, for any `S` and `msgCap` (via `Finset.univ.erase 0`). -/
theorem not_multiSyncSig_indistinguishableWithin (hn : 2 ≤ n) (hr : 1 ≤ rounds)
    {ε : ℕ → ℕ → ℝ≥0} {κ q : ℕ} (hc : 1 ≤ cap κ) (hq : 5 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (multiSyncSigProtocol S n rounds cap msgCap))
        (ucGame (fMultiSyncSigWord n rounds cap msgCap).toProtocol Sim) ucWithinCalls ε := by
  let s : Fin n := ⟨0, by omega⟩
  let C : Finset (Fin n) := Finset.univ.erase s
  have hnot : ¬ IsExactMultiSyncSigRegime rounds (cap κ) C := by
    rintro (h | h | h | h) <;> try omega
    · have hcC : (⟨1, by omega⟩ : Fin n) ∈ C :=
        Finset.mem_erase.mpr ⟨by simp [s], Finset.mem_univ _⟩
      exact Finset.notMem_empty _ (h ▸ hcC)
    · exact Finset.notMem_erase s Finset.univ (show s ∈ C from h.symm ▸ Finset.mem_univ s)
  have hcard : C.card = n - 1 := by simp [C]
  exact fun hind => not_multiSyncSig_indistinguishableWithin_of_not_exact S msgCap Sim hnot
    (by omega) hε (hind.of_within (fun _ q' => q') fun _ _ _ ht => ht.2)

/-- No `WordSignatureScheme` statistically realizes `DolevStrong.fMultiSyncSigWord` under
call-bounded `UC.Realizes` when `2 ≤ n`, `1 ≤ rounds`, and `0 < cap κ` infinitely often. -/
theorem not_multiSyncSig_realizes (hn : 2 ≤ n) (hr : 1 ≤ rounds)
    (hcap : ∃ᶠ κ in Filter.atTop, 0 < cap κ) :
    ¬ Realizes (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap) := fun hreal => by
  obtain ⟨Sim', _, _, hneg⟩ := hreal _ _ (dummyAdversary n _ _) 1 (dummyAdversary_polyBounded n _ _)
  obtain ⟨ε, hεneg, hεbd⟩ := hneg (Polynomial.C 5)
  refine not_negligible_of_frequently_ge (c := 1) one_ne_zero (hcap.mono fun κ hc => ?_) hεneg
  by_contra hlt
  refine not_multiSyncSig_indistinguishableWithin S msgCap Sim' hn hr
    (ε := fun k q' => if q' = 5 then ε k else 1) (κ := κ) (q := 5) hc le_rfl
    (by simpa using not_le.mp hlt) fun k q' test ht => ?_
  dsimp only
  split_ifs with hq
  · exact hεbd test.corrupted (fun _ _ => test.env k test.aux)
      (fun _ _ => by simpa [ucWithinCalls, Polynomial.eval_C, hq] using ht) k test.aux
  · exact Game.advantage_le_one _ _

end Separations

/-! ### 5. Inline boundary, non-vacuity, and separation witnesses -/

private def aaSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (Turing.MultiTapeTM.ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := (Turing.MultiTapeTM.ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := Turing.MultiTapeTM.ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

private example :
    let z : ℕ → ℕ := fun _ => 0
    (multiSyncSigHybrid aaSig 2 1 z 0 .univ).IsExtQueryBounded 0 ∧
      (multiSyncSigHybrid aaSig 2 0 z 0 {0}).IsExtQueryBounded 1 ∧
      ¬ (multiSyncSigHybrid aaSig 2 0 z 0 {0}).IsExtQueryBounded 0 ∧
      (multiSyncSigHybrid aaSig 2 1 z 0 {0}).IsExtQueryBounded 3 ∧
      ¬ (multiSyncSigHybrid aaSig 2 1 z 0 {0}).IsExtQueryBounded 2 ∧
      (multiSyncSigProtocol aaSig 2 1 (fun _ => 1) z 0 {0}).IsExtQueryBounded 0 := by
  have hne : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ Finset.univ := by decide
  exact ⟨by simpa using isExtQueryBounded_multiSyncSigHybrid aaSig 1 _ 0 (Finset.univ : Finset _),
    by simpa [hne] using isExtQueryBounded_multiSyncSigHybrid aaSig 0 _ 0 ({0} : Finset (Fin 2)),
    not_isExtQueryBounded_multiSyncSigHybrid_zero aaSig 0 _ 0 hne,
    by simpa [hne] using isExtQueryBounded_multiSyncSigHybrid aaSig 1 _ 0 ({0} : Finset (Fin 2)),
    not_isExtQueryBounded_multiSyncSigHybrid_two aaSig _ 0 le_rfl hne,
    isExtQueryBounded_multiSyncSigProtocol aaSig 1 _ _ 0 {0}⟩

private example (B : ℕ) :
    let c1 : ℕ → ℕ := fun _ => 1
    (multiSyncSigSim aaSig 0 1 c1 0 ∅).IsBounded 0 ∧
      (multiSyncSigSim aaSig 2 1 (fun _ => 0) 0 {0}).IsBounded 0 ∧
      (multiSyncSigSim aaSig 2 0 c1 0 ∅).IsExtQueryBounded 1 ∧
      ¬ (multiSyncSigSim aaSig 2 0 c1 0 ∅).IsExtQueryBounded 0 ∧
      (multiSyncSigSim aaSig 2 0 c1 0 {0}).IsExtQueryBounded 2 ∧
      ¬ (multiSyncSigSim aaSig 2 0 c1 0 {0}).IsExtQueryBounded 1 ∧
      ¬ (multiSyncSigSim aaSig 2 1 c1 0 {0}).IsExtQueryBounded B := by
  intro c1
  have hK : OracleComp.IsQueryBounded (aaSig.keyGen 0) 0 := .pure _ 0
  have hb := @isBounded_multiSyncSigSim_of_inactive aaSig
  have he := @isExtQueryBounded_multiSyncSigSim_of_inactive aaSig 2 0 c1 0
  have hn := @not_isExtQueryBounded_multiSyncSigSim_zero_pred aaSig 2 0
  exact ⟨by simpa [multiSyncSigSimZeroBound] using @hb 0 1 c1 0 0 ∅ (.inl rfl) hK,
    by simpa [multiSyncSigSimZeroBound] using @hb 2 1 (fun _ => 0) 0 0 {0} (.inr (.inl rfl)) hK,
    by simpa [multiSyncSigSimZeroBound] using he ∅ (.inr (.inr rfl)),
    by simpa [multiSyncSigSimZeroBound] using @hn ∅ (by omega) c1 0 le_rfl,
    by simpa [multiSyncSigSimZeroBound] using he {0} (.inr (.inr rfl)),
    by simpa [multiSyncSigSimZeroBound] using @hn {0} (by omega) c1 0 le_rfl,
    not_isExtQueryBounded_multiSyncSigSim aaSig {0} (by omega) le_rfl le_rfl B⟩

private example :
    let c1 : ℕ → ℕ := fun _ => 1
    let c0 : ℕ → ℕ := fun _ => 0
    Realizes (multiSyncSigProtocol aaSig 0 1 c1 c0) (fMultiSyncSigWord 0 1 c1 c0) ∧
      Realizes (multiSyncSigProtocol aaSig 2 0 c1 c0) (fMultiSyncSigWord 2 0 c1 c0) ∧
      Realizes (multiSyncSigProtocol aaSig 2 1 c0 c0) (fMultiSyncSigWord 2 1 c0 c0) ∧
      Game.IndistinguishableWithin (ucDummyGame (multiSyncSigProtocol aaSig 1 1 c1 c0))
        (ucGame (fMultiSyncSigWord 1 1 c1 c0).toProtocol (multiSyncSigSim aaSig 1 1 c1))
        ucWithinCalls (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (ucDummyGame (multiSyncSigProtocol aaSig 2 1 c1 c0))
        (ucGame (fMultiSyncSigWord 2 1 c1 c0).toProtocol (multiSyncSigSim aaSig 2 1 c1))
        (fun _ (_ : ℕ) t => t.corrupted = Finset.univ) (fun _ _ => 0) :=
  ⟨multiSyncSig_realizes_of_inactive aaSig 1 _ _ (.inl rfl),
    multiSyncSig_realizes_of_inactive aaSig 0 _ _ (.inr (.inl rfl)),
    multiSyncSig_realizes_of_inactive aaSig 1 _ _ (.inr (.inr fun _ => rfl)),
    multiSyncSig_exact_dummy_indistinguishableWithin aaSig 1 _ _ _
      fun _ _ t _ => isExactMultiSyncSigRegime_of_le_one le_rfl 1 1 t.corrupted,
    multiSyncSig_exact_dummy_indistinguishableWithin aaSig 1 _ _ _
      fun _ _ _ h => .inr (.inr (.inr h))⟩

private example :
    let z : ℕ → ℕ := fun _ => 0
    let c1 : ℕ → ℕ := fun _ => 1
    let adv (m : List Bool) := Game.advantage
      (ucDummyGame (multiSyncSigProtocol aaSig 2 1 c1 z)
        ⟨{1}, multiSyncSigSenderForgeEnv 2 ⟨0, 0⟩ {1} (fun _ _ => (m, [])), []⟩ 0)
      (ucGame (fMultiSyncSigWord 2 1 c1 z).toProtocol (multiSyncSigSim aaSig 2 1 c1)
        ⟨{1}, multiSyncSigSenderForgeEnv 2 ⟨0, 0⟩ {1} (fun _ _ => (m, [])), []⟩ 0)
    let w1 := MultiSyncSigWatchState.step (AdvQ := Unit) (AdvR := Unit) ({1} : Finset (Fin 2))
      (.inl (0, (⟨0, 0⟩, .sendRound 0 {⟨[], [0]⟩, ⟨[true], []⟩}))) (some .ack) {}
    let w2 := w1.step (AdvQ := Unit) (AdvR := Unit) {1}
      (.inl (0, (⟨0, 0⟩, .sendRound 1 {⟨[false], [0]⟩}))) (some .ack)
    adv [] = 1 ∧ adv [true] = 0 ∧
      ¬ Realizes (multiSyncSigProtocol aaSig 2 1 c1 z) (fMultiSyncSigWord 2 1 c1 z) ∧
      ¬ Game.IndistinguishableWithin (ucDummyGame (multiSyncSigProtocol aaSig 3 1 c1 z))
          (ucGame (fMultiSyncSigWord 3 1 c1 z).toProtocol (multiSyncSigSim aaSig 3 1 c1))
          ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) ∧ w2.sent ⟨0, 0⟩ = {[]} ∧
      (w2.step (AdvQ := Unit) (AdvR := Unit) {1} (.inl (0, (⟨0, 0⟩, .readInbox)))
        (some (.inbox 1 {⟨[], [0]⟩}))).forged = false ∧
      (w2.step (AdvQ := Unit) (AdvR := Unit) {1} (.inl (0, (⟨1, 0⟩, .readInbox)))
        (some (.inbox 1 {⟨[], [0]⟩}))).forged = true := by
  intro z c1 adv w1 w2
  refine ⟨?_, ?_, not_multiSyncSig_realizes aaSig z le_rfl le_rfl
      (Filter.Frequently.of_forall fun _ => Nat.one_pos),
    not_multiSyncSig_indistinguishableWithin aaSig z (multiSyncSigSim aaSig 3 1 c1) (by decide)
      le_rfl (κ := 0) (q := 5) le_rfl le_rfl (by norm_num), by decide, by decide, by decide⟩ <;>
  · dsimp only [adv]
    rw [advantage_multiSyncSigSenderForgeEnv_eq aaSig z _ le_rfl Nat.one_pos (by decide)
      ⟨1, Finset.mem_singleton_self 1⟩]
    simp [aaSig, Game.succProbability, z]

private example : ∃ Z, Game.succProbability (multiSyncSigForgeGame aaSig 1 (fun _ => 1)
    (fun _ => 0) (dummyAdversary 2 _ _) Z ({1} : Finset (Fin 2)) (fun _ => pure []) 0) = 1 := by
  have h := advantage_multiSyncSigSenderForgeEnv_eq (n := 2) (rounds := 1) (cap := fun _ => 1)
    aaSig (fun _ => 0) (multiSyncSigSim aaSig 2 1 (fun _ => 1)) (k := ⟨0, 0⟩) le_rfl (κ := 0)
    Nat.one_pos (C := {1}) (by decide) ⟨1, Finset.mem_singleton_self 1⟩ (fun _ _ => ([], [])) []
  simp only [ucDummyGame, ucGame, multiSyncSigSenderForgeEnv,
    eval_exec_fMultiSyncSigWord_multiSyncSigWatchEnv, Game.advantage_pure_false] at h
  simp only [multiSyncSigForgeGame, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
  exact ⟨_, h.trans (by simp [aaSig, Game.succProbability])⟩

end Cslib.Crypto.Protocols.UC

end
