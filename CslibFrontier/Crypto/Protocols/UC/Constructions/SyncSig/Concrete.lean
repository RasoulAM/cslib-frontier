/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Realize
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Simulation
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSigConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.PRHL

/-!
# Concrete Security, Query Budgets, and Separations for `syncSigProtocol`

Original library characterizations (no cited theorem is claimed) of concrete query/call budgets,
exact `0`-error regimes, honest-sender unforgeability, conditional EUF-CMA transfer, and sharp
concrete separations for `syncSigProtocol` and `syncSigSim` (`Protocol.lean`, `Realize.lean`),
reusing `fsyncSigMonitor` and `syncSigEventGame_eq_pure_false` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSigConcrete.lean`.

## Model and scope

Bounds live in `cslib-frontier`'s fixed-party, fixed-round, single-session, static-corruption,
pull-based UC port model (`#1212`, `#5293`, `#6043`, `#10521`, `#11047`); no ITM UC equivalence
`[Canetti2020]` is claimed. `ucWithinCalls` and `Machine.IsBounded` charge `1` per external query
and private sample; `ProbOracleComp.IsQueryBounded` and `Machine.IsExtQueryBounded` charge `1` per
external query and `0` per sample. `syncSig_indistinguishableWithin_of_eufCma_of_reduction_within`
is a conditional algebraic transfer helper assuming the caller's predicate on `syncSigForger`
(`#5293`, `#10521`), not a standalone computational theorem: since `WordSignatureScheme.verify` is
deterministic, any `ε < 1` instantiation must restrict forgers computationally.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigSimState.bufferedCount`: buffered raw `syncSigSim` injections.
* `Cslib.Crypto.Protocols.UC.IsExactSyncSigRegime`,
  `Cslib.Crypto.Protocols.UC.instDecidableIsExactSyncSigRegime`:
  `rounds = 0 ∨ C = ∅ ∨ C = Finset.univ ∨ (rounds = 1 ∧ sender ∈ C)` and its decidability instance.
* `Cslib.Crypto.Protocols.UC.SyncSigWatchState`, `Cslib.Crypto.Protocols.UC.SyncSigWatchState.step`,
  `Cslib.Crypto.Protocols.UC.syncSigForgeWatch`, `Cslib.Crypto.Protocols.UC.syncSigWatchEnv`,
  `Cslib.Crypto.Protocols.UC.syncSigSenderForgeGame`: outer-interface forgery monitor and game.
* `Cslib.Crypto.Protocols.UC.syncSigSenderForgeEnv`: `(n - C.card + 4)`-call key-only distinguisher.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_sampleHonestKeys`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_syncSigHybrid`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_syncSigHybrid_two`: tight key-sampling and
  `0`/`1`/`3` external-query budgets for `syncSigHybrid`.
* `Cslib.Crypto.Protocols.UC.isBounded_syncSigSim_zero`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_syncSigSim_handle`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_syncSigSim`: `rounds = 0`, state-indexed, and
  negative universal query bounds for `syncSigSim`.
* `Cslib.Crypto.Protocols.UC.eval_exec_syncSigProtocol_of_exact`,
  `Cslib.Crypto.Protocols.UC.syncSig_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.syncSig_exact_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.syncSig_exact_compose_dummy_indistinguishableWithin`: `0`-error
  execution equality and `Game.IndistinguishableWithin` bounds on `IsExactSyncSigRegime`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fsyncSig_syncSigWatchEnv`,
  `Cslib.Crypto.Protocols.UC.succProbability_syncSigSenderForgeGame_le`,
  `Cslib.Crypto.Protocols.UC.eval_syncSigSenderForgeGame_of_exact`: `(n - C.card)`-loss EUF-CMA
  honest-sender unforgeability of `syncSigProtocol` and its `0`-error special case.
* `Cslib.Crypto.Protocols.UC.syncSig_indistinguishableWithin_of_eufCma_of_reduction_within`:
  conditional algebraic transfer helper from EUF-CMA to `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.ucWithinCalls_syncSigSenderForgeEnv`,
  `Cslib.Crypto.Protocols.UC.advantage_syncSigSenderForgeEnv_eq`,
  `Cslib.Crypto.Protocols.UC.not_syncSig_indistinguishableWithin_of_honestSender`,
  `Cslib.Crypto.Protocols.UC.not_syncSig_realizes`: key-only forgery advantage and separations.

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
open Turing.MultiTapeTM (sortedFinsetList mem_sortedFinsetList)
open scoped NNReal BigOperators

/-! ### 1. Concrete query and call budgets for `syncSigHybrid` and `syncSigSim` -/

private theorem length_sortedFinsetList {α : Type} (enc : α ↪ List Bool) (s : Finset α) :
    (sortedFinsetList enc s).length = s.card := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  exact Finset.length_sort (· ≤ ·)

private theorem signRoundBatch_empty {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n)
    (sk : List Bool) (pks : Fin n → Option (List Bool)) :
    signRoundBatch S sender i sk 0 pks ∅ ∅ = pure ∅ := by
  have hs : sortedFinsetList (encSyncSigChain n) ∅ = [] := by
    let _ : LinearOrder (SyncSigChain n (List Bool)) :=
      LinearOrder.lift' (encSyncSigChain n) (encSyncSigChain n).injective
    exact Finset.sort_empty (· ≤ ·)
  have hf : validSendChains S sender i 0 pks ∅ ∅ = ∅ := Finset.filter_empty _
  simp only [signRoundBatch, signRoundBatchM, validSendList, hf, hs, List.map_nil, List.mapM_nil,
    map_pure, assembleSignedBatch, List.zip_nil_left, List.toFinset_nil]

/-- Exact `(n - C.card) * qK` coin-call bound for `sampleHonestKeys`. -/
theorem isQueryBounded_sampleHonestKeys (S : WordSignatureScheme) (n κ qK : ℕ)
    (C : Finset (Fin n)) (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) :
    OracleComp.IsQueryBounded (sampleHonestKeys S n κ C) ((n - C.card) * qK) := by
  refine (OracleComp.isCostBounded_pi_sum (c := fun i => if i ∈ C then 0 else qK) fun i => ?_).mono
    ?_
  · split_ifs
    · exact .pure _ _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hK
  · simp [Finset.sum_ite, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Fintype.card_fin]

section Budgets

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds κ qK : ℕ) (C : Finset (Fin n))

/-- Sharp per-activation external-query budget for `syncSigHybrid` (`0`/`1`/`3`; private signing
coins cost `0`). -/
theorem isExtQueryBounded_syncSigHybrid :
    (syncSigHybrid S n sender rounds κ C).IsExtQueryBounded
      (if C = Finset.univ then 0 else if rounds = 0 then 1 else 3) := by
  rintro (⟨i, x⟩ | q) keys
  · dsimp only [syncSigHybrid, StateT.run]
    by_cases hi : i ∈ C
    · simp [hi, OracleComp.IsCostBounded.pure]
    have hne : C ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
    simp only [hi, hne, ↓reduceIte]
    cases x with
    | readInbox =>
      refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => ?_).mono
        (by split_ifs <;> omega)
      rcases r with _ | (_ | _) <;> exact .pure _ 0
    | sendRound r chains =>
      refine ((ProbOracleComp.IsQueryBounded.query _).bind (m := if rounds = 0 then 0 else 2)
        fun resp => ?_).mono (by split_ifs <;> omega)
      rcases resp with _ | (⟨curR, rdy, _, _⟩ | _) <;> try exact .pure _ _
      by_cases hc : r = curR ∧ curR < rounds ∧ rdy = false
      · have hr : rounds ≠ 0 := by omega
        simp only [hc, and_self, hr, ↓reduceIte]
        exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (by omega)
      · simp [hc, OracleComp.IsCostBounded.pure]
  · cases q with
    | publishKey i =>
      dsimp only [syncSigHybrid, StateT.run]
      by_cases hi : i ∈ C
      · simp [hi, OracleComp.IsCostBounded.pure]
      have hne : C ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
      simp only [hi, hne, ↓reduceIte]
      exact (ProbOracleComp.IsQueryBounded.query _).bind_pure.mono (by split_ifs <;> omega)

/-- Sharpness: if `1 ≤ rounds` and `C ≠ Finset.univ`, `syncSigHybrid` can issue `3` external
queries. -/
theorem not_isExtQueryBounded_syncSigHybrid_two {sender : Fin n} {rounds : ℕ} (hr : 1 ≤ rounds)
    {C : Finset (Fin n)} (hC : C ≠ Finset.univ) :
    ¬ (syncSigHybrid S n sender rounds κ C).IsExtQueryBounded 2 := by
  intro hb
  obtain ⟨i, hi⟩ := not_forall.mp fun h => hC (Finset.eq_univ_of_forall h)
  have hr' : 0 < rounds := Nat.pos_of_ne_zero (by omega)
  let ans : Option (SyncNetOut n (SyncSignedChain n)) := some (.inbox 0 false (fun _ => none) ∅)
  let o : (q : Fin n × SyncNetIn (SyncSignedChain n)) →
      StateT Unit PMF (Option (SyncNetOut n (SyncSignedChain n))) := fun _ _ => PMF.pure (ans, ())
  let tr : OracleComp.Transcript
      (partySpec n (SyncNetIn (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n))) :=
    [⟨(i, .sendRound 0 ∅), ans⟩, ⟨(i, .registerKey []), ans⟩, ⟨(i, .readInbox), ans⟩]
  have hmem : ((some .ack, fun _ => ⟨[], []⟩), (), tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript o)
        (((syncSigHybrid S n sender rounds κ C).handle (.inl (i, .sendRound 0 ∅))).run
          fun _ => ⟨[], []⟩) ((), [])).support := by
    simp [syncSigHybrid, StateT.run, hi, hr', signRoundBatch_empty, tr, OracleComp.withTranscript,
      o, ans, ProbOracleComp.runWith_query]
    rfl
  have hle := ProbOracleComp.IsQueryBounded.length_transcript_le
    (hb (.inl (i, .sendRound 0 ∅)) (fun _ => ⟨[], []⟩)) o hmem
  simp [tr] at hle

/-- Total number of raw adversary-injected packets buffered inside `syncSigSim`'s shadow state. -/
@[expose] def SyncSigSimState.bufferedCount {n : ℕ} (st : SyncSigSimState n) : ℕ :=
  ∑ j : Fin n, (st.net.injected j).card

private theorem isCostBounded_pollSyncSigParties (m : ℕ) (coinCost : ℕ → ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => 1)) (pollSyncSigParties m) m := by
  dsimp only [pollSyncSigParties, queryNet]
  refine (OracleComp.isCostBounded_pi (cost := Sum.elim coinCost (fun _ => 1)) (c := 1) fun j =>
    ?_).mono (by rw [mul_one])
  exact (OracleComp.isCostBounded_map_iff extractSyncSigPartyView _ _).mpr
    (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (netSpec (SyncSigIdealQ m) (SyncSigIdealR m)))
      (cost := Sum.elim coinCost (fun _ => 1)) (.inr (.inr (.inspectParty j))))

private theorem isCostBounded_syncSigSim_zero_handle (coinCost : ℕ → ℕ)
    (q : SyncSigRealQ n) (st : SyncSigSimState n) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => 1))
      (((syncSigSim S n sender 0 κ C).handle q).run st) n := by
  rcases q with _ | ⟨⟨_⟩⟩ | ⟨i, x⟩ | (_ | _ | _ | _) <;>
    dsimp only [syncSigSim, StateT.run] <;> try exact .pure _ _
  · split_ifs <;> exact .pure _ _
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · cases x with
      | registerKey _ | sendRound _ _ => exact .pure _ _
      | readInbox => exact (isCostBounded_pollSyncSigParties n coinCost).bind_pure
    · exact .pure _ _
  · split_ifs
    · exact .pure _ _
    · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure.mono
        (Nat.succ_le_of_lt sender.pos)
  · simp [OracleComp.IsCostBounded.pure]

/-- Uniform total-call bound `max ((n - C.card) * qK) n` for `syncSigSim` at `rounds = 0`. -/
theorem isBounded_syncSigSim_zero (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) :
    (syncSigSim S n sender 0 κ C).IsBounded (max ((n - C.card) * qK) n) :=
  ⟨((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_sampleHonestKeys S n κ qK C hK)).mono (le_max_left _ _), fun q st =>
    ((isCostBounded_syncSigSim_zero_handle S sender κ C (fun _ => 1) q st).of_le
      fun x => by cases x <;> simp).mono (le_max_right _ _)⟩

/-- State-indexed per-activation external-query budget for `syncSigSim` (`n` at `rounds = 0`, else
`n + 1 + st.bufferedCount`; private coins cost `0`). -/
theorem isExtQueryBounded_syncSigSim_handle (q : SyncSigRealQ n) (st : SyncSigSimState n) :
    (((syncSigSim S n sender rounds κ C).handle q).run st).IsQueryBounded
      (if rounds = 0 then n else n + 1 + st.bufferedCount) := by
  by_cases hr : rounds = 0
  · subst hr
    exact isCostBounded_syncSigSim_zero_handle S sender κ C (fun _ => 0) q st
  simp only [hr, ↓reduceIte]
  rcases q with _ | ⟨⟨_⟩⟩ | ⟨i, x⟩ | (_ | _ | _ | _) <;>
    dsimp only [syncSigSim, StateT.run] <;> try exact .pure _ _
  · split_ifs <;> exact .pure _ _
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · cases x with
      | registerKey _ | sendRound _ _ => exact .pure _ _
      | readInbox =>
        exact (isCostBounded_pollSyncSigParties n (fun _ => 0)).bind_pure.mono (by omega)
    · exact .pure _ _
  · split_ifs
    · exact .pure _ _
    · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure.mono (by omega)
  · split_ifs
    · refine ((ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun _ => ?_).mono (by omega)
      split_ifs
      · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
      · exact .pure _ 0
    · exact .pure _ _
  · split_ifs
    · refine ((isCostBounded_pollSyncSigParties n (fun _ => 0)).bind (m := st.bufferedCount + 1)
        fun _ => ?_).mono (by omega)
      split_ifs <;> try exact .pure _ _
      refine ((OracleComp.IsCostBounded.mapM fun p _ => ProbOracleComp.IsQueryBounded.query
          (spec := netSpec (SyncSigIdealQ n) (SyncSigIdealR n))
          (.inr (.inject p.1 p.2))).mono <| ?_).bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind_pure
      rw [mul_one, syncSigVerifiedInjections, List.length_flatMap]
      refine (List.sum_le_sum (g := fun j => (st.net.injected j).card) fun j _ => by
        rw [List.length_map, length_sortedFinsetList]
        exact Finset.card_filter_le _ _).trans_eq ?_
      rw [← List.sum_toFinset _ (List.nodup_finRange n),
        show (List.finRange n).toFinset = Finset.univ from Finset.ext fun _ => by simp,
        SyncSigSimState.bufferedCount]
    · exact .pure _ _

private noncomputable def dummyIdealOracle (n : ℕ) :
    (q : SyncSigIdealQ n) → StateT Unit PMF (SyncSigIdealR n)
  | .inl _ => fun _ => PMF.pure (.inl none, ())
  | .inr (.inspectParty _) => fun _ => PMF.pure (.inr (.partyView 0 true ∅), ())
  | .inr (.inject _ _) => fun _ => PMF.pure (.inr (.injected true), ())
  | .inr .advanceRound => fun _ => PMF.pure (.inr (.advanced true), ())

private theorem exists_tr_poll_and_mapM (l : List (Fin n × SyncSigChain n (List Bool))) :
    ∃ tr1 rs tr2,
      ((fun _ : Fin n => (⟨true, ∅⟩ : SyncSigPartyView n)), (), tr1) ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript (dummyIdealOracle n))
          (pollSyncSigParties n) ((), [])).support ∧
      (rs, (), tr2) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (dummyIdealOracle n))
        (l.mapM fun p => queryNet (NetQ := SyncSigIdealQ n) (NetR := SyncSigIdealR n)
          (.inr (.inject p.1 p.2))) ((), tr1)).support ∧
      l.length ≤ tr2.length := by
  have hp (m : ℕ) : ∀ (f : Fin m → Fin n) tr, ∃ tr',
      ((fun _ : Fin m => (⟨true, ∅⟩ : SyncSigPartyView n)), (), tr') ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript (dummyIdealOracle n))
          (OracleComp.pi fun i => extractSyncSigPartyView <$> queryNet
            (NetQ := SyncSigIdealQ n) (NetR := SyncSigIdealR n)
            (.inr (.inspectParty (f i)))) ((), tr)).support := by
    induction m with
    | zero => exact fun _ tr => ⟨tr, by simp [OracleComp.pi_zero, funext_iff]⟩
    | succ _ ih =>
      refine fun f tr => (ih (fun i => f i.succ)
        (⟨.inr (.inspectParty (f 0)), .inr (.partyView 0 true ∅)⟩ :: tr)).imp fun tr' h => ?_
      simp only [OracleComp.pi_succ, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, queryNet, OracleComp.withTranscript, dummyIdealOracle,
        PMF.pure_map, PMF.pure_bind, PMF.mem_support_map_iff, Prod.map_apply, id_eq]
      exact ⟨_, h, Prod.ext (funext (Fin.cases rfl fun _ => rfl)) rfl⟩
  have hm (xs : List (Fin n × SyncSigChain n (List Bool))) : ∀ tr, ∃ rs tr',
      (rs, (), tr') ∈ (ProbOracleComp.runWith (OracleComp.withTranscript (dummyIdealOracle n))
        (xs.mapM fun p => queryNet (NetQ := SyncSigIdealQ n) (NetR := SyncSigIdealR n)
          (.inr (.inject p.1 p.2))) ((), tr)).support ∧ tr.length + xs.length ≤ tr'.length := by
    induction xs with
    | nil => exact fun tr => ⟨[], tr, by simp [ProbOracleComp.runWith_pure], by simp⟩
    | cons p ps ih =>
      intro tr
      obtain ⟨rs, tr', h, hl⟩ := ih (⟨.inr (.inject p.1 p.2), .inr (.injected true)⟩ :: tr)
      refine ⟨.inr (.injected true) :: rs, tr', ?_,
        by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hl⟩
      simp only [List.mapM_cons, queryNet, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, OracleComp.withTranscript,
        dummyIdealOracle, PMF.pure_map, PMF.pure_bind, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      exact ⟨(rs, (), tr'), h, rfl⟩
  obtain ⟨tr1, h1⟩ := hp n id []
  obtain ⟨rs, tr2, h2, hl2⟩ := hm l tr1
  exact ⟨tr1, rs, tr2, h1, h2, by omega⟩

/-- No fixed `B` bounds `syncSigSim`'s external queries over arbitrary states when `1 ≤ rounds`. -/
theorem not_isExtQueryBounded_syncSigSim {rounds : ℕ} (hr : 1 ≤ rounds) (B : ℕ) :
    ¬ (syncSigSim S n sender rounds κ C).IsExtQueryBounded B := by
  classical
  intro hb
  obtain ⟨⟨pk, sk⟩, hkp⟩ := PMF.support_nonempty (S.keyGen κ).eval
  let pkt (k : Fin (B + 1)) : SyncSignedChain n := ⟨List.replicate k.val true,
    [⟨sender, (PMF.support_nonempty (S.sign sk (List.replicate k.val true)).eval).choose⟩]⟩
  have hcard : (Finset.univ.image pkt).card = B + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ hab => Fin.ext <| by
      simpa [pkt] using congrArg (List.length ∘ SyncSignedChain.msg) hab,
      Finset.card_univ, Fintype.card_fin]
  let st : SyncSigSimState n := ⟨fun _ => ⟨pk, sk⟩,
    { corrupt := C, currentRound := 0, pks := fun _ => some pk,
      injected := Function.update (fun _ => ∅) sender (Finset.univ.image pkt) }⟩
  let injs := syncSigVerifiedInjections S sender
    (fun j => if j ∉ C then some pk else some pk) 0 st.net.injected
  have hinjLen : B + 1 ≤ injs.length := by
    have hfilt : (Finset.univ.image pkt).filter (fun sc =>
        sc.verify S sender (fun _ => some pk) 0 = true) = Finset.univ.image pkt :=
      Finset.filter_true_of_mem fun _ hsc => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hsc
        simpa [SyncSignedChain.verify, pkt] using
          S.verify_sign κ pk sk hkp _ _ (PMF.support_nonempty _).choose_spec
    simpa only [injs, syncSigVerifiedInjections, List.length_flatMap] using
      List.single_le_sum (fun _ _ => Nat.zero_le _) (B + 1) <|
        List.mem_map.mpr ⟨sender, List.mem_finRange sender, by
          simp [st, hfilt, length_sortedFinsetList, hcard]⟩
  obtain ⟨tr1, rs, tr2, htr1, htr2, hlen2⟩ := exists_tr_poll_and_mapM injs
  obtain ⟨full, hfull⟩ := PMF.support_nonempty
    (sampleMissingOutboxes S sender C st fun _ => ⟨true, ∅⟩).eval
  have hle := ProbOracleComp.IsQueryBounded.length_transcript_le
    (hb (.inr (.inr (.inr .advanceRound))) st) (dummyIdealOracle n) (show
      ((.inr (.inr (.inr (.advanced true))),
        SyncSigSimState.advance C st (fun j => if j ∉ C then some pk else some pk) full), (),
        ⟨.inr .advanceRound, .inr (.advanced true)⟩ :: tr2) ∈ _ from by
    simp only [syncSigSim, StateT.run, st, Nat.pos_of_ne_zero (by omega : rounds ≠ 0),
      ↓reduceIte, ProbOracleComp.runWith_bind]
    refine (PMF.mem_support_bind_iff ..).mpr ⟨((fun _ => ⟨true, ∅⟩), (), tr1), htr1, ?_⟩
    simp only [implies_true, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, OracleComp.withTranscript,
      dummyIdealOracle, queryNet, PMF.pure_map, PMF.pure_bind]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨(rs, (), tr2), htr2,
      (PMF.mem_support_bind_iff ..).mpr ⟨(full, (), tr2),
        (PMF.mem_support_map_iff ..).mpr ⟨full, hfull, rfl⟩,
        (PMF.mem_support_pure_iff ..).mpr rfl⟩⟩)
  simp only [List.length_cons] at hle
  omega

end Budgets

/-! ### 2. Exact `0`-error regime -/

/-- Exact `0`-error parameter regime for `syncSigProtocol`. -/
@[expose] def IsExactSyncSigRegime {n : ℕ} (rounds : ℕ) (sender : Fin n)
    (C : Finset (Fin n)) : Prop :=
  rounds = 0 ∨ C = ∅ ∨ C = Finset.univ ∨ (rounds = 1 ∧ sender ∈ C)

/-- Decidability instance for `IsExactSyncSigRegime`. -/
instance instDecidableIsExactSyncSigRegime {n : ℕ} (rounds : ℕ) (sender : Fin n)
    (C : Finset (Fin n)) : Decidable (IsExactSyncSigRegime rounds sender C) := by
  unfold IsExactSyncSigRegime
  infer_instance

section Security

variable {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ) {AdvQ AdvR : Type}
  (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
    (SyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
  (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)

private theorem findSyncSigForgery_zero_of_sender_mem {sender : Fin n} {C : Finset (Fin n)}
    (hs : sender ∈ C) (pks : Fin n → Option (List Bool)) (signed : Fin n → Finset (List Bool))
    (injected : Fin n → Finset (SyncSignedChain n)) :
    findSyncSigForgery S sender C pks 0 signed injected = none := by
  cases hf : findSyncSigForgery S sender C pks 0 signed injected with
  | none => rfl
  | some fg =>
    have hpred := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, verifiedInjectedEntries, List.mem_flatMap,
      List.mem_finRange, true_and, mem_sortedFinsetList] at hpred hmem
    obtain ⟨_, sc, _, hsc⟩ := hmem
    split_ifs at hsc with hv
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hsc
      obtain ⟨hhead, _, hlen, _⟩ := SyncSignedChain.verify_iff.mp hv
      rcases heq : sc.entries with _ | ⟨_, _ | _⟩
      · simp [SyncSignedChain.toChain, heq] at hlen
      · simp only [SyncSignedChain.toChain, heq, List.map_cons, List.head?_cons,
          Option.some.injEq] at hhead
        rw [heq, List.mem_singleton] at he
        exact absurd (he ▸ hhead ▸ hs) hpred.1
      · simp [SyncSignedChain.toChain, heq] at hlen
    · simp at hsc

/-- Unconditional `0`-error execution equality on `IsExactSyncSigRegime`. -/
theorem eval_exec_syncSigProtocol_of_exact {C : Finset (Fin n)}
    (hex : IsExactSyncSigRegime rounds sender C) (κ : ℕ) (z : List Bool) :
    (exec (syncSigProtocol S n sender rounds) A C Z κ z).eval =
      (exec (fSyncSigWord n sender rounds).toProtocol
        (compSim (syncSigSim S n sender rounds) A) C Z κ z).eval := by
  have hno (h : ∀ r < rounds, ∀ pks sg inj, findSyncSigForgery S sender C pks r sg inj = none) :
      (exec (syncSigProtocol S n sender rounds) A C Z κ z).eval =
        (exec (fSyncSigWord n sender rounds).toProtocol
          (compSim (syncSigSim S n sender rounds) A) C Z κ z).eval := by
    rw [exec_eq_exec_dummy, exec_compSim, eval_exec_syncSigReal_eq_joint,
      eval_exec_syncSigIdeal_eq_joint]
    refine PMF.bind_congr_on_support _ _ _ fun keys hk => eq_of_closeTo_zero <|
      (closeTo_syncSigReal_ideal (syncSigKeysOk_of_mem_support hk) _).mono <| le_of_eq <|
        (PMF.toOuterMeasure_apply_eq_zero_iff ..).mpr <|
          Set.disjoint_left.mpr fun ⟨a, s⟩ hm hl => by
            have hi := ProbOracleComp.runWith_invariant (syncSigFrozenStep S sender rounds C keys)
              (fun st => st.latch = none) (fun q st hln _ _ hs => by
                simp only [syncSigFrozenStep, hln, Option.isSome_none, Bool.false_eq_true,
                  ↓reduceIte, syncSigRealStep, PMF.mem_support_map_iff] at hs
                obtain ⟨_, -, he⟩ := hs
                rw [← (Prod.mk.inj he).2]
                rcases q with _ | _ | _ | _ | (_ | _ | _ | _) <;>
                  simp only [syncSigNextLatch, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                split_ifs with hc
                · exact h _ hc.1 _ _ _
                · rfl) _ (syncSigJointInit C) rfl a s hm
            simp [hi] at hl
  rcases hex with rfl | rfl | rfl | ⟨rfl, hs⟩
  · exact hno fun _ h => absurd h (Nat.not_lt_zero _)
  · exact eval_exec_syncSigProtocol_of_empty S sender rounds A Z κ z
  · exact eval_exec_syncSigProtocol_of_univ S sender rounds A Z κ z
  · exact hno fun r hr => Nat.lt_one_iff.mp hr ▸ findSyncSigForgery_zero_of_sender_mem S hs

/-- Unconditional `0`-error `Game.IndistinguishableWithin` against `fSyncSigWord` on the exact
regime. -/
theorem syncSig_exact_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → UCTest n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      AdvQ AdvR → Prop)
    (hC : ∀ κ r test, Within κ r test → IsExactSyncSigRegime rounds sender test.corrupted) :
    Game.IndistinguishableWithin (ucGame (syncSigProtocol S n sender rounds) A)
      (ucGame (fSyncSigWord n sender rounds).toProtocol (compSim (syncSigSim S n sender rounds) A))
      Within (fun _ _ => 0) := fun κ r test hW => by
  simp only [ucGame, eval_exec_syncSigProtocol_of_exact S sender rounds A _ (hC κ r test hW),
    Game.advantage_self, le_rfl]

/-- Dummy-adversary `0`-error `Game.IndistinguishableWithin` targeting `syncSigSim`. -/
theorem syncSig_exact_dummy_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource → UCTest n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n) → Prop)
    (hC : ∀ κ r test, Within κ r test → IsExactSyncSigRegime rounds sender test.corrupted) :
    Game.IndistinguishableWithin (ucDummyGame (syncSigProtocol S n sender rounds))
      (ucGame (fSyncSigWord n sender rounds).toProtocol (syncSigSim S n sender rounds))
      Within (fun _ _ => 0) := fun κ r test hW => by
  have heq := eval_exec_syncSigProtocol_of_exact S sender rounds (dummyAdversary n _ _) test.env
    (hC κ r test hW) κ test.aux
  rw [exec_compSim, absorbAdversary_dummy] at heq
  simp only [ucDummyGame, ucGame, heq, Game.advantage_self, le_rfl]

/-- Single-session `UC.compose` `0`-error bound on `IsExactSyncSigRegime`. -/
theorem syncSig_exact_compose_dummy_indistinguishableWithin {In Out NetQ NetR : Type}
    {Resource : Type*}
    (ρ : HybridProtocol n In Out NetQ NetR (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)))
    (Within : ℕ → Resource → UCTest n In Out
      (RoutedNetQ n In (NetQ ⊕ SyncSigRealQ n))
      (RoutedNetR Out (NetR ⊕ SyncSigRealR n)) → Prop)
    (hC : ∀ κ r test, Within κ r test → IsExactSyncSigRegime rounds sender test.corrupted) :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ (syncSigProtocol S n sender rounds)))
      (ucGame (UC.compose ρ (fSyncSigWord n sender rounds).toProtocol)
        (hybridSim (syncSigSim S n sender rounds)))
      Within (fun _ _ => 0) :=
  compose_dummy_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) hC
    (syncSig_exact_dummy_indistinguishableWithin S sender rounds
      (fun _ _ test => IsExactSyncSigRegime rounds sender test.corrupted) fun _ _ _ h => h)

/-! ### 3. Honest-sender unforgeability and conditional EUF-CMA transfer -/

/-- State of the non-interfering outer-interface honest-sender forgery monitor. -/
structure SyncSigWatchState : Type where
  /-- Messages submitted to `sender` in any `sendRound` party query. -/
  sent : Finset (List Bool) := ∅
  /-- Sticky flag set iff an honest `readInbox` output a chain with payload outside `sent`. -/
  forged : Bool := false

/-- Pure state transition of `syncSigForgeWatch` on one outer query-reply pair `(q, r)`. -/
@[expose] def SyncSigWatchState.step (q : (Fin n × SyncSigIn n (List Bool)) ⊕ AdvQ)
    (r : execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR q)
    (w : SyncSigWatchState) : SyncSigWatchState :=
  match q, r with
  | .inl (i, .sendRound _ chains), _ =>
    if i = sender then { w with sent := chains.image SyncSigChain.msg ∪ w.sent } else w
  | .inl (_, .readInbox), some (.inbox _ prev) =>
    { w with forged := w.forged || decide (∃ ch ∈ prev, ch.msg ∉ w.sent) }
  | _, _ => w

/-- Non-interfering outer-interface monitor forwarding every query and reply verbatim while
tracking whether any honest `readInbox` receives a chain payload never sent to `sender`. -/
@[expose] def syncSigForgeWatch :
    Machine (execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
      (execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR) where
  State := SyncSigWatchState
  init := pure {}
  handle q := fun w => do
    let r ← ProbOracleComp.query
      (spec := execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR) q
    return (r, w.step sender q r)

/-- Environment wrapper returning the final `SyncSigWatchState.forged` bit of `syncSigForgeWatch`
while running `Z` against the exact unmodified outer UC replies. -/
@[expose] def syncSigWatchEnv :
    Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR :=
  fun κ z => (fun y => y.2.forged) <$> (syncSigForgeWatch sender).runFrom (Z κ z) {}

/-- Concrete honest-sender unforgeability game for `syncSigProtocol`: runs `syncSigWatchEnv` on `Z`
with adversary `A`, corruption set `C`, and auxiliary sampler `draw`. -/
@[expose] noncomputable def syncSigSenderForgeGame (C : Finset (Fin n))
    (draw : Computational.Sampler) (κ : ℕ) : Game :=
  Computational.sampled (exec (syncSigProtocol S n sender rounds) A C
    (syncSigWatchEnv sender Z)) draw κ

private theorem runWith_syncSigWatch_eq {σ α : Type}
    (o : (q : (Fin n × SyncSigIn n (List Bool)) ⊕ AdvQ) →
      StateT σ PMF (execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR q))
    (prog : ProbOracleComp
      (execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR) α)
    (w : SyncSigWatchState) (s : σ) :
    ProbOracleComp.runWith o ((syncSigForgeWatch sender).runFrom prog w) s =
      (ProbOracleComp.runWith
        (fun q t => (o q t.2).map fun x => (x.1, (t.1.step sender q x.1, x.2))) prog (w, s)).map
        fun x => ((x.1, x.2.1), x.2.2) := by
  refine (ProbOracleComp.runWith_run_interpret
    (inner := (syncSigForgeWatch (AdvQ := AdvQ) (AdvR := AdvR) sender).handle) o prog w s).trans
    (congrArg (PMF.map _) (congrArg (fun h => ProbOracleComp.runWith h prog (w, s)) ?_))
  funext q ⟨w₀, s₀⟩
  dsimp only [syncSigForgeWatch, StateT.run]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp only [ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem syncSigWatch_monitor_inv
    (B : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp
      (execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR) Bool)
    (w : SyncSigWatchState)
    (st : (execMachine (fsyncSigMonitor n sender rounds (List Bool)).toProtocol B κ C).State)
    {y} (hcor : st.2.sig.corrupt = C) (hsub : st.2.sig.signed sender ⊆ w.sent)
    (hf : w.forged = true → st.2.senderForgery = true)
    (hm : y ∈ (Machine.closeEval
      ((execMachine (fsyncSigMonitor n sender rounds (List Bool)).toProtocol B κ C).runFrom
        ((syncSigForgeWatch sender).runFrom prog w) st)).support) :
    y.1.2.forged = true → y.2.2.senderForgery = true := by
  obtain ⟨⟨a, w', st'⟩, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (by rwa [Machine.closeEval_runFrom, runWith_syncSigWatch_eq] at hm)
  refine (ProbOracleComp.runWith_invariant _ (fun t : SyncSigWatchState × _ =>
    t.2.2.sig.corrupt = C ∧ t.2.2.sig.signed sender ⊆ t.1.sent ∧
    (t.1.forged = true → t.2.2.senderForgery = true))
    (fun q ⟨w0, st0⟩ ⟨hc, hs0, hf0⟩ r _ h => ?_) prog (w, st) ⟨hcor, hsub, hf⟩ a (w', st') hs).2.2
  obtain ⟨⟨r0, st1⟩, h1, he⟩ := (PMF.mem_support_map_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rcases q with ⟨i, x⟩ | aq
  · by_cases hi : i ∈ C
    · simp only [execMachine_handle_inl_of_mem _ _ _ _ hi, StateT.run_pure,
        Machine.closeEval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases x <;> dsimp [SyncSigWatchState.step]
      · exact ⟨hc, hs0, hf0⟩
      · split_ifs <;> exact ⟨hc, hs0.trans (by simp), hf0⟩
    · obtain ⟨sF', hF, -, hst1⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem hi h1
      have hFeq := Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hF))
      dsimp only at hst1 ⊢
      rw [hst1, hFeq.1, hFeq.2]
      cases x with
      | readInbox =>
        refine ⟨hc, hs0, fun hfg => ?_⟩
        simp only [SyncSigWatchState.step, Bool.or_eq_true, decide_eq_true_eq] at hfg ⊢
        refine hfg.elim (Or.inl ∘ hf0) fun ⟨ch, hch, hnot⟩ => Or.inr ?_
        exact (eq_or_ne st0.2.sig.currentRound 0).elim (fun h => by simp [h] at hch)
          fun h => ⟨Nat.pos_of_ne_zero h, ch, by simpa [h] using hch, fun hm => hnot (hs0 hm)⟩
      | sendRound _ chains =>
        dsimp only [SyncSigWatchState.step, SyncSigMonitorState.input, SyncSigState.onInput]
        rcases eq_or_ne i sender with rfl | hne
        · simp only [↓reduceIte]
          split_ifs
          · simp only [Function.update_self]
            exact ⟨hc, Finset.union_subset ((Finset.image_subset_image (Finset.filter_subset
              (fun ch => st0.2.sig.canSendChain i i ch = true) chains)).trans
              Finset.subset_union_left) (hs0.trans Finset.subset_union_right), hf0⟩
          · exact ⟨hc, hs0.trans Finset.subset_union_right, hf0⟩
        · simp only [hne, ↓reduceIte]
          split_ifs
          · exact ⟨hc, by simpa only [Function.update_of_ne hne.symm] using hs0, hf0⟩
          · exact ⟨hc, hs0, hf0⟩
  · rw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at h1
    obtain ⟨_, hz, he1⟩ := h1
    rw [← (Prod.mk.inj he1).2]
    refine corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom
      (F := fsyncSigMonitor n sender rounds (List Bool)) κ C (fun s => s.sig.corrupt = C ∧
        s.sig.signed sender ⊆ w0.sent ∧ (w0.forged = true → s.senderForgery = true))
      (fun i x s hi h _ hm => by
        cases (PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hm)
        cases x
        · exact ⟨h.1, h.2.1, fun hg => by
            simp [SyncSigMonitorState.input, SyncSigState.onInput, h.2.2 hg]⟩
        · simp only [SyncSigMonitorState.input, SyncSigState.onInput, h.1, hi, not_true_eq_false,
            false_and, ↓reduceIte]
          exact ⟨trivial, h.2⟩)
      (fun bq s h r hm => by
        cases (PMF.mem_support_pure_iff ..).mp (ProbComp.eval_pure _ ▸ hm)
        cases bq <;> dsimp [SyncSigMonitorState.backdoor, SyncSigState.onBackdoor] <;>
          first | exact h | (split_ifs <;> exact h)) _ ⟨hc, hs0, hf0⟩ hz

/-- On `fsyncSig`, when `sender ∉ C`, `syncSigWatchEnv` outputs `PMF.pure false`. -/
theorem eval_exec_fsyncSig_syncSigWatchEnv
    (B : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) AdvQ AdvR)
    {C : Finset (Fin n)} (hs : sender ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fsyncSig n sender rounds (List Bool)).toProtocol B C
      (syncSigWatchEnv sender Z) κ z).eval = PMF.pure false := by
  rw [← exec_fsyncSigMonitor_eq, exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ =>
    Probability.PMF.map_eq_pure_iff.mpr fun ⟨b, bs, s⟩ => b.casesOn (fun _ => rfl) fun hm => ?_
  have hzero := syncSigEventGame_eq_pure_false sender rounds .senderForgery B (fun _ => hs) z
    (syncSigWatchEnv sender Z) κ
  have hinit := mem_support_execMachine_ideal_init_of_pure
    (F := fsyncSigMonitor n sender rounds (List Bool)) rfl hst₀
  obtain ⟨y, hsupp, he⟩ := (PMF.mem_support_map_iff ..).mp
    (by rwa [syncSigWatchEnv, Machine.closeEval_runFrom_map] at hm)
  have hsf := syncSigWatch_monitor_inv sender rounds B κ C (Z κ z) {} st₀
    (by simp [hinit]) (by simp [hinit]) (by simp) hsupp (Prod.mk.inj he).1
  have hmem : true ∈ (syncSigEventGame sender rounds .senderForgery B C z
      (syncSigWatchEnv sender Z) κ).support :=
    (PMF.mem_support_bind_iff ..).mpr ⟨st₀, hst₀,
      (PMF.mem_support_map_iff ..).mpr ⟨(true, bs, s), hm, (Prod.mk.inj he).2 ▸ hsf⟩⟩
  simp [hzero] at hmem

private theorem runWith_syncSigWatch_map_snd {σ : Type}
    (o : (q : (Fin n × SyncSigIn n (List Bool)) ⊕ AdvQ) →
      StateT σ PMF (execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR q))
    (prog : ProbOracleComp
      (execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR) Bool) (s : σ) :
    (ProbOracleComp.runWith o ((fun y => y.2.forged) <$>
        (syncSigForgeWatch sender).runFrom prog {}) s).map Prod.snd =
      (ProbOracleComp.runWith o prog s).map Prod.snd := by
  have hws := congrArg (PMF.map Prod.snd) (ProbOracleComp.runWith_map_state
    (fun q (t : SyncSigWatchState × σ) =>
      (o q t.2).map fun x => (x.1, (t.1.step sender q x.1, x.2)))
    o Prod.snd (fun q ⟨w, t⟩ => (PMF.map_comp _ _ _).trans <| by
      rw [show (fun x : _ × SyncSigWatchState × σ => (x.1, x.2.2)) ∘
          (fun x => (x.1, (w.step sender q x.1, x.2))) = id from rfl, PMF.map_id])
    prog ({}, s))
  rw [map_eq_pure_bind, ProbOracleComp.runWith_bind o, PMF.map_bind]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  refine (congrArg (fun p => p.bind fun a => PMF.pure a.2)
    (runWith_syncSigWatch_eq sender o prog {} s)).trans ?_
  exact (PMF.bind_map _ _ _).trans <| (PMF.bind_pure_comp _ _).trans <| by
    simpa only [PMF.map_comp, Function.comp_def] using hws

private theorem eval_eufCmaGame_syncSigForger_watch (C : Finset (Fin n))
    (draw : Computational.Sampler) (κ : ℕ) :
    (S.eufCmaGame (syncSigForger S n sender rounds C
        (absorbAdversary C A (syncSigWatchEnv sender Z)) draw) κ).eval =
      (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval := by
  have hat (target : Fin n) (sk : List Bool) (s0 : SyncSigForgeState n) (z : List Bool) :
      (ProbOracleComp.runWith (signStep S sk) ((syncSigForgeMachine S n sender rounds C
          target).runFrom (absorbAdversary C A (syncSigWatchEnv sender Z) κ z) s0) []).map
        (fun x => (x.1.2.latch, x.2)) =
      (ProbOracleComp.runWith (signStep S sk) ((syncSigForgeMachine S n sender rounds C
          target).runFrom (absorbAdversary C A Z κ z) s0) []).map
        (fun x => (x.1.2.latch, x.2)) := by
    let M := syncSigForgeMachine S n sender rounds C target
    let L := liftAdversary (n := n) (In := SyncSigIn n (List Bool))
      (Out := SyncSigOut n (List Bool)) (A κ C)
    let latch : M.State → Option (SyncSigForgery n) := SyncSigForgeState.latch
    let F q (t : M.State × List (List Bool)) :=
      (ProbOracleComp.runWith (signStep S sk) ((M.handle q).run t.1) t.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    let oA q (t : L.State × M.State × List (List Bool)) :=
      (ProbOracleComp.runWith F ((L.handle q).run t.1) t.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    have hc (prog : ProbOracleComp _ Bool) :
        (ProbOracleComp.runWith (signStep S sk) (M.runFrom (L.link prog) s0) []).map
          (fun x => (latch x.1.2, x.2)) =
        (A κ C).init.eval.bind fun sA =>
          ((ProbOracleComp.runWith oA prog (sA, (s0, []))).map Prod.snd).map
            fun u => (latch u.2.1, u.2.2) := by
      refine (congrArg (PMF.map fun x => (latch x.1.2, x.2))
        (ProbOracleComp.runWith_run_interpret (inner := M.handle) (signStep S sk) (L.link prog)
          s0 [])).trans ?_
      rw [PMF.map_comp, Machine.link, ProbOracleComp.runWith_bind F, ProbOracleComp.runWith_sample,
        PMF.map_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun sA => ?_)
      dsimp only [Function.comp_def]
      rw [map_eq_pure_bind, ProbOracleComp.runWith_bind F, PMF.map_bind]
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      refine (congrArg (fun p => p.bind fun x => PMF.pure (latch x.2.1, x.2.2))
        (ProbOracleComp.runWith_run_interpret (inner := L.handle) F prog sA (s0, []))).trans ?_
      simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, oA]
    rw [absorbAdversary, absorbAdversary, hc, hc]
    exact congrArg (PMF.bind _) (funext fun sA => congrArg (PMF.map _)
      (runWith_syncSigWatch_map_snd sender oA (Z κ z) (sA, (s0, []))))
  rw [eval_eufCmaGame_eq, eval_eufCmaGame_eq]
  refine congrArg (PMF.bind _) (funext fun kp => congrArg (PMF.map _) ?_)
  dsimp only [syncSigForger]
  split_ifs
  · rfl
  · simp only [syncSigForgerAt, runWith_norm, rhl_inline]
    refine congrArg (PMF.bind _) (funext fun idx => congrArg (PMF.bind _) (funext fun z =>
      congrArg (PMF.bind _) (funext fun keys => ?_)))
    let tgt := (honestSignersList C).getD idx.val sender
    have hmap := congrArg (PMF.map fun y : Option (SyncSigForgery n) × List (List Bool) =>
      (match y.1 with
        | some fg => if fg.signer = tgt then (fg.msg, fg.sig) else ([], [])
        | none => ([], []), y.2))
      (hat tgt kp.2 { keys := Function.update keys tgt ⟨kp.1, []⟩, net := { corrupt := C } } z)
    rw [PMF.map_comp, PMF.map_comp] at hmap
    exact hmap

/-- Concrete `(n - C.card)`-loss honest-sender unforgeability of `syncSigProtocol` from EUF-CMA of
`syncSigForger` on the unmodified environment `Z` whenever `sender ∉ C`. -/
theorem succProbability_syncSigSenderForgeGame_le {C : Finset (Fin n)} (hs : sender ∉ C)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.succProbability (syncSigSenderForgeGame S sender rounds A Z C draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) * Game.succProbability
        (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval := by
  have hideal : Computational.sampled (exec (fsyncSig n sender rounds (List Bool)).toProtocol
      (compSim (syncSigSim S n sender rounds) A) C (syncSigWatchEnv sender Z)) draw κ =
      PMF.pure false := by
    simp only [Computational.sampled, eval_exec_fsyncSig_syncSigWatchEnv sender rounds _ _ hs κ,
      PMF.bind_const]
  have hadv := advantage_syncSigProtocol_fsyncSig_le_eufCma S sender rounds A C
    (syncSigWatchEnv sender Z) draw κ
  rwa [hideal, eval_eufCmaGame_syncSigForger_watch, Game.advantage_pure_false] at hadv

/-- Exact `PMF.pure false` law for `syncSigSenderForgeGame` when `sender ∉ C` in exact regimes. -/
theorem eval_syncSigSenderForgeGame_of_exact {C : Finset (Fin n)} (hs : sender ∉ C)
    (hex : IsExactSyncSigRegime rounds sender C) (draw : Computational.Sampler) (κ : ℕ) :
    syncSigSenderForgeGame S sender rounds A Z C draw κ = PMF.pure false := by
  simp only [syncSigSenderForgeGame, Computational.sampled]
  refine (congrArg (PMF.bind _) (funext fun z =>
    (eval_exec_syncSigProtocol_of_exact S sender rounds A _ hex κ z).trans
      ((eval_exec_fSyncSigWord_eq sender rounds _ C _ κ z).trans
        (eval_exec_fsyncSig_syncSigWatchEnv sender rounds _ _ hs κ z)))).trans
    (PMF.bind_const _ _)

/-- Conditional algebraic transfer helper (`#5293`, `#10521`, not a standalone computational
theorem): lifts EUF-CMA `Game.SuccWithin` `(WithinF, εF)` to sampled `Game.IndistinguishableWithin`
with error `0` on `IsExactSyncSigRegime` and `(n - C.card) * εF κ (mapRes κ r)` otherwise. -/
theorem syncSig_indistinguishableWithin_of_eufCma_of_reduction_within {UCRes FRes : Type*}
    (C : Finset (Fin n)) (draw : Computational.Sampler)
    {WithinUC : ℕ → UCRes → Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      AdvQ AdvR → Prop}
    {WithinF : ℕ → FRes → Forger → Prop} {εF : ℕ → FRes → ℝ≥0} (mapRes : ℕ → UCRes → FRes)
    (hEUF : Game.SuccWithin (fun f κ => (S.eufCmaGame f κ).eval) WithinF εF)
    (hMap : ∀ κ r Z, WithinUC κ r Z → ¬ IsExactSyncSigRegime rounds sender C →
      WithinF κ (mapRes κ r) (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw)) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (syncSigProtocol S n sender rounds) A C Z) draw κ)
      (fun Z κ => Computational.sampled (exec (fSyncSigWord n sender rounds).toProtocol
        (compSim (syncSigSim S n sender rounds) A) C Z) draw κ)
      WithinUC
      (fun κ r =>
        if IsExactSyncSigRegime rounds sender C then 0
        else ((n - C.card : ℕ) : ℝ≥0) * εF κ (mapRes κ r)) := by
  intro κ r Z hW
  dsimp only
  split_ifs with hex
  · simp only [Computational.sampled,
      eval_exec_syncSigProtocol_of_exact S sender rounds A Z hex κ, Game.advantage_self, le_rfl]
  · exact (advantage_syncSigProtocol_le_eufCma S sender rounds A C Z draw κ).trans
      (mul_le_mul_of_nonneg_left (hEUF κ (mapRes κ r) _ (hMap κ r Z hW hex)) (Nat.cast_nonneg _))

end Security

/-! ### 4. Sharp concrete separations for honest-sender forgery -/

/-- Deterministic `(n - C.card + 4)`-call key-only forgery distinguisher for `1 ≤ rounds`,
`sender ∉ C`, and `C.Nonempty`. -/
@[expose] def syncSigSenderForgeEnv (n : ℕ) (sender : Fin n) (C : Finset (Fin n))
    (forge : ℕ → List Bool → List Bool × List Bool) :
    Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n) :=
  syncSigWatchEnv sender fun κ _ => do
    let _ ← (honestSignersList C).mapM fun i => queryParty i (.sendRound 0 ∅)
    let r ← queryAdv (.inr (.inr (.inr (.inspectKey sender))))
    match r with
    | .inr (.inr (.inr (.key (some pk)))) =>
      let p := forge κ pk
      let _ ← queryAdv (.inr (.inr (.inr (.inject sender ⟨p.1, [⟨sender, p.2⟩]⟩))))
      let _ ← queryAdv (.inr (.inr (.inr .advanceRound)))
      let _ ← queryParty sender .readInbox
      return true
    | _ => return false

/-- Exact `n - C.card + 4` total-call budget for `syncSigSenderForgeEnv` (zero private coins). -/
theorem ucWithinCalls_syncSigSenderForgeEnv {n : ℕ} (sender : Fin n) (C : Finset (Fin n))
    (forge : ℕ → List Bool → List Bool × List Bool) (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ (n - C.card + 4) ⟨C, syncSigSenderForgeEnv n sender C forge, z⟩ := by
  dsimp only [ucWithinCalls, syncSigSenderForgeEnv, syncSigWatchEnv, Machine.runFrom]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    OracleComp.IsCostBounded.run_interpret (fun q (s : SyncSigWatchState) => ?_)
      (?_ : OracleComp.IsQueryBounded _ (n - C.card + 4)) ({} : SyncSigWatchState)
  · rcases q with k | q
    · change OracleComp.IsQueryBounded
        ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) 1
      rw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k))
    · exact (OracleComp.IsCostBounded.query
        (spec := probOracleSpec (SyncSigExecSpec n)) (.inr q)).bind_pure
  · have hmap : OracleComp.IsQueryBounded
        ((honestSignersList C).mapM fun i => queryParty (Out := SyncSigOut n (List Bool))
          (AdvQ := SyncSigRealQ n) (AdvR := SyncSigRealR n) i (SyncSigIn.sendRound 0 ∅))
        (n - C.card) :=
      (OracleComp.IsCostBounded.mapM fun i _ => OracleComp.IsCostBounded.query
        (spec := probOracleSpec (SyncSigExecSpec n)) (.inr (.inl (i, .sendRound 0 ∅)))).mono <| by
        rw [length_honestSignersList C, mul_one]
    refine (hmap.bind fun _ => (OracleComp.IsCostBounded.query _).bind (m := 3) fun r => ?_).mono
      (by omega)
    rcases r with _ | _ | _ | ((_ | _) | _ | _ | _) <;> try exact .pure _ _
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind_pure

private theorem eval_sampleHonestKeys_map_pk {n : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) :
    (sampleHonestKeys S n κ C).eval.map (fun keys => (keys i).pk) =
      (S.keyGen κ).eval.map Prod.fst := match n with
  | 0 => i.elim0
  | _ + 1 => Fin.cases (fun h0 => by
      simp [sampleHonestKeys, OracleComp.pi_succ, h0, PMF.map, PMF.bind_bind, Function.comp_def])
    (fun j hj => by simpa [sampleHonestKeys, OracleComp.pi_succ, PMF.map_bind, PMF.map_comp,
      Function.comp_def] using
      eval_sampleHonestKeys_map_pk S κ (Finset.univ.filter (·.succ ∈ C)) (by simpa using hj)) i hi

private theorem runWith_real_sendEmpty {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    {rounds : ℕ} (hr : 1 ≤ rounds) (keys : Fin n → SyncSigKeyPair) :
    ∀ (l : List (Fin n)) (net : SyncNetState n (SyncSignedChain n)), l.Nodup →
      (∀ i ∈ l, i ∉ net.corrupt ∧ net.ready i = false ∧ net.pks i = none) →
      net.outbox = (fun _ => ∅) → net.currentRound = 0 →
      ProbOracleComp.runWith (fun q (t : SyncSigWatchState × _) =>
        (syncSigRoutedProtoStep S sender rounds net.corrupt keys q t.2).eval.map
          fun x => (x.1, (t.1.step sender q x.1, x.2)))
        (l.mapM fun i => queryParty i (.sendRound 0 ∅)) ({}, net) =
      PMF.pure (List.replicate l.length (some .ack), ({}, { net with
        pks := fun j => if j ∈ l then some (keys j).pk else net.pks j
        ready := fun j => net.ready j || decide (j ∈ l) }))
  | [], _, _, _, _, _ => by simp [ProbOracleComp.runWith_pure]
  | i :: is, net, hnd, hall, ho, hcr => by
    have ⟨⟨hni, hnd'⟩, hi⟩ : (_ ∧ _) ∧ _ := ⟨List.nodup_cons.mp hnd, hall i List.mem_cons_self⟩
    let net1 := ((net.registerKey i (keys i).pk).onInput rounds i (.sendRound 0 ∅)).2
    have h1 : net1 = { net with
        pks := Function.update net.pks i (some (keys i).pk)
        ready := Function.update net.ready i true } := by
      simp [net1, SyncNetState.onInput, SyncNetState.registerKey, hcr, hi, show 0 < rounds by omega,
        (congrFun ho i).symm]
    have hrun := runWith_real_sendEmpty S sender hr keys is net1 hnd' (fun j hj => by
      simpa only [h1, Function.update_of_ne (show j ≠ i from (hni <| · ▸ hj))] using
        hall j (.tail _ hj)) (by simp [h1, ho]) (by simp [h1, hcr])
    rw [congrArg SyncNetState.corrupt h1] at hrun
    simp only [queryParty] at hrun
    simp only [List.mapM_cons, queryParty, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    rw [show (syncSigRoutedProtoStep S sender rounds net.corrupt keys (.inl (i, .sendRound 0 ∅))
          net).eval = PMF.pure (some .ack, net1) by simp [syncSigRoutedProtoStep,
            syncSigProtocolStep, hi, hcr, show 0 < rounds by omega, signRoundBatch_empty, net1],
      PMF.pure_map, PMF.pure_bind, show SyncSigWatchState.step (AdvQ := SyncSigRealQ n)
        (AdvR := SyncSigRealR n) sender (.inl (i, .sendRound 0 ∅)) (some .ack) {} = {} by
        simp [SyncSigWatchState.step], hrun, PMF.pure_bind, h1]
    refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (congrArg₂
      (fun p r => { net with pks := p, ready := r }) ?_ ?_))) <;>
      exact funext fun j => by by_cases hji : j = i <;> simp [hji, hni]

/-- Exact key-only forgery advantage of `syncSigSenderForgeEnv` against every `Sim`. -/
theorem advantage_syncSigSenderForgeEnv_eq {n : ℕ} (S : WordSignatureScheme) {sender : Fin n}
    {rounds : ℕ} (hr : 1 ≤ rounds) {C : Finset (Fin n)} (hs : sender ∉ C) (hne : C.Nonempty)
    (Sim : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) (SyncSigRealQ n) (SyncSigRealR n))
    (forge : ℕ → List Bool → List Bool × List Bool) (κ : ℕ) (z : List Bool) :
    Game.advantage (ucDummyGame (syncSigProtocol S n sender rounds)
          ⟨C, syncSigSenderForgeEnv n sender C forge, z⟩ κ) (ucGame
          (fSyncSigWord n sender rounds).toProtocol Sim
          ⟨C, syncSigSenderForgeEnv n sender C forge, z⟩ κ) = Game.succProbability
        ((S.keyGen κ).eval.map fun kp => S.verify kp.1 (forge κ kp.1).1 (forge κ kp.1).2) := by
  simp only [ucDummyGame, ucGame, syncSigSenderForgeEnv, eval_exec_fSyncSigWord_eq,
    eval_exec_fsyncSig_syncSigWatchEnv sender rounds _ Sim hs κ z, Game.advantage_pure_false]
  have hkey := congrArg (PMF.map fun pk => S.verify pk (forge κ pk).1 (forge κ pk).2)
    (eval_sampleHonestKeys_map_pk S κ C hs)
  simp only [PMF.map_comp, Function.comp_def] at hkey
  refine congrArg Game.succProbability ((eval_exec_syncSigReal_eq_joint ..).trans <|
    (congrArg (PMF.bind _) (funext fun keys => ?_)).trans hkey)
  let step q st := (syncSigRoutedProtoStep S sender rounds C keys q st).eval
  let wstep q (t : SyncSigWatchState × SyncNetState n (SyncSignedChain n)) :=
    (step q t.2).map fun x => (x.1, (t.1.step sender q x.1, x.2))
  refine (PMF.map_comp (Prod.map id SyncSigJointState.net) _ Prod.fst).symm.trans <|
    (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state
      (syncSigRealStep S sender rounds C keys) step SyncSigJointState.net
      (fun _ _ => (PMF.map_comp ..).trans (PMF.map_id _))
      (syncSigSenderForgeEnv n sender C forge κ z) (syncSigJointInit C))).trans ?_
  dsimp only [syncSigSenderForgeEnv, syncSigWatchEnv, syncSigJointInit]
  refine (congrArg (PMF.map Prod.fst) ((ProbOracleComp.runWith_map ..).trans (congrArg (PMF.map _)
    (runWith_syncSigWatch_eq sender step _ {} { corrupt := C })))).trans <|
    (congrArg (PMF.map Prod.fst) (PMF.map_comp _ _ _)).trans <| (PMF.map_comp _ _ _).trans ?_
  let pk := (keys sender).pk
  have hb bq (st : SyncNetState n _) r (h : (st.onBackdoor rounds bq).1 = r)
      (k : _ → ProbOracleComp (SyncSigExecSpec n) Bool) :
      ProbOracleComp.runWith wstep (queryAdv (.inr (.inr (.inr bq))) >>= k) ({}, st) =
        ProbOracleComp.runWith wstep (k (.inr (.inr (.inr r)))) ({}, (st.onBackdoor rounds bq).2) :=
    by simp [queryAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, wstep, step,
      syncSigRoutedProtoStep, syncSigProtocolStep, routedPure, SyncSigWatchState.step, ← h]
  change (ProbOracleComp.runWith wstep _ _).map _ = _
  rw [ProbOracleComp.runWith_bind, show ProbOracleComp.runWith wstep _ _ = _ from
      runWith_real_sendEmpty S sender hr keys (honestSignersList C) { corrupt := C }
        (nodup_honestSignersList C) (fun _ h => ⟨mem_honestSignersList.mp h, rfl, rfl⟩) rfl rfl,
    PMF.pure_bind,
    hb _ _ (.key (some pk)) (by simp [SyncNetState.onBackdoor, mem_honestSignersList, hs, pk]),
    hb _ _ (.injected true) (by simp [SyncNetState.onBackdoor, hne, show 0 < rounds by omega]),
    hb _ _ (.advanced true) (by simp [SyncNetState.onBackdoor, hne, show 0 < rounds by omega,
      mem_honestSignersList]),
    queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  simp [wstep, step, syncSigRoutedProtoStep, syncSigProtocolStep, routedPure, hs, hne,
    show 0 < rounds by omega, pk, SyncNetState.onInput, SyncNetState.onBackdoor,
    mem_honestSignersList, verifiedInbox, SyncNetState.prevInbox, honestOutboxPkts,
    ProbOracleComp.runWith_pure, SyncSigWatchState.step, SyncSignedChain.verify, Function.comp_def]
  rfl

/-- Statistical impossibility when `2 ≤ n` and `1 ≤ rounds`: no `Game.IndistinguishableWithin`
bound under `ucWithinCalls` holds with `ε κ q < 1` at `q ≥ 5` (instantiated with
`C := Finset.univ.erase sender`; the fixed-`C` `(n - C.card + 4)`-call separation follows from
`ucWithinCalls_syncSigSenderForgeEnv` and `advantage_syncSigSenderForgeEnv_eq`). -/
theorem not_syncSig_indistinguishableWithin_of_honestSender {n : ℕ} (hn : 2 ≤ n)
    (S : WordSignatureScheme) {sender : Fin n} {rounds : ℕ} (hr : 1 ≤ rounds)
    (Sim : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) (SyncSigRealQ n) (SyncSigRealR n))
    {ε : ℕ → ℕ → ℝ≥0} {κ q : ℕ} (hq : 5 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (syncSigProtocol S n sender rounds))
        (ucGame (fSyncSigWord n sender rounds).toProtocol Sim) ucWithinCalls ε := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let C : Finset (Fin n) := Finset.univ.erase sender
  have hs : sender ∉ C := Finset.notMem_erase sender Finset.univ
  have hne : C.Nonempty := by
    obtain ⟨c, hc⟩ := exists_ne sender
    exact ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩⟩
  have hq' : n - C.card + 4 ≤ q := by
    have hcard : C.card = n - 1 := by simp [C]
    omega
  let forge : ℕ → List Bool → List Bool × List Bool := fun _ pk =>
    ([], if h : ∃ sig, S.verify pk [] sig = true then h.choose else [])
  intro hind
  have hadv := hind κ q ⟨C, syncSigSenderForgeEnv n sender C forge, []⟩
    ((ucWithinCalls_syncSigSenderForgeEnv sender C forge κ []).mono hq')
  rw [advantage_syncSigSenderForgeEnv_eq S hr hs hne Sim] at hadv
  have hone : Game.succProbability
      ((S.keyGen κ).eval.map fun kp => S.verify kp.1 (forge κ kp.1).1 (forge κ kp.1).2) = 1 :=
    Game.succProbability_eq_one_iff.mpr <|
      Probability.PMF.map_eq_pure_iff.mpr fun ⟨pk, sk⟩ hkp => by
        obtain ⟨sig, hsig⟩ := PMF.support_nonempty (S.sign sk []).eval
        have hex : ∃ s, S.verify pk [] s = true := ⟨sig, S.verify_sign κ pk sk hkp [] sig hsig⟩
        simpa [forge, hex] using hex.choose_spec
  exact not_le_of_gt hε (hone ▸ hadv)

/-- No `WordSignatureScheme` statistically realizes `fSyncSigWord` under `UC.Realizes` when `2 ≤ n`
and `1 ≤ rounds`. -/
theorem not_syncSig_realizes {n : ℕ} (hn : 2 ≤ n) (S : WordSignatureScheme) (sender : Fin n)
    {rounds : ℕ} (hr : 1 ≤ rounds) :
    ¬ Realizes (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds) := by
  intro hreal
  obtain ⟨Sim, _, _, hneg⟩ := hreal _ _ (dummyAdversary n _ _) 1
    (dummyAdversary_polyBounded n _ _)
  obtain ⟨ε, hεneg, hεbd⟩ := hneg (Polynomial.C 5)
  refine not_negligible_of_eventually_ge (c := 1) one_ne_zero
    (Filter.Eventually.of_forall fun κ => ?_) hεneg
  by_contra hlt
  refine not_syncSig_indistinguishableWithin_of_honestSender hn S (sender := sender) hr Sim
    (ε := fun k q' => if q' = 5 then ε k else 1) (κ := κ) (q := 5) le_rfl
    (by simpa using not_le.mp hlt) fun k q' test ht => ?_
  dsimp only
  split_ifs with hq
  · unfold ucWithinCalls at ht
    exact hεbd test.corrupted (fun _ _ => test.env k test.aux)
      (fun _ _ => by simpa [Polynomial.eval_C, hq] using ht) k test.aux
  · exact Game.advantage_le_one _ _

/-! ### 5. Boundary, non-vacuity, and negative-separation checks -/

private example (S : WordSignatureScheme) (κ : ℕ) :
    (syncSigHybrid S 2 0 1 κ {0}).IsExtQueryBounded 3 ∧
      ¬ (syncSigHybrid S 2 0 1 κ {0}).IsExtQueryBounded 2 :=
  ⟨by simpa [show ({(0 : Fin 2)} : Finset (Fin 2)) ≠ Finset.univ by decide] using
        isExtQueryBounded_syncSigHybrid S (0 : Fin 2) 1 κ {0},
   not_isExtQueryBounded_syncSigHybrid_two S κ le_rfl (by decide)⟩

private example (S : WordSignatureScheme) (κ qK B : ℕ)
    (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) :
    (syncSigSim S 2 0 0 κ {0}).IsBounded (max qK 2) ∧
      ¬ (syncSigSim S 2 0 1 κ {0}).IsExtQueryBounded B :=
  ⟨by simpa using isBounded_syncSigSim_zero S (0 : Fin 2) κ qK {0} hK,
   not_isExtQueryBounded_syncSigSim S (0 : Fin 2) κ {0} le_rfl B⟩

private example (S : WordSignatureScheme) (κ : ℕ)
    (Sim : ExecAdversary 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool))
      (SyncSigBackQ 3 (List Bool)) (SyncSigBackR 3 (List Bool))
      (SyncSigRealQ 3) (SyncSigRealR 3)) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (syncSigProtocol S 3 0 1))
        (ucGame (fSyncSigWord 3 0 1).toProtocol Sim) ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_syncSig_indistinguishableWithin_of_honestSender (by decide) S le_rfl Sim (κ := κ) (q := 5)
    le_rfl (by norm_num)

end Cslib.Crypto.Protocols.UC

end
