/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.ForgerCertificate
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Simulation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.Negligible

/-!
# Realizing `fSyncSigWord` and `fsyncSig` from EUF-CMA signatures over `fSyncNet`

Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`; see the
model boundary below). Proves that `syncSigProtocol S n sender rounds` (running over the
signature-free synchronous authenticated-round and round-`0` PKI channel
`fSyncNet n rounds (SyncSignedChain n)`) realizes `fSyncSigWord n sender rounds` and
`fsyncSig n sender rounds (List Bool)` with the straight-line lazy-signing simulator
`syncSigSim S n sender rounds` from any EUF-CMA `WordSignatureScheme` `S`.

## Proof outline

1. **Exact `0`-error endpoints (`eval_exec_syncSigProtocol_of_empty`,
   `eval_exec_syncSigProtocol_of_univ`).** Combine the identical-until-bad coupling
   `closeTo_syncSigReal_ideal` from `Simulation.lean` with `eq_of_closeTo_zero`: when `C = ∅`,
   `fSyncNet` rejects all injections so no forgery latches; when every party is corrupted,
   `honestSignersList C` is empty.
2. **Concrete `(n - C.card)`-loss multi-user EUF-CMA reduction
   (`advantage_syncSigProtocol_le_eufCma`).** A union bound over `honestSignersList C` (length
   `n - C.card`) and key-slot resampling via `ProbComp.eval_bind_pi_update` relate each honest
   signer's latch probability in `syncSigFrozenStep` to `syncSigForgerAt`, and averaging over
   `ProbComp.unifFin` yields factor `n - C.card` against `syncSigForger` (transferred to `fsyncSig`
   via `eval_exec_fSyncSigWord_eq`, plus pointwise `UC.advantage`).
3. **Dyadic reply-cut comparison and strict-PPT `EmulatesOn`.** Under a signature-length bound
   `sigBound` (from `SignatureScheme.exists_sign_length_bound`) and `Computational.ProtocolCap`,
   `RepliesFitOn.map_runWith_window_of_frozen` and `sum_fin_dyadic_split` give the exact scaling
   identity `succProbability_eufCmaGame_syncSigCutForger` with factor `dyadicSize (n - C.card)`.
   Combining with `isOraclePPT_syncSigCutForger`, `syncSigSim_isPPT`, and `isPPT_compSim_syncSigSim`
   yields `syncSig_emulatesOn_admissible` and `syncSig_emulatesOn_fsyncSig_admissible`.

## Model boundary (`#1212`, `#5293`, `#10521`)

* **Fixed `(n, rounds)` and exponential padding.** `n ≥ 1` and `rounds : ℕ` are fixed parameters;
  the strict-PPT certificates carry a potential-padding constant exponential in `n * rounds`
  (constant in `κ`, `replyBound`, and message/request lengths).
* **Profile restrictions (`#5293`, `#10521`).** `syncSigSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (not needed for `syncSig_dummy_witness` or the concrete advantage
  bounds) and restricts testers to `Computational.Profile.execCut` (`AdversaryCap` and
  `ProtocolCap` on `syncSigProtocol`). `syncSigTarget` is uncapped `Computational.Profile.all`
  without ideal-side `ExecCap` (`#10521`). Auxiliary-input samplers are uniform strict PPT.
* **Pull-based static-corruption model and remaining composition.** Results hold in this library's
  pull-based, static-corruption, adversary-scheduled synchronous model (not interactive Turing
  machine UC [Canetti2020]). Corrupted parties may register arbitrary (including rogue) keys in
  round `0`; `fSyncNet` provides no signatures or unforgeability. Closeness for
  `syncSigProtocol` underneath Dolev–Strong broadcast is proved in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/OfEUFCMA.lean`; the corresponding
  `Computational.EmulatesOn` theorem is left to follow-up work under `#1212`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.syncSigSource`, `Cslib.Crypto.Protocols.UC.syncSigTarget`: source and
  target `Computational.Profile`s for `syncSigProtocol` and `fSyncSigWord` / `fsyncSig`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_syncSigProtocol_of_empty`,
  `Cslib.Crypto.Protocols.UC.eval_exec_syncSigProtocol_of_univ`: exact `0`-error simulation when
  `C = ∅` or every party is corrupted.
* `Cslib.Crypto.Protocols.UC.advantage_syncSigProtocol_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.advantage_syncSigProtocol_fsyncSig_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.ucAdvantage_syncSigProtocol_le_eufCma`: concrete `(n - C.card)`-loss
  EUF-CMA advantage bounds (sampled and pointwise) against `fSyncSigWord` and `fsyncSig`.
* `Cslib.Crypto.Protocols.UC.succProbability_eufCmaGame_syncSigCutForger`: exact dyadic-scaled
  success-probability equality between `syncSigForger` and `syncSigCutForger`.
* `Cslib.Crypto.Protocols.UC.syncSigSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.syncSig_close`, `Cslib.Crypto.Protocols.UC.syncSig_witness`,
  `Cslib.Crypto.Protocols.UC.syncSig_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.syncSig_emulatesOn_admissible`,
  `Cslib.Crypto.Protocols.UC.syncSig_emulatesOn_fsyncSig_admissible`: strict-PPT computational UC
  emulation of `fSyncSigWord` and `fsyncSig` under `WordSignatureScheme.EUFCMA`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signatures from EUF-CMA (background; original multi-party model here).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Turing.MultiTapeTM (sortedFinsetList mem_sortedFinsetList)
open scoped ENNReal NNReal BigOperators

/-! ### Relating `syncSigForgeMachine` to `syncSigFrozenStep` and `syncSigProtocol` -/

private noncomputable abbrev signStep (S : WordSignatureScheme) (sk : List Bool)
    (req : Unit × List Bool) : StateT (List (List Bool)) PMF (List Bool) :=
  fun queried => (S.signingOracle sk req queried).eval

private noncomputable def forgeStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (sk : List Bool)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (t : SyncSigForgeState n × List (List Bool)) :
    PMF (SyncSigExecSpec n q × (SyncSigForgeState n × List (List Bool))) :=
  (ProbOracleComp.runWith (signStep S sk)
    (((syncSigForgeMachine S n sender rounds C target).handle q).run t.1) t.2).map
    fun x => (x.1.1, (x.1.2, x.2))

private noncomputable def localForgeStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (s : SyncSigForgeState n) : PMF (SyncSigExecSpec n q × SyncSigForgeState n) :=
  if s.latch.isSome then PMF.pure (syncSigExecDefault q, s)
  else (syncSigRoutedProtoStep S sender rounds C keys q s.net).eval.map fun r =>
    (r.1, ⟨s.keys, r.2, syncSigNextSigned S sender rounds C q s.net s.signed,
      syncSigNextLatch S sender rounds C q s.net s.signed s.latch⟩)

private theorem runWith_signStep_mapM_query (S : WordSignatureScheme) (sk : List Bool) :
    ∀ (msgs queried : List (List Bool)),
      ProbOracleComp.runWith (signStep S sk)
          (msgs.mapM fun m =>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), m)) queried =
        (msgs.mapM (S.sign sk)).eval.map fun sigs => (sigs, msgs.reverse ++ queried)
  | [], _ => by simp [ProbOracleComp.runWith_pure]
  | m :: ms, queried => by
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, signStep, WordSignatureScheme.signingOracle,
      SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      runWith_signStep_mapM_query S sk ms, PMF.bind_map, PMF.map_bind, PMF.pure_map,
      Function.comp_def, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem runWith_signStep_mapM_sample (S : WordSignatureScheme) (sk sk' : List Bool) :
    ∀ (msgs queried : List (List Bool)),
      ProbOracleComp.runWith (signStep S sk)
          (msgs.mapM fun m => (ProbOracleComp.sample (S.sign sk' m) :
            FunctionOracleComp Unit (List Bool))) queried =
        (msgs.mapM (S.sign sk')).eval.map fun sigs => (sigs, queried)
  | [], _ => by simp [ProbOracleComp.runWith_pure]
  | m :: ms, queried => by
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, Function.comp_def, runWith_signStep_mapM_sample S sk sk' ms]

private theorem forgeStep_map_fst {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (t : SyncSigForgeState n × List (List Bool))
    (hk : t.1.keys = Function.update keys target ⟨(keys target).pk, []⟩) :
    (forgeStep S sender rounds C target (keys target).sk q t).map (Prod.map id Prod.fst) =
      localForgeStep S sender rounds C keys q t.1 := by
  rcases t with ⟨⟨k, net, sg, latch⟩, queried⟩
  dsimp only at hk
  have hpk : ∀ i, (k i).pk = (keys i).pk := fun i => by
    rw [hk]
    by_cases hne : i = target <;> simp [hne]
  dsimp only [forgeStep, syncSigForgeMachine, StateT.run, localForgeStep]
  cases latch with
  | some fg => simp [ProbOracleComp.runWith_pure]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases q with ⟨i, x⟩ | _ | ⟨⟨i⟩⟩ | subQ
    · by_cases hi : i ∈ C
      · cases x <;> simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep,
          syncSigNextSigned, syncSigNextLatch, hi, ProbOracleComp.runWith_pure]
      · cases x with
        | readInbox =>
          simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigNextSigned,
            syncSigNextLatch, hi, ProbOracleComp.runWith_pure]
        | sendRound r chains =>
          by_cases hc : r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false
          · simp only [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep,
              syncSigNextSigned, syncSigNextLatch, hi, not_false_eq_true, hc, and_self,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte, signRoundBatch, signRoundBatchM,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              hpk i]
            by_cases ht : i = target
            · subst ht
              rw [ite_eq_left rfl, runWith_signStep_mapM_query]
              simp only [ProbComp.eval_map, PMF.bind_map, PMF.map_bind, PMF.map_comp,
                PMF.pure_map, Function.comp_def, Prod.map_apply, id_eq]
              exact PMF.bind_pure_comp _ _
            · have hsk : (k i).sk = (keys i).sk := by rw [hk, Function.update_of_ne ht]
              rw [ite_eq_right ht, runWith_signStep_mapM_sample, hsk]
              simp only [ProbComp.eval_map, PMF.bind_map, PMF.map_bind, PMF.map_comp,
                PMF.pure_map, Function.comp_def, Prod.map_apply, id_eq]
              exact PMF.bind_pure_comp _ _
          · simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigNextSigned,
              syncSigNextLatch, hi, hc, ProbOracleComp.runWith_pure]
    · simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigNextSigned, syncSigNextLatch,
        ProbOracleComp.runWith_pure]
    · dsimp only [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigNextSigned,
        syncSigNextLatch]
      by_cases hi : i ∈ C <;> simp [hi, hpk i, ProbOracleComp.runWith_pure]
    · rcases subQ with _ | (_ | _ | _ | _) <;>
        simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigNextSigned,
          syncSigNextLatch, ProbOracleComp.runWith_pure]

private structure ForgeInv {n : ℕ} (S : WordSignatureScheme) (C : Finset (Fin n))
    (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    (t : SyncSigForgeState n × List (List Bool)) : Prop where
  keysEq : t.1.keys = Function.update keys target ⟨(keys target).pk, []⟩
  honestPk : ∀ i, i ∉ C → t.1.net.pks i = none ∨ t.1.net.pks i = some (keys i).pk
  queriedSub : ∀ m ∈ t.2, m ∈ t.1.signed target
  latchOk : ∀ fg, t.1.latch = some fg →
    fg.signer ∉ C ∧ fg.msg ∉ t.1.signed fg.signer ∧
      S.verify (keys fg.signer).pk fg.msg fg.sig = true

private theorem forgeStep_inv_send {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    {s : SyncSigForgeState n} {queried : List (List Bool)}
    (h : ForgeInv S C target keys (s, queried))
    (hln : s.latch = none) (hpk : ∀ i, (s.keys i).pk = (keys i).pk)
    {i : Fin n} (hi : i ∉ C) (r : ℕ) (chains : Finset (SyncSigChain n (List Bool)))
    (hc : r = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false)
    {a t'} (hm : (a, t') ∈ (forgeStep S sender rounds C target (keys target).sk
      (.inl (i, .sendRound r chains)) (s, queried)).support) :
    ForgeInv S C target keys t' := by
  simp only [forgeStep, syncSigForgeMachine, StateT.run, hln, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, syncSigForgeLive, hi, hc, and_self, signRoundBatchM,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
    hpk i] at hm
  have hsendPk : ∀ pkts j, j ∉ C →
      ((s.net.registerKey i (keys i).pk).onInput rounds i (.sendRound r pkts)).2.pks j = none ∨
      ((s.net.registerKey i (keys i).pk).onInput rounds i (.sendRound r pkts)).2.pks j =
        some (keys j).pk := fun _ j hj => by
    dsimp only [SyncNetState.onInput]
    split_ifs <;>
      exact syncNet_registerKey_honestPk h.honestPk i (keys i).pk (fun _ => rfl) j hj
  by_cases ht : i = target
  · subst ht
    simp only [↓reduceIte, runWith_signStep_mapM_query, PMF.map_comp, PMF.bind_map, PMF.map_bind,
      PMF.pure_map, Function.comp_def, Prod.map_apply, id_eq, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨_, -, -, rfl⟩ := hm
    refine ⟨h.keysEq, hc.1 ▸ hsendPk _, fun msg hmsg => ?_, fun _ hf => by simp at hf⟩
    simp only [Function.update_self, Finset.mem_union, Finset.mem_image]
    rcases List.mem_append.mp hmsg with hm1 | hm2
    · obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm1)
      exact Or.inl ⟨ch, (mem_sortedFinsetList _ _ _).mp hch, rfl⟩
    · exact Or.inr (h.queriedSub msg hm2)
  · simp only [ht, ↓reduceIte, runWith_signStep_mapM_sample, PMF.map_comp, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, Function.comp_def, Prod.map_apply, id_eq,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    obtain ⟨_, -, -, rfl⟩ := hm
    refine ⟨h.keysEq, hc.1 ▸ hsendPk _, fun msg hmsg => ?_, fun _ hf => by simp at hf⟩
    simpa [Function.update_of_ne (Ne.symm ht)] using h.queriedSub msg hmsg

private theorem forgeStep_inv_sub {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    {s : SyncSigForgeState n} {queried : List (List Bool)}
    (h : ForgeInv S C target keys (s, queried))
    (subQ : RoutedNetQ n (SyncNetIn (SyncSignedChain n)) (SyncNetBackQ n (SyncSignedChain n))) :
    ForgeInv S C target keys
      ({ s with
        net := (routedPure C (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds)
          subQ s.net).2
        latch := match subQ with
          | .inr .advanceRound =>
            if s.net.currentRound < rounds ∧
                ∀ i : Fin n, i ∉ s.net.corrupt → s.net.ready i = true then
              findSyncSigForgery S sender C s.net.pks s.net.currentRound s.signed s.net.injected
            else none
          | _ => none }, queried) := by
  refine ⟨h.keysEq, fun j hj => ?_, h.queriedSub, fun fg hfg => ?_⟩
  · rcases subQ with ⟨i, x⟩ | bq
    · rw [routedPure_inl]
      by_cases hi : i ∈ C
      · cases x with
        | registerKey pk =>
          simpa [hi, SyncNetState.onInput] using
            syncNet_registerKey_honestPk h.honestPk i pk (absurd hi) j hj
        | readInbox => simpa [hi, SyncNetState.onInput] using h.honestPk j hj
        | sendRound _ _ =>
          simp only [hi, ↓reduceIte, SyncNetState.onInput]
          split_ifs <;> exact h.honestPk j hj
      · simp [hi, h.honestPk j hj]
    · rw [routedPure_inr, SyncNetState.onBackdoor_pks]
      exact h.honestPk j hj
  · rcases subQ with _ | (_ | _ | _ | _) <;> dsimp only at hfg
    all_goals try cases hfg
    split_ifs at hfg
    obtain ⟨hnotC, hns, ⟨pk, hpkf, hv⟩, -⟩ := findSyncSigForgery_eq_some hfg
    rcases h.honestPk fg.signer hnotC with h0 | h1
    · exact absurd (h0.symm.trans hpkf) (by simp)
    · exact ⟨hnotC, hns, Option.some.inj (hpkf.symm.trans h1) ▸ hv⟩

private theorem forgeStep_live_pure {n : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {rounds : ℕ} {C : Finset (Fin n)} {target : Fin n} {keys : Fin n → SyncSigKeyPair}
    {q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n}
    {s s' : SyncSigForgeState n} {queried : List (List Bool)} {r a : SyncSigExecSpec n q}
    {t' : SyncSigForgeState n × List (List Bool)} (hln : s.latch = none)
    (hm : (a, t') ∈ (forgeStep S sender rounds C target (keys target).sk q (s, queried)).support)
    (hp : syncSigForgeLive S sender rounds C target (fun m => ProbOracleComp.query ((), m))
      q s = pure (r, s')) (hs' : ForgeInv S C target keys (s', queried)) :
    ForgeInv S C target keys t' := by
  simp only [forgeStep, syncSigForgeMachine, StateT.run, hln, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, hp, ProbOracleComp.runWith_pure, PMF.pure_map,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
  exact hm.2 ▸ hs'

private theorem forgeStep_inv_party {n : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {rounds : ℕ} {C : Finset (Fin n)} {target : Fin n} {keys : Fin n → SyncSigKeyPair}
    {s : SyncSigForgeState n} {queried : List (List Bool)} {i : Fin n}
    {x : SyncSigIn n (List Bool)} {a t'} (h : ForgeInv S C target keys (s, queried))
    (hln : s.latch = none) (hpk : ∀ j, (s.keys j).pk = (keys j).pk)
    (hm : (a, t') ∈ (forgeStep S sender rounds C target (keys target).sk
      (.inl (i, x)) (s, queried)).support) : ForgeInv S C target keys t' := by
  by_cases hi : i ∈ C
  · exact forgeStep_live_pure hln hm (r := none) (by simp [syncSigForgeLive, hi]) h
  cases x with
  | readInbox =>
    exact forgeStep_live_pure hln hm (r := some (.inbox s.net.currentRound
      ((verifiedInbox S sender s.net.pks s.net.currentRound
        (if s.net.currentRound = 0 then ∅ else s.net.prevInbox i)).image SyncSignedChain.toChain)))
      (by simp [syncSigForgeLive, hi]) h
  | sendRound r chains =>
    by_cases hc : r = s.net.currentRound ∧ s.net.currentRound < rounds ∧ s.net.ready i = false
    · exact forgeStep_inv_send S sender rounds C target keys h hln hpk hi r chains hc hm
    exact forgeStep_live_pure hln hm (r := some .ack) (by simp [syncSigForgeLive, hi, hc]) h

private theorem forgeStep_inv_pub {n : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {rounds : ℕ} {C : Finset (Fin n)} {target : Fin n} {keys : Fin n → SyncSigKeyPair}
    {s : SyncSigForgeState n} {queried : List (List Bool)} {i : Fin n} {a t'}
    (h : ForgeInv S C target keys (s, queried)) (hln : s.latch = none)
    (hpki : (s.keys i).pk = (keys i).pk)
    (hm : (a, t') ∈ (forgeStep S sender rounds C target (keys target).sk
      (.inr (.inr (.inl (.publishKey i)))) (s, queried)).support) :
    ForgeInv S C target keys t' := by
  by_cases hi : i ∈ C
  · exact forgeStep_live_pure hln hm (r := (Sum.inr (Sum.inl SyncSigNetR.ack) : SyncSigRealR n))
      (by simp [syncSigForgeLive, hi]) h
  exact forgeStep_live_pure hln hm (r := (Sum.inr (Sum.inl SyncSigNetR.ack) : SyncSigRealR n))
    (s' := { s with net := s.net.registerKey i (keys i).pk })
    (by simp [syncSigForgeLive, hi, hpki])
    ⟨h.keysEq, syncNet_registerKey_honestPk h.honestPk i _ (fun _ => rfl),
      h.queriedSub, h.latchOk⟩

private theorem forgeStep_preserves_inv {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    (t : SyncSigForgeState n × List (List Bool)) (h : ForgeInv S C target keys t)
    (a : SyncSigExecSpec n q) (t' : SyncSigForgeState n × List (List Bool))
    (hm : (a, t') ∈ (forgeStep S sender rounds C target (keys target).sk q t).support) :
    ForgeInv S C target keys t' := by
  rcases t with ⟨s, queried⟩
  have hpk : ∀ i, (s.keys i).pk = (keys i).pk := fun i =>
    h.keysEq ▸ by by_cases hne : i = target <;> simp [hne]
  cases hln : s.latch with
  | some _ =>
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp
      (by simpa [forgeStep, syncSigForgeMachine, StateT.run, hln] using hm))).2 ▸ h
  | none =>
    rcases q with ⟨i, x⟩ | _ | ⟨⟨i⟩⟩ | subQ
    · exact forgeStep_inv_party h hln hpk hm
    · exact forgeStep_live_pure hln hm rfl h
    · exact forgeStep_inv_pub h hln (hpk i) hm
    · exact forgeStep_live_pure hln hm rfl (forgeStep_inv_sub S sender rounds C target keys h subQ)

private theorem forgeStep_keys_const {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    {q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n}
    {t t' : SyncSigForgeState n × List (List Bool)} {r : SyncSigExecSpec n q}
    (hkt : t.1.keys = Function.update keys target ⟨(keys target).pk, []⟩)
    (hm : (r, t') ∈ (forgeStep S sender rounds C target (keys target).sk q t).support) :
    t'.1.keys = Function.update keys target ⟨(keys target).pk, []⟩ := by
  have hm' : (r, t'.1) ∈ (localForgeStep S sender rounds C keys q t.1).support := by
    rw [← forgeStep_map_fst S sender rounds C target keys q t hkt]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, t'), hm, rfl⟩
  dsimp only [localForgeStep] at hm'
  split_ifs at hm'
  · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm')).2 ▸ hkt
  · obtain ⟨_, -, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
    exact (Prod.mk.inj he).2 ▸ hkt

private theorem map_runWith_forgeStep_eq_frozen {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    (P : ProbOracleComp (SyncSigExecSpec n) Bool) :
    let keys₀ := Function.update keys target ⟨(keys target).pk, []⟩
    (ProbOracleComp.runWith (forgeStep S sender rounds C target (keys target).sk) P
        ({ keys := keys₀, net := { corrupt := C } }, [])).map (fun x => x.2.1.latch) =
      (ProbOracleComp.runWith (syncSigFrozenStep S sender rounds C keys) P (syncSigJointInit C)).map
        (fun x => x.2.latch) := by
  intro keys₀
  have h1 : ∀ (prog : ProbOracleComp (SyncSigExecSpec n) Bool)
      (t : SyncSigForgeState n × List (List Bool)), t.1.keys = keys₀ →
      (ProbOracleComp.runWith (forgeStep S sender rounds C target (keys target).sk) prog t).map
          (Prod.map id Prod.fst) =
        ProbOracleComp.runWith (localForgeStep S sender rounds C keys) prog t.1 := by
    intro prog
    induction prog using ProbOracleComp.induction with
    | pure a =>
      intro t _
      simp [ProbOracleComp.runWith_pure]
    | sample_bind _ cont ih =>
      intro t ht
      simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun i => ih i t ht)
    | query_bind q cont ih =>
      intro t ht
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      rw [← forgeStep_map_fst S sender rounds C target keys q t ht, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨r, t'⟩ hm =>
        ih r t' (forgeStep_keys_const S sender rounds C target keys ht hm)
  have h2 := ProbOracleComp.runWith_map_state (syncSigFrozenStep S sender rounds C keys)
    (localForgeStep S sender rounds C keys)
    (fun s : SyncSigJointState n => (⟨keys₀, s.net, s.signed, s.latch⟩ : SyncSigForgeState n))
    (fun q s => by
      dsimp only [syncSigFrozenStep, localForgeStep, syncSigRealStep]
      split_ifs <;> simp [PMF.map_comp, Function.comp_def])
    P (syncSigJointInit C)
  have ha := congrArg (PMF.map fun x : Bool × SyncSigForgeState n => x.2.latch)
    (h1 P ({ keys := keys₀, net := { corrupt := C } }, []) rfl)
  have hb := congrArg (PMF.map fun x : Bool × SyncSigForgeState n => x.2.latch) h2
  simp only [PMF.map_comp, Function.comp_def] at ha hb
  exact ha.trans hb.symm

private def forgeOut {n : ℕ} (target : Fin n) (latch : Option (SyncSigForgery n)) :
    List Bool × List Bool :=
  match latch with
  | some fg => if fg.signer = target then (fg.msg, fg.sig) else ([], [])
  | none => ([], [])

private noncomputable abbrev forgeWin {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (P : ProbOracleComp (SyncSigExecSpec n) Bool) (target : Fin n) : PMF Bool :=
  (ProbOracleComp.runWith (forgeStep S sender rounds C target (keys target).sk) P
    ({ keys := Function.update keys target ⟨(keys target).pk, []⟩,
       net := { corrupt := C } }, [])).map fun x =>
    let o := forgeOut target x.2.1.latch
    !x.2.2.contains o.1 && S.verify (keys target).pk o.1 o.2

private theorem getD_honestSignersList_notMem {n : ℕ} (C : Finset (Fin n)) (d : Fin n)
    {k : ℕ} (hk : k < (honestSignersList C).length) :
    (honestSignersList C).getD k d ∉ C := by
  rw [← mem_honestSignersList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]
  exact List.getElem_mem hk

private theorem eval_eufCmaGame_eq (S : WordSignatureScheme) (adv : Forger) (κ : ℕ) :
    (S.eufCmaGame adv κ).eval = (S.keyGen κ).eval.bind fun kp =>
      (ProbOracleComp.runWith (signStep S kp.2) (adv κ kp.1) []).map fun out =>
        !out.2.contains out.1.1 && S.verify kp.1 out.1.1 out.1.2 := by
  simp only [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  rfl

private theorem eval_eufCmaGame_forgerAt {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) {target : Fin n} (ht : target ∉ C) :
    (S.eufCmaGame (syncSigForgerAt S n sender rounds C Z draw target) κ).eval =
      (draw κ).eval.bind fun z => (sampleHonestKeys S n κ C).eval.bind fun keys =>
        forgeWin S sender rounds C keys (Z κ z) target := by
  rw [eval_eufCmaGame_eq]
  have hres : (S.keyGen κ).eval.bind (fun kp => (sampleHonestKeys S n κ C).eval.map fun keys =>
      Function.update keys target ⟨kp.1, kp.2⟩) = (sampleHonestKeys S n κ C).eval := by
    have h := ProbComp.eval_bind_pi_update
      (fun i : Fin n => if i ∈ C then pure ⟨[], []⟩
        else (fun p => (⟨p.1, p.2⟩ : SyncSigKeyPair)) <$> S.keyGen κ) target
    simpa only [sampleHonestKeys, ht, ↓reduceIte, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def] using h
  have hL : ∀ kp : List Bool × List Bool,
      (ProbOracleComp.runWith (signStep S kp.2)
        (syncSigForgerAt S n sender rounds C Z draw target κ kp.1) []).map
        (fun out => !out.2.contains out.1.1 && S.verify kp.1 out.1.1 out.1.2) =
      (draw κ).eval.bind fun z => (sampleHonestKeys S n κ C).eval.bind fun keys =>
        forgeWin S sender rounds C (Function.update keys target ⟨kp.1, kp.2⟩) (Z κ z) target :=
    fun kp => by
      simp only [syncSigForgerAt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind _) (funext fun keys => ?_))
      dsimp only [Machine.runFrom, Machine.handler]
      refine (congrArg (fun μ => PMF.bind μ _) (ProbOracleComp.runWith_run_interpret
        (syncSigForgeMachine S n sender rounds C target).handle (signStep S kp.2)
        (Z κ z) _ [])).trans ?_
      simp only [PMF.bind_map, forgeWin, forgeOut, Function.update_self, Function.update_idem]
      exact PMF.bind_pure_comp _ _
  simp_rw [hL]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using
    congrArg (fun μ => μ.bind (forgeWin S sender rounds C · (Z κ z) target)) hres

private theorem frozen_latch_honest {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (P : ProbOracleComp (SyncSigExecSpec n) Bool) {x}
    (hx : x ∈ (ProbOracleComp.runWith (syncSigFrozenStep S sender rounds C keys) P
      (syncSigJointInit C)).support) {fg} (hfg : x.2.latch = some fg) : fg.signer ∉ C :=
  ProbOracleComp.runWith_invariant (syncSigFrozenStep S sender rounds C keys)
    (fun st => ∀ fg', st.latch = some fg' → fg'.signer ∉ C)
    (fun q st hst _ _ hm fg' hfg' => by
      dsimp only [syncSigFrozenStep] at hm
      split_ifs at hm with hl
      · exact hst fg' ((Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ hfg')
      · obtain ⟨_, -, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        simp only [← (Prod.mk.inj he).2, syncSigNextLatch, Option.not_isSome_iff_eq_none.mp hl,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfg'
        rcases q with _ | _ | _ | _ | (_ | _ | _ | _) <;> dsimp only at hfg'
        all_goals try cases hfg'
        split_ifs at hfg'
        exact (findSyncSigForgery_eq_some hfg').1)
    P (syncSigJointInit C) (fun _ h => by cases h) x.1 x.2 hx fg hfg

private theorem frozen_bad_le_sum_forgerAt {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (P : ProbOracleComp (SyncSigExecSpec n) Bool) :
    let hs := honestSignersList C
    (ProbOracleComp.runWith (syncSigFrozenStep S sender rounds C keys) P
        (syncSigJointInit C)).toOuterMeasure {x | x.2.latch.isSome = true} ≤
      ∑ idx : Fin hs.length,
        forgeWin S sender rounds C keys P (hs.getD idx.val sender) true := by
  intro hs
  set μF := ProbOracleComp.runWith (syncSigFrozenStep S sender rounds C keys) P (syncSigJointInit C)
  have hsub : μF.toOuterMeasure {x | x.2.latch.isSome = true} ≤
      ∑ idx : Fin hs.length, μF.toOuterMeasure
        {x | x.2.latch.map SyncSigForgery.signer = some (hs.getD idx.val sender)} := by
    refine (PMF.toOuterMeasure_mono μF (t := ⋃ idx : Fin hs.length,
      {x | x.2.latch.map SyncSigForgery.signer = some (hs.getD idx.val sender)}) ?_).trans
      ((MeasureTheory.measure_iUnion_le _).trans_eq (tsum_fintype _))
    rintro x ⟨hl, hx⟩
    obtain ⟨fg, hfg⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
      (mem_honestSignersList.mpr (frozen_latch_honest S sender rounds C keys P hx hfg))
    exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩,
      by simp [hfg, hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hget]⟩
  refine hsub.trans (Finset.sum_le_sum fun idx _ => ?_)
  set target := hs.getD idx.val sender
  have heq := congrArg (fun μ => μ.toOuterMeasure
    {l : Option (SyncSigForgery n) | l.map SyncSigForgery.signer = some target})
    (map_runWith_forgeStep_eq_frozen S sender rounds C target keys P)
  simp only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] at heq
  dsimp only [μF]
  rw [← heq]
  refine (PMF.toOuterMeasure_mono _ ?_).trans_eq
    ((PMF.toOuterMeasure_map_apply _ _ _).symm.trans (PMF.toOuterMeasure_apply_singleton _ _))
  rintro ⟨a, sF, queried⟩ ⟨hmap, hsupp⟩
  have hfi := ProbOracleComp.runWith_invariant (forgeStep S sender rounds C target (keys target).sk)
    (ForgeInv S C target keys) (forgeStep_preserves_inv S sender rounds C target keys) P _
    ⟨rfl, fun _ _ => Or.inl rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    a (sF, queried) hsupp
  cases hfg : sF.latch with
  | none => simp [hfg] at hmap
  | some fg =>
    have hsg : fg.signer = target := by simpa [hfg] using hmap
    obtain ⟨-, hns, hv⟩ := hfi.latchOk fg hfg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, forgeOut, hfg, ← hsg, ↓reduceIte, hv,
      Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact fun hq => hns (hsg ▸ hfi.queriedSub fg.msg hq)

/-! ### Exact `0`-error endpoints and concrete `(n - C.card)`-loss EUF-CMA bounds -/

private theorem routedProtoStep_empty_inv {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    {net net' : SyncNetState n (SyncSignedChain n)} {r}
    (hcor : net.corrupt = ∅) (hinj : ∀ j, net.injected j = ∅)
    (hr : (r, net') ∈ (syncSigRoutedProtoStep S sender rounds ∅ keys q net).eval.support) :
    net'.corrupt = ∅ ∧ ∀ j, net'.injected j = ∅ := by
  rcases q with ⟨i, _ | ⟨rd, chs⟩⟩ | _ | ⟨⟨i⟩⟩ | ⟨i, _⟩ | (_ | _ | ⟨j, pkt⟩ | _)
  all_goals
    simp only [syncSigRoutedProtoStep, syncSigProtocolStep, Finset.notMem_empty, ↓reduceIte,
      routedPure_inl, routedPure_inr, SyncNetState.onBackdoor, hcor, Finset.not_nonempty_empty,
      false_and, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
  all_goals try exact hr.2 ▸ ⟨hcor, hinj⟩
  · by_cases hc : rd = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false
    · simp only [hc, and_self, ↓reduceIte, ProbComp.eval_map, PMF.map_comp,
        PMF.mem_support_map_iff, Function.comp_def, Prod.mk.injEq] at hr
      obtain ⟨_, -, -, rfl⟩ := hr
      dsimp only [SyncNetState.onInput, SyncNetState.registerKey]
      split_ifs <;> exact ⟨hcor, hinj⟩
    · simp only [hc, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
      exact hr.2 ▸ ⟨hcor, hinj⟩
  · rw [hr.2]
    dsimp only [SyncNetState.registerKey]
    split_ifs <;> exact ⟨hcor, hinj⟩
  · rw [hr.2]
    split_ifs
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨hcor, hinj⟩

/-- Exact `0`-error simulation (honest completeness) when no party is corrupted (`C = ∅`):
`fSyncNet` rejects all adversary injections, so no forgery can ever be latched and
`syncSigProtocol` matches `fSyncSigWord` identically for every adversary and environment. -/
theorem eval_exec_syncSigProtocol_of_empty {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (syncSigProtocol S n sender rounds) A ∅ Z κ z).eval =
      (exec (fSyncSigWord n sender rounds).toProtocol
        (compSim (syncSigSim S n sender rounds) A) ∅ Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim, eval_exec_syncSigReal_eq_joint,
    eval_exec_syncSigIdeal_eq_joint]
  refine PMF.bind_congr_on_support _ _ _ fun keys hk => eq_of_closeTo_zero ?_
  have hzero : (ProbOracleComp.runWith (syncSigFrozenStep S sender rounds ∅ keys)
      (absorbAdversary ∅ A Z κ z) (syncSigJointInit ∅)).toOuterMeasure
      {x | x.2.latch.isSome = true} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun ⟨a, s⟩ hsupp hl => ?_
    have hinv := ProbOracleComp.runWith_invariant (syncSigFrozenStep S sender rounds ∅ keys)
      (fun st => st.net.corrupt = ∅ ∧ (∀ j, st.net.injected j = ∅) ∧ st.latch = none)
      (fun q st ⟨hcor, hinj, hln⟩ _ _ hm => by
        simp only [syncSigFrozenStep, hln, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          syncSigRealStep, PMF.mem_support_map_iff] at hm
        obtain ⟨⟨_, net'⟩, hr, he⟩ := hm
        rw [← (Prod.mk.inj he).2]
        obtain ⟨hc', hi'⟩ := routedProtoStep_empty_inv S sender rounds keys q hcor hinj hr
        refine ⟨hc', hi', ?_⟩
        dsimp only [syncSigNextLatch]
        rcases q with _ | _ | _ | _ | (_ | _ | _ | _) <;>
          simp [findSyncSigForgery, verifiedInjectedEntries, hinj, sortedFinsetList])
      _ (syncSigJointInit ∅) ⟨rfl, fun _ => rfl, rfl⟩ a s hsupp
    simp [hinv.2.2] at hl
  exact hzero ▸ closeTo_syncSigReal_ideal (rounds := rounds) (sender := sender)
    (syncSigKeysOk_of_mem_support hk) (absorbAdversary ∅ A Z κ z)

/-- Exact `0`-error simulation when every party is corrupted (`C = Finset.univ`): there is no
honest signer to forge against, so `syncSigProtocol` matches `fSyncSigWord` identically. -/
theorem eval_exec_syncSigProtocol_of_univ {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (syncSigProtocol S n sender rounds) A Finset.univ Z κ z).eval =
      (exec (fSyncSigWord n sender rounds).toProtocol
        (compSim (syncSigSim S n sender rounds) A) Finset.univ Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim, eval_exec_syncSigReal_eq_joint,
    eval_exec_syncSigIdeal_eq_joint]
  refine PMF.bind_congr_on_support _ _ _ fun keys hk => ?_
  have hcl := closeTo_syncSigReal_ideal (rounds := rounds) (sender := sender)
    (syncSigKeysOk_of_mem_support hk) (absorbAdversary Finset.univ A Z κ z)
  have hle := frozen_bad_le_sum_forgerAt S sender rounds Finset.univ keys
    (absorbAdversary Finset.univ A Z κ z)
  have hlen : (honestSignersList (Finset.univ : Finset (Fin n))).length = 0 := by
    simp [length_honestSignersList]
  have h0 : ∑ idx : Fin (honestSignersList (Finset.univ : Finset (Fin n))).length,
      forgeWin S sender rounds Finset.univ keys (absorbAdversary Finset.univ A Z κ z)
        ((honestSignersList Finset.univ).getD idx.val sender) true = 0 :=
    Finset.sum_eq_zero fun idx _ => absurd idx.isLt (by omega)
  exact eq_of_closeTo_zero (hcl.mono (hle.trans_eq h0))

private theorem sum_eufCmaGame_forgerAt_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) :
    ∑ idx : Fin (honestSignersList C).length,
        (S.eufCmaGame (syncSigForgerAt S n sender rounds C Z draw
          ((honestSignersList C).getD idx.val sender)) κ).eval true =
      ((n - C.card : ℕ) : ℝ≥0∞) *
        (S.eufCmaGame (syncSigForger S n sender rounds C Z draw) κ).eval true := by
  rw [← length_honestSignersList C]
  cases hlen : (honestSignersList C).length with
  | zero => simp
  | succ k =>
    have hgame : (S.eufCmaGame (syncSigForger S n sender rounds C Z draw) κ).eval =
        (PMF.uniformOfFintype (Fin (k + 1))).bind fun idx =>
          (S.eufCmaGame (syncSigForgerAt S n sender rounds C Z draw
            ((honestSignersList C).getD idx.val sender)) κ).eval := by
      rw [eval_eufCmaGame_eq]
      dsimp only [syncSigForger]
      simp only [hlen, Nat.succ_ne_zero, ↓reduceIte, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_map,
        Function.comp_def, eval_eufCmaGame_eq]
      let g (kp : List Bool × List Bool) (j : ℕ) : PMF Bool :=
        (ProbOracleComp.runWith (signStep S kp.2) (syncSigForgerAt S n sender rounds C Z draw
          ((honestSignersList C).getD j sender) κ kp.1) []).map fun out =>
            !out.2.contains out.1.1 && S.verify kp.1 out.1.1 out.1.2
      exact (congrArg (PMF.bind (S.keyGen κ).eval) (funext fun kp =>
        congrArg (fun r => (PMF.uniformOfFintype (Fin (r + 1))).bind fun x => g kp x.val)
          (show (honestSignersList C).length - 1 = k by omega))).trans (PMF.bind_comm _ _ _)
    rw [hgame, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum, ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast Nat.succ_ne_zero k) (ENNReal.natCast_ne_top _),
      one_mul]

private theorem tsum_bind_le_add {α β : Type} (μ : PMF α) (ν : PMF β)
    (f g e : α → β → ℝ≥0∞) (h : ∀ a b, b ∈ ν.support → f a b ≤ g a b + e a b) :
    ∑' a, μ a * ∑' b, ν b * f a b ≤
      (∑' a, μ a * ∑' b, ν b * g a b) + ∑' a, μ a * ∑' b, ν b * e a b := by
  rw [← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_add, ← tsum_add]
  refine mul_le_mul_right (tsum_le_tsum fun b => ?_) _
  by_cases hb : b ∈ ν.support
  · rw [← mul_add]
    exact mul_le_mul_right (h a b hb) _
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hb]

private theorem tsum_swap_fin {α β : Type} {k : ℕ} (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞)
    (f : α → β → Fin k → ℝ≥0∞) :
    ∑' a, w₁ a * ∑' b, w₂ b * ∑ i, f a b i = ∑ i, ∑' a, w₁ a * ∑' b, w₂ b * f a b i := by
  simp_rw [Finset.mul_sum, show ∀ g : Fin k → ℝ≥0∞, ∑ i, g i = ∑' i, g i from
    fun g => (tsum_fintype g).symm, ← ENNReal.tsum_mul_left]
  simp_rw [show ∀ a, ∑' b, ∑' i, w₁ a * (w₂ b * f a b i) =
    ∑' i, ∑' b, w₁ a * (w₂ b * f a b i) from fun _ => tsum_comm]
  exact tsum_comm

/-- Concrete `(n - C.card)`-loss multi-user EUF-CMA advantage bound for `syncSigProtocol` against
`fSyncSigWord` on sampled auxiliary inputs, for every static corruption set `C : Finset (Fin n)`,
adversary `A`, environment `Z`, sampler `draw`, and security parameter `κ`. -/
theorem advantage_syncSigProtocol_le_eufCma {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (syncSigProtocol S n sender rounds) A C Z) draw κ)
        (Computational.sampled (exec (fSyncSigWord n sender rounds).toProtocol
          (compSim (syncSigSim S n sender rounds) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability
          (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval :=
  by
  let Z' := absorbAdversary C A Z
  let hs := honestSignersList C
  let err (z : List Bool) (keys : Fin n → SyncSigKeyPair) : ℝ≥0∞ :=
    ∑ idx : Fin hs.length, forgeWin S sender rounds C keys (Z' κ z) (hs.getD idx.val sender) true
  have herr : ∑' z, (draw κ).eval z * ∑' keys, (sampleHonestKeys S n κ C).eval keys * err z keys =
      ((n - C.card : ℕ) : ℝ≥0∞) *
        (S.eufCmaGame (syncSigForger S n sender rounds C Z' draw) κ).eval true := by
    rw [← sum_eufCmaGame_forgerAt_eq S sender rounds κ C Z' draw, tsum_swap_fin]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [eval_eufCmaGame_forgerAt S sender rounds κ C Z' draw
      (getD_honestSignersList_notMem C sender idx.isLt)]
    simp only [PMF.bind_apply, hs]
  have hbd : ∀ z keys, keys ∈ (sampleHonestKeys S n κ C).eval.support →
      ((ProbOracleComp.runWith (syncSigRealStep S sender rounds C keys) (Z' κ z)
          (syncSigJointInit C)).map Prod.fst) true ≤
        ((ProbOracleComp.runWith (syncSigIdealStep S sender rounds C keys) (Z' κ z)
          (syncSigJointInit C)).map Prod.fst) true + err z keys ∧
      ((ProbOracleComp.runWith (syncSigIdealStep S sender rounds C keys) (Z' κ z)
          (syncSigJointInit C)).map Prod.fst) true ≤
        ((ProbOracleComp.runWith (syncSigRealStep S sender rounds C keys) (Z' κ z)
          (syncSigJointInit C)).map Prod.fst) true + err z keys := fun z keys hk => by
    have hcl := (closeTo_syncSigReal_ideal (rounds := rounds) (sender := sender)
      (syncSigKeysOk_of_mem_support hk) (Z' κ z)).mono
      (frozen_bad_le_sum_forgerAt S sender rounds C keys (Z' κ z))
    simpa only [PMF.toOuterMeasure_apply_singleton] using And.intro (hcl {true}) (hcl.symm {true})
  have htop : ((n - C.card : ℕ) : ℝ≥0∞) *
      (S.eufCmaGame (syncSigForger S n sender rounds C Z' draw) κ).eval true ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)
  have hR : ∀ z, (exec (syncSigProtocol S n sender rounds) A C Z κ z).eval =
      (sampleHonestKeys S n κ C).eval.bind fun keys =>
        (ProbOracleComp.runWith (syncSigRealStep S sender rounds C keys) (Z' κ z)
          (syncSigJointInit C)).map Prod.fst := fun z => by
    rw [exec_eq_exec_dummy, eval_exec_syncSigReal_eq_joint]
  have hI : ∀ z, (exec (fSyncSigWord n sender rounds).toProtocol
        (compSim (syncSigSim S n sender rounds) A) C Z κ z).eval =
      (sampleHonestKeys S n κ C).eval.bind fun keys =>
        (ProbOracleComp.runWith (syncSigIdealStep S sender rounds C keys) (Z' κ z)
          (syncSigJointInit C)).map Prod.fst := fun z => by
    rw [exec_compSim, eval_exec_syncSigIdeal_eq_joint]
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_succProbability,
    ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  refine Game.advantage_le_of_apply_le htop ?_ ?_ <;>
    simp only [Computational.sampled, hR, hI, PMF.bind_apply]
  · exact (tsum_bind_le_add _ _ _ _ err fun z k hk => (hbd z k hk).1).trans_eq (congrArg _ herr)
  · exact (tsum_bind_le_add _ _ _ _ err fun z k hk => (hbd z k hk).2).trans_eq (congrArg _ herr)

/-- Concrete `(n - C.card)`-loss multi-user EUF-CMA advantage bound for `syncSigProtocol` against
`fsyncSig n sender rounds (List Bool)` on sampled auxiliary inputs. -/
theorem advantage_syncSigProtocol_fsyncSig_le_eufCma {n : ℕ} (S : WordSignatureScheme)
    (sender : Fin n) (rounds : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (syncSigProtocol S n sender rounds) A C Z) draw κ)
        (Computational.sampled (exec (fsyncSig n sender rounds (List Bool)).toProtocol
          (compSim (syncSigSim S n sender rounds) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability
          (S.eufCmaGame (syncSigForger S n sender rounds C (absorbAdversary C A Z) draw) κ).eval :=
  by
  have heq : Computational.sampled (exec (fsyncSig n sender rounds (List Bool)).toProtocol
        (compSim (syncSigSim S n sender rounds) A) C Z) draw κ =
      Computational.sampled (exec (fSyncSigWord n sender rounds).toProtocol
        (compSim (syncSigSim S n sender rounds) A) C Z) draw κ :=
    congrArg (PMF.bind _) (funext fun z => (eval_exec_fSyncSigWord_eq sender rounds _ C Z κ z).symm)
  rw [heq]
  exact advantage_syncSigProtocol_le_eufCma S sender rounds A C Z draw κ

/-- Pointwise `UC.advantage` specialization of `advantage_syncSigProtocol_le_eufCma` at a fixed
auxiliary word `z : List Bool`. -/
theorem ucAdvantage_syncSigProtocol_le_eufCma {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol
        A (compSim (syncSigSim S n sender rounds) A) C Z κ z ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame
          (syncSigForger S n sender rounds C (absorbAdversary C A Z) (fun _ => pure z)) κ).eval :=
  by
  simpa only [advantage, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using
    advantage_syncSigProtocol_le_eufCma S sender rounds A C Z (fun _ => pure z) κ

/-! ### Exact dyadic-scaled comparison with `syncSigCutForger` -/

private theorem forgeStep_init_support {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n)) {target : Fin n} (ht : target ∉ C)
    {kp : List Bool × List Bool} (hkp : kp ∈ (S.keyGen κ).eval.support)
    {keys : Fin n → SyncSigKeyPair} (hkeys : keys ∈ (sampleHonestKeys S n κ C).eval.support) :
    ((Function.update keys target ⟨kp.1, kp.2⟩, { corrupt := C }) : SyncSigProtoState n) ∈
      (corruptRouter C (syncSigProtocol S n sender rounds κ C)).init.eval.support := by
  change ((Function.update keys target ⟨kp.1, kp.2⟩, { corrupt := C }) : SyncSigProtoState n) ∈
    (syncSigProtocol S n sender rounds κ C).init.eval.support
  refine Eq.mpr (congrArg (fun p : ProbComp (SyncSigProtoState n) =>
    ((Function.update keys target ⟨kp.1, kp.2⟩, { corrupt := C }) : SyncSigProtoState n) ∈
      p.eval.support) (syncSigProtocol_init_eq S sender rounds κ C)) ?_
  rw [ProbComp.eval_map, PMF.mem_support_map_iff]
  refine ⟨_, (ProbComp.mem_support_pi_iff _ _).mpr fun j => ?_, rfl⟩
  rcases eq_or_ne j target with rfl | hne
  · simp only [Function.update_self, ht, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨kp, hkp, rfl⟩
  · simpa only [Function.update_of_ne hne] using (ProbComp.mem_support_pi_iff _ keys).mp hkeys j

private theorem forgeStep_sim_real {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n)
    {t t' : SyncSigForgeState n × List (List Bool)} {r : SyncSigExecSpec n q}
    (hkt : t.1.keys = Function.update keys target ⟨(keys target).pk, []⟩)
    (hl : t.1.latch = none)
    (hm : (r, t') ∈ (forgeStep S sender rounds C target (keys target).sk q t).support) :
    (r, (keys, t'.1.net)) ∈ (Machine.closeEval
      (((corruptRouter C (syncSigProtocol S n sender rounds κ C)).handle q).run
        (keys, t.1.net))).support := by
  refine Eq.mpr (congrArg (fun μ : PMF (SyncSigExecSpec n q × SyncSigProtoState n) =>
    (r, (keys, t'.1.net)) ∈ μ.support)
    (closeEval_corruptRouter_syncSigProtocol S sender rounds κ C q (keys, t.1.net))) ?_
  have hm' : (r, t'.1) ∈ (localForgeStep S sender rounds C keys q t.1).support := by
    rw [← forgeStep_map_fst S sender rounds C target keys q t hkt]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, t'), hm, rfl⟩
  simp only [localForgeStep, hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    PMF.mem_support_map_iff] at hm'
  obtain ⟨⟨r₀, net₀⟩, hr₀, he⟩ := hm'
  obtain ⟨rfl, ht'⟩ := Prod.mk.inj he
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(r₀, net₀), hr₀, by simp [← ht']⟩

private theorem runWith_forgeMachine_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds : ℕ) (C : Finset (Fin n)) (target : Fin n) (sk : List Bool)
    (s0 : SyncSigForgeState n) (P : ProbOracleComp (SyncSigExecSpec n) Bool) :
    (ProbOracleComp.runWith (signStep S sk)
      ((syncSigForgeMachine S n sender rounds C target).runFrom P s0) []).bind
        (fun x => PMF.pure (forgeOut target x.1.2.latch, x.2)) =
      (ProbOracleComp.runWith (forgeStep S sender rounds C target sk) P (s0, [])).map
        fun x => (forgeOut target x.2.1.latch, x.2.2) := by
  dsimp only [Machine.runFrom, Machine.handler]
  refine (congrArg (fun μ => PMF.bind μ _) (ProbOracleComp.runWith_run_interpret
    (syncSigForgeMachine S n sender rounds C target).handle (signStep S sk) P _ [])).trans ?_
  rw [PMF.bind_map]
  exact PMF.bind_pure_comp _ _

private theorem eval_eufCmaGame_forger_window {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) (cap : EnvParam → ℕ)
    (hfit : ∀ (e : EnvParam) (State : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (corruptRouter C (syncSigProtocol S n sender rounds e.secParam C)).State),
      s0 ∈ (corruptRouter C (syncSigProtocol S n sender rounds e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (syncSigProtocol S n sender rounds e.secParam C))
        WordInterface.empty (WordInterface.exec (syncSigPartyPort n) (syncSigRealNetPort n))
        e.replyBound (cap e) oracle (Z e.secParam e.aux) s0 sO)
    (κ : ℕ) :
    (S.eufCmaGame (syncSigForger S n sender rounds C (syncSigWindowEnv n Z cap) draw) κ).eval =
      (S.eufCmaGame (syncSigForger S n sender rounds C Z draw) κ).eval := by
  let iE := WordInterface.exec (syncSigPartyPort n) (syncSigRealNetPort n)
  rw [eval_eufCmaGame_eq, eval_eufCmaGame_eq]
  refine PMF.bind_congr_on_support _ _ _ fun kp hkp => congrArg (PMF.map _) ?_
  dsimp only [syncSigForger]
  by_cases h0 : (honestSignersList C).length = 0
  · simp [h0]
  simp only [h0, ↓reduceIte, syncSigForgerAt, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun idx => congrArg (PMF.bind _) (funext fun z =>
    PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_))
  set target := (honestSignersList C).getD idx.val sender
  have ht : target ∉ C := getD_honestSignersList_notMem C sender (by omega)
  set keysFull := Function.update keys target ⟨kp.1, kp.2⟩
  have hsk : (keysFull target).sk = kp.2 := by simp [keysFull]
  have hwin := (hfit ⟨κ, 0, z⟩ Unit (fun _ _ => PMF.pure ([], ())) () _
    (forgeStep_init_support S sender rounds κ C ht hkp hkeys)).map_runWith_window_of_frozen iE
    (forgeStep S sender rounds C target kp.2)
    (fun t => t.1.keys = Function.update keysFull target ⟨(keysFull target).pk, []⟩)
    (fun t => t.1.latch = none) (fun t => (keysFull, t.1.net)) (fun t => (t.1.latch, t.2))
    (fun _ _ hkt _ _ hm =>
      forgeStep_keys_const S sender rounds C target keysFull hkt (hsk.symm ▸ hm))
    (fun q _ hkt hl _ _ sO hm => by
      rw [runWith_lowerWith_empty]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, forgeStep_sim_real S sender rounds κ C target
        keysFull q hkt hl (hsk.symm ▸ hm), rfl⟩)
    (fun _ t hl _ _ hm => by
      simp only [forgeStep, syncSigForgeMachine, StateT.run, Option.ne_none_iff_isSome.mp hl,
        ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hm
      exact hm.2 ▸ ⟨hl, rfl⟩)
    ({ keys := Function.update keys target ⟨kp.1, []⟩, net := { corrupt := C } }, [])
    rfl (by simp [keysFull, Function.update_idem]) rfl
  have hsim : (fun q t => ProbOracleComp.runWith (forgeStep S sender rounds C target kp.2)
      ((fun r => iE.decodeReply q ((iE.reply q r).take (cap ⟨κ, 0, z⟩))) <$>
        ProbOracleComp.query q) t) =
      (fun q t => (forgeStep S sender rounds C target kp.2 q t).map fun x =>
        (iE.decodeReply q ((iE.reply q x.1).take (cap ⟨κ, 0, z⟩)), x.2)) := funext fun q =>
    funext fun t => by
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      exact congrArg (PMF.map · _) (funext fun ⟨_, _⟩ => rfl)
  have hpost := congrArg (PMF.map fun y : Option (SyncSigForgery n) × List (List Bool) =>
    (forgeOut target y.1, y.2)) hwin
  simp only [PMF.map_comp, Function.comp_def, ← hsim] at hpost
  refine (runWith_forgeMachine_eq S sender rounds C target kp.2 _ _).trans
    (Eq.trans ?_ (runWith_forgeMachine_eq S sender rounds C target kp.2 _ _).symm)
  simpa only [syncSigWindowEnv, ProbOracleComp.runWith_simulate] using hpost

/-- Exact dyadic-scaled success-probability equality between `syncSigForger` and its strict
oracle-PPT wrapper `syncSigCutForger` (for every `C : Finset (Fin n)`, including `C = Finset.univ`),
whenever `sigBound` bounds supported `S.sign` output lengths at `κ` and `cap` bounds the encoded
replies of `corruptRouter C (syncSigProtocol ...)` to `Z`. -/
theorem succProbability_eufCmaGame_syncSigCutForger {n : ℕ} [NeZero n]
    (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) (sigBound : ℕ → ℕ → ℕ) (cap : EnvParam → ℕ) (κ : ℕ)
    (hsigBound : ∀ keys ∈ (S.keyGen κ).eval.support, ∀ msg sig,
      sig ∈ (S.sign keys.2 msg).eval.support → sig.length ≤ sigBound κ msg.length)
    (hfit : ∀ (e : EnvParam) (State : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (corruptRouter C (syncSigProtocol S n sender rounds e.secParam C)).State),
      s0 ∈ (corruptRouter C (syncSigProtocol S n sender rounds e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (syncSigProtocol S n sender rounds e.secParam C))
        WordInterface.empty (WordInterface.exec (syncSigPartyPort n) (syncSigRealNetPort n))
        e.replyBound (cap e) oracle (Z e.secParam e.aux) s0 sO) :
    ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (syncSigForger S n sender rounds C Z draw) κ).eval =
      ((dyadicSize (n - C.card) : ℕ) : ℝ≥0) *
        Game.succProbability
          (S.eufCmaGame (syncSigCutForger S n sender rounds C Z draw sigBound cap) κ).eval := by
  set h := (honestSignersList C).length
  have hh : h = n - C.card := length_honestSignersList C
  have hlaw : (S.eufCmaGame (syncSigCutForger S n sender rounds C Z draw sigBound cap) κ).eval =
      (PMF.uniformOfFintype (Fin (dyadicSize h))).bind fun j =>
        if j.val < h then
          (S.eufCmaGame (syncSigForger S n sender rounds C Z draw) κ).eval
        else PMF.pure false := by
    rw [← eval_eufCmaGame_forger_window S sender rounds C Z draw cap hfit κ]
    simp only [eval_eufCmaGame_eq, syncSigCutForger, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.map_bind,
      Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun j => ?_)
    dsimp only [h]
    by_cases hj : j.val < (honestSignersList C).length
    · simp only [hj, ↓reduceIte, ProbOracleComp.runWith_simulate]
      refine PMF.bind_congr_on_support _ _ _ fun kp hkp => congrArg (PMF.map _) ?_
      refine congrArg (fun o => ProbOracleComp.runWith o _ [])
        (funext fun req => funext fun qd => ?_)
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, signStep,
        WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map]
      refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      simp [List.take_of_length_le (hsigBound kp hkp req.2 sig hsig)]
    · simp only [hj, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, signStep,
        WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, List.contains_cons,
        beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_and, PMF.bind_const]
  have hpos : 0 < dyadicSize h := lt_of_le_of_lt (Nat.zero_le h) (lt_dyadicSize h)
  have henn : (h : ℝ≥0∞) *
      (S.eufCmaGame (syncSigForger S n sender rounds C Z draw) κ).eval true =
      (dyadicSize h : ℝ≥0∞) *
        (S.eufCmaGame (syncSigCutForger S n sender rounds C Z draw sigBound cap) κ).eval true := by
    rw [hlaw, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum, ← mul_assoc,
      apply_ite (fun μ : PMF Bool => μ true), PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _), one_mul]
    have hsp := sum_fin_dyadic_split (lt_dyadicSize h).le
      (fun _ : Fin h => (S.eufCmaGame (syncSigForger S n sender rounds C Z draw) κ).eval true) 0
    simpa only [dite_eq_ite, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hsp.symm
  have hnn := congrArg ENNReal.toNNReal henn
  simpa only [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast, Game.succProbability, hh] using hnn

/-! ### Computational UC profiles and strict-PPT `EmulatesOn` under `S.EUFCMA` -/

/-- Library construction (no cited definition): real-world computational UC profile for
`syncSigProtocol S n sender rounds` over control port `control` (`#1212`, `#5293`, `#10521`).
Combines `Computational.Profile.execCut` (`AdversaryCap` and `ProtocolCap` on `syncSigProtocol`)
with `SteadyAdversaryAdmissible` on adversaries; imposes no restriction on the static corruption
set `C : Finset (Fin n)`. -/
@[expose] def syncSigSource (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R :=
  { Computational.Profile.execCut (syncSigPartyPort n) (syncSigFullNetPort n) control
      (syncSigProtocol S n sender rounds) with
    adversary := fun A => SteadyAdversaryAdmissible (syncSigRealNetPort n) control A }

/-- Library construction (no cited definition): ideal-world computational UC profile for
`fSyncSigWord n sender rounds` and `fsyncSig n sender rounds (List Bool)` at
`syncSigIdealNetPort n`, imposing no condition beyond strict PPT and carrying no ideal-side
`ExecCap` (`#1212`, `#10521`). -/
@[expose] def syncSigTarget (n : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) Q R :=
  Computational.Profile.all (syncSigIdealNetPort n)

/-- `dummyAdversary` is eligible for `syncSigSource` over `syncSigRealNetPort n`. -/
theorem syncSigSource_eligible_dummy (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) :
    (syncSigSource S n sender rounds (syncSigRealNetPort n)).Eligible (syncSigRealNetPort n)
      (dummyAdversary n (SyncSigRealQ n) (SyncSigRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (syncSigRealNetPort n),
    steadyAdversaryAdmissible_dummy n (syncSigRealNetPort n)⟩

/-- Computational closeness of `syncSigProtocol` and `fSyncSigWord` (with
`compSim (syncSigSim ...) A`) under `S.EUFCMA` whenever `absorbAdversary C A Z` is strict PPT and
satisfies `Computational.ProtocolCap`. -/
theorem syncSig_close (S : WordSignatureScheme) (hS : S.EUFCMA) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {Q R : Type}
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R)
    (C : Finset (Fin n))
    (Z : Environment n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) Q R)
    (hZ : (absorbAdversary C A Z).IsPPT (syncSigPartyPort n) (syncSigRealNetPort n))
    (hfit : Computational.ProtocolCap (syncSigPartyPort n) (syncSigFullNetPort n)
      (syncSigProtocol S n sender rounds) A C Z) :
    Computational.Close (exec (syncSigProtocol S n sender rounds) A C Z)
      (exec (fSyncSigWord n sender rounds).toProtocol
        (compSim (syncSigSim S n sender rounds) A) C Z) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨cap, hcap, fit⟩ := hfit
  intro draw hdraw
  have hneg := hS.negligible _
    (isOraclePPT_syncSigCutForger S n sender rounds C hZ hdraw hsigPoly hcap)
  have hle : ∀ κ,
      (Game.advantage
        (Computational.sampled (exec (syncSigProtocol S n sender rounds) A C Z) draw κ)
        (Computational.sampled (exec (fSyncSigWord n sender rounds).toProtocol
          (compSim (syncSigSim S n sender rounds) A) C Z) draw κ) : ℝ) ≤
      ((dyadicSize (n - C.card) : ℕ) : ℝ) *
        (Game.succProbability (S.eufCmaGame
          (syncSigCutForger S n sender rounds C (absorbAdversary C A Z) draw sigBound cap)
          κ).eval : ℝ) := fun κ => by
    have h1 := (advantage_syncSigProtocol_le_eufCma S sender rounds A C Z draw κ).trans_eq
      (succProbability_eufCmaGame_syncSigCutForger S sender rounds C (absorbAdversary C A Z)
        draw sigBound cap κ (hsigLen κ) fit)
    exact_mod_cast h1
  negligible using hle

/-- Intermediate step toward `#1212` (fixed `(n, rounds)` over `fSyncNet`;
`SteadyAdversaryAdmissible` and real-side `ExecCap`, `#5293`; uncapped `syncSigTarget` without
ideal-side `ExecCap`, `#10521`; not ITM UC [Canetti2020]): designated strict-PPT
`Computational.Witness` pairing any `syncSigSource`-eligible adversary `A` with
`compSim (syncSigSim S n sender rounds) A` under `S.EUFCMA`. -/
theorem syncSig_witness (S : WordSignatureScheme) (hS : S.EUFCMA) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) Q R)
    (hA : (syncSigSource S n sender rounds control).Eligible control A) :
    Computational.Witness (syncSigPartyPort n) control
      (syncSigSource S n sender rounds control) (syncSigTarget n Q R)
      (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol
      A (compSim (syncSigSim S n sender rounds) A) where
  eligible := ⟨isPPT_compSim_syncSigSim S n sender rounds hA.2, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h :=
    syncSig_close S hS n sender rounds A C Z (h.1.absorbAdversary_of_reachable hA.1 C h.2.1) h.2.2

/-- Intermediate step toward `#1212` (fixed `(n, rounds)` over `fSyncNet`; `dummyAdversary` only,
with real-side `ExecCap`; uncapped `syncSigTarget`, `#10521`; not ITM UC [Canetti2020]): designated
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`syncSigSim S n sender rounds` under `S.EUFCMA`. -/
theorem syncSig_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA) (n : ℕ) [NeZero n]
    (sender : Fin n) (rounds : ℕ) :
    Computational.Witness (syncSigPartyPort n) (syncSigRealNetPort n)
      (syncSigSource S n sender rounds (syncSigRealNetPort n))
      (syncSigTarget n (SyncSigRealQ n) (SyncSigRealR n))
      (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol
      (dummyAdversary n _ _) (syncSigSim S n sender rounds) where
  eligible := ⟨syncSigSim_isPPT S n sender rounds, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h := by
    obtain ⟨hZ, -, hfit⟩ := h
    have hexec : exec (fSyncSigWord n sender rounds).toProtocol
          (compSim (syncSigSim S n sender rounds) (dummyAdversary n _ _)) C Z =
        exec (fSyncSigWord n sender rounds).toProtocol (syncSigSim S n sender rounds) C Z := by
      funext κ z
      rw [exec_compSim, absorbAdversary_dummy]
    have hclose := syncSig_close S hS n sender rounds (dummyAdversary n _ _) C Z
      (by simpa only [absorbAdversary_dummy] using hZ) hfit
    rwa [hexec] at hclose

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, rounds)` over `fSyncNet` with exponential-in-`n * rounds` padding; `SteadyAdversaryAdmissible`
and real-side `ExecCap`, `#5293`; uncapped `syncSigTarget`, `#10521`; not ITM UC [Canetti2020]):
uniform strict-PPT `Computational.EmulatesOn` of `(fSyncSigWord n sender rounds).toProtocol` by
`syncSigProtocol S n sender rounds` across all static corruption sets `C : Finset (Fin n)` under
`S.EUFCMA`. -/
theorem syncSig_emulatesOn_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (syncSigPartyPort n) control
      (syncSigSource S n sender rounds control) (syncSigTarget n Q R)
      (syncSigProtocol S n sender rounds) (fSyncSigWord n sender rounds).toProtocol :=
  fun A hA => ⟨_, syncSig_witness S hS n sender rounds control A hA⟩

/-- Intermediate step toward `#1212` (same model boundary as `syncSig_emulatesOn_admissible`):
uniform strict-PPT `Computational.EmulatesOn` of
`(fsyncSig n sender rounds (List Bool)).toProtocol` by `syncSigProtocol S n sender rounds` across
all static corruption sets `C : Finset (Fin n)` under `S.EUFCMA`, transferred from `fSyncSigWord`
via `eval_exec_fSyncSigWord_eq`. -/
theorem syncSig_emulatesOn_fsyncSig_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (rounds : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (syncSigPartyPort n) control
      (syncSigSource S n sender rounds control) (syncSigTarget n Q R)
      (syncSigProtocol S n sender rounds) (fsyncSig n sender rounds (List Bool)).toProtocol :=
  (Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl)
    (fun A C Z κ z => eval_exec_fSyncSigWord_eq sender rounds A C Z κ z)).mp
    (syncSig_emulatesOn_admissible S hS n sender rounds control)

end Cslib.Crypto.Protocols.UC

end
