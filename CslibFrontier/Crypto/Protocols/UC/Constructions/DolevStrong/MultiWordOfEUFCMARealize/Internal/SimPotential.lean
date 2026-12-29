/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.StateCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FinFnLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Tactic.EncLen

/-!
# Internal Handler Equations, Potential, and State Codec for `multiDSWordSimOfEUFCMA`

Internal module backing `MultiWordOfEUFCMARealize` (`#1212`, `#10521`). Provides:

* the pure `msgCap`-gated single-session subroutine machine `mDSSubMachine`, its touched-flag table
  update `applyTouched`, and the exact handler equations `mHandle_outer_eq` and `mHandle_sub_inr_eq`
  for `multiDSWordSimOfEUFCMA`;
* key-tagging commutation `untag_simHandle_keyTagged` connecting `keyTaggedWordSig` and
  `taggedWordSig` on `syncSigSim` via `syncSigSim_handle_keyTagged`;
* the single-session transition summary `MSubPost` and reply-fitting theorem `mSub_fits` (including
  untouched-state preservation `s'.1 = false → s'.2 = st`) for the strict-PPT certificate;
* the per-session signing-weight and round-`0` sender-outbox potential (`mSessBase`, `mSessPot`,
  `mSessExcess`), and the two-table excess-padded `WordCodec` `mJointCodec` with additive
  per-activation growth `mJoint_preserve` (needing no off-support `2 ^ L` key guard because
  `SyncSigBoundedKeys` bounds every stored honest key by `syncSigKeyBound S κ`).

External callers should import `MultiWordOfEUFCMARealize` rather than this module.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong.MultiWordOfEUFCMA.Internal

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc lookup_map_pair map_pair_upsertAssoc
  mem_upsertAssoc_cases)

/-! ### Single-session gated subroutine machine and exact handler equations -/

/-- Statically routed ideal-network query type of `fMultiBCWord`. -/
abbrev MBCIdealQ (n : ℕ) : Type := RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)

/-- Statically routed ideal-network reply type of `fMultiBCWord`. -/
abbrev MBCIdealR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))

/-- Statically routed real-network reply type of `multiDSWordProtocolOfEUFCMA`. -/
abbrev MDSSigR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)

/-- Joint state of `multiDSWordSimOfEUFCMA`. -/
abbrev MSimState (S : WordSignatureScheme) (n κ : ℕ) : Type :=
  MultiSyncSigSimState S n κ × MultiDSWordSimState n

/-- Ideal-network `WordInterface` of `fMultiBCWord`. -/
abbrev mIdealIface (n : ℕ) [NeZero n] := WordInterface.net (multiBCNetPort n)

/-- Single-session `fSyncSigWord` routed-network `WordInterface`. -/
abbrev mSigSubIface (n : ℕ) [NeZero n] := WordInterface.net (syncSigIdealNetPort n)

/-- Single-session payload and corruption guard matching `multiDSNetQFits` for an in-range key. -/
@[expose] def mSubFits {n : ℕ} (C : Finset (Fin n)) (mc : ℕ) : SyncSigIdealQ n → Bool
  | .inl (i, x) => decide (i ∈ C) && syncSigInFits mc x
  | .inr bq => syncSigBackQFits mc bq

/-- Single-session rejection reply matching `multiDSNetReject` on lifted `SyncSigIdealQ` queries. -/
@[expose] def mSubReject {n : ℕ} : SyncSigIdealQ n → SyncSigIdealR n
  | .inl _ => .inl none
  | .inr bq => .inr (syncSigBackReject bq)

/-- Pure single-session `msgCap`-gated `dsSyncSigStepRouted` step tracking a `Bool` touched flag. -/
@[expose] def mSubStep {n : ℕ} (sd : Fin n) (t mc : ℕ) (C : Finset (Fin n))
    (iq : SyncSigIdealQ n) (st : Bool × DSWordState n) :
    SyncSigIdealR n × (Bool × DSWordState n) :=
  if mSubFits C mc iq then
    let (_, hyb, sig) := st
    let (rep, sig') := dsSyncSigStepRouted sd (t + 1) C iq sig
    (rep, (true, (hyb, sig')))
  else (mSubReject iq, st)

/-- Pure `msgCap`-gated single-session `DSWordState` machine for `syncSigSim`'s ideal calls. -/
@[expose] def mDSSubMachine (n : ℕ) (sd : Fin n) (t : ℕ) (msgCap : ℕ → ℕ) :
    Adversary n (SyncSigIdealQ n) (SyncSigIdealR n) (MBCIdealQ n) (MBCIdealR n) := fun κ C =>
  { State := Bool × DSWordState n
    init := pure (false, multiDSInitSession C)
    handle := fun iq st => pure (mSubStep sd t (msgCap κ) C iq st) }

/-- Write back a single-session `DSWordState` only when its touched flag is `true`. -/
@[expose] def applyTouched {n : ℕ} (k : MultiBCSid n) (st : Bool × DSWordState n)
    (tblD : MultiDSWordSimState n) : MultiDSWordSimState n :=
  if st.1 then
    let (hyb, sig) := st.2
    upsertAssoc k ⟨hyb, sig⟩ tblD
  else tblD

private theorem applyTouched_upsert {n : ℕ} (k : MultiBCSid n) (st : Bool × DSWordState n)
    (v : DSWordSimState n) (tblD : MultiDSWordSimState n) :
    upsertAssoc k v (applyTouched k st tblD) = upsertAssoc k v tblD := by
  cases hb : st.1 <;> simp only [applyTouched, hb, Bool.false_eq_true, ↓reduceIte]
  induction tblD with
  | nil => simp [upsertAssoc]
  | cons hd _ ih => by_cases hk : hd.1 = k <;> simp [upsertAssoc, hk, ih]

private theorem runFrom_liftSubNet_mSim {n : ℕ} {α : Type} (t κ : ℕ) (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin n)) (k : MultiBCSid n) (hk : k.sid < cap κ)
    (tblD : MultiDSWordSimState n)
    (prog : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α)
    (st : Bool × DSWordState n)
    (hget : multiDSSimGetSession C (applyTouched k st tblD) k = ⟨st.2.1, st.2.2⟩) :
    (multiDSWordSim n t cap msgCap κ C).runFrom
        (liftSubNet (In := MultiBCInput n) (Out := BroadcastOutput (List Bool))
          (NetQ := MultiDSNetQ n) (NetR := DSNetR)
          (ProbOracleComp.simulate (multiSyncSigLiftQuery k) prog))
        (applyTouched k st tblD) =
      (fun x => (x.1, applyTouched k x.2 tblD)) <$>
        (mDSSubMachine n k.sender t msgCap κ C).runFrom prog st := by
  let M := multiDSWordSim n t cap msgCap κ C
  let N := mDSSubMachine n k.sender t msgCap κ C
  induction prog using ProbOracleComp.induction generalizing st with
  | pure _ => rfl
  | sample_bind j cont ih =>
    have hL := (Machine.runFrom_bind M (ProbOracleComp.sample (.unifFin j))
      (fun u => liftSubNet (ProbOracleComp.simulate (multiSyncSigLiftQuery k) (cont u)))
      (applyTouched k st tblD)).trans
      ((congrArg (· >>= _) (Machine.runFrom_sample M _ _)).trans (bind_map_left _ _ _))
    have hR := (Machine.runFrom_bind N (ProbOracleComp.sample (.unifFin j)) cont st).trans
      ((congrArg (· >>= _) (Machine.runFrom_sample N _ _)).trans (bind_map_left _ _ _))
    exact hL.trans ((bind_congr fun u => ih u st hget).trans
      ((map_bind _ _ _).symm.trans (congrArg (_ <$> ·) hR.symm)))
  | query_bind iq cont ih =>
    set sp := mSubStep k.sender t (msgCap κ) C iq st
    have hfit : multiDSNetQFits C (cap κ) (msgCap κ) (.inr (multiSyncSigLiftIdealQ k iq)) =
        mSubFits C (msgCap κ) iq := by
      rcases iq with ⟨_, _⟩ | _ <;> simp [multiDSNetQFits, multiSyncSigLiftIdealQ, mSubFits, hk]
    have hM : (M.handle (.inr (.inr (multiSyncSigLiftIdealQ k iq)))).run (applyTouched k st tblD) =
        pure (.inr (.inr sp.1), applyTouched k sp.2 tblD) := by
      simp only [M, multiDSWordSim, StateT.run, sp, mSubStep, hfit]
      by_cases hf : mSubFits C (msgCap κ) iq = true
      · rw [ite_eq_left hf, ite_eq_left hf]
        rcases iq with ⟨_, _⟩ | _ <;>
          simp only [multiSyncSigLiftIdealQ, multiDSFullNetQEquiv, Equiv.coe_fn_mk, hget,
            dsWordSim, ProbOracleComp.simulate_pure, map_pure, applyTouched_upsert] <;> rfl
      · rw [ite_eq_right hf, ite_eq_right hf]
        rcases iq with ⟨_, _⟩ | _ <;> rfl
    have hget' : multiDSSimGetSession C (applyTouched k sp.2 tblD) k = ⟨sp.2.2.1, sp.2.2.2⟩ := by
      dsimp only [sp, mSubStep]
      split_ifs
      · simp [applyTouched, multiDSSimGetSession, lookup_upsertAssoc]
      · exact hget
    have hL : M.runFrom (liftSubNet (ProbOracleComp.simulate (multiSyncSigLiftQuery k)
        (ProbOracleComp.query iq >>= cont))) (applyTouched k st tblD) =
        M.runFrom (liftSubNet (ProbOracleComp.simulate (multiSyncSigLiftQuery k) (cont sp.1)))
          (applyTouched k sp.2 tblD) := by
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      change M.runFrom ((subReply <$> queryNet (.inr (.inr (multiSyncSigLiftIdealQ k iq)))) >>=
        fun r => liftSubNet (ProbOracleComp.simulate (multiSyncSigLiftQuery k) (cont r))) _ = _
      exact (Machine.runFrom_bind M _ _ _).trans
        ((congrArg (· >>= _) ((Machine.runFrom_map M _ _ _).trans
          ((congrArg (_ <$> ·) ((Machine.runFrom_query M _ _).trans hM)).trans
            (map_pure _ _)))).trans (pure_bind _ _))
    have hR : N.runFrom (ProbOracleComp.query iq >>= cont) st = N.runFrom (cont sp.1) sp.2 :=
      (Machine.runFrom_bind N _ _ _).trans
        ((congrArg (· >>= _) (Machine.runFrom_query N iq st)).trans (pure_bind _ _))
    exact hL.trans ((ih _ _ hget').trans (congrArg (_ <$> ·) hR.symm))

/-- Exact handler equations for the three non-`MultiSyncSigFullNetQ` branches of
`multiDSWordSimOfEUFCMA`. -/
theorem mHandle_outer_eq {n : ℕ} (S : WordSignatureScheme) (t κ : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (s : MSimState S n κ) :
    (∀ pq, ((multiDSWordSimOfEUFCMA S n t cap msgCap κ C).handle (.inl pq)).run s =
      pure (.inl none, s)) ∧
    (∀ dq, ((multiDSWordSimOfEUFCMA S n t cap msgCap κ C).handle (.inr (.inl dq))).run s =
      (fun y => (outerReply y.1, (s.1, y.2))) <$>
        ((multiDSWordSim n t cap msgCap κ C).handle (.inr (.inl dq))).run s.2) ∧
    (∀ pq, ((multiDSWordSimOfEUFCMA S n t cap msgCap κ C).handle (.inr (.inr (.inl pq)))).run s =
      pure (.inr (.inr (.inl none)), s)) := by
  let M := multiDSWordSim n t cap msgCap κ C
  have hfwd (q : RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n)) :=
    (Machine.runFrom_map M (fun r => (outerReply (OuterR₁ := SyncSigRealR n) r, s.1))
      (ProbOracleComp.query q) s.2).trans (congrArg (_ <$> ·) (Machine.runFrom_query M q s.2))
  exact ⟨fun pq => congrArg (Equiv.prodAssoc _ _ _ <$> ·) (hfwd (.inl pq)),
    fun dq => (congrArg (Equiv.prodAssoc _ _ _ <$> ·) (hfwd (.inr (.inl dq)))).trans
      (Functor.map_map _ _ _),
    fun _ => rfl⟩

/-- Exact handler equation reducing a `MultiSyncSigFullNetQ` activation of `multiDSWordSimOfEUFCMA`
to `syncSigSim (taggedWordSig S k)` run against the pure single-session `mDSSubMachine`. -/
theorem mHandle_sub_inr_eq {n : ℕ} (S : WordSignatureScheme) (t κ : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (nq : MultiSyncSigFullNetQ n)
    (s : MSimState S n κ) :
    ((multiDSWordSimOfEUFCMA S n t cap msgCap κ C).handle (.inr (.inr (.inr nq)))).run s =
      if multiSyncSigNetQFits C (cap κ) nq = true then
        let kp := multiSyncSigFullNetQEquiv n nq
        let sD := multiDSSimGetSession C s.2 kp.1
        (fun x : (SyncSigRealR n × SyncSigSimState n) × (Bool × DSWordState n) =>
          let ((rep, sA'), ds') := x
          ((.inr (.inr rep) : MDSSigR n),
            ({ s.1 with sessions := upsertAssoc kp.1 sA'.net s.1.sessions },
              applyTouched kp.1 ds' s.2))) <$>
          (mDSSubMachine n kp.1.sender t msgCap κ C).runFrom
            (((syncSigSim (taggedWordSig S kp.1) n kp.1.sender (t + 1) κ C).handle
              (.inr kp.2)).run ⟨s.1.keys.keys, s.1.getSession C kp.1⟩)
            (false, (sD.hybrid, sD.syncSig))
      else pure (.inr (.inr (.inr (multiSyncSigNetReject nq))), s) := by
  let M := multiDSWordSim n t cap msgCap κ C
  change Equiv.prodAssoc _ _ _ <$> M.runFrom (liftSubNet
    (((fun r => (Sum.inr (Sum.inr r) : MDSSigR n)) <$>
      (multiSyncSigSim S n (t + 1) cap κ C).handle (.inr nq)).run s.1)) s.2 = _
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> M.runFrom (liftSubNet p) s.2)
    (StateT.run_map _ _ _)).trans ?_
  dsimp only [multiSyncSigSim, StateT.run]
  by_cases hg : multiSyncSigNetQFits C (cap κ) nq = true
  · rw [ite_eq_left hg, ite_eq_left hg, Functor.map_map]
    set kp := multiSyncSigFullNetQEquiv n nq
    refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      ((congrArg (M.runFrom · s.2) (OracleComp.interpret_map _ _ _)).trans
        (Machine.runFrom_map M _ _ _))).trans ?_
    rw [Functor.map_map]
    have hrf := runFrom_liftSubNet_mSim t κ cap msgCap C kp.1 (multiSyncSigNetQFits_sid_lt hg) s.2
      (((syncSigSim (taggedWordSig S kp.1) n kp.1.sender (t + 1) κ C).handle (.inr kp.2)).run
        ⟨s.1.keys.keys, s.1.getSession C kp.1⟩)
      (false, ((multiDSSimGetSession C s.2 kp.1).hybrid,
        (multiDSSimGetSession C s.2 kp.1).syncSig)) rfl
    exact (congrArg (_ <$> ·) hrf).trans (Functor.map_map _ _ _)
  · rw [ite_eq_right hg, ite_eq_right hg]
    rfl

/-! ### Key-tagging commutation for `syncSigSim` -/

/-- Strip the `MultiBCSid n` prefix added by `tagSyncSigMsg`. -/
@[expose] def untagKeyWord (n : ℕ) [NeZero n] (w : List Bool) : List Bool :=
  (((multiBCSidDecoder n).pair Decoder.bits).decode w).2

/-- Strip the `MultiBCSid n` prefix from every registered public key in a `SyncNetState`. -/
@[expose] def untagSyncNet (n : ℕ) [NeZero n] (net : SyncNetState n (SyncSignedChain n)) :
    SyncNetState n (SyncSignedChain n) :=
  { net with pks := fun i => (net.pks i).map (untagKeyWord n) }

private theorem untagSyncNet_tag {n : ℕ} [NeZero n] (k : MultiBCSid n)
    (net : SyncNetState n (SyncSignedChain n)) :
    untagSyncNet n (tagSyncSigNet k net) = net := by
  dsimp only [untagSyncNet, tagSyncSigNet]
  congr 1
  funext i
  cases net.pks i with
  | none => rfl
  | some pk =>
    change some (((multiBCSidDecoder n).pair Decoder.bits).decode
      (encProd (encMultiBCSid n) encBits (k, pk))).2 = some pk
    rw [Decoder.decode_enc]

/-- Commutation of `syncSigSim` between `keyTaggedWordSig S n` (on `k`-tagged keys, shadow network,
and query, followed by reply and public-key untagging) and `taggedWordSig S k`. -/
theorem untag_simHandle_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (rounds κ : ℕ) (C : Finset (Fin n)) (iq : SyncSigFullNetQ n)
    (keys : Fin n → SyncSigKeyPair) (net : SyncNetState n (SyncSignedChain n)) :
    (fun r : SyncSigRealR n × SyncSigSimState n =>
        (Sum.map id (untagSyncSigFullNetR n) r.1, untagSyncNet n r.2.net)) <$>
      ((syncSigSim (keyTaggedWordSig S n) n k.sender rounds κ C).handle
        (.inr (tagSyncSigFullNetQ k iq))).run ⟨tagSyncSigKeys k keys, tagSyncSigNet k net⟩ =
      (fun r : SyncSigRealR n × SyncSigSimState n => (r.1, r.2.net)) <$>
        ((syncSigSim (taggedWordSig S k) n k.sender rounds κ C).handle (.inr iq)).run
          ⟨keys, net⟩ := by
  exact (Functor.map_map _ _ _).symm.trans
    ((congrArg ((fun r : SyncSigRealR n × SyncSigSimState n =>
        (r.1, untagSyncNet n r.2.net)) <$> ·)
      (syncSigSim_handle_keyTagged S k k.sender rounds κ C iq ⟨keys, net⟩)).trans
      ((Functor.map_map _ _ _).trans
        (congrArg (· <$> _) (funext fun ⟨_, s⟩ => Prod.ext rfl (untagSyncNet_tag k s.net)))))

/-! ### Reply fitting and transition summary for `syncSigSim` over `mDSSubMachine` -/

/-- Apply a list of `msgCap`-gated `.inject` backdoor calls to a `SyncSigWordState`. -/
@[expose] def mApplyInjects {n : ℕ} (sd : Fin n) (rounds mc : ℕ)
    (injs : List (Fin n × SyncSigChain n (List Bool))) (w : SyncSigWordState n) :
    SyncSigWordState n :=
  injs.foldl (fun acc p =>
    if syncSigBackQFits mc (.inject p.1 p.2) then
      (acc.onBackdoor sd rounds (.inject p.1 p.2)).2
    else acc) w

/-- Party-view snapshot of a `DSWordState` as returned by `pollSyncSigParties`. -/
@[expose] def mViews {n : ℕ} (st : DSWordState n) : Fin n → SyncSigPartyView n :=
  fun i => ⟨st.2.ready i, st.2.outbox i⟩

/-- Relational summary of every reachable post-state pair `(sA', st')` of one `syncSigSim`
activation executed against `mDSSubMachine`. -/
inductive MSubPost {n : ℕ} (S' : WordSignatureScheme) (sd : Fin n) (t mc : ℕ)
    (C : Finset (Fin n)) (iq : SyncSigFullNetQ n) (sA : SyncSigSimState n) (st : DSWordState n) :
    SyncSigSimState n → DSWordState n → Prop
  /-- Neither state changes. -/
  | same : MSubPost S' sd t mc C iq sA st sA st
  /-- Honest party `i` publishes its own public key. -/
  | pub (i : Fin n) :
      MSubPost S' sd t mc C iq sA st { sA with net := sA.net.registerKey i (sA.keys i).pk } st
  /-- Corrupted party `i` registers `pk` from the incoming query. -/
  | reg (i : Fin n) (pk : List Bool) (hiq : iq = .inr (.inl (i, .registerKey pk))) :
      MSubPost S' sd t mc C iq sA st { sA with net := sA.net.registerKey i pk } st
  /-- Adversary injects `pkt` toward `j` from the incoming query. -/
  | inj (j : Fin n) (pkt : SyncSignedChain n) (hiq : iq = .inr (.inr (.inject j pkt))) :
      MSubPost S' sd t mc C iq sA st
        { sA with net := (sA.net.onBackdoor (t + 1) (.inject j pkt)).2 } st
  /-- Lazy signing caches honest party `i`'s round outbox. -/
  | cache (i : Fin n) (pkts : Finset (SyncSignedChain n))
      (hlt : sA.net.currentRound < t + 1) (hrdy : sA.net.ready i = false)
      (hpkts : pkts ∈ (signRoundBatch S' sd i (sA.keys i).sk sA.net.currentRound
        sA.net.pks (sA.net.prevInbox i) (st.2.outbox i)).eval.support) :
      MSubPost S' sd t mc C iq sA st (sA.cacheOutbox i pkts) st
  /-- Round advance forwards verified `msgCap`-gated injections and advances both states. -/
  | adv (fo : Fin n → Finset (SyncSignedChain n)) (hlt : sA.net.currentRound < t + 1)
      (hfo : fo ∈ (sampleMissingOutboxes S' sd C sA (mViews st)).eval.support) :
      MSubPost S' sd t mc C iq sA st
        (sA.advance C (fun j => if j ∉ C then some (sA.keys j).pk else sA.net.pks j) fo)
        (st.1, ((mApplyInjects sd (t + 1) mc
          (syncSigVerifiedInjections S' sd
            (fun j => if j ∉ C then some (sA.keys j).pk else sA.net.pks j)
            sA.net.currentRound sA.net.injected)
          st.2).onBackdoor sd (t + 1) .advanceRound).2)

private theorem mSub_inspect_len_le {n t : ℕ} [NeZero n] (sd i : Fin n) (st : DSWordState n) :
    ((syncSigIdealNetPort n).reply
      (.inr (.partyView st.2.currentRound (st.2.ready i) (st.2.outbox i)))).length ≤
      (encDSWordState n t sd st).length + (n + 8) * (n + 4) := by
  have h := (length_dsSyncSigStepRouted_le (t := t) sd ∅ (.inr (.inspectParty i)) st).1
  dsimp only [dsSyncSigStepRouted, routedPure_inr, SyncSigWordState.onBackdoor] at h
  exact (Nat.le_add_right _ 2).trans (h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (length_syncSigIdeal_inspectParty_le i) 1)) _))

private theorem mInject_mapM_fits {n : ℕ} [NeZero n] (sd : Fin n) (t κ b L : ℕ)
    (msgCap : ℕ → ℕ) (C : Finset (Fin n)) (h4 : 4 ≤ L) :
    ∀ (injs : List (Fin n × SyncSigChain n (List Bool))) (fl : Bool) (st : DSWordState n),
      RepliesFitPost (mDSSubMachine n sd t msgCap κ C) (mIdealIface n) (mSigSubIface n) b L
        (injs.mapM fun p => queryNet (.inr (.inject p.1 p.2))) (fl, st)
        fun _ s' => s'.2 = (st.1, mApplyInjects sd (t + 1) (msgCap κ) injs st.2)
  | [], _, _ => .pure rfl
  | p :: rest, fl, st => by
    rw [List.mapM_cons]
    refine (RepliesFitPost.query
      (post := fun _ (s₁ : Bool × DSWordState n) =>
        s₁.2 = (st.1, if syncSigBackQFits (msgCap κ) (.inject p.1 p.2) then
          (st.2.onBackdoor sd (t + 1) (.inject p.1 p.2)).2 else st.2))
      fun y hy => ?_).bind fun _ s₁ hs₁ =>
        (mInject_mapM_fits sd t κ b L msgCap C h4 rest s₁.1 s₁.2).bind fun _ s₂ hs₂ =>
          .pure (hs₂.trans (congrArg (fun x => (x.1, mApplyInjects _ _ _ rest x.2)) hs₁))
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have hlen (ok : Bool) : ((syncSigBackPort n).reply (.injected ok)).length + 1 ≤ L := by
      rwa [length_syncSigBackPort_reply]
    dsimp only [mDSSubMachine, StateT.run, mSubStep, mSubFits, mSubReject, syncSigBackReject,
      dsSyncSigStepRouted, routedPure_inr, SyncSigWordState.onBackdoor, mSigSubIface,
      WordInterface.net]
    by_cases hf : syncSigBackQFits (msgCap κ) (.inject p.1 p.2) = true
    · simp only [hf, ↓reduceIte]
      split_ifs <;> exact ⟨hlen _, trivial⟩
    · simp only [hf]
      exact ⟨hlen false, rfl⟩

/-- Every reply of `mDSSubMachine` during one `syncSigSim` activation fits inside
`|encDSWordState st| + (n + 8) * (n + 4) + 4`, and every supported post-state satisfies `MSubPost`
and leaves `st` unchanged whenever the touched flag stays `false`. -/
theorem mSub_fits {n : ℕ} [NeZero n] (S' : WordSignatureScheme) (sd : Fin n)
    (t κ b : ℕ) (msgCap : ℕ → ℕ) (C : Finset (Fin n)) (iq : SyncSigFullNetQ n)
    (sA : SyncSigSimState n) (st : DSWordState n) :
    let L := (encDSWordState n t sd st).length + (n + 8) * (n + 4) + 4
    RepliesFitPost (mDSSubMachine n sd t msgCap κ C) (mIdealIface n) (mSigSubIface n) b L
      (((syncSigSim S' n sd (t + 1) κ C).handle (.inr iq)).run sA) (false, st)
      fun y s' => MSubPost S' sd t (msgCap κ) C iq sA st y.2 s'.2 ∧ (s'.1 = false → s'.2 = st) := by
  intro L
  have h4 : 4 ≤ L := Nat.le_add_left 4 _
  have hq (fl : Bool) (i : Fin n) :
      RepliesFitPost (mDSSubMachine n sd t msgCap κ C) (mIdealIface n) (mSigSubIface n) b L
        (queryNet (.inr (.inspectParty i))) (fl, st)
        fun r s' => extractSyncSigPartyView r = mViews st i ∧ s' = (true, st) :=
    .query fun y hy => by
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨(mSub_inspect_len_le sd i st).trans (Nat.le_add_right _ 4), rfl, rfl⟩
  have hpoll : RepliesFitPost (mDSSubMachine n sd t msgCap κ C) (mIdealIface n) (mSigSubIface n)
      b L (pollSyncSigParties n) (false, st) fun v s' => v = mViews st ∧ s'.2 = st := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      have hj (j : Fin m) : RepliesFitPost (mDSSubMachine (m + 1) sd t msgCap κ C)
          (mIdealIface (m + 1)) (mSigSubIface (m + 1)) b L
          (extractSyncSigPartyView <$> queryNet (.inr (.inspectParty j.succ))) (true, st)
          (fun v s' => v = mViews st j.succ ∧ s' = (true, st)) :=
        RepliesFitPost.map (hq true j.succ)
      have hpi := RepliesFitPost.pi_const hj
      exact (RepliesFitPost.map (post := fun v0 s' => v0 = mViews st 0 ∧ s' = (true, st))
        (hq false 0)).bind fun v0 s₁ ⟨hv0, hs₁⟩ => hs₁ ▸ RepliesFitPost.map
          (hpi.mono fun _ _ ⟨hvs, hs₂⟩ =>
            ⟨funext fun j => Fin.cases hv0 (fun j' => congrFun hvs j') j, hs₂ ▸ rfl⟩)
  rcases iq with ⟨⟨i⟩⟩ | ⟨i, pk | _ | _⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run] <;> (try split_ifs with hc) <;>
    try exact .pure ⟨.same, fun _ => rfl⟩
  · exact .pure ⟨.pub i, fun _ => rfl⟩
  · exact .pure ⟨.reg i pk rfl, fun _ => rfl⟩
  · exact hpoll.bind fun _ _ ⟨_, hs⟩ => .pure ⟨hs ▸ .same, fun _ => hs⟩
  · exact hpoll.bind fun _ _ ⟨_, hs⟩ => .pure ⟨hs ▸ .same, fun _ => hs⟩
  · exact (hq false i).bind fun _ _ ⟨_, hs⟩ => .pure (hs ▸ ⟨.same, fun _ => rfl⟩)
  · refine (hq false i).bind fun r s' ⟨hr, hs⟩ => hs ▸ ?_
    split_ifs
    · exact .sample_bind fun pkts hp =>
        .pure ⟨.cache i pkts hc.2.1 hc.2.2 (by rwa [hr] at hp), fun _ => rfl⟩
    · exact .pure ⟨.same, fun _ => rfl⟩
  · exact .pure ⟨.inj j pkt rfl, fun _ => rfl⟩
  · refine hpoll.bind fun v s' ⟨hv, hs⟩ => ?_
    split_ifs
    · refine (mInject_mapM_fits sd t κ b L msgCap C h4 _ s'.1 s'.2).bind fun _ s₁ hs₁ =>
        .sample_bind fun fo hfo =>
          (RepliesFitPost.query (post := fun _ s₂ =>
              s₂ = (true, (s₁.2.1, (s₁.2.2.onBackdoor sd (t + 1) .advanceRound).2)))
            fun y hy => ?_).bind fun _ s₂ hs₂ => .pure <| by
              rw [hs₂, hs₁, hs]
              exact ⟨.adv fo hc (hv ▸ hfo), fun h => nomatch h⟩
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      refine ⟨?_, rfl⟩
      change ((syncSigBackPort n).reply
        (s₁.2.2.onBackdoor sd (t + 1) .advanceRound).1).length + 1 ≤ L
      dsimp only [SyncSigWordState.onBackdoor]
      split_ifs <;> rw [length_syncSigBackPort_reply] <;> exact h4
    · exact .pure ⟨hs ▸ .same, fun _ => hs⟩

/-! ### Round-`0` sender-outbox reserve and per-session signing potential -/

/-- Encoded length of the `inspectParty sd` reply from `st`. -/
@[expose] def mInspLen {n : ℕ} [NeZero n] (sd : Fin n) (st : DSWordState n) : ℕ :=
  ((syncSigIdealNetPort n).reply
    (.inr (.partyView st.2.currentRound (st.2.ready sd) (st.2.outbox sd)))).length

/-- Round-`0` sender-outbox length reserve, monotone non-increasing under every non-initial
`stepHonestPartyWord` call (even on unreachable states with `st.2.currentRound ≠ 0`). -/
@[expose] def mR0Len {n : ℕ} [NeZero n] (sd : Fin n) (t : ℕ) (st : DSWordState n) : ℕ :=
  max (mInspLen sd st)
    (mInspLen sd (if st.2.currentRound = 0 then st else stepHonestPartyWord sd t sd st.1 st.2))

private theorem mR0Len_stepHonest_le {n : ℕ} [NeZero n] (sd i : Fin n) (t : ℕ) (st : DSWordState n)
    (hnot0 : ¬ (st.2.currentRound = 0 ∧ st.1.nextRound i = 0 ∧ i = sd)) :
    mR0Len sd t (stepHonestPartyWord sd t i st.1 st.2) ≤ mR0Len sd t st := by
  by_cases his : i = sd
  · subst his
    by_cases hr0 : st.2.currentRound = 0
    · simp [stepHonestPartyWord, dsRoundCompute, hr0,
        show st.1.nextRound i ≠ 0 from fun h => hnot0 ⟨hr0, h, rfl⟩]
    · set r1 := stepHonestPartyWord i t i st.1 st.2
      have hid : r1.2.currentRound = st.2.currentRound ∧
          stepHonestPartyWord i t i r1.1 r1.2 = r1 := by
        by_cases hno : st.1.nextRound i ≠ st.2.currentRound ∨ t + 1 < st.2.currentRound
        · simp [r1, stepHonestPartyWord, dsRoundCompute, hno]
        push Not at hno
        have hp : r1.2.currentRound = st.2.currentRound ∧
            r1.1.nextRound i ≠ st.2.currentRound := by
          simp only [r1, stepHonestPartyWord, dsRoundCompute, hno.1, Nat.not_lt.mpr hno.2, hr0,
            ne_eq, not_true_eq_false, or_self, ↓reduceIte, SyncSigWordState.onInput]
          split_ifs <;> simp only [Function.update_self] <;> exact ⟨trivial, by omega⟩
        exact ⟨hp.1, by
          dsimp only [stepHonestPartyWord, dsRoundCompute]
          rw [ite_eq_left (.inl (hp.1.symm ▸ hp.2))]⟩
      simp only [mR0Len, hr0, hid.1, ↓reduceIte, hid.2, max_self]
      exact le_max_right _ _
  · have hne : sd ≠ i := Ne.symm his
    have hcongr (st' : DSWordState n) (hcur : st'.2.currentRound = st.2.currentRound)
        (hcor : st'.2.corrupt = st.2.corrupt) (hrdy : st'.2.ready sd = st.2.ready sd)
        (hob : st'.2.outbox sd = st.2.outbox sd) (hpi : st'.2.prevInbox sd = st.2.prevInbox sd)
        (hnr : st'.1.nextRound sd = st.1.nextRound sd)
        (hex : st'.1.extracted sd = st.1.extracted sd) : mR0Len sd t st' = mR0Len sd t st := by
      refine congrArg₂ max (by simp only [mInspLen, hcur, hrdy, hob]) ?_
      by_cases h0 : st.2.currentRound = 0
      · simp only [hcur, h0, ↓reduceIte, mInspLen, hrdy, hob]
      simp only [hcur, h0, ↓reduceIte, stepHonestPartyWord, dsRoundCompute, hnr, hex, hpi,
        SyncSigWordState.onInput, hcor, hrdy, SyncSigWordState.canSendChain]
      split_ifs <;> simp only [mInspLen, hcur, hrdy, hob, Function.update_self]
    refine le_of_eq ?_
    simp only [stepHonestPartyWord, dsRoundCompute, his, ↓reduceIte, SyncSigWordState.onInput]
    split_ifs <;> exact hcongr _ rfl rfl (by simp [hne]) (by simp [hne]) rfl
      (by simp [hne]) (by simp [hne])

/-- Every supported result of a lifted, `replyBound`-lowered `stepParty` activation of `dsWordSim`
returns `.inr (.inl .ack)`, grows `encDSWordState` by at most `dsGrowthConst n t * (replyBound + 1)`
and keeps `mR0Len` within `max (mR0Len st) (4 * replyBound + 4 * n + 20)`. -/
theorem mStepParty_support_le {n : ℕ} [NeZero n] (t mc : ℕ) (p : PPTParam n)
    (k : MultiBCSid n) (i : Fin n) (sD : DSWordSimState n) {y}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (mIdealIface n) p.replyBound
      (ProbOracleComp.simulate (multiDSLiftSimQuery k mc)
        (((dsWordSim n k.sender t p.secParam p.corrupted).handle
          (.inr (.inl (.stepParty i)))).run sD)))) :
    y.1 = .inr (.inl .ack) ∧
      (encDSWordState n t k.sender (y.2.hybrid, y.2.syncSig)).length ≤
        (encDSWordState n t k.sender (sD.hybrid, sD.syncSig)).length +
          dsGrowthConst n t * (p.replyBound + 1) ∧
      mR0Len k.sender t (y.2.hybrid, y.2.syncSig) ≤
        max (mR0Len k.sender t (sD.hybrid, sD.syncSig)) (4 * p.replyBound + 4 * n + 20) := by
  dsimp only [dsWordSim, StateT.run] at hy
  split_ifs at hy with hi hr0
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (ProbOracleComp.simulate_pure .. ▸ hy)
    exact ⟨rfl, Nat.le_add_right _ _, le_max_left _ _⟩
  · rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query] at hy
    obtain ⟨rPoll, hrPoll, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    simp only [multiDSLiftSimQuery, bcBackQFits, ↓reduceIte, ProbOracleComp.lowerWith_map,
      OracleComp.mem_supportWith_map_iff] at hrPoll
    obtain ⟨rRaw, hrRaw, rfl⟩ := hrPoll
    rcases rRaw with _ | (⟨_ | msg, _, _⟩ | _) <;> dsimp only [multiDSClampReply] at hcont <;>
      try exact WordInterface.eq_of_mem_lowerWith_pure (ProbOracleComp.simulate_pure .. ▸ hcont) ▸
        ⟨rfl, Nat.le_add_right _ _, le_max_left _ _⟩
    by_cases hmc : msg.length ≤ mc
    · simp only [hmc, ↓reduceIte, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
        at hcont
      obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
      obtain ⟨u, hu, hdec⟩ := (mIdealIface n).exists_word_of_mem_support_lowerWith_query
        p.replyBound (.inr (k, .poll)) hrRaw
      obtain ⟨u₁, rfl, hback⟩ := Decoder.decode_sum_eq_inr hdec
      have hml := (length_broadcastBackPort_decode_status_le hback).trans (Nat.le_of_succ_le hu)
      have hlen := (length_stepHonestPartyWord_le (t := t) k.sender i
        ({ sD.hybrid with senderInput := some msg }, sD.syncSig)).trans
        ((length_dsWordState_setSenderInput_le k.sender (sD.hybrid, sD.syncSig) msg).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hml)) _))
      rcases hr0 with ⟨hc0, hn0, rfl⟩
      refine ⟨rfl, hlen, ?_⟩
      simp only [stepHonestPartyWord, dsRoundCompute, hc0, hn0, Nat.not_lt_zero, ne_eq,
        not_true_eq_false, or_self, ↓reduceIte, SyncSigWordState.onInput, Nat.zero_lt_succ,
        true_and]
      split_ifs
      · refine le_trans ?_ (le_max_right _ _)
        simp only [mR0Len, ↓reduceIte, max_self, mInspLen, Function.update_self]
        have hsub := (length_encSortedFinset_subset (encSyncSigChain n) (Finset.filter_subset
          (fun ch => sD.syncSig.canSendChain k.sender k.sender ch = true) {⟨msg, [k.sender]⟩})
          ).trans_eq (by rw [length_encSortedFinset, Finset.sum_singleton])
        have ⟨h0, hks⟩ := And.intro (length_encNat_le_self 0) k.sender.isLt
        have hch : (encSyncSigChain n ⟨msg, [k.sender]⟩).length ≤ 2 * msg.length + 2 * n + 4 := by
          enc_len [length_encSyncSigChain, encFinEnum_fin_apply]
        change ((syncSigBackPort n).reply _).length + 1 ≤ _
        enc_len [encChainSet, length_syncSigBackPort_reply]
      · exact (by simp [mR0Len, mInspLen, hc0] : _ ≤ _).trans (le_max_left _ _)
    · simp only [hmc, ↓reduceIte, ProbOracleComp.simulate_pure] at hcont
      exact WordInterface.eq_of_mem_lowerWith_pure hcont ▸
        ⟨rfl, Nat.le_add_right _ _, le_max_left _ _⟩
  all_goals
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] at hy
    repeat obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    exact ⟨rfl, (length_stepHonestPartyWord_le k.sender i (sD.hybrid, sD.syncSig)).trans
      (Nat.le_add_right _ _),
      (mR0Len_stepHonest_le k.sender i t (sD.hybrid, sD.syncSig) hr0).trans (le_max_left _ _)⟩

/-- Upper bound on the signature length of a `k`-tagged length-`l` message under a `K`-bit key. -/
@[expose] def mMsgWeight (cS dS K kLen l : ℕ) : ℕ :=
  cS * (2 * K + 2 * kLen + l + 3) ^ dS

private theorem mMsgWeight_mono (cS dS K : ℕ) {k₁ k₂ l₁ l₂ : ℕ} (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) :
    mMsgWeight cS dS K k₁ l₁ ≤ mMsgWeight cS dS K k₂ l₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Summed signing-weight potential over a finite set of signed chains. -/
@[expose] def mSetPot {n : ℕ} (cS dS K kLen : ℕ) (P : Finset (SyncSignedChain n)) : ℕ :=
  ∑ sc ∈ P, mMsgWeight cS dS K kLen sc.msg.length

/-- Summed signing-weight potential over all packet buffers of a `SyncNetState`. -/
@[expose] def mNetPot {n : ℕ} (cS dS K kLen : ℕ)
    (net : SyncNetState n (SyncSignedChain n)) : ℕ :=
  (∑ j : Fin n, mSetPot cS dS K kLen (net.outbox j)) +
    (∑ j : Fin n, mSetPot cS dS K kLen (net.injected j)) +
    mSetPot cS dS K kLen net.prevHonest +
    ∑ j : Fin n, mSetPot cS dS K kLen (net.prevInjected j)

/-- Round-`0` signing-weight reserve charged to the sender's outbox before the first advance. -/
@[expose] def mR0Pot {n : ℕ} [NeZero n] (cS dS K kLen t : ℕ) (sd : Fin n)
    (curR : ℕ) (st : DSWordState n) : ℕ :=
  if curR = 0 then mR0Len sd t st * mMsgWeight cS dS K kLen (mR0Len sd t st) else 0

/-- Multiplicative factor bounding one signed round batch's encoded length by `mSessBase`. -/
@[expose] def mBatchFactor (n : ℕ) : ℕ :=
  (8 * n + 9) * (2 + (n + 8) * (n + 4)) + 4

/-- Per-step multiplicative padding factor for `mSessPot` (depends only on fixed `(n, t)`). -/
@[expose] def mSessFactor (n t : ℕ) : ℕ :=
  64 * (n + 1) * mBatchFactor n + 16 * dsGrowthConst n t * (n + 10) + 512 * (n + 1)

/-- Unscaled per-session base potential combining raw encoded lengths, key bound, `mNetPot`, and
`mR0Pot`. -/
@[expose] noncomputable def mSessBase {m : ℕ} (t cS dS K : ℕ) (k : MultiBCSid (m + 1))
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st : DSWordState (m + 1)) : ℕ :=
  let kl := (encMultiBCSid (m + 1) k).length
  8 * (encSyncNetState m net).length + 4 * (encDSWordState (m + 1) t k.sender st).length +
    (K + 1) + mNetPot cS dS K kl net + mR0Pot cS dS K kl t k.sender net.currentRound st

/-- Scaled per-session potential `mSessFactor ^ syncNetStepsLeft * mSessBase`. -/
@[expose] noncomputable def mSessPot {m : ℕ} (t cS dS K : ℕ) (k : MultiBCSid (m + 1))
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st : DSWordState (m + 1)) : ℕ :=
  mSessFactor (m + 1) t ^ syncNetStepsLeft (t + 1) net * mSessBase t cS dS K k net st

/-- Unary padding excess of `mSessPot` above the framed raw entry lengths of session `k`. -/
@[expose] noncomputable def mSessExcess {m : ℕ} (t cS dS K : ℕ) (k : MultiBCSid (m + 1))
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st : DSWordState (m + 1)) : ℕ :=
  mSessPot t cS dS K k net st -
    (8 * (encSyncNetState m net).length + 4 * (encDSWordState (m + 1) t k.sender st).length)

/-- Per-activation additive base-potential growth bound for a single session. -/
@[expose] def mSessDelta (n t cS dS K b qlen : ℕ) : ℕ :=
  let rb := 4 * b + 4 * n + 20
  4 * dsGrowthConst n t * (b + 1) + 64 * qlen + 32 * (n + 1) +
    mMsgWeight cS dS K qlen qlen + rb * mMsgWeight cS dS K qlen rb

private theorem mNetPot_reg {n : ℕ} (cS dS K kl : ℕ)
    (net : SyncNetState n (SyncSignedChain n)) (i : Fin n) (pk : List Bool) :
    mNetPot cS dS K kl (net.registerKey i pk) = mNetPot cS dS K kl net := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

private theorem sum_mSetPot_update_le {n : ℕ} (cS dS K kl : ℕ)
    (f : Fin n → Finset (SyncSignedChain n)) (j : Fin n) (P : Finset (SyncSignedChain n)) {d : ℕ}
    (h : mSetPot cS dS K kl P ≤ mSetPot cS dS K kl (f j) + d) :
    ∑ i : Fin n, mSetPot cS dS K kl (Function.update f j P i) ≤
      (∑ i : Fin n, mSetPot cS dS K kl (f i)) + d := by
  rw [Finset.sum_congr rfl fun i _ => Function.apply_update (fun _ Q => mSetPot cS dS K kl Q)
      f j P i, Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
      fun i => mSetPot cS dS K kl (f i)]
  omega

private def mRawChainCost {n : ℕ} (curR : ℕ) (vp : Finset (SyncSignedChain n))
    (ch : SyncSigChain n (List Bool)) : ℕ :=
  4 * ch.msg.length + 2 * (encList (encSyncSignedEntry n)
    (if curR = 0 then [] else pickPrefixEntries vp ch)).length + (8 * n + 9)

private theorem mBatch_sum_le {n : ℕ} (i : Fin n) (curR : ℕ) (vp : Finset (SyncSignedChain n))
    (vc : Finset (SyncSigChain n (List Bool))) (sigs : List (List Bool))
    {R : SyncSigChain n (List Bool) → List Bool → Prop}
    (hsigs : List.Forall₂ R (sortedFinsetList (encSyncSigChain n) vc) sigs)
    (f : SyncSignedChain n → ℕ) (g : SyncSigChain n (List Bool) → ℕ)
    (hfg : ∀ ch sig, R ch sig → f (extendSignedChain i curR vp ch sig) ≤ g ch) :
    ∑ sc ∈ assembleSignedBatch i curR vp (sortedFinsetList (encSyncSigChain n) vc) sigs, f sc ≤
      ∑ ch ∈ vc, g ch := by
  have hzip := hsigs.rec (motive := fun xs ys _ => ((xs.zip ys).map
      (f ∘ fun p => extendSignedChain i curR vp p.1 p.2)).sum ≤ (xs.map g).sum)
    le_rfl fun hr _ ih => Nat.add_le_add (hfg _ _ hr) ih
  rw [assembleSignedBatch, ← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup _),
    ← sum_sortedFinsetList_eq (encSyncSigChain n) vc g]
  exact (((List.dedup_sublist _).map f).sum_le_sum fun _ _ => Nat.zero_le _).trans
    ((List.map_map ..).symm ▸ hzip)

private theorem mBatch_vc_le {m t cS dS K : ℕ} (ST : WordSignatureScheme)
    (k : MultiBCSid (m + 1)) (i : Fin (m + 1))
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st : DSWordState (m + 1)) :
    let vp := verifiedInbox ST k.sender net.pks net.currentRound (net.prevInbox i)
    let vc := validSendChains ST k.sender i net.currentRound net.pks (net.prevInbox i)
      (st.2.outbox i)
    let base := mSessBase t cS dS K k net st
    (∑ ch ∈ vc, mMsgWeight cS dS K (encMultiBCSid (m + 1) k).length ch.msg.length) ≤ base ∧
      (∑ ch ∈ vc, mRawChainCost net.currentRound vp ch) ≤
        (8 * (m + 1) + 9) * (2 + (m + 1 + 8) * (m + 1 + 4)) * base := by
  intro vp vc base
  set kl := (encMultiBCSid (m + 1) k).length
  let w := mMsgWeight cS dS K kl
  have hbd : (encSyncNetState m net).length +
      (encDSWordState (m + 1) t k.sender st).length + 1 ≤ base := by
    dsimp only [base, mSessBase]
    omega
  by_cases hr : net.currentRound = 0
  · by_cases his : i = k.sender
    · have hobI : (encSortedFinset (encSyncSigChain (m + 1)) (st.2.outbox i)).length ≤
          mInspLen k.sender st := by
        rw [his]
        change _ ≤ ((syncSigBackPort (m + 1)).reply _).length + 1
        enc_len [length_syncSigBackPort_reply, encChainSet]
      have hr0 : _ ≤ mR0Len k.sender t st := hobI.trans (le_max_left _ _)
      have hvc : vc ⊆ st.2.outbox i := Finset.filter_subset _ _
      have hw := (sum_le_mul_encSortedFinset (encSyncSigChain (m + 1)) hvc (fun c => w c.msg.length)
        (w (mR0Len k.sender t st)) fun ch hch => by
          have hs := length_encSyncSigChain ch ▸ (Finset.single_le_sum
            (f := fun c => 2 * (encSyncSigChain (m + 1) c).length + 1)
            (fun _ _ => Nat.zero_le _) (hvc hch)).trans_eq (length_encSortedFinset _ _).symm
          exact (mMsgWeight_mono cS dS K le_rfl (by omega)).trans
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
        ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ hr0))
      have hrc := sum_le_mul_encSortedFinset (encSyncSigChain (m + 1)) hvc
        (mRawChainCost net.currentRound vp) (8 * (m + 1) + 9) fun ch _ => by
          simp only [mRawChainCost, hr, ↓reduceIte, encList_nil, List.length_nil,
            length_encSyncSigChain]
          nlinarith
      refine ⟨hw.trans ((ite_eq_left (e := 0) hr).symm.le.trans (Nat.le_add_left _ _)),
        hrc.trans ((Nat.mul_le_mul_left _ ((hobI.trans (mSub_inspect_len_le (t := t) k.sender
          k.sender st)).trans ((Nat.add_le_add (by omega : _ ≤ 2 * base) (Nat.le_mul_of_pos_right _
          (show 0 < base by omega))).trans_eq (Nat.add_mul ..).symm))).trans_eq
          (Nat.mul_assoc _ _ _).symm)⟩
    · simp only [show vc = ∅ from Finset.eq_empty_of_forall_notMem fun _ hch => by
        simpa [canSendFrom, hr, his] using (Finset.mem_filter.mp hch).2,
        Finset.sum_empty, Nat.zero_le, and_self]
  · have hlift (f : SyncSigChain (m + 1) (List Bool) → ℕ) (g : SyncSignedChain (m + 1) → ℕ)
        (hfg : ∀ ch sc₀, pickPrefixChain? vp ch = some sc₀ → sc₀.msg = ch.msg → f ch ≤ g sc₀) :=
      (Finset.sum_le_sum (s := vc) fun ch hch => by
        obtain ⟨sc₀, -, hp, ht, -⟩ := (validSend_nodup_and_prefix ST k.sender i _ _ _ hch).2 hr
        simpa only [hp, Option.elim_some] using hfg ch sc₀ hp (congrArg SyncSigChain.msg ht)).trans
        (sum_validSend_pos_le ST k.sender i hr net.pks (net.prevInbox i) (st.2.outbox i) g)
    have hw := hlift (fun c => w c.msg.length) (fun s => w s.msg.length) fun _ _ _ h => by rw [h]
    have hu := Finset.sum_union_le_of_nonneg (s := net.prevHonest) (t := net.prevInjected i)
      (f := fun sc => mMsgWeight cS dS K kl sc.msg.length) fun _ _ => Nat.zero_le _
    have hsi := Finset.single_le_sum (f := fun j => mSetPot cS dS K kl (net.prevInjected j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hrc := hlift (mRawChainCost net.currentRound vp)
      (fun sc => (8 * (m + 1) + 9) * (2 * (encSyncSignedChain (m + 1) sc).length + 1))
      fun ch sc₀ hp hm => by
        simp only [mRawChainCost, hr, ↓reduceIte, pickPrefixEntries, hp, Option.elim_some,
          length_encSyncSignedChain, ← hm]
        nlinarith
    rw [← Finset.mul_sum, ← length_encSortedFinset] at hrc
    refine ⟨?_, hrc.trans ((Nat.mul_le_mul_left _ ((length_syncNet_prevInbox_le net i).trans
      ((show _ ≤ 2 * base by omega).trans (Nat.mul_le_mul_right _ (Nat.le_add_right 2 _))))
      ).trans_eq (Nat.mul_assoc _ _ _).symm)⟩
    dsimp only [base, mSessBase, mNetPot, mSetPot, SyncNetState.prevInbox, kl, w] at hw hu hsi ⊢
    omega

private theorem mBatch_bounds {m t cS dS κ : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (bk : SyncSigBoundedKeys S (m + 1) κ) (k : MultiBCSid (m + 1)) (i : Fin (m + 1))
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st : DSWordState (m + 1))
    {pkts : Finset (SyncSignedChain (m + 1))}
    (hpkts : pkts ∈ (signRoundBatch (taggedWordSig S k) k.sender i (bk.keys i).sk
      net.currentRound net.pks (net.prevInbox i) (st.2.outbox i)).eval.support) :
    let K := syncSigKeyBound S κ
    let base := mSessBase t cS dS K k net st
    mSetPot cS dS K (encMultiBCSid (m + 1) k).length pkts ≤ base ∧
      (encSignedChainSet (m + 1) pkts).length ≤ mBatchFactor (m + 1) * base := by
  intro K base
  set kl := (encMultiBCSid (m + 1) k).length
  rw [signRoundBatch, signRoundBatchM, ProbComp.eval_map, PMF.mem_support_map_iff] at hpkts
  obtain ⟨sigs, hsigs, rfl⟩ := hpkts
  rw [ProbComp.mem_support_mapM_iff, List.forall₂_map_left_iff] at hsigs
  have hpair := mBatch_vc_le (t := t) (cS := cS) (dS := dS) (K := K) (taggedWordSig S k) k i net st
  refine ⟨(mBatch_sum_le i _ _ _ sigs hsigs _ _ fun _ _ _ => le_rfl).trans hpair.1, ?_⟩
  rw [encSignedChainSet, length_encSortedFinset, mBatchFactor, Nat.add_mul]
  refine (mBatch_sum_le i net.currentRound _ _ sigs hsigs
    (fun sc => 2 * (encSyncSignedChain (m + 1) sc).length + 1)
    (fun ch => mRawChainCost net.currentRound _ ch + 4 * mMsgWeight cS dS K kl ch.msg.length)
    fun ch sig hs => ?_).trans ((Finset.sum_add_distrib.trans
      (congrArg _ (Finset.mul_sum ..).symm)).le.trans
      (Nat.add_le_add hpair.2 (Nat.mul_le_mul_left 4 hpair.1)))
  have ⟨h1, h2, h⟩ := And.intro (bk.bounded i).2 (And.intro (length_tagSyncSigMsg k ch.msg) i.isLt)
  have hsl : sig.length ≤ mMsgWeight cS dS K kl ch.msg.length :=
    (hsign ((bk.keys i).sk, tagSyncSigMsg k ch.msg) sig hs).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _))
  simp only [extendSignedChain, mRawChainCost, length_encSyncSignedChain,
    length_encList_append_singleton, length_encSyncSignedEntry]
  omega

private theorem mDS_applyInjects_le {n : ℕ} [NeZero n] (sd : Fin n) (t mc : ℕ)
    (stH : DSHybridState n (List Bool)) :
    ∀ (l : List (Fin n × SyncSigChain n (List Bool))) (w : SyncSigWordState n),
      (encDSWordState n t sd (stH, mApplyInjects sd (t + 1) mc l w)).length ≤
        (encDSWordState n t sd (stH, w)).length +
          dsGrowthConst n t * (l.map fun p => (encSyncSigChain n p.2).length + 2 * n + 5).sum
  | [], _ => Nat.le_add_right _ _
  | p :: rest, w => by
    refine (mDS_applyInjects_le sd t mc stH rest _).trans ?_
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    split_ifs
    · have hs := (length_dsSyncSigStepRouted_le (t := t) sd ∅ (.inr (.inject p.1 p.2))
        (stH, w)).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (length_syncSigIdeal_inject_le p.1 p.2) 1)) _)
      simp only [dsSyncSigStepRouted, routedPure_inr, Nat.mul_add] at hs
      omega
    · omega

private theorem mVerifiedInj_sum_le {m : ℕ} (ST : WordSignatureScheme) (sd : Fin (m + 1))
    (pks : Fin (m + 1) → Option (List Bool))
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) :
    ((syncSigVerifiedInjections ST sd pks net.currentRound net.injected).map
      fun p => (encSyncSigChain (m + 1) p.2).length + 2 * (m + 1) + 5).sum ≤
      (2 * (m + 1) + 5) * (encSyncNetState m net).length := by
  rw [syncSigVerifiedInjections, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, List.map_map]
  refine (List.sum_le_sum (g := fun j =>
      (2 * (m + 1) + 5) * (encSignedChainSet (m + 1) (net.injected j)).length)
    fun j _ => ?_).trans ?_
  · simp only [Function.comp_apply, List.map_map, sum_sortedFinsetList_eq]
    exact sum_le_mul_encSortedFinset (encSyncSignedChain (m + 1)) (Finset.filter_subset _ _) _ _
      fun sc _ => by nlinarith [length_encSyncSigChain_toChain_le sc]
  · rw [← List.sum_toFinset _ (List.nodup_finRange _),
      show (List.finRange (m + 1)).toFinset = Finset.univ from Finset.ext fun _ => by simp,
      ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ ((sum_length_le_encFinFn _ net.injected).trans
      (by linarith [length_encSyncNetState net]))

private theorem mSessBase_advance_le {m t cS dS κ mc : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (bk : SyncSigBoundedKeys S (m + 1) κ) (C : Finset (Fin (m + 1))) (k : MultiBCSid (m + 1))
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st : DSWordState (m + 1))
    {fo : Fin (m + 1) → Finset (SyncSignedChain (m + 1))}
    (hfo : fo ∈ (sampleMissingOutboxes (taggedWordSig S k) k.sender C
      ⟨bk.keys, net⟩ (mViews st)).eval.support) :
    let sA : SyncSigSimState (m + 1) := ⟨bk.keys, net⟩
    let pksNow := fun j => if j ∉ C then some (bk.keys j).pk else net.pks j
    let K := syncSigKeyBound S κ
    mSessBase t cS dS K k (sA.advance C pksNow fo).net
      (st.1, ((mApplyInjects k.sender (t + 1) mc
        (syncSigVerifiedInjections (taggedWordSig S k) k.sender pksNow
          net.currentRound net.injected) st.2).onBackdoor k.sender (t + 1) .advanceRound).2) ≤
      mSessFactor (m + 1) t * mSessBase t cS dS K k net st := by
  intro sA pksNow K
  set kl := (encMultiBCSid (m + 1) k).length
  set base := mSessBase t cS dS K k net st
  have hnl := length_encSyncNetState net
  have hbase : 8 * (encSyncNetState m net).length +
      4 * (encDSWordState (m + 1) t k.sender st).length + (K + 1) +
      (∑ j, mSetPot cS dS K kl (net.outbox j)) +
      (∑ j, mSetPot cS dS K kl (net.injected j)) ≤ base := by
    dsimp only [base, mSessBase, mNetPot, kl]
    omega
  have hfi (i : Fin (m + 1)) : mSetPot cS dS K kl (fo i) ≤ base ∧
      (encSignedChainSet (m + 1) (fo i)).length ≤ mBatchFactor (m + 1) * base := by
    have hi := (OracleComp.mem_supportWith_pi_iff _ _ _).mp (ProbComp.support_eval _ ▸ hfo) i
    split_ifs at hi
    · exact mBatch_bounds hsign bk k i net st ((ProbComp.support_eval _).symm ▸ hi)
    · rw [OracleComp.eq_of_mem_supportWith_pure hi]
      dsimp only
      have hsp := Finset.single_le_sum (f := fun j => mSetPot cS dS K kl (net.outbox j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hob := length_encFinFn_entry_le (encSignedChainSet (m + 1)) net.outbox i
      exact ⟨by omega, (by omega : _ ≤ base).trans
        (Nat.le_mul_of_pos_left base (Nat.add_pos_right _ (by omega)))⟩
  have hnet' := length_advance_net_le C sA fo <| (length_honestOutboxPkts_le C fo).trans
    ((Finset.sum_le_sum fun i _ => (hfi i).2).trans_eq
      (show _ = (m + 1) * (mBatchFactor (m + 1) * base) by simp))
  have hhoP : mSetPot cS dS K kl (honestOutboxPkts C fo) ≤ (m + 1) * base :=
    ((Finset.sum_biUnion_le_of_nonneg _ fo fun _ _ => Nat.zero_le _).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))).trans
      ((Finset.sum_le_sum fun i _ => (hfi i).1).trans_eq (by simp))
  have hkeys : (encSyncSigKeys (m + 1) bk.keys).length ≤ 6 * (m + 1) * base :=
    (length_encFinFn_le (m + 1) encSyncSigKeyPair bk.keys (bound := 3 * K + 1) fun i => by
      obtain ⟨h1, h2⟩ := bk.bounded i
      enc_len [encSyncSigKeyPair_apply, encSyncSigKeyPairFields]).trans
        ((Nat.mul_le_mul_left _ (show 2 * (3 * K + 1) + 1 ≤ 6 * base by omega)).trans_eq (by ring))
  set injs := syncSigVerifiedInjections (taggedWordSig S k) k.sender pksNow
    net.currentRound net.injected
  have hd1 := (mDS_applyInjects_le k.sender t mc st.1 injs st.2).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((mVerifiedInj_sum_le (taggedWordSig S k) k.sender pksNow net).trans
        (Nat.mul_le_mul_left _ (show (encSyncNetState m net).length ≤ base by omega)))) _)
  have hd2 := (length_dsSyncSigStepRouted_le (t := t) k.sender ∅ (.inr .advanceRound)
    (st.1, mApplyInjects k.sender (t + 1) mc injs st.2)).2
  rw [show ((syncSigIdealNetPort (m + 1)).query (.inr .advanceRound)).length = 1 from rfl] at hd2
  have hG : 4 * (dsGrowthConst (m + 1) t * ((2 * (m + 1) + 5) * base)) +
      8 * dsGrowthConst (m + 1) t ≤ 16 * dsGrowthConst (m + 1) t * (m + 1 + 10) * base := by
    nlinarith [Nat.le_mul_of_pos_right (8 * dsGrowthConst (m + 1) t) (show 0 < base by omega)]
  have hB : 16 * ((m + 1) * (mBatchFactor (m + 1) * base)) ≤
      64 * (m + 1 + 1) * mBatchFactor (m + 1) * base := by nlinarith
  have hC : 32 * (6 * (m + 1) * base) + 80 * (m + 1) + 80 + (m + 1) * base + base ≤
      512 * (m + 1 + 1) * base := by
    nlinarith [Nat.le_mul_of_pos_right (m + 1) (show 0 < base by omega)]
  rw [mSessFactor, Nat.add_mul, Nat.add_mul]
  simp only [mSessBase, mNetPot, mR0Pot, SyncSigSimState.advance, sA, pksNow, mSetPot, kl,
    dsSyncSigStepRouted, routedPure_inr, Finset.sum_empty, Finset.sum_const_zero, zero_add,
    Nat.succ_ne_zero, ↓reduceIte, add_zero, Prod.mk.eta] at hnet' hhoP hbase hd1 hd2 ⊢
  omega

private theorem mSessPot_of_step {m t cS dS K δ : ℕ} (k : MultiBCSid (m + 1))
    {net net' : SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    {st st' : DSWordState (m + 1)}
    (h : (syncNetStepsLeft (t + 1) net' ≤ syncNetStepsLeft (t + 1) net ∧
        mSessBase t cS dS K k net' st' ≤ mSessBase t cS dS K k net st + δ) ∨
      (syncNetStepsLeft (t + 1) net' + 1 ≤ syncNetStepsLeft (t + 1) net ∧
        mSessBase t cS dS K k net' st' ≤ mSessFactor (m + 1) t * mSessBase t cS dS K k net st)) :
    mSessPot t cS dS K k net' st' ≤ mSessPot t cS dS K k net st +
      mSessFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) * δ := by
  have hpos : 0 < mSessFactor (m + 1) t := Nat.add_pos_right _ (by omega)
  rcases h with ⟨hs, hb⟩ | ⟨hs, hb⟩
  · exact (Nat.mul_le_mul (Nat.pow_le_pow_right hpos hs) hb).trans
      ((Nat.mul_add _ _ _).le.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right δ (Nat.pow_le_pow_right hpos (syncNetStepsLeft_le (t + 1) net))) _))
  · exact ((Nat.mul_le_mul_left _ hb).trans ((Nat.mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_right _ ((pow_succ _ _).symm.le.trans
        (Nat.pow_le_pow_right hpos hs))))).trans (Nat.le_add_right _ _)

private theorem mSessPot_sub_le {m t cS dS κ mc b qlen : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (bk : SyncSigBoundedKeys S (m + 1) κ) (C : Finset (Fin (m + 1)))
    (k : MultiBCSid (m + 1)) (iq : SyncSigFullNetQ (m + 1))
    (hk : (encMultiBCSid (m + 1) k).length ≤ qlen)
    (hiq : ((syncSigFullNetPort (m + 1)).query iq).length ≤ qlen)
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st : DSWordState (m + 1))
    {sA' : SyncSigSimState (m + 1)} {st' : DSWordState (m + 1)}
    (hpost : MSubPost (taggedWordSig S k) k.sender t mc C iq ⟨bk.keys, net⟩ st sA' st') :
    let K := syncSigKeyBound S κ
    mSessPot t cS dS K k sA'.net st' ≤ mSessPot t cS dS K k net st +
      mSessFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) *
        mSessDelta (m + 1) t cS dS K b qlen := by
  intro K
  set kl := (encMultiBCSid (m + 1) k).length
  set base := mSessBase t cS dS K k net st
  have hF : 32 * mBatchFactor (m + 1) + 34 ≤ mSessFactor (m + 1) t := by
    dsimp only [mSessFactor]
    nlinarith
  refine mSessPot_of_step k ?_
  rcases hpost with _ | i | ⟨i, pk, rfl⟩ | ⟨j, pkt, rfl⟩ | ⟨i, pkts, hlt, hrdy, hpkts⟩ |
    ⟨fo, hlt, hfo⟩
  · exact .inl ⟨le_rfl, Nat.le_add_right _ _⟩
  · by_cases hc : net.currentRound = 0 ∧ net.pks i = none
    · have ⟨hpk, hr⟩ := And.intro (bk.bounded i).1
        (length_syncNet_registerKey_le net i (bk.keys i).pk)
      refine .inr ⟨syncNetStepsLeft_registerKey_lt (t + 1) _ hc,
        le_trans ?_ (Nat.mul_le_mul_right base (show 33 ≤ _ by omega))⟩
      simp only [base, mSessBase, mNetPot_reg, SyncNetState.registerKey_currentRound]
      omega
    · exact .inl (by simp [SyncNetState.registerKey, hc])
  · obtain ⟨hs, hl⟩ := length_syncNet_onInput_le (t + 1) i (.registerKey pk) net
    have hq : ((syncNetPartyPort (m + 1)).query (i, .registerKey pk)).length + 2 ≤ qlen := hiq
    refine .inl ⟨hs, ?_⟩
    simp only [mSessBase, mSessDelta, SyncNetState.onInput, mNetPot_reg,
      SyncNetState.registerKey_currentRound] at hl ⊢
    omega
  · obtain ⟨hs, hl⟩ := length_syncNet_onBackdoor_le (t + 1) (.inject j pkt) net
    have hq : ((syncNetBackPort (m + 1)).query (.inject j pkt)).length + 2 ≤ qlen := hiq
    have hp := length_encSyncSignedChain pkt ▸ length_syncNetBack_inject_le j pkt
    have hwm := mMsgWeight_mono cS dS K hk (show pkt.msg.length ≤ qlen by omega)
    refine .inl ⟨hs, ?_⟩
    dsimp only [SyncNetState.onBackdoor] at hl ⊢
    split_ifs at hl ⊢ <;> try exact Nat.le_add_right _ _
    have hu := sum_mSetPot_update_le cS dS K kl net.injected j (insert pkt (net.injected j))
      (d := mMsgWeight cS dS K qlen qlen) <| by
        by_cases hm : pkt ∈ net.injected j
        · simp [mSetPot, hm]
        · exact ((Finset.sum_insert hm).trans (add_comm ..)).le.trans (Nat.add_le_add_left hwm _)
    dsimp only [mSessBase, mNetPot, mSessDelta, kl] at hl hu ⊢
    omega
  · have ⟨hpk, hr⟩ := And.intro (bk.bounded i).1
      (length_syncNet_registerKey_le net i (bk.keys i).pk)
    obtain ⟨hp, hl⟩ : mSetPot cS dS K kl pkts ≤ base ∧ _ ≤ mBatchFactor (m + 1) * base :=
      mBatch_bounds (t := t) hsign bk k i net st hpkts
    have ho := length_syncNet_setOutbox_le (net.registerKey i (bk.keys i).pk) i pkts
    have hu := sum_mSetPot_update_le cS dS K kl (net.registerKey i (bk.keys i).pk).outbox i pkts
      (Nat.le_add_left _ _)
    have hnr := mNetPot_reg cS dS K kl net i (bk.keys i).pk
    refine .inr ⟨syncNetStepsLeft_setOutbox_lt (t + 1) _ pkts hlt hrdy,
      le_trans ?_ (Nat.mul_le_mul_right base hF)⟩
    have hbe : mSessBase t cS dS K k net st = base := rfl
    simp only [Nat.add_mul, Nat.mul_assoc, SyncSigSimState.cacheOutbox, mSessBase, mNetPot, kl,
      SyncNetState.registerKey_currentRound] at hnr hu hbe ho hp ⊢
    omega
  · refine .inr ⟨syncNetStepsLeft_advance_lt hlt rfl (Finset.sum_le_sum fun j _ => ?_),
      mSessBase_advance_le hsign bk C k net st hfo⟩
    by_cases hj : j ∈ C <;> simp [SyncSigSimState.advance, hj]

/-! ### Two-table excess-padded `WordCodec` and additive growth -/

/-- Association-list table of `multiSyncSigSim` shadow `SyncNetState` sessions. -/
abbrev MNetTbl (m : ℕ) : Type :=
  List (MultiBCSid (m + 1) × SyncNetState (m + 1) (SyncSignedChain (m + 1)))

/-- Unpacked raw components of a `multiDSWordSimOfEUFCMA` state. -/
structure MJointParts (m : ℕ) where
  /-- Shared honest key table. -/
  keys : Fin (m + 1) → SyncSigKeyPair
  /-- `multiSyncSigSim` session table. -/
  tblA : MNetTbl m
  /-- Raw encoded `multiDSWordSim` session table. -/
  rawD : List (MultiBCSid (m + 1) × List Bool)

/-- `PPTParam` paired with unpacked `MJointParts`. -/
structure MJointCtx (m : ℕ) where
  /-- Active PPT parameter. -/
  param : PPTParam (m + 1)
  /-- Unpacked simulator state parts. -/
  parts : MJointParts m

noncomputable section

/-- Framed encoding of `MNetTbl m`. -/
abbrev encMNetTbl (m : ℕ) : MNetTbl m ↪ List Bool :=
  encList (encProd (encMultiBCSid (m + 1)) (encSyncNetState m))

/-- Framed encoding of `MJointParts m`. -/
enc_structure encMJointParts (m : ℕ) : MJointParts m where
  keys : (encSyncSigKeys (m + 1)), tblA : (encMNetTbl m), rawD : (encMultiBCRawTable (m + 1))

/-- Framed encoding of `MJointCtx m`. -/
enc_structure encMJointCtx (m : ℕ) : MJointCtx m where
  param : (encPPTParam (m + 1)), parts : (encMJointParts m)

private def mDSEntryEnc (m t : ℕ) (sd : Fin (m + 1)) : DSWordSimState (m + 1) ↪ List Bool :=
  (DSWordSimState.equivWordState (m + 1)).toEmbedding.trans (encDSWordState (m + 1) t sd)

/-- Per-sender `WordCodec` for `DSWordSimState (m + 1)` via `dsWordStateDecoder`. -/
@[expose] def mDSEntryCodec (m t : ℕ) (sd : Fin (m + 1)) : WordCodec (DSWordSimState (m + 1)) :=
  WordCodec.ofDecoder ((dsWordStateDecoder (m + 1) t sd).mapEquiv
    (DSWordSimState.equivWordState (m + 1)))

/-- Reset any bitstring strictly longer than `K` to `[]`. -/
@[expose] def mClampWord (K : ℕ) (w : List Bool) : List Bool :=
  if w.length ≤ K then w else []

/-- Clamp every key word in a table to `syncSigKeyBound S κ`, yielding `SyncSigBoundedKeys`. -/
@[expose] def mClampKeys (S : WordSignatureScheme) (n κ : ℕ) (keys : Fin n → SyncSigKeyPair) :
    SyncSigBoundedKeys S n κ where
  keys i := ⟨mClampWord (syncSigKeyBound S κ) (keys i).pk,
    mClampWord (syncSigKeyBound S κ) (keys i).sk⟩
  bounded i := by
    dsimp only [mClampWord]
    constructor <;> split_ifs with h <;> simp [h]

/-- Project a joint simulator state to its unpacked `MJointParts`. -/
@[expose] def mPartsOf {m κ : ℕ} {S : WordSignatureScheme} (t : ℕ) (s : MSimState S (m + 1) κ) :
    MJointParts m :=
  ⟨s.1.keys.keys, s.1.sessions, s.2.map fun e => (e.1, (mDSEntryCodec m t e.1.sender).enc e.2)⟩

/-- Deduplicated union of session keys present in `tblA` and `rawD`. -/
@[expose] def mActiveKeys {m : ℕ} (tblA : MNetTbl m)
    (rawD : List (MultiBCSid (m + 1) × List Bool)) : List (MultiBCSid (m + 1)) :=
  (tblA.map Prod.fst ++ rawD.map Prod.fst).dedup

/-- Total unary excess padding summed over `mActiveKeys u.tblA u.rawD`. -/
@[expose] def mJointPad {m : ℕ} (t cS dS K : ℕ) (C : Finset (Fin (m + 1)))
    (u : MJointParts m) : ℕ :=
  ((mActiveKeys u.tblA u.rawD).map fun k =>
    mSessExcess t cS dS K k ((u.tblA.lookup k).getD { corrupt := C })
      ((dsWordStateDecoder (m + 1) t k.sender).decode
        ((u.rawD.lookup k).getD (encDSWordState (m + 1) t k.sender (multiDSInitSession C))))).sum

/-- Pack `MJointParts` together with its unary excess padding. -/
@[expose] def mJointPack {m : ℕ} (S : WordSignatureScheme) (t cS dS κ : ℕ)
    (C : Finset (Fin (m + 1))) (u : MJointParts m) : List Bool :=
  encProd encBits encUnary (encMJointParts m u, mJointPad t cS dS (syncSigKeyBound S κ) C u)

/-- Total decoder for the unpadded `MJointParts` triple. -/
@[expose] def mRawDec (m : ℕ) :=
  (Decoder.finFn (m + 1) syncSigKeyPairDecoder).pair
    ((Decoder.list ((multiBCSidDecoder (m + 1)).pair (syncNetStateDecoder m))).pair Decoder.bits)

/-- Total decoder for `mJointCodec`. -/
@[expose] def mJointDec {m : ℕ} (S : WordSignatureScheme) (t κ : ℕ) (w : List Bool) :
    MSimState S (m + 1) κ :=
  let (keys, tblA, rawD) := (mRawDec m).decode ((Decoder.bits.pair Decoder.unary).decode w).1
  (⟨mClampKeys S (m + 1) κ keys, tblA⟩, (multiBCTableCodec (mDSEntryCodec m t)).decode rawD)

/-- Decode and normalize a state word directly to `MJointParts`. -/
@[expose] def mJointUnpack {m : ℕ} (S : WordSignatureScheme) (t κ : ℕ) (w : List Bool) :
    MJointParts m :=
  let (keys, tblA, rawD) := (mRawDec m).decode ((Decoder.bits.pair Decoder.unary).decode w).1
  ⟨(mClampKeys S (m + 1) κ keys).keys, tblA, normMultiBCRawTable (mDSEntryCodec m t) rawD⟩

/-- `mJointUnpack` matches `mPartsOf ∘ mJointDec`. -/
theorem mJointUnpack_eq_partsOf {m : ℕ} (S : WordSignatureScheme) (t κ : ℕ) (w : List Bool) :
    mJointUnpack (m := m) S t κ w = mPartsOf t (mJointDec S t κ w) := by
  dsimp only [mJointUnpack, mPartsOf, mJointDec]
  rcases (mRawDec m).decode ((Decoder.bits.pair Decoder.unary).decode w).1 with ⟨_, _, _⟩
  exact congrArg _ (normMultiBCRawTable_eq_map _ _)

/-- Looking up and decoding key `k` in `(mPartsOf t s).rawD` recovers `multiDSSimGetSession`. -/
theorem mPartsOf_lookupD_eq {m κ : ℕ} {S : WordSignatureScheme} (t : ℕ)
    (C : Finset (Fin (m + 1))) (s : MSimState S (m + 1) κ) (k : MultiBCSid (m + 1)) :
    (dsWordStateDecoder (m + 1) t k.sender).decode (((mPartsOf t s).rawD.lookup k).getD
      (encDSWordState (m + 1) t k.sender (multiDSInitSession C))) =
    ((multiDSSimGetSession C s.2 k).hybrid, (multiDSSimGetSession C s.2 k).syncSig) := by
  dsimp only [mPartsOf, multiDSSimGetSession]
  rw [lookup_map_pair fun (j : MultiBCSid (m + 1)) v => (mDSEntryCodec m t j.sender).enc v]
  cases s.2.lookup k with
  | none => exact Decoder.decode_enc _ _
  | some v => exact Decoder.decode_enc (dsWordStateDecoder (m + 1) t k.sender) (v.hybrid, v.syncSig)

/-- Upserting an encoded `DSWordSimState` into `(mPartsOf t s).rawD` commutes with `mPartsOf`. -/
theorem mPartsOf_upsertD_eq {m κ : ℕ} {S : WordSignatureScheme} (t : ℕ)
    (s : MSimState S (m + 1) κ) (k : MultiBCSid (m + 1)) (v : DSWordSimState (m + 1)) :
    upsertAssoc k (encDSWordState (m + 1) t k.sender (v.hybrid, v.syncSig)) (mPartsOf t s).rawD =
      (upsertAssoc k v s.2).map fun e => (e.1, (mDSEntryCodec m t e.1.sender).enc e.2) :=
  (map_pair_upsertAssoc (fun (j : MultiBCSid (m + 1)) w =>
    (mDSEntryCodec m t j.sender).enc w) k v s.2).symm

/-- `mJointDec` is a left inverse of `mJointPack ∘ mPartsOf`. -/
theorem mJointDec_pack {m κ : ℕ} (S : WordSignatureScheme) (t cS dS : ℕ)
    (C : Finset (Fin (m + 1))) (s : MSimState S (m + 1) κ) :
    mJointDec S t κ (mJointPack S t cS dS κ C (mPartsOf t s)) = s := by
  dsimp only [mJointDec, mJointPack, mPartsOf]
  rw [Decoder.decode_enc]
  dsimp only
  have hr : encMJointParts m ⟨s.1.keys.keys, s.1.sessions,
      s.2.map fun e => (e.1, (mDSEntryCodec m t e.1.sender).enc e.2)⟩ =
      encProd (encSyncSigKeys (m + 1)) (encProd (encMNetTbl m) encBits)
        (s.1.keys.keys, s.1.sessions, (multiBCTableCodec (mDSEntryCodec m t)).enc s.2) :=
    congrArg (fun w => encProd (encSyncSigKeys (m + 1)) (encProd (encMNetTbl m) encBits)
      (s.1.keys.keys, s.1.sessions, w))
      (encMultiBCTable_eq_raw (fun sd => (mDSEntryCodec m t sd).enc) s.2).symm
  have hd : (mRawDec m).decode (encProd (encSyncSigKeys (m + 1)) (encProd (encMNetTbl m) encBits)
      (s.1.keys.keys, s.1.sessions, (multiBCTableCodec (mDSEntryCodec m t)).enc s.2)) =
      (s.1.keys.keys, s.1.sessions, (multiBCTableCodec (mDSEntryCodec m t)).enc s.2) :=
    Decoder.decode_enc (mRawDec m) _
  rw [hr]
  refine (congrArg (fun r : _ × _ × _ => ((⟨mClampKeys S (m + 1) κ r.1, r.2.1⟩,
    (multiBCTableCodec (mDSEntryCodec m t)).decode r.2.2) : MSimState S (m + 1) κ)) hd).trans ?_
  dsimp only
  rw [WordCodec.decode_enc]
  rcases s with ⟨⟨⟨ks, hbd⟩, sess⟩, tblD⟩
  refine Prod.ext (congrArg (MultiSyncSigSimState.mk · sess) ?_) rfl
  dsimp only [mClampKeys]
  congr 1
  funext i
  obtain ⟨h1, h2⟩ := hbd i
  cases hk : ks i
  simp only [mClampWord, hk] at h1 h2 ⊢
  simp [h1, h2]

/-- Two-table excess-padded `StateCodec` for `multiDSWordSimOfEUFCMA`. -/
@[expose] def mJointCodec {m : ℕ} (S : WordSignatureScheme) (t cS dS : ℕ) (cap msgCap : ℕ → ℕ) :
    StateCodec (multiDSWordSimOfEUFCMA S (m + 1) t cap msgCap) := fun κ C =>
  { enc :=
      { toFun := fun s => mJointPack S t cS dS κ C (mPartsOf t s)
        inj' := fun s₁ s₂ h => (mJointDec_pack S t cS dS C s₁).symm.trans
          ((congrArg (mJointDec S t κ) h).trans (mJointDec_pack S t cS dS C s₂)) }
    decode := mJointDec S t κ
    decode_enc := mJointDec_pack S t cS dS C }

/-- Constant upper bound on the encoded length of a fresh `SyncNetState` across all `C`. -/
@[expose] def mInitNetB (m : ℕ) : ℕ :=
  ∑ C : Finset (Fin (m + 1)), (encSyncNetState m { corrupt := C }).length

/-- Constant upper bound on the encoded length of `multiDSInitSession C` across all `(sd, C)`. -/
@[expose] def mInitDSB (m t : ℕ) : ℕ :=
  ∑ x : Fin (m + 1) × Finset (Fin (m + 1)),
    (encDSWordState (m + 1) t x.1 (multiDSInitSession x.2)).length

/-- Upper bound on the initial `mSessPot` of a freshly touched session with `|k| ≤ qlen`. -/
@[expose] def mInitPotB (m t cS dS K qlen : ℕ) : ℕ :=
  mSessFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) *
    (8 * mInitNetB m + 4 * mInitDSB m t + (K + 1) + 6 * mMsgWeight cS dS K qlen 6)

/-- Per-activation additive encoded-state growth bound of `mJointCodec`. -/
@[expose] def mJointGrowth (S : WordSignatureScheme) (m t cS dS : ℕ)
    (p : PPTParam (m + 1)) (w : List Bool) : ℕ :=
  let qlen := ((multiDSSigRoutedNetPort (m + 1)).query
    ((multiDSSigRoutedNetPort (m + 1)).queryDecoder.decode w)).length
  let K := syncSigKeyBound S p.secParam
  mSessFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) *
      mSessDelta (m + 1) t cS dS K p.replyBound qlen +
    mInitPotB m t cS dS K qlen + 24 * qlen + 18 + 8 * mInitNetB m + 4 * mInitDSB m t

private theorem length_mJointPack_eq {m κ : ℕ} {S : WordSignatureScheme} (t cS dS : ℕ)
    (C : Finset (Fin (m + 1))) (s : MSimState S (m + 1) κ) :
    (mJointPack S t cS dS κ C (mPartsOf t s)).length =
      4 * (encSyncSigKeys (m + 1) s.1.keys.keys).length +
      4 * (encMNetTbl m s.1.sessions).length +
      2 * (encMultiBCTable (mDSEntryEnc m t) s.2).length + 5 +
      ∑ k ∈ (s.1.sessions.map Prod.fst ++ s.2.map Prod.fst).toFinset,
        mSessExcess t cS dS (syncSigKeyBound S κ) k (s.1.getSession C k)
          ((multiDSSimGetSession C s.2 k).hybrid, (multiDSSimGetSession C s.2 k).syncSig) := by
  have ht : encMultiBCRawTable (m + 1) (mPartsOf t s).rawD =
      encMultiBCTable (mDSEntryEnc m t) s.2 := (encMultiBCTable_eq_raw (mDSEntryEnc m t) s.2).symm
  have hks : (mPartsOf t s).rawD.map Prod.fst = s.2.map Prod.fst := by
    simp [mPartsOf, List.map_map, Function.comp_def]
  simp only [mJointPack, mJointPad, mActiveKeys, hks, ← List.sum_toFinset _ (List.nodup_dedup _),
    List.toFinset_dedup, mPartsOf_lookupD_eq t C s]
  dsimp only [mPartsOf, MultiSyncSigSimState.getSession] at ht ⊢
  enc_len [encMJointParts_apply, encMJointPartsFields, ht]

private theorem mTbl_upsert_balance {n : ℕ} {V : Type} (encV : Fin n → V ↪ List Bool)
    (tbl tbl' : List (MultiBCSid n × V)) (k : MultiBCSid n) (dflt : V)
    (h : tbl' = tbl ∨ ∃ v', tbl' = upsertAssoc k v' tbl) :
    (encMultiBCTable encV tbl').length + 2 * (encV k.sender ((tbl.lookup k).getD dflt)).length ≤
      (encMultiBCTable encV tbl).length + 2 * (encV k.sender ((tbl'.lookup k).getD dflt)).length +
        (4 * (encMultiBCSid n k).length + 3 + 2 * (encV k.sender dflt).length) ∧
      (∀ j, j ≠ k → tbl'.lookup j = tbl.lookup j) ∧
      (tbl'.map Prod.fst).toFinset ⊆ insert k (tbl.map Prod.fst).toFinset := by
  rcases h with rfl | ⟨v', rfl⟩
  · exact ⟨Nat.le_add_right _ _, fun _ _ => rfl, Finset.subset_insert _ _⟩
  refine ⟨?_, fun j hj => by simp [lookup_upsertAssoc, hj], fun j hj => ?_⟩
  · have he (v) : (encMultiBCEntry encV (k, v)).length = 2 * (encMultiBCSid n k).length + 1 +
        (encV k.sender v).length := length_encProd _ encBits (k, _)
    simp only [lookup_upsertAssoc, ↓reduceIte, Option.getD_some, encMultiBCTable]
    cases hl : tbl.lookup k with
    | some v =>
      dsimp only [Option.getD_some]
      linarith [length_encList_upsertAssoc_of_some (encMultiBCEntry encV) v' hl, he v, he v']
    | none =>
      dsimp only [Option.getD_none]
      linarith [length_encList_upsertAssoc_of_none (encMultiBCEntry encV) v' hl, he v']
  · simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert] at hj ⊢
    obtain ⟨e, hm, rfl⟩ := hj
    exact (mem_upsertAssoc_cases hm).imp (congrArg Prod.fst) fun h => ⟨e, h, rfl⟩

private theorem mInit_sessPot_le {m t cS dS K qlen : ℕ} (C : Finset (Fin (m + 1)))
    (k : MultiBCSid (m + 1)) (hk : (encMultiBCSid (m + 1) k).length ≤ qlen)
    (hiN : (encSyncNetState m { corrupt := C }).length ≤ mInitNetB m)
    (hiD : (encDSWordState (m + 1) t k.sender (multiDSInitSession C)).length ≤ mInitDSB m t) :
    mSessPot t cS dS K k { corrupt := C } (multiDSInitSession C) ≤
      mInitPotB m t cS dS K qlen := by
  have hr0 : mR0Len k.sender t (multiDSInitSession C) ≤ 6 := by
    simp only [mR0Len, multiDSInitSession, ↓reduceIte, max_self, mInspLen]
    change ((syncSigBackPort (m + 1)).reply (.partyView 0 false ∅)).length + 1 ≤ 6
    have := length_encNat_le_self 0
    enc_len [length_syncSigBackPort_reply, encChainSet, length_encSortedFinset_empty]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.add_pos_right _ (by omega))
    (syncNetStepsLeft_le _ _)) ?_
  have hwm := Nat.mul_le_mul hr0 (mMsgWeight_mono cS dS K hk hr0)
  simp only [mSessBase, mNetPot, mSetPot, mR0Pot, Finset.sum_empty, Finset.sum_const_zero,
    add_zero, ↓reduceIte]
  omega

private theorem mJointPack_single_le {m κ : ℕ} {S : WordSignatureScheme} (t cS dS qlen δ : ℕ)
    (C : Finset (Fin (m + 1))) (s s' : MSimState S (m + 1) κ) (k : MultiBCSid (m + 1))
    (hk : (encMultiBCSid (m + 1) k).length ≤ qlen) (hkeys : s'.1.keys = s.1.keys)
    (hA : s'.1.sessions = s.1.sessions ∨ ∃ v, s'.1.sessions = upsertAssoc k v s.1.sessions)
    (hD : s'.2 = s.2 ∨ ∃ v, s'.2 = upsertAssoc k v s.2)
    (hpot : mSessPot t cS dS (syncSigKeyBound S κ) k (s'.1.getSession C k)
        ((multiDSSimGetSession C s'.2 k).hybrid, (multiDSSimGetSession C s'.2 k).syncSig) ≤
      mSessPot t cS dS (syncSigKeyBound S κ) k (s.1.getSession C k)
        ((multiDSSimGetSession C s.2 k).hybrid, (multiDSSimGetSession C s.2 k).syncSig) + δ) :
    (mJointPack S t cS dS κ C (mPartsOf t s')).length ≤
      (mJointPack S t cS dS κ C (mPartsOf t s)).length +
        (δ + mInitPotB m t cS dS (syncSigKeyBound S κ) qlen +
          24 * qlen + 18 + 8 * mInitNetB m + 4 * mInitDSB m t) := by
  set K := syncSigKeyBound S κ
  obtain ⟨hbA, hoA, hsA⟩ := mTbl_upsert_balance (fun _ => encSyncNetState m) _ _ k { corrupt := C }
    hA
  obtain ⟨hbD, hoD, hsD⟩ :=
    mTbl_upsert_balance (mDSEntryEnc m t) _ _ k (multiDSSimInitSession C) hD
  let ex (u : MSimState S (m + 1) κ) (j : MultiBCSid (m + 1)) :=
    mSessExcess t cS dS K j (u.1.getSession C j)
      ((multiDSSimGetSession C u.2 j).hybrid, (multiDSSimGetSession C u.2 j).syncSig)
  set Ks := (s.1.sessions.map Prod.fst ++ s.2.map Prod.fst).toFinset
  set Ks' := (s'.1.sessions.map Prod.fst ++ s'.2.map Prod.fst).toFinset
  have hsub : Ks' ⊆ insert k Ks := by
    simpa only [Ks', Ks, List.toFinset_append, Finset.insert_union, Finset.union_insert,
      Finset.insert_idem] using Finset.union_subset_union hsA hsD
  have hsum' : ∑ j ∈ Ks', ex s' j ≤ ex s' k + ∑ j ∈ Ks.erase k, ex s j :=
    (Finset.sum_le_sum_of_subset hsub).trans_eq <| by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self k Ks), Finset.erase_insert_eq_erase]
      exact congrArg (ex s' k + ·) (Finset.sum_congr rfl fun j hj => by
        simp only [ex, MultiSyncSigSimState.getSession, multiDSSimGetSession,
          hoA j (Finset.mem_erase.mp hj).1, hoD j (Finset.mem_erase.mp hj).1])
  have hiN := Finset.single_le_sum (f := fun C' => (encSyncNetState m { corrupt := C' }).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)
  have hiD := Finset.single_le_sum (f := fun x : Fin (m + 1) × Finset (Fin (m + 1)) =>
    (encDSWordState (m + 1) t x.1 (multiDSInitSession x.2)).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (k.sender, C))
  have hsum0 : ex s k + ∑ j ∈ Ks.erase k, ex s j ≤
      (∑ j ∈ Ks, ex s j) + mInitPotB m t cS dS K qlen := by
    by_cases hmk : k ∈ Ks
    · exact (Finset.add_sum_erase _ _ hmk).le.trans (Nat.le_add_right _ _)
    · rw [Finset.erase_eq_of_notMem hmk, Nat.add_comm]
      have hnone {V : Type} (l : List (MultiBCSid (m + 1) × V)) (hl : ∀ e ∈ l, e.1 ≠ k) :=
        List.lookup_eq_none_iff.mpr fun e he => bne_iff_ne.mpr (hl e he).symm
      simp only [Ks, List.mem_toFinset, List.mem_append, List.mem_map, not_or, not_exists,
        not_and] at hmk
      refine Nat.add_le_add_left ((Nat.sub_le _ _).trans ?_) _
      simpa only [MultiSyncSigSimState.getSession, multiDSSimGetSession, hnone _ hmk.1,
        hnone _ hmk.2, Option.getD_none, multiDSSimInitSession, DSWordSimState.equivWordState,
        Equiv.coe_fn_symm_mk] using mInit_sessPot_le C k hk hiN hiD
  have hexEq (u : MSimState S (m + 1) κ) : 8 * (encSyncNetState m (u.1.getSession C k)).length +
      4 * (encDSWordState (m + 1) t k.sender ((multiDSSimGetSession C u.2 k).hybrid,
        (multiDSSimGetSession C u.2 k).syncSig)).length ≤ mSessPot t cS dS K k _ _ :=
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.add_pos_right _ (by omega))))
  have ⟨he0, he1⟩ := And.intro (hexEq s) (hexEq s')
  rw [length_mJointPack_eq, length_mJointPack_eq, hkeys]
  change (encMNetTbl m s'.1.sessions).length + _ ≤ (encMNetTbl m s.1.sessions).length + _ + _ at hbA
  simp only [ex, mSessExcess, mSessPot, MultiSyncSigSimState.getSession, multiDSSimGetSession,
    mDSEntryEnc, DSWordSimState.equivWordState, multiDSSimInitSession, Prod.mk.eta,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    K, Ks, Ks', mInitNetB, mInitDSB] at hbD hiD he0 he1 hpot hsum' hsum0 ⊢
  omega

private theorem mSessPot_stepParty_le {m t cS dS K b qlen : ℕ} (k : MultiBCSid (m + 1))
    (hk : (encMultiBCSid (m + 1) k).length ≤ qlen)
    (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (st st' : DSWordState (m + 1))
    (hlen : (encDSWordState (m + 1) t k.sender st').length ≤
      (encDSWordState (m + 1) t k.sender st).length + dsGrowthConst (m + 1) t * (b + 1))
    (hr0 : mR0Len k.sender t st' ≤ max (mR0Len k.sender t st) (4 * b + 4 * (m + 1) + 20)) :
    mSessPot t cS dS K k net st' ≤ mSessPot t cS dS K k net st +
      mSessFactor (m + 1) t ^ syncNetMaxSteps (m + 1) (t + 1) *
        mSessDelta (m + 1) t cS dS K b qlen := by
  refine mSessPot_of_step (t := t) (cS := cS) (dS := dS) (K := K) k (.inl ⟨le_rfl, ?_⟩)
  set rb := 4 * b + 4 * (m + 1) + 20
  have hrp : mR0Pot cS dS K (encMultiBCSid (m + 1) k).length t k.sender net.currentRound st' ≤
      mR0Pot cS dS K (encMultiBCSid (m + 1) k).length t k.sender net.currentRound st +
        rb * mMsgWeight cS dS K qlen rb := by
    dsimp only [mR0Pot]
    split_ifs <;> try exact Nat.zero_le _
    exact (le_max_iff.mp hr0).elim
      (fun h => (Nat.mul_le_mul h (mMsgWeight_mono cS dS K le_rfl h)).trans (Nat.le_add_right _ _))
      (fun h => (Nat.mul_le_mul h (mMsgWeight_mono cS dS K hk h)).trans (Nat.le_add_left _ _))
  dsimp only [mSessBase, mSessDelta, rb] at hrp ⊢
  linarith

/-- Per-activation additive encoded-state growth of `multiDSWordSimOfEUFCMA` under `mJointCodec`. -/
theorem mJoint_preserve {m t cS dS : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (cap msgCap : ℕ → ℕ) (p : PPTParam (m + 1))
    (req : (WordInterface.net (multiDSSigRoutedNetPort (m + 1))).Channel × List Bool)
    (s : MSimState S (m + 1) p.secParam) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (multiDSWordSimOfEUFCMA S (m + 1) t cap msgCap)
      (mIdealIface (m + 1)) (WordInterface.net (multiDSSigRoutedNetPort (m + 1)))
      (mJointCodec S t cS dS cap msgCap) p req
      ((mJointCodec S t cS dS cap msgCap p.secParam p.corrupted).enc s))) :
    res.2.length ≤ ((mJointCodec S t cS dS cap msgCap p.secParam p.corrupted).enc s).length +
      mJointGrowth S m t cS dS p req.2 := by
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  dsimp only [mJointGrowth, WordInterface.net] at hy ⊢
  set q := (multiDSSigRoutedNetPort (m + 1)).queryDecoder.decode req.2
  replace hy := Eq.mp (congrArg (fun u => y ∈ OracleComp.support (ProbOracleComp.lowerWith
    (mIdealIface (m + 1)) p.replyBound (((multiDSWordSimOfEUFCMA S (m + 1) t cap msgCap
      p.secParam p.corrupted).handle q).run u)))
    (WordCodec.decode_enc (mJointCodec S t cS dS cap msgCap p.secParam p.corrupted) s)) hy
  change (mJointPack S t cS dS p.secParam p.corrupted (mPartsOf t y.2)).length ≤
    (mJointPack S t cS dS p.secParam p.corrupted (mPartsOf t s)).length + _
  have hmap {α β} {f : α → β} {c} {z} (h : z ∈ OracleComp.support
      (ProbOracleComp.lowerWith (mIdealIface (m + 1)) p.replyBound (f <$> c))) :=
    OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.lowerWith_map _ _ f c ▸ h)
  have ⟨h1, h2, h3⟩ := mHandle_outer_eq S t p.secParam cap msgCap p.corrupted s
  rcases q with pq | (⟨k, ⟨i⟩⟩ | (pq | nq))
  · exact WordInterface.eq_of_mem_lowerWith_pure (h1 pq ▸ hy) ▸ Nat.le_add_right _ _
  · obtain ⟨u, hu, rfl⟩ := hmap (h2 (k, .stepParty i) ▸ hy)
    dsimp only [multiDSWordSim, StateT.run] at hu
    split_ifs at hu <;>
      try exact WordInterface.eq_of_mem_lowerWith_pure hu ▸ Nat.le_add_right _ _
    obtain ⟨v, hv, rfl⟩ := hmap hu
    obtain ⟨-, hlen, hr0⟩ := mStepParty_support_le t (msgCap p.secParam) p k i
      (multiDSSimGetSession p.corrupted s.2 k) hv
    have hk : (encMultiBCSid (m + 1) k).length ≤
        (encProd (encMultiBCSid (m + 1)) (dsNetPort (m + 1)).query (k, .stepParty i)).length + 2 :=
      by enc_len
    refine mJointPack_single_le t cS dS _ _ p.corrupted s
      (s.1, upsertAssoc k ⟨v.2.hybrid, v.2.syncSig⟩ s.2) k hk rfl (.inl rfl) (.inr ⟨_, rfl⟩) ?_
    simp only [multiDSSimGetSession, lookup_upsertAssoc, ↓reduceIte, Option.getD_some]
    exact mSessPot_stepParty_le (cS := cS) (dS := dS) (K := syncSigKeyBound S p.secParam) k hk
      (s.1.getSession p.corrupted k) _ (v.2.hybrid, v.2.syncSig) hlen hr0
  · exact WordInterface.eq_of_mem_lowerWith_pure (h3 pq ▸ hy) ▸ Nat.le_add_right _ _
  · rw [mHandle_sub_inr_eq] at hy
    split_ifs at hy <;>
      try exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.le_add_right _ _
    obtain ⟨⟨⟨_, sA'⟩, ⟨fl, st'⟩⟩, hx, rfl⟩ := hmap hy
    set kp := multiSyncSigFullNetQEquiv (m + 1) nq
    set qlen := ((multiDSSigRoutedNetPort (m + 1)).query (.inr (.inr (.inr nq)))).length
    obtain ⟨hpost, hfl⟩ := (mSub_fits (taggedWordSig S kp.1) kp.1.sender t p.secParam p.replyBound
      msgCap p.corrupted kp.2 ⟨s.1.keys.keys, s.1.getSession p.corrupted kp.1⟩ _).2 _ hx
    have hnq : 2 * (encMultiBCSid (m + 1) kp.1).length +
        ((syncSigFullNetPort (m + 1)).query kp.2).length + 1 ≤ qlen :=
      (length_multiSyncSigFullNetQEquiv_le nq).trans (Nat.le_add_right _ 3)
    have hpot := mSessPot_sub_le (b := p.replyBound) (qlen := qlen) hsign s.1.keys p.corrupted
      kp.1 kp.2 (by omega) (by omega) _ _ hpost
    refine mJointPack_single_le t cS dS qlen _ p.corrupted s
      ({ s.1 with sessions := upsertAssoc kp.1 sA'.net s.1.sessions },
        applyTouched kp.1 (fl, st') s.2) kp.1 (by omega) rfl (.inr ⟨sA'.net, rfl⟩)
      (by cases fl <;> first | exact .inl rfl | exact .inr ⟨⟨st'.1, st'.2⟩, rfl⟩) ?_
    cases fl <;> simp only [MultiSyncSigSimState.getSession, multiDSSimGetSession, applyTouched,
      Bool.false_eq_true, ↓reduceIte, lookup_upsertAssoc, Option.getD_some] at hpot ⊢
    · exact (hfl rfl) ▸ hpot
    · exact hpot

end

end Cslib.Crypto.Protocols.UC.DolevStrong.MultiWordOfEUFCMA.Internal

end
