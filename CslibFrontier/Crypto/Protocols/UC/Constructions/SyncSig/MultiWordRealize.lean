/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordForgerCertificate
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Realizing `fMultiSyncSigWord` from EUF-CMA signatures over `fMultiSyncNet`

Intermediate step toward `#1212` and `#10521` (falls short of unrestricted `Computational.Realizes`
and `Computational.BoundedEmulation`; see the model boundary below). Proves that the multi-session,
multi-sender, shared-key protocol `multiSyncSigProtocol S n rounds cap msgCap` (running over the
opaque-packet synchronous channel and per-session round-`0` PKI
`fMultiSyncNet n rounds cap (SyncSignedChain n)`) realizes
`DolevStrong.fMultiSyncSigWord n rounds cap msgCap` with the `msgCap`-independent straight-line
lazy-signing simulator `multiSyncSigSim S n rounds cap` from any EUF-CMA `WordSignatureScheme` `S`,
with **no `cap` loss factor** in the concrete reduction.

The latching multi-session forger definitions (`MultiSyncSigForgeState`, `multiSyncSigForgeMachine`,
`multiSyncSigForgerAt`, `multiSyncSigForger`, `multiSyncSigWindowEnv`, `multiSyncSigCutForger`) and
the uniform strict oracle-PPT certificate `isOraclePPT_multiSyncSigCutForger` live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordForgerCertificate.lean` and are
publicly re-exported here (mirroring `ForgerCertificate.lean` and `Realize.lean`).

## Proof outline

1. **Concrete `(n - C.card)`-loss EUF-CMA reduction (`advantage_multiSyncSigProtocol_le_eufCma`,
   `ucAdvantage_multiSyncSigProtocol_le_eufCma`).** Relates `multiSyncSigForgeMachine` under
   `WordSignatureScheme.signingOracle` to `multiSyncSigFrozenStep`, combining
   `eval_exec_multiSyncSigReal_eq_joint`, `eval_exec_multiSyncSigIdeal_eq_joint`, and
   `closeTo_multiSyncSigReal_ideal` with a union bound over `honestSignersList C` (length
   `n - C.card`), key-slot resampling via `ProbComp.eval_bind_pi_update`, and cross-session
   freshness from `tagSyncSigMsg_injective`. No `cap` factor, `[NeZero n]`, `S.EUFCMA`, or
   computability hypothesis on `cap` or `msgCap` appears. (The exact `0`-error endpoints at
   `C = ∅` and `C = Finset.univ` live in
   `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordSim.lean`.)
2. **Dyadic reply-cut comparison and strict-PPT `EmulatesOn`.** Under a signature-length bound
   `sigBound` and `Computational.ProtocolCap`, `RepliesFitOn.map_runWith_window_of_frozen`,
   `closeEval_corruptRouter_multiSyncSigProtocol`, and `sum_fin_dyadic_split` give the exact
   scaling identity `succProbability_eufCmaGame_multiSyncSigCutForger` with factor
   `dyadicSize (n - C.card)`. Combining with `isOraclePPT_multiSyncSigCutForger`,
   `multiSyncSigSim_isPPT`, and `isPPT_compSim_multiSyncSigSim` yields `multiSyncSig_close`,
   `multiSyncSig_witness`, `multiSyncSig_dummy_witness`, and `multiSyncSig_emulatesOn_admissible`.

## Model boundary (`#1212`, `#5293`, `#10521`)

* **Fixed `(n, rounds)` and exponential padding.** `n` and `rounds` are fixed constants (with
  `[NeZero n]` on word-port, PPT, and emulation statements), not functions of `κ`. Inheriting
  `encSyncSigSimPadded` and `encSyncSigForgePadded`, the implicit per-step growth factor is
  exponential in `n * rounds` (constant in `κ`, `replyBound`, and request/state lengths).
* **Session and payload caps.** `cap, msgCap : ℕ → ℕ` are arbitrary in the concrete advantage and
  dyadic-scaling theorems, and need only `ComputableInPolyTime · encUnary encNat` (not
  `PolynomiallyBounded`, so e.g. `2 ^ κ` is allowed) in the asymptotic closeness and emulation
  theorems.
* **Profile restrictions (`#5293`, `#10521`).** `multiSyncSigSource` restricts general adversaries
  to `SteadyAdversaryAdmissible` (not needed for `multiSyncSig_dummy_witness`,
  `multiSyncSig_close`, or the concrete advantage bounds) and restricts testers to
  `Computational.Profile.execCut` on `multiSyncSigProtocol`. `multiSyncSigTarget` is uncapped
  `Computational.Profile.all` without ideal-side `ExecCap`; `Computational.Profile.execCut` target
  hardening and closed strict-PPT execution laws live in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordExecCut.lean`. Auxiliary-input
  samplers are uniform strict PPT rather than non-uniform advice.
* **Local opaque `fMultiSyncNet` setup and word-port UC model.** Results hold in this library's
  static-corruption, pull-based, adversary-scheduled word-port UC model (not interactive Turing
  machine UC [Canetti2020]) over the library-specific `fMultiSyncNet` hybrid, where each session
  `k : MultiBCSid n` has its own round barrier and round-`0` first-write-wins, rogue-key-capable
  public-key directory.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiSyncSigSource`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigTarget`: source and uncapped target
  `Computational.Profile`s for `multiSyncSigProtocol` and `DolevStrong.fMultiSyncSigWord`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_multiSyncSigProtocol_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.ucAdvantage_multiSyncSigProtocol_le_eufCma`: concrete
  `(n - C.card)`-loss EUF-CMA advantage bounds (sampled and pointwise, with no `cap` factor).
* `Cslib.Crypto.Protocols.UC.succProbability_eufCmaGame_multiSyncSigCutForger`: exact dyadic-scaled
  success-probability equality between `multiSyncSigForger` and `multiSyncSigCutForger`.
* `Cslib.Crypto.Protocols.UC.multiSyncSigSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_close`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_witness`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_emulatesOn_admissible`: strict-PPT computational UC
  emulation of `DolevStrong.fMultiSyncSigWord` under `WordSignatureScheme.EUFCMA`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signatures from EUF-CMA (background; original multi-session model here).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4: UC framework and
  polynomial-time context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open Cslib.ForMathlib.List (lookup_upsertAssoc lookup_map_pair map_pair_upsertAssoc)
open DolevStrong
  (MultiSyncSigIn MultiSyncSigBackQ multiSyncSigPartyPort multiSyncSigIdealNetPort
    fMultiSyncSigWord syncSigInFits)
open scoped ENNReal NNReal BigOperators

private abbrev MExecQ (n : ℕ) := (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n
private abbrev SExecQ (n : ℕ) := (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n
private abbrev MForgeEnv (n : ℕ) :=
  Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigRealQ n) (SyncSigRealR n)
private abbrev mExecIface (n : ℕ) [NeZero n] : WordInterface (MultiSyncSigExecSpec n) :=
  WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)


private def multiForgeOut {n : ℕ} (target : Fin n) (latch : Option (MultiSyncSigLatch n)) :
    List Bool × List Bool :=
  match latch with
  | some l =>
    if l.forgery.signer = target then (tagSyncSigMsg l.session l.forgery.msg, l.forgery.sig)
    else ([], [])
  | none => ([], [])

private theorem getSession_updateSession {n : ℕ} (s : MultiSyncSigForgeState n)
    (C : Finset (Fin n)) (k : MultiBCSid n) (fs' : SyncSigForgeState n) :
    (s.updateSession k fs').getSession C = Function.update (s.getSession C) k fs' :=
  funext fun k' => by
    rcases eq_or_ne k' k with rfl | hne <;>
      simp [MultiSyncSigForgeState.getSession, MultiSyncSigForgeState.updateSession,
        lookup_upsertAssoc, *]


/-! ### Relating `multiSyncSigForgeMachine` to `multiSyncSigFrozenStep` and real steps -/

private theorem signStep_eq (S : WordSignatureScheme) (sk : List Bool)
    (req : Unit × List Bool) (qd : List (List Bool)) :
    signStep S sk req qd = (S.sign sk req.2).eval.map fun sig => (sig, req.2 :: qd) := by
  simp [signStep, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn]

private noncomputable abbrev tagSignStep {n : ℕ} (S : WordSignatureScheme) (sk : List Bool)
    (k : MultiBCSid n) (req : Unit × List Bool) : StateT (List (List Bool)) PMF (List Bool) :=
  ProbOracleComp.runWith (signStep S sk)
    (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), tagSyncSigMsg k req.2))

private noncomputable def taggedSessStep {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (sk : List Bool) (k : MultiBCSid n)
    (sq : SExecQ n) (fs : SyncSigForgeState n) (qd : List (List Bool)) :
    PMF ((SyncSigExecSpec n sq × SyncSigForgeState n) × List (List Bool)) :=
  ProbOracleComp.runWith (signStep S sk)
    (ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), tagSyncSigMsg k req.2))
      (((syncSigForgeMachine (taggedWordSig S k) n k.sender rounds C target).handle sq).run fs)) qd

private noncomputable def mForgeStep {n : ℕ} (S : WordSignatureScheme) (rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (sk : List Bool) (q : MExecQ n)
    (t : MultiSyncSigForgeState n × List (List Bool)) :
    PMF (MultiSyncSigExecSpec n q × (MultiSyncSigForgeState n × List (List Bool))) :=
  (ProbOracleComp.runWith (signStep S sk)
    (((multiSyncSigForgeMachine S n rounds cap msgCap C target).handle q).run t.1) t.2).map
    fun x => (x.1.1, (x.1.2, x.2))

private noncomputable def sLocalForgeStep {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) (k : MultiBCSid n)
    (sq : SExecQ n) (fs : SyncSigForgeState n) :
    PMF (SyncSigExecSpec n sq × SyncSigForgeState n) :=
  (syncSigRoutedProtoStep (taggedWordSig S k) k.sender rounds C keys sq fs.net).eval.map fun r =>
    (r.1, ⟨fs.keys, r.2,
      syncSigNextSigned (taggedWordSig S k) k.sender rounds C sq fs.net fs.signed,
      syncSigNextLatch (taggedWordSig S k) k.sender rounds C sq fs.net fs.signed fs.latch⟩)

private noncomputable def mLocalForgeStep {n : ℕ} (S : WordSignatureScheme) (rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) (q : MExecQ n)
    (s : MultiSyncSigForgeState n) : PMF (MultiSyncSigExecSpec n q × MultiSyncSigForgeState n) :=
  if s.latch.isSome then PMF.pure (multiSyncSigExecDefault q, s)
  else match q with
    | .inl (i, (k, x)) =>
      if i ∉ C ∧ k.sid < cap ∧ syncSigInFits msgCap x = true then
        (sLocalForgeStep S rounds C keys k (.inl (i, x)) (s.getSession C k)).map fun r =>
          (r.1.map (filterSyncSigOut msgCap), s.updateSession k r.2)
      else PMF.pure (none, s)
    | .inr (.inl _) => PMF.pure (.inl none, s)
    | .inr (.inr nq) =>
      if multiSyncSigNetQFits C cap nq = true then
        let p := multiSyncSigFullNetQEquiv n nq
        (sLocalForgeStep S rounds C keys p.1 (.inr (.inr p.2)) (s.getSession C p.1)).map fun r =>
          (r.1, s.updateSession p.1 r.2)
      else PMF.pure (.inr (multiSyncSigNetReject nq), s)

private def taggedNewQueries {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ) (C : Finset (Fin n))
    (target : Fin n) (k : MultiBCSid n) (sq : SExecQ n)
    (net : SyncNetState n (SyncSignedChain n)) : List (List Bool) :=
  match sq with
  | .inl (i, .sendRound r chains) =>
    if i ∉ C ∧ r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false ∧
        i = target then
      let prev := if net.currentRound = 0 then ∅ else net.prevInbox i
      ((validSendList (taggedWordSig S k) k.sender i net.currentRound net.pks prev chains).map
        (fun ch => tagSyncSigMsg k ch.msg)).reverse
    else []
  | _ => []

private theorem runWith_tagSign_mapM_query {n : ℕ} (S : WordSignatureScheme) (sk : List Bool)
    (k : MultiBCSid n) :
    ∀ (msgs qd : List (List Bool)),
      ProbOracleComp.runWith (tagSignStep S sk k)
          (msgs.mapM fun m => ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), m)) qd =
        (msgs.mapM ((taggedWordSig S k).sign sk)).eval.map
          fun sigs => (sigs, (msgs.map (tagSyncSigMsg k)).reverse ++ qd)
  | [], _ => by simp [ProbOracleComp.runWith_pure]
  | m :: ms, qd => by
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, tagSignStep, signStep_eq, taggedWordSig,
      ProbComp.eval_bind, ProbComp.eval_pure,
      runWith_tagSign_mapM_query S sk k ms, PMF.bind_map, PMF.map_bind, PMF.pure_map,
      Function.comp_def, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem runWith_tagSign_mapM_sample {n : ℕ} (S : WordSignatureScheme)
    (sk sk' : List Bool) (k : MultiBCSid n) :
    ∀ (msgs qd : List (List Bool)),
      ProbOracleComp.runWith (tagSignStep S sk k)
          (msgs.mapM fun m => (ProbOracleComp.sample ((taggedWordSig S k).sign sk' m) :
            FunctionOracleComp Unit (List Bool))) qd =
        (msgs.mapM ((taggedWordSig S k).sign sk')).eval.map fun sigs => (sigs, qd)
  | [], _ => by simp [ProbOracleComp.runWith_pure]
  | m :: ms, qd => by
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, Function.comp_def, runWith_tagSign_mapM_sample S sk sk' k ms]

private theorem taggedSessStep_eq {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair) (k : MultiBCSid n)
    (sq : SExecQ n) (fs : SyncSigForgeState n) (qd : List (List Bool))
    (hk : fs.keys = Function.update keys target ⟨(keys target).pk, []⟩)
    (hln : fs.latch = none) :
    taggedSessStep S rounds C target (keys target).sk k sq fs qd =
      (sLocalForgeStep S rounds C keys k sq fs).map fun r =>
        (r, taggedNewQueries S rounds C target k sq fs.net ++ qd) := by
  rcases fs with ⟨fks, fnet, fsg, _ | _⟩
  · have hpk : ∀ i, (fks i).pk = (keys i).pk := fun i => by
      dsimp only at hk
      rw [hk]
      by_cases hne : i = target <;> simp [hne]
    dsimp only [taggedSessStep, syncSigForgeMachine, StateT.run, sLocalForgeStep, taggedNewQueries]
    rw [ProbOracleComp.runWith_simulate]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases sq with ⟨i, x⟩ | _ | ⟨⟨i⟩⟩ | subQ
    · by_cases hi : i ∈ C
      · cases x <;> simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep,
          syncSigNextSigned, syncSigNextLatch, hi, ProbOracleComp.runWith_pure]
      · cases x with
        | readInbox =>
          simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigNextSigned,
            syncSigNextLatch, hi, ProbOracleComp.runWith_pure]
        | sendRound r chains =>
          by_cases hc : r = fnet.currentRound ∧ fnet.currentRound < rounds ∧ fnet.ready i = false
          · simp only [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep,
              syncSigNextSigned, syncSigNextLatch, hi, not_false_eq_true, hc, and_self, true_and,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte, signRoundBatch, signRoundBatchM,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              hpk i]
            by_cases ht : i = target
            · subst ht
              simp only [↓reduceIte, runWith_tagSign_mapM_query, ProbComp.eval_map, PMF.bind_map,
                PMF.map_comp, Function.comp_def, List.map_map]
              exact PMF.bind_pure_comp _ _
            · have hsk : (fks i).sk = (keys i).sk := by
                dsimp only at hk
                rw [hk, Function.update_of_ne ht]
              simp only [ht, ↓reduceIte, runWith_tagSign_mapM_sample, hsk, ProbComp.eval_map,
                PMF.bind_map, PMF.map_comp, Function.comp_def, List.nil_append]
              exact PMF.bind_pure_comp _ _
          · have hc' : ¬(r = fnet.currentRound ∧ fnet.currentRound < rounds ∧
                fnet.ready i = false ∧ i = target) := fun ⟨h1, h2, h3, _⟩ => hc ⟨h1, h2, h3⟩
            simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigNextSigned,
              syncSigNextLatch, hi, hc, hc', ProbOracleComp.runWith_pure]
    · simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigNextSigned, syncSigNextLatch,
        ProbOracleComp.runWith_pure]
    · by_cases hi : i ∈ C <;> simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep,
        syncSigNextSigned, syncSigNextLatch, hi, hpk i, ProbOracleComp.runWith_pure]
    · rcases subQ with _ | (_ | _ | _ | _) <;>
        simp [syncSigForgeLive, syncSigRoutedProtoStep, syncSigProtocolStep, syncSigNextSigned,
          syncSigNextLatch, ProbOracleComp.runWith_pure]
  · cases hln

private structure MForgeInv {n : ℕ} (S : WordSignatureScheme) (C : Finset (Fin n))
    (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    (t : MultiSyncSigForgeState n × List (List Bool)) : Prop where
  keysEq : t.1.keys = Function.update keys target ⟨(keys target).pk, []⟩
  sessKeys : ∀ k, (t.1.getSession C k).keys = Function.update keys target ⟨(keys target).pk, []⟩
  noSessLatch : t.1.latch = none → ∀ k, (t.1.getSession C k).latch = none
  honestPk : ∀ k i, i ∉ C →
    (t.1.getSession C k).net.pks i = none ∨ (t.1.getSession C k).net.pks i = some (keys i).pk
  queriedSub : ∀ k m, tagSyncSigMsg k m ∈ t.2 → m ∈ (t.1.getSession C k).signed target
  latchOk : ∀ l, t.1.latch = some l →
    l.forgery.signer ∉ C ∧
      l.forgery.msg ∉ (t.1.getSession C l.session).signed l.forgery.signer ∧
      S.verify (keys l.forgery.signer).pk (tagSyncSigMsg l.session l.forgery.msg)
        l.forgery.sig = true

private theorem mForgeInv_init {n : ℕ} (S : WordSignatureScheme) (C : Finset (Fin n))
    (target : Fin n) (keys : Fin n → SyncSigKeyPair) :
    MForgeInv S C target keys
      ({ keys := Function.update keys target ⟨(keys target).pk, []⟩ }, []) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => Or.inl rfl,
    (fun _ _ h => by cases h), (fun _ h => by cases h)⟩

private theorem mForgeStep_map_fst {n : ℕ} (S : WordSignatureScheme) (rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair) (q : MExecQ n)
    (t : MultiSyncSigForgeState n × List (List Bool)) (h : MForgeInv S C target keys t) :
    (mForgeStep S rounds cap msgCap C target (keys target).sk q t).map (Prod.map id Prod.fst) =
      mLocalForgeStep S rounds cap msgCap C keys q t.1 := by
  rcases t with ⟨s, qd⟩
  dsimp only [mForgeStep, multiSyncSigForgeMachine, StateT.run, mLocalForgeStep]
  cases hln : s.latch with
  | some _ => simp [ProbOracleComp.runWith_pure]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases q with ⟨i, k, x⟩ | _ | nq <;> dsimp only
    · by_cases hg : i ∉ C ∧ k.sid < cap ∧ syncSigInFits msgCap x = true
      · rw [ite_eq_left hg, ite_eq_left hg, ProbOracleComp.runWith_map]
        have he := congrArg (PMF.map fun y =>
          (y.1.1.map (filterSyncSigOut msgCap), s.updateSession k y.1.2))
          (taggedSessStep_eq S rounds C target keys k (.inl (i, x)) (s.getSession C k) qd
            (h.sessKeys k) (h.noSessLatch hln k))
        simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq] at he ⊢
        exact he
      · simp [hg, ProbOracleComp.runWith_pure]
    · simp [ProbOracleComp.runWith_pure]
    · by_cases hg : multiSyncSigNetQFits C cap nq = true
      · let p := multiSyncSigFullNetQEquiv n nq
        rw [ite_eq_left hg, ite_eq_left hg, ProbOracleComp.runWith_map]
        have he := congrArg (PMF.map fun y => (y.1.1, s.updateSession p.1 y.1.2))
          (taggedSessStep_eq S rounds C target keys p.1 (.inr (.inr p.2))
            (s.getSession C p.1) qd (h.sessKeys p.1) (h.noSessLatch hln p.1))
        simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq] at he ⊢
        exact he
      · simp [hg, ProbOracleComp.runWith_pure]

private theorem routedProtoStep_honestPk {n : ℕ} {S : WordSignatureScheme} {sd : Fin n}
    {rounds : ℕ} {C : Finset (Fin n)} {keys : Fin n → SyncSigKeyPair} {sq : SExecQ n}
    {net net' : SyncNetState n (SyncSignedChain n)} {r : SyncSigExecSpec n sq}
    (hpk : ∀ j, j ∉ C → net.pks j = none ∨ net.pks j = some (keys j).pk)
    (hm : (r, net') ∈ (syncSigRoutedProtoStep S sd rounds C keys sq net).eval.support) :
    ∀ j, j ∉ C → net'.pks j = none ∨ net'.pks j = some (keys j).pk := by
  rcases sq with ⟨i, _ | ⟨rd, _⟩⟩ | _ | ⟨⟨i⟩⟩ | subQ <;>
    simp only [syncSigRoutedProtoStep, syncSigProtocolStep] at hm <;>
    (try split_ifs at hm) <;>
    simp only [map_pure, Functor.map_map, ProbComp.eval_pure, ProbComp.eval_map,
      PMF.mem_support_pure_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
  all_goals try exact hm.2 ▸ hpk
  all_goals try (
    obtain ⟨_, -, -, rfl⟩ := hm
    intro j hj
    dsimp only [SyncNetState.onInput]
    split_ifs <;> exact syncNet_registerKey_honestPk hpk i _ (fun _ => rfl) j hj)
  · exact hm.2 ▸ syncNet_registerKey_honestPk hpk i _ (fun _ => rfl)
  · rw [hm.2]
    intro j hj
    rcases subQ with ⟨i, pk | _ | ⟨_, _⟩⟩ | _
    · rw [routedPure_inl]
      by_cases hi : i ∈ C
      · simpa [hi, SyncNetState.onInput] using
          syncNet_registerKey_honestPk hpk i pk (absurd hi) j hj
      · simpa [hi] using hpk j hj
    · rw [routedPure_inl]
      by_cases hi : i ∈ C <;> simpa [hi, SyncNetState.onInput] using hpk j hj
    · rw [routedPure_inl]
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, SyncNetState.onInput]
      all_goals (try split_ifs) <;> exact hpk j hj
    · rw [routedPure_inr, SyncNetState.onBackdoor_pks]
      exact hpk j hj
private theorem taggedSessStep_inv {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair)
    {s : MultiSyncSigForgeState n} {qd qd' : List (List Bool)}
    (h : MForgeInv S C target keys (s, qd)) (hln : s.latch = none)
    (k : MultiBCSid n) (sq : SExecQ n) {r : SyncSigExecSpec n sq} {fs' : SyncSigForgeState n}
    (hm : ((r, fs'), qd') ∈ (taggedSessStep S rounds C target (keys target).sk k sq
      (s.getSession C k) qd).support) :
    MForgeInv S C target keys (s.updateSession k fs', qd') := by
  have hfsl := h.noSessLatch hln k
  rw [taggedSessStep_eq S rounds C target keys k sq _ qd (h.sessKeys k) hfsl] at hm
  simp only [sLocalForgeStep, PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff,
    Prod.mk.injEq] at hm
  obtain ⟨⟨r₀, net'⟩, hr₀, ⟨-, rfl⟩, rfl⟩ := hm
  have hpk' := routedProtoStep_honestPk (h.honestPk k) hr₀
  refine ⟨h.keysEq, fun k' => ?_, fun hl' k' => ?_, fun k' j hj => ?_,
    fun k' m hmem => ?_, fun l hl => ?_⟩
  · rw [getSession_updateSession]
    rcases eq_or_ne k' k with rfl | hne <;> simp [*, h.sessKeys]
  · rw [getSession_updateSession]
    rcases eq_or_ne k' k with rfl | hne
    · simpa [MultiSyncSigForgeState.updateSession, hln, Option.orElse] using hl'
    · simpa [hne] using h.noSessLatch hln k'
  · rw [getSession_updateSession]
    rcases eq_or_ne k' k with rfl | hne <;> simp [*, h.honestPk]
  · rw [getSession_updateSession]
    rcases List.mem_append.mp hmem with hnew | hold
    · rcases sq with ⟨i, _ | ⟨rd, chains⟩⟩ | _ <;> dsimp only [taggedNewQueries] at hnew
      all_goals try cases hnew
      by_cases hc : i ∉ C ∧ rd = (s.getSession C k).net.currentRound ∧
          (s.getSession C k).net.currentRound < rounds ∧
          (s.getSession C k).net.ready i = false ∧ i = target
      · rw [ite_eq_left hc] at hnew
        obtain ⟨h1, h2, h3, h4, rfl⟩ := hc
        obtain ⟨ch, hch, heq⟩ := List.mem_map.mp (List.mem_reverse.mp hnew)
        obtain ⟨rfl, rfl⟩ := tagSyncSigMsg_injective heq
        simp only [Function.update_self, syncSigNextSigned, h1, h2, h3, h4, and_self,
          not_false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨ch, (mem_sortedFinsetList _ _ _).mp hch, rfl⟩
      · simp [hc] at hnew
    · rcases eq_or_ne k' k with rfl | hne
      · have h0 := h.queriedSub k' m hold
        simp only [Function.update_self]
        rcases sq with ⟨i, _ | _⟩ | _ <;> dsimp only [syncSigNextSigned]
        all_goals try exact h0
        split_ifs
        all_goals first | exact h0 | (rcases eq_or_ne target i with rfl | hti <;> simp [*])
      · simpa [hne] using h.queriedSub k' m hold
  · simp only [MultiSyncSigForgeState.updateSession, hln, Option.orElse,
      Option.map_eq_some_iff] at hl
    obtain ⟨fg, hfg, rfl⟩ := hl
    simp only [getSession_updateSession, Function.update_self]
    simp only [syncSigNextLatch, hfsl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfg
    rcases sq with _ | _ | _ | _ | (_ | _ | _ | _) <;> dsimp only at hfg
    all_goals try cases hfg
    split_ifs at hfg
    obtain ⟨hnotC, hns, ⟨pk, hpkf, hv⟩, -⟩ := findSyncSigForgery_eq_some hfg
    rcases h.honestPk k fg.signer hnotC with h0 | h1
    · exact absurd (h0.symm.trans hpkf) (by simp)
    · exact ⟨hnotC, hns, Option.some.inj (hpkf.symm.trans h1) ▸ hv⟩

private theorem mForgeStep_preserves_inv {n : ℕ} (S : WordSignatureScheme) (rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (keys : Fin n → SyncSigKeyPair) (q : MExecQ n)
    (t : MultiSyncSigForgeState n × List (List Bool)) (h : MForgeInv S C target keys t)
    (a : MultiSyncSigExecSpec n q) (t' : MultiSyncSigForgeState n × List (List Bool))
    (hm : (a, t') ∈ (mForgeStep S rounds cap msgCap C target (keys target).sk q t).support) :
    MForgeInv S C target keys t' := by
  rcases t with ⟨s, qd⟩
  dsimp only [mForgeStep, multiSyncSigForgeMachine, StateT.run] at hm
  cases hln : s.latch with
  | some _ =>
    simp only [hln, Option.isSome_some, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ h
  | none =>
    simp only [hln, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm
    rcases q with ⟨i, k, x⟩ | _ | nq <;> dsimp only at hm <;> try split_ifs at hm
    all_goals try (
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hm
      exact hm.2 ▸ h)
    all_goals
      rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨⟨_, _⟩, _⟩, hr, he⟩ := hm
      exact (Prod.mk.inj he).2 ▸ taggedSessStep_inv S rounds C target keys h hln _ _ hr

private abbrev MForgeView (n : ℕ) :=
  (MultiBCSid n → SyncSigForgeState n) × Option (MultiSyncSigLatch n)

private noncomputable def mForgeViewStep {n : ℕ} (S : WordSignatureScheme) (rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) (q : MExecQ n) (v : MForgeView n) :
    PMF (MultiSyncSigExecSpec n q × MForgeView n) :=
  let upd (k : MultiBCSid n) (fs' : SyncSigForgeState n) : MForgeView n :=
    (Function.update v.1 k fs', v.2.orElse fun _ => fs'.latch.map fun fg => ⟨k, fg⟩)
  if v.2.isSome then PMF.pure (multiSyncSigExecDefault q, v)
  else match q with
    | .inl (i, (k, x)) =>
      if i ∉ C ∧ k.sid < cap ∧ syncSigInFits msgCap x = true then
        (sLocalForgeStep S rounds C keys k (.inl (i, x)) (v.1 k)).map fun r =>
          (r.1.map (filterSyncSigOut msgCap), upd k r.2)
      else PMF.pure (none, v)
    | .inr (.inl _) => PMF.pure (.inl none, v)
    | .inr (.inr nq) =>
      if multiSyncSigNetQFits C cap nq = true then
        let p := multiSyncSigFullNetQEquiv n nq
        (sLocalForgeStep S rounds C keys p.1 (.inr (.inr p.2)) (v.1 p.1)).map fun r =>
          (r.1, upd p.1 r.2)
      else PMF.pure (.inr (multiSyncSigNetReject nq), v)

private theorem map_runWith_mForgeStep_eq_frozen {n : ℕ} (S : WordSignatureScheme)
    (rounds cap msgCap : ℕ) (C : Finset (Fin n)) (target : Fin n)
    (keys : Fin n → SyncSigKeyPair) (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) :
    let keys₀ := Function.update keys target ⟨(keys target).pk, []⟩
    (ProbOracleComp.runWith (mForgeStep S rounds cap msgCap C target (keys target).sk) P
        ({ keys := keys₀ }, [])).map (fun x => x.2.1.latch) =
      (ProbOracleComp.runWith (multiSyncSigFrozenStep S rounds cap msgCap C keys) P
        (multiSyncSigJointInit C)).map (fun x => x.2.latch) := by
  intro keys₀
  let repF (t : MultiSyncSigForgeState n × List (List Bool)) : MForgeView n :=
    (t.1.getSession C, t.1.latch)
  let repJ (s : MultiSyncSigJointState n) : MForgeView n :=
    (fun k => ⟨keys₀, (s.sessions k).net, (s.sessions k).signed, (s.sessions k).latch⟩, s.latch)
  have h1 := ProbOracleComp.runWith_map_state_of_invariant
    (mForgeStep S rounds cap msgCap C target (keys target).sk)
    (mForgeViewStep S rounds cap msgCap C keys) repF
    (MForgeInv S C target keys) (mForgeStep_preserves_inv S rounds cap msgCap C target keys)
    (fun q t ht => by
      have hm := congrArg (PMF.map fun x : MultiSyncSigExecSpec n q × MultiSyncSigForgeState n =>
        (x.1, (x.2.getSession C, x.2.latch)))
        (mForgeStep_map_fst S rounds cap msgCap C target keys q t ht)
      simp only [PMF.map_comp, Function.comp_def] at hm
      refine hm.trans ?_
      dsimp only [mLocalForgeStep, mForgeViewStep, repF]
      split_ifs
      · simp
      · rcases q with ⟨_, _, _⟩ | _ | _ <;> dsimp only <;> try split_ifs
        all_goals
          simp only [PMF.map_comp, PMF.pure_map, Function.comp_def, getSession_updateSession]
        all_goals rfl)
    P ({ keys := keys₀ }, []) (mForgeInv_init S C target keys)
  have h2 := ProbOracleComp.runWith_map_state
    (multiSyncSigFrozenStep S rounds cap msgCap C keys)
    (mForgeViewStep S rounds cap msgCap C keys) repJ
    (fun q s => by
      have hu : ∀ (k : MultiBCSid n) (js : SyncSigJointState n),
          (fun k' => (⟨keys₀, (Function.update s.sessions k js k').net,
            (Function.update s.sessions k js k').signed,
            (Function.update s.sessions k js k').latch⟩ : SyncSigForgeState n)) =
          Function.update (repJ s).1 k ⟨keys₀, js.net, js.signed, js.latch⟩ := fun k js =>
        funext fun k' => by rcases eq_or_ne k' k with rfl | hne <;> simp [repJ, *]
      dsimp only [multiSyncSigFrozenStep, multiSyncSigRealStep, multiSyncSigLiftJointStep,
        mForgeViewStep, repJ, sLocalForgeStep, syncSigRealStep]
      split_ifs
      · simp
      · rcases q with ⟨_, _, _⟩ | _ | _ <;> dsimp only <;> try split_ifs
        all_goals
          simp only [PMF.map_comp, PMF.pure_map, Function.comp_def,
            MultiSyncSigJointState.updateSession, hu]
        all_goals rfl)
    P (multiSyncSigJointInit C)
  have ha := congrArg (PMF.map fun x : Bool × MForgeView n => x.2.2) h1
  have hb := congrArg (PMF.map fun x : Bool × MForgeView n => x.2.2) h2
  simp only [PMF.map_comp, Function.comp_def, repF, repJ] at ha hb
  exact ha.trans hb.symm

/-! ### Concrete `(n - C.card)`-loss EUF-CMA advantage bounds -/

private noncomputable abbrev mForgeWin {n : ℕ} (S : WordSignatureScheme) (rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) (target : Fin n) : PMF Bool :=
  (ProbOracleComp.runWith (mForgeStep S rounds cap msgCap C target (keys target).sk) P
    ({ keys := Function.update keys target ⟨(keys target).pk, []⟩ }, [])).map fun x =>
    let o := multiForgeOut target x.2.1.latch
    !x.2.2.contains o.1 && S.verify (keys target).pk o.1 o.2

private theorem runWith_mForgeMachine_eq {n : ℕ} (S : WordSignatureScheme) (rounds cap msgCap : ℕ)
    (C : Finset (Fin n)) (target : Fin n) (sk : List Bool)
    (s0 : MultiSyncSigForgeState n) (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) :
    (ProbOracleComp.runWith (signStep S sk)
      ((multiSyncSigForgeMachine S n rounds cap msgCap C target).runFrom P s0) []).bind
        (fun x => PMF.pure (multiForgeOut target x.1.2.latch, x.2)) =
      (ProbOracleComp.runWith (mForgeStep S rounds cap msgCap C target sk) P (s0, [])).map
        fun x => (multiForgeOut target x.2.1.latch, x.2.2) := by
  dsimp only [Machine.runFrom, Machine.handler]
  refine (congrArg (fun μ => PMF.bind μ _) (ProbOracleComp.runWith_run_interpret
    (multiSyncSigForgeMachine S n rounds cap msgCap C target).handle (signStep S sk) P _ [])).trans
    ?_
  rw [PMF.bind_map]
  exact PMF.bind_pure_comp _ _

private theorem sum_eufCmaGame_forgerAt_eq {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (Z : MForgeEnv n)
    (draw : Computational.Sampler) :
    ∑ idx : Fin (honestSignersList C).length,
        (S.eufCmaGame (multiSyncSigForgerAt S n rounds cap msgCap C Z draw
          ((honestSignersList C)[idx.val])) κ).eval true =
      ((n - C.card : ℕ) : ℝ≥0∞) *
        (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C Z draw) κ).eval true := by
  rw [← length_honestSignersList C]
  suffices ∀ hs : List (Fin n), honestSignersList C = hs →
      ∑ idx : Fin hs.length, (S.eufCmaGame (multiSyncSigForgerAt S n rounds cap msgCap C Z draw
        hs[idx.val]) κ).eval true =
      (hs.length : ℝ≥0∞) *
        (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C Z draw) κ).eval true from
    this _ rfl
  rintro (_ | ⟨d, tl⟩) hhs
  · simp
  · have hgame : (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C Z draw) κ).eval =
        (PMF.uniformOfFintype (Fin (tl.length + 1))).bind fun idx =>
          (S.eufCmaGame (multiSyncSigForgerAt S n rounds cap msgCap C Z draw
            ((d :: tl).getD idx.val d)) κ).eval := by
      simp only [eval_eufCmaGame_eq, multiSyncSigForger, hhs, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact PMF.bind_comm _ _ _
    rw [hgame, PMF.bind_apply, tsum_fintype]
    simp only [List.length_cons, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum,
      ← mul_assoc]
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast Nat.succ_ne_zero tl.length)
      (ENNReal.natCast_ne_top _), one_mul]
    exact Finset.sum_congr rfl fun idx _ => by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show idx.val < (d :: tl).length from idx.isLt)]

private theorem eval_eufCmaGame_forgerAt {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (Z : MForgeEnv n)
    (draw : Computational.Sampler) {target : Fin n} (ht : target ∉ C) :
    (S.eufCmaGame (multiSyncSigForgerAt S n rounds cap msgCap C Z draw target) κ).eval =
      (draw κ).eval.bind fun z => (sampleHonestKeys S n κ C).eval.bind fun keys =>
        mForgeWin S rounds (cap κ) (msgCap κ) C keys (Z κ z) target := by
  rw [eval_eufCmaGame_eq]
  have hres : (S.keyGen κ).eval.bind (fun kp => (sampleHonestKeys S n κ C).eval.map fun keys =>
      Function.update keys target ⟨kp.1, kp.2⟩) = (sampleHonestKeys S n κ C).eval := by
    simpa only [sampleHonestKeys, ht, ↓reduceIte, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def] using ProbComp.eval_bind_pi_update
      (fun i : Fin n => if i ∈ C then pure ⟨[], []⟩
        else (fun p => (⟨p.1, p.2⟩ : SyncSigKeyPair)) <$> S.keyGen κ) target
  have hL : ∀ kp : List Bool × List Bool,
      (ProbOracleComp.runWith (signStep S kp.2)
        (multiSyncSigForgerAt S n rounds cap msgCap C Z draw target κ kp.1) []).map
        (fun ⟨⟨msg, sig⟩, queried⟩ => !queried.contains msg && S.verify kp.1 msg sig) =
      (draw κ).eval.bind fun z => (sampleHonestKeys S n κ C).eval.bind fun keys =>
        mForgeWin S rounds (cap κ) (msgCap κ) C (Function.update keys target ⟨kp.1, kp.2⟩)
          (Z κ z) target := fun kp => by
    simp only [multiSyncSigForgerAt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind _) (funext fun keys => ?_))
    have hr := congrArg (PMF.map fun ⟨⟨msg, sig⟩, queried⟩ =>
        !queried.contains msg && S.verify kp.1 msg sig)
      (runWith_mForgeMachine_eq S rounds (cap κ) (msgCap κ) C target kp.2
        { keys := Function.update keys target ⟨kp.1, []⟩ } (Z κ z))
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, mForgeWin,
      Function.update_self, Function.update_idem] at hr ⊢
    exact (congrArg (PMF.bind _) (funext fun a => by
      cases a.1.2.latch <;> rfl)).trans hr
  simp_rw [hL]
  pmf_swap with z
  simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using
    congrArg (fun μ => μ.bind (mForgeWin S rounds (cap κ) (msgCap κ) C · (Z κ z) target)) hres

private theorem frozen_bad_le_sum_forgerAt {n : ℕ} (S : WordSignatureScheme)
    (rounds cap msgCap : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) :
    (ProbOracleComp.runWith (multiSyncSigFrozenStep S rounds cap msgCap C keys) P
        (multiSyncSigJointInit C)).toOuterMeasure {x | x.2.latch.isSome = true} ≤
      ∑ idx : Fin (honestSignersList C).length,
        mForgeWin S rounds cap msgCap C keys P ((honestSignersList C)[idx.val]) true := by
  set hs := honestSignersList C
  set μF := ProbOracleComp.runWith (multiSyncSigFrozenStep S rounds cap msgCap C keys) P
    (multiSyncSigJointInit C)
  have hinv := fun (tg : Fin n) => ProbOracleComp.runWith_invariant
    (mForgeStep S rounds cap msgCap C tg (keys tg).sk) (MForgeInv S C tg keys)
    (mForgeStep_preserves_inv S rounds cap msgCap C tg keys) P _ (mForgeInv_init S C tg keys)
  have hsub : μF.toOuterMeasure {x | x.2.latch.isSome = true} ≤
      ∑ idx : Fin hs.length, μF.toOuterMeasure
        {x | x.2.latch.map (fun l => l.forgery.signer) = some hs[idx.val]} := by
    refine (PMF.toOuterMeasure_mono μF (t := ⋃ idx : Fin hs.length,
      {x | x.2.latch.map (fun l => l.forgery.signer) = some hs[idx.val]}) ?_).trans
      ((MeasureTheory.measure_iUnion_le _).trans_eq (tsum_fintype _))
    rintro x ⟨hl, hx⟩
    obtain ⟨l, hxl⟩ := Option.isSome_iff_exists.mp hl
    have hmemL : some l ∈ (μF.map fun y => y.2.latch).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, hxl⟩
    rw [← map_runWith_mForgeStep_eq_frozen S rounds cap msgCap C l.forgery.signer keys P] at hmemL
    obtain ⟨⟨a, t⟩, hsupp, hfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmemL
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem
      (mem_honestSignersList.mpr ((hinv l.forgery.signer a t hsupp).latchOk l hfl).1)
    exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, by simp [hxl, hs, hget]⟩
  refine hsub.trans (Finset.sum_le_sum fun idx _ => ?_)
  set target := hs[idx.val]
  have heq := congrArg (fun μ => μ.toOuterMeasure
    {l : Option (MultiSyncSigLatch n) | l.map (fun y => y.forgery.signer) = some target})
    (map_runWith_mForgeStep_eq_frozen S rounds cap msgCap C target keys P)
  simp only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq] at heq
  dsimp only [μF]
  rw [← heq]
  refine (PMF.toOuterMeasure_mono _ ?_).trans_eq
    ((PMF.toOuterMeasure_map_apply _ _ _).symm.trans (PMF.toOuterMeasure_apply_singleton _ _))
  rintro ⟨a, sF, qd⟩ ⟨hmap, hsupp⟩
  have hfi := hinv target a (sF, qd) hsupp
  cases hl : sF.latch with
  | none => simp [hl] at hmap
  | some l =>
    have hsg : l.forgery.signer = target := by simpa [hl] using hmap
    obtain ⟨-, hns, hv⟩ := hfi.latchOk l hl
    simp only [Set.mem_preimage, Set.mem_singleton_iff, multiForgeOut, hl, ← hsg, ↓reduceIte, hv,
      Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
      decide_eq_false_iff_not]
    exact fun hq => hns (hsg ▸ hfi.queriedSub l.session l.forgery.msg hq)

/-- Concrete `(n - C.card)`-loss multi-session, multi-user EUF-CMA advantage bound for
`multiSyncSigProtocol` against `DolevStrong.fMultiSyncSigWord` on sampled auxiliary inputs (with
**no `cap` loss factor**, for arbitrary `n`, `rounds`, `cap`, `msgCap`, static corruption set `C`,
adversary `A`, environment `Z`, sampler `draw`, and security parameter `κ`; no `S.EUFCMA`, `IsPPT`,
or computability of `cap`/`msgCap` assumed). -/
theorem advantage_multiSyncSigProtocol_le_eufCma {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (multiSyncSigProtocol S n rounds cap msgCap) A C Z) draw κ)
        (Computational.sampled (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
          (compSim (multiSyncSigSim S n rounds cap) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame
          (multiSyncSigForger S n rounds cap msgCap C (absorbAdversary C A Z) draw) κ).eval := by
  let Z' := absorbAdversary C A Z
  let hs := honestSignersList C
  let err (z : List Bool) (keys : Fin n → SyncSigKeyPair) : ℝ≥0∞ :=
    ∑ idx : Fin hs.length,
      mForgeWin S rounds (cap κ) (msgCap κ) C keys (Z' κ z) hs[idx.val] true
  have herr : ∑' z, (draw κ).eval z * ∑' keys, (sampleHonestKeys S n κ C).eval keys * err z keys =
      ((n - C.card : ℕ) : ℝ≥0∞) *
        (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C Z' draw) κ).eval true := by
    rw [← sum_eufCmaGame_forgerAt_eq S rounds cap msgCap κ C Z' draw]
    simp_rw [err, Finset.mul_sum, show ∀ g : Fin hs.length → ℝ≥0∞, ∑ i, g i = ∑' i, g i from
      fun g => (tsum_fintype g).symm, ← ENNReal.tsum_mul_left]
    refine (tsum_congr fun _ => tsum_comm).trans (tsum_comm.trans
      ((tsum_congr fun idx => ?_).trans (tsum_fintype _)))
    rw [eval_eufCmaGame_forgerAt S rounds cap msgCap κ C Z' draw
      (mem_honestSignersList.mp (List.getElem_mem idx.isLt))]
    simp only [PMF.bind_apply, ENNReal.tsum_mul_left, hs]
  have hlift : ∀ (f g : List Bool → (Fin n → SyncSigKeyPair) → ℝ≥0∞),
      (∀ z k, k ∈ (sampleHonestKeys S n κ C).eval.support → f z k ≤ g z k + err z k) →
      ∑' z, (draw κ).eval z * ∑' k, (sampleHonestKeys S n κ C).eval k * f z k ≤
        (∑' z, (draw κ).eval z * ∑' k, (sampleHonestKeys S n κ C).eval k * g z k) +
          ∑' z, (draw κ).eval z * ∑' k, (sampleHonestKeys S n κ C).eval k * err z k :=
    fun f g hfg => by
      rw [← tsum_add]
      refine tsum_le_tsum fun z => ?_
      rw [← mul_add, ← tsum_add]
      refine mul_le_mul_right (tsum_le_tsum fun k => ?_) _
      by_cases hk : k ∈ (sampleHonestKeys S n κ C).eval.support
      · exact (mul_le_mul_right (hfg z k hk) _).trans_eq (mul_add _ _ _)
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hk]
  have hcl := fun z k (hk : k ∈ (sampleHonestKeys S n κ C).eval.support) =>
    (closeTo_multiSyncSigReal_ideal (rounds := rounds) (cap := cap κ) (msgCap := msgCap κ)
      (syncSigKeysOk_of_mem_support hk) (Z' κ z)).mono
      (frozen_bad_le_sum_forgerAt S rounds (cap κ) (msgCap κ) C k (Z' κ z))
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_succProbability,
    ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  have hR := fun z => (congrArg ProbComp.eval
    (exec_eq_exec_dummy (multiSyncSigProtocol S n rounds cap msgCap) A C Z κ z)).trans
    (eval_exec_multiSyncSigReal_eq_joint S rounds cap msgCap κ C Z' z)
  have hI := fun z => (congrArg ProbComp.eval
    (exec_compSim (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (multiSyncSigSim S n rounds cap) A C Z κ z)).trans
    (eval_exec_multiSyncSigIdeal_eq_joint S rounds cap msgCap κ C Z' z)
  refine Game.advantage_le_of_apply_le
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) ?_ ?_ <;>
    simp only [Computational.sampled, hR, hI, PMF.bind_apply]
  · exact (hlift _ _ fun z k hk => by
      simpa only [PMF.toOuterMeasure_apply_singleton] using hcl z k hk {true}).trans_eq
      (congrArg _ herr)
  · exact (hlift _ _ fun z k hk => by
      simpa only [PMF.toOuterMeasure_apply_singleton] using (hcl z k hk).symm {true}).trans_eq
      (congrArg _ herr)

/-- Pointwise `UC.advantage` specialization of `advantage_multiSyncSigProtocol_le_eufCma` at a fixed
auxiliary word `z : List Bool` (with no `cap` loss factor). -/
theorem ucAdvantage_multiSyncSigProtocol_le_eufCma {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (multiSyncSigProtocol S n rounds cap msgCap)
        (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        A (compSim (multiSyncSigSim S n rounds cap) A) C Z κ z ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C
          (absorbAdversary C A Z) (fun _ => pure z)) κ).eval := by
  simpa only [advantage, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using
    advantage_multiSyncSigProtocol_le_eufCma S rounds cap msgCap A C Z (fun _ => pure z) κ

/-! ### Exact dyadic-scaled comparison with `multiSyncSigCutForger` -/

private def toProtoNet {n : ℕ} (c : ℕ) (C : Finset (Fin n)) (s : MultiSyncSigForgeState n) :
    MultiSyncNetState n (SyncSignedChain n) :=
  { cap := c, corrupt := C, sessions := s.sessions.map fun e => (e.1, e.2.net) }

private theorem mForgeStep_sim_real {n κ : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (target : Fin n) (bk : SyncSigBoundedKeys S n κ)
    (q : MExecQ n) {t t' : MultiSyncSigForgeState n × List (List Bool)}
    {r : MultiSyncSigExecSpec n q} (hinv : MForgeInv S C target bk.keys t)
    (hl : t.1.latch = none)
    (hm : (r, t') ∈ (mForgeStep S rounds (cap κ) (msgCap κ) C target (bk.keys target).sk
      q t).support) :
    (r, (bk, toProtoNet (cap κ) C t'.1)) ∈ (Machine.closeEval
      (((corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap κ C)).handle q).run
        (bk, toProtoNet (cap κ) C t.1))).support := by
  refine Eq.mpr (congrArg (fun μ : PMF (MultiSyncSigExecSpec n q × MultiSyncSigProtoState S n κ) =>
    (r, (bk, toProtoNet (cap κ) C t'.1)) ∈ μ.support)
    (closeEval_corruptRouter_multiSyncSigProtocol S rounds cap msgCap C q _)) ?_
  have hm' : (r, t'.1) ∈ (mLocalForgeStep S rounds (cap κ) (msgCap κ) C bk.keys q t.1).support :=
    mForgeStep_map_fst S rounds (cap κ) (msgCap κ) C target bk.keys q t hinv ▸
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, t'), hm, rfl⟩
  have hget : ∀ k, (toProtoNet (cap κ) C t.1).getSession k = (t.1.getSession C k).net := fun k => by
    simp only [toProtoNet, MultiSyncNetState.getSession, MultiSyncSigForgeState.getSession,
      lookup_map_pair (fun _ (fs : SyncSigForgeState n) => fs.net)]
    cases t.1.sessions.lookup k <;> rfl
  simp only [mLocalForgeStep, hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm'
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, toProtoNet (cap κ) C t'.1), ?_, rfl⟩
  rcases q with ⟨_, _, _⟩ | _ | _ <;> dsimp only [multiSyncSigRoutedProtoStep] at hm' ⊢ <;>
    (try simp only [show (toProtoNet (cap κ) C t.1).cap = cap κ from rfl, hget]) <;>
    try split_ifs at hm' ⊢
  all_goals try (
    obtain ⟨rfl, hs⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm')
    simp [hs])
  all_goals
    simp only [sLocalForgeStep, PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hm'
    obtain ⟨⟨r₀, net₀⟩, hr₀, rfl, hs⟩ := hm'
    rw [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨(r₀, net₀), hr₀, Prod.ext rfl (by simp only [← hs, toProtoNet,
      MultiSyncSigForgeState.updateSession,
      map_pair_upsertAssoc (fun _ (fs : SyncSigForgeState n) => fs.net)])⟩
private theorem eval_eufCmaGame_forgerAt_window {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (Z : MForgeEnv n)
    (draw : Computational.Sampler) (replyCap : EnvParam → ℕ) {target : Fin n} (ht : target ∉ C)
    (hfit : ∀ (e : EnvParam) (State : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State)
      (s0 : (corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap e.secParam C)).State),
      s0 ∈ (corruptRouter C
        (multiSyncSigProtocol S n rounds cap msgCap e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap e.secParam C))
        WordInterface.empty (mExecIface n) e.replyBound (replyCap e) oracle
        (Z e.secParam e.aux) s0 sO)
    (κ : ℕ) :
    (S.eufCmaGame (multiSyncSigForgerAt S n rounds cap msgCap C
        (multiSyncSigWindowEnv n Z replyCap) draw target) κ).eval =
      (S.eufCmaGame (multiSyncSigForgerAt S n rounds cap msgCap C Z draw target) κ).eval := by
  simp only [eval_eufCmaGame_forgerAt S rounds cap msgCap κ C _ draw ht]
  refine congrArg (PMF.bind _) (funext fun z =>
    PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_)
  obtain ⟨bk, hbk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (by rwa [← keys_map_sampleHonestKeysBounded, ProbComp.eval_map] at hkeys)
  have hwin := (hfit ⟨κ, 0, z⟩ Unit (fun _ _ => PMF.pure ([], ())) () _
    (Eq.mpr (congrArg (fun p : ProbComp (MultiSyncSigProtoState S n κ) => _ ∈ p.eval.support)
      (multiSyncSigProtocol_init_eq S rounds cap msgCap κ C))
      ((ProbComp.eval_map _ _).symm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨bk, hbk, rfl⟩))
    ).map_runWith_window_of_frozen (mExecIface n) _ (MForgeInv S C target bk.keys)
    (·.1.latch = none) (fun t => (bk, toProtoNet (cap κ) C t.1)) (fun t => (t.1.latch, t.2))
    (mForgeStep_preserves_inv S rounds (cap κ) (msgCap κ) C target bk.keys)
    (fun q _ hi hl _ _ _ hm => (runWith_lowerWith_empty _ _ _ _).symm ▸
      (PMF.mem_support_map_iff _ _ _).mpr
        ⟨_, mForgeStep_sim_real S rounds cap msgCap C target bk q hi hl hm, rfl⟩)
    (fun _ _ hl _ _ hm => by
      simp only [mForgeStep, multiSyncSigForgeMachine, StateT.run, Option.ne_none_iff_isSome.mp hl,
        ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hm
      exact hm.2 ▸ ⟨hl, rfl⟩)
    ({ keys := Function.update bk.keys target ⟨(bk.keys target).pk, []⟩ }, []) rfl
    (mForgeInv_init S C target bk.keys) rfl
  simp only [mForgeWin, multiSyncSigWindowEnv, ProbOracleComp.runWith_simulate]
  refine (congrArg (fun o => (ProbOracleComp.runWith o (Z κ z) _).map _) (funext fun _ =>
    funext fun _ => (ProbOracleComp.runWith_map _ _ _ _).trans
      (congrArg (PMF.map _) (ProbOracleComp.runWith_query _ _ _)))).trans ?_
  have hp := congrArg (PMF.map fun y : Option (MultiSyncSigLatch n) × List (List Bool) =>
    !y.2.contains (multiForgeOut target y.1).1 &&
      S.verify (bk.keys target).pk (multiForgeOut target y.1).1 (multiForgeOut target y.1).2) hwin
  simp only [PMF.map_comp, Function.comp_def] at hp
  exact hp

/-- Exact dyadic-scaled success-probability equality between `multiSyncSigForger` and its strict
oracle-PPT wrapper `multiSyncSigCutForger` (for every `C : Finset (Fin n)`, including
`C = Finset.univ`, and arbitrary `cap, msgCap : ℕ → ℕ`), whenever `sigBound` bounds supported
`S.sign` output lengths at `κ` and `replyCap` bounds the encoded replies of
`corruptRouter C (multiSyncSigProtocol ...)` to `Z`. -/
theorem succProbability_eufCmaGame_multiSyncSigCutForger {n : ℕ} [NeZero n]
    (S : WordSignatureScheme) (rounds : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n))
    (draw : Computational.Sampler) (sigBound : ℕ → ℕ → ℕ) (replyCap : EnvParam → ℕ) (κ : ℕ)
    (hsigBound : ∀ keys ∈ (S.keyGen κ).eval.support, ∀ msg sig,
      sig ∈ (S.sign keys.2 msg).eval.support → sig.length ≤ sigBound κ msg.length)
    (hfit : ∀ (e : EnvParam) (State : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State)
      (s0 : (corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap e.secParam C)).State),
      s0 ∈ (corruptRouter C
        (multiSyncSigProtocol S n rounds cap msgCap e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap e.secParam C))
        WordInterface.empty
        (WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n))
        e.replyBound (replyCap e) oracle (Z e.secParam e.aux) s0 sO) :
    ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability
          (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C Z draw) κ).eval =
      ((dyadicSize (n - C.card) : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame
          (multiSyncSigCutForger S n rounds cap msgCap C Z draw sigBound replyCap) κ).eval := by
  set hs := honestSignersList C
  let μW := (S.eufCmaGame (multiSyncSigForger S n rounds cap msgCap C
    (multiSyncSigWindowEnv n Z replyCap) draw) κ).eval
  have hlaw : (S.eufCmaGame
        (multiSyncSigCutForger S n rounds cap msgCap C Z draw sigBound replyCap) κ).eval =
      (PMF.uniformOfFintype (Fin (dyadicSize hs.length))).bind fun j =>
        if j.val < hs.length then μW else PMF.pure false := by
    simp only [μW, eval_eufCmaGame_eq, multiSyncSigCutForger, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.map_bind,
      Function.comp_def]
    pmf_swap with j
    by_cases hj : j.val < hs.length
    · simp only [hj, show j.val < (honestSignersList C).length from hj, ↓reduceIte,
        ProbOracleComp.runWith_simulate]
      refine PMF.bind_congr_on_support _ _ _ fun kp hkp => congrArg (PMF.map _)
        (congrArg (fun o => ProbOracleComp.runWith o _ []) (funext fun req => funext fun qd => ?_))
      simp only [syncSigCutTargetSign, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        signStep_eq, PMF.map_comp, Function.comp_def]
      exact PMF.bind_congr_on_support _ _ _ fun sig hsig => by
        simp [List.take_of_length_le (hsigBound kp hkp req.2 sig hsig)]
    · simp only [hj, ↓reduceIte, hs, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        signStep_eq, PMF.map_comp, PMF.bind_map, PMF.pure_map, Function.comp_def,
        Prod.map_apply, id_eq, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        Bool.false_and, PMF.bind_const]
  simp only [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_mul]
  refine congrArg ENNReal.toNNReal ?_
  rw [hlaw, PMF.bind_apply, tsum_fintype, ← length_honestSignersList C]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum, ← mul_assoc,
    apply_ite (fun μ : PMF Bool => μ true), PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, hs, μW]
  rw [ENNReal.mul_inv_cancel (by exact_mod_cast ((Nat.zero_le _).trans_lt (lt_dyadicSize _)).ne')
    (ENNReal.natCast_ne_top _), one_mul]
  have hsp := sum_fin_dyadic_split (lt_dyadicSize hs.length).le (fun _ => μW true) 0
  simp only [dite_eq_ite, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hs, μW] at hsp
  rw [hsp, length_honestSignersList C, ← sum_eufCmaGame_forgerAt_eq, ← sum_eufCmaGame_forgerAt_eq]
  exact Finset.sum_congr rfl fun idx _ => congrArg (· true)
    (eval_eufCmaGame_forgerAt_window S rounds cap msgCap C Z draw replyCap
      (mem_honestSignersList.mp (List.getElem_mem idx.isLt)) hfit κ).symm

/-! ### Computational UC profiles and strict-PPT `EmulatesOn` under `S.EUFCMA` -/

/-- Library construction (no cited definition): real-world computational UC profile for
`multiSyncSigProtocol S n rounds cap msgCap` over control port `control` (`#1212`, `#5293`,
`#10521`). Combines `Computational.Profile.execCut` (`AdversaryCap` and `ProtocolCap` on
`multiSyncSigProtocol`) with `SteadyAdversaryAdmissible` on adversaries; imposes no restriction on
the static corruption set `C : Finset (Fin n)`. -/
@[expose] def multiSyncSigSource (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R :=
  { Computational.Profile.execCut (multiSyncSigPartyPort n) (multiSyncSigFullNetPort n) control
      (multiSyncSigProtocol S n rounds cap msgCap) with
    adversary := fun A => SteadyAdversaryAdmissible (multiSyncSigRealNetPort n) control A }

/-- Library construction (no cited definition): uncapped ideal-world computational UC profile for
`DolevStrong.fMultiSyncSigWord n rounds cap msgCap` at `DolevStrong.multiSyncSigIdealNetPort n`,
imposing no condition beyond strict PPT and carrying no ideal-side `ExecCap` (`#1212`, `#10521`).
For the `Computational.Profile.execCut`-hardened target, see `MultiWordExecCut.lean`. -/
@[expose] def multiSyncSigTarget (n : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool)) Q R :=
  Computational.Profile.all (multiSyncSigIdealNetPort n)

/-- `dummyAdversary` is eligible for `multiSyncSigSource` over `multiSyncSigRealNetPort n`. -/
theorem multiSyncSigSource_eligible_dummy (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) :
    (multiSyncSigSource S n rounds cap msgCap (multiSyncSigRealNetPort n)).Eligible
      (multiSyncSigRealNetPort n) (dummyAdversary n (MultiSyncSigRealQ n) (SyncSigRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiSyncSigRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiSyncSigRealNetPort n)⟩

/-- Computational closeness of `multiSyncSigProtocol` and `DolevStrong.fMultiSyncSigWord` (with
`compSim (multiSyncSigSim ...) A`) under `S.EUFCMA` whenever `cap` and `msgCap` are polynomial-time
computable from unary `κ` to binary `encNat` (neither needs `PolynomiallyBounded`) and
`absorbAdversary C A Z` is strict PPT and satisfies `Computational.ProtocolCap`. -/
theorem multiSyncSig_close (S : WordSignatureScheme) (hS : S.EUFCMA) (n : ℕ) [NeZero n]
    (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) {Q R : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R)
    (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R)
    (hZ : (absorbAdversary C A Z).IsPPT (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n))
    (hfit : Computational.ProtocolCap (multiSyncSigPartyPort n) (multiSyncSigFullNetPort n)
      (multiSyncSigProtocol S n rounds cap msgCap) A C Z) :
    Computational.Close (exec (multiSyncSigProtocol S n rounds cap msgCap) A C Z)
      (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨replyCap, hreplyCap, fit⟩ := hfit
  intro draw hdraw
  have hneg := hS.negligible _
    (isOraclePPT_multiSyncSigCutForger S n rounds hcap hmsgCap C hZ hdraw hsigPoly hreplyCap)
  have hle : ∀ κ,
      (Game.advantage
        (Computational.sampled (exec (multiSyncSigProtocol S n rounds cap msgCap) A C Z) draw κ)
        (Computational.sampled (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
          (compSim (multiSyncSigSim S n rounds cap) A) C Z) draw κ) : ℝ) ≤
      ((dyadicSize (n - C.card) : ℕ) : ℝ) *
        (Game.succProbability (S.eufCmaGame
          (multiSyncSigCutForger S n rounds cap msgCap C (absorbAdversary C A Z) draw
            sigBound replyCap) κ).eval : ℝ) := fun κ => by
    have h1 := (advantage_multiSyncSigProtocol_le_eufCma S rounds cap msgCap A C Z draw κ).trans_eq
      (succProbability_eufCmaGame_multiSyncSigCutForger S rounds cap msgCap C
        (absorbAdversary C A Z) draw sigBound replyCap κ (hsigLen κ) fit)
    exact_mod_cast h1
  negligible using hle

/-- Intermediate step toward `#1212` (fixed `(n, rounds)` over opaque `fMultiSyncNet` with
exponential-in-`n * rounds` padding; `SteadyAdversaryAdmissible` and real-side `ExecCap`, `#5293`;
uncapped `multiSyncSigTarget` without ideal-side `ExecCap`, `#10521`; not ITM UC [Canetti2020]):
designated strict-PPT `Computational.Witness` pairing any `multiSyncSigSource`-eligible adversary
`A` with `compSim (multiSyncSigSim S n rounds cap) A` under `S.EUFCMA`. -/
theorem multiSyncSig_witness (S : WordSignatureScheme) (hS : S.EUFCMA) (n : ℕ) [NeZero n]
    (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R)
    (hA : (multiSyncSigSource S n rounds cap msgCap control).Eligible control A) :
    Computational.Witness (multiSyncSigPartyPort n) control
      (multiSyncSigSource S n rounds cap msgCap control) (multiSyncSigTarget n Q R)
      (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      A (compSim (multiSyncSigSim S n rounds cap) A) where
  eligible := ⟨isPPT_compSim_multiSyncSigSim S n rounds hcap hA.2, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h :=
    multiSyncSig_close S hS n rounds hcap hmsgCap A C Z
      (h.1.absorbAdversary_of_reachable hA.1 C h.2.1) h.2.2

/-- Intermediate step toward `#1212` (fixed `(n, rounds)` over opaque `fMultiSyncNet`;
`dummyAdversary` only, with real-side `ExecCap`; uncapped `multiSyncSigTarget`, `#10521`; not ITM UC
[Canetti2020]): designated strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`multiSyncSigSim S n rounds cap` under `S.EUFCMA`. -/
theorem multiSyncSig_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA) (n : ℕ) [NeZero n]
    (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
      (multiSyncSigSource S n rounds cap msgCap (multiSyncSigRealNetPort n))
      (multiSyncSigTarget n (MultiSyncSigRealQ n) (SyncSigRealR n))
      (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiSyncSigSim S n rounds cap) where
  eligible := ⟨multiSyncSigSim_isPPT S n rounds hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h := by
    obtain ⟨hZ, -, hfit⟩ := h
    have hexec : exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
          (compSim (multiSyncSigSim S n rounds cap) (dummyAdversary n _ _)) C Z =
        exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
          (multiSyncSigSim S n rounds cap) C Z := by
      funext κ z
      rw [exec_compSim, absorbAdversary_dummy]
    have hclose := multiSyncSig_close S hS n rounds hcap hmsgCap (dummyAdversary n _ _) C Z
      (by simpa only [absorbAdversary_dummy] using hZ) hfit
    rwa [hexec] at hclose

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes` and
`Computational.BoundedEmulation`: fixed `(n, rounds)` over opaque `fMultiSyncNet` with
exponential-in-`n * rounds` padding; `SteadyAdversaryAdmissible` and real-side `ExecCap`, `#5293`;
uncapped `multiSyncSigTarget`, `#10521`; not ITM UC [Canetti2020]): uniform strict-PPT
`Computational.EmulatesOn` of `(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).toProtocol` by
`multiSyncSigProtocol S n rounds cap msgCap` across all static corruption sets `C : Finset (Fin n)`
under `S.EUFCMA` (for any `cap, msgCap` computable in polynomial time from unary `κ` to binary
`encNat`, with no `PolynomiallyBounded` requirement). -/
theorem multiSyncSig_emulatesOn_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiSyncSigPartyPort n) control
      (multiSyncSigSource S n rounds cap msgCap control) (multiSyncSigTarget n Q R)
      (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol :=
  fun A hA => ⟨_, multiSyncSig_witness S hS n rounds hcap hmsgCap control A hA⟩

end Cslib.Crypto.Protocols.UC

end
