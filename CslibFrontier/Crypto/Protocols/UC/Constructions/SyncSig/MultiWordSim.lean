/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Simulation
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Multi-session simulation coupling and exact `0`-error endpoints for `multiSyncSigProtocol`

Proves the two simulation hybrids connecting `multiSyncSigProtocol S n rounds cap msgCap` (over
`fMultiSyncNet`) to `DolevStrong.fMultiSyncSigWord n rounds cap msgCap` with the
`msgCap`-independent simulator `multiSyncSigSim S n rounds cap` (`#1212`), together with the exact
`0`-error endpoints at `C = ∅` and `C = Finset.univ`:

1. **Payload-cap projection and fixed-key lazy-to-eager equivalence
   (`eval_exec_multiSyncSigIdeal_eq_joint`).** For each fixed shared key table `keys`,
   `fMultiSyncSigWord`'s `msgCap` guard matches filtering `injected` and `prevInjected` of an
   uncapped per-session `SyncSigWordState` (because `syncSigSim` ignores `inject` replies and honest
   `sendRound` batches already satisfy `syncSigInFits`). Indexing the `cap κ * n` in-range session
   keys via `finProdFinEquiv` and applying `SSP.advantage_parFin_le_sum` with
   `eval_runFrom_fSyncSigWord_syncSigSim` replaces every lazy session with `syncSigEagerStep` with
   zero error (for arbitrary `cap κ : ℕ`, including `0` and super-polynomial `cap`).
2. **Multi-session identical-until-bad coupling (`closeTo_multiSyncSigReal_ideal`).** Reusing
   `SyncSigJointGood`, `syncSigRealStep_eq_syncSigIdealStep`, and `syncSigRealStep_preserves_good`,
   `multiSyncSigRealStep` and `multiSyncSigIdealStep` agree identically across all sessions until
   the first successful `advanceRound` in any session latches a `MultiSyncSigLatch` (with no
   `cap κ` factor in the statistical-distance bound). Freezing all sessions upon latching
   (`multiSyncSigFrozenStep`) preserves the bad-event probability via
   `OracleComp.IdenticalUntilBad`.
3. **Exact `0`-error endpoints (`eval_exec_multiSyncSigProtocol_of_empty`,
   `eval_exec_multiSyncSigProtocol_of_univ`).** When `C = ∅` (no injections accepted) or
   `C = Finset.univ` (no honest signer exists), no forgery can ever be latched, giving exact
   distribution equality for every adversary, environment, `cap`, and `msgCap` without assuming
   `S.EUFCMA` or `IsPPT`.

## Scope and model boundaries

* **Intermediate step of `#1212`.** This module does **not** construct the EUF-CMA forger
  reduction, prove the `(n - C.card)`-loss EUF-CMA advantage bound, or prove
  `Computational.EmulatesOn` or `Profile.execCut` hardening; those remain outside this module
  (`#1212`). Its public joint-step definitions and equations expose the coupling interface directly.
* **Fixed `(n, rounds)` and word-port UC model.** All statements hold in this library's
  static-corruption, pull-based UC execution model (`#5293`, `#10521`) over the library-specific
  opaque-packet `fMultiSyncNet` setup (per-session round-`0` first-write-wins rogue-key-capable
  PKI) with shared `O(n)` honest keys. No equivalence with interactive Turing machine UC
  [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiSyncSigLatch`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigJointState`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigJointInit`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigJointState.updateSession`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigExecDefault`: multi-session coupled state, global
  first-forgery latch, and frozen-mode default reply.
* `Cslib.Crypto.Protocols.UC.multiSyncSigRoutedProtoStep`: routed single-activation step of
  `multiSyncSigProtocol` under a fixed key table.
* `Cslib.Crypto.Protocols.UC.multiSyncSigLiftJointStep`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigRealStep`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigIdealStep`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigFrozenStep`: noncomputable `PMF`-valued multi-session
  real, eager-ideal, and latched-frozen joint transition steps.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_corruptRouter_multiSyncSigProtocol`: step-level presentation
  of `corruptRouter C (multiSyncSigProtocol ...)` in terms of `multiSyncSigRoutedProtoStep`.
* `Cslib.Crypto.Protocols.UC.eval_exec_multiSyncSigReal_eq_joint`,
  `Cslib.Crypto.Protocols.UC.eval_exec_multiSyncSigIdeal_eq_joint`: rewriting real and simulated
  ideal executions as runs of `multiSyncSigRealStep` and `multiSyncSigIdealStep`.
* `Cslib.Crypto.Protocols.UC.closeTo_multiSyncSigReal_ideal`: identical-until-bad statistical
  distance bound between `multiSyncSigRealStep` and `multiSyncSigIdealStep` controlled by
  `multiSyncSigFrozenStep` (zero `cap` loss).
* `Cslib.Crypto.Protocols.UC.eval_exec_multiSyncSigProtocol_of_empty`,
  `Cslib.Crypto.Protocols.UC.eval_exec_multiSyncSigProtocol_of_univ`: exact `0`-error simulation
  at `C = ∅` and `C = Finset.univ`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signature simulation context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)
open DolevStrong
  (MultiSyncSigIn MultiSyncSigBackQ MultiSyncSigWordState fMultiSyncSigWord
    syncSigInFits syncSigBackQFits syncSigBackReject)

private abbrev MExecQ (n : ℕ) := (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n
private abbrev SExecQ (n : ℕ) := (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n
private abbrev NetSt (n : ℕ) := SyncNetState n (SyncSignedChain n)

/-! ### Multi-session joint state, routed protocol step, and real/ideal/frozen steps -/

/-- A latched honest-signer forgery tagged with the session key in which it was detected. -/
structure MultiSyncSigLatch (n : ℕ) : Type where
  /-- Session in which the first forgery was observed at a successful `advanceRound`. -/
  session : MultiBCSid n
  /-- Extracted single-session forgery against `taggedWordSig S session`. -/
  forgery : SyncSigForgery n
  deriving DecidableEq

/-- Coupled multi-session state storing one `SyncSigJointState n` per `MultiBCSid n` and the first
globally latched forgery across all sessions. -/
structure MultiSyncSigJointState (n : ℕ) : Type where
  /-- Per-session coupled real/ideal states. -/
  sessions : MultiBCSid n → SyncSigJointState n
  /-- First latched honest-signer forgery across all sessions, if any. -/
  latch : Option (MultiSyncSigLatch n) := none

/-- Initial multi-session joint state for static corruption set `C`. -/
@[expose] def multiSyncSigJointInit {n : ℕ} (C : Finset (Fin n)) : MultiSyncSigJointState n :=
  { sessions := fun _ => syncSigJointInit C }

/-- Replace session `k` with `sk'`, recording `⟨k, fg⟩` if no forgery was previously latched. -/
@[expose] def MultiSyncSigJointState.updateSession {n : ℕ} (s : MultiSyncSigJointState n)
    (k : MultiBCSid n) (sk' : SyncSigJointState n) : MultiSyncSigJointState n :=
  { sessions := Function.update s.sessions k sk'
    latch := s.latch.orElse fun _ => sk'.latch.map fun fg => ⟨k, fg⟩ }

/-- Default reply returned by `multiSyncSigFrozenStep` once a forgery has been latched. -/
@[expose] def multiSyncSigExecDefault {n : ℕ} :
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n) → MultiSyncSigExecSpec n q
  | .inl _ => none
  | .inr _ => .inl none

/-- Routed single-step transition of `multiSyncSigProtocol` under fixed shared key table `keys`. -/
@[expose] def multiSyncSigRoutedProtoStep {n : ℕ} (S : WordSignatureScheme) (rounds msgCap : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n)
    (netSt : MultiSyncNetState n (SyncSignedChain n)) :
    ProbComp (MultiSyncSigExecSpec n q × MultiSyncNetState n (SyncSignedChain n)) :=
  match q with
  | .inl (i, (k, x)) =>
    if i ∉ C ∧ k.sid < netSt.cap ∧ syncSigInFits msgCap x = true then
      (fun r => (r.1.map (filterSyncSigOut msgCap),
        { netSt with sessions := upsertAssoc k r.2 netSt.sessions })) <$>
        syncSigRoutedProtoStep (taggedWordSig S k) k.sender rounds C keys
          (.inl (i, x)) (netSt.getSession k)
    else pure (none, netSt)
  | .inr (.inl _) => pure (.inl none, netSt)
  | .inr (.inr nq) =>
    if multiSyncSigNetQFits C netSt.cap nq = true then
      let p := multiSyncSigFullNetQEquiv n nq
      (fun r => (r.1, { netSt with sessions := upsertAssoc p.1 r.2 netSt.sessions })) <$>
        syncSigRoutedProtoStep (taggedWordSig S p.1) p.1.sender rounds C keys
          (.inr (.inr p.2)) (netSt.getSession p.1)
    else pure (.inr (multiSyncSigNetReject nq), netSt)

/-- Closed evaluation of a single `corruptRouter C (multiSyncSigProtocol ...)` activation in terms
of `multiSyncSigRoutedProtoStep`. -/
theorem closeEval_corruptRouter_multiSyncSigProtocol {n κ : ℕ} (S : WordSignatureScheme)
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n) (st : MultiSyncSigProtoState S n κ) :
    Machine.closeEval
        (((corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap κ C)).handle q).run st) =
      (multiSyncSigRoutedProtoStep S rounds (msgCap κ) C st.1.keys q st.2).eval.map fun r =>
        (r.1, (st.1, r.2)) := by
  rcases st with ⟨bk, netSt⟩
  let hmap (q' : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigFullNetQ n) {β : Type} (f : _ → β) {m}
      (hm : m = (Prod.map f id) <$>
        ((multiSyncSigProtocol S n rounds cap msgCap κ C).handle q').run (bk, netSt)) :
      Machine.closeEval m =
        (multiSyncSigProtocolStep S rounds (msgCap κ) C q' (bk, netSt)).eval.map (Prod.map f id) :=
    (congrArg Machine.closeEval hm).trans <| (Machine.closeEval_map _ _).trans <|
      congrArg (PMF.map (Prod.map f id)) ((congrArg Machine.closeEval
        (multiSyncSigProtocol_handle_eq S rounds cap msgCap C q' (bk, netSt))).trans
        (Machine.closeEval_sample _))
  rcases q with ⟨i, k, x⟩ | ⟨i, k, x⟩ | nq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi]
      exact (congrArg Machine.closeEval (StateT.run_pure _ _)).trans <|
        (Machine.closeEval_pure _).trans <| by
          simp only [multiSyncSigRoutedProtoStep, hi, not_true_eq_false, false_and, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
    · refine (congrArg Machine.closeEval ((congrArg (fun m => StateT.run m (bk, netSt))
          (corruptRouter_handle_inl_of_notMem C _ hi (k, x))).trans
          (multiSyncSigProtocol_handle_eq S rounds cap msgCap C (.inl (i, (k, x)))
            (bk, netSt)))).trans ?_
      rw [Machine.closeEval_sample]
      dsimp only [multiSyncSigProtocolStep, multiSyncSigRoutedProtoStep, syncSigRoutedProtoStep]
      split_ifs <;> simp [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  · by_cases hi : i ∈ C
    · refine (hmap (.inl (i, (k, x))) Sum.inl ((congrArg (fun m => StateT.run m (bk, netSt))
        (corruptRouter_handle_inr_inl_of_mem C _ hi (k, x))).trans (StateT.run_map _ _ _))).trans ?_
      simp only [multiSyncSigProtocolStep, multiSyncSigRoutedProtoStep, hi, not_true_eq_false,
        false_and, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
      rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      exact (congrArg Machine.closeEval (StateT.run_pure _ _)).trans <|
        (Machine.closeEval_pure _).trans <| by
          simp only [multiSyncSigRoutedProtoStep, ProbComp.eval_pure, PMF.pure_map]
          rfl
  · refine (hmap (.inr nq) Sum.inr ((congrArg (fun m => StateT.run m (bk, netSt))
      (corruptRouter_handle_inr_inr C _ nq)).trans (StateT.run_map _ _ _))).trans ?_
    dsimp only [multiSyncSigProtocolStep, multiSyncSigRoutedProtoStep, syncSigRoutedProtoStep]
    split_ifs
    · simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
      rfl
    · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
      rfl

/-- Lift a session-indexed `PMF`-valued `SyncSigJointState` transition to `MultiSyncSigJointState`
under admission caps `(cap, msgCap)` and static corruption set `C`. -/
@[expose] noncomputable def multiSyncSigLiftJointStep {n : ℕ} (cap msgCap : ℕ) (C : Finset (Fin n))
    (sub : (k : MultiBCSid n) → (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n) →
      SyncSigJointState n → PMF (SyncSigExecSpec n q × SyncSigJointState n))
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n) (s : MultiSyncSigJointState n) :
    PMF (MultiSyncSigExecSpec n q × MultiSyncSigJointState n) :=
  match q with
  | .inl (i, (k, x)) =>
    if i ∉ C ∧ k.sid < cap ∧ syncSigInFits msgCap x = true then
      (sub k (.inl (i, x)) (s.sessions k)).map fun r =>
        (r.1.map (filterSyncSigOut msgCap), s.updateSession k r.2)
    else PMF.pure (none, s)
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr nq) =>
    if multiSyncSigNetQFits C cap nq = true then
      let p := multiSyncSigFullNetQEquiv n nq
      (sub p.1 (.inr (.inr p.2)) (s.sessions p.1)).map fun r =>
        (r.1, s.updateSession p.1 r.2)
    else PMF.pure (.inr (multiSyncSigNetReject nq), s)

/-- Noncomputable `PMF`-valued multi-session real-world joint transition step. -/
@[expose] noncomputable def multiSyncSigRealStep {n : ℕ} (S : WordSignatureScheme)
    (rounds cap msgCap : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) :
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n) → MultiSyncSigJointState n →
      PMF (MultiSyncSigExecSpec n q × MultiSyncSigJointState n) :=
  multiSyncSigLiftJointStep cap msgCap C fun k =>
    syncSigRealStep (taggedWordSig S k) k.sender rounds C keys

/-- Noncomputable `PMF`-valued multi-session eager ideal-world joint transition step. -/
@[expose] noncomputable def multiSyncSigIdealStep {n : ℕ} (S : WordSignatureScheme)
    (rounds cap msgCap : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) :
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n) → MultiSyncSigJointState n →
      PMF (MultiSyncSigExecSpec n q × MultiSyncSigJointState n) :=
  multiSyncSigLiftJointStep cap msgCap C fun k =>
    syncSigIdealStep (taggedWordSig S k) k.sender rounds C keys

/-- Noncomputable `PMF`-valued multi-session joint transition step frozen across all sessions once
the first forgery is latched. -/
@[expose] noncomputable def multiSyncSigFrozenStep {n : ℕ} (S : WordSignatureScheme)
    (rounds cap msgCap : ℕ) (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n) (s : MultiSyncSigJointState n) :
    PMF (MultiSyncSigExecSpec n q × MultiSyncSigJointState n) :=
  if s.latch.isSome then PMF.pure (multiSyncSigExecDefault q, s)
  else multiSyncSigRealStep S rounds cap msgCap C keys q s

/-! ### Shared session-table indexing and lifting helpers -/

private def sessKey (c n : ℕ) (j : Fin (c * n)) : MultiBCSid n :=
  let p := finProdFinEquiv.symm j
  ⟨p.1.val, p.2⟩

private def sessIdx {c n : ℕ} (k : MultiBCSid n) (hk : k.sid < c) : Fin (c * n) :=
  finProdFinEquiv (⟨k.sid, hk⟩, k.sender)

private theorem sessKey_sessIdx {c n : ℕ} (k : MultiBCSid n) (hk : k.sid < c) :
    sessKey c n (sessIdx k hk) = k := by
  simp [sessKey, sessIdx]

private theorem sessKey_ne_of_ne {c n : ℕ} {j : Fin (c * n)} {k : MultiBCSid n} (hk : k.sid < c)
    (hne : j ≠ sessIdx k hk) : sessKey c n j ≠ k := fun h => hne <|
  finProdFinEquiv.symm.injective <| by
    have hp : finProdFinEquiv.symm j = (⟨k.sid, hk⟩, k.sender) :=
      Prod.ext (Fin.ext (congrArg MultiBCSid.sid h)) (congrArg MultiBCSid.sender h)
    simpa [sessIdx] using hp

private noncomputable def liftTabStep {n : ℕ} {σ : Type} (c mc : ℕ) (C : Finset (Fin n))
    (postIn : SyncSigOut n (List Bool) → SyncSigOut n (List Bool))
    (sub : MultiBCSid n → (q : SExecQ n) → σ → PMF (SyncSigExecSpec n q × σ))
    (q : MExecQ n) (tab : Fin (c * n) → σ) :
    PMF (MultiSyncSigExecSpec n q × (Fin (c * n) → σ)) :=
  match q with
  | .inl (i, (k, x)) =>
    if h : i ∉ C ∧ k.sid < c ∧ syncSigInFits mc x = true then
      let j := sessIdx k h.2.1
      (sub k (.inl (i, x)) (tab j)).map fun r => (r.1.map postIn, Function.update tab j r.2)
    else PMF.pure (none, tab)
  | .inr (.inl _) => PMF.pure (.inl none, tab)
  | .inr (.inr nq) =>
    if h : multiSyncSigNetQFits C c nq = true then
      let p := multiSyncSigFullNetQEquiv n nq
      let j := sessIdx p.1 (multiSyncSigNetQFits_sid_lt h)
      (sub p.1 (.inr (.inr p.2)) (tab j)).map fun r => (r.1, Function.update tab j r.2)
    else PMF.pure (.inr (multiSyncSigNetReject nq), tab)

private def TabStepOk {n c : ℕ} {S σ α : Type} (get : S → Fin (c * n) → σ) (inv : S → Prop)
    (j : Fin (c * n)) (s : S) (μ : PMF (α × S)) (ν : PMF (α × σ)) : Prop :=
  μ.map (fun p => (p.1, get p.2 j)) = ν ∧
    ∀ y ∈ μ.support, inv y.2 ∧ ∀ j' ≠ j, get y.2 j' = get s j'

private theorem TabStepOk.map_eq {n c : ℕ} {S σ α : Type} {get : S → Fin (c * n) → σ}
    {inv : S → Prop} {j : Fin (c * n)} {s : S} {μ : PMF (α × S)} {ν : PMF (α × σ)}
    (h : TabStepOk get inv j s μ ν) :
    μ.map (fun (a, s') => (a, get s')) = ν.map (fun r => (r.1, Function.update (get s) j r.2)) := by
  refine (PMF.map_congr_on_support μ _
    (fun p => (p.1, Function.update (get s) j (get p.2 j))) fun y hy => ?_).trans ?_
  · refine Prod.ext rfl (funext fun j' => ?_)
    rcases eq_or_ne j' j with rfl | hne
    · simp
    · simp [hne, (h.2 y hy).2 j' hne]
  · rw [← h.1, PMF.map_comp]
    rfl

private theorem TabStepOk.of_pure {n c : ℕ} {S σ α : Type} {get : S → Fin (c * n) → σ}
    {inv : S → Prop} {j : Fin (c * n)} {s s' : S} {a : α} {μ : PMF (α × S)} {ν : PMF (α × σ)}
    (hμ : μ = PMF.pure (a, s')) (hν : PMF.pure (a, get s' j) = ν)
    (hinv : inv s') (hne : ∀ j' ≠ j, get s' j' = get s j') :
    TabStepOk get inv j s μ ν := by
  subst hμ
  exact ⟨(PMF.pure_map _ _).trans hν, fun _ h =>
    (PMF.mem_support_pure_iff _ _).mp h ▸ ⟨hinv, hne⟩⟩

private theorem runWith_eq_liftTab_of_inv {n c mc : ℕ} {S σ : Type} (C : Finset (Fin n))
    (o : (q : MExecQ n) → StateT S PMF (MultiSyncSigExecSpec n q))
    (get : S → Fin (c * n) → σ) (inv : S → Prop)
    (postIn : SyncSigOut n (List Bool) → SyncSigOut n (List Bool))
    (sub : MultiBCSid n → (q : SExecQ n) → σ → PMF (SyncSigExecSpec n q × σ))
    (hinl_pos : ∀ s, inv s → ∀ i k x (hg : i ∉ C ∧ k.sid < c ∧ syncSigInFits mc x = true),
      TabStepOk get inv (sessIdx k hg.2.1) s (o (.inl (i, (k, x))) s)
        ((sub k (.inl (i, x)) (get s (sessIdx k hg.2.1))).map
          fun r => (r.1.map postIn, r.2)))
    (hinl_neg : ∀ s, inv s → ∀ i k x, ¬ (i ∉ C ∧ k.sid < c ∧ syncSigInFits mc x = true) →
      o (.inl (i, (k, x))) s = PMF.pure (none, s))
    (hinr_inl : ∀ s, inv s → ∀ pq, o (.inr (.inl pq)) s = PMF.pure (.inl none, s))
    (hinr_pos : ∀ s, inv s → ∀ nq (hg : multiSyncSigNetQFits C c nq = true),
      let kp := multiSyncSigFullNetQEquiv n nq
      let j := sessIdx kp.1 (multiSyncSigNetQFits_sid_lt hg)
      TabStepOk get inv j s (o (.inr (.inr nq)) s) (sub kp.1 (.inr (.inr kp.2)) (get s j)))
    (hinr_neg : ∀ s, inv s → ∀ nq, ¬ multiSyncSigNetQFits C c nq = true →
      o (.inr (.inr nq)) s = PMF.pure (.inr (multiSyncSigNetReject nq), s))
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) (s₀ : S) (h₀ : inv s₀) :
    (ProbOracleComp.runWith o P s₀).map Prod.fst =
      (ProbOracleComp.runWith (liftTabStep c mc C postIn sub) P (get s₀)).map Prod.fst := by
  refine ProbOracleComp.runWith_map_fst_of_invariant o (liftTabStep c mc C postIn sub) get inv
    (fun q s hs a s' hm => ?_) (fun q s hs => ?_) P s₀ h₀
  · rcases q with ⟨i, k, x⟩ | pq | nq
    · by_cases hg : i ∉ C ∧ k.sid < c ∧ syncSigInFits mc x = true
      · exact ((hinl_pos s hs i k x hg).2 (a, s') hm).1
      · rw [hinl_neg s hs i k x hg, PMF.mem_support_pure_iff] at hm
        exact (Prod.mk.inj hm).2 ▸ hs
    · rw [hinr_inl s hs pq, PMF.mem_support_pure_iff] at hm
      exact (Prod.mk.inj hm).2 ▸ hs
    · by_cases hg : multiSyncSigNetQFits C c nq = true
      · exact ((hinr_pos s hs nq hg).2 (a, s') hm).1
      · rw [hinr_neg s hs nq hg, PMF.mem_support_pure_iff] at hm
        exact (Prod.mk.inj hm).2 ▸ hs
  · rcases q with ⟨i, k, x⟩ | pq | nq <;> dsimp only [liftTabStep]
    · by_cases hg : i ∉ C ∧ k.sid < c ∧ syncSigInFits mc x = true
      · rw [dite_eq_left hg, (hinl_pos s hs i k x hg).map_eq, PMF.map_comp]
        rfl
      · rw [dite_eq_right hg, hinl_neg s hs i k x hg, PMF.pure_map]
    · rw [hinr_inl s hs pq, PMF.pure_map]
    · by_cases hg : multiSyncSigNetQFits C c nq = true
      · rw [dite_eq_left hg, (hinr_pos s hs nq hg).map_eq]
      · rw [dite_eq_right hg, hinr_neg s hs nq hg, PMF.pure_map]

private theorem runWith_liftJoint_eq_liftTab {n c mc : ℕ} {σ : Type} (C : Finset (Fin n))
    (postIn : SyncSigOut n (List Bool) → SyncSigOut n (List Bool))
    (sub₁ : MultiBCSid n → (q : SExecQ n) → SyncSigJointState n →
      PMF (SyncSigExecSpec n q × SyncSigJointState n))
    (sub₂ : MultiBCSid n → (q : SExecQ n) → σ → PMF (SyncSigExecSpec n q × σ))
    (proj : SyncSigJointState n → σ)
    (hsub_inl : ∀ i k x sk, i ∉ C → syncSigInFits mc x = true →
      (sub₁ k (.inl (i, x)) sk).map (fun r => (r.1.map (filterSyncSigOut mc), proj r.2)) =
        (sub₂ k (.inl (i, x)) (proj sk)).map fun r => (r.1.map postIn, r.2))
    (hsub_inr : ∀ k iq sk,
      (sub₁ k (.inr (.inr iq)) sk).map (Prod.map id proj) =
        sub₂ k (.inr (.inr iq)) (proj sk))
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) :
    (ProbOracleComp.runWith (multiSyncSigLiftJointStep c mc C sub₁) P
        (multiSyncSigJointInit C)).map Prod.fst =
      (ProbOracleComp.runWith (liftTabStep c mc C postIn sub₂) P
        (fun _ => proj (syncSigJointInit C))).map Prod.fst :=
  runWith_eq_liftTab_of_inv C (multiSyncSigLiftJointStep c mc C sub₁)
    (fun s j => proj (s.sessions (sessKey c n j))) (fun _ => True) postIn sub₂
    (fun s _ i k x hg => by
      simp only [TabStepOk, multiSyncSigLiftJointStep, ite_eq_left hg, sessKey_sessIdx,
        ← hsub_inl i k x _ hg.1 hg.2.2, PMF.map_comp, Function.comp_def,
        MultiSyncSigJointState.updateSession, Function.update_self, PMF.mem_support_map_iff]
      exact ⟨trivial, fun _ ⟨_, _, h⟩ => h ▸ ⟨trivial, fun j' hne => by
        simp [sessKey_ne_of_ne hg.2.1 hne]⟩⟩)
    (fun _ _ _ _ _ hg => by simp [multiSyncSigLiftJointStep, ite_eq_right hg])
    (fun _ _ _ => rfl)
    (fun s _ nq hg => by
      simp only [TabStepOk, multiSyncSigLiftJointStep, ite_eq_left hg, sessKey_sessIdx, ← hsub_inr,
        PMF.map_comp, Function.comp_def, MultiSyncSigJointState.updateSession,
        Function.update_self, PMF.mem_support_map_iff]
      exact ⟨rfl, fun _ ⟨_, _, h⟩ => h ▸ ⟨trivial, fun j' hne => by
        simp [sessKey_ne_of_ne (multiSyncSigNetQFits_sid_lt hg) hne]⟩⟩)
    (fun _ _ _ hg => by simp [multiSyncSigLiftJointStep, ite_eq_right hg])
    P (multiSyncSigJointInit C) trivial

private theorem eval_run_of_boundedKeys {n κ : ℕ} {S : WordSignatureScheme}
    {C : Finset (Fin n)} (M : Machine OracleSpec.empty (MultiSyncSigExecSpec n))
    (initS : SyncSigBoundedKeys S n κ → M.State)
    (hinit : M.init.eval = (sampleHonestKeysBounded S n κ C).eval.map initS)
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool)
    (rhs : (Fin n → SyncSigKeyPair) → PMF Bool)
    (hbody : ∀ bk, (Machine.closeEval (M.runFrom P (initS bk))).map Prod.fst = rhs bk.keys) :
    (M.run P).eval = (sampleHonestKeys S n κ C).eval.bind rhs := by
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map,
    ← keys_map_sampleHonestKeysBounded S n κ C, ProbComp.eval_map, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext hbody)

/-- Real-world execution of `multiSyncSigProtocol` with `dummyAdversary` equals running
`multiSyncSigRealStep` over `sampleHonestKeys` (`#1212`, `#10521`; static-corruption, pull-based
UC model over `fMultiSyncNet`, not ITM UC). -/
theorem eval_exec_multiSyncSigReal_eq_joint {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n)) (z : List Bool) :
    (exec (multiSyncSigProtocol S n rounds cap msgCap) (dummyAdversary n _ _) C Z κ z).eval =
      (sampleHonestKeys S n κ C).eval.bind fun keys =>
        (ProbOracleComp.runWith (multiSyncSigRealStep S rounds (cap κ) (msgCap κ) C keys)
          (Z κ z) (multiSyncSigJointInit C)).map Prod.fst := by
  let M := corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap κ C)
  rw [exec_dummyAdversary]
  refine eval_run_of_boundedKeys M (fun bk => (bk, MultiSyncNetState.init (cap κ) C))
    ((congrArg ProbComp.eval (multiSyncSigProtocol_init_eq S rounds cap msgCap κ C)).trans
      (ProbComp.eval_map _ _)) (Z κ z) _ fun bk => ?_
  let sub (k : MultiBCSid n) (q : SExecQ n) (net : NetSt n) :=
    (syncSigRoutedProtoStep (taggedWordSig S k) k.sender rounds C bk.keys q net).eval
  let oR (q : MExecQ n) (netSt : MultiSyncNetState n (SyncSignedChain n)) :=
    (multiSyncSigRoutedProtoStep S rounds (msgCap κ) C bk.keys q netSt).eval
  have h1 := ProbOracleComp.runWith_map_state oR
    (fun q (st : M.State) => Machine.closeEval ((M.handle q).run st)) (fun netSt => (bk, netSt))
    (fun q netSt => (closeEval_corruptRouter_multiSyncSigProtocol S rounds cap msgCap C q
      (bk, netSt)).symm) (Z κ z) (MultiSyncNetState.init (cap κ) C)
  have h2 := runWith_eq_liftTab_of_inv (c := cap κ) (mc := msgCap κ) C oR
    (fun t j => t.getSession (sessKey (cap κ) n j)) (fun t => t.cap = cap κ)
    (filterSyncSigOut (msgCap κ)) sub
    (fun t ht i k x hg => by
      simp only [TabStepOk, oR, multiSyncSigRoutedProtoStep, ht, ite_eq_left hg, ProbComp.eval_map,
        PMF.map_comp, Function.comp_def, MultiSyncNetState.getSession, sessKey_sessIdx,
        lookup_upsertAssoc, ↓reduceIte, Option.getD_some, sub, PMF.mem_support_map_iff]
      exact ⟨trivial, fun _ ⟨_, _, h⟩ => h ▸ ⟨rfl, fun j' hne => by
        simp [sessKey_ne_of_ne hg.2.1 hne]⟩⟩)
    (fun t ht _ _ _ hg => by simp [oR, multiSyncSigRoutedProtoStep, ht, ite_eq_right hg])
    (fun _ _ _ => ProbComp.eval_pure _)
    (fun t ht nq hg => by
      simp only [TabStepOk, oR, multiSyncSigRoutedProtoStep, ht, ite_eq_left hg, ProbComp.eval_map,
        PMF.map_comp, Function.comp_def, MultiSyncNetState.getSession, sessKey_sessIdx,
        lookup_upsertAssoc, ↓reduceIte, Option.getD_some, sub, PMF.mem_support_map_iff,
        Prod.mk.eta]
      exact ⟨PMF.map_id _, fun _ ⟨_, _, h⟩ => h ▸ ⟨rfl, fun j' hne => by
        simp [sessKey_ne_of_ne (multiSyncSigNetQFits_sid_lt hg) hne]⟩⟩)
    (fun t ht _ hg => by simp [oR, multiSyncSigRoutedProtoStep, ht, ite_eq_right hg])
    (Z κ z) (MultiSyncNetState.init (cap κ) C) rfl
  have h3 := runWith_liftJoint_eq_liftTab (c := cap κ) (mc := msgCap κ) C
    (filterSyncSigOut (msgCap κ))
    (fun k => syncSigRealStep (taggedWordSig S k) k.sender rounds C bk.keys) sub
    SyncSigJointState.net (fun _ _ _ _ _ _ => PMF.map_comp _ _ _)
    (fun _ _ _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) (Z κ z)
  exact (congrArg (PMF.map Prod.fst) ((Machine.closeEval_runFrom M (Z κ z) _).trans h1.symm)).trans
    ((PMF.map_comp _ _ _).trans (h2.trans h3.symm))

/-! ### Payload-cap projection and fixed-key multi-session lazy-to-eager equivalence -/

private def capWordState {n : ℕ} (mc : ℕ) (s : SyncSigWordState n) : SyncSigWordState n :=
  { s with
    injected := fun j => (s.injected j).filter fun ch => ch.msg.length ≤ mc
    prevInjected := fun j => (s.prevInjected j).filter fun ch => ch.msg.length ≤ mc }

private def HonestBounded {n : ℕ} (mc : ℕ) (s : SyncSigWordState n) : Prop :=
  (∀ i, ∀ ch ∈ s.outbox i, ch.msg.length ≤ mc) ∧ ∀ ch ∈ s.prevHonest, ch.msg.length ≤ mc

private theorem capWordState_prevInbox {n : ℕ} {mc : ℕ} {s : SyncSigWordState n}
    (hb : HonestBounded mc s) (i : Fin n) :
    (capWordState mc s).prevInbox i = (s.prevInbox i).filter fun ch => ch.msg.length ≤ mc := by
  ext ch
  simp only [capWordState, SyncSigWordState.prevInbox, Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h => h.elim (fun h1 => ⟨Or.inl h1, hb.2 ch h1⟩) (fun h2 => ⟨Or.inr h2.1, h2.2⟩),
    fun ⟨h, hl⟩ => h.elim Or.inl (fun h2 => Or.inr ⟨h2, hl⟩)⟩

private theorem capWordState_onInput {n : ℕ} {mc : ℕ} (sd : Fin n) (rounds : ℕ) (i : Fin n)
    (x : SyncSigIn n (List Bool)) (hx : syncSigInFits mc x = true)
    {s : SyncSigWordState n} (hb : HonestBounded mc s) :
    (capWordState mc s).onInput sd rounds i x =
      ((s.onInput sd rounds i x).1.map (filterSyncSigOut mc),
        capWordState mc (s.onInput sd rounds i x).2) := by
  cases x with
  | readInbox =>
    simp only [SyncSigWordState.onInput, Option.map_some, filterSyncSigOut,
      capWordState_prevInbox hb]
    by_cases h0 : s.currentRound = 0 <;> simp [capWordState, h0]
  | sendRound r chains =>
    have hch : ∀ ch ∈ chains, ch.msg.length ≤ mc := by simpa [syncSigInFits] using hx
    have hfilt : (chains.filter fun ch => (capWordState mc s).canSendChain sd i ch = true) =
        chains.filter fun ch => s.canSendChain sd i ch = true :=
      Finset.filter_congr fun ch hm => by
        simp only [SyncSigWordState.canSendChain, capWordState_prevInbox hb, Finset.mem_filter,
          hch ch hm, and_true]
        rfl
    simp only [SyncSigWordState.onInput, hfilt]
    dsimp only [capWordState]
    split_ifs with hc
    · exact ite_eq_left hc
    · exact ite_eq_right hc

private theorem honestBounded_onInput {n : ℕ} {mc : ℕ} (sd : Fin n) (rounds : ℕ) (i : Fin n)
    (x : SyncSigIn n (List Bool)) (hx : syncSigInFits mc x = true)
    {s : SyncSigWordState n} (hb : HonestBounded mc s) :
    HonestBounded mc (s.onInput sd rounds i x).2 := by
  cases x with
  | readInbox => exact hb
  | sendRound _ chains =>
    have hch : ∀ ch ∈ chains, ch.msg.length ≤ mc := by simpa [syncSigInFits] using hx
    dsimp only [SyncSigWordState.onInput]
    split_ifs
    · refine ⟨fun j ch hm => ?_, hb.2⟩
      rcases eq_or_ne j i with rfl | hne
      · exact hch ch (by simpa [Function.update_self] using hm : ch ∈ chains ∧ _).1
      · exact hb.1 j ch (by simpa [hne] using hm)
    · exact hb

private def cappedBackStep {n : ℕ} (mc : ℕ) (sd : Fin n) (rounds : ℕ)
    (bq : SyncSigBackQ n (List Bool)) (s : SyncSigWordState n) :
    SyncSigBackR n (List Bool) × SyncSigWordState n :=
  if syncSigBackQFits mc bq = true then s.onBackdoor sd rounds bq
  else (syncSigBackReject bq, s)

private theorem capWordState_inject {n : ℕ} (mc : ℕ) (sd : Fin n) (rounds : ℕ) (j : Fin n)
    (ch : SyncSigChain n (List Bool)) (s : SyncSigWordState n) :
    (cappedBackStep mc sd rounds (.inject j ch) (capWordState mc s)).2 =
      capWordState mc (s.onBackdoor sd rounds (.inject j ch)).2 := by
  dsimp only [cappedBackStep, syncSigBackQFits, SyncSigWordState.onBackdoor, capWordState]
  by_cases hfit : ch.msg.length ≤ mc <;>
    simp only [hfit, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> dsimp only <;> congr 1 <;> exact funext fun j' => by
      rcases eq_or_ne j' j with rfl | hne <;> simp [Finset.filter_insert, *]

private theorem capWordState_advance {n : ℕ} (mc : ℕ) (sd : Fin n) (rounds : ℕ)
    (s : SyncSigWordState n) :
    cappedBackStep mc sd rounds .advanceRound (capWordState mc s) =
      ((s.onBackdoor sd rounds .advanceRound).1,
        capWordState mc (s.onBackdoor sd rounds .advanceRound).2) := by
  dsimp only [cappedBackStep, syncSigBackQFits, SyncSigWordState.onBackdoor, capWordState]
  simp only [↓reduceIte]
  split_ifs <;> simp

private theorem honestBounded_onBackdoor {n : ℕ} {mc : ℕ} (sd : Fin n) (rounds : ℕ)
    (bq : SyncSigBackQ n (List Bool)) {s : SyncSigWordState n} (hb : HonestBounded mc s) :
    HonestBounded mc (s.onBackdoor sd rounds bq).2 := by
  cases bq with
  | inspectParty _ => exact hb
  | inject _ _ =>
    dsimp only [SyncSigWordState.onBackdoor]
    split_ifs <;> exact hb
  | advanceRound =>
    dsimp only [SyncSigWordState.onBackdoor]
    split_ifs
    · refine ⟨fun _ _ h => by simp at h, fun ch h => ?_⟩
      obtain ⟨p, -, hp⟩ := mem_honestOutboxChains_iff.mp h
      exact hb.1 p ch hp
    · exact hb

private noncomputable def uncappedWordOracle {n : ℕ} (sd : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (q : SyncSigIdealQ n) :
    StateT (SyncSigWordState n) PMF (SyncSigIdealR n) :=
  idealNetOracle (fSyncSigWord n sd rounds) C q

private theorem uncappedWordOracle_inr {n : ℕ} (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (bq : SyncSigBackQ n (List Bool)) (s : SyncSigWordState n) :
    uncappedWordOracle sd rounds C (.inr bq) s =
      PMF.pure (.inr (s.onBackdoor sd rounds bq).1, (s.onBackdoor sd rounds bq).2) :=
  (idealNetOracle_inr (fSyncSigWord n sd rounds) C bq s).trans
    (by simp [fSyncSigWord, StateT.run])

private def fCappedSyncSigWord (n : ℕ) (sd : Fin n) (rounds mc : ℕ) :
    IdealFunctionality n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) where
  State := SyncSigWordState n
  init _ C := pure { corrupt := C }
  onInput i x s := pure (if syncSigInFits mc x = true then s.onInput sd rounds i x else (none, s))
  onBackdoor bq s := pure (cappedBackStep mc sd rounds bq s)

private noncomputable def cappedWordOracle {n : ℕ} (mc : ℕ) (sd : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (q : SyncSigIdealQ n) :
    StateT (SyncSigWordState n) PMF (SyncSigIdealR n) :=
  idealNetOracle (fCappedSyncSigWord n sd rounds mc) C q

private theorem cappedWordOracle_inr {n : ℕ} (mc : ℕ) (sd : Fin n) (rounds : ℕ)
    (C : Finset (Fin n)) (bq : SyncSigBackQ n (List Bool)) (s : SyncSigWordState n) :
    cappedWordOracle mc sd rounds C (.inr bq) s =
      PMF.pure (.inr (cappedBackStep mc sd rounds bq s).1, (cappedBackStep mc sd rounds bq s).2) :=
  (idealNetOracle_inr (fCappedSyncSigWord n sd rounds mc) C bq s).trans
    (by simp [fCappedSyncSigWord, StateT.run])

private def CappedBackSim {n : ℕ} {σ : Type} (mc : ℕ) (sd : Fin n) (rounds : ℕ)
    (proj : σ → SyncSigWordState n) (inv : σ → Prop)
    (o : (q : SyncSigIdealQ n) → StateT σ PMF (SyncSigIdealR n)) : Prop :=
  ∀ (bq : SyncSigBackQ n (List Bool)) (s : σ), inv s →
    ∃ (r : SyncSigBackR n (List Bool)) (s' : σ),
      o (.inr bq) s = PMF.pure (.inr r, s') ∧ inv s' ∧
      proj s' = (cappedBackStep mc sd rounds bq (proj s)).2 ∧
      ((∀ j ch, bq ≠ .inject j ch) → r = (cappedBackStep mc sd rounds bq (proj s)).1)

private def CapOk {n : ℕ} {σ α : Type} (mc : ℕ) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (proj : σ → SyncSigWordState n) (inv : σ → Prop)
    (o : (q : SyncSigIdealQ n) → StateT σ PMF (SyncSigIdealR n))
    (P : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α) (Q : α → Prop) : Prop :=
  ∀ s, inv s →
    (ProbOracleComp.runWith o P s).map (Prod.map id proj) =
        ProbOracleComp.runWith (cappedWordOracle mc sd rounds C) P (proj s) ∧
      ∀ y ∈ (ProbOracleComp.runWith o P s).support, Q y.1 ∧ inv y.2

section CapOk

variable {n mc rounds : ℕ} {sd : Fin n} {C : Finset (Fin n)} {σ : Type}
  {proj : σ → SyncSigWordState n} {inv : σ → Prop}
  {o : (q : SyncSigIdealQ n) → StateT σ PMF (SyncSigIdealR n)}

private theorem CapOk.pure {α : Type} {x : α} {Q : α → Prop} (hx : Q x) :
    CapOk mc sd rounds C proj inv o (pure x) Q := fun _ hs => by
  simp [ProbOracleComp.runWith_pure, hx, hs]

private theorem CapOk.ite {α : Type} {c : Prop} [Decidable c]
    {P₁ P₂ : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α} {Q : α → Prop}
    (h₁ : CapOk mc sd rounds C proj inv o P₁ Q) (h₂ : CapOk mc sd rounds C proj inv o P₂ Q) :
    CapOk mc sd rounds C proj inv o (if c then P₁ else P₂) Q := by
  by_cases hc : c <;> simp [hc, h₁, h₂]

private theorem CapOk.sample {α : Type} (c : ProbComp α) :
    CapOk mc sd rounds C proj inv o (ProbOracleComp.sample c) (fun _ => True) := fun _ hs => by
  simp [ProbOracleComp.runWith_sample, PMF.map_comp, Function.comp_def, hs]

private theorem CapOk.bind {α β : Type}
    {P : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α}
    {K : α → ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) β}
    {Q₁ : α → Prop} {Q₂ : β → Prop}
    (hP : CapOk mc sd rounds C proj inv o P Q₁)
    (hK : ∀ a, Q₁ a → CapOk mc sd rounds C proj inv o (K a) Q₂) :
    CapOk mc sd rounds C proj inv o (P >>= K) Q₂ := fun s hs => by
  obtain ⟨hm, hi⟩ := hP s hs
  simp only [ProbOracleComp.runWith_bind, PMF.map_bind, ← hm, PMF.bind_map,
    PMF.mem_support_bind_iff]
  exact ⟨PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ ha => (hK a (hi _ ha).1 s' (hi _ ha).2).1,
    fun y ⟨⟨a, s'⟩, ha, hy⟩ => (hK a (hi _ ha).1 s' (hi _ ha).2).2 y hy⟩

private theorem CapOk.backdoor (H : CappedBackSim mc sd rounds proj inv o)
    (bq : SyncSigBackQ n (List Bool)) (hne : ∀ j ch, bq ≠ .inject j ch) :
    CapOk mc sd rounds C proj inv o (queryNet (.inr bq)) (fun _ => True) := fun s hs => by
  obtain ⟨r, s', ho, hs', hp, hr⟩ := H bq s hs
  simp [queryNet, ProbOracleComp.runWith_query, ho, cappedWordOracle_inr, hp, hr hne, hs']

private theorem CapOk.poll (H : CappedBackSim mc sd rounds proj inv o) :
    CapOk mc sd rounds C proj inv o (pollSyncSigParties n) (fun _ => True) := by
  have aux : ∀ {t : ℕ} (f : Fin t → ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n))
      (SyncSigPartyView n)), (∀ i, CapOk mc sd rounds C proj inv o (f i) (fun _ => True)) →
      CapOk mc sd rounds C proj inv o (OracleComp.pi f) (fun _ => True) := by
    intro t
    induction t with
    | zero => exact fun _ _ => by simpa [OracleComp.pi_zero] using CapOk.pure trivial
    | succ _ ih =>
      intro f hf
      simp only [OracleComp.pi_succ, ← bind_pure_comp]
      exact (hf 0).bind fun _ _ => (ih _ fun i => hf i.succ).bind fun _ _ => .pure trivial
  refine aux _ fun i => ?_
  rw [← bind_pure_comp]
  exact (CapOk.backdoor H (.inspectParty i) fun _ _ h => by cases h).bind fun _ _ => .pure trivial

private theorem CapOk.inject_then {α : Type} (H : CappedBackSim mc sd rounds proj inv o)
    {K : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α} {Q : α → Prop}
    (hK : CapOk mc sd rounds C proj inv o K Q) :
    ∀ injs : List (Fin n × SyncSigChain n (List Bool)),
      CapOk mc sd rounds C proj inv o
        ((injs.mapM fun p => queryNet (.inr (.inject p.1 p.2))) >>= fun _ => K) Q
  | [] => by simpa [List.mapM_nil] using hK
  | ⟨j, ch⟩ :: ps => fun s hs => by
    obtain ⟨_, s', ho, hs', hp, -⟩ := H (.inject j ch) s hs
    have ih := CapOk.inject_then H hK ps s' hs'
    simp only [List.mapM_cons, bind_assoc, pure_bind, queryNet, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ho, cappedWordOracle_inr, ← hp, PMF.pure_bind]
    simpa only [queryNet, ProbOracleComp.runWith_bind] using ih

private theorem runWith_syncSigSim_cap (H : CappedBackSim mc sd rounds proj inv o)
    (S : WordSignatureScheme) (κ : ℕ) (nq : SyncSigFullNetQ n) (st : SyncSigSimState n) :
    CapOk mc sd rounds C proj inv o
      (((syncSigSim S n sd rounds κ C).handle (.inr nq)).run st)
      (fun r => r.2.keys = st.keys) := by
  rcases nq with ⟨⟨i⟩⟩ | ⟨i, _ | _ | ⟨_, _⟩⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run]
  · exact .ite (.pure rfl) (.pure rfl)
  · exact .ite (.pure rfl) (.pure rfl)
  · exact .ite ((CapOk.poll H).bind fun _ _ => .pure rfl) (.pure rfl)
  · exact .ite (.pure rfl) (.pure rfl)
  · exact .ite (.pure rfl)
      ((CapOk.backdoor H _ fun _ _ h => by cases h).bind fun _ _ => .pure rfl)
  · exact .ite ((CapOk.backdoor H _ fun _ _ h => by cases h).bind fun _ _ =>
      .ite ((CapOk.sample _).bind fun _ _ => .pure rfl) (.pure rfl)) (.pure rfl)
  · exact .pure rfl
  · refine .ite ((CapOk.poll H).bind fun _ _ =>
      .ite (CapOk.inject_then H ?_ _) (.pure rfl)) (.pure rfl)
    exact (CapOk.sample _).bind fun _ _ =>
      (CapOk.backdoor H _ fun _ _ h => by cases h).bind fun _ _ => .pure rfl

end CapOk

private theorem uncappedBackSim {n : ℕ} (mc : ℕ) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n)) :
    CappedBackSim mc sd rounds (capWordState mc) (HonestBounded mc)
      (uncappedWordOracle sd rounds C) := fun bq s hs => by
  refine ⟨_, _, uncappedWordOracle_inr sd rounds C bq s,
    honestBounded_onBackdoor sd rounds bq hs, ?_, ?_⟩ <;> cases bq
  · rfl
  · exact (capWordState_inject mc sd rounds _ _ s).symm
  · exact (congrArg Prod.snd (capWordState_advance mc sd rounds s)).symm
  · exact fun _ => rfl
  · exact fun h => (h _ _ rfl).elim
  · exact fun _ => (congrArg Prod.fst (capWordState_advance mc sd rounds s)).symm

private noncomputable def multiWordOracle {n : ℕ} (rounds : ℕ) (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin n)) (q : RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n)) :
    StateT (MultiSyncSigWordState n) PMF (SyncSigIdealR n) :=
  idealNetOracle (fMultiSyncSigWord n rounds cap msgCap) C q

private def WordFrame {n : ℕ} (k : MultiBCSid n) (s₀ t : MultiSyncSigWordState n) : Prop :=
  t.cap = s₀.cap ∧ t.msgCap = s₀.msgCap ∧ ∀ k' ≠ k, t.getSession k' = s₀.getSession k'

private theorem multiWordBackSim {n : ℕ} (rounds : ℕ) (cap msgCap : ℕ → ℕ)
    (C : Finset (Fin n)) (k : MultiBCSid n) (sF : MultiSyncSigWordState n)
    (hk : k.sid < sF.cap) :
    CappedBackSim sF.msgCap k.sender rounds (fun t => t.getSession k) (WordFrame k sF)
      (fun q => ProbOracleComp.runWith (multiWordOracle rounds cap msgCap C)
        (multiSyncSigLiftQuery k q)) := fun bq t ht => by
  have hq : ProbOracleComp.runWith (multiWordOracle rounds cap msgCap C)
      (multiSyncSigLiftQuery k (.inr bq)) t =
      PMF.pure (.inr (t.onBackdoor rounds (k, bq)).1, (t.onBackdoor rounds (k, bq)).2) :=
    (ProbOracleComp.runWith_query _ _ t).trans <|
      (idealNetOracle_inr (fMultiSyncSigWord n rounds cap msgCap) C (k, bq) t).trans
        (by simp [fMultiSyncSigWord, StateT.run])
  by_cases hf : syncSigBackQFits sF.msgCap bq = true
  · refine ⟨_, _, hq, ?_, ?_, fun _ => ?_⟩ <;>
      simp only [MultiSyncSigWordState.onBackdoor, ht.1, ht.2.1, hk, hf, and_self, ↓reduceIte,
        cappedBackStep, MultiSyncSigWordState.getSession, lookup_upsertAssoc, Option.getD_some]
    exact ⟨rfl, rfl, fun k' hne => by
      simpa [MultiSyncSigWordState.getSession, hne] using ht.2.2 k' hne⟩
  · exact ⟨_, _, hq, by simp [MultiSyncSigWordState.onBackdoor, ht.2.1, hf, cappedBackStep, ht]⟩

private def routeHandler {n : ℕ} (c mc : ℕ) (C : Finset (Fin n)) (q : MExecQ n) :
    ProbOracleComp (SSP.sessionSpec (c * n) (SyncSigExecSpec n)) (MultiSyncSigExecSpec n q) :=
  match q with
  | .inl (i, (k, x)) =>
    if h : i ∉ C ∧ k.sid < c ∧ syncSigInFits mc x = true then
      ProbOracleComp.query (sessIdx k h.2.1, Sum.inl (i, x))
    else pure none
  | .inr (.inl _) => pure (.inl none)
  | .inr (.inr nq) =>
    if h : multiSyncSigNetQFits C c nq = true then
      let p := multiSyncSigFullNetQEquiv n nq
      ProbOracleComp.query (sessIdx p.1 (multiSyncSigNetQFits_sid_lt h), Sum.inr (Sum.inr p.2))
    else pure (.inr (multiSyncSigNetReject nq))

private def mkSessM {n : ℕ} {σ : Type} (s₀ : σ)
    (h : MultiBCSid n → (q : SExecQ n) →
      StateT σ (ProbOracleComp OracleSpec.empty) (SyncSigExecSpec n q))
    (c : ℕ) (j : Fin (c * n)) : Machine OracleSpec.empty (SyncSigExecSpec n) where
  State := σ
  init := pure s₀
  handle := h (sessKey c n j)

private theorem eval_parFin_route_eq {n c mc : ℕ} {σ : Type} (C : Finset (Fin n)) (s₀ : σ)
    (h : MultiBCSid n → (q : SExecQ n) →
      StateT σ (ProbOracleComp OracleSpec.empty) (SyncSigExecSpec n q))
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) :
    ((SSP.parFin (mkSessM s₀ h c)).run (ProbOracleComp.simulate (routeHandler c mc C) P)).eval =
      (ProbOracleComp.runWith
        (liftTabStep c mc C id fun k q s => Machine.closeEval ((h k q).run s))
        P (fun _ => s₀)).map Prod.fst := by
  let L := SSP.parFin (mkSessM s₀ h c)
  let initL : L.State := fun _ => s₀
  have hinit : L.init.eval = PMF.pure initL := ProbComp.eval_pi_pure _
  have hrun : (L.run (ProbOracleComp.simulate (routeHandler c mc C) P)).eval =
      (Machine.closeEval (L.runFrom (ProbOracleComp.simulate (routeHandler c mc C) P) initL)).map
        Prod.fst := by
    rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind]
  refine hrun.trans ((congrArg (PMF.map Prod.fst) ((Machine.closeEval_runFrom L _ initL).trans
    (ProbOracleComp.runWith_simulate _ _ P initL))).trans ?_)
  let oE : (e : Fin (c * n) × SExecQ n) →
      StateT (Fin (c * n) → σ) PMF (SSP.sessionSpec (c * n) (SyncSigExecSpec n) e) :=
    fun e t => Machine.closeEval ((L.handle e).run t)
  have hq : ∀ (j : Fin (c * n)) (sq : SExecQ n) (t : Fin (c * n) → σ),
      oE (j, sq) t = (Machine.closeEval ((h (sessKey c n j) sq).run (t j))).map fun x =>
        (x.1, Function.update t j x.2) := fun j sq t =>
    (congrArg Machine.closeEval (SSP.parFin_handle (mkSessM s₀ h c) j sq t)).trans
      (Machine.closeEval_map _ _)
  have heq : (fun q => ProbOracleComp.runWith oE (routeHandler c mc C q)) =
      liftTabStep c mc C id (fun k q s => Machine.closeEval ((h k q).run s)) :=
    funext fun q => funext fun t => by
      rcases q with ⟨i, k, x⟩ | _ | nq <;> dsimp only [routeHandler, liftTabStep]
      · by_cases hg : i ∉ C ∧ k.sid < c ∧ syncSigInFits mc x = true
        · simp only [dite_eq_left hg, ProbOracleComp.runWith_query, hq, sessKey_sessIdx,
            Option.map_id, id_eq]
        · simp [dite_eq_right hg, ProbOracleComp.runWith_pure]
      · exact ProbOracleComp.runWith_pure _ _ _
      · by_cases hg : multiSyncSigNetQFits C c nq = true
        · simp only [dite_eq_left hg, ProbOracleComp.runWith_query, hq, sessKey_sessIdx]
        · simp [dite_eq_right hg, ProbOracleComp.runWith_pure]
  exact congrArg (fun o => (ProbOracleComp.runWith o P (fun _ => s₀)).map Prod.fst) heq

private def cappedSessHandle {n : ℕ} (S : WordSignatureScheme) (rounds κ mc : ℕ)
    (C : Finset (Fin n)) (k : MultiBCSid n) (q : SExecQ n) :
    StateT (SyncSigSimState n × SyncSigWordState n) (ProbOracleComp OracleSpec.empty)
      (SyncSigExecSpec n q) :=
  (execMachine (fCappedSyncSigWord n k.sender rounds mc).toProtocol
    (syncSigSim (taggedWordSig S k) n k.sender rounds) κ C).handle q

private noncomputable def cappedSessStep {n : ℕ} (S : WordSignatureScheme) (rounds κ mc : ℕ)
    (C : Finset (Fin n)) (k : MultiBCSid n) (q : SExecQ n) :
    StateT (SyncSigSimState n × SyncSigWordState n) PMF (SyncSigExecSpec n q) := fun s =>
  Machine.closeEval ((cappedSessHandle S rounds κ mc C k q).run s)

private theorem cappedSess_inl {n : ℕ} (S : WordSignatureScheme) (rounds κ mc : ℕ)
    (C : Finset (Fin n)) (k : MultiBCSid n) (i : Fin n) (x : SyncSigIn n (List Bool))
    (st : SyncSigSimState n) (w : SyncSigWordState n) :
    cappedSessStep S rounds κ mc C k (.inl (i, x)) (st, w) =
      if i ∉ C ∧ syncSigInFits mc x = true then
        PMF.pure ((w.onInput k.sender rounds i x).1, (st, (w.onInput k.sender rounds i x).2))
      else PMF.pure (none, (st, w)) :=
  (closeEval_execMachine_ideal_inl (fCappedSyncSigWord n k.sender rounds mc)
    (syncSigSim (taggedWordSig S k) n k.sender rounds) κ C i x (st, w)).trans (by
      by_cases hi : i ∈ C <;> by_cases hf : syncSigInFits mc x = true <;>
        simp only [hi, hf, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_and, true_and,
          fCappedSyncSigWord, StateT.run, ProbComp.eval_pure, PMF.pure_map] <;> rfl)

private theorem cappedSess_inr {n : ℕ} (S : WordSignatureScheme) (rounds κ mc : ℕ)
    (C : Finset (Fin n)) (k : MultiBCSid n) (rq : SyncSigRealQ n)
    (st : SyncSigSimState n) (w : SyncSigWordState n) :
    cappedSessStep S rounds κ mc C k (.inr rq) (st, w) =
      (ProbOracleComp.runWith (cappedWordOracle mc k.sender rounds C)
        (((syncSigSim (taggedWordSig S k) n k.sender rounds κ C).handle rq).run st) w).map
        fun u => (u.1.1, (u.1.2, u.2)) :=
  closeEval_execMachine_ideal_inr (fCappedSyncSigWord n k.sender rounds mc)
    (syncSigSim (taggedWordSig S k) n k.sender rounds) κ C rq st w

private theorem cappedSess_inr_of_backSim {n rounds κ mc : ℕ} {σ : Type}
    {S : WordSignatureScheme} {C : Finset (Fin n)} {k : MultiBCSid n}
    {proj : σ → SyncSigWordState n} {inv : σ → Prop}
    {o : (q : SyncSigIdealQ n) → StateT σ PMF (SyncSigIdealR n)}
    (H : CappedBackSim mc k.sender rounds proj inv o)
    (iq : SyncSigFullNetQ n) (st : SyncSigSimState n) (w : σ) (hw : inv w) :
    let ρ : PMF ((SyncSigRealR n × SyncSigSimState n) × σ) :=
      ProbOracleComp.runWith o
        (((syncSigSim (taggedWordSig S k) n k.sender rounds κ C).handle (.inr iq)).run st) w
    ρ.map (fun u => (u.1.1, (u.1.2, proj u.2))) =
        cappedSessStep S rounds κ mc C k (.inr (.inr iq)) (st, proj w) ∧
      ∀ u ∈ ρ.support, u.1.2.keys = st.keys ∧ inv u.2 := by
  obtain ⟨hmap, hinv⟩ := runWith_syncSigSim_cap (C := C) H (taggedWordSig S k) κ iq st w hw
  exact ⟨(PMF.map_comp (Prod.map id proj) _
      (fun u : (SyncSigRealR n × SyncSigSimState n) × SyncSigWordState n =>
        (u.1.1, (u.1.2, u.2)))).symm.trans ((congrArg (PMF.map _) hmap).trans
      (cappedSess_inr S rounds κ mc C k (.inr iq) st (proj w)).symm), hinv⟩

private def filtSessHandler {n : ℕ} (mc : ℕ) (C : Finset (Fin n)) (q : SExecQ n) :
    ProbOracleComp (SyncSigExecSpec n) (SyncSigExecSpec n q) :=
  match q with
  | .inl (i, x) =>
    if i ∉ C ∧ syncSigInFits mc x = true then
      Option.map (filterSyncSigOut mc) <$> ProbOracleComp.query (Sum.inl (i, x))
    else pure none
  | .inr (.inl _) => pure (.inl none)
  | .inr (.inr iq) => ProbOracleComp.query (Sum.inr (Sum.inr iq))

private def eagerSessM {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ) (C : Finset (Fin n))
    (keys : Fin n → SyncSigKeyPair) (k : MultiBCSid n) :
    Machine OracleSpec.empty (SyncSigExecSpec n) where
  State := NetSt n × SyncSigWordState n
  init := pure ({ corrupt := C }, { corrupt := C })
  handle q s :=
    ProbOracleComp.sample (syncSigEagerStep (taggedWordSig S k) k.sender rounds C keys q s.1 s.2)

private def filtEagerHandle {n : ℕ} (S : WordSignatureScheme) (rounds mc : ℕ) (C : Finset (Fin n))
    (keys : Fin n → SyncSigKeyPair) (k : MultiBCSid n) (q : SExecQ n) :
    StateT (NetSt n × SyncSigWordState n) (ProbOracleComp OracleSpec.empty) (SyncSigExecSpec n q) :=
  (eagerSessM S rounds C keys k).runFrom (filtSessHandler mc C q)

private theorem filtEager_closeEval {n : ℕ} (S : WordSignatureScheme) (rounds mc : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) (k : MultiBCSid n) (q : SExecQ n)
    (t : NetSt n × SyncSigWordState n) :
    Machine.closeEval ((filtEagerHandle S rounds mc C keys k q).run t) =
      ProbOracleComp.runWith
        (fun sq s => (syncSigEagerStep (taggedWordSig S k) k.sender rounds C keys sq s.1 s.2).eval)
        (filtSessHandler mc C q) t :=
  (Machine.closeEval_runFrom (eagerSessM S rounds C keys k) _ t).trans <|
    congrArg (fun o => ProbOracleComp.runWith o _ t)
      (funext fun _ => funext fun _ => Machine.closeEval_sample _)

private noncomputable def multiIdealStep {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (q : MExecQ n) :
    StateT (MultiSyncSigSimState S n κ × MultiSyncSigWordState n) PMF
      (MultiSyncSigExecSpec n q) := fun s =>
  Machine.closeEval (((execMachine (fMultiSyncSigWord n rounds cap msgCap).toProtocol
    (multiSyncSigSim S n rounds cap) κ C).handle q).run s)

private theorem multiIdeal_inl {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (sS : MultiSyncSigSimState S n κ)
    (sF : MultiSyncSigWordState n) (i : Fin n) (k : MultiBCSid n) (x : SyncSigIn n (List Bool)) :
    multiIdealStep S rounds cap msgCap κ C (.inl (i, (k, x))) (sS, sF) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else PMF.pure ((sF.onInput rounds i (k, x)).1, (sS, (sF.onInput rounds i (k, x)).2)) :=
  (closeEval_execMachine_ideal_inl (fMultiSyncSigWord n rounds cap msgCap)
    (multiSyncSigSim S n rounds cap) κ C i (k, x) (sS, sF)).trans (by
      by_cases hi : i ∈ C <;>
        simp only [hi, ↓reduceIte, fMultiSyncSigWord, StateT.run, ProbComp.eval_pure,
          PMF.pure_map] <;> rfl)

private theorem multiIdeal_inr {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (sS : MultiSyncSigSimState S n κ)
    (sF : MultiSyncSigWordState n) (rq : MultiSyncSigRealQ n) :
    multiIdealStep S rounds cap msgCap κ C (.inr rq) (sS, sF) =
      (ProbOracleComp.runWith (multiWordOracle rounds cap msgCap C)
        (((multiSyncSigSim S n rounds cap κ C).handle rq).run sS) sF).map
        fun x => (x.1.1, (x.1.2, x.2)) :=
  closeEval_execMachine_ideal_inr (fMultiSyncSigWord n rounds cap msgCap)
    (multiSyncSigSim S n rounds cap) κ C rq sS sF

private theorem ideal_runFrom_eq_capped {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (bk : SyncSigBoundedKeys S n κ)
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) :
    (Machine.closeEval
        ((execMachine (fMultiSyncSigWord n rounds cap msgCap).toProtocol
          (multiSyncSigSim S n rounds cap) κ C).runFrom P
          ({ keys := bk }, MultiSyncSigWordState.init (cap κ) (msgCap κ) C))).map Prod.fst =
      (ProbOracleComp.runWith
        (liftTabStep (cap κ) (msgCap κ) C id (cappedSessStep S rounds κ (msgCap κ) C)) P
        (fun _ => (⟨bk.keys, { corrupt := C }⟩, { corrupt := C }))).map Prod.fst :=
  (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom _ P _)).trans <|
    runWith_eq_liftTab_of_inv C (multiIdealStep S rounds cap msgCap κ C)
      (fun s j => ((⟨bk.keys, s.1.getSession C (sessKey (cap κ) n j)⟩ : SyncSigSimState n),
        s.2.getSession (sessKey (cap κ) n j)))
      (fun s => s.1.keys = bk ∧ s.2.cap = cap κ ∧ s.2.msgCap = msgCap κ) id
      (cappedSessStep S rounds κ (msgCap κ) C)
      (fun ⟨sS, sF⟩ ⟨hks, hc, hmc⟩ i k x hg => by
        dsimp only at hks hc hmc
        refine TabStepOk.of_pure ((multiIdeal_inl S rounds cap msgCap κ C sS sF i k x).trans
            (ite_eq_right hg.1)) ?_ ?_ ?_ <;>
          simp only [MultiSyncSigWordState.onInput, hc, hmc, hg.2.1, hg.2.2, and_self, ↓reduceIte,
            cappedSess_inl, hg.1, not_false_eq_true, PMF.pure_map, Option.map_id, id_eq,
            sessKey_sessIdx, MultiSyncSigWordState.getSession, lookup_upsertAssoc, Option.getD_some]
        · exact ⟨hks, trivial⟩
        · exact fun j' hne => by simp [sessKey_ne_of_ne hg.2.1 hne])
      (fun ⟨sS, sF⟩ ⟨_, hc, hmc⟩ i k x hg => by
        dsimp only at hc hmc
        by_cases hi : i ∈ C
        · simp [multiIdeal_inl, hi]
        · have hnf : ¬ (k.sid < cap κ ∧ syncSigInFits (msgCap κ) x = true) := fun h => hg ⟨hi, h⟩
          simp [multiIdeal_inl, hi, MultiSyncSigWordState.onInput, hc, hmc, hnf])
      (fun ⟨sS, sF⟩ _ pq => by
        simp [multiIdeal_inr, multiSyncSigSim, StateT.run, ProbOracleComp.runWith_pure])
      (fun ⟨sS, sF⟩ ⟨hks, hc, hmc⟩ nq hg => by
        dsimp only at hks hc hmc
        let kp := multiSyncSigFullNetQEquiv n nq
        have hk : kp.1.sid < cap κ := multiSyncSigNetQFits_sid_lt hg
        obtain ⟨hmap, hinv⟩ := cappedSess_inr_of_backSim (S := S) (κ := κ) (C := C)
          (multiWordBackSim rounds cap msgCap C kp.1 sF (hc ▸ hk)) kp.2
          ⟨sS.keys.keys, sS.getSession C kp.1⟩ sF ⟨rfl, rfl, fun _ _ => rfl⟩
        simp only [TabStepOk, multiIdeal_inr, multiSyncSigSim, StateT.run, ite_eq_left hg,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, PMF.map_comp,
          Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, sessKey_sessIdx,
          MultiSyncSigSimState.getSession, lookup_upsertAssoc, ↓reduceIte, Option.getD_some,
          PMF.mem_support_map_iff]
        refine ⟨?_, fun _ ⟨u, hu, h⟩ => h ▸ ⟨⟨hks, (hinv u hu).2.1.trans hc,
          (hinv u hu).2.2.1.trans hmc⟩, fun j' hne => Prod.ext
            (by simp [show sessKey (cap κ) n j' ≠ (multiSyncSigFullNetQEquiv n nq).1 from
              sessKey_ne_of_ne hk hne])
            ((hinv u hu).2.2.2 _ (sessKey_ne_of_ne hk hne))⟩⟩
        refine (PMF.map_congr_on_support _ _
          (fun u : (SyncSigRealR n × SyncSigSimState n) × MultiSyncSigWordState n =>
            (u.1.1, (u.1.2, u.2.getSession kp.1))) fun u hu => ?_).trans (hmap.trans ?_)
        · have hku : u.1.2.keys = bk.keys :=
            (hinv u hu).1.trans (congrArg SyncSigBoundedKeys.keys hks)
          cases h : u.1.2
          simp [← hku, h, kp]
        · simp [hks, hmc, kp, MultiSyncSigSimState.getSession])
      (fun ⟨sS, sF⟩ _ nq hg => by
        simp [multiIdeal_inr, multiSyncSigSim, StateT.run, ite_eq_right hg,
          ProbOracleComp.runWith_pure])
      P ({ keys := bk }, MultiSyncSigWordState.init (cap κ) (msgCap κ) C) ⟨rfl, rfl, rfl⟩

private theorem single_capped_eq_filtLazy {n : ℕ} (S : WordSignatureScheme) (rounds κ mc : ℕ)
    (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair) (k : MultiBCSid n)
    (Q : ProbOracleComp (SyncSigExecSpec n) Bool) :
    (ProbOracleComp.runWith (cappedSessStep S rounds κ mc C k) Q
        (⟨keys, { corrupt := C }⟩, { corrupt := C })).map Prod.fst =
      (Machine.closeEval ((execMachine (fSyncSigWord n k.sender rounds).toProtocol
        (syncSigSim (taggedWordSig S k) n k.sender rounds) κ C).runFrom
        (ProbOracleComp.simulate (filtSessHandler mc C) Q)
        (⟨keys, { corrupt := C }⟩, { corrupt := C }))).map Prod.fst := by
  let ML := execMachine (fSyncSigWord n k.sender rounds).toProtocol
    (syncSigSim (taggedWordSig S k) n k.sender rounds) κ C
  let oL : (q : SExecQ n) → StateT (SyncSigSimState n × SyncSigWordState n) PMF
      (SyncSigExecSpec n q) := fun q s => Machine.closeEval ((ML.handle q).run s)
  let oF := fun q => ProbOracleComp.runWith oL (filtSessHandler mc C q)
  have hstep : ∀ q (s : SyncSigSimState n × SyncSigWordState n), HonestBounded mc s.2 →
      (oF q s).map (fun (a, s') => (a, (s'.1, capWordState mc s'.2))) =
        cappedSessStep S rounds κ mc C k q (s.1, capWordState mc s.2) ∧
      ∀ y ∈ (oF q s).support, HonestBounded mc y.2.2 := fun q ⟨st, w⟩ hw => by
    rcases q with ⟨i, x⟩ | _ | iq
    · by_cases hg : i ∉ C ∧ syncSigInFits mc x = true
      · have hq : oL (.inl (i, x)) (st, w) =
            PMF.pure ((w.onInput k.sender rounds i x).1, (st, (w.onInput k.sender rounds i x).2)) :=
          (closeEval_execMachine_ideal_inl_of_notMem (fSyncSigWord n k.sender rounds)
            (syncSigSim (taggedWordSig S k) n k.sender rounds) κ hg.1 x (st, w)).trans (by
              simp only [fSyncSigWord, StateT.run, ProbComp.eval_pure, PMF.pure_map]
              rfl)
        simp [oF, filtSessHandler, hg, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hq,
          cappedSess_inl, capWordState_onInput k.sender rounds i x hg.2 hw,
          honestBounded_onInput k.sender rounds i x hg.2 hw]
      · simp [oF, filtSessHandler, hg, ProbOracleComp.runWith_pure, cappedSess_inl, hw]
    · simp [oF, filtSessHandler, ProbOracleComp.runWith_pure, cappedSess_inr, syncSigSim,
        StateT.run, hw]
    · obtain ⟨hmap, hinv⟩ := cappedSess_inr_of_backSim (S := S) (κ := κ) (C := C)
        (uncappedBackSim mc k.sender rounds C) iq st w hw
      have hq : oF (.inr (.inr iq)) (st, w) =
          (ProbOracleComp.runWith (uncappedWordOracle k.sender rounds C)
            (((syncSigSim (taggedWordSig S k) n k.sender rounds κ C).handle (.inr iq)).run st)
            w : PMF ((SyncSigRealR n × SyncSigSimState n) × SyncSigWordState n)).map
            fun u => (u.1.1, (u.1.2, u.2)) :=
        (ProbOracleComp.runWith_query oL _ _).trans (closeEval_execMachine_ideal_inr
          (fSyncSigWord n k.sender rounds) (syncSigSim (taggedWordSig S k) n k.sender rounds)
          κ C (.inr iq) st w)
      exact ⟨(congrArg (PMF.map _) hq).trans ((PMF.map_comp _ _ _).trans hmap),
        fun _ hy => let ⟨u, hu, h⟩ := (PMF.mem_support_map_iff _ _ _).mp (hq ▸ hy)
          h ▸ (hinv u hu).2⟩
  have hsim := ProbOracleComp.runWith_map_fst_of_invariant oF (cappedSessStep S rounds κ mc C k)
    (fun s => (s.1, capWordState mc s.2)) (fun s => HonestBounded mc s.2)
    (fun q s hs a s' hm => (hstep q s hs).2 (a, s') hm) (fun q s hs => (hstep q s hs).1) Q
    (⟨keys, { corrupt := C }⟩, { corrupt := C })
    ⟨fun _ _ h => by simp at h, fun _ h => by simp at h⟩
  rw [show capWordState mc ({ corrupt := C } : SyncSigWordState n) = { corrupt := C } by
    simp [capWordState]] at hsim
  exact hsim.symm.trans (congrArg (PMF.map Prod.fst)
    ((ProbOracleComp.runWith_simulate oL (filtSessHandler mc C) Q _).symm.trans
      (Machine.closeEval_runFrom ML _ _).symm))

/-- Ideal-world execution of `DolevStrong.fMultiSyncSigWord` with `multiSyncSigSim` equals running
`multiSyncSigIdealStep` over `sampleHonestKeys` for arbitrary `cap, msgCap : ℕ → ℕ` (`#1212`,
`#10521`; static-corruption, pull-based UC model, not ITM UC). -/
theorem eval_exec_multiSyncSigIdeal_eq_joint {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n)) (z : List Bool) :
    (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (multiSyncSigSim S n rounds cap) C Z κ z).eval =
      (sampleHonestKeys S n κ C).eval.bind fun keys =>
        (ProbOracleComp.runWith (multiSyncSigIdealStep S rounds (cap κ) (msgCap κ) C keys)
          (Z κ z) (multiSyncSigJointInit C)).map Prod.fst := by
  let M := execMachine (fMultiSyncSigWord n rounds cap msgCap).toProtocol
    (multiSyncSigSim S n rounds cap) κ C
  refine eval_run_of_boundedKeys M
    (fun bk => ({ keys := bk }, MultiSyncSigWordState.init (cap κ) (msgCap κ) C))
    (by simp [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fMultiSyncSigWord, multiSyncSigSim]) (Z κ z) _ fun bk => ?_
  let hC := cappedSessHandle S rounds κ (msgCap κ) C
  let hE := filtEagerHandle S rounds (msgCap κ) C bk.keys
  let L := mkSessM (⟨bk.keys, { corrupt := C }⟩, { corrupt := C }) hC (cap κ)
  let E := mkSessM ({ corrupt := C }, { corrupt := C }) hE (cap κ)
  let Q := ProbOracleComp.simulate (routeHandler (cap κ) (msgCap κ) C) (Z κ z)
  have hhyb : ((SSP.parFin L).run Q).eval = ((SSP.parFin E).run Q).eval :=
    Game.advantage_eq_zero_iff.mp <| le_antisymm
      ((SSP.advantage_parFin_le_sum L E Q).trans_eq <| Finset.sum_eq_zero fun j _ =>
        Game.advantage_eq_zero_iff.mpr <| by
          let k := sessKey (cap κ) n j
          rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
          simp only [L, E, mkSessM, ProbComp.eval_pure, PMF.pure_bind]
          rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
          exact (single_capped_eq_filtLazy S rounds κ (msgCap κ) C bk.keys k _).trans <|
            (eval_runFrom_fSyncSigWord_syncSigSim (taggedWordSig S k) k.sender rounds κ C bk.keys
              _).trans ((congrArg (PMF.map Prod.fst)
                (ProbOracleComp.runWith_simulate _ _ _ _)).trans
              (congrArg (fun o => (ProbOracleComp.runWith o _ _).map Prod.fst) (funext fun q =>
                funext fun t => (filtEager_closeEval S rounds (msgCap κ) C bk.keys k q t).symm))))
      zero_le
  exact (ideal_runFrom_eq_capped S rounds cap msgCap κ C bk (Z κ z)).trans <|
    (eval_parFin_route_eq C _ hC (Z κ z)).symm.trans <| hhyb.trans <|
    (eval_parFin_route_eq C _ hE (Z κ z)).trans <|
    (runWith_liftJoint_eq_liftTab C id
      (fun k => syncSigIdealStep (taggedWordSig S k) k.sender rounds C bk.keys)
      (fun k q s => Machine.closeEval ((hE k q).run s)) (fun sk => (sk.net, sk.ideal))
      (fun i k x sk hi hf => (PMF.map_comp _ _ _).trans <| Eq.symm <|
        (congrArg (PMF.map _) (filtEager_closeEval S rounds (msgCap κ) C bk.keys k (.inl (i, x))
          (sk.net, sk.ideal))).trans <| by
          simp only [filtSessHandler, hi, hf, not_false_eq_true, and_self, ↓reduceIte,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, Option.map_id, id_eq,
            PMF.map_comp, Function.comp_def, Prod.map_fst, Prod.map_snd])
      (fun k iq sk => (PMF.map_comp _ _ _).trans <| (PMF.map_id _).trans <|
        ((filtEager_closeEval S rounds (msgCap κ) C bk.keys k (.inr (.inr iq))
          (sk.net, sk.ideal)).trans (ProbOracleComp.runWith_query _ _ _)).symm) (Z κ z)).symm

/-! ### Multi-session identical-until-bad coupling and exact `0`-error endpoints -/

private def MultiJointGood {n : ℕ} (S : WordSignatureScheme) (C : Finset (Fin n))
    (keys : Fin n → SyncSigKeyPair) (s : MultiSyncSigJointState n) : Prop :=
  ∀ k, SyncSigJointGood (taggedWordSig S k) k.sender C keys (s.sessions k) ∧
    (s.sessions k).latch = none

private theorem mem_support_liftJointStep {n cap msgCap : ℕ} {C : Finset (Fin n)} {sub}
    {q : MExecQ n} {s s' : MultiSyncSigJointState n} {a : MultiSyncSigExecSpec n q}
    (hm : (a, s') ∈ (multiSyncSigLiftJointStep cap msgCap C sub q s).support) :
    s' = s ∨ ∃ (k : MultiBCSid n) (sq : SExecQ n) (r : SyncSigExecSpec n sq)
      (sk' : SyncSigJointState n),
      (r, sk') ∈ (sub k sq (s.sessions k)).support ∧ s' = s.updateSession k sk' := by
  rcases q with ⟨_, k, _⟩ | _ | _ <;> dsimp only [multiSyncSigLiftJointStep] at hm <;>
    try split_ifs at hm
  · obtain ⟨⟨r, sk'⟩, hr, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    exact Or.inr ⟨k, _, r, sk', hr, (Prod.mk.inj heq).2.symm⟩
  · exact Or.inl (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2
  · exact Or.inl (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2
  · obtain ⟨⟨r, sk'⟩, hr, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    exact Or.inr ⟨_, _, r, sk', hr, (Prod.mk.inj heq).2.symm⟩
  · exact Or.inl (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2

private theorem multiRealStep_preserves_good {n rounds cap msgCap κ : ℕ} {S : WordSignatureScheme}
    {C : Finset (Fin n)} {keys : Fin n → SyncSigKeyPair} (hk : SyncSigKeysOk S κ C keys)
    (q : MExecQ n) (s : MultiSyncSigJointState n) (hg : MultiJointGood S C keys s)
    (hl : ¬ s.latch.isSome = true) (a : MultiSyncSigExecSpec n q) (s' : MultiSyncSigJointState n)
    (hm : (a, s') ∈ (multiSyncSigRealStep S rounds cap msgCap C keys q s).support)
    (hl' : ¬ s'.latch.isSome = true) : MultiJointGood S C keys s' := by
  rcases mem_support_liftJointStep hm with rfl | ⟨k, sq, r, sk', hr, rfl⟩
  · exact hg
  · have hln : s.latch = none := Option.not_isSome_iff_eq_none.mp hl
    have hskl : sk'.latch = none := by
      cases h : sk'.latch with
      | none => rfl
      | some fg => simp [MultiSyncSigJointState.updateSession, hln, h] at hl'
    intro k'
    rcases eq_or_ne k' k with rfl | hne
    · refine ⟨?_, by simp [MultiSyncSigJointState.updateSession, hskl]⟩
      simpa [MultiSyncSigJointState.updateSession] using
        syncSigRealStep_preserves_good (S := taggedWordSig S k') hk sq (s.sessions k')
          (hg k').1 (by simp [(hg k').2]) r sk' hr (by simp [hskl])
    · simpa [MultiSyncSigJointState.updateSession, hne] using hg k'

/-- **Multi-session identical-until-bad coupling (`#1212`, `#10521`; no EUF-CMA forger or
`EmulatesOn` proved here, and no equivalence with ITM UC).** For every supported shared honest key
table `keys`, `multiSyncSigRealStep` and `multiSyncSigIdealStep` are statistically close within the
global forgery-latch probability of `multiSyncSigFrozenStep`, with no `cap` factor. -/
theorem closeTo_multiSyncSigReal_ideal {n rounds cap msgCap κ : ℕ} {S : WordSignatureScheme}
    {C : Finset (Fin n)} {keys : Fin n → SyncSigKeyPair} (hk : SyncSigKeysOk S κ C keys)
    (P : ProbOracleComp (MultiSyncSigExecSpec n) Bool) :
    CloseTo
      ((ProbOracleComp.runWith (multiSyncSigRealStep S rounds cap msgCap C keys) P
        (multiSyncSigJointInit C)).map Prod.fst)
      ((ProbOracleComp.runWith (multiSyncSigIdealStep S rounds cap msgCap C keys) P
        (multiSyncSigJointInit C)).map Prod.fst)
      ((ProbOracleComp.runWith (multiSyncSigFrozenStep S rounds cap msgCap C keys) P
        (multiSyncSigJointInit C)).toOuterMeasure {x | x.2.latch.isSome = true}) := by
  have hi₀ : MultiJointGood S C keys (multiSyncSigJointInit C) := fun k =>
    ⟨SyncSigJointGood.init (taggedWordSig S k) k.sender C keys, rfl⟩
  have habs : ∀ q s, s.latch.isSome = true →
      ∀ x ∈ (multiSyncSigRealStep S rounds cap msgCap C keys q s).support,
        x.2.latch.isSome = true := fun q s hs ⟨_, s'⟩ hx => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hs
    rcases mem_support_liftJointStep hx with rfl | ⟨_, _, _, _, -, rfl⟩
    · exact hs
    · simp [MultiSyncSigJointState.updateSession, hl]
  have hiub := (⟨fun _ s (hs : ¬ s.latch.isSome = true) _ _ _ => by
      simp [multiSyncSigFrozenStep, hs],
    habs, fun _ s (hs : s.latch.isSome = true) _ hx =>
      (PMF.mem_support_pure_iff _ _).mp (by simpa [multiSyncSigFrozenStep, hs] using hx) ▸ hs⟩ :
    OracleComp.IdenticalUntilBad (multiSyncSigRealStep S rounds cap msgCap C keys)
      (multiSyncSigFrozenStep S rounds cap msgCap C keys)
      (fun s => s.latch.isSome = true)).probOracleComp
  rw [← hiub.bad_eq P (multiSyncSigJointInit C)]
  refine (ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (multiSyncSigRealStep S rounds cap msgCap C keys)
    (multiSyncSigIdealStep S rounds cap msgCap C keys) (MultiJointGood S C keys)
    (fun s => s.latch.isSome = true) (multiRealStep_preserves_good hk) habs
    (fun q s hg _ _ _ _ => ?_) P hi₀ (by simp [multiSyncSigJointInit])).map Prod.fst
  rcases q with ⟨_, k, _⟩ | _ | _ <;>
    dsimp only [multiSyncSigRealStep, multiSyncSigIdealStep, multiSyncSigLiftJointStep] <;>
    split_ifs <;> simp only [syncSigRealStep_eq_syncSigIdealStep (hg _).1]

private theorem eval_exec_of_no_forgery {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (hno : ∀ (keys : Fin n → SyncSigKeyPair) (k : MultiBCSid n) (sk : SyncSigJointState n),
      SyncSigJointGood (taggedWordSig S k) k.sender C keys sk →
      findSyncSigForgery (taggedWordSig S k) k.sender C sk.net.pks sk.net.currentRound
        sk.signed sk.net.injected = none)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiSyncSigProtocol S n rounds cap msgCap) A C Z κ z).eval =
      (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim, eval_exec_multiSyncSigReal_eq_joint,
    eval_exec_multiSyncSigIdeal_eq_joint]
  refine PMF.bind_congr_on_support _ _ _ fun keys hk => eq_of_closeTo_zero ?_
  have hok := syncSigKeysOk_of_mem_support hk
  have hzero : (ProbOracleComp.runWith
      (multiSyncSigFrozenStep S rounds (cap κ) (msgCap κ) C keys)
      (absorbAdversary C A Z κ z) (multiSyncSigJointInit C)).toOuterMeasure
      {x | x.2.latch.isSome = true} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun ⟨a, s⟩ hsupp hl => ?_
    have hinv := ProbOracleComp.runWith_invariant
      (multiSyncSigFrozenStep S rounds (cap κ) (msgCap κ) C keys)
      (fun st => MultiJointGood S C keys st ∧ st.latch = none)
      (fun q st ⟨hg, hln⟩ r st' hm => by
        simp only [multiSyncSigFrozenStep, hln, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at hm
        have hln' : st'.latch = none := by
          rcases mem_support_liftJointStep hm with rfl | ⟨k, sq, _, sk', hr, rfl⟩
          · exact hln
          · obtain ⟨_, -, hsk⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
            rw [← (Prod.mk.inj hsk).2]
            have hnf := hno keys k (st.sessions k) (hg k).1
            have hnl : syncSigNextLatch (taggedWordSig S k) k.sender rounds C sq
                (st.sessions k).net (st.sessions k).signed (st.sessions k).latch = none := by
              rcases sq with _ | _ | (_ | _ | (_ | _ | _ | _)) <;>
                simp [syncSigNextLatch, (hg k).2, hnf]
            simp [MultiSyncSigJointState.updateSession, hln, hnl]
        exact ⟨multiRealStep_preserves_good hok q st hg (by simp [hln]) r st' hm
          (by simp [hln']), hln'⟩)
      _ (multiSyncSigJointInit C)
      ⟨fun k => ⟨SyncSigJointGood.init _ _ _ _, rfl⟩, rfl⟩ a s hsupp
    simp [hinv.2] at hl
  exact hzero ▸ closeTo_multiSyncSigReal_ideal hok (absorbAdversary C A Z κ z)

/-- **Exact `0`-error endpoint at `C = ∅` (`#1212`, `#5293`, `#10521`; does not prove general
`EmulatesOn` for `∅ ⊂ C ⊂ univ`, and claims no equivalence with ITM UC).** When no party is
corrupted, `fMultiSyncNet` rejects all adversary injections in every session, so
`multiSyncSigProtocol` matches `DolevStrong.fMultiSyncSigWord` with `compSim (multiSyncSigSim ...)
A` identically for every adversary, environment, `cap`, and `msgCap` (without `S.EUFCMA` or
`IsPPT`). -/
theorem eval_exec_multiSyncSigProtocol_of_empty {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiSyncSigProtocol S n rounds cap msgCap) A ∅ Z κ z).eval =
      (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) ∅ Z κ z).eval :=
  eval_exec_of_no_forgery S rounds cap msgCap ∅ (fun _ _ _ hg => by
    cases hf : findSyncSigForgery _ _ _ _ _ _ _ with
    | none => rfl
    | some fg =>
      obtain ⟨-, -, -, j, sc, hsc, -⟩ := findSyncSigForgery_eq_some hf
      simp [hg.emptyNoInj rfl j] at hsc) A Z κ z

/-- **Exact `0`-error endpoint at `C = Finset.univ` (`#1212`, `#5293`, `#10521`; does not prove
general `EmulatesOn` for `∅ ⊂ C ⊂ univ`, and claims no equivalence with ITM UC).** When every party
is corrupted, no honest signer exists to forge against, so `multiSyncSigProtocol` matches
`DolevStrong.fMultiSyncSigWord` with `compSim (multiSyncSigSim ...) A` identically for every
adversary, environment, `cap`, and `msgCap` (without `S.EUFCMA` or `IsPPT`). -/
theorem eval_exec_multiSyncSigProtocol_of_univ {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR)
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiSyncSigProtocol S n rounds cap msgCap) A Finset.univ Z κ z).eval =
      (exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
        (compSim (multiSyncSigSim S n rounds cap) A) Finset.univ Z κ z).eval :=
  eval_exec_of_no_forgery S rounds cap msgCap Finset.univ (fun _ _ _ _ => by
    cases hf : findSyncSigForgery _ _ _ _ _ _ _ with
    | none => rfl
    | some fg => exact absurd (Finset.mem_univ fg.signer) (findSyncSigForgery_eq_some hf).1)
    A Z κ z

end Cslib.Crypto.Protocols.UC

end
