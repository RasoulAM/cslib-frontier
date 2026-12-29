/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordRealize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for `multiSyncSigProtocol`

Intermediate step toward `#1212`, advancing `#10521` (and still subject to `#5293`; see the model
boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordRealize.lean`, the
multi-session, shared-key signature protocol `multiSyncSigProtocol S n rounds cap msgCap` (over
`fMultiSyncNet n rounds cap (SyncSignedChain n)`) emulates
`DolevStrong.fMultiSyncSigWord n rounds cap msgCap` under `WordSignatureScheme.EUFCMA` into the
uncapped target profile `multiSyncSigTarget n Q R`. Because `multiSyncSigTarget` imposes no
`Computational.ExecCap` (`Computational.AdversaryCap` or `Computational.ProtocolCap`) on
untruncated `exec`, it does not exclude environment–simulator echo-doubling interactions on
unbounded control ports and does not supply `Computational.Witness.isPPT_ideal_exec` (`#10521`).

Mirroring `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/ExecCut.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiExecCut.lean`, this module adds:

* the simulator-independent (and scheme-, round-, `cap`-, and `msgCap`-independent) source profile
  `multiSyncSigExecCutSource`, requiring `SteadyAdversaryAdmissible` on adversaries and
  `HasPolyRequestCost` on environments;
* the `Computational.Profile.execCut`-hardened ideal target profile `multiSyncSigExecCutTarget`
  over `DolevStrong.fMultiSyncSigWord n rounds cap msgCap`;
* **cap-hypothesis-free** `Computational.ProtocolCap` and `Computational.ExecCap` theorems
  (`protocolCap_fMultiSyncSigWord_of_cost`, `protocolCap_multiSyncSigProtocol_of_cost`,
  `execCap_multiSyncSigProtocol_of_cost`, `execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost`, and
  `execCap_fMultiSyncSigWord_compSim_multiSyncSigSim_of_cost`) holding for **arbitrary**
  `cap, msgCap : ℕ → ℕ` — requiring neither `ComputableInPolyTime` nor `PolynomiallyBounded` on
  `cap` or `msgCap`, nor `S.EUFCMA`, `Environment.IsPPT`, or `SteadyAdversaryAdmissible` (only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A`);
* `Computational.Profile.execCut`-hardened dummy and admissible-adversary `Computational.Witness`
  and `Computational.EmulatesOn` theorems under `S.EUFCMA` (for `cap, msgCap` computable in
  polynomial time from unary `κ` to binary `encNat`, without `PolynomiallyBounded`);
* uniform closed strict-PPT output-law theorems (`IsPPT encBool`) for untruncated ideal
  (`isPPT_ideal_exec_multiSyncSig_execCut`) and real (`isPPT_real_exec_multiSyncSig_execCut`)
  executions, without assuming `S.EUFCMA` or `SteadyAdversaryAdmissible` (absorbing `A` into `Z`
  along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `isPPT_exec_of_reachable`).

## Proof structure

* **Injection-buffer potential and request-cost transport:** `MultiSyncSigSimState.injectedSize`
  sums the single-session `SyncSigSimState.injectedSize` across active association-list entries.
  Combining `isCostBounded_syncSigSim`, `OracleComp.IsCostBounded.mul_of_le`, and
  `ProbOracleComp.isCostBounded_simulate` bounds one activation's outgoing `requestCost` in terms
  of `st.injectedSize` and the incoming query length (`isCostBounded_multiSyncSigSim`), while
  `injectedSize_syncSigSim_step_le` bounds per-activation growth by twice the incoming request cost
  (`injectedSize_multiSyncSigSim_step_le`). Gating queries exceeding `Z`'s total cost budget `B`
  lets `isCostBounded_absorbAdversary_of_growth` transport `HasPolyRequestCost` through
  `absorbAdversary C (multiSyncSigSim ...)` for arbitrary `cap`.
* **Cap-independent `ProtocolCap` and `AdversaryCap`:** neither `fMultiSyncSigWord`,
  `multiSyncSigProtocol`, nor `multiSyncSigSim` echoes `cap` or `msgCap` in replies, and rejected
  calls return constant-size replies while `filterSyncSigOut` only shrinks honest inbox replies.
  Summing the single-session `fSyncSigWord_exists_stepPolyBounded` state length yields
  `protocolCap_fMultiSyncSigWord_of_cost`. Summing the key-tagged `encSyncSigSimPadded` state
  length (via `keyTaggedWordSig`, `syncSigProtocolStep_keyTagged_inl`,
  `syncSigProtocolStep_keyTagged_inr`, `exists_mem_support_syncSigSim_keyTagged`,
  `length_syncSigProtocolStep_le`, `length_syncSigSim_handle_le`, and the single-activation
  `IsOraclePPTOn` output-length bounds from `Certificates.lean`) yields
  `protocolCap_multiSyncSigProtocol_of_cost`, `AdversaryCap` for `multiSyncSigSim`, and (via
  `repliesFitOn_compSim_of_pot`) `AdversaryCap` for `compSim (multiSyncSigSim ...) A` without
  `SteadyAdversaryAdmissible`, `ComputableInPolyTime`, or `PolynomiallyBounded` on `cap`/`msgCap`.

## Scope and model boundary (`#1212`, `#5293`, `#10521`)

Every statement lives in this library's fixed-party, multi-session, static-corruption, pull-based,
adversary-scheduled, uniform strict-PPT word-port UC model over the opaque-packet synchronous
channel and per-session round-`0` rogue-key-capable PKI `fMultiSyncNet n rounds cap
(SyncSignedChain n)`. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Why `Computational.BoundedEmulation` is not proved (`#5293`, `#10521`):**
  `Computational.BoundedEmulation` quantifies over all strict-PPT adversaries and all
  `Profile.execCut`-admitted environments (without `SteadyAdversaryAdmissible` or
  `HasPolyRequestCost`). Because `multiSyncSigSim` stores and later echoes arbitrary-length
  corrupted public keys and buffered packets (it is not `Machine.IsReplyBounded`, even at
  `cap = 1, msgCap = 0`), `isPPT_compSim_multiSyncSigSim` requires `SteadyAdversaryAdmissible` on
  `A` for target eligibility in `Witness` and `EmulatesOn`, and `multiSyncSigExecCutSource`
  requires `HasPolyRequestCost` on `Z` (excluding environments whose outgoing request lengths grow
  with untruncated replies, such as echo-doubling or verbatim `inspectKey`-forwarding). Full
  `Computational.BoundedEmulation` and unrestricted `Computational.Realizes` therefore remain open
  under `#5293` and `#10521`, matching
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/ExecCut.lean` and
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiExecCut.lean`.
* **Fixed `(n, rounds)` and exponential padding (`#1212`):** `n ≥ 1` and `rounds : ℕ` are fixed
  constants, not functions of `κ`; the underlying potential-padding factor is exponential in
  `n * rounds`. Composing `multiSyncSigProtocol` underneath `DolevStrong.multiDSHybrid` remains
  outside this module under `#1212`.
* **Hardness assumption and closed execution laws:** `S.EUFCMA` is assumed only in the `Witness`
  and `EmulatesOn` theorems. The `ProtocolCap`, `ExecCap`, and closed `IsPPT` theorems are
  unconditional (no `S.EUFCMA` and no `SteadyAdversaryAdmissible`). `Computational.Close`
  quantifies over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiSyncSigExecCutSource`: simulator-independent
  `HasPolyRequestCost` source profile for `multiSyncSigProtocol`.
* `Cslib.Crypto.Protocols.UC.multiSyncSigExecCutTarget`: `Computational.Profile.execCut`-hardened
  ideal target profile over `DolevStrong.fMultiSyncSigWord`.
* `Cslib.Crypto.Protocols.UC.MultiSyncSigSimState.injectedSize`: summed encoded length of packets
  buffered in `SyncNetState.injected` across all active sessions of `multiSyncSigSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.multiSyncSigExecCutSource_eligible_dummy`: eligibility of
  `dummyAdversary` for `multiSyncSigExecCutSource`.
* `Cslib.Crypto.Protocols.UC.isCostBounded_multiSyncSigSim`,
  `Cslib.Crypto.Protocols.UC.injectedSize_multiSyncSigSim_step_le`: per-activation outgoing request
  cost and injection-buffer potential growth of `multiSyncSigSim`.
* `Cslib.Crypto.Protocols.UC.exists_multiSyncSigProtocol_sessionBounds`: cap-hypothesis-free
  per-session additive reply-length and state-growth bounds for `multiSyncSigProtocol` behind
  `corruptRouter`.
* `Cslib.Crypto.Protocols.UC.protocolCap_fMultiSyncSigWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.protocolCap_multiSyncSigProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_multiSyncSigProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fMultiSyncSigWord_compSim_multiSyncSigSim_of_cost`:
  cap-hypothesis-free `ProtocolCap` and `ExecCap` theorems under `HasPolyRequestCost` (arbitrary
  `cap, msgCap : ℕ → ℕ`, no `S.EUFCMA`, no `SteadyAdversaryAdmissible`).
* `Cslib.Crypto.Protocols.UC.multiSyncSig_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.multiSyncSig_emulatesOn_execCut_admissible`:
  `Computational.Profile.execCut`-hardened witnesses and emulation of
  `DolevStrong.fMultiSyncSigWord` under `WordSignatureScheme.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_multiSyncSig_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_multiSyncSig_execCut`: uniform closed strict-PPT output
  laws for untruncated ideal and real executions (no `S.EUFCMA` or `SteadyAdversaryAdmissible`).

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signatures from EUF-CMA (background; original multi-session model here).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4: UC framework
  and polynomial-time context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open Cslib.ForMathlib.List
  (upsertAssoc lookup_upsertAssoc assocWeightSum assocWeightSum_getD_le
    assocWeightSum_upsertAssoc_le)
open DolevStrong
  (MultiSyncSigIn MultiSyncSigBackQ MultiSyncSigWordState multiSyncSigInPort multiSyncSigPartyPort
    multiSyncSigBackPort multiSyncSigIdealNetPort fMultiSyncSigWord fMultiSyncSigWord_isPPT
    syncSigBackReject)

/-! ### Execution-capped source and ideal target profiles -/

/-- Library construction (no cited definition): simulator-independent (and scheme-, round-, `cap`-,
and `msgCap`-independent) execution-capped source profile for `multiSyncSigProtocol` over control
port `control` (`#1212`, `#5293`, `#10521`). Shares `multiSyncSigRealNetPort n` and
`SteadyAdversaryAdmissible` with `multiSyncSigSource`, imposes no restriction on the static
corruption set `C : Finset (Fin n)`, and requires `HasPolyRequestCost` on every admitted
environment. -/
@[expose] def multiSyncSigExecCutSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R where
  network := multiSyncSigRealNetPort n
  adversary A := SteadyAdversaryAdmissible (multiSyncSigRealNetPort n) control A
  tester _ _ Z := HasPolyRequestCost (multiSyncSigPartyPort n) control Z

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).toProtocol` over control
port `control` (`#1212`, `#10521`). Enforces full ideal-side `Computational.ExecCap`
(`Computational.AdversaryCap` and `Computational.ProtocolCap`) on every admitted test, supplying
the premise of `Computational.Witness.isPPT_ideal_exec` together with `fMultiSyncSigWord_isPPT`. -/
@[expose] def multiSyncSigExecCutTarget (n : ℕ) [NeZero n] (rounds : ℕ) (cap msgCap : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (multiSyncSigPartyPort n) (multiSyncSigBackPort n) control
    (fMultiSyncSigWord n rounds cap msgCap).toProtocol

/-- `dummyAdversary` is eligible for `multiSyncSigExecCutSource` over `multiSyncSigRealNetPort n`,
without fixing a signature scheme, round count, `cap`, or `msgCap`. -/
theorem multiSyncSigExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (multiSyncSigExecCutSource n (multiSyncSigRealNetPort n)).Eligible (multiSyncSigRealNetPort n)
      (dummyAdversary n (MultiSyncSigRealQ n) (SyncSigRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiSyncSigRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiSyncSigRealNetPort n)⟩

/-! ### Shared reachable-reply helpers -/

private theorem repliesFitOn_of_pot {ιI ιE α σ : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    {b B G Smax L : ℕ} (inv : M.State → Prop) (pot : M.State → ℕ)
    (hstep : ∀ q s (y : E q × M.State), inv s → pot s ≤ Smax → (iE.request q).length + 1 ≤ B →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) →
      inv y.2 ∧ (iE.reply q y.1).length ≤ L ∧ pot y.2 ≤ pot s + G)
    (oracle : iI.Channel × List Bool → StateT σ PMF (List Bool))
    {prog : ProbOracleComp E α} {k : ℕ} (hk : OracleComp.IsCostBounded iE.requestCost prog k) :
    ∀ (s : M.State) (sO : σ), k ≤ B → inv s → pot s + k * G ≤ Smax →
      RepliesFitOn M iI iE b L oracle prog s sO := by
  induction hk with
  | pure a _ => exact fun s sO _ _ _ => .pure a s sO
  | liftBind op cont k _ ih =>
    intro s sO hkB hi hs
    rcases op with _ | q
    · exact .coin fun a => ih a s sO hkB hi hs
    · have hqB : k + ((iE.request q).length + 1) ≤ B := hkB
      have hs' : pot s + (k + ((iE.request q).length + 1)) * G ≤ Smax := hs
      have hmul : k * G + G ≤ (k + ((iE.request q).length + 1)) * G := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right G (by omega)
      refine .query (fun x hx =>
        (hstep q s x.1 hi (by omega) (by omega)
          (ProbOracleComp.mem_support_of_mem oracle hx)).2.1) fun x hx => ?_
      obtain ⟨hi', -, hp'⟩ := hstep q s x.1 hi (by omega) (by omega)
        (ProbOracleComp.mem_support_of_mem oracle hx)
      exact ih x.1.1 x.1.2 x.2 (by omega) hi' (by omega)

/-! ### Injection-buffer potential and request-cost transport for `multiSyncSigSim` -/

/-- Library definition (no cited definition): summed encoded length of the packets that
`multiSyncSigSim` buffers in `SyncNetState.injected` across all active sessions until each session's
next `advanceRound`. Bounds the outgoing request cost of one simulator activation
(`isCostBounded_multiSyncSigSim`). -/
@[expose] def MultiSyncSigSimState.injectedSize {S : WordSignatureScheme} {n κ : ℕ}
    (st : MultiSyncSigSimState S n κ) : ℕ :=
  (st.sessions.map fun e => ∑ j : Fin n, (encSignedChainSet n (e.2.injected j)).length).sum

private theorem length_multiSyncSigLiftIdealQ_le {n : ℕ} [NeZero n] (k : MultiBCSid n)
    (q : SyncSigIdealQ n) :
    ((multiSyncSigIdealNetPort n).query (multiSyncSigLiftIdealQ k q)).length ≤
      ((syncSigIdealNetPort n).query q).length + 2 * (encMultiBCSid n k).length + 1 := by
  rcases q with ⟨i, x⟩ | bq
  · change (encProd (encFinEnum (Fin n))
        (encProd (encMultiBCSid n) (syncSigInPort n).query) (i, (k, x))).length + 1 ≤
      (encProd (encFinEnum (Fin n)) (syncSigInPort n).query (i, x)).length + 1 +
        2 * (encMultiBCSid n k).length + 1
    enc_len
  · change (encProd (encMultiBCSid n) (syncSigBackPort n).query (k, bq)).length + 1 ≤
      ((syncSigBackPort n).query bq).length + 1 + 2 * (encMultiBCSid n k).length + 1
    enc_len

/-- Every activation of `multiSyncSigSim` on request `q` from state `st` has outgoing
`WordInterface.requestCost` at most
`(n * (n + 4) + s * (s + 2 * n + 5) + 2) * (|q| + 2)`, where `s = st.injectedSize` and
`|q| = ((multiSyncSigRealNetPort n).query q).length` (library theorem; arbitrary `cap : ℕ → ℕ`, no
`S.EUFCMA`). -/
theorem isCostBounded_multiSyncSigSim {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (rounds : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (q : MultiSyncSigRealQ n)
    (st : MultiSyncSigSimState S n κ) :
    OracleComp.IsCostBounded (WordInterface.net (multiSyncSigIdealNetPort n)).requestCost
      (((multiSyncSigSim S n rounds cap κ C).handle q).run st)
      ((n * (n + 4) + st.injectedSize * (st.injectedSize + 2 * n + 5) + 2) *
        (((multiSyncSigRealNetPort n).query q).length + 2)) := by
  rcases q with _ | nq <;> dsimp only [multiSyncSigSim, StateT.run]
  · exact .pure _ _
  · split_ifs
    · let p := multiSyncSigFullNetQEquiv n nq
      let w : MultiBCSid n → SyncNetState n (SyncSignedChain n) → ℕ :=
        fun _ net => ∑ j : Fin n, (encSignedChainSet n (net.injected j)).length
      have hw0 : w p.1 { corrupt := C } = 0 := by
        simp only [w, encSignedChainSet, length_encSortedFinset_empty, Finset.sum_const_zero]
      have hsk : (⟨st.keys.keys, st.getSession C p.1⟩ : SyncSigSimState n).injectedSize ≤
          st.injectedSize :=
        (assocWeightSum_getD_le w st.sessions p.1 { corrupt := C }).trans_eq (by
          rw [hw0, Nat.add_zero]
          rfl)
      have hqlen := length_multiSyncSigFullNetQEquiv_le nq
      let K := 2 * (encMultiBCSid n p.1).length + 2
      have hK : K ≤ ((multiSyncSigRealNetPort n).query (.inr nq)).length + 2 := by
        change K ≤ ((multiSyncSigFullNetPort n).query nq).length + 1 + 2
        dsimp only [K, p]
        omega
      let cost' : SyncSigIdealQ n → ℕ :=
        fun iq => ((multiSyncSigIdealNetPort n).query (multiSyncSigLiftIdealQ p.1 iq)).length + 1
      have hbase := (isCostBounded_syncSigSim (taggedWordSig S p.1) p.1.sender rounds κ C
        (.inr p.2) ⟨st.keys.keys, st.getSession C p.1⟩).mul_of_le
        (cost' := Sum.elim (fun _ => 0) cost') (c := K) fun op => by
          rcases op with _ | iq
          · simp [WordInterface.requestCost]
          · have hl := length_multiSyncSigLiftIdealQ_le p.1 iq
            change ((multiSyncSigIdealNetPort n).query (multiSyncSigLiftIdealQ p.1 iq)).length + 1 ≤
              (((syncSigIdealNetPort n).query iq).length + 1) * K
            dsimp only [K]
            nlinarith
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        (ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := cost')
          (fun iq => OracleComp.IsCostBounded.query
            (cost := (WordInterface.net (multiSyncSigIdealNetPort n)).requestCost)
            (Sum.inr (multiSyncSigLiftIdealQ p.1 iq))) hbase).mono ?_
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hsk
        (Nat.add_le_add_right (Nat.add_le_add_right hsk (2 * n)) 5)) _) 2) hK
    · exact .pure _ _

/-- One activation of `multiSyncSigSim` on request `q` grows `MultiSyncSigSimState.injectedSize` by
at most twice the request cost of `q` (library theorem; arbitrary `cap : ℕ → ℕ`, no `S.EUFCMA`). -/
theorem injectedSize_multiSyncSigSim_step_le {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (rounds : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (q : MultiSyncSigRealQ n)
    (st : MultiSyncSigSimState S n κ) (y : SyncSigRealR n × MultiSyncSigSimState S n κ)
    (hy : y ∈ OracleComp.support (((multiSyncSigSim S n rounds cap κ C).handle q).run st)) :
    y.2.injectedSize ≤
      st.injectedSize + (((multiSyncSigRealNetPort n).query q).length + 1) * 2 := by
  rcases q with _ | nq <;> dsimp only [multiSyncSigSim, StateT.run] at hy
  · exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
  · split_ifs at hy
    · obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      let p := multiSyncSigFullNetQEquiv n nq
      let w : MultiBCSid n → SyncNetState n (SyncSignedChain n) → ℕ :=
        fun _ net => ∑ j : Fin n, (encSignedChainSet n (net.injected j)).length
      have hw0 : w p.1 { corrupt := C } = 0 := by
        simp only [w, encSignedChainSet, length_encSortedFinset_empty, Finset.sum_const_zero]
      have hstep := injectedSize_syncSigSim_step_le (taggedWordSig S p.1) p.1.sender rounds κ C
        (.inr p.2) ⟨st.keys.keys, st.getSession C p.1⟩ r
        (ProbOracleComp.support_simulate_subset _ _ hr)
      have hup := assocWeightSum_upsertAssoc_le w st.sessions p.1 { corrupt := C } r.2.net hstep
      have hqlen := length_multiSyncSigFullNetQEquiv_le nq
      change w p.1 { corrupt := C } = 0 at hw0
      rw [hw0, Nat.add_zero] at hup
      refine hup.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 2 ?_) _)
      change ((syncSigFullNetPort n).query p.2).length + 1 + 1 ≤
        ((multiSyncSigFullNetPort n).query nq).length + 1 + 1
      dsimp only [p]
      omega
    · exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _

private def gateMultiSim {n : ℕ} [NeZero n] (S : WordSignatureScheme) (rounds : ℕ)
    (cap : ℕ → ℕ) (b : ℕ) :
    ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) := fun κ C =>
  { State := MultiSyncSigSimState S n κ
    init := (multiSyncSigSim S n rounds cap κ C).init
    handle := fun q st =>
      if ((multiSyncSigRealNetPort n).query q).length + 1 ≤ b then
        ((multiSyncSigSim S n rounds cap κ C).handle q).run st
      else pure (.inl none, st) }

private theorem hasPolyRequestCost_absorbAdversary_multiSyncSigSim (S : WordSignatureScheme)
    (n : ℕ) [NeZero n] (rounds : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n))
    (hZ : HasPolyRequestCost (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n) Z) :
    HasPolyRequestCost (multiSyncSigPartyPort n) (multiSyncSigIdealNetPort n)
      (absorbAdversary C (multiSyncSigSim S n rounds cap) Z) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  let mStep (p : ℕ × List Bool) : ℕ :=
    (n * (n + 4) + (B p * 2) * (B p * 2 + 2 * n + 5) + 2) * (B p + 2)
  refine ⟨fun p => B p * max 1 (mStep p), by realize_ppt [mStep], fun κ z => ?_⟩
  let b := B (κ, z)
  let realP := multiSyncSigRealNetPort n
  let sim := multiSyncSigSim S n rounds cap
  let gate := gateMultiSim (n := n) S rounds cap b
  have hrun : ∀ {α : Type} {prog : ProbOracleComp (MultiSyncSigExecSpec n) α} {k : ℕ},
      OracleComp.IsCostBounded (WordInterface.exec (multiSyncSigPartyPort n) realP).requestCost
        prog k → k ≤ b → ∀ st : MultiSyncSigSimState S n κ,
      (liftAdversary (gate κ C)).runFrom prog st = (liftAdversary (sim κ C)).runFrom prog st := by
    intro α prog k hk
    induction hk with
    | pure _ _ => exact fun _ _ => rfl
    | liftBind op cont k _ ih =>
      intro hkb st
      rcases op with _ | q
      · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun a => ih a hkb st)
      · have hhd : ((liftAdversary (Out := SyncSigOut n (List Bool)) (gate κ C)).handle q).run st =
            ((liftAdversary (Out := SyncSigOut n (List Bool)) (sim κ C)).handle q).run st := by
          rcases q with _ | rq
          · rfl
          · exact congrArg (Machine.liftRightProgram _)
              (ite_eq_left (Nat.le_trans (Nat.le_add_left _ k) hkb))
        exact (Machine.runFrom_bind (liftAdversary (gate κ C))
            (ProbOracleComp.query q) cont st).trans
          ((congrArg₂ Bind.bind
            ((Machine.runFrom_query (liftAdversary (gate κ C)) q st).trans
              (hhd.trans (Machine.runFrom_query (liftAdversary (sim κ C)) q st).symm))
            (funext fun r => ih r.1 ((Nat.le_add_right _ _).trans hkb) r.2)).trans
            (Machine.runFrom_bind (liftAdversary (sim κ C))
              (ProbOracleComp.query q) cont st).symm)
  have heq : absorbAdversary C gate Z κ z = absorbAdversary C sim Z κ z :=
    congrArg (_ >>= ·) (funext fun st => congrArg (Prod.fst <$> ·) (hrun (hZB κ z) le_rfl st))
  rw [← heq]
  refine isCostBounded_absorbAdversary_of_growth (multiSyncSigPartyPort n)
    (multiSyncSigIdealNetPort n) realP gate C Z κ z b 2 (b * 2) (mStep (κ, z))
    MultiSyncSigSimState.injectedSize (fun st hst => ?_) (fun q st hst => ?_) (hZB κ z)
  · obtain ⟨_, -, hEq⟩ := (PMF.mem_support_map_iff _ _ (st : MultiSyncSigSimState S n κ)).mp
      (ProbComp.eval_map _ _ ▸ hst)
    have hz0 : MultiSyncSigSimState.injectedSize st = 0 :=
      congrArg MultiSyncSigSimState.injectedSize hEq.symm
    exact hz0.symm ▸ Nat.zero_add _ |>.le
  · by_cases hq : (realP.query q).length + 1 ≤ b
    · have h1 : ((gate κ C).handle q).run st = ((sim κ C).handle q).run st := ite_eq_left hq
      exact ⟨Eq.mpr (congrArg (fun c => OracleComp.IsCostBounded _ c _) h1)
          ((isCostBounded_multiSyncSigSim S rounds cap κ C q st).mono (Nat.mul_le_mul
            (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hst
              (Nat.add_le_add_right (Nat.add_le_add_right hst (2 * n)) 5)) _) 2)
            (Nat.succ_le_succ (Nat.le_succ_of_le hq)))),
        fun y hy => injectedSize_multiSyncSigSim_step_le S rounds cap κ C q st y
          (Eq.mp (congrArg (fun c => y ∈ OracleComp.support c) h1) hy)⟩
    · have h1 : ((gate κ C).handle q).run st = pure (.inl none, st) := ite_eq_right hq
      exact ⟨Eq.mpr (congrArg (fun c => OracleComp.IsCostBounded _ c _) h1) (.pure _ _),
        fun y hy => (OracleComp.eq_of_mem_supportWith_pure
          (Eq.mp (congrArg (fun c => y ∈ OracleComp.support c) h1) hy)) ▸ Nat.le_add_right _ _⟩

/-! ### Cap-hypothesis-free `ProtocolCap` and `ExecCap` -/

private theorem length_multiSyncSigNetReject_le {n : ℕ} [NeZero n] (nq : MultiSyncSigFullNetQ n) :
    ((multiSyncSigFullNetPort n).reply (multiSyncSigNetReject nq)).length ≤ 10 := by
  rcases nq with _ | _ | ⟨_, (_ | _ | _ | _)⟩
  · change (encUnit ()).length + 1 ≤ 10
    decide
  · change (encSilentOption (syncNetInPort n).reply none).length + 2 ≤ 10
    enc_len
  · change (encSilentOption encBits none).length + 3 ≤ 10
    enc_len
  · have h0 : (encNat 0).length ≤ 1 := by decide
    change (encProd encNat (encProd encBool (encSortedFinset (encSyncSignedChain n)))
      (0, (false, ∅))).length + 4 ≤ 10
    enc_len [length_encSortedFinset_empty, h0]
  · change (encBool false).length + 5 ≤ 10
    enc_len
  · change (encBool false).length + 5 ≤ 10
    enc_len

private theorem length_syncSigBackReject_le {n : ℕ} [NeZero n]
    (bq : SyncSigBackQ n (List Bool)) :
    ((syncSigBackPort n).reply (syncSigBackReject bq)).length ≤ 10 := by
  cases bq
  · have h0 : (encNat 0).length ≤ 1 := by decide
    change (encProd encNat (encProd encBool (encSortedFinset (encSyncSigChain n)))
      (0, (false, ∅))).length + 1 ≤ 10
    enc_len [length_encSortedFinset_empty, h0]
  · change (encBool false).length + 2 ≤ 10
    enc_len
  · change (encBool false).length + 2 ≤ 10
    enc_len

private theorem length_filterSyncSigOut_opt_le {n : ℕ} [NeZero n] (mc : ℕ)
    (r : Option (SyncSigOut n (List Bool))) :
    ((syncSigPartyPort n).reply (r.map (filterSyncSigOut mc))).length ≤
      ((syncSigPartyPort n).reply r).length :=
  match r with
  | none => le_rfl
  | some .ack => le_rfl
  | some (.inbox rd chs) => by
    change (encProd encNat (encSortedFinset (encSyncSigChain n))
        (rd, chs.filter fun ch => ch.msg.length ≤ mc)).length + 2 ≤
      (encProd encNat (encSortedFinset (encSyncSigChain n)) (rd, chs)).length + 2
    have hsub := length_encSortedFinset_subset (encSyncSigChain n)
      (Finset.filter_subset (fun ch => ch.msg.length ≤ mc) chs)
    enc_len

private theorem oppt_fin_exists_fst_length_le {Op α R S : Type} [DecidableEq Op] {m : ℕ}
    {eIn : α ↪ List Bool} {eR : R ↪ List Bool} {eS : S ↪ List Bool}
    {f : Fin (m + 1) → α → FunctionOracleComp Op (R × S)}
    (hf : ∀ sd, IsOraclePPTOn eIn (encProd eR eS) (f sd)) :
    ∃ c d : ℕ, ∀ sd x, ∀ y ∈ OracleComp.support (f sd x),
      (eR y.1).length ≤ c * ((eIn x).length + 1) ^ d := by
  have h1 : ∀ sd, ∃ p : ℕ × ℕ, ∀ x, ∀ y ∈ OracleComp.support (f sd x),
      (eR y.1).length ≤ p.1 * ((eIn x).length + 1) ^ p.2 := fun sd => by
    obtain ⟨t, ht, hcomp⟩ :=
      isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp (hf sd)
    obtain ⟨c, d, hcd⟩ := ht.exists_le
    refine ⟨(c, d), fun x y hy => ?_⟩
    obtain ⟨_, oracle, s, _, hmem⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
    rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
    have hle := (hcomp.length_le x oracle s _ hmem).trans (hcd x)
    dsimp only
    enc_len at hle
  choose p hp using h1
  let c := Finset.univ.sup fun sd => (p sd).1
  let d := Finset.univ.sup fun sd => (p sd).2
  exact ⟨c, d, fun sd x y hy => (hp sd x y hy).trans <| Nat.mul_le_mul
    (Finset.le_sup (f := fun j => (p j).1) (Finset.mem_univ sd))
    (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Finset.le_sup (f := fun j => (p j).2) (Finset.mem_univ sd)))⟩

private theorem exists_tagSimInit_length_le (S : WordSignatureScheme) (m rounds cS dS : ℕ)
    (C : Finset (Fin (m + 1))) :
    ∃ cI dI : ℕ, ∀ (κ : ℕ) (bk : SyncSigBoundedKeys S (m + 1) κ) (k : MultiBCSid (m + 1)),
      (encSyncSigSimPadded m rounds cS dS
        ⟨tagSyncSigKeys k bk.keys, { corrupt := C }⟩).length ≤
        cI * (κ + (encMultiBCSid (m + 1) k).length + 1) ^ dI := by
  obtain ⟨hpad, _⟩ := computable_syncSigPadded_pad_unpad (encSyncSigSimRaw m)
    SyncSigSimState.keys SyncSigSimState.net rounds cS dS (by realize_ppt) (by realize_ppt)
  have hinit : ComputableInPolyTime (fun ks : Fin (m + 1) → SyncSigKeyPair =>
      (⟨ks, { corrupt := C }⟩ : SyncSigSimState (m + 1)))
      (encSyncSigKeys (m + 1)) (encSyncSigSimPadded m rounds cS dS) :=
    hpad.comp (by realize_ppt)
  obtain ⟨c0, d0, h0⟩ := hinit.polyBounded_length.exists_le
  obtain ⟨cK, dK, hcK⟩ := exists_syncSigKeyBound_eq S
  let A := (m + 1) * (6 * cK + 21) + 1
  refine ⟨c0 * A ^ d0, (dK + 1) * d0, fun κ bk k => ?_⟩
  let kL := (encMultiBCSid (m + 1) k).length
  let K := cK * (κ + 1) ^ dK
  have hbk : (encSyncSigKeys (m + 1) (tagSyncSigKeys k bk.keys)).length ≤
      (m + 1) * (12 * kL + 6 * K + 9) := by
    rw [encSyncSigKeys, length_encFinFn]
    refine (Finset.sum_le_sum (g := fun _ => 12 * kL + 6 * K + 9) fun i _ => ?_).trans_eq
      (by simp)
    obtain ⟨h1, h2⟩ := bk.bounded i
    rw [hcK κ] at h1 h2
    have htp := length_tagSyncSigMsg k (bk.keys i).pk
    have hts := length_tagSyncSigMsg k (bk.keys i).sk
    have hkp : (encSyncSigKeyPair (tagSyncSigKeys k bk.keys i)).length =
        2 * (tagSyncSigMsg k (bk.keys i).pk).length +
          (tagSyncSigMsg k (bk.keys i).sk).length + 1 := by
      dsimp only [tagSyncSigKeys]
      enc_len [encSyncSigKeyPair_apply, encSyncSigKeyPairFields]
    dsimp only [kL, K]
    omega
  set u := κ + kL + 1
  have hu1 : 1 ≤ u ^ (dK + 1) := Nat.one_le_pow _ _ (by omega)
  have huK : (κ + 1) ^ dK ≤ u ^ (dK + 1) :=
    (Nat.pow_le_pow_left (by omega) dK).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ dK))
  have huL : kL ≤ u ^ (dK + 1) :=
    (show kL ≤ u by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero _) u)
  have hin : (encSyncSigKeys (m + 1) (tagSyncSigKeys k bk.keys)).length + 1 ≤ A * u ^ (dK + 1) := by
    have h1 : 12 * kL + 6 * K + 9 ≤ (6 * cK + 21) * u ^ (dK + 1) := by
      have hcKu := Nat.mul_le_mul_left cK huK
      dsimp only [K]
      nlinarith
    have h2 := Nat.mul_le_mul_left (m + 1) h1
    dsimp only [A]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  calc (encSyncSigSimPadded m rounds cS dS ⟨tagSyncSigKeys k bk.keys, { corrupt := C }⟩).length
      ≤ c0 * ((encSyncSigKeys (m + 1) (tagSyncSigKeys k bk.keys)).length + 1) ^ d0 := h0 _
    _ ≤ c0 * (A * u ^ (dK + 1)) ^ d0 := Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left hin d0)
    _ = c0 * A ^ d0 * u ^ ((dK + 1) * d0) := by rw [mul_pow, ← pow_mul, mul_assoc]

private noncomputable abbrev simCtxBound (m κ b stB qB : ℕ) : ℕ :=
  8 * κ + 8 * b + 4 * Nat.card (Finset (Fin (m + 1))) + 2 * stB + qB + 12

private def tagSimPot {m : ℕ} (rounds cS dS : ℕ) (keys : Fin (m + 1) → SyncSigKeyPair)
    (tbl : List (MultiBCSid (m + 1) × SyncNetState (m + 1) (SyncSignedChain (m + 1)))) : ℕ :=
  assocWeightSum (fun k net =>
    (encSyncSigSimPadded m rounds cS dS ⟨tagSyncSigKeys k keys, tagSyncSigNet k net⟩).length) tbl

private theorem tagSim_step_le {m rounds cS dS cH dH cI dI κ b Qmax Smax g G0 : ℕ}
    {S : WordSignatureScheme} {Q R : Type} {eQ : Q ↪ List Bool} {eR : R ↪ List Bool}
    {C : Finset (Fin (m + 1))} {bk : SyncSigBoundedKeys S (m + 1) κ}
    {tbl : List (MultiBCSid (m + 1) × SyncNetState (m + 1) (SyncSignedChain (m + 1)))}
    {k : MultiBCSid (m + 1)} {qT : Q} {rT : R}
    {net₁ : SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    (hinit : (encSyncSigSimPadded m rounds cS dS
      ⟨tagSyncSigKeys k bk.keys, { corrupt := C }⟩).length ≤
      cI * (κ + (encMultiBCSid (m + 1) k).length + 1) ^ dI)
    (hps : tagSimPot rounds cS dS bk.keys tbl ≤ Smax)
    (hk : (encMultiBCSid (m + 1) k).length ≤ Qmax) (hqT : (eQ qT).length ≤ Qmax)
    (hrep : (eR rT).length ≤ cH * ((encProd (encSyncSigSimCtx m) eQ
      ((⟨κ, b, C⟩, ⟨tagSyncSigKeys k bk.keys,
        tagSyncSigNet k ((tbl.lookup k).getD { corrupt := C })⟩), qT)).length + 1) ^ dH)
    (hst : (encSyncSigSimPadded m rounds cS dS
        ⟨tagSyncSigKeys k bk.keys, tagSyncSigNet k net₁⟩).length ≤
      (encSyncSigSimPadded m rounds cS dS ⟨tagSyncSigKeys k bk.keys,
        tagSyncSigNet k ((tbl.lookup k).getD { corrupt := C })⟩).length + g)
    (hg : g ≤ G0) :
    let I0 := cI * (κ + Qmax + 1) ^ dI
    (eR rT).length ≤ cH * simCtxBound m κ b (Smax + I0) Qmax ^ dH ∧
      tagSimPot rounds cS dS bk.keys (upsertAssoc k net₁ tbl) ≤
        tagSimPot rounds cS dS bk.keys tbl + (I0 + G0) := by
  intro I0
  let w (k' : MultiBCSid (m + 1)) (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) :=
    (encSyncSigSimPadded m rounds cS dS ⟨tagSyncSigKeys k' bk.keys, tagSyncSigNet k' net⟩).length
  have hIk : w k { corrupt := C } ≤ I0 :=
    hinit.trans (Nat.mul_le_mul_left cI (Nat.pow_le_pow_left (by omega) dI))
  have hget : w k ((tbl.lookup k).getD { corrupt := C }) ≤ Smax + I0 :=
    (assocWeightSum_getD_le w tbl k { corrupt := C }).trans (Nat.add_le_add hps hIk)
  have hcor := length_encFinite_lt C
  let st : SyncSigSimState (m + 1) :=
    ⟨tagSyncSigKeys k bk.keys, tagSyncSigNet k ((tbl.lookup k).getD { corrupt := C })⟩
  have hraw : (encSyncSigSimRaw m st).length ≤ (encSyncSigSimPadded m rounds cS dS st).length := by
    change _ ≤ (encProd (encSyncSigSimRaw m) encUnary (st, _)).length
    enc_len
  have hctx : (encProd (encSyncSigSimCtx m) eQ ((⟨κ, b, C⟩, st), qT)).length + 1 ≤
      simCtxBound m κ b (Smax + I0) Qmax := by
    have hget' : (encSyncSigSimPadded m rounds cS dS st).length ≤ Smax + I0 := hget
    dsimp only [simCtxBound]
    enc_len [encSyncSigSimCtx, encPPTParam_apply, encPPTParamFields]
  have hup := assocWeightSum_upsertAssoc_le w tbl k { corrupt := C } net₁ hst
  exact ⟨hrep.trans (Nat.mul_le_mul_left cH (Nat.pow_le_pow_left hctx dH)), by
    dsimp only [tagSimPot, w] at hup hIk ⊢
    omega⟩

private theorem fSyncSigWord_sess_step_le {n rounds B I0 Smax : ℕ} [NeZero n]
    {C : Finset (Fin n)}
    (cert : ∀ sd : Fin n, PPTCertificate (fSyncSigWord n sd rounds).toProtocol WordInterface.empty
      (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)))
    (hstep : ∀ sd, StepPolyBounded (cert sd) (n + 8) 1)
    (hI0 : ∀ sd, (((cert sd).codec 0 C).enc { corrupt := C }).length ≤ I0)
    (s : MultiSyncSigWordState n) (k : MultiBCSid n)
    (sq : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigBackQ n (List Bool))
    (res : protocolSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) sq × SyncSigWordState n)
    (hres : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      ((((fSyncSigWord n k.sender rounds).toProtocol 0 C).handle sq).run (s.getSession k))))
    (hcor : s.corrupt = C)
    (hps : assocWeightSum
      (fun k' st => (((cert k'.sender).codec 0 C).enc st).length) s.sessions ≤ Smax)
    (hqB : ((WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)).request sq).length +
      1 ≤ B) :
    let w (k' : MultiBCSid n) (st : SyncSigWordState n) :=
      (((cert k'.sender).codec 0 C).enc st).length
    ((WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)).reply sq res.1).length ≤
        Smax + (I0 + (n + 8) * B) ∧
      assocWeightSum w (upsertAssoc k res.2 s.sessions) ≤
        assocWeightSum w s.sessions + (I0 + (n + 8) * B) := by
  intro w
  obtain ⟨hr, hg⟩ := hstep k.sender ⟨0, 0, C⟩ sq (s.getSession k) res hres
  simp only [pow_one] at hr hg
  have hI : w k { corrupt := C } ≤ I0 := hI0 k.sender
  have hget : w k (s.getSession k) ≤ assocWeightSum w s.sessions + I0 := by
    simpa only [MultiSyncSigWordState.getSession, hcor] using
      (assocWeightSum_getD_le w s.sessions k { corrupt := C }).trans (Nat.add_le_add_left hI _)
  have hup := assocWeightSum_upsertAssoc_le w s.sessions k { corrupt := C } res.2
    (by simpa only [MultiSyncSigWordState.getSession, hcor] using hg)
  have hmul := Nat.mul_le_mul_left (n + 8) hqB
  dsimp only [w] at hget hup hI ⊢
  exact ⟨by omega, by omega⟩

private theorem fSyncSigWord_onInput_le {n rounds B I0 Smax : ℕ} [NeZero n]
    {C : Finset (Fin n)}
    (cert : ∀ sd : Fin n, PPTCertificate (fSyncSigWord n sd rounds).toProtocol WordInterface.empty
      (WordInterface.protocol (syncSigPartyPort n) (syncSigBackPort n)))
    (hstep : ∀ sd, StepPolyBounded (cert sd) (n + 8) 1)
    (hI0 : ∀ sd, (((cert sd).codec 0 C).enc { corrupt := C }).length ≤ I0)
    (s : MultiSyncSigWordState n) (hcor : s.corrupt = C)
    (hps : assocWeightSum
      (fun k' st => (((cert k'.sender).codec 0 C).enc st).length) s.sessions ≤ Smax)
    (i : Fin n) (k : MultiBCSid n) (x : SyncSigIn n (List Bool))
    (hq : ((multiSyncSigPartyPort n).query (i, (k, x))).length + 1 ≤ B) :
    let w (k' : MultiBCSid n) (st : SyncSigWordState n) :=
      (((cert k'.sender).codec 0 C).enc st).length
    let G := I0 + (n + 8) * B
    (s.onInput rounds i (k, x)).2.corrupt = C ∧
      ((multiSyncSigPartyPort n).reply (s.onInput rounds i (k, x)).1).length ≤ Smax + G ∧
      assocWeightSum w (s.onInput rounds i (k, x)).2.sessions ≤
        assocWeightSum w s.sessions + G := by
  dsimp only [MultiSyncSigWordState.onInput]
  split_ifs
  · have hl : 2 * (encMultiBCSid n k).length + ((syncSigPartyPort n).query (i, x)).length ≤
        ((multiSyncSigPartyPort n).query (i, (k, x))).length :=
      length_multiBCKeyedParty_query_le (syncSigInPort n) i k x
    exact ⟨hcor, fSyncSigWord_sess_step_le cert hstep hI0 s k (.inl (i, x)) _
      (by
        simp only [IdealFunctionality.toProtocol, fSyncSigWord, StateT.run,
          ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure]
        exact Set.mem_singleton _)
      hcor hps (show ((syncSigPartyPort n).query (i, x)).length + 1 ≤ B by omega)⟩
  · exact ⟨hcor, Nat.zero_le _, Nat.le_add_right _ _⟩

/-- Library theorem: `Computational.ProtocolCap` for `DolevStrong.fMultiSyncSigWord n rounds cap
msgCap` whenever `absorbAdversary C A Z` satisfies `HasPolyRequestCost`, for **arbitrary**
`cap, msgCap : ℕ → ℕ` (requiring neither `ComputableInPolyTime` nor `PolynomiallyBounded` on `cap`
or `msgCap`, and no `IsPPT` on `A` or `Z`; `#1212`, `#10521`). -/
theorem protocolCap_fMultiSyncSigWord_of_cost (n : ℕ) [NeZero n] (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool)) Q R)
    (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiSyncSigPartyPort n) (multiSyncSigIdealNetPort n)
      (absorbAdversary C A Z)) :
    Computational.ProtocolCap (multiSyncSigPartyPort n) (multiSyncSigBackPort n)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol A C Z := by
  choose cert hstep using fun sd : Fin n => fSyncSigWord_exists_stepPolyBounded n sd rounds
  obtain ⟨B, hB, hZB⟩ := hZ
  let w (k : MultiBCSid n) (st : SyncSigWordState n) :=
    (((cert k.sender).codec 0 C).enc st).length
  let I0 := Finset.univ.sup fun sd : Fin n => (((cert sd).codec 0 C).enc { corrupt := C }).length
  have hI0 : ∀ sd, (((cert sd).codec 0 C).enc { corrupt := C }).length ≤ I0 := fun sd =>
    Finset.le_sup (f := fun j => (((cert j).codec 0 C).enc { corrupt := C }).length)
      (Finset.mem_univ sd)
  let G (e : EnvParam) := I0 + (n + 8) * B (e.secParam, e.aux)
  let Smax (e : EnvParam) := B (e.secParam, e.aux) * G e
  let L (e : EnvParam) := Smax e + G e + 11
  have _ : ComputableInPolyTime (fun _ : EnvParam => I0) encEnvParam encUnary := .const I0
  refine ⟨L, by realize_ppt [L, Smax, G], fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl : s0 = MultiSyncSigWordState.init (cap e.secParam) (msgCap e.secParam) C :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  refine repliesFitOn_of_pot
    (corruptRouter C ((fMultiSyncSigWord n rounds cap msgCap).toProtocol e.secParam C))
    WordInterface.empty (WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigIdealNetPort n))
    (B := B (e.secParam, e.aux)) (G := G e) (Smax := Smax e) (L := L e)
    (fun s => s.corrupt = C) (fun s => assocWeightSum w s.sessions)
    (fun q s y hcor hps hqB hy => ?_) oracle (hZB e.secParam e.aux) _ sO le_rfl rfl
    (by simp [assocWeightSum, MultiSyncSigWordState.init, Smax])
  rcases q with ⟨i, k, x⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩ <;>
    simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fMultiSyncSigWord,
      StateT.run, ProbOracleComp.sample_pure] at hy
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;>
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    · exact ⟨hcor, Nat.zero_le _, Nat.le_add_right _ _⟩
    · obtain ⟨hc, hr, hg⟩ := fSyncSigWord_onInput_le cert hstep hI0 s hcor hps i k x hqB
      exact ⟨hc, hr.trans (Nat.le_add_right _ _), hg⟩
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;>
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    · obtain ⟨hc, hr, hg⟩ := fSyncSigWord_onInput_le cert hstep hI0 s hcor hps i k x
        (Nat.le_of_succ_le hqB)
      exact ⟨hc, Nat.succ_le_succ (hr.trans (Nat.le_add_right _ 10)), hg⟩
    · exact ⟨hcor, Nat.le_add_left 1 (Smax e + G e + 10), Nat.le_add_right _ _⟩
  · obtain rfl : y = (.inr (MultiSyncSigWordState.onBackdoor rounds (k, bq) s).1,
        (MultiSyncSigWordState.onBackdoor rounds (k, bq) s).2) :=
      WordInterface.eq_of_mem_lowerWith_pure hy
    dsimp only [MultiSyncSigWordState.onBackdoor]
    split_ifs
    · have hq' : (encProd (encMultiBCSid n) (syncSigBackPort n).query (k, bq)).length + 1 + 1 ≤
          B (e.secParam, e.aux) := hqB
      simp only [length_encProd] at hq'
      obtain ⟨hr, hg⟩ := fSyncSigWord_sess_step_le cert hstep hI0 s k (.inr bq) _
        (by
          simp only [IdealFunctionality.toProtocol, fSyncSigWord, StateT.run,
            ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure]
          exact Set.mem_singleton _)
        hcor hps (show ((syncSigBackPort n).query bq).length + 1 ≤ B (e.secParam, e.aux) by omega)
      exact ⟨hcor, Nat.succ_le_succ (hr.trans (Nat.le_add_right _ 10)), hg⟩
    · exact ⟨hcor, (Nat.succ_le_succ (length_syncSigBackReject_le bq)).trans
        (Nat.le_add_left 11 _), Nat.le_add_right _ _⟩

private abbrev protoGrowth (m rounds cS dS q : ℕ) : ℕ :=
  syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
    (8 * syncSigBatchExtra (m + 1) cS dS q + 16 * q + 8 * (m + 2) + 16)

private theorem proto_tag_step_le {m rounds cS dS cH dH cI dI κ B Smax : ℕ}
    {S : WordSignatureScheme} {Q : Type} {eQ : Q ↪ List Bool}
    {C : Finset (Fin (m + 1))} {bk : SyncSigBoundedKeys S (m + 1) κ}
    {tbl : List (MultiBCSid (m + 1) × SyncNetState (m + 1) (SyncSignedChain (m + 1)))}
    {k : MultiBCSid (m + 1)} {q0 : Q}
    (qT : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigFullNetQ (m + 1))
    {eR : protocolSpec (m + 1) (SyncSigIn (m + 1) (List Bool)) (SyncSigOut (m + 1) (List Bool))
      (SyncSigFullNetQ (m + 1)) (SyncSigFullNetR (m + 1)) qT ↪ List Bool}
    {rT} {stT : SyncSigProtoState (m + 1)}
    {net₁ : SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    (hsign : ∀ x : List Bool × List Bool,
      ∀ sig ∈ ((keyTaggedWordSig S (m + 1)).sign x.1 x.2).eval.support,
        sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (hinit : (encSyncSigSimPadded m rounds cS dS
      ⟨tagSyncSigKeys k bk.keys, { corrupt := C }⟩).length ≤
      cI * (κ + (encMultiBCSid (m + 1) k).length + 1) ^ dI)
    (hps : tagSimPot rounds cS dS bk.keys tbl ≤ Smax)
    (hk : (encMultiBCSid (m + 1) k).length ≤ B) (hq0 : (eQ q0).length ≤ B)
    (hqT : (match qT with
      | .inl pq => ((syncSigPartyPort (m + 1)).query pq).length
      | .inr nq => ((syncSigFullNetPort (m + 1)).query nq).length) ≤ B)
    (hrt : (rT, stT) ∈ OracleComp.support
      (syncSigProtocolStep (keyTaggedWordSig S (m + 1)) k.sender rounds C qT
        (tagSyncSigKeys k bk.keys, tagSyncSigNet k ((tbl.lookup k).getD { corrupt := C }))))
    (hstT : stT = (tagSyncSigKeys k bk.keys, tagSyncSigNet k net₁))
    (hH : ∀ y ∈ OracleComp.support (ProbOracleComp.sample (spec := fun _ : Empty × List Bool =>
        List Bool) (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep (keyTaggedWordSig S (m + 1)) k.sender rounds C qT
            (tagSyncSigKeys k bk.keys, tagSyncSigNet k ((tbl.lookup k).getD { corrupt := C })))),
      (eR y.1).length ≤ cH * ((encProd (encSyncSigSimCtx m) eQ
        ((⟨κ, 0, C⟩, ⟨tagSyncSigKeys k bk.keys,
          tagSyncSigNet k ((tbl.lookup k).getD { corrupt := C })⟩), q0)).length + 1) ^ dH) :
    let I0 := cI * (κ + B + 1) ^ dI
    (eR rT).length ≤ cH * simCtxBound m κ 0 (Smax + I0) B ^ dH ∧
      tagSimPot rounds cS dS bk.keys (upsertAssoc k net₁ tbl) ≤
        tagSimPot rounds cS dS bk.keys tbl + (I0 + protoGrowth m rounds cS dS B) := by
  subst hstT
  have hst := length_syncSigProtocolStep_le hsign k.sender C qT _ hrt
  have hbe := syncSigBatchExtra_mono (m + 1) cS dS hqT
  have hmem : (rT, syncSigProtoSimEquiv (m + 1) (tagSyncSigKeys k bk.keys, tagSyncSigNet k net₁)) ∈
      OracleComp.support (ProbOracleComp.sample (spec := fun _ : Empty × List Bool => List Bool)
        (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep (keyTaggedWordSig S (m + 1)) k.sender rounds C qT
            (tagSyncSigKeys k bk.keys,
              tagSyncSigNet k ((tbl.lookup k).getD { corrupt := C })))) := by
    rw [ProbOracleComp.support_sample, ProbComp.support_eval]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨_, hrt, rfl⟩
  cases qT <;> exact tagSim_step_le (b := 0) hinit hps hk hq0 (hH _ hmem) hst
    (Nat.mul_le_mul_left _ (by
      dsimp only at hqT hbe ⊢
      omega))

private theorem multiSyncSigProtocol_step_le
    {m rounds cS dS cI dI cP dP cN dN cU dU κ b B Smax : ℕ}
    {S : WordSignatureScheme} {cap msgCap : ℕ → ℕ} {C : Finset (Fin (m + 1))}
    (hsign : ∀ x : List Bool × List Bool,
      ∀ sig ∈ ((keyTaggedWordSig S (m + 1)).sign x.1 x.2).eval.support,
        sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (hinit : ∀ (bk : SyncSigBoundedKeys S (m + 1) κ) (k : MultiBCSid (m + 1)),
      (encSyncSigSimPadded m rounds cS dS
        ⟨tagSyncSigKeys k bk.keys, { corrupt := C }⟩).length ≤
        cI * (κ + (encMultiBCSid (m + 1) k).length + 1) ^ dI)
    (hP : ∀ (sd : Fin (m + 1))
        (x : (PPTParam (m + 1) × SyncSigSimState (m + 1)) ×
          (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)))
        (y : Option (SyncSigOut (m + 1) (List Bool)) × SyncSigSimState (m + 1)),
      y ∈ OracleComp.support (ProbOracleComp.sample
        (spec := fun _ : Empty × List Bool => List Bool)
        (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep (keyTaggedWordSig S (m + 1)) sd rounds x.1.1.corrupted (.inl x.2)
            (x.1.2.keys, x.1.2.net))) →
      ((syncSigPartyPort (m + 1)).reply y.1).length ≤
        cP * ((encProd (encSyncSigSimCtx m) (syncSigPartyPort (m + 1)).query x).length + 1) ^ dP)
    (hN : ∀ (sd : Fin (m + 1))
        (x : (PPTParam (m + 1) × SyncSigSimState (m + 1)) × SyncSigFullNetQ (m + 1))
        (y : SyncSigFullNetR (m + 1) × SyncSigSimState (m + 1)),
      y ∈ OracleComp.support (ProbOracleComp.sample
        (spec := fun _ : Empty × List Bool => List Bool)
        (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
          syncSigProtocolStep (keyTaggedWordSig S (m + 1)) sd rounds x.1.1.corrupted (.inr x.2)
            (x.1.2.keys, x.1.2.net))) →
      ((syncSigFullNetPort (m + 1)).reply y.1).length ≤
        cN * ((encProd (encSyncSigSimCtx m) (syncSigFullNetPort (m + 1)).query x).length + 1) ^ dN)
    (hU : ∀ r, ((multiSyncSigFullNetPort (m + 1)).reply (untagSyncSigFullNetR (m + 1) r)).length ≤
      cU * (((syncSigFullNetPort (m + 1)).reply r).length + 1) ^ dU)
    (q : (Fin (m + 1) × MultiSyncSigIn (m + 1)) ⊕ MultiSyncSigRealQ (m + 1))
    (s : MultiSyncSigProtoState S (m + 1) κ)
    (y : MultiSyncSigExecSpec (m + 1) q × MultiSyncSigProtoState S (m + 1) κ)
    (hcor : s.2.corrupt = C) (hps : tagSimPot rounds cS dS s.1.keys s.2.sessions ≤ Smax)
    (hqB : ((WordInterface.exec (multiSyncSigPartyPort (m + 1))
      (multiSyncSigRealNetPort (m + 1))).request q).length + 1 ≤ B)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (multiSyncSigProtocol S (m + 1) rounds cap msgCap κ C)).handle q).run
        s))) :
    let I0 := cI * (κ + B + 1) ^ dI
    let X := simCtxBound m κ 0 (Smax + I0) B
    y.2.2.corrupt = C ∧
      ((WordInterface.exec (multiSyncSigPartyPort (m + 1))
        (multiSyncSigRealNetPort (m + 1))).reply q y.1).length ≤
          cP * X ^ dP + cU * (cN * X ^ dN + 1) ^ dU + 11 ∧
      tagSimPot rounds cS dS y.2.1.keys y.2.2.sessions ≤
        tagSimPot rounds cS dS s.1.keys s.2.sessions + (I0 + protoGrowth m rounds cS dS B) := by
  obtain ⟨_, o, sO, sO', hrm⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
  let prog : ProbOracleComp OracleSpec.empty
      (MultiSyncSigExecSpec (m + 1) q × MultiSyncSigProtoState S (m + 1) κ) :=
    ((corruptRouter C (multiSyncSigProtocol S (m + 1) rounds cap msgCap κ C)).handle q).run s
  obtain ⟨_, hy', he⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (Eq.mp (congrArg (fun μ => (y, sO') ∈ μ.support)
      ((ProbOracleComp.runWith_eq_run_interpret o _ sO).symm.trans
        (runWith_lowerWith_empty b o prog sO))) hrm)
  obtain ⟨⟨rep, net'⟩, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (Eq.mp (congrArg (fun μ : PMF (MultiSyncSigExecSpec (m + 1) q ×
      MultiSyncSigProtoState S (m + 1) κ) => y ∈ μ.support)
      (closeEval_corruptRouter_multiSyncSigProtocol S rounds cap msgCap C q s))
      ((Prod.mk.inj he).1 ▸ hy'))
  rcases q with ⟨i, k, x⟩ | _ | nq <;> dsimp only [multiSyncSigRoutedProtoStep] at hr
  · split_ifs at hr
    · simp only [syncSigRoutedProtoStep, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
        PMF.mem_support_map_iff, Prod.mk.injEq, MultiSyncNetState.getSession, hcor] at hr
      obtain ⟨⟨r₀, ks₀, net₁⟩, hr₀, rfl, rfl⟩ := hr
      have hlen : 2 * (encMultiBCSid (m + 1) k).length +
          ((syncSigPartyPort (m + 1)).query (i, x)).length + 1 ≤ B :=
        (Nat.succ_le_succ (length_multiBCKeyedParty_query_le (syncSigInPort (m + 1)) i k x)).trans
          hqB
      have hix : ((syncSigPartyPort (m + 1)).query (i, x)).length ≤ B := by omega
      obtain ⟨hrL, hg⟩ := proto_tag_step_le (B := B) (eQ := (syncSigPartyPort (m + 1)).query)
        (q0 := (i, x)) (.inl (i, x)) hsign (hinit s.1 k) hps (by omega) hix hix
        ((syncSigProtocolStep_keyTagged_inl S k k.sender rounds C (i, x) s.1.keys _).symm ▸
          OracleComp.mem_supportWith_map_iff.mpr
            ⟨(r₀, ks₀, net₁), (ProbComp.support_eval _).symm ▸ hr₀, rfl⟩)
        rfl (hP k.sender ((⟨κ, 0, C⟩, ⟨_, _⟩), (i, x)))
      exact ⟨rfl, (length_filterSyncSigOut_opt_le (msgCap κ) r₀).trans
        (hrL.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 11))), hg⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp
        (ProbComp.eval_pure _ ▸ hr))
      exact ⟨hcor, Nat.zero_le _, Nat.le_add_right _ _⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hr))
    exact ⟨hcor, Nat.le_add_left 1 (_ + 10), Nat.le_add_right _ _⟩
  · split_ifs at hr
    · obtain ⟨hk, hql⟩ := length_tagSyncSigFullNetQ_equiv_le nq
      set p := multiSyncSigFullNetQEquiv (m + 1) nq
      simp only [syncSigRoutedProtoStep, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
        PMF.mem_support_map_iff, Prod.mk.injEq, MultiSyncNetState.getSession, hcor] at hr
      obtain ⟨⟨r₀, ks₀, net₁⟩, hr₀, rfl, rfl⟩ := hr
      have hq' : ((multiSyncSigFullNetPort (m + 1)).query nq).length + 1 + 1 ≤ B := hqB
      obtain ⟨⟨rT, stT⟩, hrt, heT⟩ := OracleComp.mem_supportWith_map_iff.mp
        ((syncSigProtocolStep_keyTagged_inr S p.1 p.1.sender rounds C p.2 s.1.keys _).symm ▸
          OracleComp.mem_supportWith_map_iff.mpr
            ⟨(r₀, ks₀, net₁), (ProbComp.support_eval _).symm ▸ hr₀, rfl⟩)
      obtain ⟨hu, hstT⟩ := Prod.mk.inj heT
      obtain ⟨hrT, hg⟩ := proto_tag_step_le (B := B) (eQ := (syncSigFullNetPort (m + 1)).query)
        (q0 := tagSyncSigFullNetQ p.1 p.2) (.inr (tagSyncSigFullNetQ p.1 p.2)) hsign
        (hinit s.1 p.1) hps (hk.trans (by omega)) (hql.trans (by omega)) (hql.trans (by omega))
        hrt hstT (hN p.1.sender ((⟨κ, 0, C⟩, ⟨_, _⟩), tagSyncSigFullNetQ p.1 p.2))
      have hr0 := hu ▸ (hU rT).trans (Nat.mul_le_mul_left cU (Nat.pow_le_pow_left
        (Nat.succ_le_succ hrT) dU))
      exact ⟨rfl, Nat.succ_le_succ (hr0.trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 10))), hg⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp
        (ProbComp.eval_pure _ ▸ hr))
      exact ⟨hcor, (Nat.succ_le_succ (length_multiSyncSigNetReject_le nq)).trans
        (Nat.le_add_left 11 _), Nat.le_add_right _ _⟩

/-- Library theorem: `Computational.ProtocolCap` for `multiSyncSigProtocol S n rounds cap msgCap`
whenever `absorbAdversary C A Z` satisfies `HasPolyRequestCost`, for **arbitrary**
`cap, msgCap : ℕ → ℕ` (requiring neither `ComputableInPolyTime` nor `PolynomiallyBounded` on `cap`
or `msgCap`, and no `S.EUFCMA` or `IsPPT` on `A` or `Z`; `#1212`, `#10521`). -/
theorem protocolCap_multiSyncSigProtocol_of_cost (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R)
    (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
      (absorbAdversary C A Z)) :
    Computational.ProtocolCap (multiSyncSigPartyPort n) (multiSyncSigFullNetPort n)
      (multiSyncSigProtocol S n rounds cap msgCap) A C Z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  let ST := keyTaggedWordSig S (m + 1)
  obtain ⟨cS, dS, hsign⟩ := ST.sign_ppt.length_le
  obtain ⟨cI, dI, hinit⟩ := exists_tagSimInit_length_le S m rounds cS dS C
  obtain ⟨cP, dP, hP⟩ := oppt_fin_exists_fst_length_le (m := m)
    (fun sd => isOraclePPTOn_syncSigProtocolStep_party ST sd rounds)
  obtain ⟨cN, dN, hN⟩ := oppt_fin_exists_fst_length_le (m := m)
    (fun sd => isOraclePPTOn_syncSigProtocolStep_net ST sd rounds)
  obtain ⟨cU, dU, hU⟩ := (computable_untagSyncSigFullNetR m).polyBounded_length.exists_le
  obtain ⟨B, hB, hZB⟩ := hZ
  let I0 (e : EnvParam) := cI * (e.secParam + B (e.secParam, e.aux) + 1) ^ dI
  let G0 (e : EnvParam) := protoGrowth m rounds cS dS (B (e.secParam, e.aux))
  let Smax (e : EnvParam) := B (e.secParam, e.aux) * (I0 e + G0 e)
  let X (e : EnvParam) := simCtxBound m e.secParam 0 (Smax e + I0 e) (B (e.secParam, e.aux))
  let L (e : EnvParam) := cP * X e ^ dP + cU * (cN * X e ^ dN + 1) ^ dU + 11
  refine ⟨L, by realize_ppt [L, X, simCtxBound, Smax, G0, protoGrowth, I0, syncSigBatchExtra],
    fun e _ oracle sO s0 hs0 => ?_⟩
  obtain ⟨bk0, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((ProbComp.eval_map _ _) ▸
    Eq.mp (congrArg (fun p : ProbComp (MultiSyncSigProtoState S (m + 1) e.secParam) =>
      s0 ∈ p.eval.support) (multiSyncSigProtocol_init_eq S rounds cap msgCap e.secParam C)) hs0)
  exact repliesFitOn_of_pot
    (corruptRouter C (multiSyncSigProtocol S (m + 1) rounds cap msgCap e.secParam C))
    WordInterface.empty
    (WordInterface.exec (multiSyncSigPartyPort (m + 1)) (multiSyncSigRealNetPort (m + 1)))
    (B := B (e.secParam, e.aux)) (G := I0 e + G0 e) (Smax := Smax e) (L := L e)
    (fun s => s.2.corrupt = C) (fun s => tagSimPot rounds cS dS s.1.keys s.2.sessions)
    (fun q s y hcor hps hqB hy => multiSyncSigProtocol_step_le hsign (hinit e.secParam) hP hN hU
      q s y hcor hps hqB hy) oracle (hZB e.secParam e.aux) _ sO le_rfl rfl
    (by simp [tagSimPot, assocWeightSum, MultiSyncNetState.init, Smax])

private noncomputable def protoSessSize {m κ : ℕ} {S : WordSignatureScheme} (rounds cS dS : ℕ)
    (k : MultiBCSid (m + 1)) (sP : MultiSyncSigProtoState S (m + 1) κ) : ℕ :=
  (encSyncSigSimPadded m rounds cS dS
    ⟨tagSyncSigKeys k sP.1.keys, tagSyncSigNet k (sP.2.getSession k)⟩).length

private theorem protoGrowth_mono (m rounds cS dS : ℕ) :
    Monotone (fun q => protoGrowth m rounds cS dS q + 13) := fun _ _ h =>
  Nat.add_le_add_right (Nat.mul_le_mul_left _
    (by linarith [syncSigBatchExtra_mono (m + 1) cS dS h])) 13

private abbrev multiSyncSigRealKeyOf (m : ℕ) : MultiSyncSigRealQ (m + 1) → MultiBCSid (m + 1) :=
  Sum.elim (fun _ => ⟨0, 0⟩) fun nq => (multiSyncSigFullNetQEquiv (m + 1) nq).1

private theorem protoSessSize_step_upsert_le {m rounds cS dS κ ql repLen : ℕ}
    {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool,
      ∀ sig ∈ ((keyTaggedWordSig S (m + 1)).sign x.1 x.2).eval.support,
        sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (C : Finset (Fin (m + 1))) (sP : MultiSyncSigProtoState S (m + 1) κ)
    (k : MultiBCSid (m + 1))
    (q0 : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigFullNetQ (m + 1))
    {v} (net' : SyncNetState (m + 1) (SyncSignedChain (m + 1)))
    (hv : v ∈ (syncSigProtocolStep (keyTaggedWordSig S (m + 1)) k.sender rounds C q0
      (tagSyncSigKeys k sP.1.keys, tagSyncSigNet k (sP.2.getSession k))).eval.support)
    (hv2 : v.2 = (tagSyncSigKeys k sP.1.keys, tagSyncSigNet k net'))
    (hql : (match q0 with
      | .inl pq => ((syncSigPartyPort (m + 1)).query pq).length
      | .inr nq => ((syncSigFullNetPort (m + 1)).query nq).length) ≤ ql)
    (hrep : repLen ≤ 2 * (encSyncNetState m (sP.2.getSession k)).length + 13) :
    repLen ≤ protoSessSize rounds cS dS k sP + (protoGrowth m rounds cS dS ql + 13) ∧
      protoSessSize rounds cS dS k
          (sP.1, { sP.2 with sessions := upsertAssoc k net' sP.2.sessions }) ≤
        protoSessSize rounds cS dS k sP + (protoGrowth m rounds cS dS ql + 13) ∧
      ∀ k', k' ≠ k →
        protoSessSize rounds cS dS k'
            (sP.1, { sP.2 with sessions := upsertAssoc k net' sP.2.sessions }) =
          protoSessSize rounds cS dS k' sP := by
  have h0 := length_syncSigProtocolStep_le (rounds := rounds) hsign k.sender C q0 _
    (ProbComp.support_eval _ ▸ hv)
  rw [hv2] at h0
  have hpg := (Nat.le_add_right _ 13).trans (protoGrowth_mono m rounds cS dS hql)
  have hpks : (encSyncSigPks (m + 1) (sP.2.getSession k).pks).length ≤
      (encSyncSigPks (m + 1) (tagSyncSigNet k (sP.2.getSession k)).pks).length := by
    simp only [encSyncSigPks, length_encFinFn, tagSyncSigNet]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (sP.2.getSession k).pks i with _ | pk <;>
      enc_len [Option.map_none, Option.map_some, length_tagSyncSigMsg]
  have hpad : 2 * (encSyncNetState m (sP.2.getSession k)).length ≤
      protoSessSize rounds cS dS k sP := by
    have ⟨h1, h2⟩ := And.intro (length_encSyncNetState (sP.2.getSession k))
      (length_encSyncNetState (tagSyncSigNet k (sP.2.getSession k)))
    dsimp only [tagSyncSigNet] at h2 hpks
    change _ ≤ (encProd (encSyncSigSimRaw m) encUnary
      (⟨tagSyncSigKeys k sP.1.keys, tagSyncSigNet k (sP.2.getSession k)⟩, _)).length
    enc_len [encSyncSigSimRaw_apply, encSyncSigSimRawFields, tagSyncSigNet]
  refine ⟨hrep.trans (Nat.add_le_add hpad (Nat.le_add_left 13 _)), ?_,
    fun k' hne => by simp [protoSessSize, MultiSyncNetState.getSession, hne]⟩
  cases q0 <;> simpa only [protoSessSize, MultiSyncNetState.getSession, lookup_upsertAssoc,
    ↓reduceIte, Option.getD_some, syncSigProtoSimEquiv, Equiv.coe_fn_mk] using
    h0.trans (Nat.add_le_add_left hpg _)

private theorem multiSyncSigProtocol_sess_step_le {m rounds cS dS κ b : ℕ}
    {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool,
      ∀ sig ∈ ((keyTaggedWordSig S (m + 1)).sign x.1 x.2).eval.support,
        sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin (m + 1)))
    (q : (Fin (m + 1) × MultiSyncSigIn (m + 1)) ⊕ MultiSyncSigRealQ (m + 1))
    (sP : MultiSyncSigProtoState S (m + 1) κ) (y)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (multiSyncSigProtocol S (m + 1) rounds cap msgCap κ C)).handle q).run
        sP))) :
    let k := match q with | .inl (_, (k, _)) => k | .inr sq => multiSyncSigRealKeyOf m sq
    let ql := match q with
      | .inl (i, (_, x)) => ((syncSigPartyPort (m + 1)).query (i, x)).length
      | .inr sq => ((multiSyncSigRealNetPort (m + 1)).query sq).length
    ((WordInterface.protocol (multiSyncSigPartyPort (m + 1))
        (multiSyncSigRealNetPort (m + 1))).reply q y.1).length ≤
        protoSessSize rounds cS dS k sP + (protoGrowth m rounds cS dS ql + 13) ∧
      protoSessSize rounds cS dS k y.2 ≤
        protoSessSize rounds cS dS k sP + (protoGrowth m rounds cS dS ql + 13) ∧
      ∀ k', k' ≠ k →
        protoSessSize rounds cS dS k' y.2 = protoSessSize rounds cS dS k' sP := by
  have hc := closeEval_corruptRouter_multiSyncSigProtocol .. ▸
    mem_closeEval_of_mem_lowerWith_empty hy
  obtain ⟨⟨rep, net'⟩, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  have h13 (k ql) : 13 ≤ protoSessSize rounds cS dS k sP + (protoGrowth m rounds cS dS ql + 13) :=
    (Nat.le_add_left 13 _).trans (Nat.le_add_left _ _)
  have hpure {r} (h : (rep, net') ∈ (pure (r, sP.2) : ProbComp _).eval.support) :=
    Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ h))
  rcases q with ⟨i, k, x⟩ | (_ | nq)
  · dsimp only [multiSyncSigRoutedProtoStep] at hr ⊢
    split_ifs at hr
    · supp_cases hr [syncSigRoutedProtoStep, ProbComp.eval_map, PMF.map_comp] with ⟨u, hu, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hrl := (length_filterSyncSigOut_opt_le (msgCap κ) u.1).trans
        (length_syncSigProtocolStep_reply_le _ _ _ (.inl (i, x)) _ (ProbComp.support_eval _ ▸ hu))
      exact protoSessSize_step_upsert_le hsign C sP k (.inl (i, x)) u.2.2 (by
        rw [syncSigProtocolStep_keyTagged_inl, ProbComp.eval_map, PMF.mem_support_map_iff]
        exact ⟨u, hu, rfl⟩) rfl le_rfl (hrl.trans (Nat.le_succ _))
    · obtain ⟨rfl, rfl⟩ := hpure hr
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _, fun _ _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := hpure hr
    exact ⟨(show 1 ≤ 13 by decide).trans (h13 _ _), Nat.le_add_right _ _, fun _ _ => rfl⟩
  · dsimp only [multiSyncSigRoutedProtoStep, multiSyncSigRealKeyOf, Sum.elim_inr] at hr ⊢
    set kp := multiSyncSigFullNetQEquiv (m + 1) nq
    split_ifs at hr
    · supp_cases hr [syncSigRoutedProtoStep, ProbComp.eval_map, PMF.map_comp] with ⟨u, hu, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨v, hv, hveq⟩ := (PMF.mem_support_map_iff _ _ _).mp (by
        rw [← ProbComp.eval_map, syncSigProtocolStep_keyTagged_inr S kp.1 kp.1.sender rounds C
          kp.2 sP.1.keys (sP.2.getSession kp.1), ProbComp.eval_map, PMF.mem_support_map_iff]
        exact ⟨u, hu, rfl⟩)
      have hrl := length_syncSigProtocolStep_reply_le (taggedWordSig S kp.1) kp.1.sender C
        (.inr kp.2) (sP.1.keys, sP.2.getSession kp.1) (ProbComp.support_eval _ ▸ hu)
      exact protoSessSize_step_upsert_le hsign C sP kp.1 (.inr (tagSyncSigFullNetQ kp.1 kp.2))
        u.2.2 hv (Prod.mk.inj hveq).2
        ((length_tagSyncSigFullNetQ_equiv_le nq).2.trans (Nat.le_succ _))
        (Nat.add_le_add_right hrl 1)
    · obtain ⟨rfl, rfl⟩ := hpure hr
      exact ⟨((Nat.add_le_add_right (length_multiSyncSigNetReject_le nq) 1).trans
        (by decide : 11 ≤ 13)).trans (h13 _ _), Nat.le_add_right _ _, fun _ _ => rfl⟩

/-- Library theorem: per-session additive reply-length and state-growth bounds for
`multiSyncSigProtocol S n rounds cap msgCap` behind `corruptRouter C`, for every signature scheme
`S`, `n ≥ 1`, round count `rounds`, static corruption set `C`, and **arbitrary**
`cap, msgCap : ℕ → ℕ` (no `ComputableInPolyTime`, `PolynomiallyBounded`, or `S.EUFCMA` required;
`#1212`, `#10521`). Each activation modifies at most one `MultiBCSid n` session (with
`|encMultiBCSid n (keyOf sq)| ≤ |query sq|` on network queries) and leaves every other session's
size unchanged. -/
theorem exists_multiSyncSigProtocol_sessionBounds (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) :
    ∃ (keyOf : MultiSyncSigRealQ n → MultiBCSid n) (grow : ℕ → ℕ) (cI dI : ℕ)
      (size : ∀ κ, MultiBCSid n → MultiSyncSigProtoState S n κ → ℕ),
      (∀ sq, (encMultiBCSid n (keyOf sq)).length ≤
        ((multiSyncSigRealNetPort n).query sq).length) ∧
      Monotone grow ∧ ComputableInPolyTime grow encUnary encUnary ∧
      (∀ κ s, s ∈ (multiSyncSigProtocol S n rounds cap msgCap κ C).init.eval.support →
        ∀ k, size κ k s ≤ cI * (κ + (encMultiBCSid n k).length + 1) ^ dI) ∧
      ∀ (κ b : ℕ) (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n)
        (s : MultiSyncSigProtoState S n κ) (y),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
          (((corruptRouter C (multiSyncSigProtocol S n rounds cap msgCap κ C)).handle q).run s)) →
        let k := match q with | .inl (_, (k, _)) => k | .inr sq => keyOf sq
        let ql := match q with
          | .inl (i, (_, x)) => ((syncSigPartyPort n).query (i, x)).length
          | .inr sq => ((multiSyncSigRealNetPort n).query sq).length
        ((WordInterface.protocol (multiSyncSigPartyPort n)
            (multiSyncSigRealNetPort n)).reply q y.1).length ≤ size κ k s + grow ql ∧
          size κ k y.2 ≤ size κ k s + grow ql ∧
          ∀ k', k' ≠ k → size κ k' y.2 = size κ k' s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  obtain ⟨cS, dS, hsign⟩ := (keyTaggedWordSig S (m + 1)).sign_ppt.length_le
  obtain ⟨cI, dI, hinit⟩ := exists_tagSimInit_length_le S m rounds cS dS C
  refine ⟨multiSyncSigRealKeyOf m, fun q => protoGrowth m rounds cS dS q + 13, cI, dI,
    fun _ => protoSessSize rounds cS dS,
    Sum.rec (fun _ => by
        have := length_encNat_le_self 0
        change (encProd encNat (encFinEnum (Fin (m + 1))) (0, 0)).length ≤ _ + 1
        enc_len [encFinEnum_fin_apply, Fin.val_zero])
      fun nq => (length_tagSyncSigFullNetQ_equiv_le nq).1.trans (Nat.le_succ _),
    protoGrowth_mono m rounds cS dS, by realize_ppt [protoGrowth, syncSigBatchExtra],
    fun κ s hs k => ?_,
    fun _ _ q s y hy => by
      rcases q with ⟨_, _, _⟩ | _ <;>
        exact multiSyncSigProtocol_sess_step_le hsign cap msgCap C _ s y hy⟩
  obtain ⟨bk, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((ProbComp.eval_map _ _) ▸
    Eq.mp (congrArg (fun p : ProbComp (MultiSyncSigProtoState S (m + 1) κ) =>
      s ∈ p.eval.support) (multiSyncSigProtocol_init_eq S rounds cap msgCap κ C)) hs)
  simpa only [protoSessSize, MultiSyncNetState.getSession, MultiSyncNetState.init,
    List.lookup_nil, Option.getD_none, tagSyncSigNet, Option.map_none] using hinit κ bk k

private theorem multiSyncSigSim_exists_pot_bounds (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n)) :
    ∃ (pot : ∀ κ, MultiSyncSigSimState S n κ → ℕ)
      (gFn : ℕ → ℕ → ℕ → ℕ) (lFn : ℕ → ℕ → ℕ → ℕ → ℕ),
      ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => gFn t.1 t.2.1 t.2.2)
        (encProd encUnary (encProd encUnary encUnary)) encUnary ∧
      ComputableInPolyTime (fun t : (ℕ × ℕ) × (ℕ × ℕ) => lFn t.1.1 t.1.2 t.2.1 t.2.2)
        (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encUnary ∧
      (∀ κ s, s ∈ (multiSyncSigSim S n rounds cap κ C).init.eval.support → pot κ s = 0) ∧
      ∀ (κ b Qmax Smax : ℕ) (q : MultiSyncSigRealQ n) (s : MultiSyncSigSimState S n κ)
        (y : SyncSigRealR n × MultiSyncSigSimState S n κ),
        pot κ s ≤ Smax → ((multiSyncSigRealNetPort n).query q).length + 1 ≤ Qmax →
        y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net (multiSyncSigIdealNetPort n)) b
          (((multiSyncSigSim S n rounds cap κ C).handle q).run s)) →
        ((multiSyncSigRealNetPort n).reply y.1).length ≤ lFn κ b Qmax Smax ∧
          pot κ y.2 ≤ pot κ s + gFn κ b Qmax := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  obtain ⟨cS, dS, hsign⟩ := (keyTaggedWordSig S (m + 1)).sign_ppt.length_le
  obtain ⟨cR, dR, hrep⟩ := (syncSigIdealNetPort (m + 1)).exists_decodeReply_length_bound
  obtain ⟨cI, dI, hinit⟩ := exists_tagSimInit_length_le S m rounds cS dS C
  obtain ⟨cH, dH, hH⟩ := oppt_fin_exists_fst_length_le (m := m)
    (fun sd => isOraclePPTOn_syncSigSim_handle (keyTaggedWordSig S (m + 1)) sd rounds)
  obtain ⟨cU, dU, hU⟩ := (computable_untagSyncSigFullNetR m).polyBounded_length.exists_le
  let F0 := syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds
  let iFn (κ Qmax : ℕ) := cI * (κ + Qmax + 1) ^ dI
  let gFn (κ b Qmax : ℕ) := iFn κ Qmax + F0 *
    (8 * (m + 1) * syncSigBatchExtra (m + 1) cS dS (cR * (b + 1) ^ dR) +
      16 * Qmax + 16 * (m + 2))
  let xFn (κ b Qmax Smax : ℕ) := simCtxBound m κ b (Smax + iFn κ Qmax) Qmax
  let lFn (κ b Qmax Smax : ℕ) :=
    cH * xFn κ b Qmax Smax ^ dH + cU * (cH * xFn κ b Qmax Smax ^ dH) ^ dU + 11
  refine ⟨fun _ s => tagSimPot rounds cS dS s.keys.keys s.sessions, gFn, lFn,
    by realize_ppt [gFn, iFn, F0, syncSigBatchExtra], by realize_ppt [lFn, xFn, simCtxBound, iFn],
    fun κ s hs => ?_, fun κ b Qmax Smax q s y hps hqB hy => ?_⟩
  · obtain ⟨_, -, hEq⟩ := (PMF.mem_support_map_iff _ _ (s : MultiSyncSigSimState S (m + 1) κ)).mp
      (ProbComp.eval_map _ _ ▸ hs)
    exact congrArg (fun t : MultiSyncSigSimState S (m + 1) κ =>
      tagSimPot rounds cS dS t.keys.keys t.sessions) hEq.symm
  · rcases q with _ | nq <;> dsimp only [multiSyncSigSim, StateT.run] at hy
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨Nat.le_add_left 1 (_ + 10), Nat.le_add_right _ _⟩
    · split_ifs at hy
      · obtain ⟨hk, hql⟩ := length_tagSyncSigFullNetQ_equiv_le nq
        have hq' : ((multiSyncSigFullNetPort (m + 1)).query nq).length + 1 + 1 ≤ Qmax := hqB
        generalize multiSyncSigFullNetQEquiv (m + 1) nq = p at hy hk hql
        rcases p with ⟨k, iq⟩
        simp only [ProbOracleComp.lowerWith_map] at hy
        obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        obtain ⟨rT, hu, hrt⟩ := exists_mem_support_syncSigSim_keyTagged S k rounds κ b C iq
          ⟨s.keys.keys, (s.sessions.lookup k).getD { corrupt := C }⟩ hr
        let qT : SyncSigRealQ (m + 1) := .inr (tagSyncSigFullNetQ k iq)
        have hqT : ((syncSigRealNetPort (m + 1)).query qT).length ≤ Qmax :=
          (Nat.succ_le_succ hql).trans (Nat.le_of_succ_le hq')
        have hst := length_syncSigSim_handle_le (S := keyTaggedWordSig S (m + 1))
          hsign hrep k.sender ⟨κ, b, C⟩ qT _ hrt
        have hHr := hH k.sender ((⟨κ, b, C⟩, ⟨tagSyncSigKeys k s.keys.keys,
          tagSyncSigNet k ((s.sessions.lookup k).getD { corrupt := C })⟩), qT) _ hrt
        obtain ⟨hrT, hg⟩ := tagSim_step_le (Qmax := Qmax) (net₁ := r.2.net)
          (eQ := (syncSigRealNetPort (m + 1)).query) (qT := qT) (hinit κ s.keys k) hps
          (hk.trans (by omega)) hqT hHr hst (Nat.mul_le_mul_left F0 (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hqT) _) _))
        refine ⟨?_, hg⟩
        rw [← hu]
        cases rT with
        | inl o => exact hrT.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 11))
        | inr fr =>
          have hfr : ((syncSigFullNetPort (m + 1)).reply fr).length + 1 ≤
              cH * xFn κ b Qmax Smax ^ dH := hrT
          have huf := (hU fr).trans (Nat.mul_le_mul_left cU (Nat.pow_le_pow_left hfr dU))
          exact Nat.succ_le_succ (huf.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 10)))
      · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
        exact ⟨(Nat.succ_le_succ (length_multiSyncSigNetReject_le nq)).trans
          (Nat.le_add_left 11 _), Nat.le_add_right _ _⟩

/-- Library theorem: real-side `Computational.ExecCap` for `multiSyncSigProtocol S n rounds cap
msgCap` against any strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` (no
`SteadyAdversaryAdmissible` or `S.EUFCMA` required) and any environment `Z` satisfying
`HasPolyRequestCost` (no `Z.IsPPT` required), for **arbitrary** `cap, msgCap : ℕ → ℕ` (neither
`ComputableInPolyTime` nor `PolynomiallyBounded` required) and every static corruption set `C`
(`#1212`, `#10521`). -/
theorem execCap_multiSyncSigProtocol_of_cost (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) (cap msgCap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (multiSyncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiSyncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiSyncSigPartyPort n) control Z) :
    Computational.ExecCap (multiSyncSigPartyPort n) (multiSyncSigFullNetPort n) control
      (multiSyncSigProtocol S n rounds cap msgCap) A C Z :=
  ⟨(hA.liftAdversary (party := multiSyncSigPartyPort n)).replyCapOn_of_cost C Z hZ,
    protocolCap_multiSyncSigProtocol_of_cost S n rounds cap msgCap A C Z
      (hasPolyRequestCost_absorbAdversary (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
        control hA_cost C Z hZ)⟩

private theorem exists_party_take_bound (n : ℕ) [NeZero n] :
    ∃ cP dP : ℕ, ∀ (κ b : ℕ) (pq : Fin n × MultiSyncSigIn n) r,
      r ∈ OracleComp.support
        (ProbOracleComp.lowerWith
          (WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigIdealNetPort n)) b
          (ProbOracleComp.query (Sum.inl pq))) →
      ((multiSyncSigPartyPort n).reply r).length ≤
        cP * (2 * κ + 2 * b + Nat.card (Finset (Fin n)) + 3) ^ dP := by
  let iI := WordInterface.exec (multiSyncSigPartyPort n) (multiSyncSigIdealNetPort n)
  obtain ⟨bP, hbP, hleP⟩ := iI.exists_polyBounded_reply_take (n := n)
  obtain ⟨cP, dP, hcdP⟩ := hbP.exists_le
  refine ⟨cP, dP, fun κ b pq r hr => ?_⟩
  obtain ⟨u, hu, rfl⟩ := iI.exists_word_of_mem_support_lowerWith_query b _ hr
  have h1 := hleP ⟨κ, b, ∅⟩ (Sum.inl pq) u
  rw [List.take_of_length_le hu] at h1
  have hcor := length_encFinite_lt (∅ : Finset (Fin n))
  exact h1.trans ((hcdP _).trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left
    (by enc_len [encPPTParam_apply, encPPTParamFields]) dP)))

/-- Library theorem: ideal-side `Computational.ExecCap` for `DolevStrong.fMultiSyncSigWord n rounds
cap msgCap` paired with `multiSyncSigSim S n rounds cap` against any environment `Z` satisfying
`HasPolyRequestCost` (no `S.EUFCMA` or `Z.IsPPT` required), for **arbitrary** `cap, msgCap : ℕ → ℕ`
(neither `ComputableInPolyTime` nor `PolynomiallyBounded` required) and every static corruption set
`C` (`#1212`, `#10521`). -/
theorem execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost (S : WordSignatureScheme)
    (n : ℕ) [NeZero n] (rounds : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n))
    (hZ : HasPolyRequestCost (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n) Z) :
    Computational.ExecCap (multiSyncSigPartyPort n) (multiSyncSigBackPort n)
      (multiSyncSigRealNetPort n) (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (multiSyncSigSim S n rounds cap) C Z := by
  refine ⟨?_, protocolCap_fMultiSyncSigWord_of_cost n rounds cap msgCap _ C Z
    (hasPolyRequestCost_absorbAdversary_multiSyncSigSim S n rounds cap C Z hZ)⟩
  obtain ⟨pot, gFn, lFn, hgP, hlP, hinit, hstep⟩ :=
    multiSyncSigSim_exists_pot_bounds S n rounds cap C
  obtain ⟨cP, dP, hparty⟩ := exists_party_take_bound n
  obtain ⟨B, hB, hZB⟩ := hZ
  let KC := Nat.card (Finset (Fin n))
  let G (e : EnvParam) := gFn e.secParam e.replyBound (B (e.secParam, e.aux))
  let Smax (e : EnvParam) := B (e.secParam, e.aux) * G e
  let LP (e : EnvParam) := cP * (2 * e.secParam + 2 * e.replyBound + KC + 3) ^ dP
  let LD (e : EnvParam) := lFn e.secParam e.replyBound (B (e.secParam, e.aux)) (Smax e)
  have _ : ComputableInPolyTime G encEnvParam encUnary :=
    hgP.comp (by realize_ppt : ComputableInPolyTime (fun e : EnvParam =>
      (e.secParam, e.replyBound, B (e.secParam, e.aux))) encEnvParam _)
  have _ : ComputableInPolyTime LD encEnvParam encUnary :=
    hlP.comp (by realize_ppt [Smax] : ComputableInPolyTime (fun e : EnvParam =>
      ((e.secParam, e.replyBound), (B (e.secParam, e.aux), Smax e))) encEnvParam _)
  let party := multiSyncSigPartyPort n
  let netI := multiSyncSigIdealNetPort n
  let iI := WordInterface.exec party netI
  let iE := WordInterface.exec party (multiSyncSigRealNetPort n)
  refine ⟨fun e => max (LP e) (LD e), by realize_ppt [LP, KC], fun e _ oracle sO s0 hs0 => ?_⟩
  refine repliesFitOn_of_pot (liftAdversary (multiSyncSigSim S n rounds cap e.secParam C))
    iI iE (B := B (e.secParam, e.aux)) (G := G e) (Smax := Smax e) (L := max (LP e) (LD e))
    (fun _ => True) (pot e.secParam) (fun q s y _ hps hqB hy => ?_) oracle
    (hZB e.secParam e.aux) s0 sO le_rfl trivial (by simp [hinit e.secParam s0 hs0, Smax])
  rcases q with pq | rq
  · have hm := Eq.mp (congrArg (fun c => y ∈ OracleComp.support c)
      ((congrArg (ProbOracleComp.lowerWith iI e.replyBound)
        (liftAdversary_handle_inl (Out := SyncSigOut n (List Bool)) _ pq s)).trans
        (ProbOracleComp.lowerWith_map iI e.replyBound _ _))) hy
    obtain ⟨r₀, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hm
    exact ⟨trivial, (hparty e.secParam e.replyBound pq r₀ hr).trans (le_max_left _ _),
      Nat.le_add_right _ _⟩
  · have hm := (Set.ext_iff.mp (support_lowerWith_liftRightProgram (WordInterface.net party)
      (WordInterface.net netI) e.replyBound _) y).mp hy
    obtain ⟨hr, hg⟩ := hstep e.secParam e.replyBound (B (e.secParam, e.aux)) (Smax e) rq s y
      hps hqB hm
    exact ⟨trivial, hr.trans (le_max_right _ _), hg⟩

/-- Library theorem: ideal-side `Computational.ExecCap` for `DolevStrong.fMultiSyncSigWord n rounds
cap msgCap` paired with `compSim (multiSyncSigSim S n rounds cap) A` against any strict-PPT
adversary `A` satisfying `AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible` or
`S.EUFCMA` required) and any environment `Z` satisfying `HasPolyRequestCost` (no `Z.IsPPT`
required), for **arbitrary** `cap, msgCap : ℕ → ℕ` (neither `ComputableInPolyTime` nor
`PolynomiallyBounded` required) and every static corruption set `C` (`#1212`, `#10521`). -/
theorem execCap_fMultiSyncSigWord_compSim_multiSyncSigSim_of_cost (S : WordSignatureScheme)
    (n : ℕ) [NeZero n] (rounds : ℕ) (cap msgCap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (multiSyncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiSyncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiSyncSigPartyPort n) control Z) :
    Computational.ExecCap (multiSyncSigPartyPort n) (multiSyncSigBackPort n) control
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (compSim (multiSyncSigSim S n rounds cap) A) C Z := by
  refine ⟨?_, ?_⟩
  · obtain ⟨potD, gFn, lFn, hgP, hlP, hinitD, hstepD⟩ :=
      multiSyncSigSim_exists_pot_bounds S n rounds cap C
    obtain ⟨certA⟩ := hA
    obtain ⟨cAI, dAI, cAH, dAH, cAG, dAG, hinitA, hstepA⟩ := exists_net_step_bounds certA
    obtain ⟨cP, dP, hparty⟩ := exists_party_take_bound n
    obtain ⟨budget, hpoly, hsends⟩ := hA_cost
    obtain ⟨cM, dM, hcdM⟩ := hpoly.exists_le
    obtain ⟨B, hB, hZB⟩ := hZ
    let KC := Nat.card (Finset (Fin n))
    let M (e : EnvParam) := cM * (4 * e.secParam + (2 * KC + 6) + B (e.secParam, e.aux)) ^ dM
    let GD (e : EnvParam) := gFn e.secParam e.replyBound (M e)
    let SmaxD (e : EnvParam) := B (e.secParam, e.aux) * (GD e * M e)
    let LD (e : EnvParam) := lFn e.secParam e.replyBound (M e) (SmaxD e)
    let S0A (e : EnvParam) := gluePoly cAI dAI (2 * e.secParam + KC + 2)
    let GA (e : EnvParam) :=
      gluePoly cAG dAG (4 * e.secParam + 4 * LD e + 2 * KC + B (e.secParam, e.aux) + 6)
    let SmaxA (e : EnvParam) := S0A e + B (e.secParam, e.aux) * GA e
    let LA (e : EnvParam) := gluePoly cAH dAH
      (4 * e.secParam + 4 * LD e + 2 * KC + 2 * B (e.secParam, e.aux) + SmaxA e + 12)
    let LP (e : EnvParam) := cP * (2 * e.secParam + 2 * e.replyBound + KC + 3) ^ dP
    have _ : ComputableInPolyTime GD encEnvParam encUnary :=
      hgP.comp (by realize_ppt [M, KC] : ComputableInPolyTime (fun e : EnvParam =>
        (e.secParam, e.replyBound, M e)) encEnvParam _)
    have _ : ComputableInPolyTime LD encEnvParam encUnary :=
      hlP.comp (by realize_ppt [M, SmaxD, KC] : ComputableInPolyTime (fun e : EnvParam =>
        ((e.secParam, e.replyBound), (M e, SmaxD e))) encEnvParam _)
    refine ⟨fun e => max (LP e) (LA e), by realize_ppt [LP, LA, SmaxA, GA, S0A, KC, gluePoly],
      fun e _ oracle sO ⟨sA0, sD0⟩ hs0 => ?_⟩
    supp_cases hs0 [liftAdversary, compSim, Machine.liftRight, Machine.comp,
      ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, hsD0, _, hsA0, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hcor : (encFinite (Finset (Fin n)) C).length < KC := length_encFinite_lt C
    refine repliesFitOn_compSim_of_pot (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
      (multiSyncSigIdealNetPort n) control (multiSyncSigSim S n rounds cap e.secParam C)
      (A e.secParam C) (M := M e) (L_D := LD e) (G_D := GD e) (Smax_D := SmaxD e)
      (G_A := GA e) (Smax_A := SmaxA e) (potD e.secParam)
      (fun s => ((certA.codec e.secParam C).enc s).length)
      (fun pq r hr => (hparty e.secParam e.replyBound pq r hr).trans (le_max_left _ _))
      (hstepD e.secParam e.replyBound (M e) (SmaxD e))
      (fun q s hs hq => ⟨?_, fun y hy =>
        let ⟨hr, hg⟩ := hstepA e.secParam (LD e) (B (e.secParam, e.aux)) (SmaxA e) C q s y hs hq hy
        ⟨hr.trans (le_max_right _ _), hg⟩⟩)
      oracle (hZB e.secParam e.aux) sA0 sD0 sO le_rfl
      (by simp [hinitD e.secParam sD0 hsD0, SmaxD])
      (Nat.add_le_add_right (hinitA e.secParam C sA0 hsA0) _)
    have hst := hsends ⟨e.secParam, 0, C⟩ (control.query q) s
    rw [control.queryDecoder.decode_enc] at hst
    exact hst.mono ((hcdM (⟨e.secParam, 0, C⟩, control.query q)).trans
      (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left
        (by enc_len [encPPTParam_apply, encPPTParamFields]) dM)))
  · change Computational.ReplyCap _ _ _ _ _
      (absorbAdversary C (compSim (multiSyncSigSim S n rounds cap) A) Z)
    rw [absorbAdversary_compSim]
    exact (execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost S n rounds cap msgCap C
      (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
        control hA_cost C Z hZ)).2

/-! ### `Profile.execCut`-hardened witnesses and `EmulatesOn` under `S.EUFCMA` -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `(n, rounds)` over opaque
`fMultiSyncNet` with exponential-in-`n * rounds` padding; `dummyAdversary` only;
`HasPolyRequestCost` on environments; static-corruption pull-based word-port UC under `S.EUFCMA`,
not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing `dummyAdversary`
directly with `multiSyncSigSim S n rounds cap` into `multiSyncSigExecCutTarget`. -/
theorem multiSyncSig_execCut_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n)
      (multiSyncSigExecCutSource n (multiSyncSigRealNetPort n))
      (multiSyncSigExecCutTarget n rounds cap msgCap (multiSyncSigRealNetPort n))
      (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiSyncSigSim S n rounds cap) :=
  (multiSyncSig_dummy_witness S hS n rounds hcap hmsgCap).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_multiSyncSigProtocol_of_cost S n rounds cap msgCap
      (multiSyncSigRealNetPort n)
      (Adversary.isPPT_dummyAdversary n (multiSyncSigRealNetPort n))
      (steadyAdversaryAdmissible_dummy n (multiSyncSigRealNetPort n)).requestCostBounded C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1,
      execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost S n rounds cap msgCap C Z hZ.2⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, rounds)` over opaque
`fMultiSyncNet` with exponential-in-`n * rounds` padding; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; static-corruption pull-based word-port UC under `S.EUFCMA`,
not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing any
`multiSyncSigExecCutSource`-eligible adversary `A` with `compSim (multiSyncSigSim S n rounds cap) A`
into `multiSyncSigExecCutTarget`. -/
theorem multiSyncSig_execCut_admissible_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : (multiSyncSigExecCutSource n control).Eligible control A) :
    Computational.Witness (multiSyncSigPartyPort n) control
      (multiSyncSigExecCutSource n control)
      (multiSyncSigExecCutTarget n rounds cap msgCap control)
      (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      A (compSim (multiSyncSigSim S n rounds cap) A) :=
  (multiSyncSig_witness S hS n rounds hcap hmsgCap control A hA).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_multiSyncSigProtocol_of_cost S n rounds cap msgCap control
      hA.1 hA.2.requestCostBounded C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1,
      execCap_fMultiSyncSigWord_compSim_multiSyncSigSim_of_cost S n rounds cap msgCap control
        hA.1 hA.2.requestCostBounded C Z hZ.2⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, rounds)` over opaque
`fMultiSyncNet` with exponential-in-`n * rounds` padding; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; static-corruption pull-based word-port UC under `S.EUFCMA`,
not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened uniform strict-PPT
`Computational.EmulatesOn` of `(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).toProtocol` by
`multiSyncSigProtocol S n rounds cap msgCap` across all static corruption sets `C : Finset (Fin n)`
(for any `cap, msgCap` computable in polynomial time from unary `κ` to binary `encNat`, without
`PolynomiallyBounded`). -/
theorem multiSyncSig_emulatesOn_execCut_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiSyncSigPartyPort n) control
      (multiSyncSigExecCutSource n control)
      (multiSyncSigExecCutTarget n rounds cap msgCap control)
      (multiSyncSigProtocol S n rounds cap msgCap)
      (fMultiSyncSigWord n rounds cap msgCap).toProtocol :=
  fun _ hA => ⟨_, multiSyncSig_execCut_admissible_witness S hS n rounds hcap hmsgCap control hA⟩

/-! ### Uniform closed strict-PPT execution output laws -/

/-- For every strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` and every
`multiSyncSigExecCutSource`-admitted test `(C, Z)`, the output law (`ProbComp.eval`) of the
untruncated ideal execution of `(DolevStrong.fMultiSyncSigWord n rounds cap msgCap).toProtocol` with
`compSim (multiSyncSigSim S n rounds cap) A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)` (`#1212`, `#5293`, `#10521`; fixed `(S, n, rounds, cap, msgCap, control, A, C, Z)`, no
`S.EUFCMA`, `SteadyAdversaryAdmissible`, or `PolynomiallyBounded` on `cap`/`msgCap` required, not
ITM UC [Canetti2020]). Proved by absorbing `A` into `Z` along `exec_compSim` via
`Environment.IsPPT.absorbAdversary_of_reachable` and applying `isPPT_exec_of_reachable`. -/
theorem isPPT_ideal_exec_multiSyncSig_execCut (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (multiSyncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiSyncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R}
    (hZ : (multiSyncSigExecCutSource n control).Tests (multiSyncSigPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (fMultiSyncSigWord n rounds cap msgCap).toProtocol
      (compSim (multiSyncSigSim S n rounds cap) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := multiSyncSigPartyPort n)).replyCapOn_of_cost C Z hZ.2
  have hAZ := hZ.1.absorbAdversary_of_reachable hA C hcapA
  have hcostAZ := hasPolyRequestCost_absorbAdversary (multiSyncSigPartyPort n)
    (multiSyncSigRealNetPort n) control hA_cost C Z hZ.2
  have hcapI := execCap_fMultiSyncSigWord_multiSyncSigSim_of_cost S n rounds cap msgCap C _ hcostAZ
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiSyncSigInPort n))
    (fMultiSyncSigWord_isPPT n rounds hcap hmsgCap).toProtocol
    (multiSyncSigSim_isPPT S n rounds hcap) hAZ C hcapI.1 hcapI.2).congr fun κ z => by
      rw [exec_compSim]

/-- For every strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` and every
`multiSyncSigExecCutSource`-admitted test `(C, Z)`, the output law (`ProbComp.eval`) of the
untruncated real execution of `multiSyncSigProtocol S n rounds cap msgCap` with `A` is realized by
one uniform closed strict-PPT machine in `(1^κ, z)` (`#1212`, `#5293`, `#10521`; fixed
`(S, n, rounds, cap, msgCap, control, A, C, Z)`, no `S.EUFCMA`, `SteadyAdversaryAdmissible`, or
`PolynomiallyBounded` on `cap`/`msgCap` required, not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_multiSyncSig_execCut (S : WordSignatureScheme) (n : ℕ) [NeZero n]
    (rounds : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) Q R}
    (hA : A.IsPPT (multiSyncSigRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiSyncSigRealNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) Q R}
    (hZ : (multiSyncSigExecCutSource n control).Tests (multiSyncSigPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (multiSyncSigProtocol S n rounds cap msgCap) A C Z κ z) :=
  have hCap := execCap_multiSyncSigProtocol_of_cost S n rounds cap msgCap control
    hA hA_cost C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiSyncSigInPort n))
    (multiSyncSigProtocol_isPPT S n rounds hcap hmsgCap) hA hZ.1 C hCap.1 hCap.2

end Cslib.Crypto.Protocols.UC

end
