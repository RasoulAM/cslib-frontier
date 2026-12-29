/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordSim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordRealize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordExecCut
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Multi-Session Dolev–Strong Broadcast from EUF-CMA Signatures

Intermediate step toward `#1212`, advancing `#10521`. Removes the ideal signature-chain hybrid
`fMultiSyncSigWord` from multi-session, multi-sender, bounded-payload word-state Dolev–Strong
broadcast `multiDSWordProtocol` (adapted from [DolevStrong1983], §4, Theorem 3, pp. 662–663). For
any `WordSignatureScheme` `S`, `multiDSWordProtocolOfEUFCMA S n t cap msgCap` composes
`multiDSHybrid n t cap msgCap` with `multiSyncSigProtocol S n (t + 1) cap msgCap` over the
signature-free synchronous network and per-session round-`0` PKI `fMultiSyncNet`, sharing a single
`n`-party honest key table across all sessions via session-key-tagged signatures.

**This module stops at `Computational.Close` and real-side bounds.** Strict-PPT certification of
the composed simulator `multiDSWordSimOfEUFCMA` lives in
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordOfEUFCMARealize.lean`;
ideal-side `Computational.ExecCap`, the closed ideal `IsPPT` output law, and
`Computational.Profile.execCut`-hardened `Computational.Witness` and `Computational.EmulatesOn`
into `multiDSExecCutTarget` live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordOfEUFCMAExecCut.lean`.

## Proof structure

* **Exact reductions, zero-error endpoints, and concrete EUF-CMA bounds.** Absorbing `A` and
  `multiDSHybrid` into the environment turns the real execution into a dummy-adversary execution of
  `multiSyncSigProtocol` (`exec_multiDSWordProtocolOfEUFCMA_eq`) and, whenever
  `C.card ≤ t ∨ C = Finset.univ`, turns the ideal `fMultiBCWord` execution with
  `multiDSWordSimOfEUFCMA` into an execution of `fMultiSyncSigWord` with `multiSyncSigSim`
  (`eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq`). Applying
  `eval_exec_multiSyncSigProtocol_of_empty`, `eval_exec_multiSyncSigProtocol_of_univ`, and
  `advantage_multiSyncSigProtocol_le_eufCma` yields exact `0`-error simulation at `C = ∅` and
  `C = Finset.univ`, plus sampled and pointwise `(n - C.card)`-loss bounds against the existing
  `multiSyncSigForger` (with no `cap` loss factor and no `[NeZero n]` requirement).
* **Strict PPT of `multiDSHybrid` (`multiDSHybrid_isPPT`).** Extracts one `PPTCertificate` per
  sender from `dsHybrid_isPPT` (fixed at `κ = 0`), wraps them in `multiBCTableCodec`, and
  prefetches `readInbox` once on `stepParty` so non-inbox replies leave untouched sessions absent
  from the association list while inbox replies replay the prefetched word into `dsHybrid`'s
  certified handler via `IsOraclePPTOn.isOraclePPTOn_simulate`.
* **Per-session reachable reply caps (`replyCaps_multiDSHybrid_multiSyncSigProtocol`).** Unlike
  single-session `replyCaps_compose_dsHybrid`, total active round steps across sessions scale with
  `cap κ` (which need not be polynomially bounded). Because sessions are isolated apart from the
  immutable `SyncSigBoundedKeys` table, a pointwise invariant over all session keys `k` with
  `|encMultiBCSid n k| ≤ B (κ, z)` iterates the polynomial active-step blowup only `n * (t + 2)`
  times per session. This needs no computability or polynomial-growth hypothesis on `cap` or
  `msgCap`, and directly yields `execCap_multiDSWordProtocolOfEUFCMA_of_cost`,
  `multiDSWordOfEUFCMA_close_of_card_le`, and `isPPT_real_exec_multiDSWordOfEUFCMA`.

## Scope and model boundary

Every statement lives in this library's fixed-party, static-corruption, pull-based,
adversary-scheduled, uniform strict-PPT word-port UC model over `fMultiSyncNet` (per-session
round-`0` rogue-key-capable PKI, shared `n`-party honest keys, no `fMultiSyncSigWord` ideal setup).
No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Hardness assumption and hypotheses.** `S.EUFCMA` ([GoldwasserMicaliRivest1988]) is assumed only
  in `multiDSWordOfEUFCMA_close_of_card_le` and `multiDSWordOfEUFCMA_close`. The exact reductions,
  `C = ∅` / `C = Finset.univ` endpoints, and concrete `(n - C.card)`-loss bounds hold for all
  `n : ℕ` (including `n = 0`), all `cap, msgCap : ℕ → ℕ`, and unbounded `A, Z`. Reply caps and
  real-side `ExecCap` assume `[NeZero n]`, `AdversaryRequestCostBounded`, and `HasPolyRequestCost`
  (quantifying over untruncated replies; `#5293`, `#10521`), with arbitrary `cap, msgCap`. Strict
  PPT of `multiDSHybrid`, the absorbed environment, closeness, and the closed real execution
  additionally require `cap` and `msgCap` to be polynomial-time computable from unary `κ` to binary
  `encNat` (not `PolynomiallyBounded`, so e.g. `2 ^ κ` is allowed).
* **Fixed `(n, t)` and communication.** `n` and `t` are fixed constants, not functions of `κ`; the
  polynomial bounds have degree and constants growing with `n` and `t`. `multiDSHybrid` omits the
  two-value relay cap of [DolevStrong1983] (§4, Theorem 3), so the `O(n²)` communication bound is
  not claimed.
* **Not proved here.** `Protocol.IsPPT` for `multiDSWordProtocolOfEUFCMA` itself,
  `Computational.ConcreteEmulates` over `Computational.RuntimeBudget` (matching `OfEUFCMA.lean` and
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordRealize.lean`, as
  `WordSignatureScheme.EUFCMA` is asymptotic), and
  `Computational.EmulatesOn` (proved in `MultiWordOfEUFCMAExecCut.lean`) are not proved here.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.MultiDSSigFullNetQ`: full network query type of
  `multiDSWordProtocolOfEUFCMA` (reusing `DSSigFullNetR` for replies).
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordProtocolOfEUFCMA`: multi-session Dolev–Strong
  broadcast composed over `multiSyncSigProtocol`, with word ports
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSSigFullNetPort` and
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSSigRoutedNetPort`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordSimOfEUFCMA`: composed straight-line simulator
  against `fMultiBCWord`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSRoutedHybrid`: `multiDSHybrid` wrapped for
  composition with a subroutine behind static-corruption routing.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.exec_multiDSWordProtocolOfEUFCMA_eq`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq`: exact
  reductions of the real and ideal executions to `multiSyncSigProtocol` and `fMultiSyncSigWord`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_multiDSWordProtocolOfEUFCMA_of_empty`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_multiDSWordProtocolOfEUFCMA_of_univ`: exact
  `0`-error simulation when `C = ∅` or `C = Finset.univ`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.advantage_multiDSWordOfEUFCMA_le_eufCma`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.ucAdvantage_multiDSWordOfEUFCMA_le_eufCma`:
  sampled and pointwise `(n - C.card)`-loss concrete EUF-CMA bounds (threshold `t` and `t = n - 1`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSHybrid_isPPT`: uniform strict-PPT certificate for
  `multiDSHybrid`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.replyCaps_multiDSHybrid_of_sessionBounds`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.replyCaps_multiDSHybrid_multiSyncSigProtocol`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_multiDSWordProtocolOfEUFCMA_of_cost`:
  per-session reachable reply caps (generic and specialized to `multiSyncSigProtocol` via
  `exists_multiSyncSigProtocol_sessionBounds`) and real-side `Computational.ExecCap` for arbitrary
  `cap, msgCap`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_absorbHybrid_multiDSHybrid`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_multiDSWordOfEUFCMA`: strict PPT of the
  absorbed environment and the untruncated real execution's output law (no `S.EUFCMA`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMA_close_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMA_close`: asymptotic
  `Computational.Close` under `S.EUFCMA` for threshold `t` and dishonest majority (`t = n - 1`).

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3, pp. 662–663.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Cslib.Probability.ControlTime
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc lookup_map_pair map_pair_upsertAssoc)
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Protocol, simulator, and concrete EUF-CMA reductions -/

/-- Full network query type of `multiDSWordProtocolOfEUFCMA`: keyed Dolev–Strong party activations
beside the statically routed network port of `multiSyncSigProtocol`. Replies reuse
`DSSigFullNetR n`. -/
abbrev MultiDSSigFullNetQ (n : ℕ) : Type := MultiDSNetQ n ⊕ MultiSyncSigRealQ n

/-- Library construction (adapted from [DolevStrong1983], §4, Theorem 3): multi-session,
multi-sender, bounded-payload Dolev–Strong broadcast over `List Bool` payloads with
`fMultiSyncSigWord` replaced by `multiSyncSigProtocol S n (t + 1) cap msgCap` over
`fMultiSyncNet` and a shared `n`-party honest key table. -/
@[expose] def multiDSWordProtocolOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cap msgCap : ℕ → ℕ) :
    Protocol n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) :=
  compose (multiDSHybrid n t cap msgCap) (multiSyncSigProtocol S n (t + 1) cap msgCap)

/-- Library construction (no cited definition): straight-line dummy-adversary simulator for
`multiDSWordProtocolOfEUFCMA` against `fMultiBCWord`, composing `multiDSWordSim` above
`hybridSim (multiSyncSigSim S n (t + 1) cap)`. Its strict-PPT certificate is proved in
`MultiWordOfEUFCMARealize.lean`. -/
@[expose] def multiDSWordSimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) :=
  compSim (multiDSWordSim n t cap msgCap) (hybridSim (multiSyncSigSim S n (t + 1) cap))

section Concrete

variable {n : ℕ} {AdvQ AdvR : Type}

/-- The real execution of `multiDSWordProtocolOfEUFCMA` equals a dummy-adversary execution of
`multiSyncSigProtocol` with `A` and `multiDSHybrid` absorbed into the environment. Holds for all
`n : ℕ` (including `n = 0`) and arbitrary `cap, msgCap`. -/
theorem exec_multiDSWordProtocolOfEUFCMA_eq (S : WordSignatureScheme) (t : ℕ)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A C Z κ z =
      exec (multiSyncSigProtocol S n (t + 1) cap msgCap) (dummyAdversary n _ _) C
        (absorbHybrid C (multiDSHybrid n t cap msgCap) (absorbAdversary C A Z)) κ z := by
  rw [exec_eq_exec_dummy, multiDSWordProtocolOfEUFCMA, exec_compose_dummy]

/-- Whenever `C.card ≤ t ∨ C = Finset.univ`, the ideal `fMultiBCWord` execution with
`compSim (multiDSWordSimOfEUFCMA ..) A` has the same output law as `fMultiSyncSigWord` with
`multiSyncSigSim` and the absorbed environment. Holds for all `n : ℕ` and arbitrary
`cap, msgCap`. -/
theorem eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq (S : WordSignatureScheme) (t : ℕ)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) C Z κ z).eval =
      (exec (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol
        (multiSyncSigSim S n (t + 1) cap) C
        (absorbHybrid C (multiDSHybrid n t cap msgCap) (absorbAdversary C A Z)) κ z).eval := by
  rw [exec_compSim, multiDSWordSimOfEUFCMA,
    ← eval_exec_multiDSWordProtocol_eq_ideal_adv t cap msgCap _ C hC,
    exec_multiDSWordProtocol_eq_compose, eval_exec_compose_hybridSim]

/-- Exact `0`-error simulation when no party is corrupted (`C = ∅`), for every `S`, `n`, `t`,
`cap`, `msgCap`, `A`, `Z`, `κ`, and `z` (no `S.EUFCMA` or efficiency hypothesis). -/
theorem eval_exec_multiDSWordProtocolOfEUFCMA_of_empty (S : WordSignatureScheme) (t : ℕ)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A ∅ Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) ∅ Z κ z).eval := by
  rw [exec_multiDSWordProtocolOfEUFCMA_eq, eval_exec_multiSyncSigProtocol_of_empty,
    exec_compSim, absorbAdversary_dummy,
    eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq S t cap msgCap A ∅
      (.inl (by simp))]

/-- Exact `0`-error simulation when all parties are corrupted (`C = Finset.univ`), for every `S`,
`n`, `t`, `cap`, `msgCap`, `A`, `Z`, `κ`, and `z` (no `S.EUFCMA` or efficiency hypothesis). -/
theorem eval_exec_multiDSWordProtocolOfEUFCMA_of_univ (S : WordSignatureScheme) (t : ℕ)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A Finset.univ Z κ z).eval =
      (exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) Finset.univ Z κ z).eval := by
  rw [exec_multiDSWordProtocolOfEUFCMA_eq, eval_exec_multiSyncSigProtocol_of_univ,
    exec_compSim, absorbAdversary_dummy,
    eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq S t cap msgCap A Finset.univ (.inr rfl)]

/-- Concrete sampled EUF-CMA advantage bound with loss `n - C.card` (no `cap` factor) for
`multiDSWordProtocolOfEUFCMA` against `fMultiBCWord`, whenever `C.card ≤ t ∨ C = Finset.univ`.
Holds for all `n : ℕ` (including `n = 0`), arbitrary `cap, msgCap`, and unbounded `A, Z, draw`,
reusing `multiSyncSigForger` (`#1212`). -/
theorem advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le (S : WordSignatureScheme)
    (t : ℕ) (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled
          (exec (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A C Z) draw κ)
        (Computational.sampled (exec (fMultiBCWord n cap msgCap).toProtocol
          (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n (t + 1) cap msgCap C
          (absorbHybrid C (multiDSHybrid n t cap msgCap) (absorbAdversary C A Z)) draw)
          κ).eval := by
  simp only [Computational.sampled, exec_multiDSWordProtocolOfEUFCMA_eq,
    eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq S t cap msgCap A C hC]
  simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using
    advantage_multiSyncSigProtocol_le_eufCma S (t + 1) cap msgCap (dummyAdversary n _ _) C
      (absorbHybrid C (multiDSHybrid n t cap msgCap) (absorbAdversary C A Z)) draw κ

/-- Dishonest-majority (`t = n - 1`) specialization of
`advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le`, holding for every static corruption
set `C : Finset (Fin n)` and every `n : ℕ`. -/
theorem advantage_multiDSWordOfEUFCMA_le_eufCma (S : WordSignatureScheme)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
        (Computational.sampled
          (exec (multiDSWordProtocolOfEUFCMA S n (n - 1) cap msgCap) A C Z) draw κ)
        (Computational.sampled (exec (fMultiBCWord n cap msgCap).toProtocol
          (compSim (multiDSWordSimOfEUFCMA S n (n - 1) cap msgCap) A) C Z) draw κ) ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n (n - 1 + 1) cap msgCap C
          (absorbHybrid C (multiDSHybrid n (n - 1) cap msgCap) (absorbAdversary C A Z)) draw)
          κ).eval :=
  advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S (n - 1) cap msgCap A C
    (card_le_pred_or_eq_univ C) Z draw κ

/-- Pointwise `UC.advantage` specialization of
`advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le` at a fixed auxiliary word
`z : List Bool` (loss `n - C.card`, no `cap` factor), whenever `C.card ≤ t ∨ C = Finset.univ`. -/
theorem ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le (S : WordSignatureScheme)
    (t : ℕ) (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (multiDSWordProtocolOfEUFCMA S n t cap msgCap)
        (fMultiBCWord n cap msgCap).toProtocol
        A (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) C Z κ z ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n (t + 1) cap msgCap C
          (absorbHybrid C (multiDSHybrid n t cap msgCap) (absorbAdversary C A Z))
          (fun _ => pure z)) κ).eval := by
  simpa only [advantage, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind] using
    advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S t cap msgCap A C hC Z
      (fun _ => pure z) κ

/-- Dishonest-majority (`t = n - 1`) specialization of
`ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le`, holding for every static corruption
set `C : Finset (Fin n)` and every `n : ℕ`. -/
theorem ucAdvantage_multiDSWordOfEUFCMA_le_eufCma (S : WordSignatureScheme)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (multiDSWordProtocolOfEUFCMA S n (n - 1) cap msgCap)
        (fMultiBCWord n cap msgCap).toProtocol
        A (compSim (multiDSWordSimOfEUFCMA S n (n - 1) cap msgCap) A) C Z κ z ≤
      ((n - C.card : ℕ) : ℝ≥0) *
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S n (n - 1 + 1) cap msgCap C
          (absorbHybrid C (multiDSHybrid n (n - 1) cap msgCap) (absorbAdversary C A Z))
          (fun _ => pure z)) κ).eval :=
  ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S (n - 1) cap msgCap A C
    (card_le_pred_or_eq_univ C) Z κ z

end Concrete

/-! ### Word ports and strict-PPT certificate for `multiDSHybrid` -/

/-- Full network word port of `multiDSWordProtocolOfEUFCMA`. -/
abbrev multiDSSigFullNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiDSSigFullNetQ n) (DSSigFullNetR n) :=
  WordPort.sum (multiDSNetPort n) (multiSyncSigRealNetPort n)

/-- Statically routed network word port of `multiDSWordProtocolOfEUFCMA`. -/
abbrev multiDSSigRoutedNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)) :=
  WordPort.sum (multiBCPartyPort n) (multiDSSigFullNetPort n)

section HybridPPT

private structure HybCtx (n : ℕ) where
  param : PPTParam n
  raw : List (MultiBCSid n × List Bool)
  reqW : List Bool

noncomputable section

private enc_structure encHybCtx (n : ℕ) : HybCtx n where
  param : (encPPTParam n), raw : (encMultiBCRawTable n), reqW : encBits

private def hybSubCert (n t : ℕ) [NeZero n] (sd : Fin n) :
    PPTCertificate (dsHybrid n sd t (List Bool))
      (WordInterface.net (syncSigPartyPort n))
      (WordInterface.protocol (broadcastPartyPort n .bits) (dsNetPort n)) :=
  Classical.choice (dsHybrid_isPPT n sd t)

private abbrev hybSubCodec (n t : ℕ) [NeZero n] (C : Finset (Fin n)) (sd : Fin n) :
    WordCodec (DSHybridState n (List Bool)) :=
  (hybSubCert n t sd).codec 0 C

private def hybCodec (n t : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) :
    StateCodec (multiDSHybrid n t cap msgCap) :=
  fun _ C => multiBCTableCodec (hybSubCodec n t C)

private def hybInitBound (n t : ℕ) [NeZero n] : ℕ :=
  ∑ x : Fin n × Finset (Fin n), ((hybSubCodec n t x.2 x.1).enc {}).length

private def hybPrefetchHandler (n : ℕ) [NeZero n] (b : ℕ) (k : MultiBCSid n) (w : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := (syncSigPartyPort n).queryDecoder.decode req.2
  if ((syncSigInPort n).query q.2).length = 0 then pure w
  else List.take b <$> ProbOracleComp.query ((), (multiSyncSigPartyPort n).query (q.1, (k, q.2)))

private def hybRunSub (n t : ℕ) [NeZero n] (ch : Unit ⊕ Unit) (p : PPTParam n)
    (raw : List (MultiBCSid n × List Bool)) (k : MultiBCSid n) (qw : List Bool)
    (handler : Unit × List Bool → FunctionOracleComp Unit (List Bool)) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let sd := k.sender
  let sw := (raw.lookup k).elim ((hybSubCodec n t p.corrupted sd).enc {}) id
  (fun res : List Bool × List Bool => (res.1, encMultiBCRawTable n (upsertAssoc k res.2 raw))) <$>
    ProbOracleComp.simulate handler
      (wordHandle (dsHybrid n sd t (List Bool)) (WordInterface.net (syncSigPartyPort n))
        (WordInterface.protocol (broadcastPartyPort n .bits) (dsNetPort n))
        (hybSubCert n t sd).codec ⟨0, p.replyBound, p.corrupted⟩ (ch, qw) sw)

private def hybPartyProg (n t : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) (c : HybCtx n) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let q := (multiBCPartyPort n).queryDecoder.decode c.reqW
  let i := q.1
  let k := q.2.1
  let x := q.2.2
  if decide (i ∉ c.param.corrupted) && decide (k.sid < cap c.param.secParam) &&
      bcInputFits (msgCap c.param.secParam) x then
    hybRunSub n t (.inl ()) c.param c.raw k ((broadcastPartyPort n .bits).query (i, x))
      (fun _ => pure [])
  else pure ((multiBCPartyPort n).reply none, encMultiBCRawTable n c.raw)

private def hybNetCont (n t : ℕ) [NeZero n] (c : HybCtx n) (w : List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let q := (multiDSNetPort n).queryDecoder.decode c.reqW
  if decide (2 ≤ ((syncSigPartyPort n).reply
      ((syncSigPartyPort n).replyDecoder.decode w)).length) then
    hybRunSub n t (.inr ()) c.param c.raw q.1 (encFinEnum (Fin n) (DSNetQ.equivFin n q.2))
      (hybPrefetchHandler n c.param.replyBound q.1 w)
  else pure ((multiDSNetPort n).reply .ack, encMultiBCRawTable n c.raw)

private def hybNetProg (n t : ℕ) [NeZero n] (cap : ℕ → ℕ) (c : HybCtx n) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let q := (multiDSNetPort n).queryDecoder.decode c.reqW
  let k := q.1
  let i := DSNetQ.equivFin n q.2
  if decide (k.sid < cap c.param.secParam) && decide (i ∉ c.param.corrupted) then
    (List.take c.param.replyBound <$>
      ProbOracleComp.query ((), (multiSyncSigPartyPort n).query (i, (k, .readInbox)))) >>=
      fun w => hybNetCont n t c w
  else pure ((multiDSNetPort n).reply .ack, encMultiBCRawTable n c.raw)

private theorem hyb_raw_enc_eq {n t : ℕ} [NeZero n] (C : Finset (Fin n)) (sw : List Bool) :
    encMultiBCRawTable n (normMultiBCRawTable (hybSubCodec n t C) sw) =
      (multiBCTableCodec (hybSubCodec n t C)).enc
        ((multiBCTableCodec (hybSubCodec n t C)).decode sw) := by
  rw [normMultiBCRawTable_eq_map]
  exact (encMultiBCTable_eq_raw (fun sd => (hybSubCodec n t C sd).enc) _).symm

private theorem hyb_raw_lookup_eq {n t : ℕ} [NeZero n] (C : Finset (Fin n))
    (sw : List Bool) (k : MultiBCSid n) :
    ((normMultiBCRawTable (hybSubCodec n t C) sw).lookup k).elim
        ((hybSubCodec n t C k.sender).enc {}) id =
      (hybSubCodec n t C k.sender).enc
        ((((multiBCTableCodec (hybSubCodec n t C)).decode sw).lookup k).getD {}) := by
  rw [normMultiBCRawTable_eq_map,
    lookup_map_pair fun (j : MultiBCSid n) s => (hybSubCodec n t C j.sender).enc s]
  cases ((multiBCTableCodec (hybSubCodec n t C)).decode sw).lookup k <;> rfl

private theorem hyb_raw_upsert_eq {n t : ℕ} [NeZero n] (C : Finset (Fin n))
    (sw : List Bool) (k : MultiBCSid n) (s : DSHybridState n (List Bool)) :
    encMultiBCRawTable n (upsertAssoc k ((hybSubCodec n t C k.sender).enc s)
        (normMultiBCRawTable (hybSubCodec n t C) sw)) =
      (multiBCTableCodec (hybSubCodec n t C)).enc
        (upsertAssoc k s ((multiBCTableCodec (hybSubCodec n t C)).decode sw)) := by
  rw [normMultiBCRawTable_eq_map,
    ← map_pair_upsertAssoc fun (j : MultiBCSid n) v => (hybSubCodec n t C j.sender).enc v]
  exact (encMultiBCTable_eq_raw (fun sd => (hybSubCodec n t C sd).enc) _).symm

private theorem cpt_hybCtx (n : ℕ) :
    ComputableInPolyTime HybCtx.param (encHybCtx n) (encPPTParam n) ∧
      ComputableInPolyTime HybCtx.raw (encHybCtx n) (encMultiBCRawTable n) ∧
      ComputableInPolyTime HybCtx.reqW (encHybCtx n) encBits :=
  ⟨by realize_ppt, by realize_ppt, by realize_ppt⟩

private theorem cpt_hyb_notMem {n : ℕ} {i : HybCtx n → Fin n}
    (hi : ComputableInPolyTime i (encHybCtx n) (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun c => decide (i c ∉ c.param.corrupted)) (encHybCtx n) encBool :=
  (ComputableInPolyTime.of_finite (encIn := encProd (encFinEnum (Fin n))
    (encFinite (Finset (Fin n)))) (encOut := encBool) fun p => decide (p.1 ∉ p.2)).comp
    (hi.prod (by realize_ppt))

private theorem cpt_hyb_sidLt {n : ℕ} {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {k : HybCtx n → MultiBCSid n}
    (hk : ComputableInPolyTime k (encHybCtx n) (encMultiBCSid n)) :
    ComputableInPolyTime (fun c => decide ((k c).sid < cap c.param.secParam))
      (encHybCtx n) encBool :=
  ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hk) (hcap.comp (by realize_ppt))

private theorem oppt_hyb_pureRaw {n : ℕ} {γ : Type} {encG : γ ↪ List Bool} (rep : List Bool)
    {raw : γ → List (MultiBCSid n × List Bool)}
    (hraw : ComputableInPolyTime raw encG (encMultiBCRawTable n)) :
    IsOraclePPTOn (Operation := Unit) encG (encProd encBits encBits) fun x =>
      pure (rep, encMultiBCRawTable n (raw x)) :=
  ((ComputableInPolyTime.const rep).prod hraw.encoding_comp).isOraclePPTOn

private theorem cpt_zeroSecParam (n : ℕ) :
    ComputableInPolyTime (fun p : PPTParam n => (⟨0, p.replyBound, p.corrupted⟩ : PPTParam n))
      (encPPTParam n) (encPPTParam n) := by
  realize_ppt

private theorem oppt_hyb_runSub {n t : ℕ} [NeZero n] {γ : Type} {encG : γ ↪ List Bool}
    (ch : Unit ⊕ Unit) {param : γ → PPTParam n} {raw : γ → List (MultiBCSid n × List Bool)}
    {key : γ → MultiBCSid n} {qw : γ → List Bool}
    {handler : γ → Unit × List Bool → FunctionOracleComp Unit (List Bool)}
    (hp : ComputableInPolyTime param encG (encPPTParam n))
    (hraw : ComputableInPolyTime raw encG (encMultiBCRawTable n))
    (hkey : ComputableInPolyTime key encG (encMultiBCSid n))
    (hqw : ComputableInPolyTime qw encG encBits)
    (hhand : IsOraclePPTOn (encProd encG (encProd (encFinite Unit) encBits)) encBits
      fun z => handler z.1 z.2) :
    IsOraclePPTOn encG (encProd encBits encBits) fun x =>
      hybRunSub n t ch (param x) (raw x) (key x) (qw x) (handler x) := by
  have hp0 := (cpt_zeroSecParam n).comp hp
  have hC := (by realize_ppt : ComputableInPolyTime PPTParam.corrupted (encPPTParam n)
    (encFinite (Finset (Fin n)))).comp hp
  have hlk := ComputableInPolyTime.listLookup_with hraw hkey
  have hrun := IsOraclePPTOn.finite_cases (computable_multiBCSid_sender hkey) fun sd =>
    let hinit := (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin n)))
      (encOut := encBits) fun C => (hybSubCodec n t C sd).enc {}).comp hC
    let hsw := hlk.optionElimWithInput (body := fun _ w => w) hinit (.snd encG encBits)
    (hybSubCert n t sd).handle.isOraclePPTOn_simulate (operationEncoding := encFinite Unit)
      (handler := handler)
      (hp0.prod (((ComputableInPolyTime.const (encOut := encFinite (Unit ⊕ Unit)) ch).prod
        hqw).prod hsw)) hhand
  have hf := ComputableInPolyTime.fst encG (encProd encBits encBits)
  have hs := ComputableInPolyTime.snd encG (encProd encBits encBits)
  exact hrun.map_with (hs.fst'.prod
    (ComputableInPolyTime.upsertAssoc_with (hkey.comp hf) hs.snd' (hraw.comp hf)).encoding_comp)

private def hybDispatch (n t : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) (ch : Unit ⊕ Unit)
    (c : HybCtx n) : FunctionOracleComp Unit (List Bool × List Bool) :=
  match ch with
  | .inl () => hybPartyProg n t cap msgCap c
  | .inr () => hybNetProg n t cap c

private theorem hybRunSub_eq {n t : ℕ} [NeZero n] (p : PPTParam n) (sw : List Bool)
    (k : MultiBCSid n) (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSNetQ n)
    (handler : Unit × List Bool → FunctionOracleComp Unit (List Bool))
    {ch : Unit ⊕ Unit} {qw : List Bool}
    (hch : (WordInterface.protocol (broadcastPartyPort n .bits) (dsNetPort n)).channel q = ch)
    (hqw : (WordInterface.protocol (broadcastPartyPort n .bits) (dsNetPort n)).request q = qw) :
    hybRunSub n t ch p (normMultiBCRawTable (hybSubCodec n t p.corrupted) sw) k qw handler =
      (fun res : _ × DSHybridState n (List Bool) =>
          ((WordInterface.protocol (broadcastPartyPort n .bits) (dsNetPort n)).reply q res.1,
            (multiBCTableCodec (hybSubCodec n t p.corrupted)).enc
              (upsertAssoc k res.2
                ((multiBCTableCodec (hybSubCodec n t p.corrupted)).decode sw)))) <$>
        ProbOracleComp.simulate handler
          (ProbOracleComp.lowerWith (WordInterface.net (syncSigPartyPort n)) p.replyBound
            (((dsHybrid n k.sender t (List Bool) 0 p.corrupted).handle q).run
              ((((multiBCTableCodec (hybSubCodec n t p.corrupted)).decode sw).lookup k).getD
                {}))) := by
  subst hch
  subst hqw
  dsimp only [hybRunSub]
  rw [hyb_raw_lookup_eq, wordHandle, WordInterface.decodeQuery_request]
  refine (congrArg (fun s => _ <$> ProbOracleComp.simulate handler (_ <$>
      ProbOracleComp.lowerWith (WordInterface.net (syncSigPartyPort n)) p.replyBound
        (((dsHybrid n k.sender t (List Bool) 0 p.corrupted).handle q).run s)))
    (WordCodec.decode_enc ((hybSubCert n t k.sender).codec 0 p.corrupted) _)).trans ?_
  refine (congrArg (_ <$> ·) (ProbOracleComp.simulate_map handler _ _)).trans ?_
  refine (Functor.map_map _ _ _).trans (congrArg (· <$> _) (funext fun r => ?_))
  exact Prod.ext rfl (hyb_raw_upsert_eq p.corrupted sw k r.2)

private theorem hyb_net_branch_eq {n t : ℕ} [NeZero n] (p : PPTParam n) (sw : List Bool)
    (k : MultiBCSid n) (i : Fin n) (hi : i ∉ p.corrupted) (u : List Bool) :
    let raw := normMultiBCRawTable (hybSubCodec n t p.corrupted) sw
    let tbl := (multiBCTableCodec (hybSubCodec n t p.corrupted)).decode sw
    let w := u.take p.replyBound
    let dec := (syncSigPartyPort n).replyDecoder.decode w
    (if decide (2 ≤ ((syncSigPartyPort n).reply dec).length) then
      hybRunSub n t (.inr ()) p raw k (encFinEnum (Fin n) i)
        (hybPrefetchHandler n p.replyBound k w)
    else pure ((multiDSNetPort n).reply .ack, encMultiBCRawTable n raw)) =
      (fun res : DSNetR × List (MultiBCSid n × DSHybridState n (List Bool)) =>
        ((multiDSNetPort n).reply res.1,
          (multiBCTableCodec (hybSubCodec n t p.corrupted)).enc res.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (multiSyncSigPartyPort n)) p.replyBound
          (match dec with
          | some (.inbox r inbox) =>
            let step := dsRoundCompute k.sender t i r inbox ((tbl.lookup k).getD {})
            match step.2 with
            | some chains => do
              let _ ← ProbOracleComp.query
                (spec := partySpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)))
                (i, (k, .sendRound r chains))
              return (.ack, upsertAssoc k step.1 tbl)
            | none => return (.ack, upsertAssoc k step.1 tbl)
          | _ => return (.ack, tbl)) := by
  intro raw tbl w dec
  have htake (v : List Bool) : (v.take p.replyBound).take p.replyBound = v.take p.replyBound := by
    rw [List.take_take, Nat.min_self]
  let hd := hybPrefetchHandler n p.replyBound k w
  have hsim (inp : SyncSigIn n (List Bool)) :
      ProbOracleComp.simulate hd (ProbOracleComp.lowerWith (WordInterface.net (syncSigPartyPort n))
        p.replyBound (ProbOracleComp.query (i, inp))) =
      (syncSigPartyPort n).replyDecoder.decode <$> (List.take p.replyBound <$>
        if ((syncSigInPort n).query inp).length = 0 then pure w
        else List.take p.replyBound <$>
          ProbOracleComp.query ((), (multiSyncSigPartyPort n).query (i, (k, inp)))) := by
    simp only [hd, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, WordInterface.net, ProbOracleComp.simulate_map, hybPrefetchHandler,
      (syncSigPartyPort n).queryDecoder.decode_enc]
  rcases hdec : dec with _ | (⟨r, inbox⟩ | _) <;>
    try (
      rw [ite_eq_right (by simp [length_syncSigPartyPort_reply]),
        ProbOracleComp.lowerWith_pure, map_pure]
      exact congrArg (fun x => pure (_, x)) (hyb_raw_enc_eq p.corrupted sw))
  rw [ite_eq_left (by simp [length_syncSigPartyPort_reply])]
  refine (hybRunSub_eq (t := t) p sw k (.inr (.stepParty i)) hd rfl rfl).trans ?_
  dsimp only [dsHybrid, StateT.run, tbl]
  rw [ite_eq_right hi, ProbOracleComp.lowerWith_bind]
  refine (congrArg (_ <$> ·) (ProbOracleComp.simulate_bind hd _ _)).trans ?_
  rw [hsim, ite_eq_left (show ((syncSigInPort n).query .readInbox).length = 0 from rfl),
    map_pure, map_pure, show w.take p.replyBound = w from htake u,
    show (syncSigPartyPort n).replyDecoder.decode w = some (.inbox r inbox) from hdec, pure_bind]
  dsimp only
  cases (dsRoundCompute k.sender t i r inbox
      ((((multiBCTableCodec (hybSubCodec n t p.corrupted)).decode sw).lookup k).getD {})).2 with
  | none =>
    simp only [ProbOracleComp.lowerWith_pure]
    rfl
  | some chains =>
    have hne : ((syncSigInPort n).query (.sendRound r chains)).length ≠ 0 := by
      change (encSilentOption (encProd encNat (encChainSet n)) (some (r, chains))).length ≠ 0
      enc_len
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_bind]
    refine (congrArg (_ <$> ·) (ProbOracleComp.simulate_bind hd _ _)).trans ?_
    rw [hsim, ite_eq_right hne]
    simp only [Functor.map_map, htake, ProbOracleComp.lowerWith_pure, map_bind]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      WordInterface.net, Functor.map_map]
    rfl

private theorem hyb_wordHandle_eq {n t : ℕ} [NeZero n] (cap msgCap : ℕ → ℕ)
    (p : PPTParam n) (ch : Unit ⊕ Unit) (reqW sw : List Bool) :
    hybDispatch n t cap msgCap ch
        ⟨p, normMultiBCRawTable (hybSubCodec n t p.corrupted) sw, reqW⟩ =
      wordHandle (multiDSHybrid n t cap msgCap) (WordInterface.net (multiSyncSigPartyPort n))
        (WordInterface.protocol (multiBCPartyPort n) (multiDSNetPort n))
        (hybCodec n t cap msgCap) p (ch, reqW) sw := by
  rcases ch with ⟨⟩ | ⟨⟩ <;> dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum,
    WordInterface.net, hybDispatch, hybPartyProg, hybNetProg, hybNetCont, hybCodec]
  · rcases (multiBCPartyPort n).queryDecoder.decode reqW with ⟨i, k, x⟩
    dsimp only [multiDSHybrid, StateT.run]
    by_cases hg : i ∉ p.corrupted ∧ k.sid < cap p.secParam ∧
        bcInputFits (msgCap p.secParam) x = true
    · rw [ite_eq_left (by simp [hg.1, hg.2.1, hg.2.2]), ite_eq_left hg]
      refine (hybRunSub_eq (t := t) p sw k (.inl (i, x)) (fun _ => pure []) rfl rfl).trans ?_
      dsimp only [dsHybrid, StateT.run]
      rw [ite_eq_right hg.1]
      cases x <;> simp only [ProbOracleComp.lowerWith_pure, map_pure] <;> rfl
    · rw [ite_eq_right (by simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hg),
        ite_eq_right hg, ProbOracleComp.lowerWith_pure, map_pure, hyb_raw_enc_eq]
      rfl
  · rcases (multiDSNetPort n).queryDecoder.decode reqW with ⟨k, ⟨i⟩⟩
    dsimp only [multiDSHybrid, StateT.run, DSNetQ.equivFin, Equiv.coe_fn_mk]
    by_cases hg : k.sid < cap p.secParam ∧ i ∉ p.corrupted
    · rw [ite_eq_left (by simp [hg.1, hg.2]), ite_eq_left hg,
        ProbOracleComp.lowerWith_bind, map_bind, bind_map_left]
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        Functor.map_map, bind_map_left]
      refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun u => ?_)
      have hb := hyb_net_branch_eq (t := t) p sw k i hg.2 u
      dsimp only [ProbOracleComp.lowerWith, WordInterface.net] at hb ⊢
      rw [show (multiSyncSigPartyPort n).replyDecoder.decode (u.take p.replyBound) =
        (syncSigPartyPort n).replyDecoder.decode (u.take p.replyBound) from rfl]
      rcases hd : (syncSigPartyPort n).replyDecoder.decode (u.take p.replyBound) with
        _ | (_ | _) <;> rwa [hd] at hb
    · refine (ite_eq_right fun h => hg ⟨of_decide_eq_true (Bool.and_elim_left h),
        of_decide_eq_true (Bool.and_elim_right h)⟩).trans ?_
      rw [ite_eq_right hg, ProbOracleComp.lowerWith_pure, map_pure, hyb_raw_enc_eq]
      rfl

open ComputableInPolyTime (fst snd const length_bits decide_eq' unary_le')
open Finset (single_le_sum mem_univ)

private theorem oppt_hyb_party (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encHybCtx n) (encProd encBits encBits)
      (hybPartyProg n t cap msgCap) := by
  obtain ⟨hp, hraw, hreq⟩ := cpt_hybCtx n
  have hq := (multiBCPartyPort n).queryDecoder.computableInPolyTime.comp hreq
  exact .cond (((cpt_hyb_notMem hq.fst').bool_and' (cpt_hyb_sidLt hcap hq.snd'.fst')).bool_and'
      (computable_bcInputFits.comp ((hmsgCap.comp (by realize_ppt)).prod hq.snd'.snd')))
    (oppt_hyb_runSub (t := t) (.inl ()) (handler := fun _ _ => pure []) hp hraw hq.snd'.fst'
      (hq.fst'.prod hq.snd'.snd').encoding_comp (const []).isOraclePPTOn)
    (oppt_hyb_pureRaw ((multiBCPartyPort n).reply none) hraw)

private theorem oppt_hyb_net (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encHybCtx n) (encProd encBits encBits)
      (hybNetProg n t cap) := by
  obtain ⟨hp, hraw, hreq⟩ := cpt_hybCtx n
  have hq := (multiDSNetPort n).queryDecoder.computableInPolyTime.comp hreq
  have hi := hq.snd'.of_enc_eq (encD := encFinEnum (Fin n)) (g := fun c =>
    DSNetQ.equivFin n ((multiDSNetPort n).queryDecoder.decode c.reqW).2) fun _ => rfl
  have hrb : ComputableInPolyTime (fun c : HybCtx n => c.param.replyBound)
      (encHybCtx n) encUnary := by realize_ppt
  let eP := encProd (encHybCtx n) encBits
  have ⟨hcf, hcw⟩ := And.intro (fst (encHybCtx n) encBits) (snd (encHybCtx n) encBits)
  have hhf := fst eP (encProd (encFinite Unit) encBits)
  have hsq := (syncSigPartyPort n).queryDecoder.computableInPolyTime.comp
    (snd eP (encProd (encFinite Unit) encBits)).snd'
  have hhand := IsOraclePPTOn.ite (decide_eq' (length_bits.comp hsq.snd'.encoding_comp) (const 0))
    (hcw.comp hhf).isOraclePPTOn (IsOraclePPTOn.query_take (Operation := Unit) ()
      (hsq.fst'.prod ((hq.fst'.comp (hcf.comp hhf)).prod hsq.snd')).encoding_comp
      (hrb.comp (hcf.comp hhf)))
  have hrun := oppt_hyb_runSub (t := t) (encG := eP) (.inr ()) (handler := fun z =>
    hybPrefetchHandler n z.1.param.replyBound ((multiDSNetPort n).queryDecoder.decode z.1.reqW).1
      z.2) (hp.comp hcf) (hraw.comp hcf) (hq.fst'.comp hcf) (hi.comp hcf).encoding_comp hhand
  have hcont := IsOraclePPTOn.cond (unary_le' (const 2) (length_bits.comp
      ((syncSigPartyPort n).replyDecoder.computableInPolyTime.comp hcw).encoding_comp))
    hrun (oppt_hyb_pureRaw ((multiDSNetPort n).reply .ack) (hraw.comp hcf))
  have hq0 := IsOraclePPTOn.query_take (Operation := Unit) () (hi.prod (hq.fst'.prod
    (const (encOut := (syncSigInPort n).query) .readInbox))).encoding_comp hrb
  exact (IsOraclePPTOn.cond ((cpt_hyb_sidLt hcap hq.fst').bool_and' (cpt_hyb_notMem hi))
    (hq0.bind_with (second := hybNetCont n t) hcont)
    (oppt_hyb_pureRaw ((multiDSNetPort n).reply .ack) hraw)).of_eq fun _ => rfl

private def hybSubGrowthAt (n t : ℕ) [NeZero n] (p : PPTParam n) (w : List Bool) (sd : Fin n) : ℕ :=
  let pq := (multiBCPartyPort n).queryDecoder.decode w
  let nq := (multiDSNetPort n).queryDecoder.decode w
  let p0 : PPTParam n := ⟨0, p.replyBound, p.corrupted⟩
  (hybSubCert n t sd).growth p0 ((broadcastPartyPort n .bits).query (pq.1, pq.2.2)) +
    (hybSubCert n t sd).growth p0 (encFinEnum (Fin n) (DSNetQ.equivFin n nq.2))

private def hybGrowth (n t : ℕ) [NeZero n] (p : PPTParam n) (w : List Bool) : ℕ :=
  let pq := (multiBCPartyPort n).queryDecoder.decode w
  let nq := (multiDSNetPort n).queryDecoder.decode w
  4 * ((encMultiBCSid n pq.2.1).length + (encMultiBCSid n nq.1).length) +
    2 * hybInitBound n t + 2 * (∑ sd : Fin n, hybSubGrowthAt n t p w sd) + 3

private theorem hybRunSub_preserve {n t : ℕ} [NeZero n] (ch : Unit ⊕ Unit) (p : PPTParam n)
    (tbl : List (MultiBCSid n × DSHybridState n (List Bool))) (k : MultiBCSid n) (qw w : List Bool)
    (handler : Unit × List Bool → FunctionOracleComp Unit (List Bool))
    {res : List Bool × List Bool}
    (hres : res ∈ OracleComp.support (hybRunSub n t ch p
      (normMultiBCRawTable (hybSubCodec n t p.corrupted)
        ((multiBCTableCodec (hybSubCodec n t p.corrupted)).enc tbl)) k qw handler))
    (hk : (encMultiBCSid n k).length ≤
      (encMultiBCSid n ((multiBCPartyPort n).queryDecoder.decode w).2.1).length +
        (encMultiBCSid n ((multiDSNetPort n).queryDecoder.decode w).1).length)
    (hg : (hybSubCert n t k.sender).growth ⟨0, p.replyBound, p.corrupted⟩ qw ≤
      hybSubGrowthAt n t p w k.sender) :
    res.2.length ≤ ((multiBCTableCodec (hybSubCodec n t p.corrupted)).enc tbl).length +
      hybGrowth n t p w := by
  obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  have hu' := ProbOracleComp.support_simulate_subset _ _ hu
  rw [hyb_raw_lookup_eq, WordCodec.decode_enc] at hu'
  have hp := (hybSubCert n t k.sender).preserve ⟨0, p.replyBound, p.corrupted⟩ (ch, qw) _ u hu'
  obtain ⟨y, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu'
  have hup := (hyb_raw_upsert_eq (t := t) p.corrupted _ k y.2).trans <|
    congrArg (fun l => (multiBCTableCodec _).enc (upsertAssoc k y.2 l)) (WordCodec.decode_enc _ tbl)
  have hG := hg.trans (single_le_sum (f := hybSubGrowthAt n t p w) (by simp) (mem_univ k.sender))
  have hinit := single_le_sum (f := fun x : Fin n × Finset (Fin n) =>
    ((hybSubCodec n t x.2 x.1).enc {}).length) (by simp) (mem_univ (k.sender, p.corrupted))
  exact ((congrArg List.length hup).le.trans (length_encMultiBCTable_upsertAssoc_le _ tbl k {} y.2
    hinit hp)).trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hk) _) (Nat.mul_le_mul_left 2 hG)) 3) _)

private theorem hybGrowth_poly (n t : ℕ) [NeZero n] :
    PolyBounded (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => hybGrowth n t pair.1 pair.2) := by
  have hp0 := (cpt_zeroSecParam n).comp (fst (encPPTParam n) encBits)
  have hs := snd (encPPTParam n) encBits
  have hpq := (multiBCPartyPort n).queryDecoder.computableInPolyTime.comp hs
  have hnq := (multiDSNetPort n).queryDecoder.computableInPolyTime.comp hs
  have hsg : PolyBounded (fun a => (encProd (encPPTParam n) encBits a).length)
      (fun a => ∑ sd : Fin n, hybSubGrowthAt n t a.1 a.2 sd) := .sum .univ fun sd _ =>
    ((hybSubCert n t sd).growth_poly.comp
      (hp0.prod (hpq.fst'.prod hpq.snd'.snd').encoding_comp).polyBounded_length).add
    ((hybSubCert n t sd).growth_poly.comp (hp0.prod hnq.snd'.encoding_comp).polyBounded_length)
  dsimp only [hybGrowth]
  growth_poly [hpq.snd'.fst'.polyBounded_length, hnq.fst'.polyBounded_length, hsg]

private theorem hyb_preserve {n t : ℕ} [NeZero n] (cap msgCap : ℕ → ℕ)
    (p : PPTParam n) (ch : Unit ⊕ Unit) (w : List Bool)
    (tbl : List (MultiBCSid n × DSHybridState n (List Bool))) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (multiDSHybrid n t cap msgCap)
      (WordInterface.net (multiSyncSigPartyPort n))
      (WordInterface.protocol (multiBCPartyPort n) (multiDSNetPort n))
      (hybCodec n t cap msgCap) p (ch, w)
      ((hybCodec n t cap msgCap p.secParam p.corrupted).enc tbl))) :
    res.2.length ≤ ((hybCodec n t cap msgCap p.secParam p.corrupted).enc tbl).length +
      hybGrowth n t p w := by
  replace hres := Eq.mp
    (congrArg (res ∈ OracleComp.support ·) (hyb_wordHandle_eq cap msgCap p ch w _).symm) hres
  have hraw := (congrArg List.length ((hyb_raw_enc_eq (t := t) p.corrupted _).trans
    (congrArg _ (WordCodec.decode_enc _ tbl)))).le.trans (Nat.le_add_right _ (hybGrowth n t p w))
  rcases ch with ⟨⟩ | ⟨⟩ <;>
    dsimp only [hybDispatch, hybPartyProg, hybNetProg, hybNetCont, hybCodec] at hres ⊢
    <;> split_ifs at hres <;> try exact OracleComp.eq_of_mem_supportWith_pure hres ▸ hraw
  · exact hybRunSub_preserve _ _ tbl _ _ w _ hres (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · obtain ⟨_, -, hc⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
    split_ifs at hc <;> try exact OracleComp.eq_of_mem_supportWith_pure hc ▸ hraw
    exact hybRunSub_preserve _ _ tbl _ _ w _ hc (Nat.le_add_left _ _) (Nat.le_add_left _ _)

end

open ComputableInPolyTime (fst snd const)

/-- For every fixed `n ≥ 1`, `t : ℕ`, and polynomial-time computable `cap, msgCap : ℕ → ℕ` (from
unary `κ` to binary `encNat`; no `PolynomiallyBounded` needed), `multiDSHybrid n t cap msgCap` is
uniform strict PPT over `(multiBCPartyPort n, multiDSNetPort n, multiSyncSigPartyPort n)`. -/
theorem multiDSHybrid_isPPT (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (multiDSHybrid n t cap msgCap).IsPPT (multiBCPartyPort n) (multiDSNetPort n)
      (multiSyncSigPartyPort n) := by
  let eR := encProd (encProd (encFinite (Unit ⊕ Unit)) encBits) encBits
  let sc (p : PPTParam n) := hybSubCodec n t p.corrupted
  have hnorm (sd : Fin n) := ((hybSubCert n t sd).normalize.comp
    (((cpt_zeroSecParam n).comp (fst (encPPTParam n) encBits)).prod (snd _ _))).of_enc_eq
    (encD := encBits) (g := fun p => (sc p.1 sd).enc ((sc p.1 sd).decode p.2)) fun _ => rfl
  have hnm := computable_multiBCTable_normalize sc hnorm
  have ⟨hp, hr⟩ := And.intro (fst (encPPTParam n) eR) (snd (encPPTParam n) eR)
  have hctx := encHybCtx_mk_polyTime n hp
    ((computable_multiBCTable_normRaw sc hnorm).comp (hp.prod hr.snd')) hr.fst'.snd'
  exact ⟨{
    codec := hybCodec n t cap msgCap
    init := (const (encOut := encBits) []).isPPTOn.congr fun _ => rfl
    handle := (IsOraclePPTOn.finite_cases (branch := fun ch x => hybDispatch n t cap msgCap ch
        ⟨x.1, normMultiBCRawTable (sc x.1) x.2.2, x.2.1.2⟩) hr.fst'.fst'
      fun | .inl () => (oppt_hyb_party n t hcap hmsgCap).preprocess hctx
          | .inr () => (oppt_hyb_net n t hcap).preprocess hctx).of_eq fun ⟨p, ⟨ch, w⟩, sw⟩ =>
      hyb_wordHandle_eq cap msgCap p ch w sw
    normalize := hnm, growth := hybGrowth n t, growth_poly := hybGrowth_poly n t
    preserve := fun p ⟨ch, w⟩ => hyb_preserve cap msgCap p ch w }⟩

end HybridPPT

/-! ### Per-session reachable reply caps below `multiDSHybrid` -/

/-- `multiDSHybrid` wrapped for composition with a subroutine whose network port has queries `SQ`
and replies `SR`, behind static-corruption routing. -/
abbrev multiDSRoutedHybrid {n : ℕ} (t : ℕ) (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (SQ SR : Type) :=
  routeCorrupt C (hybridWrap (NQ := SQ) (NR := SR) (multiDSHybrid n t cap msgCap κ C))

section Reachable

private abbrev mHybIface {n : ℕ} [NeZero n] {SQ SR : Type} (subNet : WordPort SQ SR) :=
  WordInterface.exec (multiBCPartyPort n)
    (WordPort.sum (multiBCPartyPort n) (WordPort.sum (multiDSNetPort n) subNet))

private abbrev mSubKey {n : ℕ} {SQ : Type} (keyOf : SQ → MultiBCSid n) :
    (Fin n × MultiSyncSigIn n) ⊕ SQ → MultiBCSid n
  | .inl (_, (k, _)) => k
  | .inr sq => keyOf sq

private abbrev mSubQLen {n : ℕ} [NeZero n] {SQ SR : Type} (subNet : WordPort SQ SR) :
    (Fin n × MultiSyncSigIn n) ⊕ SQ → ℕ
  | .inl (i, (_, x)) => ((syncSigPartyPort n).query (i, x)).length
  | .inr sq => (subNet.query sq).length

private def mRelayLen (n t : ℕ) (grow : ℕ → ℕ) (x : ℕ) : ℕ :=
  (2 * n + 6) * (x + grow (2 * n + 1)) + 6 * n + 2 * t + 10

private def mActiveSize (n t : ℕ) (grow : ℕ → ℕ) (x : ℕ) : ℕ :=
  8 * (x + grow (2 * n + 1)) + 4 + grow (mRelayLen n t grow x)

private def mSessInv {n : ℕ} {St : Type} (t B G : ℕ) (size : MultiBCSid n → St → ℕ) (X : ℕ → ℕ)
    (rem : ℕ) (tbl : List (MultiBCSid n × DSHybridState n (List Bool))) (sP : St) : Prop :=
  rem ≤ B ∧ ∀ k : MultiBCSid n, (encMultiBCSid n k).length ≤ B →
    (encDSHybridState n ((tbl.lookup k).getD {})).length + size k sP + rem * G ≤
      X (n * (t + 2) - dsStepsLeft n t ((tbl.lookup k).getD {}))

private abbrev MSubStepBound {n : ℕ} [NeZero n] {SQ SR ιI : Type} {I : ιI → Type}
    (b : ℕ) (iI : WordInterface I) (subNet : WordPort SQ SR)
    (P : Machine I (protocolSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) SQ SR))
    (keyOf : SQ → MultiBCSid n) (size : MultiBCSid n → P.State → ℕ) (grow : ℕ → ℕ) : Prop :=
  ∀ q (s : P.State) y,
    y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((P.handle q).run s)) →
    ((WordInterface.protocol (multiSyncSigPartyPort n) subNet).reply q y.1).length ≤
        size (mSubKey keyOf q) s + grow (mSubQLen subNet q) ∧
      size (mSubKey keyOf q) y.2 ≤ size (mSubKey keyOf q) s + grow (mSubQLen subNet q) ∧
      ∀ k', k' ≠ mSubKey keyOf q → size k' y.2 = size k' s

open Function (iterate_succ_apply' monotone_iterate_of_id_le)
open Nat (le_add_left le_add_right sub_le le_succ_of_le succ_le_succ zero_le)

section

variable {n t κ b : ℕ} [NeZero n] {SQ SR ιI : Type} {I : ιI → Type} {iI : WordInterface I}
  {subNet : WordPort SQ SR}
  {P : Machine I (protocolSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) SQ SR)}
  {keyOf : SQ → MultiBCSid n} {size : MultiBCSid n → P.State → ℕ} {grow : ℕ → ℕ}

private theorem mSub_query_fits {L M R : ℕ} (hgm : Monotone grow)
    (hP : MSubStepBound b iI subNet P keyOf size grow)
    (q : (Fin n × MultiSyncSigIn n) ⊕ SQ) (s : P.State)
    (hqM : mSubQLen subNet q ≤ M) (hR : size (mSubKey keyOf q) s + grow M ≤ R) (hRL : R ≤ L) :
    RepliesFitPost P iI (WordInterface.protocol (multiSyncSigPartyPort n) subNet) b L
      (ProbOracleComp.query q) s fun r s' =>
        ((WordInterface.protocol (multiSyncSigPartyPort n) subNet).reply q r).length ≤ R ∧
          size (mSubKey keyOf q) s' ≤ size (mSubKey keyOf q) s + grow M ∧
          ∀ k', k' ≠ mSubKey keyOf q → size k' s' = size k' s :=
  .query fun y hy => by
    obtain ⟨hr, hs, ho⟩ := hP q s y hy
    have := hgm hqM
    exact ⟨by omega, by omega, by omega, ho⟩

private abbrev mSessStepOk {n : ℕ} (t : ℕ) (grow : ℕ → ℕ) (δ x : ℕ)
    (s0 s1 : DSHybridState n (List Bool)) (p0 p1 : ℕ) : Prop :=
  (dsStepsLeft n t s1 ≤ dsStepsLeft n t s0 ∧
    (encDSHybridState n s1).length + p1 ≤ (encDSHybridState n s0).length + p0 + δ) ∨
  (dsStepsLeft n t s1 + 1 ≤ dsStepsLeft n t s0 ∧
    (encDSHybridState n s1).length + p1 ≤ mActiveSize n t grow x)

omit [NeZero n] in
private theorem mSessInv_of_single {B G rem c : ℕ} {X : ℕ → ℕ} (hXm : Monotone X)
    (hXstep : ∀ j, X (j + 1) = mActiveSize n t grow (X j) + X j)
    {tbl tbl' : List (MultiBCSid n × DSHybridState n (List Bool))} {sP sP' : P.State}
    (hinv : mSessInv t B G size X (rem + c) tbl sP) (k : MultiBCSid n)
    (hoH : ∀ k', k' ≠ k → tbl'.lookup k' = tbl.lookup k')
    (hoP : ∀ k', k' ≠ k → size k' sP' = size k' sP)
    (hk : mSessStepOk t grow (c * G) (X (n * (t + 2) - dsStepsLeft n t ((tbl.lookup k).getD {})))
      ((tbl.lookup k).getD {}) ((tbl'.lookup k).getD {}) (size k sP) (size k sP')) :
    mSessInv t B G size X rem tbl' sP' :=
  ⟨(le_add_right _ _).trans hinv.1, fun k' hk' => by
    have hp := Nat.add_mul rem c G ▸ hinv.2 k' hk'
    rcases eq_or_ne k' k with rfl | hne
    · rcases hk with ⟨hs, hl⟩ | ⟨hs, hl⟩
      · exact le_trans (by omega) (hXm (Nat.sub_le_sub_left hs _))
      · have := dsStepsLeft_le n t ((tbl.lookup k').getD {})
        exact (Nat.add_le_add hl (by omega)).trans ((hXstep _).symm.le.trans (hXm (by omega)))
    · exact (hoH k' hne).symm ▸ (hoP k' hne).symm ▸ (by omega)⟩

private theorem repliesFitPost_multiDSHybrid_stepParty {L x : ℕ} (hgm : Monotone grow)
    (hP : MSubStepBound b iI subNet P keyOf size grow)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (k : MultiBCSid n) (i : Fin n)
    (tbl : List (MultiBCSid n × DSHybridState n (List Bool))) (sP : P.State)
    (hx : (encDSHybridState n ((tbl.lookup k).getD {})).length + size k sP ≤ x)
    (hL : mActiveSize n t grow x ≤ L) :
    RepliesFitPost P iI (WordInterface.protocol (multiSyncSigPartyPort n) subNet) b L
      (liftParty (((multiDSHybrid n t cap msgCap κ C).handle (.inr (k, .stepParty i))).run tbl)) sP
      fun y s' => (∀ k', k' ≠ k → y.2.lookup k' = tbl.lookup k') ∧
        (∀ k', k' ≠ k → size k' s' = size k' sP) ∧
        mSessStepOk t grow (grow (2 * n + 1)) x ((tbl.lookup k).getD {}) ((y.2.lookup k).getD {})
          (size k sP) (size k s') := by
  have hi := i.isLt
  let eQ := encProd (encFinEnum (Fin n)) (encSilentOption (encProd encNat (encChainSet n)))
  dsimp only [multiDSHybrid, StateT.run, mSessStepOk, mActiveSize] at hL ⊢
  split_ifs <;> try exact .pure ⟨fun _ _ => rfl, fun _ _ => rfl, .inl ⟨le_rfl, le_add_right _ _⟩⟩
  rw [liftParty_bind, liftParty_query]
  refine (mSub_query_fits hgm hP (.inl (i, (k, .readInbox))) sP (M := 2 * n + 1)
    (R := x + grow (2 * n + 1))
    (show (eQ (i, none)).length ≤ _ by enc_len [eQ, encFinEnum_fin_apply])
    (Nat.add_le_add_right ((le_add_left _ _).trans hx) _) (by omega)).bind
    fun r? s₁ ⟨hrep, hs₁, ho₁⟩ => ?_
  have hs₁' : size k s₁ ≤ size k sP + grow (2 * n + 1) := hs₁
  rcases r? with _ | (⟨rd, inbox⟩ | _) <;> try exact .pure ⟨fun _ _ => rfl, ho₁,
    .inl ⟨le_rfl, (Nat.add_le_add_left hs₁' _).trans (Nat.add_assoc ..).ge⟩⟩
  change ((syncSigPartyPort n).reply _).length ≤ _ at hrep
  simp only [length_syncSigPartyPort_reply] at hrep
  dsimp only
  rcases length_dsRoundCompute_le (t := t) k.sender i rd inbox ((tbl.lookup k).getD {}) with
    hnoop | ⟨hdrop, hrd, hH, hch⟩
  · exact hnoop ▸ .pure ⟨fun _ h => by simp [h], ho₁, .inl (by
      simpa only [lookup_upsertAssoc, ↓reduceIte, Option.getD_some] using ⟨le_rfl, by omega⟩)⟩
  cases hs2 : (dsRoundCompute k.sender t i rd inbox ((tbl.lookup k).getD {})).2 with
  | none => exact .pure ⟨fun _ h => by simp [h], ho₁, .inr (by
      simpa only [lookup_upsertAssoc, ↓reduceIte, Option.getD_some] using ⟨hdrop.ge, by omega⟩)⟩
  | some chains =>
    have ⟨hc, hrl⟩ := And.intro (hch chains hs2) ((length_encNat_le_self rd).trans hrd)
    have hmul : (2 * n + 2) * (encChainSet n inbox).length + 4 * x ≤
        (2 * n + 6) * (x + grow (2 * n + 1)) := by nlinarith
    have hsend : (eQ (i, some (rd, chains))).length ≤ mRelayLen n t grow x := by
      enc_len [eQ, mRelayLen, encFinEnum_fin_apply]
    rw [liftParty_bind, liftParty_query]
    exact (mSub_query_fits hgm hP (.inl (i, (k, .sendRound rd chains))) s₁ hsend (R := L)
      (show size k s₁ + grow (mRelayLen n t grow x) ≤ L by omega) le_rfl).bind
      fun _ s₂ ⟨_, hs₂, ho₂⟩ => .pure ⟨fun _ h => by simp [h],
        fun k' h => (ho₂ k' h).trans (ho₁ k' h), .inr <| by
          simp only [lookup_upsertAssoc, ↓reduceIte, Option.getD_some, mSubKey] at hs₂ ⊢
          omega⟩

private theorem mHyb_routed_step {B rem : ℕ} {X : ℕ → ℕ}
    (hkeyOf : ∀ sq, (encMultiBCSid n (keyOf sq)).length ≤ (subNet.query sq).length)
    (hgm : Monotone grow) (hXm : Monotone X)
    (hXstep : ∀ j, X (j + 1) = mActiveSize n t grow (X j) + X j)
    (hP : MSubStepBound b iI subNet P keyOf size grow)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (q)
    (tbl : List (MultiBCSid n × DSHybridState n (List Bool))) (sP : P.State)
    (hinv : mSessInv t B (grow (B + 2 * n + 1) + 2) size X
      (rem + (mHybIface subNet).requestCost (.inr q)) tbl sP) :
    RepliesFitPost P iI (WordInterface.protocol (multiSyncSigPartyPort n) subNet) b
      (X (n * (t + 2) + 1) + grow B + 3)
      (((multiDSRoutedHybrid t cap msgCap κ C SQ SR).handle q).run tbl) sP fun y s' =>
        ((mHybIface subNet).reply q y.1).length ≤ X (n * (t + 2) + 1) + grow B + 3 ∧
          mSessInv t B (grow (B + 2 * n + 1) + 2) size X rem y.2 s' := by
  have hcB : (mHybIface subNet).requestCost (.inr q) ≤ B := (le_add_left _ _).trans hinv.1
  have hadd {u v M m : ℕ} (h1 : u ≤ v + grow M) (hM : M ≤ B + 2 * n + 1) :
      u ≤ v + (m + 1) * (grow (B + 2 * n + 1) + 2) := by nlinarith [hgm hM]
  have hs0 {tbl' sP'} := mSessInv_of_single (tbl' := tbl') (sP' := sP') hXm hXstep hinv
  have hkeep := hs0 ⟨0, 0⟩ (fun _ _ => rfl) (fun _ _ => rfl) (.inl ⟨le_rfl, le_add_right _ _⟩)
  let W := hybridWrap (NQ := SQ) (NR := SR) (multiDSHybrid n t cap msgCap κ C)
  have hrw {α L} {p₁ p₂ : ProbOracleComp _ α} {post} (h : p₁ = p₂) := (congrArg (RepliesFitPost P
    iI (WordInterface.protocol (multiSyncSigPartyPort n) subNet) b L · sP post) h).mpr
  rcases q with ⟨i, k, x⟩ | (⟨i, k, x⟩ | (⟨k, ⟨i⟩⟩ | sq))
  · refine hrw (routeCorrupt_handle_inl C W i (k, x) tbl) ?_
    dsimp only [W, hybridWrap, multiDSHybrid, StateT.run]
    split_ifs with _ hg <;> try exact .pure ⟨zero_le _, hkeep⟩
    obtain ⟨u, hu, hst, hrep, hlen⟩ :=
      dsHybrid_handle_party (t := t) (κ := κ) k.sender i x C ((tbl.lookup k).getD {})
    simp only [dsHybrid, StateT.run, hg.1, ↓reduceIte] at hu
    have hkl : 2 * (encMultiBCSid n k).length + ((broadcastPartyPort n .bits).query (i, x)).length ≤
        ((multiBCPartyPort n).query (i, (k, x))).length :=
      length_multiBCKeyedParty_query_le (broadcastInputPort .bits) i k x
    have hqB : ((multiBCPartyPort n).query (i, (k, x))).length + 1 ≤ B := hcB
    have hpot := (hinv.2 k (by omega)).trans (hXm (by omega : _ ≤ n * (t + 2) + 1))
    cases x <;> dsimp only at hu <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure
        (Eq.mpr (congrArg (u ∈ OracleComp.support ·) hu) (by simp)) <;>
      dsimp only at hst hrep hlen <;>
      exact .pure ⟨(show _ ≤ _ from hrep).trans (by omega), hs0 k (fun _ h => by simp [h])
        (fun _ _ => rfl) (.inl (by
          simpa only [lookup_upsertAssoc, ↓reduceIte, Option.getD_some] using ⟨hst.le,
            (by nlinarith : _ ≤ _ + _ + ((multiBCPartyPort n).query (i, (k, _))).length.succ *
              (grow (B + 2 * n + 1) + 2))⟩))⟩
  · refine hrw (routeCorrupt_handle_inr_inl C W i (k, x) tbl) ?_
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, W, hybridWrap, multiDSHybrid, StateT.run,
      not_true_eq_false, false_and] <;> exact .pure ⟨(le_rfl : _ ≤ 1).trans (by omega), hkeep⟩
  · have hqB : (encProd (encMultiBCSid n) (dsNetPort n).query (k, _)).length + 3 ≤ B := hcB
    refine hrw (routeCorrupt_handle_inr_inr C W _ tbl)
      (.map (hrw (hybridWrap_handle_inr_inl (multiDSHybrid n t cap msgCap κ C) _ tbl) (.map ?_)))
    exact (repliesFitPost_multiDSHybrid_stepParty hgm hP cap msgCap C k i tbl sP
      ((le_add_right _ _).trans (hinv.2 k (by enc_len at hqB)))
      ((le_add_right _ _).trans <| (hXstep _).symm.le.trans <|
        (hXm (Nat.add_le_add_right (sub_le _ _) 1)).trans (by omega))).mono fun _ _ ⟨hH, hS, h⟩ =>
      ⟨(le_rfl : _ ≤ 2).trans (by omega),
        hs0 k hH hS (h.imp_left fun ⟨hs, hl⟩ => ⟨hs, hadd hl (by omega)⟩)⟩
  · have hqB : (subNet.query sq).length + 3 ≤ B := hcB
    have hpot := (hinv.2 _ ((hkeyOf sq).trans (by omega))).trans (hXm (le_succ_of_le (sub_le _ _)))
    refine hrw (routeCorrupt_handle_inr_inr C W _ tbl)
      (.map (hrw (hybridWrap_handle_inr_inr (multiDSHybrid n t cap msgCap κ C) sq tbl) (.map ?_)))
    exact (mSub_query_fits hgm hP (.inr sq) sP (M := B) (R := X (n * (t + 2)).succ + grow B)
      ((le_add_right _ 3).trans hqB) (by omega : size (keyOf sq) sP + grow B ≤ _)
      (le_add_right _ 3)).mono fun _ _ ⟨r, s, o⟩ => ⟨le_succ_of_le (succ_le_succ (succ_le_succ r)),
        hs0 (keyOf sq) (fun _ _ => rfl) o (.inl ⟨le_rfl,
          hadd (M := B) ((Nat.add_le_add_left s _).trans (Nat.add_assoc ..).ge) (by omega)⟩)⟩

end

/-- Generic per-session reachable reply caps for `multiDSHybrid` over any subroutine family `P`
whose activations each affect at most one `MultiBCSid n` session with monotone, polynomial-time
computable additive reply-excess and state-growth bound `grow`. Multi-session analogue of
`replyCaps_dsHybrid_of_activationBounds`: iterates the active-step blowup only `n * (t + 2)` times
per session, with no computability or polynomial-growth hypothesis on `cap` or `msgCap`. -/
theorem replyCaps_multiDSHybrid_of_sessionBounds {n t : ℕ} [NeZero n] {SQ SR ιI : Type}
    {I : ιI → Type} {iI : WordInterface I} {subNet : WordPort SQ SR}
    {P : ℕ → Finset (Fin n) →
      Machine I (protocolSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)) SQ SR)}
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (keyOf : SQ → MultiBCSid n)
    (hkeyOf : ∀ sq, (encMultiBCSid n (keyOf sq)).length ≤ (subNet.query sq).length)
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSNetQ n ⊕ SQ))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSNetR ⊕ SR))}
    (hZ : HasPolyRequestCost (multiBCPartyPort n)
      (WordPort.sum (multiBCPartyPort n) (WordPort.sum (multiDSNetPort n) subNet)) Z)
    {grow i₀ : EnvParam → ℕ → ℕ}
    (hgm : ∀ e, Monotone (grow e))
    (hgrow : ∀ z : EnvParam → ℕ, ComputableInPolyTime z encEnvParam encUnary →
      ComputableInPolyTime (fun e => grow e (z e)) encEnvParam encUnary)
    (hi₀ : ∀ z : EnvParam → ℕ, ComputableInPolyTime z encEnvParam encUnary →
      ComputableInPolyTime (fun e => i₀ e (z e)) encEnvParam encUnary)
    (size : ∀ κ, MultiBCSid n → (P κ C).State → ℕ)
    (hinit : ∀ (e : EnvParam) (s) (_ : s ∈ (P e.secParam C).init.eval.support)
      (k : MultiBCSid n) (b : ℕ), (encMultiBCSid n k).length ≤ b →
        size e.secParam k s ≤ i₀ e b)
    (hP : ∀ (e : EnvParam) (q) (s : (P e.secParam C).State) (y),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI e.replyBound
        (((P e.secParam C).handle q).run s)) →
      let k := match q with | .inl (_, (k, _)) => k | .inr sq => keyOf sq
      let ql := match q with
        | .inl (i, (_, x)) => ((syncSigPartyPort n).query (i, x)).length
        | .inr sq => (subNet.query sq).length
      ((WordInterface.protocol (multiSyncSigPartyPort n) subNet).reply q y.1).length ≤
          size e.secParam k s + grow e ql ∧
        size e.secParam k y.2 ≤ size e.secParam k s + grow e ql ∧
        ∀ k', k' ≠ k → size e.secParam k' y.2 = size e.secParam k' s) :
    Computational.ReplyCap P iI (multiSyncSigPartyPort n) subNet C
        (fun κ z => (multiDSRoutedHybrid t cap msgCap κ C SQ SR).link (Z κ z)) ∧
      Computational.ReplyCap
        (fun κ set => (multiDSRoutedHybrid t cap msgCap κ set SQ SR).comp (P κ set))
        iI (multiBCPartyPort n)
        (WordPort.sum (multiBCPartyPort n) (WordPort.sum (multiDSNetPort n) subNet)) C Z := by
  obtain ⟨B, hB, hZB⟩ := hZ
  let b (e : EnvParam) := B (e.secParam, e.aux)
  let X (e : EnvParam) (j : ℕ) := (fun x => mActiveSize n t (grow e) x + x)^[j]
    ((encDSHybridState n {}).length + i₀ e (b e) + b e * (grow e (b e + 2 * n + 1) + 2))
  have hb : ComputableInPolyTime b encEnvParam encUnary := by realize_ppt [b]
  have _ := hgrow (fun _ => 2 * n + 1) (.const _)
  have hX (j : ℕ) : ComputableInPolyTime (fun e => X e j) encEnvParam encUnary :=
    Nat.rec (((ComputableInPolyTime.const _).unary_add' (hi₀ b hb)).unary_add'
      (hb.unary_mul' ((hgrow _ (by realize_ppt)).unary_add' (.const 2)))) (fun k ih => by
      have _ := hgrow (fun e => mRelayLen n t (grow e) (X e k)) (by realize_ppt [mRelayLen])
      simp only [show ∀ e, X e (k + 1) = mActiveSize n t (grow e) (X e k) + X e k from
        fun _ => iterate_succ_apply' _ k _]
      realize_ppt [mActiveSize]) j
  have hlim := ((hX (n * (t + 2) + 1)).unary_add' (hgrow b hb)).unary_add' (.const 3)
  have hXm (e) : Monotone (X e) := fun _ _ h => monotone_iterate_of_id_le (le_add_left · _) h _
  have hfit (e : EnvParam) (sP) (hs : sP ∈ (P e.secParam C).init.eval.support) :=
    RepliesFitPost.runFrom_comp_of_inv (P := P e.secParam C) (iE := mHybIface subNet)
      (W := multiDSRoutedHybrid t cap msgCap e.secParam C SQ SR) (iI := iI) (b := e.replyBound)
      (mSessInv t (b e) (grow e (b e + 2 * n + 1) + 2) (size e.secParam) (X e))
      (fun _ => mHyb_routed_step hkeyOf (hgm e) (hXm e) (iterate_succ_apply' _ · _)
        (fun q' => by rcases q' with ⟨_, _, _⟩ | _ <;> exact hP e _) cap msgCap C)
      (hZB e.secParam e.aux) [] sP ⟨le_rfl, fun k hk => (hXm e (zero_le _)).trans' <|
        Nat.add_le_add_right (Nat.add_le_add_left (hinit e sP hs k _ hk) _) _⟩
  refine ⟨⟨_, hlim, fun e _ o s p h => ((hfit e p h).1.map (post := fun _ _ => True)).1 _ o s⟩,
    ⟨_, hlim, fun e _ o sO ⟨_, sP⟩ hs0 => ?_⟩⟩
  supp_cases hs0 [Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, hsP, _, hsH, hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact (PMF.mem_support_pure_iff _ _).mp hsH ▸ (hfit e sP hsP).2 _ o sO

/-- Per-session reachable reply caps for `multiDSHybrid` composed with `multiSyncSigProtocol`
against any `HasPolyRequestCost` environment `Z`: both on `multiSyncSigProtocol`'s replies to the
absorbed environment and on `multiDSWordProtocolOfEUFCMA`'s replies to `Z`. Holds for every
signature scheme `S`, threshold `t`, static corruption set `C`, and arbitrary `cap, msgCap : ℕ → ℕ`
(no `ComputableInPolyTime`, `PolynomiallyBounded`, `S.EUFCMA`, or `Environment.IsPPT` required). -/
theorem replyCaps_multiDSHybrid_multiSyncSigProtocol {n : ℕ} [NeZero n]
    (S : WordSignatureScheme) (t : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))}
    (hZ : HasPolyRequestCost (multiBCPartyPort n) (multiDSSigRoutedNetPort n) Z) :
    Computational.ReplyCap
        (fun κ set => corruptRouter set (multiSyncSigProtocol S n (t + 1) cap msgCap κ set))
        WordInterface.empty (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n) C
        (absorbHybrid C (multiDSHybrid n t cap msgCap) Z) ∧
      Computational.ReplyCap
        (fun κ set => corruptRouter set (multiDSWordProtocolOfEUFCMA S n t cap msgCap κ set))
        WordInterface.empty (multiBCPartyPort n) (multiDSSigRoutedNetPort n) C Z := by
  obtain ⟨keyOf, grow, cI, dI, size, hkeyOf, hgm, hgrow, hinit, hstep⟩ :=
    exists_multiSyncSigProtocol_sessionBounds S n (t + 1) cap msgCap C
  have hcaps := replyCaps_multiDSHybrid_of_sessionBounds (t := t)
    (P := fun κ set => corruptRouter set (multiSyncSigProtocol S n (t + 1) cap msgCap κ set))
    cap msgCap C keyOf hkeyOf hZ (grow := fun _ => grow)
    (i₀ := fun e b => cI * (e.secParam + b + 1) ^ dI) (fun _ => hgm)
    (fun _ hz => hgrow.comp hz) (fun _ _ => by realize_ppt) size
    (fun e s hs k b hk => (hinit e.secParam s hs k).trans
      (Nat.mul_le_mul_left cI (Nat.pow_le_pow_left (by omega) dI)))
    (fun e q s y hy => by
      rcases q with ⟨_, _, _⟩ | _ <;> exact hstep e.secParam e.replyBound _ s y hy)
  exact ⟨hcaps.1, by
    simpa only [multiDSWordProtocolOfEUFCMA, compose, corruptRouter_comp] using hcaps.2⟩

end Reachable

/-! ### Real-side `ExecCap`, asymptotic closeness, and closed real `IsPPT` -/

section Asymptotic

variable {n : ℕ} [NeZero n] {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
  {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
    (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
  {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR}

/-- Real-side `Computational.ExecCap` for `multiDSWordProtocolOfEUFCMA`, for every signature scheme
`S`, threshold `t`, static corruption set `C`, and arbitrary `cap, msgCap : ℕ → ℕ` (none of
`S.EUFCMA`, `ComputableInPolyTime` on `cap`/`msgCap`, `SteadyAdversaryAdmissible`, or
`Environment.IsPPT` is required; `#1212`, `#10521`). -/
theorem execCap_multiDSWordProtocolOfEUFCMA_of_cost (S : WordSignatureScheme) (t : ℕ)
    (cap msgCap : ℕ → ℕ)
    (hA : A.IsPPT (multiDSSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.ExecCap (multiBCPartyPort n) (multiDSSigFullNetPort n) control
      (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A C Z :=
  ⟨(hA.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ,
    (replyCaps_multiDSHybrid_multiSyncSigProtocol S t cap msgCap C
      (hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
        control hA_cost C Z hZ)).2⟩

/-- The absorbed environment running `multiDSHybrid`, `A`, and `Z` against `multiSyncSigProtocol` is
uniform strict PPT, for every fixed `n ≥ 1`, `t`, static corruption set `C`, and polynomial-time
computable `cap, msgCap : ℕ → ℕ` (unary to binary `encNat`). -/
theorem isPPT_absorbHybrid_multiDSHybrid (t : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hA : A.IsPPT (multiDSSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : Z.IsPPT (multiBCPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    (absorbHybrid C (multiDSHybrid n t cap msgCap) (absorbAdversary C A Z)).IsPPT
      (multiSyncSigPartyPort n) (multiSyncSigRealNetPort n) :=
  let hparty := WordPort.computable_partyIndex (n := n) (multiBCInputPort n)
  let hρ := multiDSHybrid_isPPT n t hcap hmsgCap
  let ⟨lim, hlim, hreach⟩ := ((hρ.hybridWrap (nq := multiSyncSigRealNetPort n)).routeCorrupt
    hparty).replyCapOn_of_cost C (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
        control hA_cost C Z hZ_cost)
  Environment.IsPPT.absorbHybrid_of_reachable hparty
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ_cost))
    hρ C lim hlim hreach

/-- Intermediate step toward `#1212` (weaker than `Computational.EmulatesOn`; see
`MultiWordOfEUFCMAExecCut.lean` for the `Profile.execCut`-hardened emulation): under `S.EUFCMA`,
the real execution of `multiDSWordProtocolOfEUFCMA` is computationally close to
`fMultiBCWord n cap msgCap` with `compSim (multiDSWordSimOfEUFCMA ..) A` whenever
`C.card ≤ t ∨ C = Finset.univ`, with no `fMultiSyncSigWord` ideal setup. Fixed `n ≥ 1` and `t`,
static corruption, `AdversaryRequestCostBounded` (no `SteadyAdversaryAdmissible`),
`HasPolyRequestCost` (`#5293`, `#10521`), `cap`/`msgCap` computable `encUnary → encNat` (not
necessarily `PolynomiallyBounded`), without the two-value relay cap of [DolevStrong1983], not ITM
UC [Canetti2020]. -/
theorem multiDSWordOfEUFCMA_close_of_card_le (S : WordSignatureScheme) (hS : S.EUFCMA)
    (t : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hA : A.IsPPT (multiDSSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (hZ : Z.IsPPT (multiBCPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.Close (exec (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A C Z)
      (exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) C Z) := by
  have hcl := multiSyncSig_close S hS n (t + 1) hcap hmsgCap (dummyAdversary n _ _) C
    (absorbHybrid C (multiDSHybrid n t cap msgCap) (absorbAdversary C A Z))
    (by simpa only [absorbAdversary_dummy] using
      isPPT_absorbHybrid_multiDSHybrid t hcap hmsgCap hA hA_cost C hZ hZ_cost)
    (by simpa only [Computational.ProtocolCap, absorbAdversary_dummy] using
      (replyCaps_multiDSHybrid_multiSyncSigProtocol S t cap msgCap C
        (hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
          control hA_cost C Z hZ_cost)).1)
  exact (Computational.Close.of_eval_eq fun κ z =>
    congrArg ProbComp.eval (exec_multiDSWordProtocolOfEUFCMA_eq S t cap msgCap A C Z κ z)).trans
    (hcl.trans (Computational.Close.of_eval_eq fun κ z => by
      rw [eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq S t cap msgCap A C hC,
        exec_compSim, absorbAdversary_dummy]))

/-- Dishonest-majority (`t = n - 1`) specialization of `multiDSWordOfEUFCMA_close_of_card_le`, with
the same model boundary (`#1212`, `#5293`, `#10521`; not ITM UC [Canetti2020]): closeness holds for
every static corruption set `C : Finset (Fin n)`. -/
theorem multiDSWordOfEUFCMA_close (S : WordSignatureScheme) (hS : S.EUFCMA)
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hA : A.IsPPT (multiDSSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : Z.IsPPT (multiBCPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.Close (exec (multiDSWordProtocolOfEUFCMA S n (n - 1) cap msgCap) A C Z)
      (exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA S n (n - 1) cap msgCap) A) C Z) :=
  multiDSWordOfEUFCMA_close_of_card_le S hS (n - 1) hcap hmsgCap hA hA_cost C
    (card_le_pred_or_eq_univ C) hZ hZ_cost

/-- The output law (`ProbComp.eval`) of the untruncated real execution of
`multiDSWordProtocolOfEUFCMA` is realized by one uniform closed strict-PPT machine in `(1^κ, z)`,
for every signature scheme `S`, threshold `t`, static corruption set `C`, and polynomial-time
computable `cap, msgCap : ℕ → ℕ` (no `S.EUFCMA`, `SteadyAdversaryAdmissible`, or
`PolynomiallyBounded` required; `#1212`, `#10521`). -/
theorem isPPT_real_exec_multiDSWordOfEUFCMA (S : WordSignatureScheme) (t : ℕ)
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hA : A.IsPPT (multiDSSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort n) control A)
    (C : Finset (Fin n)) (hZ : Z.IsPPT (multiBCPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (multiDSWordProtocolOfEUFCMA S n t cap msgCap) A C Z κ z) :=
  ((isPPT_absorbHybrid_multiDSHybrid t hcap hmsgCap hA hA_cost C hZ hZ_cost).isPPT_run_of_reachable
    ((multiSyncSigProtocol_isPPT S n (t + 1) hcap hmsgCap).corruptRouter
      (WordPort.computable_partyIndex (multiSyncSigInPort n))) C
    (replyCaps_multiDSHybrid_multiSyncSigProtocol S t cap msgCap C
      (hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
        control hA_cost C Z hZ_cost)).1).congr fun κ z => by
          rw [exec_multiDSWordProtocolOfEUFCMA_eq, exec_dummyAdversary]

end Asymptotic

end Cslib.Crypto.Protocols.UC.DolevStrong

end
