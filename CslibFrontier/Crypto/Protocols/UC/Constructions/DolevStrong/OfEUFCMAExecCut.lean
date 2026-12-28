/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMA
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for EUF-CMA Dolev–Strong Broadcast

Intermediate step toward `#1212`, advancing `#10521` (still subject to `#5293`; see the model
boundary below). Combines the strict-PPT simulator certificate `dsWordSimOfEUFCMA_isPPT` (from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/OfEUFCMARealize.lean`) with the
EUF-CMA closeness theorem `dsWordOfEUFCMA_close_of_card_le` (from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/OfEUFCMA.lean`) to prove ideal-side
`Computational.ExecCap`, the closed ideal `IsPPT` output law (without `SteadyAdversaryAdmissible`),
and `Computational.Profile.execCut`-hardened `Computational.Witness` and `Computational.EmulatesOn`
of `(fbc n sender (List Bool)).toProtocol` by `dsWordProtocolOfEUFCMA S n sender t` (adapted from
[DolevStrong1983], §4, Theorem 3, pp. 662–663, over `fSyncNet` with no ideal signature
functionality), targeting `dsWordExecCutTarget` from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/ExecCut.lean`.

## Proof structure

* **Ideal-side `ExecCap` (`execCap_fbc_dsWordSimOfEUFCMA_of_cost`,
  `execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost`).** Because `dsWordSim` ignores corrupted-party
  `.inl` calls and returns `pure (.inl none)`, replacing the `.inl` branch of
  `hybridSim (syncSigSim S n sender (t + 1))` with `pure (.inl none)` leaves
  `compSim (dsWordSim n sender t) ·` unchanged while bounding every remaining activation's outgoing
  `WordInterface.requestCost` purely in terms of `SyncSigSimState.injectedSize` (via
  `isCostBounded_syncSigSim` and `injectedSize_syncSigSim_step_le` from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/ExecCut.lean`, with a factor of `3` for
  `liftSubNet`'s two-bit tag). Transporting `HasPolyRequestCost` via
  `isCostBounded_absorbAdversary_of_growth` and rewriting `absorbAdversary_compSim` feeds directly
  into `protocolCap_fbc_dsWordSim_of_cost`. For `compSim (dsWordSimOfEUFCMA ...) A`,
  `Computational.adversaryCap_compSim_of_cost` and `hasPolyRequestCost_absorbAdversary` drop
  `SteadyAdversaryAdmissible`, needing only `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
* **Closed ideal `IsPPT` without steadiness (`isPPT_ideal_exec_dsWordOfEUFCMA`).** Absorbs `A` into
  `Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and applies
  `isPPT_exec_of_reachable`, holding for every `S`, `t`, and `C` without `S.EUFCMA` or
  `SteadyAdversaryAdmissible`.
* **`Profile.execCut`-hardened `Witness` and `EmulatesOn`.** Because
  `dsWordOfEUFCMA_close_of_card_le` already requires `HasPolyRequestCost`, the witnesses and
  `Computational.EmulatesOn` target `dsWordExecCutTarget` directly (strictly stronger than uncapped
  `dsWordTarget`, which follows via `Computational.Witness.mono` on the same source profile), for
  both arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) and dishonest majority
  (`t = n - 1`, all `C : Finset (Fin n)`).

## Scope and model boundary (`#1212`, `#5293`, `#10521`)

Every statement lives in this library's fixed-party, single-session, static-corruption, pull-based,
adversary-scheduled, uniform strict-PPT word-port UC model over `fSyncNet` (with round-`0`
rogue-key-capable PKI and no ideal signature functionality). No equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

* **Hardness assumption and concrete bound.** `S.EUFCMA` (`WordSignatureScheme.EUFCMA`,
  [GoldwasserMicaliRivest1988]) is assumed only on the `Computational.Witness` and
  `Computational.EmulatesOn` theorems; the `ExecCap` and closed ideal `IsPPT` theorems are
  unconditional. The concrete `(n - C.card)`-loss bounds
  (`advantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le`,
  `advantage_dsWordProtocolOfEUFCMA_le_eufCma`) and real-side counterparts
  (`execCap_dsWordProtocolOfEUFCMA_of_cost`, `isPPT_real_exec_dsWordOfEUFCMA`) live in
  `OfEUFCMA.lean`.
* **Fixed `(n, t)` and communication.** `n ≥ 1`, `sender : Fin n`, and `t : ℕ` are fixed constants,
  not functions of `κ`. `dsHybrid` omits the two-value relay cap of [DolevStrong1983] (§4,
  Theorem 3), so the `O(n²)` communication bound is not claimed.
* **Profile restrictions and remaining gaps.** `dsWordOfEUFCMAExecCutSource` and
  `dsWordOfEUFCMAExecCutThresholdSource` restrict general adversaries to `SteadyAdversaryAdmissible`
  (`#5293`; `dummyAdversary` is eligible directly) and environments to `HasPolyRequestCost`
  (quantifying over untruncated replies, excluding iterative echo-doubling environments; `#10521`).
  Neither `Protocol.IsPPT` for `dsWordProtocolOfEUFCMA`, nor full `Computational.BoundedEmulation`
  (whose source profile `Profile.execCut` admits all strict-PPT adversaries and `ExecCap` testers
  without `SteadyAdversaryAdmissible` or `HasPolyRequestCost`), nor unrestricted
  `Computational.Realizes` is proved here; those remain open under `#1212`, `#5293`, and `#10521`.
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMAExecCutSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMAExecCutThresholdSource`:
  simulator-, scheme-, and sender-independent execution-capped source profiles for
  dishonest-majority and threshold-`t` `dsWordProtocolOfEUFCMA`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMAExecCutSource_eligible_dummy`: eligibility
  of `dummyAdversary` for `dsWordOfEUFCMAExecCutSource` (and definitionally
  `dsWordOfEUFCMAExecCutThresholdSource`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_fbc_dsWordSimOfEUFCMA_of_cost`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost`:
  unconditional ideal-side `Computational.ExecCap` under `HasPolyRequestCost` (without `S.EUFCMA`,
  `Environment.IsPPT`, or `SteadyAdversaryAdmissible`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_dsWordOfEUFCMA`: unconditional uniform
  closed strict-PPT output law for the untruncated ideal execution, for every `t` and `C`, without
  `S.EUFCMA` or `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_execCut_dummy_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_execCut_admissible_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le`:
  threshold-`t` (`C.card ≤ t ∨ C = Finset.univ`) `Computational.Profile.execCut`-hardened witnesses
  and `Computational.EmulatesOn` into `dsWordExecCutTarget` under `S.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordOfEUFCMA_emulatesOn_execCut_admissible`:
  dishonest-majority (`t = n - 1`) `Computational.Profile.execCut`-hardened witnesses and
  `Computational.EmulatesOn` across all static corruption sets under `S.EUFCMA`.

## References

* [D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3, pp. 662–663.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profiles -/

/-- Library construction (no cited definition): simulator-, scheme-, and sender-independent
execution-capped source profile for `dsWordProtocolOfEUFCMA S n sender (n - 1)` over control port
`control` (`#1212`, `#5293`, `#10521`). Restricts adversaries to `SteadyAdversaryAdmissible` and
environments to `HasPolyRequestCost` (which entails real-side `Computational.ExecCap` via
`execCap_dsWordProtocolOfEUFCMA_of_cost`), across all static corruption sets
`C : Finset (Fin n)`. -/
@[expose] def dsWordOfEUFCMAExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) Q R where
  network := dsSigRoutedNetPort n
  adversary A := SteadyAdversaryAdmissible (dsSigRoutedNetPort n) control A
  tester _ _ Z := HasPolyRequestCost (broadcastPartyPort n .bits) control Z

/-- Library construction (no cited definition): threshold-`t` execution-capped source profile for
`dsWordProtocolOfEUFCMA S n sender t` over control port `control` (`#1212`, `#5293`, `#10521`).
Strengthens `dsWordOfEUFCMAExecCutSource n control` by restricting static corruption sets to
`C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def dsWordOfEUFCMAExecCutThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) Q R :=
  (dsWordOfEUFCMAExecCutSource n control).andTester fun _ C _ => C.card ≤ t ∨ C = Finset.univ

/-- `dummyAdversary` is eligible for `dsWordOfEUFCMAExecCutSource` (and definitionally
`dsWordOfEUFCMAExecCutThresholdSource`) over `dsSigRoutedNetPort n`, independently of the signature
scheme, sender, and threshold. -/
theorem dsWordOfEUFCMAExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (dsWordOfEUFCMAExecCutSource n (dsSigRoutedNetPort n)).Eligible (dsSigRoutedNetPort n)
      (dummyAdversary n
        (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))) :=
  ⟨Adversary.isPPT_dummyAdversary n (dsSigRoutedNetPort n),
    steadyAdversaryAdmissible_dummy n (dsSigRoutedNetPort n)⟩

/-! ### Ideal-side `ExecCap` and closed ideal `IsPPT` without steadiness -/

/-- `hybridSim (syncSigSim S n sender (t + 1))` with `.inl` answered directly by `pure (.inl none)`,
matching `dsWordSim`'s `.inl` handler so `isCostBounded_absorbAdversary_of_growth` needs no
query-length bound on `.inl` payloads. -/
private def dropInlSyncSigSim (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (t : ℕ) :
    Adversary n
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) := fun κ C =>
  { State := SyncSigSimState n
    init := (syncSigSim S n sender (t + 1) κ C).init
    handle
      | .inl _ => fun s => pure (.inl none, s)
      | .inr q => (hybridSimMachine (syncSigSim S n sender (t + 1) κ C)).handle (.inr q) }

private theorem compSim_dropInl_eq (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (t : ℕ) :
    compSim (dsWordSim n sender t) (dropInlSyncSigSim S n sender t) =
      dsWordSimOfEUFCMA S n sender t := by
  funext κ C
  dsimp only [dsWordSimOfEUFCMA, compSim, Machine.comp, dropInlSyncSigSim, hybridSim,
    hybridSimMachine]
  congr 1
  funext q ⟨sA, sD⟩
  rcases q with pq | q
  · let M := dsWordSim n sender t κ C
    have h := (Machine.runFrom_map M (fun r => (outerReply (OuterR₁ := SyncSigRealR n) r, sA))
      (ProbOracleComp.query (.inl pq)) sD).trans
        (congrArg (_ <$> ·) (Machine.runFrom_query M (.inl pq) sD))
    exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) h).symm
  · rfl

private theorem hasPolyRequestCost_absorb_dropInl {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))}
    (hZ : HasPolyRequestCost (broadcastPartyPort n .bits) (dsSigRoutedNetPort n) Z) :
    HasPolyRequestCost (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (absorbAdversary C (dropInlSyncSigSim S n sender t) Z) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  let OutR := RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)
  let mStep (b : ℕ) := (n * (n + 4) + 2 * b * (2 * b + 2 * n + 5) + 2) * 3 + n + 4
  refine ⟨fun p => B p * max 1 (mStep (B p)), by realize_ppt [mStep], fun κ z =>
    isCostBounded_absorbAdversary_of_growth (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (dsSigRoutedNetPort n) (dropInlSyncSigSim S n sender t) C Z κ z (B (κ, z)) 2
      (2 * B (κ, z)) (mStep (B (κ, z))) SyncSigSimState.injectedSize
      (fun s hs => ?_) (fun q (s : SyncSigSimState n) hs => ?_) (hZB κ z)⟩
  · supp_cases hs [dropInlSyncSigSim, syncSigSim, ProbComp.eval_map] with ⟨_, -, rfl⟩
    simp only [SyncSigSimState.injectedSize, encSignedChainSet, length_encSortedFinset_empty,
      Finset.sum_const_zero]
    omega
  · rcases q with _ | ⟨⟨i⟩⟩ | sq
    · exact ⟨.pure _ _, fun _ hy =>
        OracleComp.eq_of_mem_supportWith_pure hy ▸ Nat.le_add_right _ _⟩
    · refine ⟨?_, fun (y : OutR × SyncSigSimState n) hy => ?_⟩
      · have hi := i.isLt
        have hq : ((dsRoutedNetPort n).query (.inr (.inl (.stepParty i)))).length ≤ n + 2 := by
          change (encFinEnum (Fin n) i).length + 2 ≤ n + 2
          enc_len [encFinEnum_fin_apply]
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query
            (cost := (WordInterface.net (dsRoutedNetPort n)).requestCost)
            (Sum.inr (.inr (.inl (.stepParty i)))))).mono (by
              change ((dsRoutedNetPort n).query (.inr (.inl (.stepParty i)))).length + 1 ≤ _
              dsimp only [mStep]
              omega)
      · have hy' : y ∈ OracleComp.support
            ((fun r => (outerReply (OuterR₁ := SyncSigRealR n) r, s)) <$>
              queryNet
                (NetQ := RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
                (NetR := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))
                (.inr (.inl (.stepParty i)))) := hy
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
        exact Nat.le_add_right _ _
    · have hsm : (((fun r => (Sum.inr (Sum.inr r) : OutR)) <$>
          (syncSigSim S n sender (t + 1) κ C).handle sq).run s) =
          (fun y => (.inr (.inr y.1), y.2)) <$>
            ((syncSigSim S n sender (t + 1) κ C).handle sq).run s := StateT.run_map _ _ _
      refine ⟨?_, fun (y : OutR × SyncSigSimState n) hy => ?_⟩
      · have hc := (OracleComp.isCostBounded_map_iff
          (fun y : SyncSigRealR n × SyncSigSimState n => ((Sum.inr (Sum.inr y.1) : OutR), y.2))
          _ _).mpr (isCostBounded_syncSigSim S sender (t + 1) κ C sq s)
        have hlift := isCostBounded_liftSubNet (broadcastPartyPort n .bits) (dsNetPort n) _ hc
        refine (show OracleComp.IsCostBounded _ (liftSubNet _) _ from hsm.symm ▸ hlift).mono ?_
        have hmul := Nat.mul_le_mul hs
          (show s.injectedSize + 2 * n + 5 ≤ 2 * B (κ, z) + 2 * n + 5 by omega)
        dsimp only [mStep]
        omega
      · have hy' : y ∈ OracleComp.support (liftSubNet (In := BroadcastInput (List Bool))
            (Out := BroadcastOutput (List Bool)) (NetQ := DSNetQ n) (NetR := DSNetR)
            ((fun u => (.inr (.inr u.1), u.2)) <$>
              ((syncSigSim S n sender (t + 1) κ C).handle sq).run s)) := hsm ▸ hy
        rw [liftSubNet, OracleComp.support, OracleComp.supportWith_interpret] at hy'
        obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
          (OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy')
        have hq : ((syncSigRealNetPort n).query sq).length + 2 =
            ((dsSigRoutedNetPort n).query (.inr (.inr sq))).length := rfl
        exact (injectedSize_syncSigSim_step_le S sender (t + 1) κ C sq s u hu).trans (by omega)

/-- Ideal-side `Computational.ExecCap` for `(fbc n sender (List Bool)).toProtocol` paired with
`dsWordSimOfEUFCMA S n sender t` against any `HasPolyRequestCost` environment `Z`, for every
signature scheme `S`, threshold `t`, and static corruption set `C` (neither `S.EUFCMA` nor
`Environment.IsPPT` is required; `#1212`, `#10521`). -/
theorem execCap_fbc_dsWordSimOfEUFCMA_of_cost {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))}
    (hZ : HasPolyRequestCost (broadcastPartyPort n .bits) (dsSigRoutedNetPort n) Z) :
    Computational.ExecCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (dsSigRoutedNetPort n) (fbc n sender (List Bool)).toProtocol
      (dsWordSimOfEUFCMA S n sender t) C Z := by
  refine ⟨((dsWordSimOfEUFCMA_isPPT S n sender t).liftAdversary
    (party := broadcastPartyPort n .bits)).replyCapOn_of_cost C Z hZ, ?_⟩
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (dsWordSimOfEUFCMA S n sender t) Z)
  rw [← compSim_dropInl_eq, absorbAdversary_compSim]
  exact protocolCap_fbc_dsWordSim_of_cost n sender t C _
    (hasPolyRequestCost_absorb_dropInl S sender t C hZ)

/-- Ideal-side `Computational.ExecCap` for `(fbc n sender (List Bool)).toProtocol` paired with
`compSim (dsWordSimOfEUFCMA S n sender t) A` against any strict-PPT, `AdversaryRequestCostBounded`
adversary `A` and any `HasPolyRequestCost` environment `Z`, for every `S`, `t`, and static
corruption set `C` (none of `S.EUFCMA`, `SteadyAdversaryAdmissible`, or `Environment.IsPPT` is
required; `#1212`, `#10521`). -/
theorem execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR} (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
    (hA : A.IsPPT (dsSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (dsSigRoutedNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    Computational.ExecCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits) control
      (fbc n sender (List Bool)).toProtocol (compSim (dsWordSimOfEUFCMA S n sender t) A) C Z := by
  refine ⟨Computational.adversaryCap_compSim_of_cost (broadcastPartyPort n .bits)
    (dsSigRoutedNetPort n) (broadcastRoutedNetPort n) control
    (dsWordSimOfEUFCMA_isPPT S n sender t) hA hA_cost C Z hZ, ?_⟩
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (dsWordSimOfEUFCMA S n sender t) A) Z)
  rw [absorbAdversary_compSim]
  exact (execCap_fbc_dsWordSimOfEUFCMA_of_cost S sender t C
    (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
      control hA_cost C Z hZ)).2

/-- The output law (`ProbComp.eval`) of the untruncated ideal execution of
`(fbc n sender (List Bool)).toProtocol` with `compSim (dsWordSimOfEUFCMA S n sender t) A` is
realized by one uniform closed strict-PPT machine in `(1^κ, z)`, for every signature scheme `S`,
threshold `t`, and static corruption set `C`, without requiring `S.EUFCMA` or
`SteadyAdversaryAdmissible` (fixed `(S, n, sender, t, control, A, C, Z)`, `#1212`, `#5293`,
`#10521`, not ITM UC [Canetti2020]). Absorbs `A` into `Z` along `exec_compSim` via
`Environment.IsPPT.absorbAdversary_of_reachable` and `isPPT_exec_of_reachable`. -/
theorem isPPT_ideal_exec_dsWordOfEUFCMA {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR} (S : WordSignatureScheme) (sender : Fin n) (t : ℕ)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
    (hA : A.IsPPT (dsSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (dsSigRoutedNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (broadcastPartyPort n .bits) control)
    (hZ_cost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    IsPPT encBool (fun κ z => exec (fbc n sender (List Bool)).toProtocol
      (compSim (dsWordSimOfEUFCMA S n sender t) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := broadcastPartyPort n .bits)).replyCapOn_of_cost
    C Z hZ_cost
  have hAZ := hZ.absorbAdversary_of_reachable hA C hcapA
  have hcapI := execCap_fbc_dsWordSimOfEUFCMA_of_cost S sender t C
    (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
      control hA_cost C Z hZ_cost)
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (broadcastInputPort .bits))
    (fbc_isPPT sender .bits).toProtocol (dsWordSimOfEUFCMA_isPPT S n sender t)
    hAZ C hcapI.1 hcapI.2).congr fun κ z => by rw [exec_compSim]

/-! ### `Profile.execCut`-hardened `Witness` and `EmulatesOn` under `S.EUFCMA` -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `(n, t)` over `fSyncNet` with no
ideal signature functionality; `dummyAdversary` only; `HasPolyRequestCost` on environments;
static-corruption pull-based word-port UC under `S.EUFCMA`, not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened witness pairing `dummyAdversary` directly with
`dsWordSimOfEUFCMA S n sender t` for arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`),
targeting `dsWordExecCutTarget`. -/
theorem dsWordOfEUFCMA_execCut_dummy_witness_of_card_le (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    Computational.Witness (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
      (dsWordOfEUFCMAExecCutThresholdSource n t (dsSigRoutedNetPort n))
      (dsWordExecCutTarget n sender (dsSigRoutedNetPort n))
      (dsWordProtocolOfEUFCMA S n sender t) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSimOfEUFCMA S n sender t) where
  eligible := ⟨dsWordSimOfEUFCMA_isPPT S n sender t, trivial⟩
  carry C _ hZ := ⟨hZ.1, execCap_fbc_dsWordSimOfEUFCMA_of_cost S sender t C hZ.2.1⟩
  close C _ hZ :=
    (dsWordOfEUFCMA_close_of_card_le S hS sender t
      (Adversary.isPPT_dummyAdversary n (dsSigRoutedNetPort n))
      (adversaryRequestCostBounded_dummyAdversary n (dsSigRoutedNetPort n))
      C hZ.2.2 hZ.1 hZ.2.1).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over `fSyncNet`;
`SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost` on environments; without the two-value
relay cap of [DolevStrong1983] Theorem 3; static-corruption pull-based word-port UC under
`S.EUFCMA`, not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing any
`dsWordOfEUFCMAExecCutThresholdSource`-eligible adversary `A` with
`compSim (dsWordSimOfEUFCMA S n sender t) A` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`), targeting `dsWordExecCutTarget`. -/
theorem dsWordOfEUFCMA_execCut_admissible_witness_of_card_le (S : WordSignatureScheme)
    (hS : S.EUFCMA) (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) Q R}
    (hA : (dsWordOfEUFCMAExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordOfEUFCMAExecCutThresholdSource n t control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocolOfEUFCMA S n sender t) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSimOfEUFCMA S n sender t) A) where
  eligible := ⟨isPPT_compSim_dsWordSimOfEUFCMA S n sender t hA.2, trivial⟩
  carry C _ hZ := ⟨hZ.1, execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost S sender t
    hA.1 hA.2.requestCostBounded C hZ.2.1⟩
  close C _ hZ := dsWordOfEUFCMA_close_of_card_le S hS sender t
    hA.1 hA.2.requestCostBounded C hZ.2.2 hZ.1 hZ.2.1

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over `fSyncNet`
without the two-value relay cap or `O(n²)` communication bound of [DolevStrong1983] Theorem 3;
`SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost` on environments; static-corruption
pull-based word-port UC under `S.EUFCMA`, not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened uniform strict-PPT `Computational.EmulatesOn` of
`(fbc n sender (List Bool)).toProtocol` by `dsWordProtocolOfEUFCMA S n sender t` for arbitrary
threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) over any control port `control`. -/
theorem dsWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le (S : WordSignatureScheme)
    (hS : S.EUFCMA) (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordOfEUFCMAExecCutThresholdSource n t control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocolOfEUFCMA S n sender t) (fbc n sender (List Bool)).toProtocol :=
  fun _ hA => ⟨_, dsWordOfEUFCMA_execCut_admissible_witness_of_card_le S hS n sender t control hA⟩

/-- Dishonest-majority (`t = n - 1`) case of `dsWordOfEUFCMA_execCut_dummy_witness_of_card_le`,
with the same model boundary (`#1212`, `#10521`; `dummyAdversary` only; `HasPolyRequestCost`;
`S.EUFCMA`; not ITM UC [Canetti2020]): holds across all static corruption sets
`C : Finset (Fin n)`. -/
theorem dsWordOfEUFCMA_execCut_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) :
    Computational.Witness (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
      (dsWordOfEUFCMAExecCutSource n (dsSigRoutedNetPort n))
      (dsWordExecCutTarget n sender (dsSigRoutedNetPort n))
      (dsWordProtocolOfEUFCMA S n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSimOfEUFCMA S n sender (n - 1)) :=
  (dsWordOfEUFCMA_execCut_dummy_witness_of_card_le S hS n sender (n - 1)).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Dishonest-majority (`t = n - 1`) case of `dsWordOfEUFCMA_execCut_admissible_witness_of_card_le`,
with the same model boundary (`#1212`, `#5293`, `#10521`; `SteadyAdversaryAdmissible`;
`HasPolyRequestCost`; `S.EUFCMA`; not `Computational.BoundedEmulation`, `Computational.Realizes`,
or ITM UC [Canetti2020]): holds across all static corruption sets `C : Finset (Fin n)`. -/
theorem dsWordOfEUFCMA_execCut_admissible_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSSigFullNetQ n) (DSSigFullNetR n) Q R}
    (hA : (dsWordOfEUFCMAExecCutSource n control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordOfEUFCMAExecCutSource n control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocolOfEUFCMA S n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSimOfEUFCMA S n sender (n - 1)) A) :=
  (dsWordOfEUFCMA_execCut_admissible_witness_of_card_le S hS n sender (n - 1) control hA).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Dishonest-majority (`t = n - 1`) case of
`dsWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le`, with the same model boundary (`#1212`,
`#5293`, `#10521`; `SteadyAdversaryAdmissible`; `HasPolyRequestCost`; `S.EUFCMA`; not
`Computational.BoundedEmulation`, `Computational.Realizes`, or ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened uniform strict-PPT `Computational.EmulatesOn` of
`(fbc n sender (List Bool)).toProtocol` by `dsWordProtocolOfEUFCMA S n sender (n - 1)` across all
static corruption sets `C : Finset (Fin n)` over any control port `control`. -/
theorem dsWordOfEUFCMA_emulatesOn_execCut_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] (sender : Fin n) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordOfEUFCMAExecCutSource n control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocolOfEUFCMA S n sender (n - 1)) (fbc n sender (List Bool)).toProtocol :=
  fun _ hA => ⟨_, dsWordOfEUFCMA_execCut_admissible_witness S hS n sender control hA⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
