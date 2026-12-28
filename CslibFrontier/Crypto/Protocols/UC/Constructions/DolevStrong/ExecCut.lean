/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.WordRealize
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for Word-State Dolev–Strong Broadcast

Intermediate step toward `#1212`, advancing `#10521` (and still subject to `#5293`; see the model
boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/WordRealize.lean`, the strict-PPT
word-state Dolev–Strong broadcast protocol `dsWordProtocol n sender t` (adapted from
[DolevStrong1983], §4, Theorem 3, pp. 662–663, over the ideal `fSyncSigWord` hybrid) emulates the
ideal single-sender broadcast functionality `fbc n sender (List Bool)` into the uncapped target
profile `dsWordTarget n Q R`. Because `dsWordTarget` imposes no `Computational.ExecCap`
(`Computational.AdversaryCap` or `Computational.ProtocolCap`) on untruncated `exec`, it does not
exclude environment–simulator echo-doubling interactions on unbounded control ports and does not
supply `Computational.Witness.isPPT_ideal_exec` or `Computational.BoundedEmulation` (`#10521`).

Mirroring the `Computational.Profile.execCut` hardening of joint-state signatures in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Realize.lean`, this module
adds:

* the simulator-independent source profiles `dsWordExecCutSource` and
  `dsWordExecCutThresholdSource`, requiring `SteadyAdversaryAdmissible` and a uniform
  polynomial-time computable bound on the environment's total per-run `WordInterface.requestCost`;
* the `Computational.Profile.execCut`-hardened ideal target profile `dsWordExecCutTarget` over
  `(fbc n sender (List Bool)).toProtocol`;
* full ideal-side `Computational.ExecCap` (`Computational.AdversaryCap` and
  `Computational.ProtocolCap`) for both `dsWordSim n sender t` and
  `compSim (dsWordSim n sender t) A`, reusing `dsWordSim_isPPT`, `isPPT_compSim_dsWordSim`,
  `isCostBounded_dsWordSim`, `fbc_isPPT`, `Machine.IsPPTFamily.replyCapOn_of_cost`,
  `protocolCap_fbc_of_sender_notMem`, `isCostBounded_absorbAdversary_of_growth`,
  `hasPolyRequestCost_absorbAdversary`, and `absorbAdversary_compSim` without duplicating
  `dsWordSim` or any `PPTCertificate`;
* `Computational.Witness`, `Computational.EmulatesOn`, and uniform closed strict-PPT ideal and real
  untruncated execution theorems (`IsPPT`) for both arbitrary corruption threshold `t`
  (`C.card ≤ t ∨ C = Finset.univ`) and unconditional dishonest majority (`t = n - 1`, arbitrary
  `C : Finset (Fin n)`).

## Proof structure for `Computational.ProtocolCap`

`Computational.AdversaryCap` follows directly from `Machine.IsPPTFamily.replyCapOn_of_cost` applied
to `dsWordSim_isPPT` and `isPPT_compSim_dsWordSim`. For `Computational.ProtocolCap` of
`dsWordSim n sender t` against `fbc n sender (List Bool)`, the proof splits on whether
`sender ∈ C`:

* **Corrupted sender (`sender ∈ C`):** `dsWordSim` never enters its round-`0` `BroadcastBackQ.poll`
  branch, so its encoded state under `encDSWordState` grows by at most
  `dsGrowthConst n t * (|request| + 1)` bits per activation across every untruncated oracle reply
  (`length_stepHonestPartyWord_le`, `length_dsSyncSigStepRouted_le`). Combining this potential bound
  with `isCostBounded_dsWordSim` via `isCostBounded_absorbAdversary_of_growth` bounds the total
  `WordInterface.requestCost` of `absorbAdversary C (dsWordSim n sender t) Z`, and `fbc_isPPT`
  with `Machine.IsPPTFamily.replyCapOn_of_cost` yields `Computational.ProtocolCap`.
* **Honest sender (`sender ∉ C`):** handled directly by `protocolCap_fbc_of_sender_notMem` in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast/WordState.lean` (against `fbc`,
  `BroadcastState.senderCorrupt` stays `false`, so `BroadcastBackQ.corruptBroadcast` is a no-op and
  corrupted parties cannot set `BroadcastState.submitted`, capping every routed reply at
  `4 * B (κ, z) + 3 * n + 6` bits).

For a composed simulator `compSim (dsWordSim n sender t) A`,
`SteadyAdversaryAdmissible.requestCostBounded` and `hasPolyRequestCost_absorbAdversary` transport
`Z`'s polynomial-time `requestCost` bound through `absorbAdversary C A` before applying the
`dsWordSim` cap via `absorbAdversary_compSim`.

## Scope and model boundary

Every statement lives in this library's fixed-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model over the ideal `fSyncSigWord` hybrid, with
zero computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

* **Fixed `(n, t)` and ideal `fSyncSigWord` setup (`#1212`):** `n ≥ 1` and `t : ℕ` are fixed
  constants, not functions of `κ`, and `dsGrowthConst n t` is exponential in `n * (t + 2)` because
  `dsHybrid` omits the two-value relay cap and per-round deduplication of [DolevStrong1983] (§4,
  Theorem 3); the `O(n²)` communication bound is not claimed. Realizing `fSyncSigWord` from
  cryptographic signatures and a PKI remains outside this module.
* **Adversary restriction (`#5293`):** `dsWordExecCutSource` and `dsWordExecCutThresholdSource`
  restrict general adversaries to `SteadyAdversaryAdmissible` (excluding adversaries whose additive
  state growth depends on `PPTParam.replyBound` or whose per-activation outgoing request cost
  depends on stored state or untruncated replies). `dummyAdversary` is eligible directly via
  `dsWordSource_eligible_dummy`, and `dsWord_execCut_dummy_witness_of_card_le` and
  `dsWord_execCut_dummy_witness` pair `dummyAdversary` directly with `dsWordSim`.
* **Environment request-cost bound and remaining `#10521` gap:** admitted tests require a uniform
  polynomial-time computable bound on `Z`'s total `WordInterface.requestCost` over all (possibly
  untruncated) oracle replies, excluding strict-PPT environments whose outgoing request lengths
  depend on untruncated replies (such as iterative echo-doubling environments). Note also that `fbc`
  is write-once in `BroadcastState.submitted` and `BroadcastState.outcome` (unlike multi-round
  echoing functionalities), while environment–simulator echo-doubling on an unbounded control port
  still violates `Computational.AdversaryCap` under `dsWordTarget` (which also does not supply
  `Computational.Witness.isPPT_ideal_exec`). Full `Computational.BoundedEmulation` and unrestricted
  `Computational.Realizes` without `SteadyAdversaryAdmissible` or the environment request-cost
  bound remain open under `#5293` and `#10521`.
* **Closed execution laws and advice:** `isPPT_ideal_exec_dsWord_execCut_of_card_le`,
  `isPPT_real_exec_dsWord_execCut_of_card_le`, `isPPT_ideal_exec_dsWord_execCut`, and
  `isPPT_real_exec_dsWord_execCut` certify that the untruncated output law (`ProbComp.eval`) is
  realized by one uniform closed strict-PPT machine in `(1^κ, z)` for each fixed
  `(n, sender, t, control, A, C, Z)`; the real-world theorems transfer the ideal-world certificate
  along exact PMF equality `eval_exec_dsWordProtocol_eq_ideal_adv`. `Computational.Close` quantifies
  over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice. Honest
  completeness is `eval_exec_dsWordProtocol_honest_complete`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordExecCutSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordExecCutThresholdSource`: simulator-independent
  request-cost-bounded source profiles for dishonest-majority and threshold-`t` Dolev–Strong.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordExecCutTarget`:
  `Computational.Profile.execCut`-hardened ideal target profile over
  `(fbc n sender (List Bool)).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.protocolCap_fbc_dsWordSim_of_cost`: unconditional
  ideal-side `Computational.ProtocolCap` for `(fbc n sender (List Bool)).toProtocol` paired with
  `dsWordSim` against any environment with a uniform polynomial-time computable
  `WordInterface.requestCost` bound (for every `t` and `C`, without requiring `Environment.IsPPT`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_dummy_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_admissible_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_emulatesOn_execCut_admissible_of_card_le`:
  arbitrary-threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) `Computational.Profile.execCut`-hardened
  witnesses and emulation carrying full ideal-side `Computational.ExecCap`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_dsWord_execCut_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_dsWord_execCut_of_card_le`: uniform closed
  strict-PPT output laws for untruncated threshold-`t` ideal and real executions.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_emulatesOn_execCut_admissible`: dishonest-majority
  (`t = n - 1`) `Computational.Profile.execCut`-hardened witnesses and emulation across all static
  corruption sets.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_dsWord_execCut`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_dsWord_execCut`: uniform closed strict-PPT
  output laws for untruncated dishonest-majority ideal and real executions.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source and ideal target profiles -/

/-- Library construction (no cited definition): execution-capped source profile for
`dsWordProtocol n sender (n - 1)` over control port `control` (`#1212`, `#5293`, `#10521`). Shares
the network port `dsRoutedNetPort n` and `SteadyAdversaryAdmissible` adversary condition of
`dsWordSource n control` (so `dsWordSource_eligible_dummy` applies definitionally), and requires a
simulator-independent uniform polynomial-time computable bound on the environment's total per-run
`WordInterface.requestCost` over all oracle replies. -/
@[expose] def dsWordExecCutSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R :=
  { dsWordSource n control with
    tester := fun _ _ Z =>
      ∃ B : ℕ × List Bool → ℕ,
        ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (broadcastPartyPort n .bits) control).requestCost
          (Z κ z) (B (κ, z)) }

/-- Library construction (no cited definition): threshold-`t` execution-capped source profile for
`dsWordProtocol n sender t` over control port `control` (`#1212`, `#5293`, `#10521`). Strengthens
`dsWordExecCutSource n control` by restricting static corruption sets to
`C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def dsWordExecCutThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R :=
  (dsWordExecCutSource n control).andTester fun _ C _ => C.card ≤ t ∨ C = Finset.univ

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(fbc n sender (List Bool)).toProtocol` over control port `control` (`#1212`,
`#10521`). Enforces full ideal-side `Computational.ExecCap` (`Computational.AdversaryCap` and
`Computational.ProtocolCap`) on every admitted test, supplying the premise of
`Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def dsWordExecCutTarget (n : ℕ) [NeZero n] (sender : Fin n) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ n (List Bool)) (BroadcastBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (broadcastPartyPort n .bits) (broadcastBackPort n .bits) control
    (fbc n sender (List Bool)).toProtocol

/-! ### Request-cost transport and ideal-side `ProtocolCap` -/

private theorem length_dsWordSim_step_of_mem {n : ℕ} [NeZero n] (sender : Fin n) (t κ : ℕ)
    {C : Finset (Fin n)} (hsender : sender ∈ C)
    (q : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
    (s : DSWordSimState n)
    (y : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) × DSWordSimState n)
    (hy : y ∈ OracleComp.support (((dsWordSim n sender t κ C).handle q).run s)) :
    (encDSWordState n t sender (DSWordSimState.equivWordState n y.2)).length ≤
      (encDSWordState n t sender (DSWordSimState.equivWordState n s)).length +
        (((dsRoutedNetPort n).query q).length + 1) * dsGrowthConst n t := by
  rcases q with _ | ⟨⟨i⟩⟩ | subQ
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact Nat.le_add_right _ _
  · dsimp only [dsWordSim, StateT.run] at hy
    split_ifs at hy with hi hr0
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact Nat.le_add_right _ _
    · exact absurd (hr0.2.2 ▸ hsender) hi
    · supp_cases hy with ⟨_, -, _, -, rfl⟩
      exact (length_stepHonestPartyWord_le (t := t) sender i (s.hybrid, s.syncSig)).trans
        (Nat.le_add_right _ _)
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact (length_stepHonestPartyWord_le (t := t) sender i (s.hybrid, s.syncSig)).trans
        (Nat.le_add_right _ _)
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    have hq : ((syncSigIdealNetPort n).query subQ).length + 2 =
        ((dsRoutedNetPort n).query (.inr (.inr subQ))).length := rfl
    refine (length_dsSyncSigStepRouted_le (t := t) sender C subQ (s.hybrid, s.syncSig)).2.trans ?_
    rw [Nat.mul_comm (dsGrowthConst n t)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

private theorem protocolCap_fbc_dsWordSim_of_mem (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {C : Finset (Fin n)} (hsender : sender ∈ C)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hCost : HasPolyRequestCost (broadcastPartyPort n .bits) (dsRoutedNetPort n) Z) :
    Computational.ProtocolCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) C Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  let s₀ : DSWordSimState n := { syncSig := { corrupt := C } }
  let S₀ : ℕ := (encDSWordState n t sender (DSWordSimState.equivWordState n s₀)).length
  let G : ℕ := dsGrowthConst n t
  have _ : ComputableInPolyTime (fun _ : ℕ × List Bool => S₀)
      (encProd encUnary encBits) encUnary := .const S₀
  refine ((fbc_isPPT sender .bits).toProtocol.corruptRouter
    (WordPort.computable_partyIndex (broadcastInputPort .bits))).replyCapOn_of_cost C
    (absorbAdversary C (dsWordSim n sender t) Z)
    ⟨fun p => B p * max 1 (S₀ + B p * G + n + 6), by realize_ppt, fun κ z =>
      isCostBounded_absorbAdversary_of_growth (broadcastPartyPort n .bits)
        (broadcastRoutedNetPort n) (dsRoutedNetPort n) (dsWordSim n sender t) C Z κ z
        (B (κ, z)) G (S₀ + B (κ, z) * G) (S₀ + B (κ, z) * G + n + 6)
        (fun s => (encDSWordState n t sender (DSWordSimState.equivWordState n s)).length)
        (fun s hs => by
          obtain rfl := (PMF.mem_support_pure_iff s₀ s).mp hs
          exact le_rfl)
        (fun q s hs => ⟨(isCostBounded_dsWordSim n sender t κ C q s).mono (by omega),
          length_dsWordSim_step_of_mem sender t κ hsender q s⟩)
        (hZ κ z)⟩

/-- Ideal-side `Computational.ProtocolCap` for `(fbc n sender (List Bool)).toProtocol` paired with
`dsWordSim n sender t` against any environment `Z` with a uniform polynomial-time computable total
`WordInterface.requestCost` bound, for every threshold `t` and static corruption set `C` (without
requiring `Environment.IsPPT`; `#1212`, `#10521`). The bound is written inline (matching
`dsWordExecCutSource`) so the `PPT.Concrete` import stays private. -/
theorem protocolCap_fbc_dsWordSim_of_cost (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (broadcastPartyPort n .bits) (dsRoutedNetPort n)).requestCost
        (Z κ z) (B (κ, z))) :
    Computational.ProtocolCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) C Z := by
  by_cases hs : sender ∈ C
  · exact protocolCap_fbc_dsWordSim_of_mem n sender t hs Z hCost
  · exact protocolCap_fbc_of_sender_notMem sender .bits (dsRoutedNetPort n)
      (dsWordSim n sender t) hs Z hCost

private theorem protocolCap_fbc_compSim_dsWordSim_of_cost (n : ℕ) [NeZero n] (sender : Fin n)
    (t : ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : AdversaryRequestCostBounded (dsRoutedNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R)
    (hCost : HasPolyRequestCost (broadcastPartyPort n .bits) control Z) :
    Computational.ProtocolCap (broadcastPartyPort n .bits) (broadcastBackPort n .bits)
      (fbc n sender (List Bool)).toProtocol (compSim (dsWordSim n sender t) A) C Z := by
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (dsWordSim n sender t) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_fbc_dsWordSim_of_cost n sender t C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      control hA C Z hCost)

/-! ### Arbitrary-threshold `t` execution-capped emulation and closed execution PPT -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `(n, t)` over ideal `fSyncSigWord`;
`dummyAdversary` only; environment `WordInterface.requestCost` bound; static-corruption pull-based
word-port model, not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing
`dummyAdversary` directly with `dsWordSim n sender t` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`), carrying full ideal-side `Computational.ExecCap` into
`dsWordExecCutTarget`. -/
theorem dsWord_execCut_dummy_witness_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    Computational.Witness (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (dsWordExecCutThresholdSource n t (dsRoutedNetPort n))
      (dsWordExecCutTarget n sender (dsRoutedNetPort n))
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSim n sender t) :=
  (dsWordDummyWitness_of_card_le n sender t).mono id
    (fun _ _ hZ => ⟨hZ.1, hZ.2.2⟩)
    (fun C Z hZ _ =>
      ⟨hZ.1,
        ((dsWordSim_isPPT n sender t).liftAdversary
          (party := broadcastPartyPort n .bits)).replyCapOn_of_cost C Z hZ.2.1,
        protocolCap_fbc_dsWordSim_of_cost n sender t C Z hZ.2.1⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over ideal
`fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound;
not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened witness pairing any
`dsWordExecCutThresholdSource`-eligible adversary `A` with `compSim (dsWordSim n sender t) A` for
arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`), carrying full ideal-side
`Computational.ExecCap` into `dsWordExecCutTarget`. -/
theorem dsWord_execCut_admissible_witness_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordExecCutThresholdSource n t control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender t) A) :=
  (dsWordWitness_of_card_le n sender t control hA).mono id
    (fun _ _ hZ => ⟨hZ.1, hZ.2.2⟩)
    (fun C Z hZ _ =>
      ⟨hZ.1,
        ((isPPT_compSim_dsWordSim n sender t hA.2).liftAdversary
          (party := broadcastPartyPort n .bits)).replyCapOn_of_cost C Z hZ.2.1,
        protocolCap_fbc_compSim_dsWordSim_of_cost n sender t control
          hA.2.requestCostBounded C Z hZ.2.1⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over ideal
`fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of [DolevStrong1983]
Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound; not
ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened uniform strict-PPT
`Computational.EmulatesOn` of `(fbc n sender (List Bool)).toProtocol` by
`dsWordProtocol n sender t` for arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) over any
control port `control`. -/
theorem dsWord_emulatesOn_execCut_admissible_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordExecCutThresholdSource n t control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol :=
  fun _ hA => ⟨_, dsWord_execCut_admissible_witness_of_card_le n sender t control hA⟩

/-- Under `dsWordExecCutThresholdSource n t control`, the output law (`ProbComp.eval`) of the
untruncated ideal execution of `(fbc n sender (List Bool)).toProtocol` with
`compSim (dsWordSim n sender t) A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)`, via `Computational.Witness.isPPT_ideal_exec` and `fbc_isPPT` (`#1212`, `#5293`,
`#10521`; fixed `(n, sender, t, control, A, C, Z)`, not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_dsWord_execCut_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutThresholdSource n t control).Tests
      (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (fbc n sender (List Bool)).toProtocol
      (compSim (dsWordSim n sender t) A) C Z κ z) :=
  (dsWord_execCut_admissible_witness_of_card_le n sender t control hA).isPPT_ideal_exec rfl
    (fun h => ((Computational.Profile.tests_execCut_iff (broadcastPartyPort n .bits)
      (broadcastBackPort n .bits) control (fbc n sender (List Bool)).toProtocol _ C Z).mp h).2)
    (WordPort.computable_partyIndex (broadcastInputPort .bits))
    (fbc_isPPT sender .bits).toProtocol hZ

/-- Under `dsWordExecCutThresholdSource n t control`, the output law (`ProbComp.eval`) of the
untruncated real execution of `dsWordProtocol n sender t` with `A` is realized by one uniform closed
strict-PPT machine in `(1^κ, z)`, transferred from `isPPT_ideal_exec_dsWord_execCut_of_card_le` via
`eval_exec_dsWordProtocol_eq_ideal_adv` (`#1212`, `#5293`, `#10521`; fixed
`(n, sender, t, control, A, C, Z)`, ideal `fSyncSigWord` setup, not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_dsWord_execCut_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutThresholdSource n t control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutThresholdSource n t control).Tests
      (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (dsWordProtocol n sender t) A C Z κ z) :=
  (isPPT_ideal_exec_dsWord_execCut_of_card_le n sender t control hA C hZ).congr fun κ z =>
    (eval_exec_dsWordProtocol_eq_ideal_adv sender t A C hZ.2.2 Z κ z).symm

/-! ### Dishonest-majority (`t = n - 1`) execution-capped emulation and closed execution PPT -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `n ≥ 1` over ideal `fSyncSigWord`;
`dummyAdversary` only; environment `WordInterface.requestCost` bound; not ITM UC [Canetti2020]):
dishonest-majority (`t = n - 1`) `Computational.Profile.execCut`-hardened witness pairing
`dummyAdversary` directly with `dsWordSim n sender (n - 1)` across all static corruption sets
`C : Finset (Fin n)`, carrying full ideal-side `Computational.ExecCap`. -/
theorem dsWord_execCut_dummy_witness (n : ℕ) [NeZero n] (sender : Fin n) :
    Computational.Witness (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (dsWordExecCutSource n (dsRoutedNetPort n))
      (dsWordExecCutTarget n sender (dsRoutedNetPort n))
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSim n sender (n - 1)) :=
  (dsWord_execCut_dummy_witness_of_card_le n sender (n - 1)).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1` over ideal
`fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound;
not ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`)
`Computational.Profile.execCut`-hardened witness pairing any `dsWordExecCutSource`-eligible
adversary `A` with `compSim (dsWordSim n sender (n - 1)) A` across all static corruption sets
`C : Finset (Fin n)`, carrying full ideal-side `Computational.ExecCap`. -/
theorem dsWord_execCut_admissible_witness (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordExecCutSource n control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender (n - 1)) A) :=
  (dsWord_execCut_admissible_witness_of_card_le n sender (n - 1) control hA).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1` over ideal
`fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of [DolevStrong1983]
Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; environment `WordInterface.requestCost` bound; not
ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) `Computational.Profile.execCut`-hardened
uniform strict-PPT `Computational.EmulatesOn` of `(fbc n sender (List Bool)).toProtocol` by
`dsWordProtocol n sender (n - 1)` across all static corruption sets `C : Finset (Fin n)` over any
control port `control`. -/
theorem dsWord_emulatesOn_execCut_admissible (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordExecCutSource n control)
      (dsWordExecCutTarget n sender control)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol :=
  fun _ hA => ⟨_, dsWord_execCut_admissible_witness n sender control hA⟩

/-- Under `dsWordExecCutSource n control`, the output law (`ProbComp.eval`) of the untruncated
dishonest-majority (`t = n - 1`) ideal execution of `(fbc n sender (List Bool)).toProtocol` with
`compSim (dsWordSim n sender (n - 1)) A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)` for every static corruption set `C : Finset (Fin n)` (`#1212`, `#5293`, `#10521`; fixed
`(n, sender, control, A, C, Z)`, not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_dsWord_execCut (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutSource n control).Tests (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (fbc n sender (List Bool)).toProtocol
      (compSim (dsWordSim n sender (n - 1)) A) C Z κ z) :=
  isPPT_ideal_exec_dsWord_execCut_of_card_le n sender (n - 1) control hA C
    ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩

/-- Under `dsWordExecCutSource n control`, the output law (`ProbComp.eval`) of the untruncated
dishonest-majority (`t = n - 1`) real execution of `dsWordProtocol n sender (n - 1)` with `A` is
realized by one uniform closed strict-PPT machine in `(1^κ, z)` for every static corruption set
`C : Finset (Fin n)` (`#1212`, `#5293`, `#10521`; fixed `(n, sender, control, A, C, Z)`, ideal
`fSyncSigWord` setup, not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_dsWord_execCut (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordExecCutSource n control).Eligible control A)
    (C : Finset (Fin n))
    {Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) Q R}
    (hZ : (dsWordExecCutSource n control).Tests (broadcastPartyPort n .bits) control A C Z) :
    IsPPT encBool (fun κ z => exec (dsWordProtocol n sender (n - 1)) A C Z κ z) :=
  isPPT_real_exec_dsWord_execCut_of_card_le n sender (n - 1) control hA C
    ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
