/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMA
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for Multi-Session EUF-CMA Dolev–Strong Broadcast

Intermediate step toward `#1212`, advancing `#10521` (still subject to `#5293`; see the model
boundary below). Combines the strict-PPT simulator certificate `multiDSWordSimOfEUFCMA_isPPT` (from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordOfEUFCMARealize.lean`) with
the EUF-CMA closeness theorem `multiDSWordOfEUFCMA_close_of_card_le` (from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordOfEUFCMA.lean`) to prove
ideal-side `Computational.ProtocolCap` and `Computational.ExecCap`, the closed ideal `IsPPT` output
law (without `SteadyAdversaryAdmissible`), and `Computational.Profile.execCut`-hardened
`Computational.Witness` and `Computational.EmulatesOn` of `(fMultiBCWord n cap msgCap).toProtocol`
by `multiDSWordProtocolOfEUFCMA S n t cap msgCap` (adapted from [DolevStrong1983], §4, Theorem 3,
pp. 662–663, over `fMultiSyncNet` with shared `n`-party honest keys and no `fMultiSyncSigWord`
ideal signature functionality), targeting `multiDSExecCutTarget` from
`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiExecCut.lean`.

## Proof structure

* **Cap-hypothesis-free ideal `ProtocolCap`
  (`protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost`).** By `queriesSatisfy_of_cost`, every
  query of a `HasPolyRequestCost` environment `Z` has encoded length at most `B (κ, z)`, so
  `hybridSim (multiSyncSigSim S n (t + 1) cap)` agrees with a `B (κ, z)`-length-gated wrapper on
  `Z κ z`. Applying `isCostBounded_absorbAdversary_of_growth` with
  `MultiSyncSigSimState.injectedSize`, `isCostBounded_multiSyncSigSim`, `isCostBounded_liftSubNet`,
  and `injectedSize_multiSyncSigSim_step_le` preserves `HasPolyRequestCost` across absorbing
  `hybridSim (multiSyncSigSim S n (t + 1) cap)`, and composing with `absorbAdversary_compSim` and
  `protocolCap_fMultiBCWord_multiDSWordSim` (from `MultiExecCut.lean`) yields
  `Computational.ProtocolCap` for **arbitrary** `cap, msgCap : ℕ → ℕ`, `t`, and `C` (neither
  `ComputableInPolyTime` nor `PolynomiallyBounded` on `cap`/`msgCap`, nor `S.EUFCMA`, nor
  `Environment.IsPPT`).
* **Ideal-side `ExecCap` and closed ideal `IsPPT` without steadiness.** Pairing
  `protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost` with
  `multiDSWordSimOfEUFCMA_isPPT` gives `execCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost`, and
  `Computational.adversaryCap_compSim_of_cost` plus `absorbAdversary_compSim` and
  `hasPolyRequestCost_absorbAdversary` give
  `execCap_fMultiBCWord_compSim_multiDSWordOfEUFCMA_of_cost` for any strict-PPT,
  `AdversaryRequestCostBounded` adversary `A` (no `SteadyAdversaryAdmissible`). Absorbing `A` into
  `Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `isPPT_exec_of_reachable` gives `isPPT_ideal_exec_multiDSWordOfEUFCMA` for every `S`, `t`, and
  `C` without `S.EUFCMA` or `SteadyAdversaryAdmissible`.
* **`Profile.execCut`-hardened `Witness` and `EmulatesOn`.** Because
  `multiDSWordOfEUFCMA_close_of_card_le` already requires `HasPolyRequestCost`, the witnesses and
  `Computational.EmulatesOn` target `multiDSExecCutTarget n cap msgCap` directly (strictly stronger
  than uncapped `multiDSWordTarget`, which follows via `Computational.Witness.mono` on the same
  source profile), for both arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) and dishonest
  majority (`t = n - 1`, all `C : Finset (Fin n)`).

## Scope and model boundary (`#1212`, `#5293`, `#10521`)

Every statement lives in this library's fixed-party, multi-session, static-corruption, pull-based,
adversary-scheduled, uniform strict-PPT word-port UC model over `fMultiSyncNet` (with per-session
round-`0` rogue-key-capable PKI, shared `n`-party honest keys, and no `fMultiSyncSigWord` ideal
signature functionality). No equivalence with interactive Turing machine UC [Canetti2020] is
claimed.

* **Hardness assumption, caps, and concrete bounds.** `S.EUFCMA` (`WordSignatureScheme.EUFCMA`,
  [GoldwasserMicaliRivest1988]) is assumed only on the `Computational.Witness` and
  `Computational.EmulatesOn` theorems; the `ProtocolCap`, `ExecCap`, and closed ideal `IsPPT`
  theorems are unconditional. `ExecCap`, closed ideal `IsPPT`, `Witness`, and `EmulatesOn` require
  `cap` and `msgCap` to be polynomial-time computable from unary `κ` to binary `encNat` (never
  `PolynomiallyBounded`, so e.g. `2 ^ κ` is admitted);
  `protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost` drops even `ComputableInPolyTime`. The
  concrete `(n - C.card)`-loss bounds (`advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le`,
  `ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le`, and their `t = n - 1` specializations)
  and real-side counterparts (`execCap_multiDSWordProtocolOfEUFCMA_of_cost`,
  `isPPT_real_exec_multiDSWordOfEUFCMA`) live in `MultiWordOfEUFCMA.lean`.
* **Fixed `(n, t)` and communication.** `n ≥ 1` and `t : ℕ` are fixed constants, not functions of
  `κ`. `multiDSHybrid` omits the two-value relay cap of [DolevStrong1983] (§4, Theorem 3), so the
  `O(n²)` communication bound is not claimed.
* **Profile restrictions and remaining gaps.** `multiDSWordOfEUFCMAExecCutSource` and
  `multiDSWordOfEUFCMAExecCutThresholdSource` restrict general adversaries to
  `SteadyAdversaryAdmissible` (`#5293`; `dummyAdversary` is eligible directly) and environments to
  `HasPolyRequestCost` (quantifying over untruncated replies, excluding iterative echo-doubling
  environments; `#10521`). Neither `Protocol.IsPPT` for `multiDSWordProtocolOfEUFCMA`, nor
  `Computational.ConcreteEmulates` over `Computational.RuntimeBudget`, nor full
  `Computational.BoundedEmulation`, nor unrestricted `Computational.Realizes` is proved here; those
  remain open under `#1212`, `#5293`, and `#10521`. `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMAExecCutSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMAExecCutThresholdSource`:
  simulator-, scheme-, `cap`-, and `msgCap`-independent execution-capped source profiles for
  dishonest-majority and threshold-`t` `multiDSWordProtocolOfEUFCMA`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMAExecCutSource_eligible_dummy`:
  eligibility of `dummyAdversary` for `multiDSWordOfEUFCMAExecCutSource` (and definitionally
  `multiDSWordOfEUFCMAExecCutThresholdSource`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost`:
  cap-hypothesis-free ideal-side `Computational.ProtocolCap` under `HasPolyRequestCost` (arbitrary
  `cap, msgCap`, `t`, and `C`; no `S.EUFCMA` or `Environment.IsPPT`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_fMultiBCWord_compSim_multiDSWordOfEUFCMA_of_cost`:
  unconditional ideal-side `Computational.ExecCap` under `HasPolyRequestCost` (without `S.EUFCMA`,
  `Environment.IsPPT`, `PolynomiallyBounded`, or `SteadyAdversaryAdmissible`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_multiDSWordOfEUFCMA`: unconditional
  uniform closed strict-PPT output law for the untruncated ideal execution, for every `t` and `C`,
  without `S.EUFCMA` or `SteadyAdversaryAdmissible`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMA_execCut_dummy_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMA_execCut_admissible_witness_of_card_le`,
  `multiDSWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le`:
  threshold-`t` (`C.card ≤ t ∨ C = Finset.univ`) `Computational.Profile.execCut`-hardened witnesses
  and `Computational.EmulatesOn` into `multiDSExecCutTarget` under `S.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMA_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMA_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordOfEUFCMA_emulatesOn_execCut_admissible`:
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

/-- Library construction (no cited definition): simulator-, scheme-, `cap`-, `msgCap`-, and
threshold-independent execution-capped source profile for `multiDSWordProtocolOfEUFCMA` over control
port `control` (`#1212`, `#5293`, `#10521`). Restricts adversaries to `SteadyAdversaryAdmissible`
and environments to `HasPolyRequestCost` (which entails real-side `Computational.ExecCap` via
`execCap_multiDSWordProtocolOfEUFCMA_of_cost`), across all static corruption sets
`C : Finset (Fin n)`. -/
@[expose] def multiDSWordOfEUFCMAExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) Q R where
  network := multiDSSigRoutedNetPort n
  adversary A := SteadyAdversaryAdmissible (multiDSSigRoutedNetPort n) control A
  tester _ _ Z := HasPolyRequestCost (multiBCPartyPort n) control Z

/-- Library construction (no cited definition): threshold-`t` execution-capped source profile for
`multiDSWordProtocolOfEUFCMA S n t cap msgCap` over control port `control` (`#1212`, `#5293`,
`#10521`). Strengthens `multiDSWordOfEUFCMAExecCutSource n control` by restricting static corruption
sets to `C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def multiDSWordOfEUFCMAExecCutThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) Q R :=
  (multiDSWordOfEUFCMAExecCutSource n control).andTester fun _ C _ => C.card ≤ t ∨ C = Finset.univ

/-- `dummyAdversary` is eligible for `multiDSWordOfEUFCMAExecCutSource` (and definitionally
`multiDSWordOfEUFCMAExecCutThresholdSource`) over `multiDSSigRoutedNetPort n`, independently of the
signature scheme, `cap`, `msgCap`, and threshold. -/
theorem multiDSWordOfEUFCMAExecCutSource_eligible_dummy (n : ℕ) [NeZero n] :
    (multiDSWordOfEUFCMAExecCutSource n (multiDSSigRoutedNetPort n)).Eligible
      (multiDSSigRoutedNetPort n)
      (dummyAdversary n
        (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiDSSigRoutedNetPort n),
    steadyAdversaryAdmissible_dummy n (multiDSSigRoutedNetPort n)⟩

/-! ### Cap-hypothesis-free ideal `ProtocolCap`, `ExecCap`, and closed ideal `IsPPT` -/

private def gateHybridMultiSim {n : ℕ} [NeZero n] (S : WordSignatureScheme) (t : ℕ)
    (cap : ℕ → ℕ) (b : ℕ) :
    Adversary n
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) := fun κ C =>
  { State := MultiSyncSigSimState S n κ
    init := (multiSyncSigSim S n (t + 1) cap κ C).init
    handle := fun q st =>
      if ((multiDSSigRoutedNetPort n).query q).length ≤ b then
        ((hybridSim (multiSyncSigSim S n (t + 1) cap) κ C).handle q).run st
      else pure (.inl none, st) }

private theorem gateHybridMultiSim_runFrom_eq {n t κ b : ℕ} [NeZero n] {α : Type}
    (S : WordSignatureScheme) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))) α)
    (hp : prog.QueriesSatisfy fun q =>
      ((WordInterface.exec (multiBCPartyPort n) (multiDSSigRoutedNetPort n)).request q).length ≤ b)
    (st : MultiSyncSigSimState S n κ) :
    (liftAdversary (gateHybridMultiSim S t cap b κ C)).runFrom prog st =
      (liftAdversary (hybridSim (multiSyncSigSim S n (t + 1) cap) κ C)).runFrom prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    refine ((Machine.runFrom_bind _ _ _ _).trans ((congrArg (· >>= _)
      (Machine.runFrom_sample _ _ _)).trans (bind_map_left _ _ _))).trans ?_
    exact (bind_congr fun u => ih u ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 u) st).trans
      ((Machine.runFrom_bind _ _ _ _).trans ((congrArg (· >>= _)
        (Machine.runFrom_sample _ _ _)).trans (bind_map_left _ _ _))).symm
  | query_bind q _ ih =>
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    refine Eq.trans (Machine.runFrom_bind _ _ _ _)
      (Eq.trans (congrArg (· >>= _) (Machine.runFrom_query _ _ _)) ?_)
    symm
    refine Eq.trans (Machine.runFrom_bind _ _ _ _)
      (Eq.trans (congrArg (· >>= _) (Machine.runFrom_query _ _ _)) ?_)
    refine congrArg₂ Bind.bind ?_ (funext fun ⟨a, s⟩ => (ih a (hc a) s).symm)
    rcases q with _ | _
    · rfl
    · exact (congrArg (Machine.liftRightProgram _) (ite_eq_left hq)).symm

private theorem hasPolyRequestCost_absorb_hybridMultiSyncSigSim {n : ℕ} [NeZero n]
    (S : WordSignatureScheme) (t : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))}
    (hZ : HasPolyRequestCost (multiBCPartyPort n) (multiDSSigRoutedNetPort n) Z) :
    HasPolyRequestCost (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (absorbAdversary C (hybridSim (multiSyncSigSim S n (t + 1) cap)) Z) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  let OutR := RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)
  let mStep (b : ℕ) := (n * (n + 4) + (b * 2) * (b * 2 + 2 * n + 5) + 2) * (b + 2) * 3
  refine ⟨fun p => B p * max 1 (mStep (B p)), by realize_ppt [mStep], fun κ z => ?_⟩
  let b := B (κ, z)
  let ctrl := multiDSSigRoutedNetPort n
  let gate := gateHybridMultiSim (n := n) S t cap b
  have heq : absorbAdversary C gate Z κ z =
      absorbAdversary C (hybridSim (multiSyncSigSim S n (t + 1) cap)) Z κ z :=
    congrArg (_ >>= ·) (funext fun st => congrArg (Prod.fst <$> ·)
      (gateHybridMultiSim_runFrom_eq S cap C (Z κ z) (queriesSatisfy_of_cost _ (hZB κ z)) st))
  rw [← heq]
  refine isCostBounded_absorbAdversary_of_growth (multiBCPartyPort n) (multiDSRoutedNetPort n)
    ctrl gate C Z κ z b 2 (b * 2) (mStep b) MultiSyncSigSimState.injectedSize
    (fun st hst => ?_) (fun q (st : MultiSyncSigSimState S n κ) hst => ?_) (hZB κ z)
  · supp_cases hst [gate, gateHybridMultiSim, multiSyncSigSim, ProbComp.eval_map] with ⟨_, -, rfl⟩
    exact (Nat.zero_add _).le
  · let P (c : ProbOracleComp (netSpec (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
        (OutR × MultiSyncSigSimState S n κ)) :=
      OracleComp.IsCostBounded (WordInterface.net (multiDSRoutedNetPort n)).requestCost c
        (mStep b) ∧ ∀ y ∈ OracleComp.support c,
        y.2.injectedSize ≤ st.injectedSize + ((ctrl.query q).length + 1) * 2
    by_cases hq : ((multiDSSigRoutedNetPort n).query q).length ≤ b
    · refine Eq.mpr (congrArg P (ite_eq_left hq)) ?_
      have hfwd (q') (hl : ((multiDSRoutedNetPort n).query q').length ≤ b) :
          P ((fun r => (outerReply (OuterR₁ := SyncSigRealR n) r, st)) <$> queryNet q') :=
        ⟨((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr q'))).mono
            ((Nat.succ_le_succ hl).trans ((Nat.le_succ _).trans
              ((Nat.le_mul_of_pos_left (b + 2) (Nat.succ_pos _)).trans
                (Nat.le_mul_of_pos_right _ (Nat.succ_pos 2))))),
          fun _ hy => by
            obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
            exact Nat.le_add_right _ _⟩
      rcases q with pq | (dq | sq)
      · exact hfwd (.inl pq) hq
      · exact hfwd (.inr (.inl dq)) hq
      · have hsm : (((fun r => (Sum.inr (Sum.inr r) : OutR)) <$>
            (multiSyncSigSim S n (t + 1) cap κ C).handle sq).run st) =
            (fun u => (.inr (.inr u.1), u.2)) <$>
              ((multiSyncSigSim S n (t + 1) cap κ C).handle sq).run st := StateT.run_map _ _ _
        have hsq : ((multiSyncSigRealNetPort n).query sq).length + 2 =
            (ctrl.query (.inr (.inr sq))).length := rfl
        refine ⟨?_, fun (y : OutR × MultiSyncSigSimState S n κ) hy => ?_⟩
        · have hlift := isCostBounded_liftSubNet (multiBCPartyPort n) (multiDSNetPort n) _ <|
            (OracleComp.isCostBounded_map_iff (fun u : _ × _ => ((.inr (.inr u.1) : OutR), u.2)) _
              _).mpr (isCostBounded_multiSyncSigSim S (t + 1) cap κ C sq st)
          refine (show OracleComp.IsCostBounded _ (liftSubNet _) _ from hsm.symm ▸ hlift).mono ?_
          exact Nat.mul_le_mul_right 3 (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left
            (Nat.mul_le_mul hst (by omega)) _) 2) (hsq.le.trans (hq.trans (Nat.le_add_right b 2))))
        · have hy' : y ∈ OracleComp.support (liftSubNet (In := MultiBCInput n)
              (Out := BroadcastOutput (List Bool)) (NetQ := MultiDSNetQ n) (NetR := DSNetR)
              ((fun u => (.inr (.inr u.1), u.2)) <$>
                ((multiSyncSigSim S n (t + 1) cap κ C).handle sq).run st)) := hsm ▸ hy
          rw [liftSubNet, OracleComp.support, OracleComp.supportWith_interpret] at hy'
          obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
            (OracleComp.supportWith_mono (fun _ _ _ => Set.mem_univ _) _ hy')
          exact (injectedSize_multiSyncSigSim_step_le S (t + 1) cap κ C sq st u hu).trans (by omega)
    · exact Eq.mpr (congrArg P (ite_eq_right hq)) ⟨.pure _ _, fun _ hy =>
        OracleComp.eq_of_mem_supportWith_pure hy ▸ Nat.le_add_right _ _⟩

/-- Cap-hypothesis-free ideal-side `Computational.ProtocolCap` for
`(fMultiBCWord n cap msgCap).toProtocol` paired with `multiDSWordSimOfEUFCMA S n t cap msgCap`
against any `HasPolyRequestCost` environment `Z`, for every signature scheme `S`, threshold `t`,
static corruption set `C`, and arbitrary `cap, msgCap : ℕ → ℕ` (none of `ComputableInPolyTime`,
`PolynomiallyBounded`, `S.EUFCMA`, or `Environment.IsPPT` is required; `#1212`, `#10521`). -/
theorem protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost {n : ℕ} [NeZero n]
    (S : WordSignatureScheme) (t : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))}
    (hZ : HasPolyRequestCost (multiBCPartyPort n) (multiDSSigRoutedNetPort n) Z) :
    Computational.ProtocolCap (multiBCPartyPort n) (multiBCBackPort n)
      (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSimOfEUFCMA S n t cap msgCap) C Z := by
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (multiDSWordSim n t cap msgCap)
      (hybridSim (multiSyncSigSim S n (t + 1) cap))) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_fMultiBCWord_multiDSWordSim n t cap msgCap C _
    (hasPolyRequestCost_absorb_hybridMultiSyncSigSim S t cap C hZ)

/-- Ideal-side `Computational.ExecCap` for `(fMultiBCWord n cap msgCap).toProtocol` paired with
`multiDSWordSimOfEUFCMA S n t cap msgCap` against any `HasPolyRequestCost` environment `Z`, for
every signature scheme `S`, threshold `t`, static corruption set `C`, and polynomial-time computable
`cap, msgCap : ℕ → ℕ` (unary `κ` to binary `encNat`; none of `PolynomiallyBounded`, `S.EUFCMA`, or
`Environment.IsPPT` is required; `#1212`, `#10521`). -/
theorem execCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost {n : ℕ} [NeZero n]
    (S : WordSignatureScheme) (t : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (C : Finset (Fin n))
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n))}
    (hZ : HasPolyRequestCost (multiBCPartyPort n) (multiDSSigRoutedNetPort n) Z) :
    Computational.ExecCap (multiBCPartyPort n) (multiBCBackPort n) (multiDSSigRoutedNetPort n)
      (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSimOfEUFCMA S n t cap msgCap) C Z :=
  ⟨((multiDSWordSimOfEUFCMA_isPPT S n t hcap hmsgCap).liftAdversary
      (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ,
    protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost S t cap msgCap C hZ⟩

/-- Ideal-side `Computational.ExecCap` for `(fMultiBCWord n cap msgCap).toProtocol` paired with
`compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A` against any strict-PPT,
`AdversaryRequestCostBounded` adversary `A` and any `HasPolyRequestCost` environment `Z`, for every
`S`, `t`, and static corruption set `C` (none of `S.EUFCMA`, `PolynomiallyBounded`,
`SteadyAdversaryAdmissible`, or `Environment.IsPPT` is required; `#1212`, `#10521`). -/
theorem execCap_fMultiBCWord_compSim_multiDSWordOfEUFCMA_of_cost {n : ℕ} [NeZero n]
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    (S : WordSignatureScheme) (t : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
    (hA : A.IsPPT (multiDSSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.ExecCap (multiBCPartyPort n) (multiBCBackPort n) control
      (fMultiBCWord n cap msgCap).toProtocol
      (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) C Z := by
  refine ⟨Computational.adversaryCap_compSim_of_cost (multiBCPartyPort n)
    (multiDSSigRoutedNetPort n) (multiBCNetPort n) control
    (multiDSWordSimOfEUFCMA_isPPT S n t hcap hmsgCap) hA hA_cost C Z hZ, ?_⟩
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost S t cap msgCap C
    (hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
      control hA_cost C Z hZ)

/-- The output law (`ProbComp.eval`) of the untruncated ideal execution of
`(fMultiBCWord n cap msgCap).toProtocol` with `compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A`
is realized by one uniform closed strict-PPT machine in `(1^κ, z)`, for every signature scheme `S`,
threshold `t`, and static corruption set `C`, without requiring `S.EUFCMA`, `PolynomiallyBounded`,
or `SteadyAdversaryAdmissible` (fixed `(S, n, t, cap, msgCap, control, A, C, Z)`, `#1212`, `#5293`,
`#10521`, not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_multiDSWordOfEUFCMA {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR} (S : WordSignatureScheme) (t : ℕ) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) AdvQ AdvR}
    (hA : A.IsPPT (multiDSSigRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort n) control A)
    (C : Finset (Fin n))
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (multiBCPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fMultiBCWord n cap msgCap).toProtocol
      (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) C Z κ z) := by
  have hAZ := hZ.absorbAdversary_of_reachable hA C
    ((hA.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ_cost)
  have hcapI := execCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost S t hcap hmsgCap C
    (hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
      control hA_cost C Z hZ_cost)
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiBCInputPort n))
    (fMultiBCWord_isPPT n hcap hmsgCap).toProtocol
    (multiDSWordSimOfEUFCMA_isPPT S n t hcap hmsgCap) hAZ C hcapI.1 hcapI.2).congr
    fun κ z => by rw [exec_compSim]

/-! ### `Profile.execCut`-hardened `Witness` and `EmulatesOn` under `S.EUFCMA` -/

/-- Intermediate step toward `#1212`, advancing `#10521` (fixed `(n, t)` over `fMultiSyncNet`, no
`fMultiSyncSigWord` ideal setup; `dummyAdversary` only; `HasPolyRequestCost` on environments;
static-corruption pull-based word-port UC under `S.EUFCMA`, not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened witness pairing `dummyAdversary` directly with
`multiDSWordSimOfEUFCMA S n t cap msgCap` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`), targeting `multiDSExecCutTarget`. -/
theorem multiDSWordOfEUFCMA_execCut_dummy_witness_of_card_le (S : WordSignatureScheme)
    (hS : S.EUFCMA) (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
      (multiDSWordOfEUFCMAExecCutThresholdSource n t (multiDSSigRoutedNetPort n))
      (multiDSExecCutTarget n cap msgCap (multiDSSigRoutedNetPort n))
      (multiDSWordProtocolOfEUFCMA S n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiDSWordSimOfEUFCMA S n t cap msgCap) where
  eligible := ⟨multiDSWordSimOfEUFCMA_isPPT S n t hcap hmsgCap, trivial⟩
  carry C _ hZ := ⟨hZ.1,
    execCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost S t hcap hmsgCap C hZ.2.1⟩
  close C _ hZ :=
    (multiDSWordOfEUFCMA_close_of_card_le S hS t hcap hmsgCap
      (Adversary.isPPT_dummyAdversary n (multiDSSigRoutedNetPort n))
      (adversaryRequestCostBounded_dummyAdversary n (multiDSSigRoutedNetPort n))
      C hZ.2.2 hZ.1 hZ.2.1).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over `fMultiSyncNet`
without `fMultiSyncSigWord` and without the two-value relay cap of [DolevStrong1983] Theorem 3;
`SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost` on environments; static-corruption
pull-based word-port UC under `S.EUFCMA`, not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened witness pairing any
`multiDSWordOfEUFCMAExecCutThresholdSource`-eligible adversary `A` with
`compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`), targeting `multiDSExecCutTarget`. -/
theorem multiDSWordOfEUFCMA_execCut_admissible_witness_of_card_le (S : WordSignatureScheme)
    (hS : S.EUFCMA) (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) Q R}
    (hA : (multiDSWordOfEUFCMAExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSWordOfEUFCMAExecCutThresholdSource n t control)
      (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocolOfEUFCMA S n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      A (compSim (multiDSWordSimOfEUFCMA S n t cap msgCap) A) where
  eligible := ⟨isPPT_compSim_multiDSWordSimOfEUFCMA S n t hcap hmsgCap hA.2, trivial⟩
  carry C _ hZ := ⟨hZ.1, execCap_fMultiBCWord_compSim_multiDSWordOfEUFCMA_of_cost S t hcap hmsgCap
    hA.1 hA.2.requestCostBounded C hZ.2.1⟩
  close C _ hZ := multiDSWordOfEUFCMA_close_of_card_le S hS t hcap hmsgCap
    hA.1 hA.2.requestCostBounded C hZ.2.2 hZ.1 hZ.2.1

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over `fMultiSyncNet`
without `fMultiSyncSigWord` and without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost` on
environments; static-corruption pull-based word-port UC under `S.EUFCMA`, not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened uniform strict-PPT `Computational.EmulatesOn` of
`(fMultiBCWord n cap msgCap).toProtocol` by `multiDSWordProtocolOfEUFCMA S n t cap msgCap` for
arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) over any control port `control`. -/
theorem multiDSWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le (S : WordSignatureScheme)
    (hS : S.EUFCMA) (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSWordOfEUFCMAExecCutThresholdSource n t control)
      (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocolOfEUFCMA S n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  fun _ hA => ⟨_, multiDSWordOfEUFCMA_execCut_admissible_witness_of_card_le
    S hS n t hcap hmsgCap control hA⟩

/-- Dishonest-majority (`t = n - 1`) case of `multiDSWordOfEUFCMA_execCut_dummy_witness_of_card_le`,
with the same model boundary (`#1212`, `#10521`; `dummyAdversary` only; `HasPolyRequestCost`;
`S.EUFCMA`; not ITM UC [Canetti2020]): holds across all static corruption sets
`C : Finset (Fin n)`. -/
theorem multiDSWordOfEUFCMA_execCut_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
      (multiDSWordOfEUFCMAExecCutSource n (multiDSSigRoutedNetPort n))
      (multiDSExecCutTarget n cap msgCap (multiDSSigRoutedNetPort n))
      (multiDSWordProtocolOfEUFCMA S n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n _ _) (multiDSWordSimOfEUFCMA S n (n - 1) cap msgCap) :=
  (multiDSWordOfEUFCMA_execCut_dummy_witness_of_card_le S hS n (n - 1) hcap hmsgCap).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Dishonest-majority (`t = n - 1`) case of
`multiDSWordOfEUFCMA_execCut_admissible_witness_of_card_le`, with the same model boundary (`#1212`,
`#5293`, `#10521`; `SteadyAdversaryAdmissible`; `HasPolyRequestCost`; `S.EUFCMA`; not
`Computational.BoundedEmulation`, `Computational.Realizes`, or ITM UC [Canetti2020]): holds across
all static corruption sets `C : Finset (Fin n)`. -/
theorem multiDSWordOfEUFCMA_execCut_admissible_witness (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSSigFullNetQ n) (DSSigFullNetR n) Q R}
    (hA : (multiDSWordOfEUFCMAExecCutSource n control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSWordOfEUFCMAExecCutSource n control)
      (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocolOfEUFCMA S n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      A (compSim (multiDSWordSimOfEUFCMA S n (n - 1) cap msgCap) A) :=
  (multiDSWordOfEUFCMA_execCut_admissible_witness_of_card_le
    S hS n (n - 1) hcap hmsgCap control hA).mono id
    (fun C _ hZ => ⟨hZ.1, hZ.2, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Dishonest-majority (`t = n - 1`) case of
`multiDSWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le`,
with the same model boundary (`#1212`, `#5293`, `#10521`; `SteadyAdversaryAdmissible`;
`HasPolyRequestCost`; `S.EUFCMA`; not `Computational.BoundedEmulation`, `Computational.Realizes`,
or ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened uniform strict-PPT
`Computational.EmulatesOn` of `(fMultiBCWord n cap msgCap).toProtocol` by
`multiDSWordProtocolOfEUFCMA S n (n - 1) cap msgCap` across all static corruption sets
`C : Finset (Fin n)` over any control port `control`. -/
theorem multiDSWordOfEUFCMA_emulatesOn_execCut_admissible (S : WordSignatureScheme) (hS : S.EUFCMA)
    (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSWordOfEUFCMAExecCutSource n control)
      (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocolOfEUFCMA S n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  fun _ hA => ⟨_, multiDSWordOfEUFCMA_execCut_admissible_witness S hS n hcap hmsgCap control hA⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
