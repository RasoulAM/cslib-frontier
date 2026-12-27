/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordRealize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.QueriesSatisfy
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for Multi-Session Word-State Dolev–Strong Broadcast

Intermediate step toward `#1212`, advancing `#10521` (and still subject to `#5293`; see the model
boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiWordRealize.lean`, the
strict-PPT multi-session word-state Dolev–Strong broadcast protocol `multiDSWordProtocol` (adapted
from [DolevStrong1983], §4, Theorem 3, pp. 662–663, over the local ideal `fMultiSyncSigWord`
hybrid) emulates the ideal multi-session broadcast functionality `fMultiBCWord` into the uncapped
target profile `multiDSWordTarget`. Because `multiDSWordTarget` imposes no `Computational.ExecCap`
(`Computational.AdversaryCap` or `Computational.ProtocolCap`) on untruncated `exec`, it does not
exclude environment–simulator echo-doubling interactions on unbounded control ports and does not
supply `Computational.Witness.isPPT_ideal_exec` or `Computational.BoundedEmulation` (`#10521`).

Mirroring single-session `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/ExecCut.lean`,
this module adds:

* simulator-independent request-cost-bounded source profiles `multiDSExecCutSource` and
  `multiDSExecCutThresholdSource` (together with their `Computational.RuntimeBudget` concrete
  wrappers `multiDSExecCutRuntimeSource` and `multiDSExecCutThresholdRuntimeSource`), retaining
  `SteadyAdversaryAdmissible` over `multiDSRoutedNetPort`;
* the `Computational.Profile.execCut`-hardened ideal target profile `multiDSExecCutTarget` (and its
  concrete runtime wrapper `multiDSExecCutRuntimeTarget`) over `fMultiBCWord`;
* `AdversaryRequestCostBounded` for `multiDSWordSim` (requiring `PolynomiallyBounded` on `msgCap`,
  since universal-state `AdversaryRequestCostBounded` ranges over unreachable states holding
  `msgCap κ`-bit decided payloads), and `Computational.ExecCap` theorems
  `execCap_fMultiBCWord_of_cost` and `execCap_multiDSWordProtocol_of_cost` holding for arbitrary
  `cap, msgCap : ℕ → ℕ` (requiring neither `ComputableInPolyTime` nor `PolynomiallyBounded` on
  `cap` or `msgCap`);
* concrete `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` over
  `Computational.RuntimeBudget`, asymptotic `Computational.Witness` and `Computational.EmulatesOn`
  for both arbitrary corruption thresholds (`C.card ≤ t ∨ C = Finset.univ`) and dishonest majority
  (`t = n - 1`), plus uniform closed strict-PPT ideal and real untruncated execution laws (`IsPPT`)
  holding under `multiDSExecCutSource` for every `t : ℕ` and arbitrary `C : Finset (Fin n)`, all
  requiring only `ComputableInPolyTime` of `cap` and `msgCap` (no `PolynomiallyBounded` hypothesis
  on `msgCap`).

## Proof structure for `Computational.ExecCap`

`Computational.AdversaryCap` follows directly from `Adversary.IsPPT.liftAdversary` and
`Machine.IsPPTFamily.replyCapOn_of_cost`. For `Computational.ProtocolCap`, all three cap theorems
avoid `ComputableInPolyTime` and `PolynomiallyBounded` assumptions on `cap` and `msgCap`:

* **Ideal functionality `fMultiBCWord` (`execCap_fMultiBCWord_of_cost`):** neither
  `MultiBCState.onInput` nor `MultiBCState.onBackdoor` echoes `cap` or `msgCap` in replies, and
  rejected calls return constant-size replies (`none` or `BroadcastBackR.ack`). Tracking a
  per-session payload-length invariant (mirroring
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast/WordState.lean` without imposing
  `s.msgCap ≤ B`) caps every routed reply in `4 * B + 3 * n + 10` bits whenever direct party
  broadcasts and corrupt-sender `corruptBroadcast` payloads stay within `B` bits.
* **Real protocol `multiDSWordProtocol` (`execCap_multiDSWordProtocol_of_cost`):** a per-table
  potential summing the single-session certificate state lengths from
  `dsWordProtocol_exists_stepPolyBounded` (combined via `length_multiBCKeyedParty_query_le`,
  `length_multiDSFullNetQEquiv_le`, `length_multiDSNetReject_le`, and `routeCorrupt_step_bounds`)
  bounds both reply lengths and potential growth independently of `cap` and `msgCap`, yielding
  `Computational.ProtocolCap` from `HasPolyRequestCost` on `absorbAdversary C A Z`.
* **Simulator `multiDSWordSim` and `compSim (multiDSWordSim ...) A` without `PolynomiallyBounded`:**
  `multiDSWordSim` emits only backdoor queries (dropping `.inl _` queries). For honest-sender
  sessions (`k.sender ∉ C`), `BroadcastState.senderCorrupt` stays `false`, so backdoor
  `corruptBroadcast` calls are ignored and only the environment's direct party broadcasts can enter
  `fMultiBCWord`. For corrupted-sender sessions (`k.sender ∈ C`), `dsWordSim` never reads `.poll`,
  so the summed `encDSWordState` potential over corrupted-sender entries grows linearly in routed
  query length (`length_stepHonestPartyWord_le`, `length_dsSyncSigStepRouted_le`,
  `length_multiDSFullNetQEquiv_le`), and `isCostBounded_dsWordSim` bounds every outgoing
  corrupt-sender `corruptBroadcast` payload. Composed simulators reduce to the dummy simulator via
  `absorbAdversary_compSim` and `hasPolyRequestCost_absorbAdversary` on `A`. Closed ideal execution
  (`isPPT_ideal_exec_multiDS_execCut`) applies `isPPT_exec_of_reachable` directly to
  `fMultiBCWord_isPPT`, `isPPT_compSim_multiDSWordSim`, and `Computational.ExecCap` (via
  `Machine.IsPPTFamily.replyCapOn_of_cost` and `Adversary.IsPPT.liftAdversary`) for every `t : ℕ`
  and arbitrary `C : Finset (Fin n)` without requiring `C.card ≤ t ∨ C = Finset.univ`.

## Scope and model boundary

Every statement lives in this library's fixed-party, multi-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model over the local ideal `fMultiSyncSigWord`
hybrid, with zero computational hardness assumptions. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed.

* **Fixed `(n, t)` and ideal `fMultiSyncSigWord` setup (`#1212`):** `n ≥ 1` and `t : ℕ` are fixed
  constants per security parameter, not functions of `κ`, and the per-step state growth of
  `multiDSWordSim` is exponential in `n * (t + 2)` because `multiDSHybrid` omits the two-value
  relay cap and per-round deduplication of [DolevStrong1983] (§4, Theorem 3); the `O(n²)`
  communication bound is not claimed. Realizing `fMultiSyncSigWord` from cryptographic signatures
  and a PKI remains outside this module.
* **Adversary and environment restrictions (`#5293`, `#10521`):** general adversaries are
  restricted to `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible directly via
  `multiDSWordSource_eligible_dummy`), and environments require `HasPolyRequestCost`, i.e., a
  uniform polynomial-time computable bound on total `WordInterface.requestCost` over all (possibly
  untruncated) oracle replies. The `Computational.RuntimeBudget` concrete wrappers certify
  zero-error emulation across `WithinRuntime` tests while inheriting `SteadyAdversaryAdmissible` and
  `HasPolyRequestCost` from the underlying `execCut` profiles (`ConcreteProfile.ofRuntime` bounds
  environment/sampler cost via `RuntimeBudget` and relies on `SteadyAdversaryAdmissible` for
  adversary query cost). Full `Computational.BoundedEmulation` and unrestricted
  `Computational.Realizes` remain open under `#5293` and `#10521`.
* **Closed execution laws and advice:** `isPPT_real_exec_multiDS_execCut` and
  `isPPT_ideal_exec_multiDS_execCut` certify that, for every `t : ℕ` and arbitrary static corruption
  set `C : Finset (Fin n)`, the untruncated output distribution (`ProbComp.eval`) is realized by one
  uniform closed strict-PPT machine in `(1^κ, z)` for each fixed choice of protocol parameters,
  adversary, corruption set, and environment. `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice, though
  `eval_exec_multiDSWordProtocol_eq_ideal` and `eval_exec_multiDSWordProtocol_eq_ideal_adv` hold
  pointwise (when `C.card ≤ t ∨ C = Finset.univ`) for every adversary `A`, environment `Z`,
  security parameter `κ`, and auxiliary input `z`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutThresholdSource`: simulator-independent
  request-cost-bounded source profiles for dishonest-majority and threshold-`t` multi-session
  Dolev–Strong.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutTarget`:
  `Computational.Profile.execCut`-hardened ideal target profile over `fMultiBCWord`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutThresholdRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSExecCutRuntimeTarget`: `Computational.RuntimeBudget`
  concrete profile wrappers over `multiBCPartyPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.adversaryRequestCostBounded_multiDSWordSim`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_fMultiBCWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.execCap_multiDSWordProtocol_of_cost`: simulator
  request-cost bound and ideal/real `Computational.ExecCap` theorems.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteEmulates_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_dummy_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_admissible_witness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_emulatesOn_execCut_admissible_of_card_le`:
  arbitrary-threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) `Computational.Profile.execCut`-hardened
  concrete and asymptotic witnesses and emulation.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWord_emulatesOn_execCut_admissible`:
  dishonest-majority (`t = n - 1`) `Computational.Profile.execCut`-hardened concrete and asymptotic
  witnesses and emulation.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_multiDS_execCut`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_multiDS_execCut`: uniform closed
  strict-PPT real and ideal untruncated execution laws under `multiDSExecCutSource` for every
  `t : ℕ` and arbitrary static corruption set `C : Finset (Fin n)`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc)

/-! ### Execution-capped source, ideal target, and concrete runtime profiles -/

/-- Library construction (no cited definition): threshold-free execution-capped source profile for
`multiDSWordProtocol` (`t = n - 1` for emulation, arbitrary `t` for closed strict-PPT execution
laws) over `control` (`#1212`, `#5293`, `#10521`). Shares `multiDSRoutedNetPort` and
`SteadyAdversaryAdmissible` with `multiDSWordSource` (so `multiDSWordSource_eligible_dummy` applies
definitionally), and requires `HasPolyRequestCost` on every admitted environment. -/
@[expose] def multiDSExecCutSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R :=
  { multiDSWordSource n control with
    tester := fun _ _ Z => HasPolyRequestCost (multiBCPartyPort n) control Z }

/-- Library construction (no cited definition): threshold-`t` execution-capped source profile for
`multiDSWordProtocol` over `control` (`#1212`, `#5293`, `#10521`), restricting static corruption
sets to `C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def multiDSExecCutThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R :=
  (multiDSExecCutSource n control).andTester fun _ C _ => C.card ≤ t ∨ C = Finset.univ

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `fMultiBCWord` over `control` (`#1212`, `#10521`). Enforces full ideal-side
`Computational.ExecCap` (`Computational.AdversaryCap` and `Computational.ProtocolCap`) on every
admitted test. -/
@[expose] def multiDSExecCutTarget (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R :=
  Computational.Profile.execCut (multiBCPartyPort n) (multiBCBackPort n) control
    (fMultiBCWord n cap msgCap).toProtocol

/-- Library construction (no cited definition): concrete `Computational.RuntimeBudget` source
profile wrapping `multiDSExecCutSource`. -/
@[expose] def multiDSExecCutRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSExecCutSource n control) (fun _ => 0)

/-- Library construction (no cited definition): concrete `Computational.RuntimeBudget` threshold-`t`
source profile wrapping `multiDSExecCutThresholdSource`. -/
@[expose] def multiDSExecCutThresholdRuntimeSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSExecCutThresholdSource n t control) (fun _ => 0)

/-- Library construction (no cited definition): concrete `Computational.RuntimeBudget` ideal target
profile wrapping `multiDSExecCutTarget`. -/
@[expose] def multiDSExecCutRuntimeTarget (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiBCPartyPort n) control
    (multiDSExecCutTarget n cap msgCap control) (fun _ => 0)

/-! ### Association-list potential and cap-independent `ProtocolCap` helpers -/

private def tablePot {n : ℕ} {α : Type} (w : MultiBCSid n → α → ℕ)
    (tbl : List (MultiBCSid n × α)) : ℕ :=
  (tbl.map fun e => w e.1 e.2).sum

private theorem tablePot_getD_le {n : ℕ} {α : Type} (w : MultiBCSid n → α → ℕ)
    (tbl : List (MultiBCSid n × α)) (k : MultiBCSid n) (dflt : α) :
    w k ((tbl.lookup k).getD dflt) ≤ tablePot w tbl + w k dflt := by
  cases h : tbl.lookup k with
  | none => exact Nat.le_add_left _ _
  | some v =>
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
    have hmem : w k v ∈ (l₁ ++ (k, v) :: l₂).map fun e => w e.1 e.2 :=
      List.mem_map.mpr ⟨(k, v), List.mem_append_right l₁ (List.mem_cons_self ..), rfl⟩
    exact (List.le_sum_of_mem hmem).trans (Nat.le_add_right _ _)

private theorem tablePot_upsertAssoc_le {n : ℕ} {α : Type} (w : MultiBCSid n → α → ℕ)
    (tbl : List (MultiBCSid n × α)) (k : MultiBCSid n) (dflt v : α) {g : ℕ}
    (hv : w k v ≤ w k ((tbl.lookup k).getD dflt) + g) :
    tablePot w (upsertAssoc k v tbl) ≤ tablePot w tbl + w k dflt + g := by
  induction tbl with
  | nil =>
    simp only [tablePot, upsertAssoc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.lookup_nil, Option.getD_none] at hv ⊢
    omega
  | cons e rest ih =>
    rcases e with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      simp only [tablePot, upsertAssoc, ↓reduceIte, List.map_cons, List.sum_cons,
        List.lookup_cons_self, Option.getD_some] at hv ⊢
      omega
    · have hlk : ((k', v') :: rest).lookup k = rest.lookup k := by
        simp only [List.lookup_cons, beq_false_of_ne (Ne.symm hk)]
      rw [hlk] at hv
      have hih := ih hv
      simp only [tablePot, upsertAssoc, hk, ↓reduceIte, List.map_cons, List.sum_cons] at hih ⊢
      omega

private theorem queriesSatisfy_of_isCostBounded {ι α : Type} {S : OracleSpec ι} {c : ι → ℕ}
    {prog : OracleComp S α} {M : ℕ} (h : OracleComp.IsCostBounded c prog M) :
    prog.QueriesSatisfy fun q => c q ≤ M := by
  induction h with
  | pure _ _ => exact .pure _
  | liftBind op _ k _ ih =>
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
      ⟨Nat.le_add_left _ k, fun a => (ih a).mono fun _ hq => hq.trans (Nat.le_add_right k _)⟩

private abbrev MultiBCRoutedQ (n : ℕ) : Type :=
  (Fin n × MultiBCInput n) ⊕ RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)

private def GoodMultiBCQ {n : ℕ} (C : Finset (Fin n)) (B : ℕ) : MultiBCRoutedQ n → Prop
  | .inl (_, (_, .broadcast m)) => m.length ≤ B
  | .inr (.inl (_, (_, .broadcast m))) => m.length ≤ B
  | .inr (.inr (k, .corruptBroadcast (some m))) => k.sender ∈ C → m.length ≤ B
  | _ => True

private theorem GoodMultiBCQ.mono {n B₁ B₂ : ℕ} {C : Finset (Fin n)} (hB : B₁ ≤ B₂)
    {q : MultiBCRoutedQ n} (hq : GoodMultiBCQ C B₁ q) : GoodMultiBCQ C B₂ q := by
  match q with
  | .inl (_, (_, .broadcast _)) => exact hq.trans hB
  | .inr (.inl (_, (_, .broadcast _))) => exact hq.trans hB
  | .inr (.inr (_, .corruptBroadcast (some _))) => exact fun h => (hq h).trans hB
  | .inl (_, (_, .poll)) | .inr (.inl (_, (_, .poll))) | .inr (.inr (_, .poll))
  | .inr (.inr (_, .finalize)) | .inr (.inr (_, .corruptBroadcast none))
  | .inr (.inr (_, .deliver _)) => trivial

private def MultiBCGood {n : ℕ} (C : Finset (Fin n)) (B : ℕ) (s : MultiBCState n) : Prop :=
  s.corrupt = C ∧ ∀ k : MultiBCSid n,
    (s.getSession k).senderCorrupt = decide (k.sender ∈ C) ∧
      (∀ m ∈ (s.getSession k).submitted, m.length ≤ B) ∧
      (∀ o ∈ (s.getSession k).outcome, ∀ m ∈ o, m.length ≤ B)

private theorem repliesFitOn_query_le {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ} {State : Type}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)} {q : ιE} {s : m.State}
    {sO : State} (h : RepliesFitOn m iI iE b L oracle (ProbOracleComp.query q) s sO)
    {y : E q × m.State} (hr : ((m.handle q).run s) = pure y) :
    (iE.reply q y.1).length ≤ L := by
  cases h with
  | query fits _ =>
    exact fits (y, sO) (by
      rw [hr, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl)

private theorem multiBC_reply_le_of_good {n B : ℕ} [NeZero n] (C : Finset (Fin n))
    (k : MultiBCSid n) (st : BroadcastState n (List Bool))
    (hsub : ∀ m ∈ st.submitted, m.length ≤ B)
    (hout : ∀ o ∈ st.outcome, ∀ m ∈ o, m.length ≤ B)
    (q : (Fin n × MultiBCInput n) ⊕ MultiBCBackQ n) :
    let s : MultiBCState n := { cap := k.sid + 1, msgCap := B, corrupt := C, sessions := [(k, st)] }
    ((WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)).reply q
      (match q with | .inl (i, x) => (s.onInput i x).1 | .inr bq => (s.onBackdoor bq).1)).length ≤
      4 * B + 3 * n + 9 := by
  let s : MultiBCState n := { cap := k.sid + 1, msgCap := B, corrupt := C, sessions := [(k, st)] }
  have hfit := fMultiBCWord_repliesFitOn n (fun _ => k.sid + 1) (fun _ => B) 0 0 B C
    (fun _ _ => PMF.pure ([], ())) (ProbOracleComp.query q) s
    ⟨le_rfl, fun _ he => List.mem_singleton.mp he ▸ ⟨hsub, hout⟩⟩ ()
  rcases q with ⟨i, x⟩ | bq
  · exact repliesFitOn_query_le hfit (y := s.onInput i x) (ProbOracleComp.sample_pure _)
  · exact repliesFitOn_query_le hfit (y := s.onBackdoor bq) (ProbOracleComp.sample_pure _)

private theorem multiBC_onInput_good {n B : ℕ} [NeZero n] {C : Finset (Fin n)}
    (i : Fin n) (k : MultiBCSid n) (x : BroadcastInput (List Bool)) {s : MultiBCState n}
    (hs : MultiBCGood C B s) (hm : GoodMultiBCQ C B (.inl (i, (k, x)))) :
    ((multiBCPartyPort n).reply (s.onInput i (k, x)).1).length ≤ 4 * B + 3 * n + 9 ∧
      MultiBCGood C B (s.onInput i (k, x)).2 := by
  obtain ⟨hcor, hsub, hout⟩ := hs.2 k
  refine ⟨?_, ?_, fun k' => ?_⟩
  · have hfitB : bcInputFits B x = true := by
      cases x with
      | poll => rfl
      | broadcast _ => exact decide_eq_true hm
    have hrep := multiBC_reply_le_of_good C k (s.getSession k) hsub hout (.inl (i, (k, x)))
    simp only [MultiBCState.onInput, MultiBCState.getSession, List.lookup_cons_self,
      Option.getD_some, Nat.lt_succ_self, hfitB, and_self, ↓reduceIte,
      WordInterface.protocol, WordInterface.sum, WordInterface.net] at hrep ⊢
    split_ifs
    · exact hrep
    · exact Nat.zero_le _
  · dsimp only [MultiBCState.onInput]
    split_ifs <;> exact hs.1
  · rw [MultiBCState.getSession_onInput]
    split_ifs with hg
    · obtain ⟨-, -, rfl⟩ := hg
      refine ⟨by cases x <;> dsimp only [BroadcastState.onInput] <;> split_ifs <;> exact hcor, ?_,
        by rwa [BroadcastState.onInput_outcome_eq]⟩
      cases x with
      | broadcast m =>
        dsimp only [BroadcastState.onInput]
        split_ifs
        · exact fun _ hm' => Option.some.inj hm' ▸ hm
        · exact hsub
      | poll =>
        dsimp only [BroadcastState.onInput]
        split_ifs <;> exact hsub
    · exact hs.2 k'

private theorem multiBC_onBackdoor_good {n B : ℕ} [NeZero n] {C : Finset (Fin n)}
    (k : MultiBCSid n) (bq : BroadcastBackQ n (List Bool)) {s : MultiBCState n}
    (hs : MultiBCGood C B s) (hm : GoodMultiBCQ C B (.inr (.inr (k, bq)))) :
    ((multiBCBackPort n).reply (s.onBackdoor (k, bq)).1).length ≤ 4 * B + 3 * n + 9 ∧
      MultiBCGood C B (s.onBackdoor (k, bq)).2 := by
  obtain ⟨hcor, hsub, hout⟩ := hs.2 k
  refine ⟨?_, ?_, fun k' => ?_⟩
  · dsimp only [MultiBCState.onBackdoor]
    split_ifs
    · cases bq with
      | poll =>
        have hrep := multiBC_reply_le_of_good C k (s.getSession k) hsub hout (.inr (k, .poll))
        simpa only [MultiBCState.onBackdoor, MultiBCState.getSession, List.lookup_cons_self,
          Option.getD_some, Nat.lt_succ_self, bcBackQFits, and_self, ↓reduceIte,
          WordInterface.protocol, WordInterface.sum, WordInterface.net] using hrep
      | finalize =>
        dsimp only [BroadcastState.onBackdoor]
        split <;> try split_ifs
        all_goals exact Nat.zero_le _
      | corruptBroadcast _ | deliver _ =>
        dsimp only [BroadcastState.onBackdoor]
        split_ifs <;> exact Nat.zero_le _
    · exact Nat.zero_le _
  · dsimp only [MultiBCState.onBackdoor]
    split_ifs <;> exact hs.1
  · rw [MultiBCState.getSession_onBackdoor]
    split_ifs with hg
    · obtain ⟨-, -, rfl⟩ := hg
      refine ⟨by rwa [BroadcastState.onBackdoor_senderCorrupt_eq],
        by rwa [BroadcastState.onBackdoor_submitted_eq], ?_⟩
      cases bq with
      | poll | deliver _ =>
        dsimp only [BroadcastState.onBackdoor]
        try split_ifs
        all_goals exact hout
      | finalize =>
        cases hsm : (s.getSession k').submitted with
        | none => simpa [BroadcastState.onBackdoor, hsm] using hout
        | some m =>
          dsimp only [BroadcastState.onBackdoor]
          rw [hsm]
          split_ifs
          · exact fun _ ho' m' hm' => hsub m' (Option.some.inj (Option.some.inj ho' ▸ hm') ▸ hsm)
          · exact hout
      | corruptBroadcast o =>
        dsimp only [BroadcastState.onBackdoor]
        split_ifs with hcb
        · cases o with
          | none => exact fun _ ho' _ hm' => nomatch Option.some.inj ho' ▸ hm'
          | some _ =>
            exact fun _ ho' m' hm' =>
              Option.some.inj (Option.some.inj ho' ▸ hm') ▸ hm (of_decide_eq_true (hcor ▸ hcb.1))
        · exact hout
    · exact hs.2 k'

private theorem protocolCap_fMultiBCWord_of_good (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    {Q R : Type} {S : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R}
    (C : Finset (Fin n)) (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    {B : ℕ × List Bool → ℕ} (hB : ComputableInPolyTime B (encProd encUnary encBits) encUnary)
    (hZ : ∀ κ z, ProbOracleComp.QueriesSatisfy (GoodMultiBCQ C (B (κ, z)))
      (absorbAdversary C S Z κ z)) :
    Computational.ProtocolCap (multiBCPartyPort n) (multiBCBackPort n)
      (fMultiBCWord n cap msgCap).toProtocol S C Z := by
  refine ⟨fun e => 4 * B (e.secParam, e.aux) + 3 * n + 10, by realize_ppt,
    fun e σ oracle sO s₀ hs₀ => ?_⟩
  let m := corruptRouter C ((fMultiBCWord n cap msgCap).toProtocol e.secParam C)
  have hl := (fMultiBCWord n cap msgCap).corruptRouter_handle_inl_run_pure e.secParam C
    (onIn := MultiBCState.onInput) (fun _ _ _ => rfl)
  have hr := (fMultiBCWord n cap msgCap).corruptRouter_handle_inr_run_pure e.secParam C
    (onIn := MultiBCState.onInput) (onBack := MultiBCState.onBackdoor)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
  have hfit : ∀ {α : Type} (prog : ProbOracleComp _ α) (s : MultiBCState n),
      MultiBCGood C (B (e.secParam, e.aux)) s → ∀ sO : σ,
      ProbOracleComp.QueriesSatisfy (GoodMultiBCQ C (B (e.secParam, e.aux))) prog →
      RepliesFitOn m WordInterface.empty
        (WordInterface.exec (multiBCPartyPort n) (multiBCNetPort n)) e.replyBound
        (4 * B (e.secParam, e.aux) + 3 * n + 10) oracle prog s sO := by
    intro α prog
    induction prog with
    | pure a => exact fun s _ sO _ => .pure (m := m) a s sO
    | liftBind op cont ih =>
      intro s hs sO hp
      obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
      rcases op with _ | (⟨i, k, x⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩)
      · exact .coin fun a => ih a s hs sO (hc a)
      · by_cases hi : i ∈ C
        · exact .query_of_run_eq_pure (m := m) _ s s
            ((hl ..).trans (congrArg pure (ite_eq_left hi)))
            (Nat.zero_le _) (ih none s hs sO (hc none))
        · obtain ⟨hL, hs'⟩ := multiBC_onInput_good i k x hs hq
          exact .query_of_run_eq_pure (m := m) _ s _
            ((hl ..).trans (congrArg pure (ite_eq_right hi)))
            (Nat.le_succ_of_le hL) (ih _ _ hs' sO (hc _))
      · by_cases hi : i ∈ C
        · obtain ⟨hL, hs'⟩ := multiBC_onInput_good i k x hs (by cases x <;> exact hq)
          exact .query_of_run_eq_pure (m := m) _ s _
            ((hr ..).trans (congrArg pure (routedPure_inl_of_mem _ _ hi _ s)))
            (Nat.succ_le_succ hL) (ih _ _ hs' sO (hc _))
        · exact .query_of_run_eq_pure (m := m) _ s s
            ((hr ..).trans (congrArg pure (routedPure_inl_of_notMem _ _ hi _ s)))
            (Nat.succ_le_succ (Nat.zero_le _)) (ih _ s hs sO (hc _))
      · obtain ⟨hL, hs'⟩ := multiBC_onBackdoor_good k bq hs hq
        exact .query_of_run_eq_pure (m := m) _ s _
          ((hr ..).trans (congrArg pure (routedPure_inr _ _ _ _ s)))
          (Nat.succ_le_succ hL) (ih _ _ hs' sO (hc _))
  obtain rfl : s₀ = MultiBCState.init (cap e.secParam) (msgCap e.secParam) C :=
    (PMF.mem_support_pure_iff _ s₀).mp hs₀
  refine hfit _ _ ⟨rfl, fun k => ?_⟩ sO (hZ e.secParam e.aux)
  simp only [MultiBCState.getSession, MultiBCState.init, List.lookup_nil, Option.getD_none,
    MultiBCState.initSession]
  exact ⟨(by by_cases hk : k.sender ∈ C <;> simp [hk]),
    (fun _ h => by simp at h), (fun _ h => by simp at h)⟩

private theorem length_broadcast_query_le {n : ℕ} [NeZero n] (i : Fin n) (k : MultiBCSid n)
    (m : List Bool) :
    m.length ≤ ((multiBCPartyPort n).query (i, (k, .broadcast m))).length := by
  change m.length ≤ (encProd (encFinEnum (Fin n))
    (encProd (encMultiBCSid n) (encSilentOption encBits)) (i, (k, some m))).length
  enc_len

private theorem length_corruptBroadcast_query_le {n : ℕ} [NeZero n] (k : MultiBCSid n)
    (m : List Bool) :
    m.length ≤ ((multiBCBackPort n).query (k, .corruptBroadcast (some m))).length := by
  have hbq : ((broadcastBackPort n .bits).query (.corruptBroadcast (some m))).length =
      m.length + 3 := rfl
  change m.length ≤ (encProd (encMultiBCSid n) (broadcastBackPort n .bits).query
    (k, .corruptBroadcast (some m))).length
  enc_len [hbq]

private noncomputable def dsWordPot (n t : ℕ) [NeZero n] (C : Finset (Fin n))
    (sd : Fin n) (st : DSWordState n) : ℕ :=
  (((dsWordProtocol_exists_stepPolyBounded n sd t).choose.codec 0 C).enc st).length

private noncomputable def dsWordInitLen (n t : ℕ) [NeZero n] (p : Finset (Fin n) × Fin n) : ℕ :=
  dsWordPot n t p.1 p.2 (multiDSInitSession p.1)

private noncomputable def dsWordInitMax (n t : ℕ) [NeZero n] : ℕ :=
  Finset.univ.sup (dsWordInitLen n t)

private theorem le_dsWordInitMax {n t : ℕ} [NeZero n] (C : Finset (Fin n)) (sd : Fin n) :
    dsWordPot n t C sd (multiDSInitSession C) ≤ dsWordInitMax n t :=
  have h : dsWordInitLen n t (C, sd) ≤ Finset.univ.sup (dsWordInitLen n t) :=
    Finset.le_sup (Finset.mem_univ (C, sd))
  h

private theorem multiDSWordStep_pot_le {n t : ℕ} [NeZero n] (c mc : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) (tbl : MultiDSWordState n) :
    let iE := WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)
    let G := dsGrowthConst n t + dsWordInitMax n t + 8
    (iE.reply q (multiDSWordStep t c mc C q tbl).1).length ≤
        tablePot (fun k st => dsWordPot n t C k.sender st) tbl + G * ((iE.request q).length + 1) ∧
      tablePot (fun k st => dsWordPot n t C k.sender st) (multiDSWordStep t c mc C q tbl).2 ≤
        tablePot (fun k st => dsWordPot n t C k.sender st) tbl +
          G * ((iE.request q).length + 1) := by
  intro iE G
  let iS := WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)
  let w : MultiBCSid n → DSWordState n → ℕ := fun k st => dsWordPot n t C k.sender st
  have hcomb : ∀ (k : MultiBCSid n)
      (iq : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool)) {qLen : ℕ},
      (iS.request iq).length ≤ qLen →
      (iS.reply iq (dsWordStep k.sender t C iq (multiDSGetSession C tbl k)).1).length ≤
          tablePot w tbl + G * (qLen + 1) ∧
        tablePot w (upsertAssoc k
          (dsWordStep k.sender t C iq (multiDSGetSession C tbl k)).2 tbl) ≤
          tablePot w tbl + G * (qLen + 1) := by
    intro k iq qLen hq
    let st := multiDSGetSession C tbl k
    let y₀ : _ × (dsWordProtocol n k.sender t 0 C).State := dsWordStep k.sender t C iq st
    have hsp := (dsWordProtocol_exists_stepPolyBounded n k.sender t).choose_spec ⟨0, 0, C⟩ iq st y₀
      (by
        change y₀ ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
          (((dsWordProtocol n k.sender t 0 C).handle iq).run st))
        rw [dsWordProtocol_handle_eq_pure]
        simp only [OracleComp.support]
        rfl)
    rw [pow_one] at hsp
    have hr : (iS.reply iq y₀.1).length ≤
        w k ((tbl.lookup k).getD (multiDSInitSession C)) +
          dsGrowthConst n t * ((iS.request iq).length + 1) := hsp.1
    have hs : w k y₀.2 ≤ w k ((tbl.lookup k).getD (multiDSInitSession C)) +
        dsGrowthConst n t * ((iS.request iq).length + 1) := hsp.2
    have hi : w k (multiDSInitSession C) ≤ dsWordInitMax n t := le_dsWordInitMax C k.sender
    have hg := tablePot_getD_le w tbl k (multiDSInitSession C)
    have hu := tablePot_upsertAssoc_le w tbl k (multiDSInitSession C) y₀.2 hs
    have hG : dsGrowthConst n t + dsWordInitMax n t ≤ G := by
      dsimp only [G]
      omega
    have hmul : dsGrowthConst n t * ((iS.request iq).length + 1) ≤
        dsGrowthConst n t * (qLen + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hq)
    have hadd : dsGrowthConst n t * (qLen + 1) + dsWordInitMax n t ≤ G * (qLen + 1) := by
      nlinarith
    exact ⟨hr.trans (by omega), hu.trans (by omega)⟩
  rcases q with ⟨i, k, x⟩ | nq <;> dsimp only [multiDSWordStep] <;> split_ifs
  · exact hcomb k (.inl (i, x))
      ((Nat.le_add_left _ _).trans (length_multiBCKeyedParty_query_le (broadcastInputPort .bits)
        i k x))
  · exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
  · exact hcomb _ (.inr _) ((Nat.le_add_left _ _).trans (length_multiDSFullNetQEquiv_le nq))
  · have hrej := length_multiDSNetReject_le nq
    refine ⟨?_, Nat.le_add_right _ _⟩
    have h8 : 8 ≤ G := by
      dsimp only [G]
      omega
    have h8m : 8 ≤ G * ((iE.request (.inr nq)).length + 1) :=
      h8.trans (Nat.le_mul_of_pos_right G (Nat.succ_pos _))
    change ((multiDSFullNetPort n).reply (multiDSNetReject nq)).length ≤ _
    omega

private theorem repliesFitOn_of_cost_pot {ιE α σ : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (iE : WordInterface E) (b G : ℕ)
    (pot : M.State → ℕ)
    (hstep : ∀ q s (y : E q × M.State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b ((M.handle q).run s)) →
      (iE.reply q y.1).length ≤ pot s + G * ((iE.request q).length + 1) ∧
        pot y.2 ≤ pot s + G * ((iE.request q).length + 1))
    (oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    {prog : ProbOracleComp E α} {k Smax : ℕ} (hk : OracleComp.IsCostBounded iE.requestCost prog k)
    (s : M.State) (hs : pot s + k * G ≤ Smax) (sO : σ) :
    RepliesFitOn M WordInterface.empty iE b Smax oracle prog s sO := by
  induction hk generalizing s sO with
  | pure a _ => exact .pure a s sO
  | liftBind op cont k _ ih =>
    rcases op with _ | q
    · exact .coin fun a => ih a s
        (by simpa only [WordInterface.requestCost, Sum.elim_inl, Nat.add_zero] using hs) sO
    · have hs' : pot s + (k + ((iE.request q).length + 1)) * G ≤ Smax := hs
      rw [Nat.add_mul, Nat.mul_comm ((iE.request q).length + 1) G] at hs'
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · exact (hstep q s x.1 (ProbOracleComp.mem_support_of_mem oracle hx)).1.trans (by omega)
      · have hp := (hstep q s x.1 (ProbOracleComp.mem_support_of_mem oracle hx)).2
        exact ih x.1.1 x.1.2 (by omega) x.2

/-! ### Request-cost bounds and ideal/real `Computational.ExecCap` -/

/-- Library theorem: `multiDSWordSim` satisfies `AdversaryRequestCostBounded` whenever `msgCap` is
`PolynomiallyBounded` (regardless of whether `cap` and `msgCap` are poly-time computable). The
`PolynomiallyBounded` hypothesis is retained here because `AdversaryRequestCostBounded` quantifies
over arbitrary (including unreachable) states storing `msgCap κ`-bit decided payloads. -/
theorem adversaryRequestCostBounded_multiDSWordSim (n t : ℕ) [NeZero n]
    (cap msgCap : ℕ → ℕ) (hmsgPoly : PolynomiallyBounded msgCap) :
    AdversaryRequestCostBounded (multiBCNetPort n) (multiDSRoutedNetPort n)
      (multiDSWordSim n t cap msgCap) := by
  let size (x : PPTParam n × List Bool) : ℕ := (encProd (encPPTParam n) encBits x).length
  have hdec : PolyBounded size fun x =>
      ((multiDSRoutedNetPort n).query ((multiDSRoutedNetPort n).queryDecoder.decode x.2)).length :=
    ((multiDSRoutedNetPort n).queryDecoder.computableInPolyTime.comp
      (.snd (encPPTParam n) encBits)).polyBounded_length
  have hsec : ∀ x : PPTParam n × List Bool, x.1.secParam ≤ size x := fun x => by
    dsimp only [size]
    enc_len [encPPTParam_apply, encPPTParamFields]
  exact ⟨fun p req => 2 * (((multiDSRoutedNetPort n).query
        ((multiDSRoutedNetPort n).queryDecoder.decode req)).length + msgCap p.secParam + n + 6),
    by growth_poly,
    fun p req s => isCostBounded_multiDSWordSim n t cap msgCap p.secParam p.corrupted
      ((multiDSRoutedNetPort n).queryDecoder.decode req) s⟩

/-- Library theorem: ideal-side `Computational.ExecCap` for `fMultiBCWord` against any strict-PPT
simulator `S` satisfying `AdversaryRequestCostBounded` and any environment satisfying
`HasPolyRequestCost`, for arbitrary `cap msgCap : ℕ → ℕ` (requiring neither `ComputableInPolyTime`
nor `PolynomiallyBounded` on `cap` or `msgCap`). -/
theorem execCap_fMultiBCWord_of_cost (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) Q R}
    (hS : S.IsPPT (multiBCNetPort n) control)
    (hS_cost : AdversaryRequestCostBounded (multiBCNetPort n) control S)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.ExecCap (multiBCPartyPort n) (multiBCBackPort n) control
      (fMultiBCWord n cap msgCap).toProtocol S C Z := by
  refine ⟨(hS.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ, ?_⟩
  obtain ⟨B, hB, hZ'⟩ := hasPolyRequestCost_absorbAdversary (multiBCPartyPort n)
    (multiBCNetPort n) control hS_cost C Z hZ
  refine protocolCap_fMultiBCWord_of_good n cap msgCap C Z hB fun κ z =>
    (queriesSatisfy_of_isCostBounded (hZ' κ z)).mono fun op hop => ?_
  rcases op with _ | (⟨i, k, x⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩)
  · trivial
  · cases x with
    | poll => trivial
    | broadcast m =>
      have hlen : ((multiBCPartyPort n).query (i, (k, .broadcast m))).length + 1 ≤ B (κ, z) := hop
      exact (length_broadcast_query_le i k m).trans (by omega)
  · cases x with
    | poll => trivial
    | broadcast m =>
      have hlen : ((multiBCPartyPort n).query (i, (k, .broadcast m))).length + 2 ≤ B (κ, z) := hop
      exact (length_broadcast_query_le i k m).trans (by omega)
  · rcases bq with _ | _ | (_ | m) | _
    all_goals try trivial
    intro _
    have := length_corruptBroadcast_query_le k m
    change ((multiBCBackPort n).query (k, .corruptBroadcast (some m))).length + 2 ≤ _ at hop
    omega

/-- Library theorem: real-side `Computational.ExecCap` for `multiDSWordProtocol` against any
strict-PPT adversary `A` satisfying `AdversaryRequestCostBounded` and any environment satisfying
`HasPolyRequestCost`, for arbitrary `cap msgCap : ℕ → ℕ` (requiring neither `ComputableInPolyTime`
nor `PolynomiallyBounded` on `cap` or `msgCap`). -/
theorem execCap_multiDSWordProtocol_of_cost (n t : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : A.IsPPT (multiDSRoutedNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (multiDSRoutedNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.ExecCap (multiBCPartyPort n) (multiDSFullNetPort n) control
      (multiDSWordProtocol n t cap msgCap) A C Z := by
  refine ⟨(hA.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hZ, ?_⟩
  obtain ⟨B, hB, hZ'⟩ := hasPolyRequestCost_absorbAdversary (multiBCPartyPort n)
    (multiDSRoutedNetPort n) control hA_cost C Z hZ
  let G := dsGrowthConst n t + dsWordInitMax n t + 8
  have _ : ComputableInPolyTime (fun _ : EnvParam => G) encEnvParam encUnary := .const G
  refine ⟨fun e => B (e.secParam, e.aux) * G, by realize_ppt, fun e _ oracle sO s₀ hs₀ => ?_⟩
  obtain rfl : s₀ = [] := (PMF.mem_support_pure_iff ([] : MultiDSWordState n) s₀).mp hs₀
  refine repliesFitOn_of_cost_pot
    (corruptRouter C (multiDSWordProtocol n t cap msgCap e.secParam C))
    (WordInterface.exec (multiBCPartyPort n) (multiDSRoutedNetPort n)) e.replyBound G
    (tablePot fun k st => dsWordPot n t C k.sender st) (fun q s y hy => ?_) oracle
    (hZ' e.secParam e.aux) [] (Smax := B (e.secParam, e.aux) * G) (by simp [tablePot]) sO
  refine routeCorrupt_step_bounds (multiDSWordProtocol n t cap msgCap e.secParam C) C
    WordInterface.empty e.replyBound (multiBCPartyPort n) (multiDSFullNetPort n)
    (tablePot fun k st => dsWordPot n t C k.sender st) (fun L => G * (L + 1)) (fun L => by
      have hG : 1 ≤ G := by
        dsimp only [G]
        omega
      nlinarith)
    (Nat.zero_le _) hy
    (fun i x _ r s' hr => ?_) (fun nq _ r s' hr => ?_)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr)
    exact multiDSWordStep_pot_le (cap e.secParam) (msgCap e.secParam) C (.inl (i, x)) s
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hr)
    exact multiDSWordStep_pot_le (cap e.secParam) (msgCap e.secParam) C (.inr nq) s

/-! ### Ideal-side `ProtocolCap` for `multiDSWordSim` without `PolynomiallyBounded msgCap` -/

private noncomputable def corruptSimWeight (n t : ℕ) (C : Finset (Fin n)) (k : MultiBCSid n)
    (st : DSWordSimState n) : ℕ :=
  if k.sender ∈ C then
    (encDSWordState n t k.sender (DSWordSimState.equivWordState n st)).length
  else 0

private noncomputable def simInitMax (n t : ℕ) : ℕ :=
  Finset.univ.sup fun p : Finset (Fin n) × Fin n =>
    (encDSWordState n t p.2 (multiDSInitSession p.1)).length

private theorem le_simInitMax {n t : ℕ} (C : Finset (Fin n)) (k : MultiBCSid n)
    (hkC : k.sender ∈ C) :
    corruptSimWeight n t C k (multiDSSimInitSession C) ≤ simInitMax n t := by
  have h : (encDSWordState n t k.sender (multiDSInitSession C)).length ≤ simInitMax n t :=
    Finset.le_sup (f := fun p : Finset (Fin n) × Fin n =>
      (encDSWordState n t p.2 (multiDSInitSession p.1)).length) (Finset.mem_univ (C, k.sender))
  simpa only [corruptSimWeight, hkC, ↓reduceIte, multiDSSimInitSession, Equiv.apply_symm_apply]
    using h

private theorem dsWordSim_corrupt_growth {n : ℕ} [NeZero n] (sender : Fin n) (t κ : ℕ)
    {C : Finset (Fin n)} (hsender : sender ∈ C) (iq : DSFullNetQ n (List Bool))
    (s : DSWordSimState n)
    (y : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) × DSWordSimState n)
    (hy : y ∈ OracleComp.support (((dsWordSim n sender t κ C).handle (.inr iq)).run s)) :
    (encDSWordState n t sender (DSWordSimState.equivWordState n y.2)).length ≤
      (encDSWordState n t sender (DSWordSimState.equivWordState n s)).length +
        dsGrowthConst n t * (((dsFullNetPort n).query iq).length + 1) := by
  let st := (s.hybrid, s.syncSig)
  rcases iq with ⟨⟨i⟩⟩ | subQ
  · dsimp only [dsWordSim, StateT.run] at hy
    split_ifs at hy with hi hr0
    · exact OracleComp.eq_of_mem_supportWith_pure hy ▸ Nat.le_add_right _ _
    · exact absurd (hr0.2.2 ▸ hsender) hi
    · supp_cases hy with ⟨_, -, _, -, rfl⟩
      exact (length_stepHonestPartyWord_le (t := t) sender i st).trans (Nat.le_add_right _ _)
    · exact OracleComp.eq_of_mem_supportWith_pure hy ▸
        (length_stepHonestPartyWord_le (t := t) sender i st).trans (Nat.le_add_right _ _)
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact (length_dsSyncSigStepRouted_le (t := t) sender C subQ st).2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)

private theorem multiDSWordSim_corrupt_queries {n t : ℕ} [NeZero n] (mc κ : ℕ)
    (C : Finset (Fin n)) (k : MultiBCSid n) (iq : DSFullNetQ n (List Bool))
    (tbl : MultiDSWordSimState n) :
    ProbOracleComp.QueriesSatisfy
      (fun r => GoodMultiBCQ C (tablePot (corruptSimWeight n t C) tbl + simInitMax n t + n + 6)
        (.inr r))
      (ProbOracleComp.simulate (multiDSLiftSimQuery k mc)
        (((dsWordSim n k.sender t κ C).handle (.inr iq)).run (multiDSSimGetSession C tbl k))) := by
  have hcost : ProbOracleComp.QueriesSatisfy
      (fun sq => ((broadcastRoutedNetPort n).query sq).length + 1 ≤
        (encDSWordState n t k.sender (DSWordSimState.equivWordState n
          (multiDSSimGetSession C tbl k))).length + n + 6)
      (((dsWordSim n k.sender t κ C).handle (.inr iq)).run (multiDSSimGetSession C tbl k)) :=
    (queriesSatisfy_of_isCostBounded (isCostBounded_dsWordSim n k.sender t κ C (.inr iq) _)).mono
      fun | .inl _ => fun _ => trivial | .inr _ => fun h => h
  refine hcost.simulate fun | .inl _, _ => .pure _ | .inr bq, hsq => ?_
  dsimp only [multiDSLiftSimQuery]
  split_ifs
  · refine (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_)
    match bq with
    | .corruptBroadcast (some m) =>
      intro hkC
      have hg := tablePot_getD_le (corruptSimWeight n t C) tbl k (multiDSSimInitSession C)
      have hi := le_simInitMax (t := t) C k hkC
      simp only [corruptSimWeight, hkC, ↓reduceIte] at hg hi
      have hqM : m.length + 5 ≤ (encDSWordState n t k.sender (DSWordSimState.equivWordState n
          ((tbl.lookup k).getD (multiDSSimInitSession C)))).length + n + 6 := hsq
      omega
    | .poll | .finalize | .corruptBroadcast none | .deliver _ => trivial
  · exact .pure _

private theorem multiDSWordSim_corrupt_step {n t : ℕ} [NeZero n] (cap msgCap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n)) (q : RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
    (tbl : MultiDSWordSimState n) :
    let w := corruptSimWeight n t C
    ProbOracleComp.QueriesSatisfy
        (fun r => GoodMultiBCQ C (tablePot w tbl + simInitMax n t + n + 6) (.inr r))
        (((multiDSWordSim n t cap msgCap κ C).handle q).run tbl) ∧
      ∀ y ∈ OracleComp.support (((multiDSWordSim n t cap msgCap κ C).handle q).run tbl),
        tablePot w y.2 ≤ tablePot w tbl +
          (((multiDSRoutedNetPort n).query q).length + 1) *
            (dsGrowthConst n t + simInitMax n t) := by
  let w := corruptSimWeight n t C
  let s0 := multiDSSimInitSession C
  rcases q with _ | nq
  · exact ⟨.pure _, fun _ hy => (congrArg (fun p => tablePot w p.2)
      (OracleComp.eq_of_mem_supportWith_pure hy)).le.trans (Nat.le_add_right _ _)⟩
  · dsimp only [multiDSWordSim, StateT.run]
    split_ifs
    · refine ⟨(OracleComp.queriesSatisfy_map_iff _ _).mpr
        (multiDSWordSim_corrupt_queries (msgCap κ) κ C _ _ tbl), fun y hy => ?_⟩
      obtain ⟨res, hres, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      let k := (multiDSFullNetQEquiv n nq).1
      by_cases hkC : k.sender ∈ C
      · have hgr := dsWordSim_corrupt_growth k.sender t κ hkC _ _ res
          (ProbOracleComp.support_simulate_subset _ _ hres)
        have hq := length_multiDSFullNetQEquiv_le nq
        have hqM : ((multiDSRoutedNetPort n).query (.inr nq)).length =
            ((multiDSFullNetPort n).query nq).length + 1 := rfl
        have hi := le_simInitMax (t := t) C k hkC
        have hu := tablePot_upsertAssoc_le w tbl k s0 res.2
          (by simpa [w, corruptSimWeight, hkC, multiDSSimGetSession, s0] using hgr)
        nlinarith
      · have hu := tablePot_upsertAssoc_le w tbl k s0 res.2 (g := 0)
          (by simp [w, corruptSimWeight, hkC])
        simp only [w, corruptSimWeight, hkC, ↓reduceIte, Nat.add_zero] at hu
        exact hu.trans (Nat.le_add_right _ _)
    · exact ⟨.pure _, fun _ hy => (congrArg (fun p => tablePot w p.2)
        (OracleComp.eq_of_mem_supportWith_pure hy)).le.trans (Nat.le_add_right _ _)⟩

private theorem queriesSatisfy_liftSim_runFrom {n t : ℕ} [NeZero n] (cap msgCap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n)) (B : ℕ) {α : Type}
    {prog : ProbOracleComp (execSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))) α}
    {k : ℕ} (hk : OracleComp.IsCostBounded
      (WordInterface.exec (multiBCPartyPort n) (multiDSRoutedNetPort n)).requestCost prog k)
    (hkB : k ≤ B) (tbl : MultiDSWordSimState n)
    (htbl : tablePot (corruptSimWeight n t C) tbl + k * (dsGrowthConst n t + simInitMax n t) ≤
      B * (dsGrowthConst n t + simInitMax n t)) :
    ProbOracleComp.QueriesSatisfy
      (GoodMultiBCQ C (B + B * (dsGrowthConst n t + simInitMax n t) + simInitMax n t + n + 6))
      ((liftAdversary (Out := BroadcastOutput (List Bool))
        (multiDSWordSim n t cap msgCap κ C)).runFrom prog tbl) := by
  let M := multiDSWordSim n t cap msgCap κ C
  let LA := liftAdversary (n := n) (In := MultiBCInput n) (Out := BroadcastOutput (List Bool)) M
  induction hk generalizing tbl with
  | pure _ _ => exact .pure _
  | liftBind op cont k _ ih =>
    let sL : LA.State := tbl
    rcases op with m' | (⟨i, sk, x⟩ | qc)
    · refine ((Machine.runFrom_bind LA (ProbOracleComp.sample (.unifFin m')) cont sL).trans
        (by rw [Machine.runFrom_sample, bind_map_left])).symm ▸
        OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun a =>
          ih a (by simpa [WordInterface.requestCost] using hkB) tbl
            (by simpa [WordInterface.requestCost] using htbl)
    · have hk' : k + (((multiBCPartyPort n).query (i, (sk, x))).length + 1) ≤ B := hkB
      refine ((Machine.runFrom_bind LA (ProbOracleComp.query (.inl (i, (sk, x)))) cont sL).trans
        (by rw [Machine.runFrom_query, show (LA.handle (.inl (i, (sk, x)))).run sL =
          (fun a => (a, sL)) <$> ProbOracleComp.query (Sum.inl (i, (sk, x))) from
            liftAdversary_handle_inl M _ tbl, bind_map_left])).symm ▸
        OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun r => ih r (by omega) tbl
          ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans htbl)⟩
      cases x with
      | poll => trivial
      | broadcast m => exact (length_broadcast_query_le i sk m).trans (by omega)
    · have hk' : k + (((multiDSRoutedNetPort n).query qc).length + 1) ≤ B := hkB
      obtain ⟨hqs, hgr⟩ := multiDSWordSim_corrupt_step (t := t) cap msgCap κ C qc tbl
      have hsim : (LA.handle (.inr qc)).run sL = ProbOracleComp.simulate
          (fun r => ProbOracleComp.query (Sum.inr r)) ((M.handle qc).run tbl) :=
        (OracleComp.substitute_eq_interpret _ _).symm
      refine ((Machine.runFrom_bind LA (ProbOracleComp.query (.inr qc)) cont sL).trans
        (by rw [Machine.runFrom_query, hsim])).symm ▸
        OracleComp.QueriesSatisfy.bind_iff.mpr ⟨?_, fun y hy => ?_⟩
      · have hsle := (Nat.le_add_right (tablePot (corruptSimWeight n t C) tbl) _).trans htbl
        exact hqs.simulate fun _ hr => ProbOracleComp.QueriesSatisfy.query (hr.mono (by omega))
      · have hyG := hgr y (ProbOracleComp.support_simulate_subset _ _ hy)
        have : _ + (k + (((multiDSRoutedNetPort n).query qc).length + 1)) * _ ≤ _ := htbl
        exact ih y.1 (by omega) y.2 (by nlinarith)

private theorem protocolCap_fMultiBCWord_multiDSWordSim (n t : ℕ) [NeZero n]
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool))
      (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (hZ : HasPolyRequestCost (multiBCPartyPort n) (multiDSRoutedNetPort n) Z) :
    Computational.ProtocolCap (multiBCPartyPort n) (multiBCBackPort n)
      (fMultiBCWord n cap msgCap).toProtocol (multiDSWordSim n t cap msgCap) C Z := by
  obtain ⟨B, hB, hZ'⟩ := hZ
  have _ : ComputableInPolyTime (fun _ : ℕ × List Bool => dsGrowthConst n t + simInitMax n t)
      (encProd encUnary encBits) encUnary := .const _
  have _ : ComputableInPolyTime (fun _ : ℕ × List Bool => simInitMax n t)
      (encProd encUnary encBits) encUnary := .const _
  refine protocolCap_fMultiBCWord_of_good n cap msgCap C Z
    (B := fun p => B p + B p * (dsGrowthConst n t + simInitMax n t) + simInitMax n t + n + 6)
    (by realize_ppt) fun κ z =>
    OracleComp.QueriesSatisfy.bind_iff.mpr ⟨ProbOracleComp.QueriesSatisfy.sample _, fun s hs => by
      obtain rfl : s = ([] : MultiDSWordSimState n) := (PMF.mem_support_pure_iff _ s).mp (by
        simpa only [ProbOracleComp.support_sample, liftAdversary, Machine.liftRight,
          multiDSWordSim, ProbComp.eval_pure] using hs)
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (queriesSatisfy_liftSim_runFrom cap msgCap κ C (B (κ, z)) (hZ' κ z) le_rfl []
          (Nat.zero_add _).le)⟩

private theorem protocolCap_fMultiBCWord_compSim_multiDSWordSim (n t : ℕ) [NeZero n]
    (cap msgCap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : AdversaryRequestCostBounded (multiDSRoutedNetPort n) control A)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R)
    (hZ : HasPolyRequestCost (multiBCPartyPort n) control Z) :
    Computational.ProtocolCap (multiBCPartyPort n) (multiBCBackPort n)
      (fMultiBCWord n cap msgCap).toProtocol (compSim (multiDSWordSim n t cap msgCap) A) C Z := by
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (multiDSWordSim n t cap msgCap) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_fMultiBCWord_multiDSWordSim n t cap msgCap C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiBCPartyPort n) (multiDSRoutedNetPort n)
      control hA C Z hZ)

/-! ### Arbitrary-threshold `t` (`C.card ≤ t ∨ C = Finset.univ`) `Profile.execCut` realization -/

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over the local ideal
`fMultiSyncSigWord` hybrid without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; static corruption; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; not ITM UC [Canetti2020]): concrete
`Computational.RuntimeBudget` witness for threshold-`t` multi-session Dolev–Strong
(`multiDSWordProtocol` into `multiDSExecCutRuntimeTarget`), pairing any
`multiDSExecCutThresholdSource`-eligible adversary `A` with
`compSim (multiDSWordSim n t cap msgCap) A` (no `PolynomiallyBounded` hypothesis on `msgCap`). -/
theorem multiDSWord_execCut_concreteWitness_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness (multiDSExecCutThresholdRuntimeSource n t control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n t cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol A (compSim (multiDSWordSim n t cap msgCap) A)
      (fun _ b => b) (fun _ _ => 0) := by
  have hS : (compSim (multiDSWordSim n t cap msgCap) A).IsPPT (multiBCNetPort n) control :=
    isPPT_compSim_multiDSWordSim n t hcap hmsgCap hA.2
  refine ⟨⟨hS, trivial⟩, fun κ b C Z draw h => ?_, fun κ _ C Z draw h => ?_⟩
  · exact ⟨⟨(hS.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z h.1.1,
      protocolCap_fMultiBCWord_compSim_multiDSWordSim n t cap msgCap control
        hA.2.requestCostBounded C Z h.1.1⟩, h.2⟩
  · have hs := congrArg (draw κ).eval.bind (funext fun z =>
      eval_exec_multiDSWordProtocol_eq_ideal_adv t cap msgCap A C h.1.2 Z κ z)
    rw [Computational.sampled, Computational.sampled, hs, Game.advantage_self]

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over local ideal
`fMultiSyncSigWord`; static corruption; `SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost`
on environments; not ITM UC [Canetti2020]): concrete `Computational.RuntimeBudget` emulation for
threshold-`t` multi-session Dolev–Strong (`multiDSWordProtocol` into `multiDSExecCutRuntimeTarget`),
with no `PolynomiallyBounded` hypothesis on `msgCap`. -/
theorem multiDSWord_execCut_concreteEmulates_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (multiDSExecCutThresholdRuntimeSource n t control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n t cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, multiDSWord_execCut_concreteWitness_of_card_le n t hcap hmsgCap control hA⟩

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over local ideal
`fMultiSyncSigWord`; static corruption; `dummyAdversary` only; `HasPolyRequestCost` on environments;
not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened dummy-adversary witness for
threshold-`t` multi-session Dolev–Strong, pairing `dummyAdversary` with `multiDSWordSim` (no
`PolynomiallyBounded` hypothesis on `msgCap`). -/
theorem multiDSWord_execCut_dummy_witness_of_card_le (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (multiDSExecCutThresholdSource n t (multiDSRoutedNetPort n))
      (multiDSExecCutTarget n cap msgCap (multiDSRoutedNetPort n))
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (multiDSWordSim n t cap msgCap) := by
  have hS : (multiDSWordSim n t cap msgCap).IsPPT (multiBCNetPort n) (multiDSRoutedNetPort n) :=
    multiDSWordSim_isPPT n t hcap hmsgCap
  exact (multiDSWordDummyWitness_of_card_le n t hcap hmsgCap).mono
    (fun _ => ⟨hS, trivial⟩)
    (fun _ _ hz => ⟨hz.1, hz.2.2⟩)
    (fun C Z hz _ => ⟨hz.1,
      (hS.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hz.2.1,
      protocolCap_fMultiBCWord_multiDSWordSim n t cap msgCap C Z hz.2.1⟩)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over local ideal
`fMultiSyncSigWord`; static corruption; `SteadyAdversaryAdmissible`, `#5293`; `HasPolyRequestCost`
on environments; not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened
admissible-adversary witness for threshold-`t` multi-session Dolev–Strong, pairing any
`SteadyAdversaryAdmissible` adversary `A` with `compSim (multiDSWordSim n t cap msgCap) A` (no
`PolynomiallyBounded` hypothesis on `msgCap`). -/
theorem multiDSWord_execCut_admissible_witness_of_card_le (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSExecCutThresholdSource n t control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol A
      (compSim (multiDSWordSim n t cap msgCap) A) :=
  (multiDSWord_execCut_concreteWitness_of_card_le n t hcap hmsgCap control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `(n, t)` over local ideal
`fMultiSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; static corruption; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened asymptotic emulation for threshold-`t` multi-session
Dolev–Strong over all `SteadyAdversaryAdmissible` adversaries and `HasPolyRequestCost` environments
(no `PolynomiallyBounded` hypothesis on `msgCap`). -/
theorem multiDSWord_emulatesOn_execCut_admissible_of_card_le (n t : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSExecCutThresholdSource n t control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n t cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  (multiDSWord_execCut_concreteEmulates_of_card_le n t hcap hmsgCap control).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_zero

/-! ### Dishonest majority (`t = n - 1`, arbitrary `C`) `Profile.execCut` realization -/

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1`, `t = n - 1` over
local ideal `fMultiSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; static corruption; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; not ITM UC [Canetti2020]): concrete
`Computational.RuntimeBudget` witness for dishonest-majority (`t = n - 1`) multi-session
Dolev–Strong (`multiDSWordProtocol` into `multiDSExecCutRuntimeTarget`), with no
`PolynomiallyBounded` hypothesis on `msgCap`. -/
theorem multiDSWord_execCut_concreteWitness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A) :
    Computational.ConcreteWitness (multiDSExecCutRuntimeSource n control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n (n - 1) cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol A (compSim (multiDSWordSim n (n - 1) cap msgCap) A)
      (fun _ b => b) (fun _ _ => 0) :=
  (multiDSWord_execCut_concreteWitness_of_card_le n (n - 1) hcap hmsgCap control hA).mono
    (fun _ b => b) (fun _ b => b) (fun _ _ => 0) id
    (fun _ _ C _ _ h => ⟨⟨h.1, card_le_pred_or_eq_univ C⟩, h.2⟩)
    (fun _ _ _ _ _ _ ht => ht)
    (fun _ _ => le_rfl)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1`, `t = n - 1` over
local ideal `fMultiSyncSigWord`; static corruption; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; not ITM UC [Canetti2020]): concrete
`Computational.RuntimeBudget` emulation for dishonest-majority (`t = n - 1`) multi-session
Dolev–Strong (`multiDSWordProtocol` into `multiDSExecCutRuntimeTarget`), with no
`PolynomiallyBounded` hypothesis on `msgCap`. -/
theorem multiDSWord_execCut_concreteEmulates (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (multiDSExecCutRuntimeSource n control)
      (multiDSExecCutRuntimeTarget n cap msgCap control) (multiDSWordProtocol n (n - 1) cap msgCap)
      (fMultiBCWord n cap msgCap).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, multiDSWord_execCut_concreteWitness n hcap hmsgCap control hA⟩

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1`, `t = n - 1` over
local ideal `fMultiSyncSigWord`; static corruption; `dummyAdversary` only; `HasPolyRequestCost` on
environments; not ITM UC [Canetti2020]): `Computational.Profile.execCut`-hardened dummy-adversary
witness for dishonest-majority (`t = n - 1`) multi-session Dolev–Strong across all static corruption
sets (no `PolynomiallyBounded` hypothesis on `msgCap`). -/
theorem multiDSWord_execCut_dummy_witness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    Computational.Witness (multiBCPartyPort n) (multiDSRoutedNetPort n)
      (multiDSExecCutSource n (multiDSRoutedNetPort n))
      (multiDSExecCutTarget n cap msgCap (multiDSRoutedNetPort n))
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol
      (dummyAdversary n (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (multiDSWordSim n (n - 1) cap msgCap) :=
  (multiDSWord_execCut_dummy_witness_of_card_le n (n - 1) hcap hmsgCap).mono id
    (fun C _ hz => ⟨hz.1, hz.2, card_le_pred_or_eq_univ C⟩)
    (fun _ _ _ ht => ht)

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1`, `t = n - 1` over
local ideal `fMultiSyncSigWord`; static corruption; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened admissible-adversary witness for dishonest-majority
(`t = n - 1`) multi-session Dolev–Strong across all static corruption sets (no `PolynomiallyBounded`
hypothesis on `msgCap`). -/
theorem multiDSWord_execCut_admissible_witness (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A) :
    Computational.Witness (multiBCPartyPort n) control
      (multiDSExecCutSource n control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol A
      (compSim (multiDSWordSim n (n - 1) cap msgCap) A) :=
  (multiDSWord_execCut_concreteWitness n hcap hmsgCap control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward `#1212`, advancing `#10521` (falls short of
`Computational.BoundedEmulation` and `Computational.Realizes`: fixed `n ≥ 1`, `t = n - 1` over
local ideal `fMultiSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; static corruption; `SteadyAdversaryAdmissible`, `#5293`;
`HasPolyRequestCost` on environments; not ITM UC [Canetti2020]):
`Computational.Profile.execCut`-hardened asymptotic emulation for dishonest-majority (`t = n - 1`)
multi-session Dolev–Strong over all `SteadyAdversaryAdmissible` adversaries, all
`HasPolyRequestCost` environments, and arbitrary static corruption sets (no `PolynomiallyBounded`
hypothesis on `msgCap`). -/
theorem multiDSWord_emulatesOn_execCut_admissible (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiBCPartyPort n) control
      (multiDSExecCutSource n control) (multiDSExecCutTarget n cap msgCap control)
      (multiDSWordProtocol n (n - 1) cap msgCap) (fMultiBCWord n cap msgCap).toProtocol :=
  (multiDSWord_execCut_concreteEmulates n hcap hmsgCap control).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_zero

/-! ### Closed strict-PPT execution laws (arbitrary `t` and `C`) -/

/-- Under `multiDSExecCutSource n control`, for every `t : ℕ` and arbitrary static corruption set
`C : Finset (Fin n)`, the output law (`ProbComp.eval`) of the untruncated real execution of
`multiDSWordProtocol n t cap msgCap` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)` (`#1212`, `#5293`, `#10521`; fixed `(n, t, cap, msgCap, control, A, C, Z)`, local ideal
`fMultiSyncSigWord` hybrid, `SteadyAdversaryAdmissible`, `HasPolyRequestCost`, not ITM UC
[Canetti2020]; no `PolynomiallyBounded` bound on `msgCap`). -/
theorem isPPT_real_exec_multiDS_execCut (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hz : (multiDSExecCutSource n control).Tests (multiBCPartyPort n) control A C Z) :
    IsPPT encBool fun κ z =>
      exec (multiDSWordProtocol n t cap msgCap) A C Z κ z :=
  have hCap := execCap_multiDSWordProtocol_of_cost n t cap msgCap control hA.1
    hA.2.requestCostBounded C Z hz.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiBCInputPort n))
    (multiDSWordProtocol_isPPT n t hcap hmsgCap) hA.1 hz.1 C hCap.1 hCap.2

/-- Under `multiDSExecCutSource n control`, for every `t : ℕ` and arbitrary static corruption set
`C : Finset (Fin n)`, the output law (`ProbComp.eval`) of the untruncated ideal execution of
`fMultiBCWord` with `compSim (multiDSWordSim n t cap msgCap) A` is realized by one uniform closed
strict-PPT machine in `(1^κ, z)` directly via `isPPT_exec_of_reachable` (`#1212`, `#5293`,
`#10521`; fixed `(n, t, cap, msgCap, control, A, C, Z)`, local ideal `fMultiSyncSigWord` hybrid,
`SteadyAdversaryAdmissible`, `HasPolyRequestCost`, not ITM UC [Canetti2020]; no
`PolynomiallyBounded` bound on `msgCap`). -/
theorem isPPT_ideal_exec_multiDS_execCut (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) Q R}
    (hA : (multiDSExecCutSource n control).Eligible control A)
    {C : Finset (Fin n)}
    {Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R}
    (hz : (multiDSExecCutSource n control).Tests (multiBCPartyPort n) control A C Z) :
    IsPPT encBool fun κ z =>
      exec (fMultiBCWord n cap msgCap).toProtocol
        (compSim (multiDSWordSim n t cap msgCap) A) C Z κ z :=
  have hS := isPPT_compSim_multiDSWordSim n t hcap hmsgCap hA.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiBCInputPort n))
    (fMultiBCWord_isPPT n hcap hmsgCap).toProtocol hS hz.1 C
    ((hS.liftAdversary (party := multiBCPartyPort n)).replyCapOn_of_cost C Z hz.2)
    (protocolCap_fMultiBCWord_compSim_multiDSWordSim n t cap msgCap control
      hA.2.requestCostBounded C Z hz.2)

end Cslib.Crypto.Protocols.UC.DolevStrong

end
