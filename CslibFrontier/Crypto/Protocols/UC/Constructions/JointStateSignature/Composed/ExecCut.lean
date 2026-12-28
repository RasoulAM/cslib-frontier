/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.RuntimeRunFits
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for Plain-Model `JointStateSignature`

Advancing `#10521` (and still within the scope of `#1212`, `#8377`, `#5293`, and `#6043`; see the
model boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Composed/Realize.lean`, the
composed plain-model protocol
`jucSigPlainProtocol m S := compose (jucSigHybrid m) (sigProtocol S)` emulates
`(fsig.multiSession (Fin m)).toProtocol` under `S.EUFCMA` into the uncapped target profile
`jucSigTarget m Q R := Computational.Profile.all (jucIdealNetPort m)`. Because `jucSigTarget`
imposes no `Computational.ExecCap` (`AdversaryCap` or `ProtocolCap`) on the untruncated ideal
execution, it neither excludes self-echoing ideal simulators against `fsig.multiSession (Fin m)`
nor supplies the target-side `ExecCap` premise of `Computational.Witness.isPPT_ideal_exec`
(`#10521`).

This standalone leaf module adds `Computational.Profile.execCut` target hardening without modifying
any existing library module:

* **Port and scheme-independent source profile:** `jucSigPlainProtocolNetPort m` (unrouted real
  network port of `jucSigPlainProtocol m S`) and `jucSigPlainExecCutSource m control` (requiring
  `SteadyAdversaryAdmissible` on adversaries and `HasPolyRequestCost` on environments, with no
  signature-scheme, protocol, or simulator dependence), paired with the existing
  `jucSigExecCutTarget m control` from `JointStateSignature.Realize`.
* **Request-cost transport and child/real reply caps:**
  `hasPolyRequestCost_absorbHybrid_jucSigHybrid` and `hasPolyRequestCost_innerTester_jucSigHybrid`
  transport `HasPolyRequestCost` across `jucSigHybrid m` (polymorphic in the subroutine's network
  port). Together with `execCap_sigProtocol_of_cost` from `UCSignature.ExecCut`, this discharges
  the child `ReplyCap` premise of `jucSigPlainSource`
  (`childProtocolCap_sigProtocol_innerTester_of_cost`, `jucSigPlainSource_tests_of_cost`,
  `jucSigPlainSource_tests_of_execCutSource`). Combining `jucSigHybrid_parentCap` with
  `RunFits.of_comp_reachable` lifts any child `ReplyCap` on `innerTester (jucSigHybrid m) C A Z`
  directly to real-side `ProtocolCap` and `ExecCap` for `jucSigPlainProtocol m S`
  (`protocolCap_jucSigPlainProtocol_of_childCap`, `execCap_jucSigPlainProtocol_of_childCap`,
  `protocolCap_jucSigPlainProtocol_of_cost`, `execCap_jucSigPlainProtocol_of_cost`).
* **Ideal-side `ProtocolCap` and `ExecCap`:** `protocolCap_multiSig_of_cost` and
  `execCap_multiSig_of_cost` cover any `AdversaryRequestCostBounded` ideal simulator against
  `(fsig.multiSession (Fin m)).toProtocol`. Because `jucSigPlainDummySim m S` reads `pendingSign`
  from the ideal functionality and samples `WordSignatureScheme.sign`, it is not globally
  `AdversaryRequestCostBounded`; instead, a joint reachable field-length invariant via
  `RepliesFitPost.runFrom_comp_of_inv` establishes
  `protocolCap_multiSig_jucSigPlainDummySim_of_cost`,
  `execCap_multiSig_jucSigPlainDummySim_of_cost`,
  `protocolCap_multiSig_compSim_plainDummySim_of_cost`, and (reusing
  `Computational.adversaryCap_compSim_of_cost`) `execCap_multiSig_compSim_plainDummySim_of_cost`
  with no `SteadyAdversaryAdmissible` or `S.EUFCMA` hypothesis.
* **Hardened witnesses, emulation, and concrete corrupt-signer wrappers:**
  `jucSigPlain_execCut_dummy_witness`, `jucSigPlain_execCut_admissible_witness` (with explicit
  composed simulator `compSim (jucSigPlainDummySim m S) A`), and
  `jucSigPlain_emulatesOn_execCut_admissible` into `jucSigExecCutTarget m control` under `S.EUFCMA`,
  plus the zero-error `0 ∈ C` concrete wrappers `jucSigPlain_corrupt_execCut_concreteWitness_ppt`,
  `jucSigPlain_corrupt_execCut_concreteEmulates_ppt`, and
  `jucSigPlain_corrupt_execCut_concreteEmulates_runtime` mirroring `Composed.Concrete` without
  `S.EUFCMA`.
* **Closed uniform strict-PPT output laws (no `SteadyAdversaryAdmissible` or `S.EUFCMA`):**
  `isPPT_ideal_exec_multiSig_of_cost`, `isPPT_ideal_exec_jucSigPlain_dummy`,
  `isPPT_ideal_exec_jucSigPlain_compSim` (requiring only `AdversaryCap` and `HasPolyRequestCost` on
  `absorbAdversary C A Z`, neither `SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`),
  `isPPT_ideal_exec_jucSigPlain_of_cost`, `isPPT_real_exec_jucSigPlain_dummy`, and
  `isPPT_real_exec_jucSigPlain_of_cost` (routing through `isPPT_real_exec_sig_execCut`).

## Model boundary

Every result lives in this library's fixed-`m` (`m ≥ 1`, `[NeZero m]`), two-party (signer `0`,
verifier `1`), static-corruption (`C ⊆ Fin 2`), pull-based, adversary-scheduled, uniform
strict-PPT word-port UC model (`#8377`, `#5293`, `#6043`, `#10521`). No equivalence with
interactive Turing machine UC [Canetti2020], [CanettiRabin2003], or [Canetti2004] is claimed.

* **Adversaries (`#5293`):** the `Witness`, `EmulatesOn`, and concrete-emulation theorems retain
  `SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A` because `compSim
  (jucSigPlainDummySim m S) A` runs `A` against uncut replies of `jucSigPlainDummySim m S`
  (matching `Composed.Realize`). By contrast, `protocolCap_multiSig_compSim_plainDummySim_of_cost`,
  `execCap_multiSig_compSim_plainDummySim_of_cost`, `protocolCap_jucSigPlainProtocol_of_cost`,
  `execCap_jucSigPlainProtocol_of_cost`, `isPPT_ideal_exec_jucSigPlain_of_cost`, and
  `isPPT_real_exec_jucSigPlain_of_cost` drop `SteadyAdversaryAdmissible` in favor of
  `AdversaryRequestCostBounded`, while `isPPT_ideal_exec_jucSigPlain_compSim` and the
  `*_of_childCap` lemmas drop `AdversaryRequestCostBounded` as well.
* **Real-protocol strict PPT:** matching `Composed.Realize` and `UCSignature.ExecCut`, this module
  does not prove `Protocol.IsPPT` for `jucSigPlainProtocol m S`, so it yields
  `Computational.EmulatesOn` rather than `Computational.BoundedEmulation`; closed real-execution
  `IsPPT encBool` is obtained by transferring through `exec_compose_dummy` to
  `isPPT_real_exec_sig_execCut`.
* **Sealed-key boundary and concrete profiles:** corrupted-signer (`0 ∈ C`) executions inherit the
  sealed-key boundary of `sigProtocol S` (`sigResource S` keeps `(pk, sk)` sealed). The concrete
  corrupt-signer wrappers use `ConcreteProfile.ofPPTBudget` and `ConcreteProfile.ofRuntime`
  (matching `Composed.Concrete`, not adversary-budgeted `ConcreteProfile.ofFullRuntime`).
* **EUF-CMA and auxiliary input:** `S.EUFCMA` appears only in the asymptotic witness and emulation
  theorems (`jucSigPlain_execCut_dummy_witness`, `jucSigPlain_execCut_admissible_witness`,
  `jucSigPlain_emulatesOn_execCut_admissible`), and `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigPlainProtocolNetPort`: unrouted real network `WordPort` of
  `jucSigPlainProtocol m S`.
* `Cslib.Crypto.Protocols.UC.jucSigPlainExecCutSource`: scheme- and simulator-independent
  `HasPolyRequestCost` source profile for `jucSigPlainProtocol m S`.

## Main results

* `Cslib.Crypto.Protocols.UC.jucSigPlainExecCutSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.hasPolyRequestCost_absorbHybrid_jucSigHybrid`,
  `Cslib.Crypto.Protocols.UC.hasPolyRequestCost_innerTester_jucSigHybrid`,
  `Cslib.Crypto.Protocols.UC.childProtocolCap_sigProtocol_innerTester_of_cost`,
  `Cslib.Crypto.Protocols.UC.jucSigPlainSource_tests_of_cost`,
  `Cslib.Crypto.Protocols.UC.jucSigPlainSource_tests_of_execCutSource`: dummy eligibility, hybrid
  request-cost transport, and child `ReplyCap` discharge into `jucSigPlainSource`.
* `Cslib.Crypto.Protocols.UC.protocolCap_jucSigPlainProtocol_of_childCap`,
  `Cslib.Crypto.Protocols.UC.execCap_jucSigPlainProtocol_of_childCap`,
  `Cslib.Crypto.Protocols.UC.protocolCap_jucSigPlainProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_jucSigPlainProtocol_of_cost`: real-side `ProtocolCap` and
  `ExecCap` for `jucSigPlainProtocol m S`.
* `Cslib.Crypto.Protocols.UC.protocolCap_multiSig_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_multiSig_of_cost`,
  `Cslib.Crypto.Protocols.UC.protocolCap_multiSig_jucSigPlainDummySim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_multiSig_jucSigPlainDummySim_of_cost`,
  `Cslib.Crypto.Protocols.UC.protocolCap_multiSig_compSim_plainDummySim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_multiSig_compSim_plainDummySim_of_cost`: ideal-side
  `ProtocolCap` and `ExecCap` bounds without `SteadyAdversaryAdmissible` or `S.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.jucSigPlain_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_emulatesOn_execCut_admissible`: `Profile.execCut`-hardened
  witnesses and `Computational.EmulatesOn` into `jucSigExecCutTarget` under `S.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_execCut_concreteWitness_ppt`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_execCut_concreteEmulates_ppt`,
  `Cslib.Crypto.Protocols.UC.jucSigPlain_corrupt_execCut_concreteEmulates_runtime`: zero-error
  `0 ∈ C` concrete `PPTEnvBudget` and `RuntimeBudget` realizations targeting `jucSigExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_multiSig_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_jucSigPlain_dummy`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_jucSigPlain_compSim`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_jucSigPlain_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_jucSigPlain_dummy`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_jucSigPlain_of_cost`: closed uniform strict-PPT output
  laws for untruncated ideal and real executions without `SteadyAdversaryAdmissible` or `S.EUFCMA`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729.
* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Cryptology ePrint Archive 2003/239, August 2004 revision.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), 2020.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open scoped NNReal

/-! ### 1. Unrouted real network port and `Profile.execCut` source profile -/

/-- Library definition (no cited definition): unrouted network word port of
`jucSigPlainProtocol m S`, combining `jucTickPort m` with `sigRealNetPort` so that
`WordPort.sum (jucPartyPort m) (jucSigPlainProtocolNetPort m)` is `jucSigPlainNetPort m`. -/
abbrev jucSigPlainProtocolNetPort (m : ℕ) [NeZero m] :
    WordPort (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) :=
  WordPort.sum (jucTickPort m) sigRealNetPort

/-- Library definition (no cited definition): scheme-, protocol-, simulator-, adversary- (on
`tester`), and corruption-set-independent source profile for `jucSigPlainProtocol m S` at control
port `control` (`#10521`, `#5293`). Adversaries satisfy `SteadyAdversaryAdmissible`; admitted
environments carry a uniform polynomial-time computable unary bound on total per-run
`WordInterface.requestCost` (`HasPolyRequestCost`), discharging the child `ReplyCap` of
`jucSigPlainSource` for every `WordSignatureScheme S`. -/
@[expose] def jucSigPlainExecCutSource (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R where
  network := jucSigPlainNetPort m
  adversary A := SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A
  tester _ _ Z := HasPolyRequestCost (jucPartyPort m) control Z

/-- `dummyAdversary` is eligible in `jucSigPlainExecCutSource m (jucSigPlainNetPort m)`. -/
theorem jucSigPlainExecCutSource_eligible_dummy (m : ℕ) [NeZero m] :
    (jucSigPlainExecCutSource m (jucSigPlainNetPort m)).Eligible (jucSigPlainNetPort m)
      (dummyAdversary 2 (JucPlainRoutedQ m) JucPlainRoutedR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (jucSigPlainNetPort m),
    steadyAdversaryAdmissible_dummy 2 (jucSigPlainNetPort m)⟩

/-! ### 2. Shared slot/payload length bounds -/

private def InputPayloadBounded (L : ℕ) : SigInput → Prop
  | .sign msg => msg.length ≤ L
  | .verify pk msg sig => (encSigVerifyTriple (pk, msg, sig)).length ≤ L
  | _ => True

private def SlotsInBounded (L : ℕ) (p : SigSlots) : Prop :=
  (∀ msg, p.pendingSign = some msg → msg.length ≤ L) ∧
    ∀ pk msg sig, p.pendingVerify = some (pk, msg, sig) →
      (encSigVerifyTriple (pk, msg, sig)).length ≤ L

private theorem length_sigIOPort_le_jucParty {m : ℕ} [NeZero m]
    (q : Fin 2 × SubSessionInput (Fin m) SigInput) :
    (sigIOPort.query q.2.input).length ≤ ((jucPartyPort m).query q).length := by
  enc_len [jucPartyPort, WordPort.party, jucIOPort, WordPort.ofDecoder, Decoder.mapEquiv,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem inputPayloadBounded_of_io {L : ℕ} {x : SigInput}
    (hx : (sigIOPort.query x).length ≤ L) : InputPayloadBounded L x := by
  rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _
  · trivial
  · trivial
  · exact (Nat.le_add_right msg.length 3).trans hx
  · trivial
  · exact (Nat.le_add_right (encSigVerifyTriple (pk, msg, sig)).length 5).trans hx
  · trivial

private theorem length_encSigVerifyTriple_tagSession_le {m : ℕ} (j : Fin m)
    (pk msg sig : List Bool) :
    (encSigVerifyTriple (pk, tagSession j msg, sig)).length ≤
      2 * m + (encSigVerifyTriple (pk, msg, sig)).length := by
  have hj := j.isLt
  enc_len [encSigVerifyTriple, length_tagSession]

private theorem slotsInBounded_onInput {L : ℕ} {p : SigSlots} (hp : SlotsInBounded L p)
    (vk : Option (List Bool)) (i : Fin 2) {x : SigInput} (hx : InputPayloadBounded L x) :
    SlotsInBounded L (p.onInput vk i x).2 := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, ↓reduceIte, SigSlots.onSigner]
    all_goals try split_ifs
    all_goals try exact hp
    exact ⟨fun _ hm => Option.some.inj hm ▸ hx, hp.2⟩
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte, SigSlots.onVerifier]
    all_goals try split_ifs
    all_goals try exact hp
    refine ⟨hp.1, fun _ _ _ hv => ?_⟩
    cases Option.some.inj hv
    exact hx

private theorem inputPayloadBounded_tagInput {m B : ℕ} (j : Fin m) {x : SigInput}
    (hx : InputPayloadBounded B x) : InputPayloadBounded (2 * m + B) (tagInput j x) := by
  rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _
  · trivial
  · trivial
  · have := length_tagSession_le j msg
    change (tagSession j msg).length ≤ _
    dsimp only [InputPayloadBounded] at hx
    omega
  · trivial
  · exact (length_encSigVerifyTriple_tagSession_le j pk msg sig).trans (Nat.add_le_add_left hx _)
  · trivial

/-! ### 3. Request-cost transport through `jucSigHybrid m` and real-side caps -/

section HybridCost

open OracleComp (IsCostBounded support eq_of_mem_supportWith_pure mem_supportWith_map_iff
  mem_supportWith_freeMBind_iff isCostBounded_map_iff supportWith_mono supportWith_interpret)
open Machine (runFrom_bind runFrom_sample)
open Computational (outerNetPort)
open ProbOracleComp (sample isCostBounded_sample)
open Option (map_eq_some_iff)
open Function (update update_self update_of_ne)
open Nat (le_add_left le_of_succ_le le_of_add_right_le zero_le)
open JucSide (collect_of_idle collect_some)
open SigSlots (deliver_key deliver_signature deliver_verified)

private theorem jucSide_collect_inBounded {m B : ℕ} {d : JucSide m}
    (h : ∀ j, SlotsInBounded B (d.slots j)) (r : Option SigOutput) (j : Fin m) :
    SlotsInBounded B ((d.collect r).slots j) := by
  rcases r with _ | r <;> try exact h j
  rcases ha : d.active with _ | a <;> try exact by simpa only [collect_of_idle ha] using h j
  rcases eq_or_ne j a with rfl | hja <;> try simpa [collect_some ha, update_of_ne hja] using h j
  cases r <;> simp only [collect_some ha, update_self, deliver_key, deliver_signature,
    deliver_verified] <;> first | exact h j | exact ⟨by simp, (h j).2⟩ | exact ⟨(h j).1, by simp⟩

private theorem jucSigHybrid_raw_step {m κ B : ℕ} (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucNetQ m) (s : JucState m)
    (hs : ∀ i j, SlotsInBounded B ((s.side i).slots j))
    (hq : ∀ i req, q = .inl (i, req) → (sigIOPort.query req.input).length ≤ B) :
    IsCostBounded (Sum.elim (fun _ => 0) fun p => (sigPartyPort.query p).length + 1)
      (((jucSigHybrid m κ C).handle q).run s) (B + 2 * m + 36) ∧
      ∀ y ∈ support (((jucSigHybrid m κ C).handle q).run s),
        ∀ i j, SlotsInBounded B ((y.2.side i).slots j) := by
  let U := SlotsInBounded B
  let P := sigPartyPort.query
  have hpoll (i : Fin 2) : (P (i, sigPoll i)).length + 1 ≤ 12 := by fin_cases i <;> decide
  have hcol i r := jucSide_collect_inBounded (hs i) r
  have hupd i {d : JucSide m} (hd : ∀ j, U (d.slots j)) k j : U ((update s.side i d k).slots j) :=
    if h : k = i then by simp [h, hd] else by simp [h, U, hs]
  have hfu i r j₀ {v} (hv : U v) j' : U (update ((s.side i).collect r).slots j₀ v j') :=
    if h : j' = j₀ then by simp [h, hv] else by simp [h, U, hcol]
  have hq0 p {c} (hp : (P p).length + 1 ≤ c) {α} (f : _ → α) :=
    ((IsCostBounded.query (spec := probOracleSpec (partySpec 2 SigInput SigOutput))
      (cost := Sum.elim (fun _ => 0) fun r => (P r).length + 1) (.inr p)).bind
      fun r => .pure (f r) 0).mono hp
  rcases q with ⟨i, req⟩ | j | ⟨i, j⟩
  · refine ⟨hq0 _ ((hpoll i).trans (by omega)) _, fun _ hy => ?_⟩
    supp_cases hy [jucSigHybrid, StateT.run] with ⟨r, -, rfl⟩
    exact hupd i (hfu i r _ (slotsInBounded_onInput (hcol i r _) _ i
      (inputPayloadBounded_of_io (hq i req rfl))))
  · refine ⟨((IsCostBounded.query (Sum.inr ((0 : Fin 2), SigInput.pollSign))).bind (m := 24)
      fun _ => by dsimp only
                  split_ifs <;> try exact (IsCostBounded.pure _ 0).mono (zero_le _)
                  exact ((IsCostBounded.query (Sum.inr ((0 : Fin 2), SigInput.keyGen))).bind
                    fun _ => hq0 (0, .pollKey) (c := 12) (by decide) _).mono (by decide)).mono
      ((Nat.add_le_add_right (hpoll 0) 24).trans (by omega)), fun _ hy => ?_⟩
    supp_cases hy [jucSigHybrid, StateT.run] with ⟨r, -, ⟨-, -, -, k, -, rfl⟩ | ⟨-, rfl⟩⟩ <;>
      try exact hupd 0 (hcol 0 r)
    cases sigKeyOf k <;> first | exact hupd 0 (hcol 0 r) | exact hupd 0 (hfu 0 r j (hcol 0 r j))
  · refine ⟨((IsCostBounded.query (Sum.inr (i, sigPoll i))).bind (m := B + 2 * m + 20)
      fun r => ?_).mono ((Nat.add_le_add_right (hpoll i) _).trans (by omega)), fun _ hy => ?_⟩
    · dsimp only
      rcases hnx : ((s.side i).collect r).next i j with _ | x <;>
        try exact (IsCostBounded.pure _ 0).mono (zero_le _)
      have hi2 : (encFinEnum (Fin 2) i).length < 2 := by fin_cases i <;> decide
      obtain ⟨-, y, hy, rfl⟩ := by simpa only [JucSide.next, Option.ite_none_right_eq_some,
        Option.isNone_iff_eq_none, map_eq_some_iff] using hnx
      have hpay := inputPayloadBounded_tagInput j (x := y) <| by
        fin_cases i <;> obtain ⟨_, h, rfl⟩ := map_eq_some_iff.mp hy <;>
          first | exact (hcol 0 r j).1 _ h | exact (hcol 1 r j).2 _ _ _ h
      have hx : (sigIOPort.query (tagInput j y)).length ≤ 2 * m + B + 5 := by
        rcases y with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;> try exact le_add_left _ _
        exacts [(Nat.add_le_add_right hpay 3).trans (by omega), Nat.add_le_add_right hpay 5]
      exact hq0 (i, _) (by enc_len [P, sigPartyPort, WordPort.party]) _
    · supp_cases hy [jucSigHybrid, StateT.run] with ⟨r, -, hy'⟩
      cases hnx : ((s.side i).collect r).next i j <;> rw [hnx] at hy' <;> first
        | exact eq_of_mem_supportWith_pure hy' ▸ hupd i (hcol i r)
        | exact (mem_supportWith_freeMBind_iff.mp hy').elim fun _ h =>
            eq_of_mem_supportWith_pure h.2 ▸ hupd i (hcol i r)

private theorem hasPolyRequestCost_absorbHybrid_jucSigHybrid_step {m κ B : ℕ} [NeZero m]
    {NQ NR : Type} (subNet : WordPort NQ NR) (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕
      RoutedNetQ 2 (SubSessionInput (Fin m) SigInput) (JucNetQ m ⊕ RoutedNetQ 2 SigInput NQ))
    (s : JucState m) (hs : ∀ i j, SlotsInBounded B ((s.side i).slots j))
    (hq : ((WordInterface.exec (jucPartyPort m)
      (outerNetPort (jucPartyPort m) (jucTickPort m) sigPartyPort subNet)).request
      q).length + 1 ≤ B) :
    let M := routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 SigInput NQ)
      (NR := RoutedNetR SigOutput NR) (jucSigHybrid m κ C))
    let iI := WordInterface.exec sigPartyPort (WordPort.sum sigPartyPort subNet)
    IsCostBounded iI.requestCost ((M.handle q).run s) (B + 2 * m + 36) ∧
      ∀ y ∈ support ((M.handle q).run s), ∀ i j, SlotsInBounded B ((y.2.side i).slots j) := by
  let S := protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput NQ) (RoutedNetR SigOutput NR)
  let ok {α} (p : ProbOracleComp S (α × JucState m)) :=
    IsCostBounded (WordInterface.exec sigPartyPort (sigPartyPort.sum subNet)).requestCost p
      (B + 2 * m + 36) ∧ ∀ y ∈ support p, ∀ i j, SlotsInBounded B ((y.2.side i).slots j)
  have hraw q' hq' : ok (liftParty (((jucSigHybrid m κ C).handle q').run s)) :=
    let hp := jucSigHybrid_raw_step (κ := κ) C q' s hs hq'
    ⟨isCostBounded_liftParty _ hp.1, fun _ hy => hp.2 _ (supportWith_mono (fun _ _ _ => trivial) _
      ((congrArg (_ ∈ ·) (supportWith_interpret _ (fun _ => Set.univ) _)).mp hy))⟩
  have hmap {α β} (f : α → β) {p} (hp : ok p) : ok ((fun z => (f z.1, z.2)) <$> p) :=
    ⟨(isCostBounded_map_iff _ _ _).mpr hp.1,
      fun _ hy => (mem_supportWith_map_iff.mp hy).elim fun z h => h.2 ▸ hp.2 z h.1⟩
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | t | nq <;>
    dsimp only [routeCorrupt, routeNet, hybridWrap] <;> try split_ifs
  all_goals try exact ⟨.mono (.pure _ 0) (zero_le _), fun _ h => eq_of_mem_supportWith_pure h ▸ hs⟩
  · exact hraw (.inl (i, req)) fun _ _ e =>
      (Prod.mk.inj (Sum.inl.inj e)).2 ▸ (length_sigIOPort_le_jucParty _).trans (le_of_succ_le hq)
  all_goals uc_norm [queryAdv]
  · exact hmap Sum.inl (hraw (.inl (i, req)) fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2 ▸
      (length_sigIOPort_le_jucParty _).trans (le_of_succ_le (le_of_succ_le hq)))
  · dsimp only [StateT.run]
    exact hmap Sum.inr (hmap Sum.inl (hraw (.inr t) fun _ _ h => nomatch h))
  · exact ⟨((IsCostBounded.query (spec := probOracleSpec S) (.inr (.inr nq))).bind fun _ =>
      .pure _ 0).mono ((le_of_succ_le (le_of_succ_le hq)).trans (by omega)), fun _ hy =>
      (mem_supportWith_freeMBind_iff.mp hy).elim fun _ h => eq_of_mem_supportWith_pure h.2 ▸ hs⟩

/-- Library infrastructure (no cited result): absorbing `jucSigHybrid m` preserves
`HasPolyRequestCost` for every subroutine network port `subNet`, static corruption set `C`, and
environment `Z` (no `Z.IsPPT` or signature scheme required; `#10521`). -/
theorem hasPolyRequestCost_absorbHybrid_jucSigHybrid (m : ℕ) [NeZero m] {NQ NR : Type}
    (subNet : WordPort NQ NR) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (RoutedNetQ 2 (SubSessionInput (Fin m) SigInput) (JucNetQ m ⊕ RoutedNetQ 2 SigInput NQ))
      (RoutedNetR SigOutput (Unit ⊕ RoutedNetR SigOutput NR)))
    (hCost : HasPolyRequestCost (jucPartyPort m)
      (outerNetPort (jucPartyPort m) (jucTickPort m) sigPartyPort subNet) Z) :
    HasPolyRequestCost sigPartyPort (WordPort.sum sigPartyPort subNet)
      (absorbHybrid C (jucSigHybrid m) Z) := by
  obtain ⟨B, hB, hZ⟩ := hCost
  refine ⟨fun p => B p * (B p + 2 * m + 36), by realize_ppt, fun κ z => ?_⟩
  let M := routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 SigInput NQ)
    (NR := RoutedNetR SigOutput NR) (jucSigHybrid m κ C))
  let iE := WordInterface.exec (jucPartyPort m)
    (outerNetPort (jucPartyPort m) (jucTickPort m) sigPartyPort subNet)
  have hrun : ∀ {α} {prog : ProbOracleComp _ α} {k}, k ≤ B (κ, z) → IsCostBounded iE.requestCost
      prog k → ∀ s : JucState m, (∀ i j, SlotsInBounded (B (κ, z)) ((s.side i).slots j)) →
      IsCostBounded (WordInterface.exec sigPartyPort (sigPartyPort.sum subNet)).requestCost
      (M.runFrom prog s) (k * (B (κ, z) + 2 * m + 36)) := fun hkB hbk => by
    induction hbk with
    | pure _ _ => exact fun _ _ => .pure _ _
    | liftBind op cont k _ ih => exact fun s hs => match op with
      | .inl c => (runFrom_bind M (sample (.unifFin c)) cont s).symm ▸
          (runFrom_sample M _ s ▸ bind_map_left _ _ _) ▸
          ((isCostBounded_sample _ _).bind fun u => ih u hkB s hs).mono (Nat.zero_add _).le
      | .inr q => by
          uc_norm
          obtain ⟨hc, hi⟩ := hasPolyRequestCost_absorbHybrid_jucSigHybrid_step subNet C q s hs
            ((le_add_left _ k).trans hkB)
          exact (hc.bind_on_support fun y hy => ih y.1 (by omega) y.2 (hi y hy)).mono
            (by nlinarith [show 1 ≤ iE.requestCost (.inr q) from Nat.succ_pos _])
  uc_norm [absorbHybrid, Machine.link, routeCorrupt, hybridWrap, jucSigHybrid]
  exact (isCostBounded_map_iff _ _ _).mpr (hrun le_rfl (hZ κ z) {} fun _ _ => ⟨by simp, by simp⟩)

end HybridCost

/-- Transport `HasPolyRequestCost` through both `absorbAdversary C A` and `absorbHybrid C
(jucSigHybrid m)` (i.e., `Computational.innerTester (jucSigHybrid m) C A Z`) whenever `A`
satisfies `AdversaryRequestCostBounded` (no `A.IsPPT`, `SteadyAdversaryAdmissible`, or `Z.IsPPT`;
`#10521`). -/
theorem hasPolyRequestCost_innerTester_jucSigHybrid (m : ℕ) [NeZero m] {NQ NR Q R : Type}
    (subNet : WordPort NQ NR) (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput NQ) (Unit ⊕ RoutedNetR SigOutput NR) Q R}
    (hAcost : AdversaryRequestCostBounded
      (Computational.outerNetPort (jucPartyPort m) (jucTickPort m) sigPartyPort subNet)
      control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    HasPolyRequestCost sigPartyPort (WordPort.sum sigPartyPort subNet)
      (Computational.innerTester (jucSigHybrid m) C A Z) :=
  hasPolyRequestCost_absorbHybrid_jucSigHybrid m subNet C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (jucPartyPort m) _ control hAcost C Z hCost)

/-- Discharge the child `ReplyCap` condition of `jucSigPlainSource` for `corruptRouter C
(sigProtocol S)` on `Computational.innerTester (jucSigHybrid m) C A Z` from
`AdversaryRequestCostBounded` on `A` and `HasPolyRequestCost` on `Z`, for every
`WordSignatureScheme S` (no `A.IsPPT`, `SteadyAdversaryAdmissible`, `Z.IsPPT`, or `S.EUFCMA`;
`#10521`). -/
theorem childProtocolCap_sigProtocol_innerTester_of_cost (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort C
      (Computational.innerTester (jucSigHybrid m) C A Z) := by
  have hcap := (execCap_sigProtocol_of_cost S (Adversary.isPPT_dummyAdversary 2 sigRealNetPort)
    (adversaryRequestCostBounded_dummyAdversary 2 sigRealNetPort) C
    (Computational.innerTester (jucSigHybrid m) C A Z)
    (hasPolyRequestCost_innerTester_jucSigHybrid m sigTickPort control hAcost C hCost)).2
  dsimp only [Computational.ProtocolCap] at hcap
  simpa only [absorbAdversary_dummy] using hcap

/-- Any strict-PPT, `AdversaryRequestCostBounded` adversary `A` and strict-PPT,
`HasPolyRequestCost` environment `Z` are admitted by `jucSigPlainSource m S control` for every
`WordSignatureScheme S` (no `SteadyAdversaryAdmissible` or `S.EUFCMA`; `#10521`). -/
theorem jucSigPlainSource_tests_of_cost (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    (jucSigPlainSource m S control).Tests (jucPartyPort m) control A C Z :=
  ⟨hZ, (hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost,
    childProtocolCap_sigProtocol_innerTester_of_cost m S control hAcost C hCost⟩

/-- Every test admitted by the scheme-independent source profile `jucSigPlainExecCutSource` is
admitted by `jucSigPlainSource m S control` for every `WordSignatureScheme S` (`#10521`). -/
theorem jucSigPlainSource_tests_of_execCutSource (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : (jucSigPlainExecCutSource m control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : (jucSigPlainExecCutSource m control).Tests (jucPartyPort m) control A C Z) :
    (jucSigPlainSource m S control).Tests (jucPartyPort m) control A C Z :=
  jucSigPlainSource_tests_of_cost m S control hA.1 hA.2.requestCostBounded C hZ.1 hZ.2

private theorem repliesFitOn_of_runFits_empty {ιE α σ : Type} {E : ιE → Type}
    {M : Machine OracleSpec.empty E} {iE : WordInterface E} {b L : ℕ}
    {oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)}
    {prog : ProbOracleComp E α} {s₀ : M.State} {s : σ}
    (h : RunFits iE (fun q st => Machine.closeEval ((M.handle q).run st)) L prog s₀) :
    RepliesFitOn M WordInterface.empty iE b L oracle prog s₀ s := by
  induction h with
  | pure a s0 => exact .pure a s0 s
  | coin _ ih => exact .coin ih
  | @query q _ s0 fits _ ih =>
    have hm : ∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith WordInterface.empty b ((M.handle q).run s0)) s).support,
        x.1 ∈ (Machine.closeEval ((M.handle q).run s0)).support ∧ x.2 = s := fun x hx => by
      rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨hy, rfl⟩
    refine .query (fun x hx => fits x.1 (hm x hx).1) fun ⟨y, s'⟩ hx => ?_
    obtain ⟨hy, rfl⟩ := hm (y, s') hx
    exact ih y hy

/-- Lift any child `ReplyCap` for `corruptRouter C (sigProtocol S)` on `innerTester (jucSigHybrid m)
C A Z` to a real-side `Computational.ProtocolCap` for `jucSigPlainProtocol m S`, via
`jucSigHybrid_parentCap` and `RunFits.of_comp_reachable` (no `A.IsPPT`, `Z.IsPPT`,
`SteadyAdversaryAdmissible`, `AdversaryRequestCostBounded`, `HasPolyRequestCost`, or `S.EUFCMA`;
`#10521`). -/
theorem protocolCap_jucSigPlainProtocol_of_childCap (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hchild : Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort C
      (Computational.innerTester (jucSigHybrid m) C A Z)) :
    Computational.ProtocolCap (jucPartyPort m) (jucSigPlainProtocolNetPort m)
      (jucSigPlainProtocol m S) A C Z := by
  obtain ⟨capP, hcapP, hfitP⟩ := jucSigHybrid_parentCap m A C Z
  obtain ⟨capC, hcapC, hfitC⟩ := hchild
  refine ⟨fun e => capP ⟨e.secParam, capC ⟨e.secParam, 0, e.aux⟩, e.aux⟩, by realize_ppt,
    fun e _ oracle sO s0 hs0 => ?_⟩
  let M₁ := routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 SigInput SigNetQ)
    (NR := RoutedNetR SigOutput Unit) (jucSigHybrid m e.secParam C))
  let M₂ := corruptRouter C (sigProtocol S e.secParam C)
  have hgo : ∀ (M : Machine OracleSpec.empty _), M = M₁.comp M₂ → ∀ s ∈ M.init.eval.support,
      RepliesFitOn M WordInterface.empty
        (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)) e.replyBound
        (capP ⟨e.secParam, capC ⟨e.secParam, 0, e.aux⟩, e.aux⟩) oracle
        (absorbAdversary C A Z e.secParam e.aux) s sO := by
    rintro _ rfl s hs
    supp_cases hs [Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨a, ha, b, hb, hs'⟩
    cases hs'
    let L₂ := capC ⟨e.secParam, 0, e.aux⟩
    have h₁ := hfitP ⟨e.secParam, L₂, e.aux⟩ _
      ((WordInterface.exec sigPartyPort sigRealNetPort).encodeOracle
        fun q st => Machine.closeEval ((M₂.handle q).run st)) a b hb
    have h₂ := RunFits.of_repliesFitOn_empty
      (hfitC ⟨e.secParam, 0, e.aux⟩ PUnit (fun q => q.1.elim) () a ha)
    dsimp only [Computational.innerTester, absorbHybrid, Machine.link] at h₂
    have h₃ := h₂.of_sample_bind b hb
    rw [map_eq_bind_pure_comp] at h₃
    exact repliesFitOn_of_runFits_empty (RunFits.of_comp_reachable h₁ h₃.of_bind.1)
  exact hgo _ (corruptRouter_comp C _ _) s0 hs0

/-- Combine `Computational.AdversaryCap` on `A` with a child `ReplyCap` for `sigProtocol S` on
`innerTester (jucSigHybrid m) C A Z` into full real-side `Computational.ExecCap` for
`jucSigPlainProtocol m S` (showing every `jucSigPlainSource`-admitted test carries real-side
`ExecCap`; `#10521`). -/
theorem execCap_jucSigPlainProtocol_of_childCap (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hcapA : Computational.AdversaryCap (jucPartyPort m) (jucSigPlainNetPort m) control A C Z)
    (hchild : Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort C
      (Computational.innerTester (jucSigHybrid m) C A Z)) :
    Computational.ExecCap (jucPartyPort m) (jucSigPlainProtocolNetPort m) control
      (jucSigPlainProtocol m S) A C Z :=
  ⟨hcapA, protocolCap_jucSigPlainProtocol_of_childCap m S A C Z hchild⟩

/-- Real-side `Computational.ProtocolCap` for `jucSigPlainProtocol m S` from
`AdversaryRequestCostBounded` on `A` and `HasPolyRequestCost` on `Z`, for every
`WordSignatureScheme S` (no `A.IsPPT`, `SteadyAdversaryAdmissible`, `Z.IsPPT`, or `S.EUFCMA`;
`#10521`). -/
theorem protocolCap_jucSigPlainProtocol_of_cost (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    Computational.ProtocolCap (jucPartyPort m) (jucSigPlainProtocolNetPort m)
      (jucSigPlainProtocol m S) A C Z :=
  protocolCap_jucSigPlainProtocol_of_childCap m S A C Z
    (childProtocolCap_sigProtocol_innerTester_of_cost m S control hAcost C hCost)

/-- Full real-side `Computational.ExecCap` for `jucSigPlainProtocol m S` from `A.IsPPT`,
`AdversaryRequestCostBounded` on `A`, and `HasPolyRequestCost` on `Z`, for every
`WordSignatureScheme S` (no `SteadyAdversaryAdmissible`, `Z.IsPPT`, or `S.EUFCMA`; `#10521`). -/
theorem execCap_jucSigPlainProtocol_of_cost (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    Computational.ExecCap (jucPartyPort m) (jucSigPlainProtocolNetPort m) control
      (jucSigPlainProtocol m S) A C Z :=
  execCap_jucSigPlainProtocol_of_childCap m S control C
    ((hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost)
    (childProtocolCap_sigProtocol_innerTester_of_cost m S control hAcost C hCost)

/-! ### 4. Ideal-side `ProtocolCap` and `ExecCap` for `fsig.multiSession (Fin m)` -/

/-- General ideal-side `Computational.ProtocolCap` for `(fsig.multiSession (Fin m)).toProtocol`
against any `AdversaryRequestCostBounded` simulator `Sim` and `HasPolyRequestCost` environment `Z`
(no `Sim.IsPPT`, `SteadyAdversaryAdmissible`, or `Z.IsPPT`; `#10521`). -/
theorem protocolCap_multiSig_of_cost (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R}
    (hSimCost : AdversaryRequestCostBounded (jucIdealNetPort m) control Sim) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    Computational.ProtocolCap (jucPartyPort m) (jucBackPort m)
      (fsig.multiSession (Fin m)).toProtocol Sim C Z :=
  ((fsig_multiSession_isPPT m).toProtocol.corruptRouter
    (WordPort.computable_partyIndex (jucIOPort m))).replyCapOn_of_cost C (absorbAdversary C Sim Z)
    (hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucIdealNetPort m) control hSimCost C Z
      hCost)

/-- General ideal-side `Computational.ExecCap` for `(fsig.multiSession (Fin m)).toProtocol` against
any strict-PPT, `AdversaryRequestCostBounded` simulator `Sim` and `HasPolyRequestCost` environment
`Z` (no `SteadyAdversaryAdmissible` or `Z.IsPPT`; `#10521`). -/
theorem execCap_multiSig_of_cost (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R}
    (hSim : Sim.IsPPT (jucIdealNetPort m) control)
    (hSimCost : AdversaryRequestCostBounded (jucIdealNetPort m) control Sim) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    Computational.ExecCap (jucPartyPort m) (jucBackPort m) control
      (fsig.multiSession (Fin m)).toProtocol Sim C Z :=
  ⟨(hSim.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost,
    protocolCap_multiSig_of_cost m control hSimCost C hCost⟩

section PlainDummyIdealCap

open JucPlainInternal (keyBound computable_keyBound plainFwdR)
open Machine (liftRightProgram_bind liftRightProgram_query liftRightProgram_pure)
open RepliesFitPost (runFrom_comp_of_inv)
open SigSlots (onSigner)
open Option (map_eq_some_iff)
open Nat (le_add_left le_add_left_of_le le_of_succ_le le_of_add_right_le le_of_add_left_le zero_le)
open WordPort (sum)

private structure CopyBounded (L_msg L_pk L_sig : ℕ) (s : SigState) : Prop where
  inp : SlotsInBounded L_msg s.toSigSlots
  vk : ∀ pk, s.vk = some pk → pk.length ≤ L_pk
  sigOut : ∀ sig, s.sigOut = some sig → sig.length ≤ L_sig

private def BackBounded (L_pk L_sig : ℕ) : SigBackQ → Prop
  | .deliverKeyGen pk => pk.length ≤ L_pk
  | .deliverSign sig => sig.length ≤ L_sig
  | _ => True

private def PlainIdealInv (m B L_pk L_sig : ℕ) (e : SigState)
    (t : MultiSessionState 2 (Fin m) SigState) : Prop :=
  CopyBounded (2 * m + B) L_pk L_sig e ∧ ∀ j : Fin m, CopyBounded B L_pk L_sig (jucCopy t j)

private def JucFwdReplyOk (L_pk L_sig : ℕ) : JucRoutedR → Prop
  | .inl o | .inr (.inr (.inl o)) => (sigPartyPort.reply o).length ≤ max L_pk L_sig + 4
  | .inr (.inl ()) | .inr (.inr (.inr _)) => True

private def JucSimQueryOk {m : ℕ} (B L_pk L_sig : ℕ) : JucRoutedQ m → Prop
  | .inl (_, req) => InputPayloadBounded B req.input
  | .inr (.inl _) => True
  | .inr (.inr (.inl (_, x))) => InputPayloadBounded B x
  | .inr (.inr (.inr bq)) => BackBounded L_pk L_sig bq

private theorem copyBounded_onInput {L_msg L_pk L_sig : ℕ} {s : SigState}
    (hs : CopyBounded L_msg L_pk L_sig s) (i : Fin 2) {x : SigInput}
    (hx : InputPayloadBounded L_msg x) :
    (sigPartyPort.reply (fsigOnInput i x s).1).length ≤ max L_pk L_sig + 4 ∧
      CopyBounded L_msg L_pk L_sig (fsigOnInput i x s).2 := by
  refine ⟨?_, slotsInBounded_onInput hs.inp s.vk i hx, hs.vk, fun sig hsig => ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rcases x with _ | _ | msg | _ | ⟨_, _, _⟩ | _ <;>
        simp only [fsigOnInput, SigSlots.onInput, Fin.isValue, ↓reduceIte, SigSlots.onSigner]
      all_goals try exact by simp [uc_sig_simps]
      · cases h : s.vk with
        | none => simp [uc_sig_simps]
        | some pk =>
          have := hs.vk pk h
          simp only [Option.map_some, uc_sig_simps]
          omega
      · cases h : s.sigOut with
        | none => simp [uc_sig_simps]
        | some sig =>
          have := hs.sigOut sig h
          simp only [Option.map_some, uc_sig_simps]
          omega
    · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
        simp only [fsigOnInput, SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte,
          SigSlots.onVerifier]
      all_goals try exact by simp [uc_sig_simps]
      cases s.verifyOut <;> simp [uc_sig_simps]
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    all_goals
      rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
        simp only [fsigOnInput, SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte,
          SigSlots.onSigner, SigSlots.onVerifier] at hsig
      all_goals try split_ifs at hsig
      all_goals exact hs.sigOut sig hsig

private theorem copyBounded_onBackdoor {L_msg L_pk L_sig : ℕ} {s : SigState}
    (hs : CopyBounded L_msg L_pk L_sig s) {bq : SigBackQ} (hb : BackBounded L_pk L_sig bq) :
    (sigBackPort.reply (fsigOnBackdoor bq s).1).length ≤ L_msg + 4 ∧
      CopyBounded L_msg L_pk L_sig (fsigOnBackdoor bq s).2 := by
  have hack : (sigBackPort.reply .ack).length = 3 := rfl
  rcases bq with _ | pk | _ | sig | _ | ok <;> simp only [fsigOnBackdoor]
  · refine ⟨?_, hs⟩
    have h2 : (sigBackPort.reply (.keyGenPending s.keyGenPending)).length ≤ 2 := by
      cases s.keyGenPending <;> decide
    omega
  · split_ifs
    · exact ⟨by omega, hs.inp, fun _ h => Option.some.inj h ▸ hb, hs.sigOut⟩
    · exact ⟨by omega, hs⟩
  · refine ⟨?_, hs⟩
    cases h : s.pendingSign with
    | none =>
      have h3 : (sigBackPort.reply (.signPending none)).length ≤ 3 := by decide
      omega
    | some msg =>
      have := hs.inp.1 msg h
      have : (sigBackPort.reply (.signPending (some msg))).length = msg.length + 3 := rfl
      omega
  · cases s.pendingSign with
    | none => exact ⟨by omega, hs⟩
    | some msg =>
      dsimp only
      split_ifs
      · exact ⟨by omega, ⟨(fun _ h => nomatch h), hs.inp.2⟩, hs.vk,
          fun _ h => Option.some.inj h ▸ hb⟩
      · exact ⟨by omega, hs⟩
  · refine ⟨?_, hs⟩
    cases h : s.pendingVerify with
    | none =>
      have h4 : (sigBackPort.reply (.verifyPending none)).length ≤ 4 := by decide
      omega
    | some trip =>
      rcases trip with ⟨pk, msg, sig⟩
      have := hs.inp.2 pk msg sig h
      have : (sigBackPort.reply (.verifyPending (some (pk, msg, sig)))).length =
          (encSigVerifyTriple (pk, msg, sig)).length + 4 := rfl
      omega
  · cases s.pendingVerify with
    | none => exact ⟨by omega, hs⟩
    | some _ => exact ⟨by omega, ⟨hs.inp.1, fun _ _ _ h => nomatch h⟩, hs.vk, hs.sigOut⟩

private theorem jucMultiInput_bounded {m B L_pk L_sig : ℕ}
    {t : MultiSessionState 2 (Fin m) SigState}
    (ht : ∀ j', CopyBounded B L_pk L_sig (jucCopy t j')) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) (hx : InputPayloadBounded B req.input) :
    (sigPartyPort.reply (jucMultiInput i req t).1).length ≤ max L_pk L_sig + 4 ∧
      ∀ j', CopyBounded B L_pk L_sig (jucCopy (jucMultiInput i req t).2 j') := by
  obtain ⟨hl, hc⟩ := copyBounded_onInput (ht req.ssid) i hx
  exact ⟨hl, fun j' => by
    dsimp only [jucMultiInput]
    rw [jucCopy_update]
    by_cases h : j' = req.ssid <;> simp [h, hc, ht j']⟩

private theorem rfp_multiStep {m κ b B L_pk L_sig : ℕ} [NeZero m] {C : Finset (Fin 2)}
    {t : MultiSessionState 2 (Fin m) SigState}
    (ht : ∀ j', CopyBounded B L_pk L_sig (jucCopy t j'))
    (jq : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucIdealQ m)
    (hjq : match jq with
      | .inl (_, req) | .inr (.inl (_, req)) => InputPayloadBounded B req.input
      | .inr (.inr ⟨_, bq⟩) => BackBounded L_pk L_sig bq) :
    RepliesFitPost (corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (jucPartyPort m) (jucIdealNetPort m)) b
      (max L_pk (max L_sig B) + 8) (ProbOracleComp.query jq) t
      fun r t' =>
        (match jq, r with
          | .inl _, r => (sigPartyPort.reply r).length ≤ max L_pk L_sig + 4
          | .inr nq, r => r = (jucMultiNet C nq t).1) ∧
        ∀ j', CopyBounded B L_pk L_sig (jucCopy t' j') := by
  refine .query fun y hy => ?_
  have hnone : (sigPartyPort.reply none).length = 0 := rfl
  rcases jq with ⟨i, req⟩ | ⟨i, req⟩ | ⟨j, bq⟩
  · by_cases hi : i ∈ C
    · have hr : ((corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C)).handle
          (.inl (i, req))).run t = pure (none, t) := by
        simp only [corruptRouter, hi, ↓reduceIte]
        rfl
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (hr ▸ hy)
      exact ⟨Nat.zero_le _, Nat.zero_le _, ht⟩
    · have hr : ((corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C)).handle
          (.inl (i, req))).run t = pure (jucMultiInput i req t) := by
        simp only [corruptRouter, hi, ↓reduceIte]
        change ProbOracleComp.sample (((fsig.multiSession (Fin m)).onInput i req).run t) = _
        rw [multi_onInput_run]
        rfl
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (hr ▸ hy)
      obtain ⟨hl, ht'⟩ := jucMultiInput_bounded ht i req hjq
      exact ⟨hl.trans (by omega), hl, ht'⟩
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (multi_router_net m κ C _ t ▸ hy)
    by_cases hi : i ∈ C
    · obtain ⟨hl, ht'⟩ := jucMultiInput_bounded ht i req hjq
      refine ⟨?_, rfl, ?_⟩
      · rw [jucMultiNet_inl]
        simp only [hi, ↓reduceIte]
        change (sigPartyPort.reply _).length + 1 ≤ _
        omega
      · rw [jucMultiNet_inl]
        simpa only [hi, ↓reduceIte] using ht'
    · refine ⟨?_, rfl, ?_⟩
      · rw [jucMultiNet_inl]
        simp only [hi, ↓reduceIte]
        change (sigPartyPort.reply none).length + 1 ≤ _
        omega
      · rw [jucMultiNet_inl]
        simpa only [hi, ↓reduceIte] using ht
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (multi_router_net m κ C _ t ▸ hy)
    obtain ⟨hl, hc⟩ := copyBounded_onBackdoor (ht j) hjq
    refine ⟨?_, rfl, fun j' => ?_⟩
    · change (sigBackPort.reply (fsigOnBackdoor bq (jucCopy t j)).1).length + 1 ≤ _
      omega
    · change CopyBounded B L_pk L_sig (jucCopy { t with
        sessions := Function.update t.sessions j (some (fsigOnBackdoor bq (jucCopy t j)).2) } j')
      rw [jucCopy_update]
      by_cases h : j' = j <;> simp [h, hc, ht j']

attribute [local uc_norm] jucSigSim_handle_pollSign jucSigSim_handle_pollVerify

private theorem rfp_jucSigSim_step {m κ b B L_pk L_sig : ℕ} [NeZero m] {C : Finset (Fin 2)}
    (fq : JucRoutedQ m) {e : SigState} {t : MultiSessionState 2 (Fin m) SigState}
    (hinv : PlainIdealInv m B L_pk L_sig e t) (hfq : JucSimQueryOk B L_pk L_sig fq) :
    RepliesFitPost (corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (jucPartyPort m) (jucIdealNetPort m)) b
      (max L_pk (max L_sig B) + 8)
      (Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput)
        (((jucSigSim m κ C).handle fq).run e)) t
      fun y t' => JucFwdReplyOk L_pk L_sig y.1 ∧ PlainIdealInv m B L_pk L_sig y.2 t' := by
  have hcall {i x} (hx : InputPayloadBounded (2 * m + B) x) :
      CopyBounded (2 * m + B) L_pk L_sig (sigRoutedCall C i x e).2 :=
    if h : i ∈ C then by simpa [sigRoutedCall, h] using hinv.1
    else by simpa [sigRoutedCall, h] using (copyBounded_onInput hinv.1 i hx).2
  have hn {t0} ht0 jq hjq := rfp_multiStep (m := m) (κ := κ) (b := b) (B := B) (L_pk := L_pk)
    (L_sig := L_sig) (C := C) (t := t0) ht0 (.inr jq) hjq
  rcases fq with ⟨i, req⟩ | (j | ⟨i, j⟩) | (⟨i, x⟩ | bq) <;>
    uc_norm [jucSigSim, StateT.run, queryNet]
  · exact (hn hinv.2 (.inl (i, req)) hfq).bind fun _ _ hr => .pure ⟨by
      rw [hr.1, jucMultiNet_inl]
      split_ifs <;> first | exact (jucMultiInput_bounded hinv.2 i req hfq).1 | exact zero_le _,
      hinv.1, hr.2⟩
  · exact (hn hinv.2 (.inr ⟨j, .pollKeyGen⟩) trivial).bind fun _ _ h1 => by
      split_ifs <;> uc_norm <;> try exact .pure ⟨trivial, hinv.1, h1.2⟩
      have he1 := hcall (i := 0) (x := .keyGen) trivial
      rcases hk : sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 with
        _ | pk <;> uc_norm <;> try exact .pure ⟨trivial, he1, h1.2⟩
      refine (hn h1.2 (.inr ⟨j, .deliverKeyGen pk⟩) (he1.vk pk ?_)).bind fun _ _ h2 =>
        .pure ⟨trivial, he1, h2.2⟩
      exact if h : (0 : Fin 2) ∈ C then by simp [sigRoutedCall, h, sigKeyOf] at hk
        else by simpa only [sigRoutedCall, h, ↓reduceIte, fsigOnInput_zero, onSigner,
          sigKeyOf_map_key] using hk
  · split_ifs <;> uc_norm <;> try exact .pure ⟨trivial, hinv⟩
    refine (hn hinv.2 (.inr ⟨j, sigBackPoll i⟩) (by fin_cases i <;> trivial)).bind fun r _ hr =>
      liftRightProgram_pure _ _ ▸ .pure ⟨trivial, ?_, hr.2⟩
    rcases hjr : jucReported r with _ | _ <;> try exact hinv.1
    refine hcall (inputPayloadBounded_tagInput j ?_)
    fin_cases i <;> rcases map_eq_some_iff.mp (hr.1 ▸ hjr) with ⟨_, hm, he⟩ <;>
      first | exact he ▸ (hinv.2 j).inp.1 _ hm | exact he ▸ (hinv.2 j).inp.2 _ _ _ hm
  · uc_norm [jucForward, sigRoutedNet_inl]
    have hc := copyBounded_onInput hinv.1 i (show InputPayloadBounded (2 * m + B) x by
      rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;> first | trivial | exact le_add_left_of_le hfq)
    split_ifs <;> first | exact .pure ⟨hc.1, hc.2, hinv.2⟩ | exact .pure ⟨zero_le _, hinv⟩
  · have he' := (copyBounded_onBackdoor hinv.1 hfq).2
    rw [sigRoutedNet_inr]
    rcases hf : jucForward (m := m) C e (.inr bq) with _ | d <;> uc_norm <;>
      try exact .pure ⟨trivial, he', hinv.2⟩
    refine (hn hinv.2 (.inr d) ?_).bind fun _ _ ht' => .pure ⟨trivial, he', ht'.2⟩
    rcases bq with _ | _ | _ | _ | _ | _ <;> simp only [jucForward, reduceCtorEq] at hf <;>
      split_ifs at hf
    · rcases hp : e.pendingSign with _ | _ <;> simp only [hp, Option.ite_none_right_eq_some,
        map_eq_some_iff, reduceCtorEq] at hf
      exact hf.2.choose_spec.2 ▸ hfq
    · rcases hp : e.pendingVerify with _ | _ <;> simp only [hp, map_eq_some_iff, reduceCtorEq] at hf
      exact hf.choose_spec.2 ▸ trivial

private theorem rfp_plainDummySim_step (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ b B L_sig : ℕ) (C : Finset (Fin 2))
    (hsign : ∀ sk msg sig, sk.length ≤ keyBound S κ → msg.length ≤ 2 * m + B →
      sig ∈ (S.sign sk msg).eval.support → sig.length ≤ L_sig)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (st : JucPlainSimState) (t : MultiSessionState 2 (Fin m) SigState)
    (hq : ((WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).request q).length ≤ B)
    (hinv : PlainIdealInv m B (keyBound S κ) L_sig st.sigState t) :
    RepliesFitPost (corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C))
      WordInterface.empty (WordInterface.exec (jucPartyPort m) (jucIdealNetPort m)) b
      (max (keyBound S κ) (max L_sig B) + 8)
      (((liftAdversary (jucSigPlainDummySim m S κ C)).handle q).run st) t
      fun y t' => ((WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).reply q
          y.1).length ≤ max (keyBound S κ) (max L_sig B) + 8 ∧
        PlainIdealInv m B (keyBound S κ) L_sig y.2.sigState t' := by
  let L := max (keyBound S κ) (max L_sig B) + 8
  have ht : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length ≤ L := Nat.le_add_left 3 _
  have hfwdR r (hy : JucFwdReplyOk (keyBound S κ) L_sig r) :
      ((jucSigPlainNetPort m).reply (plainFwdR r)).length ≤ L := by
    rcases r with _ | _ | _ | _ <;> try exact le_add_left 2 _
    all_goals enc_len [plainFwdR, JucFwdReplyOk, L, juc_simps, sigRealNetPort, sigTickPort,
      sum] at hy ⊢
  have hstep {e' t'} (he : PlainIdealInv m B (keyBound S κ) L_sig e' t') fq hfq :=
    rfp_jucSigSim_step (m := m) (κ := κ) (b := b) (C := C) fq he hfq
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | jn | (⟨i, x⟩ | (_ | _ | _))
  · exact ((rfp_multiStep hinv.2 (.inl (i, req)) (inputPayloadBounded_of_io
      ((length_sigIOPort_le_jucParty (i, req)).trans hq))).mono fun _ _ hr =>
      ⟨hr.1.trans (by omega), hinv.1, hr.2⟩).map (f := fun r => (r, st))
  all_goals dsimp only [liftAdversary, Machine.liftRight, jucSigPlainDummySim]
  all_goals try uc_norm [subReply, signRequest, verifyRequest]
  all_goals dsimp only [StateT.run]
  all_goals try uc_norm
  all_goals try exact ((hstep hinv _ (by first | exact trivial |
    exact inputPayloadBounded_of_io ((length_sigIOPort_query_le_party _).trans
      (le_of_add_right_le (show _ + 3 ≤ B from hq))) |
    exact inputPayloadBounded_of_io ((length_sigIOPort_le_jucParty _).trans (le_of_succ_le hq))))
    |>.bind fun r _ h1 => .pure ⟨hfwdR r.1 h1.1, h1.2⟩)
  · exact (hstep hinv (.inr (.inr (.inr (.deliverKeyGen (clampWord (keyBound S κ) st.pk)))))
      (length_clampWord_le _ st.pk)).bind fun _ _ h0 => .pure ⟨ht, h0.2⟩
  · rcases hp : st.sigState.pendingSign with _ | msg <;> dsimp only <;> try exact .pure ⟨ht, hinv⟩
    split_ifs <;> uc_norm <;> try exact .pure ⟨ht, hinv⟩
    exact .sample_bind fun sig hsig => (hstep hinv (.inr (.inr (.inr (.deliverSign sig))))
      (hsign _ msg sig (length_clampWord_le _ st.sk) (hinv.1.inp.1 msg hp) hsig)).bind
      fun _ _ h1 => .pure ⟨ht, h1.2⟩
  · rcases st.sigState.pendingVerify with _ | tr <;> uc_norm <;> try exact .pure ⟨ht, hinv⟩
    exact (hstep hinv (.inr (.inr (.inr (.deliverVerify (S.verify tr.1 tr.2.1 tr.2.2)))))
      trivial).bind fun _ _ h1 => .pure ⟨ht, h1.2⟩

/-- Ideal-side `Computational.ProtocolCap` for `(fsig.multiSession (Fin m)).toProtocol` paired with
`jucSigPlainDummySim m S` under `HasPolyRequestCost` on `Z`, for every `WordSignatureScheme S` (no
`Z.IsPPT` or `S.EUFCMA`; `#10521`). -/
theorem protocolCap_multiSig_jucSigPlainDummySim_of_cost (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR)
    (hCost : HasPolyRequestCost (jucPartyPort m) (jucSigPlainNetPort m) Z) :
    Computational.ProtocolCap (jucPartyPort m) (jucBackPort m)
      (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S) C Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  obtain ⟨cs, ds, hcs⟩ := S.sign_ppt.length_le
  have hkb := computable_keyBound S
  let sb (e : EnvParam) := cs * (2 * keyBound S e.secParam + 2 * m + B (e.secParam, e.aux) + 2) ^ ds
  let cap (e : EnvParam) := max (keyBound S e.secParam) (max (sb e) (B (e.secParam, e.aux))) + 8
  refine ⟨cap, by realize_ppt [cap, sb], fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs0
  let Bz := B (e.secParam, e.aux)
  have hempty n : CopyBounded n (keyBound S e.secParam) (sb e)
      { signerCorrupt := decide ((0 : Fin 2) ∈ C) } := ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  uc_norm [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, jucSigPlainDummySim]
  refine RepliesFitOn.bind_sample_iff.mpr fun keys _ => ((runFrom_comp_of_inv
    (W := liftAdversary (jucSigPlainDummySim m S e.secParam C))
    (P := corruptRouter C ((fsig.multiSession (Fin m)).toProtocol e.secParam C)) (b := e.replyBound)
    (fun k st t => k ≤ Bz ∧ PlainIdealInv m Bz (keyBound S e.secParam) (sb e) st.sigState t)
    (fun _ q st t ⟨hk, hi⟩ => (rfp_plainDummySim_step m S e.secParam e.replyBound _ _ C
      (fun sk msg sig hsk hmsg hsig => (hcs (sk, msg) sig hsig).trans (Nat.mul_le_mul_left cs
        (Nat.pow_le_pow_left (by enc_len [encBits_apply] at hsk hmsg ⊢) ds))) q st t
      (le_of_succ_le (le_of_add_left_le hk)) hi).mono fun _ _ hy => ⟨hy.1, by omega, hy.2⟩)
    (hZ e.secParam e.aux) ⟨{ signerCorrupt := decide ((0 : Fin 2) ∈ C) }, keys.1, keys.2, 0⟩
    ⟨e.secParam, C, fun _ => none⟩ ⟨le_rfl, hempty _, fun _ => hempty _⟩).1.map
    (post := fun _ _ => True)).1 _ oracle sO

end PlainDummyIdealCap

/-- Full ideal-side `Computational.ExecCap` for `(fsig.multiSession (Fin m)).toProtocol` paired
with `jucSigPlainDummySim m S` under `HasPolyRequestCost` on `Z`, for every
`WordSignatureScheme S` (no `Z.IsPPT` or `S.EUFCMA`; `#10521`). -/
theorem execCap_multiSig_jucSigPlainDummySim_of_cost (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR)
    (hCost : HasPolyRequestCost (jucPartyPort m) (jucSigPlainNetPort m) Z) :
    Computational.ExecCap (jucPartyPort m) (jucBackPort m) (jucSigPlainNetPort m)
      (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S) C Z :=
  ⟨((JucPlainInternal.isPPT_jucSigPlainDummySim m S).liftAdversary
      (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost,
    protocolCap_multiSig_jucSigPlainDummySim_of_cost m S C Z hCost⟩

/-- Ideal-side `Computational.ProtocolCap` for `(fsig.multiSession (Fin m)).toProtocol` paired with
`compSim (jucSigPlainDummySim m S) A` from `AdversaryRequestCostBounded` on `A` and
`HasPolyRequestCost` on `Z`, for every `WordSignatureScheme S` (no `A.IsPPT`,
`SteadyAdversaryAdmissible`, `Z.IsPPT`, or `S.EUFCMA`; `#10521`). -/
theorem protocolCap_multiSig_compSim_plainDummySim_of_cost (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    Computational.ProtocolCap (jucPartyPort m) (jucBackPort m)
      (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A) C Z := by
  change Computational.ReplyCap _ _ _ _ _
    (absorbAdversary C (compSim (jucSigPlainDummySim m S) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_multiSig_jucSigPlainDummySim_of_cost m S C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucSigPlainNetPort m) control hAcost C Z
      hCost)

/-- Full ideal-side `Computational.ExecCap` for `(fsig.multiSession (Fin m)).toProtocol` paired
with `compSim (jucSigPlainDummySim m S) A` from `A.IsPPT`, `AdversaryRequestCostBounded` on `A`,
and `HasPolyRequestCost` on `Z`, for every `WordSignatureScheme S` (reusing
`Computational.adversaryCap_compSim_of_cost`; no `SteadyAdversaryAdmissible`, `Z.IsPPT`, or
`S.EUFCMA`; `#10521`). -/
theorem execCap_multiSig_compSim_plainDummySim_of_cost (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    Computational.ExecCap (jucPartyPort m) (jucBackPort m) control
      (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigPlainDummySim m S) A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost (jucPartyPort m) (jucSigPlainNetPort m)
      (jucIdealNetPort m) control (JucPlainInternal.isPPT_jucSigPlainDummySim m S) hA hAcost C Z
      hCost,
    protocolCap_multiSig_compSim_plainDummySim_of_cost m S control hAcost C hCost⟩

/-! ### 5. `Profile.execCut` witnesses, `EmulatesOn`, and concrete corrupt-signer wrappers -/

/-- Library construction advancing `#10521` (not `Computational.BoundedEmulation` or ITM UC
[CanettiRabin2003] / [Canetti2004] / [Canetti2020]; fixed-`m` two-party static-corruption
pull-based word-port model with `0 ∈ C` sealed-key boundary `#8377`, `dummyAdversary` only, and
`HasPolyRequestCost` environment bound): under `S.EUFCMA`, `jucSigPlainDummySim m S` simulates
`dummyAdversary` against `jucSigPlainProtocol m S` and carries full ideal-side `ExecCap` into
`jucSigExecCutTarget`. -/
theorem jucSigPlain_execCut_dummy_witness (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (hS : S.EUFCMA) :
    Computational.Witness (jucPartyPort m) (jucSigPlainNetPort m)
      (jucSigPlainExecCutSource m (jucSigPlainNetPort m))
      (jucSigExecCutTarget m (jucSigPlainNetPort m))
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 (JucPlainRoutedQ m) JucPlainRoutedR) (jucSigPlainDummySim m S) :=
  (jucSigPlain_dummy_witness m S hS).mono id
    (fun C _ hZ => jucSigPlainSource_tests_of_execCutSource m S (jucSigPlainNetPort m)
      (jucSigPlainExecCutSource_eligible_dummy m) C hZ)
    (fun C Z hZ _ => ⟨hZ.1, execCap_multiSig_jucSigPlainDummySim_of_cost m S C Z hZ.2⟩)

/-- Library construction advancing `#10521` (not `Computational.BoundedEmulation` or ITM UC
[CanettiRabin2003] / [Canetti2004] / [Canetti2020]; fixed-`m` two-party static-corruption
pull-based word-port model with `0 ∈ C` sealed-key boundary `#8377`, `SteadyAdversaryAdmissible`
`#5293`, and `HasPolyRequestCost` environment bound): under `S.EUFCMA`, for any eligible adversary
`A`, the explicit simulator `compSim (jucSigPlainDummySim m S) A` witnesses emulation of
`(fsig.multiSession (Fin m)).toProtocol` by `jucSigPlainProtocol m S` into
`jucSigExecCutTarget m control`. -/
theorem jucSigPlain_execCut_admissible_witness (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (hS : S.EUFCMA) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : (jucSigPlainExecCutSource m control).Eligible control A) :
    Computational.Witness (jucPartyPort m) control
      (jucSigPlainExecCutSource m control) (jucSigExecCutTarget m control)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      A (compSim (jucSigPlainDummySim m S) A) where
  eligible := ⟨JucPlainInternal.isPPT_compSim_plainDummySim m S hA.2, trivial⟩
  carry C _ hZ :=
    ⟨hZ.1, execCap_multiSig_compSim_plainDummySim_of_cost m S control hA.1
      hA.2.requestCostBounded C hZ.2⟩
  close C Z hZ := by
    have hcapA := (hA.1.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hZ.2
    have hAZ := hZ.1.absorbAdversary_of_reachable hA.1 C hcapA
    have hAZcost := hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucSigPlainNetPort m)
      control hA.2.requestCostBounded C Z hZ.2
    have hd := (jucSigPlain_execCut_dummy_witness m S hS).close C (absorbAdversary C A Z)
      ⟨hAZ, hAZcost⟩
    refine Game.Indistinguishable.trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_eq_exec_dummy])
      (Game.Indistinguishable.trans hd
        (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim]))

/-- Library construction advancing `#10521` (not `Computational.BoundedEmulation` or ITM UC
[CanettiRabin2003] / [Canetti2004] / [Canetti2020]; fixed-`m` two-party static-corruption
pull-based word-port model with `0 ∈ C` sealed-key boundary `#8377`, `SteadyAdversaryAdmissible`
`#5293`, and `HasPolyRequestCost` environment bound): under `S.EUFCMA`, `jucSigPlainProtocol m S`
emulates `(fsig.multiSession (Fin m)).toProtocol` from the scheme-independent profile
`jucSigPlainExecCutSource m control` into the `Profile.execCut`-hardened target
`jucSigExecCutTarget m control`. -/
theorem jucSigPlain_emulatesOn_execCut_admissible (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (hS : S.EUFCMA) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigPlainExecCutSource m control) (jucSigExecCutTarget m control)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol :=
  fun _ hA => ⟨_, jucSigPlain_execCut_admissible_witness m S hS control hA⟩

/-- Zero-error `PPTEnvBudget`-indexed `ConcreteWitness` for `jucSigPlainProtocol m S` into
`jucSigExecCutTarget m control` when signer `0` is statically corrupted (sealed-key `sigResource S`
boundary; no `S.EUFCMA`; `#10521`). -/
theorem jucSigPlain_corrupt_execCut_concreteWitness_ppt (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (hA : ((jucSigPlainExecCutSource m control).andTester fun _ C _ => (0 : Fin 2) ∈ C).Eligible
      control A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        ((jucSigPlainExecCutSource m control).andTester fun _ C _ => (0 : Fin 2) ∈ C) minCap₁)
      (Computational.ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigExecCutTarget m control) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      A (compSim (jucSigPlainDummySim m S) A) (fun _ b => b) (fun _ _ => 0) := by
  refine ⟨⟨JucPlainInternal.isPPT_compSim_plainDummySim m S hA.2, trivial⟩,
    fun κ _ C _ _ h => ⟨execCap_multiSig_compSim_plainDummySim_of_cost m S control hA.1
      hA.2.requestCostBounded C h.1.1, (hmin κ).trans h.2.1, h.2.2⟩,
    fun κ _ C Z draw h => ?_⟩
  have heq : Computational.sampled (exec (jucSigPlainProtocol m S) A C Z) draw κ =
      Computational.sampled (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z) draw κ :=
    congrArg (PMF.bind _) (funext fun z => eval_exec_jucSigPlain_of_mem m S A h.1.2 Z κ z)
  rw [heq, Game.advantage_self]

/-- Zero-error `PPTEnvBudget`-indexed `ConcreteEmulates` for `jucSigPlainProtocol m S` into
`jucSigExecCutTarget m control` when signer `0` is statically corrupted (sealed-key `sigResource S`
boundary; no `S.EUFCMA`; `#10521`). -/
theorem jucSigPlain_corrupt_execCut_concreteEmulates_ppt (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        ((jucSigPlainExecCutSource m control).andTester fun _ C _ => (0 : Fin 2) ∈ C) minCap₁)
      (Computational.ConcreteProfile.ofPPTBudget (jucPartyPort m) control
        (jucSigExecCutTarget m control) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨_, jucSigPlain_corrupt_execCut_concreteWitness_ppt m S control minCap₁ minCap₂
    hmin A hA⟩

/-- Zero-error `RuntimeBudget`-indexed `ConcreteEmulates` for `jucSigPlainProtocol m S` into
`jucSigExecCutTarget m control` when signer `0` is statically corrupted (obtained via
`ConcreteEmulates.of_pptBudget_runtime`; not adversary-budgeted `ConcreteProfile.ofFullRuntime`;
sealed-key `sigResource S` boundary; no `S.EUFCMA`; `#10521`). -/
theorem jucSigPlain_corrupt_execCut_concreteEmulates_runtime (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (jucPartyPort m) control
        ((jucSigPlainExecCutSource m control).andTester fun _ C _ => (0 : Fin 2) ∈ C) minCap₁)
      (Computational.ConcreteProfile.ofRuntime (jucPartyPort m) control
        (jucSigExecCutTarget m control) minCap₂)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (fun _ b => b) (fun _ _ => 0) := by
  obtain ⟨_, _, _, _, h⟩ := (jucSigPlain_corrupt_execCut_concreteEmulates_ppt m S control
    minCap₁ minCap₂ hmin).of_pptBudget_runtime hmin
  exact h

/-! ### 6. Closed uniform strict-PPT output laws (without `SteadyAdversaryAdmissible`) -/

/-- Closed uniform strict-PPT output law for untruncated ideal execution of
`(fsig.multiSession (Fin m)).toProtocol` with any strict-PPT, `AdversaryRequestCostBounded`
simulator `Sim` and strict-PPT, `HasPolyRequestCost` environment `Z` (no `SteadyAdversaryAdmissible`
or signature scheme; `#10521`). -/
theorem isPPT_ideal_exec_multiSig_of_cost (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R}
    (hSim : Sim.IsPPT (jucIdealNetPort m) control)
    (hSimCost : AdversaryRequestCostBounded (jucIdealNetPort m) control Sim) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin m)).toProtocol Sim C Z κ z) :=
  have hcap := execCap_multiSig_of_cost m control hSim hSimCost C hCost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (jucIOPort m))
    (fsig_multiSession_isPPT m).toProtocol hSim hZ C hcap.1 hcap.2

/-- Closed uniform strict-PPT output law for untruncated ideal execution of
`(fsig.multiSession (Fin m)).toProtocol` with `jucSigPlainDummySim m S`, for every strict-PPT,
`HasPolyRequestCost` environment `Z` and every `WordSignatureScheme S` (no `S.EUFCMA`; `#10521`). -/
theorem isPPT_ideal_exec_jucSigPlain_dummy (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR}
    (hZ : Z.IsPPT (jucPartyPort m) (jucSigPlainNetPort m))
    (hCost : HasPolyRequestCost (jucPartyPort m) (jucSigPlainNetPort m) Z) :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin m)).toProtocol
      (jucSigPlainDummySim m S) C Z κ z) :=
  have hcap := execCap_multiSig_jucSigPlainDummySim_of_cost m S C Z hCost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (jucIOPort m))
    (fsig_multiSession_isPPT m).toProtocol (JucPlainInternal.isPPT_jucSigPlainDummySim m S)
    hZ C hcap.1 hcap.2

/-- Closed uniform strict-PPT output law for untruncated ideal execution of
`(fsig.multiSession (Fin m)).toProtocol` with `compSim (jucSigPlainDummySim m S) A`, from
`A.IsPPT`, `Z.IsPPT`, `Computational.AdversaryCap`, and `HasPolyRequestCost` on
`absorbAdversary C A Z` — requiring neither `SteadyAdversaryAdmissible`, nor
`AdversaryRequestCostBounded`, nor `S.EUFCMA` (`#10521`). Proved via `exec_compSim`,
`Environment.IsPPT.absorbAdversary_of_reachable`, and `isPPT_exec_of_reachable`. -/
theorem isPPT_ideal_exec_jucSigPlain_compSim (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hcapA : Computational.AdversaryCap (jucPartyPort m) (jucSigPlainNetPort m) control A C Z)
    (hAZcost : HasPolyRequestCost (jucPartyPort m) (jucSigPlainNetPort m)
      (absorbAdversary C A Z)) :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin m)).toProtocol
      (compSim (jucSigPlainDummySim m S) A) C Z κ z) :=
  (isPPT_ideal_exec_jucSigPlain_dummy m S C (hZ.absorbAdversary_of_reachable hA C hcapA)
    hAZcost).congr fun κ z => by rw [exec_compSim]

/-- Cost-based closed uniform strict-PPT output law for untruncated ideal execution of
`(fsig.multiSession (Fin m)).toProtocol` with `compSim (jucSigPlainDummySim m S) A`, from
`A.IsPPT`, `AdversaryRequestCostBounded`, `Z.IsPPT`, and `HasPolyRequestCost` (no
`SteadyAdversaryAdmissible` or `S.EUFCMA`; `#10521`). -/
theorem isPPT_ideal_exec_jucSigPlain_of_cost (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin m)).toProtocol
      (compSim (jucSigPlainDummySim m S) A) C Z κ z) :=
  isPPT_ideal_exec_jucSigPlain_compSim m S control hA C hZ
    ((hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost)
    (hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucSigPlainNetPort m) control hAcost C Z
      hCost)

/-- Closed uniform strict-PPT output law for untruncated real execution of `jucSigPlainProtocol m S`
with `dummyAdversary`, for every strict-PPT, `HasPolyRequestCost` environment `Z` and every
`WordSignatureScheme S` (via `exec_compose_dummy` and `isPPT_real_exec_sig_execCut`; no `S.EUFCMA`;
`#10521`). -/
theorem isPPT_real_exec_jucSigPlain_dummy (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR}
    (hZ : Z.IsPPT (jucPartyPort m) (jucSigPlainNetPort m))
    (hCost : HasPolyRequestCost (jucPartyPort m) (jucSigPlainNetPort m) Z) :
    IsPPT encBool (fun κ z => exec (jucSigPlainProtocol m S)
      (dummyAdversary 2 (JucPlainRoutedQ m) JucPlainRoutedR) C Z κ z) := by
  have hD := jucSigPlainExecCutSource_eligible_dummy m
  have hinner := Computational.innerTester_ppt_of_cuts (jucSigHybrid_isPPT m)
    (WordPort.computable_partyIndex (jucIOPort m)) hD.1 hZ
    ((hD.1.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost)
    (jucSigHybrid_parentCap m _ C Z)
  have hinnerCost := hasPolyRequestCost_innerTester_jucSigHybrid m sigTickPort
    (jucSigPlainNetPort m) hD.2.requestCostBounded C hCost
  refine (isPPT_real_exec_sig_execCut S sigRealNetPort sigExecCutSource_eligible_dummy C
    ⟨hinner, hinnerCost⟩).congr fun κ z => ?_
  rw [jucSigPlainProtocol, exec_compose_dummy, Computational.innerTester, absorbAdversary_dummy]

/-- Closed uniform strict-PPT output law for untruncated real execution of `jucSigPlainProtocol m S`
with any strict-PPT, `AdversaryRequestCostBounded` adversary `A` and strict-PPT,
`HasPolyRequestCost` environment `Z` (no `SteadyAdversaryAdmissible` or `S.EUFCMA`; `#10521`). -/
theorem isPPT_real_exec_jucSigPlain_of_cost (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucSigPlainNetPort m) control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : HasPolyRequestCost (jucPartyPort m) control Z) :
    IsPPT encBool (fun κ z => exec (jucSigPlainProtocol m S) A C Z κ z) :=
  (isPPT_real_exec_jucSigPlain_dummy m S C
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost))
    (hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucSigPlainNetPort m) control hAcost C Z
      hCost)).congr fun κ z => by rw [← exec_eq_exec_dummy]

end Cslib.Crypto.Protocols.UC
