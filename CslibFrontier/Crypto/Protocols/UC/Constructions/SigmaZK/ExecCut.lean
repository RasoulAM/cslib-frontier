/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Realize
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Repetition
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# `Computational.Profile.execCut` Target Hardening for UC Sigma Zero-Knowledge

Execution-capped hardening (`#10521`) for the commit-challenge-first UC Sigma zero-knowledge
construction of `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Realize.lean` and its
parallel-repetition lift in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Repetition.lean` in `cslib-frontier`'s
static-corruption, two-party, single-session, pull-based local-port word model.

## Model boundary and scope caveats

Every headline theorem in this module is a library construction in `cslib-frontier`'s pull-based
local-port word model, **not** `Computational.BoundedEmulation` and **not** the interactive Turing
machine UC theorem of [CanettiFischlin2001] / [Canetti2020]:

* **Adversary restrictions (`SigmaZKAdversaryAdmissible` vs. `SigmaZKSendsBounded` vs.
  `AdversaryRequestCostBounded`).** `sigmaZKExecCutSource` retains `sigmaZKSourceProfile`'s
  `SigmaZKAdversaryAdmissible` predicate (steady additive state growth plus a uniform
  polynomial-time cap on `SigmaZKNetQ.deliverCommit` and `ValComInput.commit` payloads; satisfied
  unconditionally by `dummyAdversary` via `sigmaZKSourceProfile_eligible_dummy`, which applies
  definitionally to `sigmaZKExecCutSource`). `SigmaZKAdversaryAdmissible` is implied by
  `SteadyAdversaryAdmissible`, and is strictly weaker over unbounded response carriers `Z` (a
  stateless relay forwarding `SigmaZKNetQ.readResp` to `SigmaZKNetQ.deliverResp` is admitted while
  violating `AdversaryRequestCostBounded`). Over unbounded `Z`, `SigmaZKAdversaryAdmissible` and
  `AdversaryRequestCostBounded` are incomparable: the former requires steady certificate growth
  while the latter caps total `WordInterface.requestCost` (including `SigmaZKNetQ.deliverResp`,
  routed party queries, and query counts). `SigmaZKSendsBounded` extracts only a
  `PolynomiallyBounded` (not necessarily computable) payload cap on `SigmaZKNetQ.deliverCommit` and
  `ValComInput.commit`, generalizing both `SigmaZKAdversaryAdmissible`
  (`SigmaZKAdversaryAdmissible.sendsBounded`) and `AdversaryRequestCostBounded`
  (`sigmaZKSendsBounded_of_requestCostBounded`) without requiring `Adversary.IsPPT` or steadiness.
* **Why `Computational.BoundedEmulation` is omitted.** `Computational.Profile.execCut` admits every
  strict-PPT adversary, whereas `sigmaZKSim` buffers and later echoes stored challenges and
  transcripts, so it is neither `Machine.IsReplyBounded` nor request-linear in reply length;
  certifying `compSim` via `isPPT_compSim_sigmaZKSim` relies on `SigmaZKAdversaryAdmissible`
  (`#5293`). Restricting `E` to `[Finite E]` would make `Negligible` soundness error in
  `SigmaZKSecurity` vacuous because the maximum challenge atom is at least the inverse cardinality
  of `E`. Concrete security is already provided unconditionally over arbitrary resource predicates
  as `Game.IndistinguishableWithin` in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Concrete.lean`.
* **Environment restriction (`HasPolyRequestCost`).** `sigmaZKExecCutSource` restricts testers via
  a parameter-, relation-, protocol-, simulator-, adversary-, and corruption-set-independent
  uniform polynomial-time unary `WordInterface.requestCost` budget on `Z`, written inline and
  definitionally equal to `HasPolyRequestCost` so `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete`
  remains a private (transitive) import. This excludes strict-PPT environments whose adaptive
  queries grow exponentially across untruncated replies (such as echo-doubling loops), while
  yielding ideal-side `Computational.ExecCap` without `[Finite X]` or `IdealFunctionality.IsPPT` on
  `fzkMembership`.
* **Language-membership target (`fzkMembership`).** `fzkMembership` checks `∃ w, R w x` classically
  on `ZKBackdoor.corruptProve` without demanding straight-line witness extraction.
* **Built-in authenticated `0 → 1` channel and `fcomVal` hybrid.** Prover-to-verifier messages are
  authenticated inside `sigmaZKHybrid`, and verifier challenge commitment uses ideal `fcomVal 1 E`.
* **Pull-based weak emulation vs. completeness.** `Computational.EmulatesOn` does not itself assert
  liveness; honest-run completeness is proved separately in `eval_exec_sigmaZKHonestEnv` and
  `eval_exec_sigmaZKHonestEnv_listRepetition`.
* **Closed execution PPT assumptions.** `isPPT_ideal_exec_sigmaZK_dummy_execCut` and
  `isPPT_ideal_exec_sigmaZK_execCut` take an explicit `Protocol.IsPPT` certificate for
  `(fzkMembership cfg.rel).toProtocol` (discharged via `fzkMembership_isPPT` and
  `IdealFunctionality.IsPPT.toProtocol` when `R` and `∃ w, R w ·` admit polynomial-time deciders)
  without requiring `SigmaZKSecurity`, `Negligible`, `SteadyAdversaryAdmissible`,
  `SigmaZKAdversaryAdmissible`, or `AdversaryRequestCostBounded` (absorbing `A` into `Z` via
  `exec_compSim` and `Environment.IsPPT.absorbAdversary_of_reachable` under `SigmaZKSendsBounded`).
  `isPPT_real_exec_sigmaZK_execCut` takes an explicit `Protocol.IsPPT` certificate for
  `sigmaZKProtocol` (since `SigmaZKParams` carries no prover-state encoding or prover-efficiency
  certificate) and `SigmaZKSendsBounded` on `A`, deriving the polynomial prover and challenge
  output-length bounds directly from `Protocol.IsPPT` along constant-depth `realStep` traces and
  dropping both steadiness and `AdversaryRequestCostBounded`; callers that already have
  `AdversaryRequestCostBounded` without `SigmaZKSendsBounded` can use the generic
  `Computational.execCap_of_cost` and `isPPT_exec_of_cost` in
  `CslibFrontier/Crypto/Protocols/UC/PPT/CompAdversaryCap.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigmaZKExecCutSource`: `sigmaZKSourceProfile` strengthened with an
  inline `WordInterface.requestCost` polynomial budget on the environment.
* `Cslib.Crypto.Protocols.UC.sigmaZKExecCutTarget`: `Computational.Profile.execCut`-hardened ideal
  target profile for `(fzkMembership R).toProtocol`.
* `Cslib.Crypto.Protocols.UC.SigmaZKSendsBounded`: non-steady, non-computable
  `PolynomiallyBounded` cap on `SigmaZKNetQ.deliverCommit` and `ValComInput.commit` payloads.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKAdversaryAdmissible.sendsBounded`,
  `Cslib.Crypto.Protocols.UC.sigmaZKSendsBounded_of_requestCostBounded`: discharge
  `SigmaZKSendsBounded` from `SigmaZKAdversaryAdmissible` or `AdversaryRequestCostBounded`.
* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_sigmaZKSim`: per-activation
  `AdversaryRequestCostBounded` for `sigmaZKSim` under `[Finite X]` (no efficiency or security
  assumptions).
* `Cslib.Crypto.Protocols.UC.fzkMembership_isPPT`: `IdealFunctionality.IsPPT` for `fzkMembership`
  from polynomial-time deciders for `R` and `∃ w, R w ·`.
* `Cslib.Crypto.Protocols.UC.protocolCap_fzkMembership_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fzkMembership_of_cost`: general ideal-side caps for
  `fzkMembership` over `zkPartyPort` and `zkBackPort` (arbitrary `R`, no `[Finite X]`, no
  `IdealFunctionality.IsPPT`, no `Environment.IsPPT`).
* `Cslib.Crypto.Protocols.UC.execCap_fzkMembership_sigmaZKSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.protocolCap_fzkMembership_compSim_sigmaZKSim`,
  `Cslib.Crypto.Protocols.UC.execCap_fzkMembership_compSim_sigmaZKSim_of_cost`: ideal-side caps for
  `sigmaZKSim` and `compSim (sigmaZKSim cfg simComp) A` from `PolynomiallyBounded` challenge and
  simulator output-length bounds and `SigmaZKSendsBounded` (no `SigmaZKParams.IsPPT`,
  `AdversaryRequestCostBounded`, steadiness, or `[Finite X]`).
* `Cslib.Crypto.Protocols.UC.protocolCap_sigmaZKProtocol_of_len`,
  `Cslib.Crypto.Protocols.UC.execCap_sigmaZKProtocol_of_len`: real-side caps for `sigmaZKProtocol`
  from `PolynomiallyBounded` output-length bounds plus `SigmaZKSendsBounded` (no `Protocol.IsPPT`
  or `AdversaryRequestCostBounded`).
* `Cslib.Crypto.Protocols.UC.sigmaZK_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_emulatesOn_execCut_admissible`,
  `Cslib.Crypto.Protocols.UC.sigmaZK_listRepetition_emulatesOn_execCut_admissible`:
  `Computational.Profile.execCut`-hardened witnesses, emulation, and `(κ + 1)`-fold
  parallel-repetition emulation (no `[Finite X]`).
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_sigmaZK_dummy_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_sigmaZK_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_sigmaZK_execCut`: uniform closed strict-PPT output laws
  in `(1^κ, z)` without `SteadyAdversaryAdmissible` or `AdversaryRequestCostBounded`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM SigmaZKInternal
open scoped NNReal

section ExecCut

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

/-! ### Profiles and minimal payload-bound predicate -/

/-- Library construction (no cited definition; `#10521`, `#5293`, `#8377`): execution-capped
source profile for `sigmaZKProtocol` over control port `control`. Retains `sigmaZKSourceProfile`'s
network port `sigmaZKRealNetPort` and `SigmaZKAdversaryAdmissible` adversary predicate (so
`sigmaZKSourceProfile_eligible_dummy` certifies `dummyAdversary` definitionally), and restricts
`tester` to a parameter-, relation-, protocol-, simulator-, adversary-, and
corruption-set-independent uniform polynomial-time unary `WordInterface.requestCost` budget
(definitionally equal to `HasPolyRequestCost`). -/
@[expose] def sigmaZKExecCutSource {AdvQ AdvR : Type}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR :=
  { sigmaZKSourceProfile decX decW decT decE decZ control with
    tester := fun _ _ Zenv =>
      ∃ B : ℕ × List Bool → ℕ,
        ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (zkPartyPort decX decW) control).requestCost
          (Zenv κ z) (B (κ, z)) }

/-- Library construction (no cited definition; `#10521`, `#8377`):
`Computational.Profile.execCut`-hardened ideal target profile for `(fzkMembership R).toProtocol` at
`zkIdealNetPort` over control port `control`. Enforces full ideal-side `Computational.ExecCap`
(`Computational.AdversaryCap` and `Computational.ProtocolCap`) on every admitted test, supplying
the premise of `Computational.Witness.isPPT_ideal_exec`. -/
@[expose] noncomputable def sigmaZKExecCutTarget {AdvQ AdvR : Type}
    (decX : Decoder encX) (decW : Decoder encW) (control : WordPort AdvQ AdvR)
    (R : W → X → Prop) :
    Computational.Profile 2 (ZKInput X W) (ZKOutput X)
      (ZKBackdoor X) (Option X) AdvQ AdvR :=
  Computational.Profile.execCut (zkPartyPort decX decW) (zkBackPort decX) control
    (fzkMembership R).toProtocol

/-- Library construction (no cited definition; `#10521`, `#5293`): non-steady, non-computable
`PolynomiallyBounded` payload-length cap on `SigmaZKNetQ.deliverCommit` and `ValComInput.commit`
queries emitted by a real-world `sigmaZKProtocol` adversary `A` across all states and untruncated
oracle replies. Leaves `SigmaZKNetQ.deliverResp`, routed party queries, query counts, and state
growth unconstrained, and does not require `Adversary.IsPPT` or `ComputableInPolyTime` on the
bound. -/
@[expose] def SigmaZKSendsBounded {AdvQ AdvR : Type}
    (encX : X ↪ List Bool) (encT : T ↪ List Bool) (encE : E ↪ List Bool)
    (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR) : Prop :=
  ∃ sendCap : ℕ → ℕ, Cslib.PolynomiallyBounded sendCap ∧
    ∀ κ C (q : AdvQ) (s : (A κ C).State),
      (((A κ C).handle q).run s).QueriesSatisfy fun nq =>
        match nq with
        | .inr (.inl (.deliverCommit x t)) =>
            (encX x).length ≤ sendCap (κ + (control.query q).length) ∧
              (encT t).length ≤ sendCap (κ + (control.query q).length)
        | .inr (.inr (.inl (_, .commit e))) =>
            (encE e).length ≤ sendCap (κ + (control.query q).length)
        | _ => True

/-! ### Shared port-length and query-predicate helpers -/

private theorem length_encXW_le_zkPartyPort_prove (decX : Decoder encX) (decW : Decoder encW)
    (x : X) (w : W) :
    (encX x).length ≤ ((zkPartyPort decX decW).query (0, .prove x w)).length ∧
      (encW w).length ≤ ((zkPartyPort decX decW).query (0, .prove x w)).length := by
  dsimp only [zkPartyPort, WordPort.party, zkInputPort]
  constructor <;> enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk,
    Cslib.Encoding.encOption_some]

private theorem length_encX_le_zkBackPort_corruptProve (decX : Decoder encX) (x : X) :
    (encX x).length ≤ ((zkBackPort decX).query (.corruptProve x)).length := by
  dsimp only [zkBackPort]
  enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem length_zkPartyPort_reply_le (decX : Decoder encX) (decW : Decoder encW)
    {r : Option (ZKOutput X)} {B : ℕ} (hx : ∀ x, r = some (.verified x) → (encX x).length ≤ B) :
    ((zkPartyPort decX decW).reply r).length ≤ B + 2 := by
  rcases r with _ | ⟨⟨x⟩⟩
  · simp [zkPartyPort, WordPort.party, zkInputPort]
  · have := hx x rfl
    dsimp only [zkPartyPort, WordPort.party, zkInputPort]
    enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem queryPayloadPred_of_len (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) {M : ℕ}
    {nq : SigmaZKRealQ W X T E Z}
    (h : ((sigmaZKRealNetPort decX decW decT decE decZ).query nq).length ≤ M) :
    queryPayloadPred encX encT encE M nq := by
  rcases nq with _ | (_ | _ | ⟨x, t⟩ | _ | _) | (⟨i, e | _ | _⟩ | _) <;> try trivial
  · exact ⟨(length_encX_le_sigmaZKRealNetPort_deliverCommit decX decW decT decE decZ x t).trans h,
      (length_encT_le_sigmaZKRealNetPort_deliverCommit decX decW decT decE decZ x t).trans h⟩
  · exact (length_encE_le_sigmaZKRealNetPort_commit decX decW decT decE decZ i e).trans h

private def realExecPayloadPred (encX : X ↪ List Bool) (encW : W ↪ List Bool)
    (encT : T ↪ List Bool) (encE : E ↪ List Bool) (M : ℕ) : ExecQ W X T E Z → Prop
  | .inl (0, .prove x w) => (encX x).length ≤ M ∧ (encW w).length ≤ M
  | .inr nq => queryPayloadPred encX encT encE M nq
  | _ => True

private theorem queriesSatisfy_realExec_of_cost (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) {B : ℕ} {α : Type}
    {prog : ProbOracleComp (ExecSpec W X T E Z) α}
    (hB : OracleComp.IsCostBounded
      (WordInterface.exec (zkPartyPort decX decW)
        (sigmaZKRealNetPort decX decW decT decE decZ)).requestCost prog B) :
    prog.QueriesSatisfy (realExecPayloadPred encX encW encT encE B) := by
  refine (queriesSatisfy_of_cost _ hB).mono fun q hq => ?_
  rcases q with ⟨i, inp⟩ | nq
  · fin_cases i <;> cases inp <;> try trivial
    obtain ⟨hx, hw⟩ := length_encXW_le_zkPartyPort_prove decX decW _ _
    exact ⟨hx.trans hq, hw.trans hq⟩
  · exact queryPayloadPred_of_len decX decW decT decE decZ hq

/-- Every `SigmaZKAdversaryAdmissible` adversary satisfies `SigmaZKSendsBounded` (dropping steady
certificate growth and computability of the payload cap). -/
theorem SigmaZKAdversaryAdmissible.sendsBounded {AdvQ AdvR : Type}
    {decX : Decoder encX} {decW : Decoder encW} {decT : Decoder encT}
    {decE : Decoder encE} {decZ : Decoder encZ} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hA : SigmaZKAdversaryAdmissible decX decW decT decE decZ control A) :
    SigmaZKSendsBounded encX encT encE control A := by
  obtain ⟨sendCap, hpoly, hsend⟩ := hA.sends
  obtain ⟨c, d, hcd⟩ := hpoly.polyBounded.exists_le
  refine ⟨fun n => c * (2 * n + 2) ^ d, by fun_prop, fun κ C q s => ?_⟩
  have hle : sendCap κ (control.query q) ≤ c * (2 * (κ + (control.query q).length) + 2) ^ d :=
    (hcd (κ, control.query q)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))
  have hs := hsend κ C (control.query q) s
  rw [control.queryDecoder.decode_enc] at hs
  refine hs.mono fun nq hnq => ?_
  rcases nq with _ | (_ | _ | ⟨_, _⟩ | _ | _) | (⟨_, _ | _ | _⟩ | _) <;> try trivial
  · exact ⟨hnq.1.trans hle, hnq.2.trans hle⟩
  · exact hnq.trans hle

/-- Every `AdversaryRequestCostBounded` adversary satisfies `SigmaZKSendsBounded` (without requiring
`Adversary.IsPPT` or steady certificate growth). -/
theorem sigmaZKSendsBounded_of_requestCostBounded {AdvQ AdvR : Type}
    {decX : Decoder encX} {decW : Decoder encW} {decT : Decoder encT}
    {decE : Decoder encE} {decZ : Decoder encZ} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hA : AdversaryRequestCostBounded (sigmaZKRealNetPort decX decW decT decE decZ) control A) :
    SigmaZKSendsBounded encX encT encE control A := by
  obtain ⟨budget, hpoly, hsends⟩ := hA
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let K := 2 * Nat.card (Finset (Fin 2)) + 6
  refine ⟨fun n => c * (4 * n + K) ^ d, by fun_prop, fun κ C q s => ?_⟩
  have hcor := length_encFinite_lt C
  have hle : budget ⟨κ, 0, C⟩ (control.query q) ≤
      c * (4 * (κ + (control.query q).length) + K) ^ d :=
    (hcd (⟨κ, 0, C⟩, control.query q)).trans
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
        (by enc_len [K, encPPTParam_apply, encPPTParamFields]) d))
  have hs := hsends ⟨κ, 0, C⟩ (control.query q) s
  rw [control.queryDecoder.decode_enc] at hs
  exact (queriesSatisfy_of_cost _ (hs.mono hle)).mono fun _ hnq =>
    queryPayloadPred_of_len decX decW decT decE decZ hnq

private theorem exists_payloadBound_absorbAdversary {AdvQ AdvR : Type}
    (decX : Decoder encX) (decW : Decoder encW) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hAsends : SigmaZKSendsBounded encX encT encE control A)
    (C : Finset (Fin 2)) (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : HasPolyRequestCost (zkPartyPort decX decW) control Zenv) :
    ∃ M : ℕ × List Bool → ℕ,
      ComputableInPolyTime M (encProd encUnary encBits) encUnary ∧
      ∀ κ z, (absorbAdversary C A Zenv κ z).QueriesSatisfy
        (realExecPayloadPred encX encW encT encE (M (κ, z))) := by
  obtain ⟨sendCap, hpoly, hsend⟩ := hAsends
  obtain ⟨cs, ds, hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  obtain ⟨B, hB, hZ⟩ := hcost
  let M : ℕ × List Bool → ℕ := fun p => max (B p) (cs * (p.1 + B p + 1) ^ ds)
  refine ⟨M, by realize_ppt [M], fun κ z => ?_⟩
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun sA =>
    (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (queriesSatisfy_liftAdversary_of_inv (A κ C) (fun _ => True) _ _ ?_ ?_
        (Zenv κ z) (queriesSatisfy_of_cost _ (hZ κ z)) sA trivial)
  · rintro ⟨i, inp⟩ hpq
    fin_cases i <;> cases inp <;> try trivial
    obtain ⟨hx, hw⟩ := length_encXW_le_zkPartyPort_prove decX decW _ _
    exact ⟨(hx.trans hpq).trans (le_max_left _ _), (hw.trans hpq).trans (le_max_left _ _)⟩
  · intro qc s hqc _
    refine ⟨?_, fun _ _ => trivial⟩
    have hq : (control.query qc).length ≤ B (κ, z) := hqc
    have hSM : sendCap (κ + (control.query qc).length) ≤ M (κ, z) :=
      ((hcs _).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))).trans
        (le_max_right _ _)
    refine (hsend κ C qc s).mono fun nq hnq => ?_
    rcases nq with _ | (_ | _ | ⟨_, _⟩ | _ | _) | (⟨_, _ | _ | _⟩ | _) <;> try trivial
    · exact ⟨hnq.1.trans hSM, hnq.2.trans hSM⟩
    · exact hnq.trans hSM

/-! ### Request-cost bound for `sigmaZKSim` under `[Finite X]` -/

private theorem requestCost_zkIdealNet_inr (decX : Decoder encX) (decW : Decoder encW)
    (bq : ZKBackdoor X) :
    (WordInterface.net (zkIdealNetPort decX decW)).requestCost (Sum.inr (.inr bq)) =
      match bq with
      | .query => 4
      | .deliver => 4
      | .corruptProve x => (encX x).length + 3 := by
  dsimp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, zkIdealNetPort,
    zkBackPort, WordPort.sum]
  cases bq <;> enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem isCostBounded_simEnsureTranscript (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (κ : ℕ) (s : SigmaZKSimState X T E Z) :
    OracleComp.IsCostBounded (WordInterface.net (zkIdealNetPort decX decW)).requestCost
      (simEnsureTranscript (W := W) simComp κ s) 4 := by
  let iN := WordInterface.net (zkIdealNetPort decX decW)
  dsimp only [simEnsureTranscript]
  rcases s.simTranscript with _ | _ <;> try exact .pure _ 4
  rcases s.fcom with _ | ⟨e, _⟩ <;> try exact .pure _ 4
  dsimp only
  split_ifs <;> try exact .pure _ 4
  have hpoll : OracleComp.IsCostBounded iN.requestCost (pollFzkMembership (W := W) (X := X)) 4 :=
    ((OracleComp.IsCostBounded.query (cost := iN.requestCost)
      (Sum.inr (.inr (.query : ZKBackdoor X)))).bind fun r => by
        cases r <;> exact .pure _ 0).mono
      (by simp only [iN, requestCost_zkIdealNet_inr, Nat.add_zero, le_refl])
  refine (hpoll.bind (m := 0) fun ox => ?_).mono (by omega)
  cases ox with
  | none => exact .pure _ 0
  | some x =>
    exact (ProbOracleComp.isCostBounded_sample (fun q => (iN.request q).length + 1)
      (simComp κ x e)).bind fun _ => .pure _ 0

/-- `sigmaZKSim cfg simComp` satisfies `AdversaryRequestCostBounded` over
`(zkIdealNetPort decX decW, sigmaZKRealNetPort decX decW decT decE decZ)` whenever `[Finite X]`:
every branch emits at most one `ZKBackdoor.corruptProve` query and one `ZKBackdoor.deliver` query,
or one `ZKBackdoor.query`. Over infinite `X`, states with `verifier = .opened e x t` violate any
state-independent request-cost budget. No computability or security assumptions on `cfg` or
`simComp` are needed. -/
theorem adversaryRequestCostBounded_sigmaZKSim (cfg : SigmaZKParams W X T E Z) [Finite X]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) :
    AdversaryRequestCostBounded (zkIdealNetPort decX decW)
      (sigmaZKRealNetPort decX decW decT decE decZ) (sigmaZKSim cfg simComp) := by
  let _ := Fintype.ofFinite X
  let bX := Finset.univ.sup fun x : X => (encX x).length
  let iN := WordInterface.net (zkIdealNetPort decX decW)
  have hdel : OracleComp.IsCostBounded iN.requestCost
      (ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr (.deliver : ZKBackdoor X)))
      4 :=
    (OracleComp.IsCostBounded.query (cost := iN.requestCost)
      (Sum.inr (.inr (.deliver : ZKBackdoor X)))).mono
      (by simp only [iN, requestCost_zkIdealNet_inr, le_refl])
  refine ⟨fun _ _ => bX + 7, PolyBounded.const _, fun p req s => ?_⟩
  rcases (sigmaZKRealNetPort decX decW decT decE decZ).queryDecoder.decode req with
    ⟨_, _⟩ | oq | _ <;> try exact .pure _ _
  cases oq <;> dsimp only [sigmaZKSim, StateT.run] <;> split <;> try exact .pure _ _
  · cases s.verifier <;> try exact .pure _ _
    exact ((ProbOracleComp.isCostBounded_sample (fun q => (iN.request q).length + 1)
      (cfg.sampleChallenge p.secParam)).bind fun _ => .pure _ 0).mono (by omega)
  · exact ((isCostBounded_simEnsureTranscript simComp decX decW p.secParam s).bind
      fun _ => .pure _ 0).mono (by omega)
  · cases s.verifier <;> try exact .pure _ _
    dsimp only
    split <;> try exact .pure _ _
    exact ((isCostBounded_simEnsureTranscript simComp decX decW p.secParam s).bind (m := 0)
      fun _ => by split <;> exact .pure _ 0).mono (by omega)
  · cases s.verifier with
    | opened _ x _ =>
      dsimp only
      split_ifs <;> try exact .pure _ _
      · have hx : (encX x).length ≤ bX :=
          Finset.le_sup (f := fun y : X => (encX y).length) (Finset.mem_univ x)
        refine ((OracleComp.IsCostBounded.query (cost := iN.requestCost)
          (Sum.inr (.inr (.corruptProve x)))).bind fun _ =>
            hdel.bind fun _ => .pure _ 0).mono ?_
        simp only [iN, requestCost_zkIdealNet_inr]
        omega
      · exact (hdel.bind fun _ => .pure _ 0).mono (by omega)
    | _ => exact .pure _ _

/-! ### `fzkMembership` strict-PPT certificate and general ideal-side caps -/

private def fzkStateEquiv (X : Type) : ZKState X ≃ Bool × Bool × Option X where
  toFun s := (s.corrupt0, s.delivered, s.stmt)
  invFun := fun (c0, del, st) => ⟨c0, st, del⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

private abbrev encFzkState (encX : X ↪ List Bool) : ZKState X ↪ List Bool :=
  (fzkStateEquiv X).toEmbedding.trans (encProd encBool (encProd encBool (encSilentOption encX)))

private def fzkStateDec (decX : Decoder encX) : Decoder (encFzkState encX) :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool (Decoder.option decX))).mapEquiv
    (fzkStateEquiv X)

private theorem fzk_onInput_facts (R : W → X → Prop) (i : Fin 2) (inp : ZKInput X W)
    (s : ZKState X) {z : Option (ZKOutput X) × ZKState X}
    (hz : z ∈ ((fzkMembership R).onInput i inp s).eval.support) :
    (z.2.stmt = s.stmt ∨ ∃ x w, i = 0 ∧ inp = .prove x w ∧ s.stmt = none ∧ z.2.stmt = some x) ∧
      ∀ x, z.1 = some (.verified x) → s.stmt = some x := by
  dsimp only [fzkMembership] at hz
  by_cases hi : i = 0 <;> cases inp <;> simp only [hi, ↓reduceIte] at hz
  · split_ifs at hz with hnone _ <;> supp_cases hz [ProbComp.eval_pure] with rfl
    · exact ⟨.inr ⟨_, _, hi, rfl, Option.isNone_iff_eq_none.mp hnone, rfl⟩, fun _ h => nomatch h⟩
    all_goals exact ⟨.inl rfl, fun _ h => nomatch h⟩
  · supp_cases hz [ProbComp.eval_pure] with rfl
    exact ⟨.inl rfl, fun _ h => nomatch h⟩
  · supp_cases hz [ProbComp.eval_pure] with rfl
    exact ⟨.inl rfl, fun _ h => nomatch h⟩
  · split_ifs at hz <;> supp_cases hz [ProbComp.eval_pure] with rfl
    · refine ⟨.inl rfl, fun x hx => ?_⟩
      cases hs : s.stmt <;> simp only [hs, Option.map_none, Option.map_some, Option.some.injEq,
        ZKOutput.verified.injEq, reduceCtorEq] at hx
      exact congrArg some hx
    · exact ⟨.inl rfl, fun _ h => nomatch h⟩

private theorem fzk_onBackdoor_facts (R : W → X → Prop) (bq : ZKBackdoor X) (s : ZKState X)
    {z : Option X × ZKState X} (hz : z ∈ ((fzkMembership R).onBackdoor bq s).eval.support) :
    (z.2.stmt = s.stmt ∨ ∃ x, bq = .corruptProve x ∧ s.stmt = none ∧ z.2.stmt = some x) ∧
      ∀ x, z.1 = some x → s.stmt = some x := by
  dsimp only [fzkMembership] at hz
  cases bq with
  | query =>
    supp_cases hz [ProbComp.eval_pure] with rfl
    exact ⟨.inl rfl, fun _ h => h⟩
  | corruptProve x =>
    dsimp only at hz
    split_ifs at hz with hc _ <;> supp_cases hz [ProbComp.eval_pure] with rfl
    · exact ⟨.inr ⟨x, rfl, Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp hc).2, rfl⟩,
        fun _ h => nomatch h⟩
    all_goals exact ⟨.inl rfl, fun _ h => nomatch h⟩
  | deliver =>
    dsimp only at hz
    split_ifs at hz <;> supp_cases hz [ProbComp.eval_pure] with rfl <;>
      exact ⟨.inl rfl, fun _ h => nomatch h⟩

private theorem fzk_onInput_wordStep (decX : Decoder encX) (decW : Decoder encW)
    (R : W → X → Prop) (relDec : W → X → Bool) (hrel : ∀ w x, R w x ↔ relDec w x = true)
    (hrelP : ComputableInPolyTime (fun p : W × X => relDec p.1 p.2) (encProd encW encX) encBool) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (zkPartyPort decX decW) (WordCodec.ofDecoder (fzkStateDec decX))
        fun q => (fzkMembership R).onInput q.1 q.2) := by
  let wIn : (Fin 2 × ZKInput X W) × ZKState X →
      (Fin 2 × Option (X × W)) × (Bool × Bool × Option X) := fun ((i, q), s) =>
    ((i, match q with | .query => none | .prove x w => some (x, w)), fzkStateEquiv X s)
  let wStep : (Fin 2 × Option (X × W)) × (Bool × Bool × Option X) →
      Option X × (Bool × Bool × Option X) := fun ((i, q), (c0, del, st)) =>
    if decide (i = 0) then
      q.elim (none, (c0, del, st)) fun (x, w) =>
        (none, (c0, del, if st.isNone && relDec w x then some x else st))
    else q.elim (if del then st else none, (c0, del, st)) fun _ => (none, (c0, del, st))
  have hwIn : ComputableInPolyTime wIn (encProd (zkPartyPort decX decW).query (encFzkState encX))
      (encProd (encProd (encFinEnum (Fin 2)) (encSilentOption (encProd encX encW)))
        (encProd encBool (encProd encBool (encSilentOption encX)))) :=
    .of_eq fun ((_, q), _) => by cases q <;> rfl
  have hwStep : ComputableInPolyTime wStep
      (encProd (encProd (encFinEnum (Fin 2)) (encSilentOption (encProd encX encW)))
        (encProd encBool (encProd encBool (encSilentOption encX))))
      (encProd (encSilentOption encX) (encProd encBool (encProd encBool (encSilentOption encX)))) :=
    by realize_ppt [wStep]
  refine IdealFunctionality.wordStep_isPPTOn (fzkStateDec decX)
    (fun p => ((wStep (wIn p)).1.map .verified, (fzkStateEquiv X).symm (wStep (wIn p)).2))
    (fun q => (fzkMembership R).onInput q.1 q.2) (fun (i, inp) ⟨c0, st, del⟩ => ?_)
    ((hwStep.comp hwIn).of_enc_eq fun p => by
      rcases hw : wStep (wIn p) with ⟨_ | _, _, _, _⟩ <;>
        simp [hw, Function.comp_apply, zkPartyPort, WordPort.party, zkInputPort, encFzkState,
          fzkStateEquiv, encProd])
  by_cases hi : i = 0 <;> cases inp <;> cases st <;> cases del <;>
    simp [fzkMembership, StateT.run, wStep, wIn, fzkStateEquiv, hi, hrel] <;>
    split_ifs <;> rfl

private theorem fzk_onBackdoor_wordStep (decX : Decoder encX) (R : W → X → Prop)
    (langDec : X → Bool) (hlang : ∀ x, (∃ w, R w x) ↔ langDec x = true)
    (hlangP : ComputableInPolyTime langDec encX encBool) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (zkBackPort decX) (WordCodec.ofDecoder (fzkStateDec decX))
        (fzkMembership R).onBackdoor) := by
  let wIn : ZKBackdoor X × ZKState X → (Bool ⊕ X) × (Bool × Bool × Option X) := fun (bq, s) =>
    (match bq with | .query => .inl false | .deliver => .inl true | .corruptProve x => .inr x,
      fzkStateEquiv X s)
  let wBack : (Bool ⊕ X) × (Bool × Bool × Option X) →
      Option X × (Bool × Bool × Option X) := fun (bq, (c0, del, st)) =>
    bq.elim (fun d => if d then (none, (c0, if st.isSome then true else del, st))
        else (st, (c0, del, st)))
      fun x => (none, (c0, del, if c0 && st.isNone && langDec x then some x else st))
  have hwIn : ComputableInPolyTime wIn (encProd (zkBackPort decX).query (encFzkState encX))
      (encProd (encSum encBool encX) (encProd encBool (encProd encBool (encSilentOption encX)))) :=
    .of_eq fun (bq, _) => by cases bq <;> rfl
  have hwBack : ComputableInPolyTime wBack
      (encProd (encSum encBool encX) (encProd encBool (encProd encBool (encSilentOption encX))))
      (encProd (encSilentOption encX) (encProd encBool (encProd encBool (encSilentOption encX)))) :=
    by realize_ppt [wBack]
  refine IdealFunctionality.wordStep_isPPTOn (fzkStateDec decX)
    (fun p => ((wBack (wIn p)).1, (fzkStateEquiv X).symm (wBack (wIn p)).2))
    (fzkMembership R).onBackdoor (fun bq ⟨c0, st, del⟩ => ?_)
    ((hwBack.comp hwIn).of_enc_eq fun p => by
      rcases hw : wBack (wIn p) with ⟨_ | _, _, _, _⟩ <;>
        simp [hw, Function.comp_apply, zkBackPort, encFzkState, fzkStateEquiv, encProd])
  cases bq <;> cases c0 <;> cases st <;>
    simp [fzkMembership, StateT.run, wBack, wIn, fzkStateEquiv, hlang]
  split_ifs <;> rfl

/-- Certifies `IdealFunctionality.IsPPT` for `fzkMembership R` on
`(zkPartyPort decX decW, zkBackPort decX)` whenever both the relation `R` and language membership
`∃ w, R w ·` admit polynomial-time deciders relative to `encW` and `encX`. Apply
`IdealFunctionality.IsPPT.toProtocol` to obtain the `Protocol.IsPPT` premise of
`isPPT_ideal_exec_sigmaZK_execCut`. -/
theorem fzkMembership_isPPT (decX : Decoder encX) (decW : Decoder encW) (R : W → X → Prop)
    (relDec : W → X → Bool) (hrel : ∀ w x, R w x ↔ relDec w x = true)
    (hrelP : ComputableInPolyTime (fun p : W × X => relDec p.1 p.2) (encProd encW encX) encBool)
    (langDec : X → Bool) (hlang : ∀ x, (∃ w, R w x) ↔ langDec x = true)
    (hlangP : ComputableInPolyTime langDec encX encBool) :
    (fzkMembership R).IsPPT (zkPartyPort decX decW) (zkBackPort decX) := by
  let party := zkPartyPort decX decW
  let back := zkBackPort decX
  have hlen : ∀ s : ZKState X, (encFzkState encX s).length =
      (encSilentOption encX s.stmt).length + 6 := fun s => by
    enc_len [encFzkState, fzkStateEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.coe_fn_mk]
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ corrupt0 := decide ((0 : Fin 2) ∈ p.2) } : ZKState X))
      (encProd encUnary (encFinite (Finset (Fin 2)))) (encFzkState encX) :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 2)))
      (encOut := encFzkState encX) fun C => ({ corrupt0 := decide ((0 : Fin 2) ∈ C) } :
        ZKState X)).comp (by realize_ppt)
  refine ⟨{
    stateCodec := WordCodec.ofDecoder (fzkStateDec decX)
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := fzk_onInput_wordStep decX decW R relDec hrel hrelP
    onBackdoor := fzk_onBackdoor_wordStep decX R langDec hlang hlangP
    normalize := (fzkStateDec decX).computableInPolyTime.encoding_comp
    growth := fun req => (party.query (party.queryDecoder.decode req)).length +
      (back.query (back.queryDecoder.decode req)).length + 1
    growth_poly := (party.queryDecoder.computableInPolyTime.polyBounded_length.add
      back.queryDecoder.computableInPolyTime.polyBounded_length).add (.const 1)
    preserve_onInput := fun req (s : ZKState X) (res : Option (ZKOutput X) × ZKState X) hres => by
      change (encFzkState encX res.2).length ≤ (encFzkState encX s).length + _
      rw [hlen, hlen]
      rcases (fzk_onInput_facts R _ _ s hres).1 with heq | ⟨x, w, hi, hinp, hnone, hsome⟩
      · rw [heq]
        omega
      · have hq : party.queryDecoder.decode req = (0, .prove x w) := Prod.ext hi hinp
        have hx := (length_encXW_le_zkPartyPort_prove decX decW x w).1
        rw [hq, hnone, hsome]
        enc_len [party]
    preserve_onBackdoor := fun req (s : ZKState X) (res : Option X × ZKState X) hres => by
      change (encFzkState encX res.2).length ≤ (encFzkState encX s).length + _
      rw [hlen, hlen]
      rcases (fzk_onBackdoor_facts R _ s hres).1 with heq | ⟨x, hq, hnone, hsome⟩
      · rw [heq]
        omega
      · have hx := length_encX_le_zkBackPort_corruptProve decX x
        rw [hq, hnone, hsome]
        enc_len [back] }⟩

private def fzkQueryStmtBounded (encX : X ↪ List Bool) (M : ℕ) :
    ((Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) (ZKBackdoor X)) → Prop
  | .inl (0, .prove x _) => (encX x).length ≤ M
  | .inr (.inl (0, .prove x _)) => (encX x).length ≤ M
  | .inr (.inr (.corruptProve x)) => (encX x).length ≤ M
  | _ => True

private theorem fzkMembership_step_bounds (R : W → X → Prop)
    (decX : Decoder encX) (decW : Decoder encW) (κ : ℕ) (C : Finset (Fin 2)) (M b : ℕ)
    (q : (Fin 2 × ZKInput X W) ⊕ RoutedNetQ 2 (ZKInput X W) (ZKBackdoor X))
    (s : ZKState X)
    (y : protocolSpec 2 (ZKInput X W) (ZKOutput X) (RoutedNetQ 2 (ZKInput X W) (ZKBackdoor X))
      (RoutedNetR (ZKOutput X) (Option X)) q × ZKState X)
    (hq : fzkQueryStmtBounded encX M q)
    (hs : ∀ x, s.stmt = some x → (encX x).length ≤ M)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fzkMembership R).toProtocol κ C)).handle q).run s))) :
    ((WordInterface.exec (zkPartyPort decX decW) (zkIdealNetPort decX decW)).reply q y.1).length ≤
      M + 2 ∧ ∀ x, y.2.stmt = some x → (encX x).length ≤ M := by
  have hnet : ∀ r : RoutedNetR (ZKOutput X) (Option X),
      (∀ x, r = .inl (some (.verified x)) ∨ r = .inr (some x) → (encX x).length ≤ M) →
      ((zkIdealNetPort decX decW).reply r).length ≤ M + 2 := fun r hr => by
    rcases r with (_ | ⟨⟨x⟩⟩) | (_ | x)
    · simp [zkIdealNetPort, WordPort.sum, zkPartyPort, WordPort.party, zkInputPort]
    · have := hr x (.inl rfl)
      enc_len [zkIdealNetPort, WordPort.sum, zkPartyPort, WordPort.party, zkInputPort,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
    · simp [zkIdealNetPort, WordPort.sum, zkBackPort]
    · have := hr x (.inr rfl)
      enc_len [zkIdealNetPort, WordPort.sum, zkBackPort]
  have hsamp : ∀ {α : Type} (p : StateT (ZKState X) ProbComp α)
      (f : α → RoutedNetR (ZKOutput X) (Option X))
      {v : RoutedNetR (ZKOutput X) (Option X) × ZKState X},
      v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        ((f <$> (show StateT (ZKState X) (ProbOracleComp OracleSpec.empty) α from
          fun s' => ProbOracleComp.sample (p s'))).run s)) →
      ∃ z ∈ (p s).eval.support, (f z.1, z.2) = v := fun p f _ hv => by
    rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hv
    dsimp only [StateT.run] at hv
    rw [ProbOracleComp.lowerWith_sample] at hv
    obtain ⟨z, hz, hzv⟩ := OracleComp.mem_supportWith_map_iff.mp hv
    exact ⟨z, (ProbOracleComp.support_sample (p s)).subset hz, hzv⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | bq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact ⟨length_zkPartyPort_reply_le decX decW (fun _ h => nomatch h), hs⟩
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hy
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (ProbOracleComp.sample ((fzkMembership R).onInput i inp s))) at hy
      rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hy
      obtain ⟨hst, hrep⟩ := fzk_onInput_facts R i inp s hy
      refine ⟨length_zkPartyPort_reply_le decX decW fun x hx => hs x (hrep x hx), fun x hx => ?_⟩
      rcases hst with heq | ⟨_, _, rfl, rfl, _, hsome⟩
      · exact hs x (heq ▸ hx)
      · exact Option.some.inj (hsome.symm.trans hx) ▸ hq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hy
      obtain ⟨z, hz, rfl⟩ := hsamp ((fzkMembership R).onInput i inp) Sum.inl hy
      obtain ⟨hst, hrep⟩ := fzk_onInput_facts R i inp s hz
      refine ⟨hnet _ fun x h => h.elim (fun h1 => hs x (hrep x (Sum.inl.inj h1)))
        (fun h2 => nomatch h2), fun x hx => ?_⟩
      rcases hst with heq | ⟨_, _, rfl, rfl, _, hsome⟩
      · exact hs x (heq ▸ hx)
      · exact Option.some.inj (hsome.symm.trans hx) ▸ hq
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact ⟨hnet _ fun _ h => h.elim (fun h1 => nomatch h1) (fun h2 => nomatch h2), hs⟩
  · rw [corruptRouter_handle_inr_inr] at hy
    obtain ⟨z, hz, rfl⟩ := hsamp ((fzkMembership R).onBackdoor bq) Sum.inr hy
    obtain ⟨hst, hrep⟩ := fzk_onBackdoor_facts R bq s hz
    refine ⟨hnet _ fun x h => h.elim (fun h1 => nomatch h1)
      (fun h2 => hs x (hrep x (Sum.inr.inj h2))), fun x hx => ?_⟩
    rcases hst with heq | ⟨x', rfl, _, hsome⟩
    · exact hs x (heq ▸ hx)
    · exact Option.some.inj (hsome.symm.trans hx) ▸ hq

/-- General ideal-side `Computational.ProtocolCap` for `(fzkMembership R).toProtocol` over
`(zkPartyPort decX decW, zkBackPort decX)` whenever the absorbed environment
`absorbAdversary C S Zenv` has a uniform polynomial-time unary `WordInterface.requestCost` budget
(`#10521`). Holds for arbitrary (even non-computable) `R`, arbitrary (including infinite) `X`, and
without `Adversary.IsPPT`, `Environment.IsPPT`, or `IdealFunctionality.IsPPT`. -/
theorem protocolCap_fzkMembership_of_cost (R : W → X → Prop) {AdvQ AdvR : Type}
    (decX : Decoder encX) (decW : Decoder encW) (C : Finset (Fin 2))
    {S : FzkMembershipAdversary X W AdvQ AdvR}
    (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) (zkIdealNetPort decX decW)).requestCost
        (absorbAdversary C S Zenv κ z) (B (κ, z))) :
    Computational.ProtocolCap (zkPartyPort decX decW) (zkBackPort decX)
      (fzkMembership R).toProtocol S C Zenv := by
  obtain ⟨B, hB, hZ⟩ := hcost
  refine ⟨fun e => B (e.secParam, e.aux) + 2, by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  supp_cases hs0 [corruptRouter, IdealFunctionality.toProtocol, fzkMembership,
    ProbComp.eval_pure] with rfl
  refine repliesFitOn_of_cost_inv (fun s : ZKState X => ∀ x, s.stmt = some x →
      (encX x).length ≤ B (e.secParam, e.aux))
    (fun q s y hs hq hy => fzkMembership_step_bounds R decX decW e.secParam C
      (B (e.secParam, e.aux)) e.replyBound q s y ?_ hs hy)
    oracle _ (hZ e.secParam e.aux) _ (fun _ h => nomatch h) sO
  have hq' := Nat.le_of_succ_le hq
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | (_ | x | _) <;> try trivial
  · fin_cases i <;> cases inp <;> try trivial
    exact (length_encXW_le_zkPartyPort_prove decX decW _ _).1.trans hq'
  · rcases inp with ⟨x, w⟩ | _ <;> fin_cases i <;> try trivial
    refine (length_encXW_le_zkPartyPort_prove decX decW x w).1.trans (le_trans ?_ hq')
    enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, zkIdealNetPort, WordPort.sum,
      Sum.elim_inr, Fin.zero_eta]
  · refine (length_encX_le_zkBackPort_corruptProve decX x).trans (le_trans ?_ hq')
    enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, zkIdealNetPort, WordPort.sum,
      Sum.elim_inr]

/-- General ideal-side `Computational.ExecCap` against `(fzkMembership R).toProtocol` for every
strict-PPT, `AdversaryRequestCostBounded` simulator `S` and `HasPolyRequestCost` environment
(`#10521`). Holds for arbitrary (even non-computable) `R` and arbitrary (including infinite) `X`
without requiring `[Finite X]`, `Environment.IsPPT`, `SteadyAdversaryAdmissible`, or
`IdealFunctionality.IsPPT`. -/
theorem execCap_fzkMembership_of_cost (R : W → X → Prop) {AdvQ AdvR : Type}
    (decX : Decoder encX) (decW : Decoder encW) (control : WordPort AdvQ AdvR)
    {S : FzkMembershipAdversary X W AdvQ AdvR}
    (hS : S.IsPPT (zkIdealNetPort decX decW) control)
    (hScost : AdversaryRequestCostBounded (zkIdealNetPort decX decW) control S)
    (C : Finset (Fin 2)) (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) control).requestCost (Zenv κ z) (B (κ, z))) :
    Computational.ExecCap (zkPartyPort decX decW) (zkBackPort decX) control
      (fzkMembership R).toProtocol S C Zenv :=
  ⟨(hS.liftAdversary (party := zkPartyPort decX decW)).replyCapOn_of_cost C Zenv hcost,
    protocolCap_fzkMembership_of_cost R decX decW C Zenv
      (hasPolyRequestCost_absorbAdversary (zkPartyPort decX decW) (zkIdealNetPort decX decW)
        control hScost C Zenv hcost)⟩

/-! ### Ideal-side caps for `sigmaZKSim` and `compSim (sigmaZKSim ...) A` (no `[Finite X]`) -/

private theorem simEnsureTranscript_stmtInv (simComp : ℕ → X → E → ProbComp (T × Z))
    (M κ : ℕ) (s : SigmaZKSimState X T E Z) :
    ((simEnsureTranscript (W := W) simComp κ s).QueriesSatisfy fun bq =>
        fzkQueryStmtBounded encX M (.inr bq)) ∧
      ∀ y ∈ OracleComp.support (simEnsureTranscript (W := W) simComp κ s),
        y.2.verifier = s.verifier := by
  dsimp only [simEnsureTranscript, pollFzkMembership]
  cases s.simTranscript <;> cases s.fcom
  case none.active =>
    dsimp only
    split_ifs
    · rw [bind_assoc]
      refine ⟨(ProbOracleComp.QueriesSatisfy.query trivial).bind fun r => ?_, fun y hy => ?_⟩
      · rcases r with _ | (_ | _) <;> dsimp only <;> rw [pure_bind]
        · exact .pure _
        · exact .pure _
        · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _
      · supp_cases hy with ⟨r, -, ox, hox, hy'⟩
        rcases r with _ | (_ | _) <;> supp_cases hox with rfl <;> supp_cases hy' <;> rfl
    · exact ⟨.pure _, fun _ hy => by rw [OracleComp.eq_of_mem_supportWith_pure hy]⟩
  all_goals exact ⟨.pure _, fun _ hy => by rw [OracleComp.eq_of_mem_supportWith_pure hy]⟩

private theorem sigmaZKSim_handle_stmtBound (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z)) (M κ : ℕ) (C : Finset (Fin 2))
    (q : SigmaZKRealQ W X T E Z) (hq : queryPayloadPred encX encT encE M q)
    (s : SigmaZKSimState X T E Z)
    (hs : ∀ e x t, s.verifier = .opened e x t → (encX x).length ≤ M) :
    ((((sigmaZKSim cfg simComp κ C).handle q).run s).QueriesSatisfy fun bq =>
        fzkQueryStmtBounded encX M (.inr bq)) ∧
      ∀ y ∈ OracleComp.support (((sigmaZKSim cfg simComp κ C).handle q).run s),
        ∀ e x t, y.2.verifier = .opened e x t → (encX x).length ≤ M := by
  have hresp : (simEnsureResp s).2.verifier = s.verifier := by
    dsimp only [simEnsureResp]
    split_ifs <;> try rfl
    cases s.simTranscript <;> cases s.fcom <;> dsimp only
    split_ifs <;> rfl
  have hpure : ∀ {r : SigmaZKRealR X T E Z} {s' : SigmaZKSimState X T E Z},
      (∀ e x t, s'.verifier = .opened e x t → (encX x).length ≤ M) →
      ((pure (r, s') : ProbOracleComp (FzkMembershipNetSpec X W) _).QueriesSatisfy fun bq =>
          fzkQueryStmtBounded encX M (.inr bq)) ∧
        ∀ y ∈ OracleComp.support (pure (r, s') : ProbOracleComp (FzkMembershipNetSpec X W) _),
          ∀ e x t, y.2.verifier = .opened e x t → (encX x).length ≤ M :=
    fun hs' => ⟨.pure _, fun _ hy => OracleComp.eq_of_mem_supportWith_pure hy ▸ hs'⟩
  rcases q with ⟨_, _⟩ | oq | _ <;> try exact hpure hs
  cases oq <;> dsimp only [sigmaZKSim, StateT.run]
  · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hpure hs
    cases s.verifier <;> try exact hpure hs
    refine ⟨(ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => .pure _, fun _ hy _ _ _ h => ?_⟩
    supp_cases hy with ⟨_, -, rfl⟩
    cases h
  · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> try exact hpure hs
    obtain ⟨h1, h2⟩ := simEnsureTranscript_stmtInv (W := W) (encX := encX) simComp M κ s
    refine ⟨h1.bind fun _ => .pure _, fun _ hy e x t h => ?_⟩
    supp_cases hy with ⟨z, hz, rfl⟩
    exact hs e x t ((h2 z hz).symm.trans h)
  · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hpure hs
    cases s.verifier <;> try exact hpure hs
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · exact hpure fun _ _ _ h => (ZKVerifierState.opened.inj h).2.1 ▸ hq.1
    · obtain ⟨h1, h2⟩ := simEnsureTranscript_stmtInv (W := W) (encX := encX) simComp M κ s
      refine ⟨h1.bind fun _ => by split_ifs <;> exact .pure _, fun _ hy => ?_⟩
      supp_cases hy with ⟨z, hz, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact fun _ _ _ h => (ZKVerifierState.opened.inj h).2.1 ▸ hq.1
      · exact fun e x' t' h => hs e x' t' ((h2 z hz).symm.trans h)
  · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · exact hpure hs
    · exact hpure fun e x t h => hs e x t (hresp.symm.trans h)
  · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] <;> try exact hpure hs
    cases hv : s.verifier <;> try exact hpure hs
    dsimp only
    split_ifs
    · refine ⟨OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (hs _ _ _ hv))
          fun _ => OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
            fun _ => .pure _, fun _ hy _ _ _ h => ?_⟩
      supp_cases hy
      cases h
    · exact hpure fun _ _ _ h => nomatch h
    · refine ⟨OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial)
          fun _ => .pure _, fun _ hy _ _ _ h => ?_⟩
      supp_cases hy
      cases h
    · exact hpure fun _ _ _ h => nomatch h
    · exact hpure fun e x t h => hs e x t (hresp.symm.trans h)

private theorem protocolCap_fzkMembership_sigmaZKSim_of_queries (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (C : Finset (Fin 2))
    (Zenv : Environment 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKRealQ W X T E Z) (SigmaZKRealR X T E Z))
    {M : ℕ × List Bool → ℕ} (hM : ComputableInPolyTime M (encProd encUnary encBits) encUnary)
    (hZ : ∀ κ z, (Zenv κ z).QueriesSatisfy (realExecPayloadPred encX encW encT encE (M (κ, z)))) :
    Computational.ProtocolCap (zkPartyPort decX decW) (zkBackPort decX)
      (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp) C Zenv := by
  refine ⟨fun e => M (e.secParam, e.aux) + 2, by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  supp_cases hs0 [corruptRouter, IdealFunctionality.toProtocol, fzkMembership,
    ProbComp.eval_pure] with rfl
  refine repliesFitOn_of_queriesSatisfy_inv oracle
    (fzkQueryStmtBounded encX (M (e.secParam, e.aux)))
    (fun s : ZKState X => ∀ x, s.stmt = some x → (encX x).length ≤ M (e.secParam, e.aux))
    (fun q s _ r s' _ hq hs hx => fzkMembership_step_bounds cfg.rel decX decW e.secParam C
      (M (e.secParam, e.aux)) e.replyBound q s (r, s') hq hs
      (ProbOracleComp.mem_support_of_mem _ hx))
    _ ?_ _ (fun _ h => nomatch h) sO
  change ((ProbOracleComp.sample (pure ({} : SigmaZKSimState X T E Z)) >>= fun sS =>
    Prod.fst <$> (liftAdversary (n := 2) (In := ZKInput X W) (Out := ZKOutput X)
      (sigmaZKSim cfg simComp e.secParam C)).runFrom (Zenv e.secParam e.aux) sS)).QueriesSatisfy _
  rw [ProbOracleComp.sample_pure, pure_bind]
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr <|
    queriesSatisfy_liftAdversary_of_inv (sigmaZKSim cfg simComp e.secParam C)
      (fun s => ∀ e' x t, s.verifier = .opened e' x t → (encX x).length ≤ M (e.secParam, e.aux))
      _ _ (fun ⟨i, inp⟩ hpq => by fin_cases i <;> cases inp <;> first | exact hpq.1 | trivial)
      (fun nq s hnq hs => sigmaZKSim_handle_stmtBound cfg simComp _ e.secParam C nq hnq s hs)
      _ (hZ e.secParam e.aux) {} (fun _ _ _ h => nomatch h)

private theorem execCap_fzkMembership_sigmaZKSim_of_bounds (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (SB : SimBounds cfg simComp decX decW encT encE encZ)
    (C : Finset (Fin 2))
    (Zenv : Environment 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKRealQ W X T E Z) (SigmaZKRealR X T E Z))
    {M : ℕ × List Bool → ℕ} (hM : ComputableInPolyTime M (encProd encUnary encBits) encUnary)
    (hZ : ∀ κ z, (Zenv κ z).QueriesSatisfy (realExecPayloadPred encX encW encT encE (M (κ, z)))) :
    Computational.ExecCap (zkPartyPort decX decW) (zkBackPort decX)
      (sigmaZKRealNetPort decX decW decT decE decZ)
      (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp) C Zenv := by
  refine ⟨?_, protocolCap_fzkMembership_sigmaZKSim_of_queries cfg simComp decX decW C Zenv hM hZ⟩
  let party := zkPartyPort decX decW
  let idealN := zkIdealNetPort decX decW
  obtain ⟨pBound, hpPoly, hpLe⟩ := (WordInterface.net party).exists_polyBounded_reply_take (n := 2)
  obtain ⟨cP, dP, hcP⟩ := hpPoly.exists_le
  let s0Len := (encSimState SB.padK SB.ds encX encT encE encZ {}).length
  have _ : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin 2))) := .const C
  have hgr := computable_simBounds_growth SB (enc := encEnvParam)
    (fp := fun e => ⟨e.secParam, e.replyBound, C⟩)
    (fmw := fun e => M (e.secParam, e.aux)) (by realize_ppt) (by realize_ppt)
  let L (e : EnvParam) : ℕ :=
    cP * ((encPPTParam 2 ⟨e.secParam, e.replyBound, C⟩).length + 1) ^ dP +
      (s0Len + SB.growth ⟨e.secParam, e.replyBound, C⟩ (M (e.secParam, e.aux)))
  refine ⟨L, by realize_ppt [L], fun e _ oracle sO s0 hs0 => ?_⟩
  have hs0' : s0 = ({} : SigmaZKSimState X T E Z) := (PMF.mem_support_pure_iff _ _).mp hs0
  subst hs0'
  refine repliesFitOn_of_queriesSatisfy_inv
    (m := liftAdversary (sigmaZKSim cfg simComp e.secParam C)) oracle
    (realExecPayloadPred encX encW encT encE (M (e.secParam, e.aux)))
    (fun s => SimRel SB ⟨e.secParam, e.replyBound, C⟩ (M (e.secParam, e.aux)) {} s)
    (fun q s _ r s' _ hq hs hx => ?_) _ (hZ e.secParam e.aux) {} (SimRel.refl _ _ _ _) sO
  have hy := ProbOracleComp.mem_support_of_mem oracle hx
  rcases q with pq | nq
  · obtain ⟨w, hw⟩ := mem_support_lowerWith_liftAdversary_inl party idealN
      (sigmaZKSim cfg simComp e.secParam C) e.replyBound pq s hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    exact ⟨((hpLe ⟨e.secParam, e.replyBound, C⟩ pq w).trans (hcP _)).trans
      (Nat.le_add_right _ _), hs⟩
  · have hy' := (support_lowerWith_liftRightProgram (WordInterface.net party)
      (WordInterface.net idealN) e.replyBound
      (((sigmaZKSim cfg simComp e.secParam C).handle nq).run s)).subset hy
    obtain ⟨hrel, hlen⟩ := simStep_bounds decT decE decZ SB ⟨e.secParam, e.replyBound, C⟩
      (M (e.secParam, e.aux)) nq hq s (r, s') hy'
    exact ⟨(hlen.trans (length_encSimState_of_rel (hs.trans hrel))).trans
      (Nat.le_add_left _ _), hs.trans hrel⟩

private noncomputable def simBoundsOfLen {cfg : SigmaZKParams W X T E Z}
    {simComp : ℕ → X → E → ProbComp (T × Z)} (decX : Decoder encX) (decW : Decoder encW)
    {bCh bSim : ℕ → ℕ} (hbCh : Cslib.PolynomiallyBounded bCh)
    (hbSim : Cslib.PolynomiallyBounded bSim)
    (hCh : ∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support → (encE e).length ≤ bCh κ)
    (hSim : ∀ κ x e tz, tz ∈ (simComp κ x e).eval.support →
      (encT tz.1).length + (encZ tz.2).length ≤ bSim (κ + (encX x).length + (encE e).length)) :
    SimBounds cfg simComp decX decW encT encE encZ :=
  have hcc := Cslib.polynomiallyBounded_iff_le.mp hbCh
  have hcs := Cslib.polynomiallyBounded_iff_le.mp hbSim
  have hcx :=
    (zkIdealNetPort decX decW).replyDecoder.computableInPolyTime.polyBounded_length.exists_le
  { cc := hcc.choose, dc := hcc.choose_spec.choose
    hc := fun κ e he => (hCh κ e he).trans (hcc.choose_spec.choose_spec κ)
    cs := 2 * hcs.choose + 1, ds := hcs.choose_spec.choose
    hs := fun κ x e tz htz => by
      have h1 := (hSim κ x e tz htz).trans (hcs.choose_spec.choose_spec _)
      have hpow := Nat.pow_le_pow_left (show κ + (encX x).length + (encE e).length + 1 ≤
        (encProd encUnary (encProd encX encE) (κ, x, e)).length + 1 by enc_len)
        hcs.choose_spec.choose
      have hpos := Nat.one_le_pow hcs.choose_spec.choose
        ((encProd encUnary (encProd encX encE) (κ, x, e)).length + 1) (Nat.succ_pos _)
      have h2 := Nat.mul_le_mul_left (2 * hcs.choose) hpow
      have h3 : 2 * ((encT tz.1).length + (encZ tz.2).length) ≤
          2 * hcs.choose * (κ + (encX x).length + (encE e).length + 1) ^ hcs.choose_spec.choose :=
        (Nat.mul_assoc ..).symm ▸ Nat.mul_le_mul_left 2 h1
      rw [Nat.add_mul, Nat.one_mul]
      enc_len at hpos h2 ⊢
    cx := hcx.choose, dx := hcx.choose_spec.choose, hx := hcx.choose_spec.choose_spec }

/-- Ideal-side `Computational.ExecCap` for `sigmaZKSim cfg simComp` against
`(fzkMembership cfg.rel).toProtocol` from `PolynomiallyBounded` (not necessarily computable)
output-length bounds on `cfg.sampleChallenge` and `simComp` and a `HasPolyRequestCost` environment
(`#10521`). Requires neither `[Finite X]`, `SigmaZKParams.IsPPT` (not even verifier computability),
`SigmaZKSecurity`, `Environment.IsPPT`, nor `IdealFunctionality.IsPPT`. -/
theorem execCap_fzkMembership_sigmaZKSim_of_cost (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    {bCh bSim : ℕ → ℕ} (hbCh : Cslib.PolynomiallyBounded bCh)
    (hbSim : Cslib.PolynomiallyBounded bSim)
    (hCh : ∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support → (encE e).length ≤ bCh κ)
    (hSim : ∀ κ x e tz, tz ∈ (simComp κ x e).eval.support →
      (encT tz.1).length + (encZ tz.2).length ≤ bSim (κ + (encX x).length + (encE e).length))
    (C : Finset (Fin 2))
    (Zenv : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW)
          (sigmaZKRealNetPort decX decW decT decE decZ)).requestCost (Zenv κ z) (B (κ, z))) :
    Computational.ExecCap (zkPartyPort decX decW) (zkBackPort decX)
      (sigmaZKRealNetPort decX decW decT decE decZ)
      (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp) C Zenv := by
  obtain ⟨_, hB, hZ⟩ := hcost
  exact execCap_fzkMembership_sigmaZKSim_of_bounds cfg decX decW decT decE decZ
    (simBoundsOfLen decX decW hbCh hbSim hCh hSim) C Zenv hB fun κ z =>
      queriesSatisfy_realExec_of_cost decX decW decT decE decZ (hZ κ z)

/-- Ideal-side `Computational.ProtocolCap` for `(fzkMembership cfg.rel).toProtocol` with
`compSim (sigmaZKSim cfg simComp) A` under `SigmaZKSendsBounded` on `A` and `HasPolyRequestCost` on
`Zenv` (`#10521`). Requires neither `Adversary.IsPPT`, steadiness, `AdversaryRequestCostBounded`,
`SigmaZKParams.IsPPT`, `[Finite X]`, `Environment.IsPPT`, nor `IdealFunctionality.IsPPT` (only the
`SigmaZKNetQ.deliverCommit` statement component of `SigmaZKSendsBounded` is used). -/
theorem protocolCap_fzkMembership_compSim_sigmaZKSim {AdvQ AdvR : Type}
    (cfg : SigmaZKParams W X T E Z) [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hAsends : SigmaZKSendsBounded encX encT encE control A)
    (C : Finset (Fin 2)) (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) control).requestCost (Zenv κ z) (B (κ, z))) :
    Computational.ProtocolCap (zkPartyPort decX decW) (zkBackPort decX)
      (fzkMembership cfg.rel).toProtocol (compSim (sigmaZKSim cfg simComp) A) C Zenv := by
  obtain ⟨M, hM, hAZ⟩ := exists_payloadBound_absorbAdversary decX decW control hAsends C Zenv hcost
  dsimp only [Computational.ProtocolCap]
  rw [absorbAdversary_compSim]
  exact protocolCap_fzkMembership_sigmaZKSim_of_queries cfg simComp decX decW C _ hM hAZ

/-- Ideal-side `Computational.ExecCap` for `compSim (sigmaZKSim cfg simComp) A` against
`(fzkMembership cfg.rel).toProtocol` from `PolynomiallyBounded` (not necessarily computable)
output-length bounds on `cfg.sampleChallenge` and `simComp`, strict PPT and `SigmaZKSendsBounded`
on `A`, and `HasPolyRequestCost` on `Zenv`, via `Computational.adversaryCap_compSim_of_inv`
(`#10521`). Requires neither `SigmaZKParams.IsPPT` (not even verifier computability),
`AdversaryRequestCostBounded`, `SteadyAdversaryAdmissible`, `SigmaZKAdversaryAdmissible`,
`[Finite X]`, `SigmaZKSecurity`, `Environment.IsPPT`, nor `IdealFunctionality.IsPPT`. -/
theorem execCap_fzkMembership_compSim_sigmaZKSim_of_cost {AdvQ AdvR : Type}
    (cfg : SigmaZKParams W X T E Z) [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    {bCh bSim : ℕ → ℕ} (hbCh : Cslib.PolynomiallyBounded bCh)
    (hbSim : Cslib.PolynomiallyBounded bSim)
    (hCh : ∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support → (encE e).length ≤ bCh κ)
    (hSim : ∀ κ x e tz, tz ∈ (simComp κ x e).eval.support →
      (encT tz.1).length + (encZ tz.2).length ≤ bSim (κ + (encX x).length + (encE e).length))
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hA : A.IsPPT (sigmaZKRealNetPort decX decW decT decE decZ) control)
    (hAsends : SigmaZKSendsBounded encX encT encE control A)
    (C : Finset (Fin 2)) (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) control).requestCost (Zenv κ z) (B (κ, z))) :
    Computational.ExecCap (zkPartyPort decX decW) (zkBackPort decX) control
      (fzkMembership cfg.rel).toProtocol (compSim (sigmaZKSim cfg simComp) A) C Zenv := by
  refine ⟨?_, protocolCap_fzkMembership_compSim_sigmaZKSim cfg simComp decX decW control hAsends C
    Zenv hcost⟩
  obtain ⟨sendCap, hpoly, hsend⟩ := hAsends
  obtain ⟨cs, ds, hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  obtain ⟨B, hB, hZB⟩ := hcost
  let SB := simBoundsOfLen decX decW hbCh hbSim hCh hSim
  let M (e : EnvParam) := cs * (e.secParam + B (e.secParam, e.aux) + 1) ^ ds
  let s0Len := (encSimState SB.padK SB.ds encX encT encE encZ {}).length
  have _ : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin 2))) := .const C
  have hgr := computable_simBounds_growth SB (enc := encEnvParam)
    (fp := fun e => ⟨e.secParam, e.replyBound, C⟩) (fmw := M)
    (by realize_ppt) (by realize_ppt [M])
  refine Computational.adversaryCap_compSim_of_inv (zkPartyPort decX decW)
    (sigmaZKRealNetPort decX decW decT decE decZ) (zkIdealNetPort decX decW) control hA C Zenv
    hB hZB (fun e s => SimRel SB ⟨e.secParam, e.replyBound, C⟩ (M e) {} s)
    (fun e => queryPayloadPred encX encT encE (M e))
    (fun e => s0Len + SB.growth ⟨e.secParam, e.replyBound, C⟩ (M e)) (by realize_ppt)
    (fun e s hs => (PMF.mem_support_pure_iff _ _).mp hs ▸ SimRel.refl _ _ _ _)
    (fun e q s y hs hq hy => ?_) (fun e q s hq => ?_)
  · obtain ⟨hrel, hlen⟩ :=
      simStep_bounds decT decE decZ SB ⟨e.secParam, e.replyBound, C⟩ (M e) q hq s y hy
    exact ⟨hlen.trans (length_encSimState_of_rel (hs.trans hrel)), hs.trans hrel⟩
  · have hSM : sendCap (e.secParam + (control.query q).length) ≤ M e :=
      (hcs _).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
    refine (hsend e.secParam C q s).mono fun nq hnq => ?_
    rcases nq with _ | (_ | _ | ⟨_, _⟩ | _ | _) | (⟨_, _ | _ | _⟩ | _) <;> try trivial
    · exact ⟨hnq.1.trans hSM, hnq.2.trans hSM⟩
    · exact hnq.trans hSM

/-! ### Real-side `ProtocolCap` and `ExecCap` for `sigmaZKProtocol` -/

private def proverInv (cfg : SigmaZKParams W X T E Z)
    (encX : X ↪ List Bool) (encW : W ↪ List Bool) (encT : T ↪ List Bool) (encZ : Z ↪ List Bool)
    (κ M MT MZ : ℕ) : ZKProverState W X T (cfg.proto κ).State Z → Prop
  | .idle => True
  | .ready x w => cfg.rel w x ∧ (encX x).length ≤ M ∧ (encW w).length ≤ M
  | .sentCommit x w t st => cfg.rel w x ∧ (encX x).length ≤ M ∧ (encW w).length ≤ M ∧
      (encT t).length ≤ MT ∧ (t, st) ∈ (cfg.sampleCommit κ w x).eval.support
  | .sentResp x t z => (encX x).length ≤ M ∧ (encT t).length ≤ MT ∧ (encZ z).length ≤ MZ

private def verInv (encX : X ↪ List Bool) (M : ℕ) : ZKVerifierState X T E → Prop
  | .opened _ x _ | .done (some x) => (encX x).length ≤ M
  | _ => True

private def fcomInv (encE : E ↪ List Bool) (ME : ℕ) : ValComState E → Prop
  | .idle => True
  | .active e _ => (encE e).length ≤ ME

private def realStateInv (cfg : SigmaZKParams W X T E Z)
    (encX : X ↪ List Bool) (encW : W ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) (encZ : Z ↪ List Bool)
    (κ M ME MT MZ : ℕ) : RealState cfg κ → Prop
  | ((p, v), fc) => proverInv cfg encX encW encT encZ κ M MT MZ p ∧
      verInv encX M v ∧ fcomInv encE ME fc

private theorem valCom_stepRouted_bounds (decE : Decoder encE) (C : Finset (Fin 2)) {ME : ℕ}
    (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor) (fc : ValComState E)
    (hfc : fcomInv encE ME fc)
    (hrq : match rq with | .inl (_, .commit e) => (encE e).length ≤ ME | _ => True) :
    ((encSum (valComPartyPort decE).reply (valComBackPort decE).reply)
        (ValComState.stepRouted 1 C rq fc).1).length ≤ ME + 3 ∧
      fcomInv encE ME (ValComState.stepRouted 1 C rq fc).2 := by
  rcases rq with ⟨i, cx⟩ | bq <;> cases fc <;> (try cases cx) <;> (try cases bq) <;>
    simp only [ValComState.stepRouted, ValComState.stepInput, ValComState.stepBackdoor,
      ValComState.committed, ValComState.applyOpen, ValComState.applyDeliverCommit,
      ValComState.applyDeliverOpen, ValComState.receiverView, ValComState.backdoorView,
      fcomInv] at hfc hrq ⊢ <;> (try split_ifs) <;>
    simp only [encSum_inl, encSum_inr, List.length_cons, length_valComPartyPort_reply,
      length_valComBackPort_reply, and_true] <;> grind

private theorem ensureProver_bounds (cfg : SigmaZKParams W X T E Z) (κ : ℕ) {M ME MT MZ : ℕ}
    (hCom : ∀ w x ts, cfg.rel w x → (encX x).length ≤ M → (encW w).length ≤ M →
      ts ∈ (cfg.sampleCommit κ w x).eval.support → (encT ts.1).length ≤ MT)
    (hResp : ∀ w x ts e, cfg.rel w x → (encX x).length ≤ M → (encW w).length ≤ M →
      (encE e).length ≤ ME → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encZ ((cfg.proto κ).respond w x ts.2 e)).length ≤ MZ)
    {p : ZKProverState W X T (cfg.proto κ).State Z} {fc : ValComState E}
    (hp : proverInv cfg encX encW encT encZ κ M MT MZ p) (hfc : fcomInv encE ME fc) :
    (∀ mp ∈ (ensureProverCommitPMF cfg κ p fc).support,
        (∀ x t, mp.1 = some (x, t) → (encX x).length ≤ M ∧ (encT t).length ≤ MT) ∧
          proverInv cfg encX encW encT encZ κ M MT MZ mp.2) ∧
      (∀ z, (ensureProverRespVal cfg κ p fc).1 = some z → (encZ z).length ≤ MZ) ∧
      proverInv cfg encX encW encT encZ κ M MT MZ (ensureProverRespVal cfg κ p fc).2 := by
  refine ⟨fun mp hmp => ?_, ?_⟩
  · cases p <;> dsimp only [ensureProverCommitPMF] at hmp
    case ready x w =>
      cases hrv : fc.receiverView <;> simp only [hrv] at hmp <;>
        try exact (PMF.mem_support_pure_iff _ _).mp hmp ▸ ⟨by simp, hp⟩
      supp_cases hmp with ⟨⟨t, st⟩, hts, rfl⟩
      have ht := hCom w x (t, st) hp.1 hp.2.1 hp.2.2 hts
      exact ⟨by grind [proverInv], hp.1, hp.2.1, hp.2.2, ht, hts⟩
    all_goals exact (PMF.mem_support_pure_iff _ _).mp hmp ▸ ⟨by grind [proverInv], hp⟩
  · cases p <;> cases fc <;> dsimp only [ensureProverRespVal, ValComState.receiverView, proverInv,
      fcomInv] at hp hfc ⊢ <;> (try split_ifs) <;> grind

private theorem realStep_bounds (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (κ : ℕ) (C : Finset (Fin 2)) {M ME MT MZ : ℕ} (hMME : M ≤ ME)
    (hCh : ∀ e ∈ (cfg.sampleChallenge κ).eval.support, (encE e).length ≤ ME)
    (hCom : ∀ w x ts, cfg.rel w x → (encX x).length ≤ M → (encW w).length ≤ M →
      ts ∈ (cfg.sampleCommit κ w x).eval.support → (encT ts.1).length ≤ MT)
    (hResp : ∀ w x ts e, cfg.rel w x → (encX x).length ≤ M → (encW w).length ≤ M →
      (encE e).length ≤ ME → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encZ ((cfg.proto κ).respond w x ts.2 e)).length ≤ MZ)
    (q : ExecQ W X T E Z) (s : RealState cfg κ) (y : ExecSpec W X T E Z q × RealState cfg κ)
    (hq : realExecPayloadPred encX encW encT encE M q)
    (hs : realStateInv cfg encX encW encT encE encZ κ M ME MT MZ s)
    (hy : y ∈ (realStep cfg κ C q s).support) :
    ((WordInterface.exec (zkPartyPort decX decW)
        (sigmaZKRealNetPort decX decW decT decE decZ)).reply q y.1).length ≤
      2 * M + MT + MZ + ME + 6 ∧
      realStateInv cfg encX encW encT encE encZ κ M ME MT MZ y.2 := by
  rcases s with ⟨⟨p, v⟩, fc⟩
  obtain ⟨hp, hv, hfc⟩ := hs
  obtain ⟨hec, her1, her2⟩ := ensureProver_bounds cfg κ hCom hResp hp hfc
  have hopen : fcomInv encE ME fc.applyOpen := by cases fc <;> exact hfc
  have hout (r : SigmaZKNetR X T Z)
      (hr : ((sigmaZKNetPort decX decT decZ).reply r).length ≤ 2 * M + MT + MZ + 4) :
      ((sigmaZKRealNetPort decX decW decT decE decZ).reply (.inr (.inl r))).length ≤
        2 * M + MT + MZ + ME + 6 := by
    enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, WordPort.sum]
  have hparty (r : Option (ZKOutput X)) (hr : ∀ x, r = some (.verified x) → (encX x).length ≤ M) :
      ((zkPartyPort decX decW).reply r).length ≤ 2 * M + MT + MZ + ME + 6 :=
    (length_zkPartyPort_reply_le decX decW hr).trans (by omega)
  rcases q with ⟨i, inp⟩ | ⟨_, _⟩ | oq | rq
  · dsimp only [realStep, realStepOf] at hy
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
    · exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hparty none (by simp), hp, hv, hfc⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] at hy
      · cases inp <;> cases p <;> dsimp only at hy <;> (try split_ifs at hy) <;>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy <;>
          exact ⟨hparty none (by simp), by grind [proverInv, realExecPayloadPred], hv, hfc⟩
      · cases inp <;> rcases v with _ | _ | _ | (_ | _) <;>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy <;>
          exact ⟨hparty _ (by grind [verInv]), hp, hv, hfc⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨by simp [WordInterface.exec, WordInterface.sum, WordInterface.net, sigmaZKRealNetPort,
      WordPort.sum, zkPartyPort, WordPort.party, zkInputPort], hp, hv, hfc⟩
  · cases oq <;> dsimp only [realStep, realStepOf] at hy <;> split at hy <;>
      try exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hout _ (by simp), hp, hv, hfc⟩
    · cases v <;> try exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hout _ (by simp), hp, hv, hfc⟩
      supp_cases hy with ⟨e, he, rfl⟩
      exact ⟨hout .ack (by simp), hp, trivial, by cases fc <;> first | exact hCh e he | exact hfc⟩
    · supp_cases hy with ⟨mp, hmp, rfl⟩
      refine ⟨hout _ ?_, (hec mp hmp).2, hv, hfc⟩
      rcases hm : mp.1 with _ | ⟨x, t⟩ <;> simp only [length_sigmaZKNetPort_reply] <;> grind
    · cases v <;> try exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hout _ (by simp), hp, hv, hfc⟩
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] at hy
      · exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hout .ack (by simp), hp, hq.1, hopen⟩
      · supp_cases hy with ⟨mp, hmp, rfl⟩
        split_ifs <;> exact ⟨hout .ack (by simp), (hec mp hmp).2,
          by first | exact hq.1 | trivial, by first | exact hopen | exact hfc⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      refine ⟨hout _ ?_, her2, hv, hfc⟩
      rcases hm : (ensureProverRespVal cfg κ p fc).1 with _ | z <;>
        simp only [length_sigmaZKNetPort_reply] <;> grind
    · cases v <;> try exact (PMF.mem_support_pure_iff _ _).mp hy ▸ ⟨hout _ (by simp), hp, hv, hfc⟩
      dsimp only at hy
      split_ifs at hy <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy <;>
        exact ⟨hout .ack (by simp), by grind, by grind [verInv], hfc⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    obtain ⟨hvl, hfc'⟩ := valCom_stepRouted_bounds decE C rq fc hfc
      (by rcases rq with ⟨_, _ | _ | _⟩ | _ <;> first | exact hq.trans hMME | trivial)
    exact ⟨by enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
      sigmaZKRealNetPort, sigmaZKRawNetPort, WordPort.sum], hp, hv, hfc'⟩

/-- Real-side `Computational.ProtocolCap` for `sigmaZKProtocol cfg` from `PolynomiallyBounded`
(not necessarily computable) output-length bounds on `cfg.sampleChallenge`, `cfg.sampleCommit`, and
`SigmaProtocol.respond` (the latter two only on valid pairs `cfg.rel w x`), `SigmaZKSendsBounded` on
`A`, and `HasPolyRequestCost` on `Zenv` (`#10521`). Requires neither `Protocol.IsPPT`,
`SigmaZKParams.IsPPT`, `Adversary.IsPPT`, steadiness, `AdversaryRequestCostBounded`,
`Environment.IsPPT`, nor `[Finite X]`. -/
theorem protocolCap_sigmaZKProtocol_of_len {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    {bCh bCom bResp : ℕ → ℕ} (hbCh : Cslib.PolynomiallyBounded bCh)
    (hbCom : Cslib.PolynomiallyBounded bCom) (hbResp : Cslib.PolynomiallyBounded bResp)
    (hCh : ∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support → (encE e).length ≤ bCh κ)
    (hCom : ∀ κ w x ts, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encT ts.1).length ≤ bCom (κ + (encW w).length + (encX x).length))
    (hResp : ∀ κ w x ts e, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encZ ((cfg.proto κ).respond w x ts.2 e)).length ≤
        bResp (κ + (encW w).length + (encX x).length + (encE e).length))
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hAsends : SigmaZKSendsBounded encX encT encE control A)
    (C : Finset (Fin 2)) (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) control).requestCost (Zenv κ z) (B (κ, z))) :
    Computational.ProtocolCap (zkPartyPort decX decW) (sigmaZKRawNetPort decX decT decE decZ)
      (sigmaZKProtocol cfg) A C Zenv := by
  obtain ⟨cE, dE, hcE⟩ := Cslib.polynomiallyBounded_iff_le.mp hbCh
  obtain ⟨cT, dT, hcT⟩ := Cslib.polynomiallyBounded_iff_le.mp hbCom
  obtain ⟨cZ, dZ, hcZ⟩ := Cslib.polynomiallyBounded_iff_le.mp hbResp
  obtain ⟨M, hM, hAZ⟩ := exists_payloadBound_absorbAdversary decX decW control hAsends C Zenv hcost
  let ME (e : EnvParam) := max (M (e.secParam, e.aux)) (cE * (e.secParam + 1) ^ dE)
  let MT (e : EnvParam) := cT * (e.secParam + 2 * M (e.secParam, e.aux) + 1) ^ dT
  let MZ (e : EnvParam) := cZ * (e.secParam + 2 * M (e.secParam, e.aux) + ME e + 1) ^ dZ
  let L (e : EnvParam) := 2 * M (e.secParam, e.aux) + MT e + MZ e + ME e + 6
  refine ⟨L, by realize_ppt [L, MZ, MT, ME], fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl : s0 = (((.idle, .idle), .idle) : RealState cfg e.secParam) :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  refine repliesFitOn_of_queriesSatisfy_inv
    (m := corruptRouter C (sigmaZKProtocol cfg e.secParam C)) oracle
    (realExecPayloadPred encX encW encT encE (M (e.secParam, e.aux)))
    (realStateInv cfg encX encW encT encE encZ e.secParam (M (e.secParam, e.aux)) (ME e) (MT e)
      (MZ e)) (fun q s _ r s' _ hq hs hx => ?_) _ (hAZ e.secParam e.aux)
    ((.idle, .idle), .idle) ⟨trivial, trivial, trivial⟩ sO
  rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨_, _⟩, hy, heq⟩
  cases heq
  refine realStep_bounds cfg decX decW decT decE decZ e.secParam C (ME := ME e) (le_max_left _ _)
    (fun ch hch => ((hCh _ ch hch).trans (hcE _)).trans (le_max_right _ _))
    (fun w x ts hR hx hw hts => ((hCom _ w x ts hR hts).trans (hcT _)).trans
      (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by omega) dT)))
    (fun w x ts ch hR hx hw hch hts => ((hResp _ w x ts ch hR hts).trans (hcZ _)).trans
      (Nat.mul_le_mul_left cZ (Nat.pow_le_pow_left (by omega) dZ))) q s (r, s') hq hs ?_
  exact (closeEval_sigmaZKProtocol_handle cfg e.secParam C q s).subst
    (motive := ((r, s') ∈ ·.support)) hy

/-- Real-side `Computational.ExecCap` for `sigmaZKProtocol cfg` from `PolynomiallyBounded`
output-length bounds on `cfg`, strict PPT and `SigmaZKSendsBounded` on `A`, and
`HasPolyRequestCost` on `Zenv` (`#10521`). Requires neither `Protocol.IsPPT`,
`SigmaZKParams.IsPPT`, steadiness, `AdversaryRequestCostBounded`, `Environment.IsPPT`, nor
`[Finite X]`. -/
theorem execCap_sigmaZKProtocol_of_len {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    {bCh bCom bResp : ℕ → ℕ} (hbCh : Cslib.PolynomiallyBounded bCh)
    (hbCom : Cslib.PolynomiallyBounded bCom) (hbResp : Cslib.PolynomiallyBounded bResp)
    (hCh : ∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support → (encE e).length ≤ bCh κ)
    (hCom : ∀ κ w x ts, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encT ts.1).length ≤ bCom (κ + (encW w).length + (encX x).length))
    (hResp : ∀ κ w x ts e, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
      (encZ ((cfg.proto κ).respond w x ts.2 e)).length ≤
        bResp (κ + (encW w).length + (encX x).length + (encE e).length))
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hA : A.IsPPT (sigmaZKRealNetPort decX decW decT decE decZ) control)
    (hAsends : SigmaZKSendsBounded encX encT encE control A)
    (C : Finset (Fin 2)) (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) control).requestCost (Zenv κ z) (B (κ, z))) :
    Computational.ExecCap (zkPartyPort decX decW) (sigmaZKRawNetPort decX decT decE decZ)
      control (sigmaZKProtocol cfg) A C Zenv :=
  ⟨(hA.liftAdversary (party := zkPartyPort decX decW)).replyCapOn_of_cost C Zenv hcost,
    protocolCap_sigmaZKProtocol_of_len cfg decX decW decT decE decZ control hbCh hbCom hbResp
      hCh hCom hResp hAsends C Zenv hcost⟩

/-! ### `Profile.execCut` witnesses, emulation, and parallel repetition -/

/-- Direct `Computational.Profile.execCut`-hardened witness pairing `dummyAdversary` with
`sigmaZKSim cfg simComp` (no `[Finite X]`, independent of `C`, quantifying over every static
corruption set `C : Finset (Fin 2)`, strict-PPT `HasPolyRequestCost` environment, and strict-PPT
sampler).

Library construction (not the cited theorem; `#10521`, `#5293`, `#8377`): scoped to pull-based
local ports (not ITM UC [CanettiFischlin2001] / [Canetti2020]); `HasPolyRequestCost` on the
environment; language-membership `fzkMembership` without straight-line witness extraction; built-in
authenticated `0 → 1` channel in `sigmaZKHybrid`; ideal `fcomVal 1 E`; and weak emulation
(honest-run completeness proved separately in `eval_exec_sigmaZKHonestEnv`). -/
theorem sigmaZK_execCut_dummy_witness (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hsec : SigmaZKSecurity cfg simComp δ α) (hδ : Negligible δ) (hα : Negligible α) :
    Computational.Witness (zkPartyPort decX decW)
      (sigmaZKRealNetPort decX decW decT decE decZ)
      (sigmaZKExecCutSource decX decW decT decE decZ
        (sigmaZKRealNetPort decX decW decT decE decZ))
      (sigmaZKExecCutTarget decX decW
        (sigmaZKRealNetPort decX decW decT decE decZ) cfg.rel)
      (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 _ _) (sigmaZKSim cfg simComp) :=
  (sigmaZKDummyWitness cfg decX decW decT decE decZ hppt hsec hδ hα).mono id
    (fun _ _ hZ => ⟨hZ.1, trivial⟩) fun C Zenv ⟨hZppt, _, hB, hZcost⟩ _ =>
      ⟨hZppt, execCap_fzkMembership_sigmaZKSim_of_bounds cfg decX decW decT decE decZ
        (SimBounds.ofIsPPT decX decW hppt.sampleChallenge hppt.sim_isPPTOn) C Zenv hB fun κ z =>
          queriesSatisfy_realExec_of_cost decX decW decT decE decZ (hZcost κ z)⟩

/-- For any `sigmaZKExecCutSource`-eligible real adversary `A` (`Adversary.IsPPT` and
`SigmaZKAdversaryAdmissible`), constructs the `Computational.Profile.execCut`-hardened witness
pairing `A` with `compSim (sigmaZKSim cfg simComp) A` (no `[Finite X]`, independent of `C`),
carrying full ideal-side `Computational.ExecCap` into `sigmaZKExecCutTarget`.

Library construction (not the cited theorem; `#10521`, `#5293`, `#8377`): scoped to pull-based
local ports (not ITM UC [CanettiFischlin2001] / [Canetti2020]); `SigmaZKAdversaryAdmissible` on `A`
(no `AdversaryRequestCostBounded` required on `A`); `HasPolyRequestCost` on the environment;
language-membership `fzkMembership` without straight-line witness extraction; built-in
authenticated `0 → 1` channel in `sigmaZKHybrid`; ideal `fcomVal 1 E`; and weak emulation
(honest-run completeness proved separately in `eval_exec_sigmaZKHonestEnv`). -/
theorem sigmaZK_execCut_witness {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hsec : SigmaZKSecurity cfg simComp δ α) (hδ : Negligible δ) (hα : Negligible α)
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
    (hA : (sigmaZKExecCutSource decX decW decT decE decZ control).Eligible control A) :
    Computational.Witness (zkPartyPort decX decW) control
      (sigmaZKExecCutSource decX decW decT decE decZ control)
      (sigmaZKExecCutTarget decX decW control cfg.rel)
      (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      A (compSim (sigmaZKSim cfg simComp) A) :=
  (sigmaZKWitness cfg decX decW decT decE decZ control hppt hsec hδ hα A hA).mono id
    (fun _ _ hZ => ⟨hZ.1, trivial⟩) fun C Zenv hZ _ =>
      ⟨hZ.1,
        ((isPPT_compSim_sigmaZKSim cfg simComp decX decW decT decE decZ hppt hA.2).liftAdversary
          (party := zkPartyPort decX decW)).replyCapOn_of_cost C Zenv hZ.2,
        protocolCap_fzkMembership_compSim_sigmaZKSim cfg simComp decX decW control
          hA.2.sendsBounded C Zenv hZ.2⟩

/-- `Computational.Profile.execCut`-hardened uniform strict-PPT `Computational.EmulatesOn` of
`(fzkMembership cfg.rel).toProtocol` by `sigmaZKProtocol cfg` from `sigmaZKExecCutSource` to
`sigmaZKExecCutTarget` (`#10521`, `#5293`, `#8377`; no `[Finite X]`, quantifier order
`∀ A ∃ S ∀ C ∀ Z ∀ draw` with `S = compSim (sigmaZKSim cfg simComp) A` independent of `C`).

Library construction (not the cited theorem; `#10521`, `#5293`, `#8377`): same scope caveats as
`sigmaZK_execCut_witness` (pull-based local ports, not ITM UC [CanettiFischlin2001] /
[Canetti2020]; `SigmaZKAdversaryAdmissible` on `A`; `HasPolyRequestCost` on the environment;
language-membership `fzkMembership`; built-in authenticated `0 → 1` channel; ideal `fcomVal 1 E`;
weak emulation). Unlike `sigmaZK_emulatesOn_admissible`, `sigmaZKExecCutTarget` enforces full
ideal-side `Computational.ExecCap`. -/
theorem sigmaZK_emulatesOn_execCut_admissible {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hsec : SigmaZKSecurity cfg simComp δ α) (hδ : Negligible δ) (hα : Negligible α) :
    Computational.EmulatesOn (zkPartyPort decX decW) control
      (sigmaZKExecCutSource decX decW decT decE decZ control)
      (sigmaZKExecCutTarget decX decW control cfg.rel)
      (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol :=
  fun _ hA => ⟨_, sigmaZK_execCut_witness cfg decX decW decT decE decZ control hppt hsec hδ hα _ hA⟩

/-- `Computational.Profile.execCut`-hardened counterpart of
`sigmaZK_listRepetition_emulatesOn_admissible`: uniform strict-PPT `Computational.EmulatesOn` of
`(fzkMembership R).toProtocol` by `(κ + 1)`-fold parallel repetition
`listRepetitionParams R P sampleCommit` from `sigmaZKExecCutSource` to `sigmaZKExecCutTarget`
(`#10521`, `#5293`, `#8377`; no `[Finite X]`).

Library construction (not the cited theorem): applies to any fixed 2-special-sound,
perfect-special-HVZK `SigmaProtocol` with `2 ≤ Fintype.card E` and fair-coin-PPT uniform challenges
over `E`, with the same scope caveats as `sigmaZK_emulatesOn_execCut_admissible` (honest-run
completeness proved separately in `eval_exec_sigmaZKHonestEnv_listRepetition`). -/
theorem sigmaZK_listRepetition_emulatesOn_execCut_admissible {AdvQ AdvR : Type}
    [Nonempty W] [Fintype E] [Nonempty E] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (hcard : 2 ≤ Fintype.card E)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hver : SigmaProtocol.EfficientVerifier (fun _ : ℕ => P)
      (sigmaZKEncoding encX encT encE encZ))
    (hch : IsPPTOn encUnary encE fun _ => ProbComp.uniform E)
    (hsimPPT : SigmaProtocol.Simulator.IsPPT
      (sigmaZKEncoding encX encT encE encZ) (fun _ => simComp))
    (hcom : P.CommitRealizedBy sampleCommit)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    Computational.EmulatesOn (zkPartyPort decX decW) control
      (sigmaZKExecCutSource decX decW (Decoder.list decT) (Decoder.list decE) (Decoder.list decZ)
        control)
      (sigmaZKExecCutTarget decX decW control R)
      (sigmaZKProtocol (listRepetitionParams R P sampleCommit))
      (fzkMembership R).toProtocol := by
  let e₀ : E := Classical.arbitrary E
  exact sigmaZK_emulatesOn_execCut_admissible (listRepetitionParams R P sampleCommit)
    decX decW (Decoder.list decT) (Decoder.list decE) (Decoder.list decZ) control
    (listRepetitionParams_isPPT P e₀ sampleCommit simComp hver hch hsimPPT)
    (sigmaZKSecurity_listRepetition P e₀ sampleCommit simComp hcom hsound hhvzk hsim)
    negligible_zero
    ((negligible_geometric
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < Fintype.card E)))).shift 1)

/-! ### Closed untruncated ideal and real execution PPT -/

/-- Direct dummy-simulator closed strict-PPT output law: for every strict-PPT, `HasPolyRequestCost`
environment `Zenv`, the output law (`ProbComp.eval`) of the untruncated ideal execution of
`(fzkMembership cfg.rel).toProtocol` with `sigmaZKSim cfg simComp` is realized by one uniform closed
strict-PPT machine in `(1^κ, z)` via `isPPT_exec_of_reachable`, given `Protocol.IsPPT` for
`(fzkMembership cfg.rel).toProtocol` (no `[Finite X]`, `SigmaZKSecurity`, or `Negligible`;
`#10521`, `#5293`, `#8377`, not ITM UC [CanettiFischlin2001] / [Canetti2020]). -/
theorem isPPT_ideal_exec_sigmaZK_dummy_execCut (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hF : (fzkMembership cfg.rel).toProtocol.IsPPT (zkPartyPort decX decW) (zkBackPort decX))
    (C : Finset (Fin 2))
    {Zenv : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z))}
    (hZ : Zenv.IsPPT (zkPartyPort decX decW) (sigmaZKRealNetPort decX decW decT decE decZ))
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW)
          (sigmaZKRealNetPort decX decW decT decE decZ)).requestCost (Zenv κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fzkMembership cfg.rel).toProtocol
      (sigmaZKSim cfg simComp) C Zenv κ z) := by
  obtain ⟨B, hB, hZcost⟩ := hcost
  have hcap := execCap_fzkMembership_sigmaZKSim_of_bounds cfg decX decW decT decE decZ
    (SimBounds.ofIsPPT decX decW hppt.sampleChallenge hppt.sim_isPPTOn) C Zenv hB fun κ z =>
      queriesSatisfy_realExec_of_cost decX decW decT decE decZ (hZcost κ z)
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (zkInputPort decX decW)) hF
    (sigmaZKSim_isPPT cfg simComp decX decW decT decE decZ hppt) hZ C hcap.1 hcap.2

/-- Closed strict-PPT ideal execution output law without steadiness or
`AdversaryRequestCostBounded`: for every strict-PPT adversary `A` satisfying `SigmaZKSendsBounded`
(in particular, every `SigmaZKAdversaryAdmissible` adversary via
`SigmaZKAdversaryAdmissible.sendsBounded` and every `AdversaryRequestCostBounded` adversary via
`sigmaZKSendsBounded_of_requestCostBounded`) and every strict-PPT, `HasPolyRequestCost` environment
`Zenv`, the output law (`ProbComp.eval`) of the
untruncated ideal execution of `(fzkMembership cfg.rel).toProtocol` with
`compSim (sigmaZKSim cfg simComp) A` is realized by one uniform closed strict-PPT machine in
`(1^κ, z)`, given `Protocol.IsPPT` for `(fzkMembership cfg.rel).toProtocol` (see
`fzkMembership_isPPT`).

Proved by absorbing `A` into `Zenv` via `exec_compSim` and
`Environment.IsPPT.absorbAdversary_of_reachable`, so `compSim (sigmaZKSim cfg simComp) A` itself
need not be certified strict PPT and no `SteadyAdversaryAdmissible`, `SigmaZKAdversaryAdmissible`,
`AdversaryRequestCostBounded`, `[Finite X]`, `SigmaZKSecurity`, or `Negligible` assumption is
needed (`#10521`, `#5293`, `#8377`; fixed `(cfg, simComp, control, A, C, Zenv)`, not ITM UC
[CanettiFischlin2001] / [Canetti2020]). -/
theorem isPPT_ideal_exec_sigmaZK_execCut {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)}
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hppt : cfg.IsPPT simComp encX encT encE encZ)
    (hF : (fzkMembership cfg.rel).toProtocol.IsPPT (zkPartyPort decX decW) (zkBackPort decX))
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hA : A.IsPPT (sigmaZKRealNetPort decX decW decT decE decZ) control)
    (hAsends : SigmaZKSendsBounded encX encT encE control A)
    (C : Finset (Fin 2)) {Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR}
    (hZ : Zenv.IsPPT (zkPartyPort decX decW) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) control).requestCost (Zenv κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fzkMembership cfg.rel).toProtocol
      (compSim (sigmaZKSim cfg simComp) A) C Zenv κ z) := by
  have hAZ := hZ.absorbAdversary_of_reachable hA C
    ((hA.liftAdversary (party := zkPartyPort decX decW)).replyCapOn_of_cost C Zenv hcost)
  obtain ⟨M, hM, hAZq⟩ := exists_payloadBound_absorbAdversary decX decW control hAsends C Zenv hcost
  have hcap := execCap_fzkMembership_sigmaZKSim_of_bounds cfg decX decW decT decE decZ
    (SimBounds.ofIsPPT decX decW hppt.sampleChallenge hppt.sim_isPPTOn) C
    (absorbAdversary C A Zenv) hM hAZq
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (zkInputPort decX decW)) hF
    (sigmaZKSim_isPPT cfg simComp decX decW decT decE decZ hppt) hAZ C hcap.1 hcap.2).congr
    fun κ z => by rw [exec_compSim]

private theorem sigmaZK_prover_bounds_of_trace (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) {B : ℕ → ℕ} {κ Q : ℕ}
    {P : ℕ → RealState cfg κ → Prop} (p0 : P 0 ((.idle, .idle), .idle))
    (go : ∀ j (q : ExecQ W X T E Z) s r s', P j s →
      ((WordInterface.protocol (zkPartyPort decX decW)
        (sigmaZKRealNetPort decX decW decT decE decZ)).request q).length ≤ Q →
      (r, s') ∈ (realStep cfg κ {1} q s).support →
      ((WordInterface.protocol (zkPartyPort decX decW)
        (sigmaZKRealNetPort decX decW decT decE decZ)).reply q r).length ≤ B (j + 1) ∧ P (j + 1) s')
    {w : W} {x : X} {ts : T × (cfg.proto κ).State} {e : E} (hR : cfg.rel w x)
    (hts : ts ∈ (cfg.sampleCommit κ w x).eval.support)
    (hQ : 2 * (encX x).length + (encW w).length + 2 * (encFinEnum (Fin 2) 0).length +
        2 * (encFinEnum (Fin 2) 1).length + (encE e).length + 12 ≤ Q)
    (hQc : ∀ q : ExecQ W X T E Z,
      q = .inr (.inr (.inr (.inr .deliverCommit))) ∨ q = .inr (.inr (.inr (.inr .deliverOpen))) ∨
      q = .inr (.inr (.inl .readCommit)) ∨ q = .inr (.inr (.inl .readResp)) ∨
      q = .inr (.inr (.inr (.inl (1, .openCom)))) →
      ((WordInterface.protocol (zkPartyPort decX decW)
        (sigmaZKRealNetPort decX decW decT decE decZ)).request q).length ≤ Q) :
    (encT ts.1).length ≤ B 4 ∧ (encZ ((cfg.proto κ).respond w x ts.2 e)).length ≤ B 7 := by
  let z := (cfg.proto κ).respond w x ts.2 e
  have hqP : ((zkPartyPort decX decW).query (0, .prove x w)).length ≤ Q := by
    enc_len [zkPartyPort, WordPort.party, zkInputPort, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Cslib.Encoding.encOption_some]
  have hqC : ((sigmaZKRealNetPort decX decW decT decE decZ).query
      (.inr (.inr (.inl (1, .commit e))))).length ≤ Q := by
    enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, valComNetPort, valComPartyPort,
      valComInputPort, WordPort.sum, WordPort.party, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, ValComInput.equivSum]
  have p1 := (go 0 (.inl (0, .prove x w)) _ none ((.ready x w, .idle), .idle) p0 hqP
    (by simp [sigma_zk_simps, hR])).2
  have p2 := (go 1 (.inr (.inr (.inr (.inl (1, .commit e))))) _ (.inr (.inr (.inl none)))
    ((.ready x w, .idle), .committed e false) p1 hqC
    (by simp [sigma_zk_simps, ValComState.stepRouted, ValComState.stepInput])).2
  have p3 := (go 2 (.inr (.inr (.inr (.inr .deliverCommit)))) _ (.inr (.inr (.inr none)))
    ((.ready x w, .idle), .committed e true) p2 (hQc _ (.inl rfl))
    (by simp [sigma_zk_simps, ValComState.stepRouted, ValComState.stepBackdoor,
      ValComState.applyDeliverCommit, ValComState.committed])).2
  have p4 := go 3 (.inr (.inr (.inl .readCommit))) _ (.inr (.inl (.commitMsg (some (x, ts.1)))))
    ((.sentCommit x w ts.1 ts.2, .idle), .committed e true) p3 (hQc _ (.inr (.inr (.inl rfl))))
    (by simpa [sigma_zk_simps, ensureProverCommitPMF, ValComState.receiverView,
      ValComState.committed] using hts)
  have p5 := (go 4 (.inr (.inr (.inr (.inl (1, .openCom))))) _ (.inr (.inr (.inl none)))
    ((.sentCommit x w ts.1 ts.2, .idle), .opened e true) p4.2
    (hQc _ (.inr (.inr (.inr (.inr rfl)))))
    (by simp [sigma_zk_simps, ValComState.stepRouted, ValComState.stepInput,
      ValComState.applyOpen, ValComState.committed, ValComState.opened])).2
  have p6 := (go 5 (.inr (.inr (.inr (.inr .deliverOpen)))) _ (.inr (.inr (.inr none)))
    ((.sentCommit x w ts.1 ts.2, .idle), .active e ⟨true, true, true⟩) p5 (hQc _ (.inr (.inl rfl)))
    (by simp [sigma_zk_simps, ValComState.stepRouted, ValComState.stepBackdoor,
      ValComState.applyDeliverOpen, ValComState.opened])).2
  have p7 := (go 6 (.inr (.inr (.inl .readResp))) _ (.inr (.inl (.respMsg (some z))))
    ((.sentResp x ts.1 z, .idle), .active e ⟨true, true, true⟩) p6
    (hQc _ (.inr (.inr (.inr (.inl rfl)))))
    (by simp [sigma_zk_simps, ensureProverRespVal, ValComState.receiverView, z])).1
  have hrt : (encT ts.1).length ≤ ((sigmaZKRealNetPort decX decW decT decE decZ).reply
      (.inr (.inl (.commitMsg (some (x, ts.1)))))).length := by
    enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, WordPort.sum, length_sigmaZKNetPort_reply]
  have hrz : (encZ z).length ≤ ((sigmaZKRealNetPort decX decW decT decE decZ).reply
      (.inr (.inl (.respMsg (some z))))).length := by
    enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, WordPort.sum, length_sigmaZKNetPort_reply]
  exact ⟨hrt.trans p4.1, hrz.trans p7⟩

private theorem exists_sigmaZK_len_bounds_of_isPPT (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ)
    (hπ : (sigmaZKProtocol cfg).IsPPT (zkPartyPort decX decW)
      (sigmaZKRawNetPort decX decT decE decZ)) :
    ∃ bCh bCom bResp : ℕ → ℕ,
      Cslib.PolynomiallyBounded bCh ∧ Cslib.PolynomiallyBounded bCom ∧
      Cslib.PolynomiallyBounded bResp ∧
      (∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support → (encE e).length ≤ bCh κ) ∧
      (∀ κ w x ts, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
        (encT ts.1).length ≤ bCom (κ + (encW w).length + (encX x).length)) ∧
      (∀ κ w x ts e, cfg.rel w x → ts ∈ (cfg.sampleCommit κ w x).eval.support →
        (encZ ((cfg.proto κ).respond w x ts.2 e)).length ≤
          bResp (κ + (encW w).length + (encX x).length + (encE e).length)) := by
  let qDel0 : ExecQ W X T E Z :=
    .inr (.inr (.inl (.deliverCommit (decX.decode []) (decT.decode []))))
  let rlen (q : ExecQ W X T E Z) := ((WordInterface.protocol (zkPartyPort decX decW)
    (sigmaZKRealNetPort decX decW decT decE decZ)).request q).length
  let c0 := rlen (.inr (.inr (.inl .initChallenge))) +
    rlen (.inr (.inr (.inr (.inr .deliverCommit)))) +
    rlen (.inr (.inr (.inr (.inr .deliverOpen)))) + rlen (.inr (.inr (.inr (.inr .query)))) +
    rlen (.inr (.inr (.inl .readCommit))) + rlen (.inr (.inr (.inl .readResp))) +
    rlen (.inr (.inr (.inr (.inl (1, .openCom))))) + rlen qDel0 + (encE (decE.decode [])).length +
    2 * (encFinEnum (Fin 2) 0).length + 2 * (encFinEnum (Fin 2) 1).length + 12
  obtain ⟨B, hpoly, htr⟩ := hπ.exists_step_poly_bounds
    (WordPort.computable_partyIndex (zkInputPort decX decW)) c0
  have hCR {κ n : ℕ} {w : W} {x : X} {ts : T × (cfg.proto κ).State} {e : E}
      (hn : 2 * (encX x).length + (encW w).length + (encE e).length ≤
        2 * n + (encE (decE.decode [])).length)
      (hκ : κ ≤ n) (hR : cfg.rel w x) (hts : ts ∈ (cfg.sampleCommit κ w x).eval.support) :
      (encT ts.1).length ≤ B 4 n ∧ (encZ ((cfg.proto κ).respond w x ts.2 e)).length ≤ B 7 n := by
    obtain ⟨_, hp0, go⟩ := htr κ n {1} hκ
    exact sigmaZK_prover_bounds_of_trace cfg decX decW decT decE decZ (B := fun j => B j n)
      (hp0 _ ((PMF.mem_support_pure_iff _ _).mpr rfl))
      (fun j q s r s' hs hq hy => go j q s r s' hs hq
        ((closeEval_sigmaZKProtocol_handle cfg κ {1} q s).symm ▸ hy))
      hR hts (by omega) fun _ h => by
        rcases h with rfl | rfl | rfl | rfl | rfl <;> exact show rlen _ ≤ _ by omega
  refine ⟨B 3, B 4, B 7, hpoly 3, hpoly 4, hpoly 7, fun κ e he => ?_,
    fun _ _ _ _ hR hts => (hCR (e := decE.decode []) (by omega) (by omega) hR hts).1,
    fun _ _ _ _ _ hR hts => (hCR (by omega) (by omega) hR hts).2⟩
  obtain ⟨_, hp0, go⟩ := htr κ κ {0} le_rfl
  let g j (q : ExecQ W X T E Z) s (r : ExecSpec W X T E Z q) s' hs hq
      (hy : (r, s') ∈ (realStep cfg κ {0} q s).support) :=
    go j q s r s' hs hq ((closeEval_sigmaZKProtocol_handle cfg κ {0} q s).symm ▸ hy)
  have p1 := (g 0 (.inr (.inr (.inl .initChallenge))) _ (.inr (.inl .ack))
    ((.idle, .committed e), .committed e false) (hp0 _ ((PMF.mem_support_pure_iff _ _).mpr rfl))
    (show rlen _ ≤ _ by omega) (by simpa [sigma_zk_simps, ValComState.stepInput] using he)).2
  have p2 := (g 1 qDel0 _ (.inr (.inl .ack))
    ((.idle, .opened e (decX.decode []) (decT.decode [])), .opened e false) p1
    (show rlen _ ≤ _ by omega) (by simp [sigma_zk_simps, qDel0, ValComState.applyOpen,
      ValComState.committed, ValComState.opened])).2
  have p3 := (g 2 (.inr (.inr (.inr (.inr .query)))) _ (.inr (.inr (.inr (some (.opened e)))))
    ((.idle, .opened e (decX.decode []) (decT.decode [])), .opened e false) p2
    (show rlen _ ≤ _ by omega) (by simp [sigma_zk_simps, ValComState.stepRouted,
      ValComState.stepBackdoor, ValComState.backdoorView, ValComState.opened])).1
  have hre : (encE e).length ≤ ((sigmaZKRealNetPort decX decW decT decE decZ).reply
      (.inr (.inr (.inr (some (.opened e)))))).length := by
    enc_len [sigmaZKRealNetPort, sigmaZKRawNetPort, valComNetPort, WordPort.sum,
      length_valComBackPort_reply]
  exact hre.trans p3

/-- Closed strict-PPT real execution output law for `sigmaZKProtocol cfg` without steadiness,
`AdversaryRequestCostBounded`, or separate output-length bounds: given `Protocol.IsPPT` for
`sigmaZKProtocol cfg`, strict PPT and `SigmaZKSendsBounded` on `A`, and strict PPT and
`HasPolyRequestCost` on `Zenv`, derives the polynomial challenge, commitment, and response
output-length bounds directly from `hπ` along constant-depth `realStep` traces (using the total
decoders `decX.decode []`, `decT.decode []`, and `decE.decode []`), then applies
`execCap_sigmaZKProtocol_of_len` and `isPPT_exec_of_reachable` (`#10521`, `#5293`, `#8377`; fixed
`(cfg, control, A, C, Zenv)`, ideal `fcomVal 1 E`, not ITM UC [CanettiFischlin2001] /
[Canetti2020]). -/
theorem isPPT_real_exec_sigmaZK_execCut {AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
    [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
    (decE : Decoder encE) (decZ : Decoder encZ) (control : WordPort AdvQ AdvR)
    (hπ : (sigmaZKProtocol cfg).IsPPT (zkPartyPort decX decW)
      (sigmaZKRawNetPort decX decT decE decZ))
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    (hA : A.IsPPT (sigmaZKRealNetPort decX decW decT decE decZ) control)
    (hAsends : SigmaZKSendsBounded encX encT encE control A)
    (C : Finset (Fin 2)) {Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR}
    (hZ : Zenv.IsPPT (zkPartyPort decX decW) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (zkPartyPort decX decW) control).requestCost (Zenv κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (sigmaZKProtocol cfg) A C Zenv κ z) := by
  obtain ⟨_, _, _, hbCh, hbCom, hbResp, hCh, hCom, hResp⟩ :=
    exists_sigmaZK_len_bounds_of_isPPT cfg decX decW decT decE decZ hπ
  have cap := execCap_sigmaZKProtocol_of_len cfg decX decW decT decE decZ control hbCh hbCom hbResp
    hCh hCom hResp hA hAsends C Zenv hcost
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (zkInputPort decX decW)) hπ hA hZ C
    cap.1 cap.2

end ExecCut

end Cslib.Crypto.Protocols.UC

end
