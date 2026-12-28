/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Emulation for Two-Party Malicious GMW over Bit OT

`AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocolOfBitOT wIn wOut C`
directly over 1-out-of-2 bit OT `fot Bool` (including `(fot Bool).embedPair 1 0 _`) into the
uncapped target `maliciousGMWAuthTarget`, which imposes no `Computational.ExecCap` on the
untruncated ideal execution (`#10521`). This module restates the emulation into the existing
`Computational.Profile.execCut` target `maliciousGMWAuthExecCutTarget` (publicly re-exported from
`MaliciousGMW.Realize`) and certifies that both untruncated closed executions have uniform
strict-PPT output laws (`#1212`).

## Where the caps and closeness come from

* **Ideal `ProtocolCap` and `ExecCap`.** At fixed `(wIn, wOut, C)`, every reply of
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` has bounded encoded length
  (`fsfe_circuitFunctionality_isReplyBounded`, with `length_sfePartyPort_reply_le` and
  `length_sfeBackPort_reply_le`), so `Computational.ProtocolCap` holds for every simulator and every
  environment without a request-cost assumption on the simulator. Reused
  `execCap_fsfe_circuitFunctionality_of_cost` (in `MaliciousGMW.Realize`) yields full ideal-side
  `Computational.ExecCap` for every strict-PPT simulator against any environment with a
  polynomial-time computable unary `WordInterface.requestCost` bound.
* **`AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment feeding replies back as requests can double their length in each
  round. The source profile `maliciousGMW2WordOfBitOTExecCutSource` therefore restricts environments
  to those whose total `WordInterface.requestCost` on
  `WordInterface.exec (sfePartyPort 2 wIn wOut) control` is bounded by a polynomial-time computable
  (unary-encoded, hence polynomially bounded) function of `(1^κ, z)`. That condition depends only on
  the environment and mentions neither the adversary, simulator, protocol, circuit, nor corruption
  set.
* **Real `ExecCap`.** On the real side, the inner commitment layer `hCom2BitOTWordProtocol` echoes
  queried slot indices and index lists (via `HComOutput.committed` and `HComOutput.openedLin`), so
  `execCap_maliciousGMW2WordProtocolOfBitOT_of_cost` transports the environment's request-cost bound
  through any `AdversaryRequestCostBounded` strict-PPT adversary (via
  `hasPolyRequestCost_absorbAdversary`, without requiring `SteadyAdversaryAdmissible`,
  `Environment.IsPPT`, or a call bound) and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite`.
* **Asymptotic closeness without a separate call bound at `Cset = {1}`.** Unlike
  `maliciousGMW2WordOfBitOTSource`, `maliciousGMW2WordOfBitOTExecCutSource` drops the `Cset = {1}`
  `Environment.PolyBounded` condition on `absorbAdversary Cset A Z`. Under the request-cost bound,
  `Environment.IsPPT.absorbAdversary_of_reachable` keeps `absorbAdversary Cset A Z` strict PPT, and
  the real and ideal reply caps stay polynomially bounded over the support of every strict-PPT
  auxiliary-input sampler. Extracting a query-bounded equivalent environment via
  `Computational.exists_polyRuntimeSchedule` and
  `Computational.exists_queryBounded_equiv_of_withinEnvControlTime` (and clamping replies above the
  shared cap, which never triggers along `RepliesFitOn` runs of either world) discharges the call
  bound of `advantage_maliciousGMW2WordOfBitOT_dummy_le` for all four static corruption sets,
  including `Cset = {1}`.
* **Closed strict-PPT output laws.** Both `isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut` and
  `isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut` apply `isPPT_exec_of_reachable` and require
  only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (not `SteadyAdversaryAdmissible` and no
  call bound). On the ideal side, rewriting with `exec_compSim` absorbs `A` into the environment via
  `Environment.IsPPT.absorbAdversary_of_reachable`, so `compSim` itself need not be strict PPT.

The protocol and simulators `maliciousGMW2WordDummySimOfBitOT wIn wOut C` and
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A` are unchanged from
`AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT`, so the pointwise distinguishing advantage bounds
remain `maliciousGMW2WordOfBitOTErr wIn wOut C κ q` (with `authGMW2OfBitOTErr` and no call bound
when `(0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset`, tightening to
`mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ * 2⁻¹ ^ κ` when
`(0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset`; both remain strictly positive, and no exact simulation is
claimed).

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, fixed-circuit, single-session,
static-corruption (`Cset ∈ {∅, {0}, {1}, {0, 1}}`), pull-based, uniform strict-PPT word-port UC
model, with no computational hardness assumption. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The remaining restrictions are:

* **Synchronous barrier (`_of_syncBarrier`).** `authGMW2WordProtocolOfBitOT` inherits
  `authGMW2HybridWord`'s monolithic `AGMWNetQ.finalizeWire` activation (reading both honest parties'
  uncommunicated wire-command lists, skipping corrupted parties, and marking honest ready logs in
  one step) and `Finset.Nonempty`-gated `AGMWNetQ.abort`. The witnesses and emulation theorem carry
  the `_of_syncBarrier` suffix.
* **Hybrid functionality and inline channels (`#1212`).** The only remaining ideal subroutine is
  local (non-global) 1-out-of-2 bit OT `fot Bool` (across nested dynamic-SID sessions, plus the
  party-swapped `(fot Bool).embedPair 1 0 _` for `1 → 0` bit OT; no OT reversal, and no ideal
  commitment, committed-multiplication, authenticated-GMW, or string-OT functionality remains).
  Authenticated channels in `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modelled
  inline, and challenge deliveries in the committed-AND and committed-multiplication layers accept
  adversary-supplied bit lists.
* **Fixed instance (`#5285`).** `(wIn, wOut, C)` is fixed outside `Protocol.IsPPT` and
  `Adversary.IsPPT`, so strict PPT is uniform in `κ` (and `z` for closed executions) rather than
  polynomial in `(wIn, wOut, |C|)` across growing circuit families.
* **Adversaries (`#5293`).** `maliciousGMW2WordOfBitOTExecCutSource` retains
  `SteadyAdversaryAdmissible` from `maliciousGMW2WordOfBitOTSource` so that `compSim` preserves
  `Adversary.IsPPT` for target eligibility (`dummyAdversary` is eligible directly via
  `maliciousGMW2WordOfBitOTSource_eligible_dummy`). The standalone real-side execution cap and both
  closed output-law theorems drop steadiness and require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`.
* **Environments (`#10521`).** The unary `WordInterface.requestCost` bound holds over every sequence
  of oracle replies, not only reachable ones, excluding reply-feedback strict-PPT environments
  admitted by `maliciousGMW2WordOfBitOTSource`. Conversely, at `Cset = {1}`, replacing the
  `z`-independent `Environment.PolyBounded` clause admits strict-PPT environments whose query or
  private-coin count scales polynomially with `z.length`.
* **Auxiliary input and noncomputable ports.** `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice.
  `maliciousGMW2WordOfBitOTExecCutSource` is `noncomputable` (inheriting from
  `maliciousGMW2WordOfBitOTRealNetPort`); `maliciousGMW2WordProtocolOfBitOT` and
  `maliciousGMW2WordDummySimOfBitOT` remain unchanged from
  `AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOTExecCutSource`:
  `maliciousGMW2WordOfBitOTSource` with its tester replaced by a simulator-, adversary-, protocol-,
  circuit-, and corruption-set-independent polynomial-time computable unary
  `WordInterface.requestCost` bound on the environment (pairing with
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutTarget` from `MaliciousGMW.Realize`).

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMW2WordProtocolOfBitOT_of_cost`: real-side execution
  cap requiring only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (reusing
  `Cslib.Crypto.Protocols.UC.execCap_fsfe_circuitFunctionality_of_cost` from `MaliciousGMW.Realize`
  on the ideal side).
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into `maliciousGMWAuthExecCutTarget` directly over `fot Bool`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut`: uniform closed
  strict-PPT output laws of the untruncated ideal and real executions, requiring only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): `maliciousGMW2WordOfBitOTSource wIn wOut control` with
its tester replaced by a uniform polynomial-time computable unary-encoded (hence polynomially
bounded) bound on the environment's total `WordInterface.requestCost` over
`WordInterface.exec (sfePartyPort 2 wIn wOut) control`, whatever replies it receives (`#10521`,
`#5293`). The tester mentions neither the adversary, simulator, protocol, circuit, nor corruption
set, and drops the `Cset = {1}` `Environment.PolyBounded` clause of
`maliciousGMW2WordOfBitOTSource`. -/
@[expose] noncomputable def maliciousGMW2WordOfBitOTExecCutSource (wIn wOut : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R :=
  { maliciousGMW2WordOfBitOTSource wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible`, `Environment.IsPPT`, nor a call bound) and an environment of
polynomially bounded unary-computable `WordInterface.requestCost`, the untruncated real execution of
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` at fixed `(wIn, wOut, C)` carries full
`Computational.ExecCap` across every static corruption set (`#10521`, `#5285`, `#5293`). -/
theorem execCap_maliciousGMW2WordProtocolOfBitOT_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 2 wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort 2 wIn wOut) maliciousGMW2WordOfBitOTCompNetPort control
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z :=
  ⟨(hA.liftAdversary (party := sfePartyPort 2 wIn wOut)).replyCapOn_of_cost Cset Z hcost,
    ((maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite wIn wOut C).corruptRouter
      (WordPort.computable_partyIndex (sfeInputPort wIn wOut))).replyCapOn_of_cost Cset _
      (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
        (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control hcostA Cset Z hcost)⟩

/-! ### Asymptotic closeness from request-cost bounds -/

private theorem length_sfeIdealExec_reply_le (wIn wOut : ℕ)
    (q : (Fin 2 × SFEInput (BitString wIn)) ⊕ GMWAuthIdealQ 2 wIn)
    (r : execSpec 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut) q) :
    ((WordInterface.exec (sfePartyPort 2 wIn wOut) (gmwAuthIdealNetPort 2 wIn wOut)).reply
      q r).length ≤ wOut + 17 := by
  rcases q with _ | _
  · exact (length_sfePartyPort_reply_le 2 wIn wOut r).trans (by omega)
  · rcases r with rP | rB
    · have h := length_sfePartyPort_reply_le 2 wIn wOut rP
      change (false :: (sfePartyPort 2 wIn wOut).reply rP).length ≤ wOut + 17
      rw [List.length_cons]
      omega
    · have h := length_sfeBackPort_reply_le 2 rB
      change (true :: (sfeBackPort 2).reply rB).length ≤ wOut + 17
      rw [List.length_cons]
      omega

private theorem poly_envParam_le {f : EnvParam → ℕ} {c d κ r br bz : ℕ} {z : List Bool}
    (hf : ∀ e, (encUnary (f e)).length ≤ c * ((encEnvParam e).length + 1) ^ d)
    (hr : r ≤ br) (hz : z.length ≤ bz) :
    f ⟨κ, r, z⟩ ≤ c * (2 * κ + 2 * br + bz + 3) ^ d := by
  have hlen : (encEnvParam ⟨κ, r, z⟩).length + 1 ≤ 2 * κ + 2 * br + bz + 3 := by
    enc_len [encEnvParam_apply, encEnvParamFields]
  have hfe := hf ⟨κ, r, z⟩
  rw [encUnary_apply, List.length_replicate] at hfe
  exact hfe.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d))

private def clampReply {ιE : Type} {E : ιE → Type} (iE : WordInterface E) (rc : ℕ)
    (q : ιE) (r : E q) : E q :=
  if (iE.reply q r).length ≤ rc then r else iE.decodeReply q []

private theorem runWith_clamp_of_repliesFitOn {ιE α : Type} {E : ιE → Type}
    {M : Machine OracleSpec.empty E} {iE : WordInterface E} {rc : ℕ}
    {prog : ProbOracleComp E α} {s0 : M.State} {u : PUnit}
    (hfit : RepliesFitOn M WordInterface.empty iE 0 rc (fun q => q.1.elim) prog s0 u) :
    ProbOracleComp.runWith
        (fun q t => (Machine.closeEval ((M.handle q).run t)).map
          (Prod.map (clampReply iE rc q) id)) prog s0 =
      ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) prog s0 := by
  induction hfit with
  | pure a s0 _ =>
    change ProbOracleComp.runWith _ (pure a) s0 = ProbOracleComp.runWith _ (pure a) s0
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure]
  | @coin k cont s0 _ _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (.unifFin k) >>= cont) := rfl
    rw [hk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext ih)
  | @query q cont s0 u fits _ ih =>
    cases u
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    rw [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hx => ?_
    have hm : ((r, s'), PUnit.unit) ∈ (ProbOracleComp.runWith (fun q => q.1.elim)
        (ProbOracleComp.lowerWith WordInterface.empty 0 ((M.handle q).run s0))
        PUnit.unit).support := by
      rw [runWith_lowerWith_empty]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, s'), hx, rfl⟩
    dsimp only [Function.comp_def, Prod.map, id_eq, clampReply]
    rw [ite_eq_left (fits _ hm)]
    exact ih _ hm

private theorem eval_run_clamp_eq {ιE : Type} {E : ιE → Type} {iE : WordInterface E} {rc : ℕ}
    (M : Machine OracleSpec.empty E) {prog prog' : ProbOracleComp E Bool}
    (hdef : ∀ q, (iE.reply q (iE.decodeReply q [])).length ≤ rc)
    (heq : ∀ (oracle : (q : ιE) → StateT M.State PMF (E q)) (inv : M.State → Prop),
      (∀ q s, inv s → ∀ x ∈ (oracle q s).support, (iE.reply q x.1).length ≤ rc ∧ inv x.2) →
      ∀ s, inv s →
        (ProbOracleComp.runWith oracle prog s).map Prod.fst =
          (ProbOracleComp.runWith oracle prog' s).map Prod.fst)
    (hfit : ∀ s ∈ M.init.eval.support,
      RepliesFitOn M WordInterface.empty iE 0 rc (fun q => q.1.elim) prog s PUnit.unit) :
    (M.run prog).eval =
      (M.run (ProbOracleComp.simulate
        (fun q => clampReply iE rc q <$> ProbOracleComp.query q) prog')).eval := by
  let o : (q : ιE) → StateT M.State PMF (E q) :=
    fun q t => Machine.closeEval ((M.handle q).run t)
  let oC : (q : ιE) → StateT M.State PMF (E q) :=
    fun q t => (o q t).map (Prod.map (clampReply iE rc q) id)
  have hoC : ∀ q s, True → ∀ x ∈ (oC q s).support, (iE.reply q x.1).length ≤ rc ∧ True := by
    intro q s _ x hx
    obtain ⟨⟨r, s'⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    refine ⟨?_, trivial⟩
    dsimp only [Prod.map, clampReply]
    split_ifs with hle
    · exact hle
    · exact hdef q
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom,
    ← runWith_clamp_of_repliesFitOn (hfit s hs), heq oC (fun _ => True) hoC s trivial,
    ProbOracleComp.runWith_simulate]
  refine congrArg (fun f => (ProbOracleComp.runWith f prog' s).map Prod.fst)
    (funext fun q => funext fun t => ?_)
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]

private theorem mem_support_comp_handle {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {A : Machine I E} {P : Machine OracleSpec.empty I} {iI : WordInterface I} {b : ℕ}
    (hP : ∀ q r, (iI.reply q r).length ≤ b) {q : ιE} {sA : A.State} {sP : P.State}
    {oE : WordInterface.empty.Channel × List Bool → StateT PUnit PMF (List Bool)}
    {x : (E q × (A.comp P).State) × PUnit}
    (hx : x ∈ (ProbOracleComp.runWith oE (ProbOracleComp.lowerWith
      WordInterface.empty 0 (((A.comp P).handle q).run (sA, sP))) PUnit.unit).support) :
    ((x.1.1, x.1.2.1), x.1.2.2) ∈ (ProbOracleComp.runWith (iI.encodeOracle fun q s =>
      Machine.closeEval ((P.handle q).run s))
      (ProbOracleComp.lowerWith iI b ((A.handle q).run sA)) sP).support := by
  rcases x with ⟨⟨xr, xsA, xsP⟩, ⟨⟩⟩
  rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨r, sA', sP'⟩, h1, h2⟩ := hx
  change (r, sA', sP') ∈ (Machine.closeEval
    (Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP)).support at h1
  rw [Machine.closeEval_map, Machine.closeEval_runFrom,
    ← ProbOracleComp.runWith_lowerWith iI _ (fun q' _ y _ => hP q' y.1),
    PMF.mem_support_map_iff] at h1
  obtain ⟨⟨⟨r', sA''⟩, sP''⟩, hy, hEq⟩ := h1
  exact ((Prod.mk.inj h2).1.symm.trans hEq.symm) ▸ hy

private theorem repliesFitOn_comp_of_global_inner {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    {A : Machine I E} {P : Machine OracleSpec.empty I} {iI : WordInterface I} {iE : WordInterface E}
    {b L : ℕ} (hP : ∀ q r, (iI.reply q r).length ≤ b) {prog : ProbOracleComp E α}
    {sA : A.State} {sP : P.State}
    (hfit : RepliesFitOn A iI iE b L
      (iI.encodeOracle fun q s => Machine.closeEval ((P.handle q).run s)) prog sA sP) :
    RepliesFitOn (A.comp P) WordInterface.empty iE 0 L (fun q => q.1.elim)
      prog (sA, sP) PUnit.unit := by
  induction hfit with
  | pure a sA sP => exact RepliesFitOn.pure (m := A.comp P) a (sA, sP) PUnit.unit
  | coin _ ih => exact .coin ih
  | @query q cont sA sP fits _ ih =>
    exact .query (fun _ hx => fits _ (mem_support_comp_handle hP hx))
      (fun _ hx => ih _ (mem_support_comp_handle hP hx))

private theorem close_maliciousGMW2WordOfBitOT_of_cost (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hZ : Z.IsPPT (sfePartyPort 2 wIn wOut) control)
    (hcost : HasPolyRequestCost (sfePartyPort 2 wIn wOut) control Z) :
    Computational.Close (exec (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z)
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z) := by
  let party := sfePartyPort 2 wIn wOut
  let realNet := maliciousGMW2WordOfBitOTRealNetPort wIn wOut
  let iE := WordInterface.exec party realNet
  let π := maliciousGMW2WordProtocolOfBitOT wIn wOut C
  let F := (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
  let S := maliciousGMW2WordDummySimOfBitOT wIn wOut C
  obtain ⟨hcapA, cap₁, hcap₁, hfit₁⟩ :=
    execCap_maliciousGMW2WordProtocolOfBitOT_of_cost wIn wOut C hA hcostA Cset Z hcost
  obtain ⟨cap₂, hcap₂, hfit₂⟩ := (execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C) Cset _
    (hasPolyRequestCost_absorbAdversary party realNet control hcostA Cset Z hcost)).1
  obtain ⟨c₁, d₁, h₁⟩ := hcap₁.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hcap₂.polyBounded_length.exists_le
  intro draw hdraw
  obtain ⟨cD, dD, hD⟩ := hdraw.length_le
  let d₀ := max (party.reply (party.replyDecoder.decode [])).length
    (realNet.reply (realNet.replyDecoder.decode [])).length
  let bZ (κ : ℕ) := cD * (κ + 1) ^ dD
  let bL (κ : ℕ) := max d₀ (max (c₁ * (2 * κ + 2 * 0 + bZ κ + 3) ^ d₁)
    (c₂ * (2 * κ + 2 * (wOut + 17) + bZ κ + 3) ^ d₂))
  have hbL : PolynomiallyBounded bL := by
    dsimp only [bL, bZ]
    fun_prop
  obtain ⟨budget, hpoly, hbL_le, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (hZ.absorbAdversary_of_reachable hA Cset hcapA) hdraw bL hbL
  have _ := hpoly.env_poly.steps_poly
  refine negligible_of_le (negligible_maliciousGMW2WordOfBitOTErr wIn wOut C
      (q := fun κ => 2 * (budget κ).env.steps) (by fun_prop)) fun κ => ?_
  obtain ⟨Z', hZ'q, -, hZ'eq⟩ :=
    Computational.exists_queryBounded_equiv_of_withinEnvControlTime (hrun κ).1 (hbL_le κ)
  let Z'' : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) _ _ :=
    fun κ' z' => ProbOracleComp.simulate
      (fun q => clampReply iE (bL κ) q <$> ProbOracleComp.query q) (Z' κ' z')
  have hdef : ∀ q, (iE.reply q (iE.decodeReply q [])).length ≤ bL κ
    | .inl _ => (le_max_left _ _).trans (le_max_left _ _)
    | .inr _ => (le_max_right _ _).trans (le_max_left _ _)
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hzLen : z.length ≤ bZ κ := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hD κ z hz
  have hreal : (exec π A Cset Z κ z).eval = (exec π (dummyAdversary 2 _ _) Cset Z'' κ z).eval := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_dummyAdversary]
    exact eval_run_clamp_eq _ hdef (hZ'eq z ((hrun κ).2.2 z hz)) fun s hs =>
      (hfit₁ ⟨κ, 0, z⟩ PUnit (fun q => q.1.elim) PUnit.unit s hs).mono_cap
        ((poly_envParam_le h₁ le_rfl hzLen).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hideal : (exec F (compSim S A) Cset Z κ z).eval = (exec F S Cset Z'' κ z).eval := by
    rw [exec_compSim]
    refine eval_run_clamp_eq _ hdef (hZ'eq z ((hrun κ).2.2 z hz)) fun ⟨sS, sF⟩ hs => ?_
    dsimp only [execMachine, Machine.comp] at hs
    supp_cases hs
    exact (repliesFitOn_comp_of_global_inner (length_sfeIdealExec_reply_le wIn wOut)
      (hfit₂ ⟨κ, wOut + 17, z⟩ _ _ sF sS ‹_›)).mono_cap
        ((poly_envParam_le h₂ le_rfl hzLen).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hadv := advantage_maliciousGMW2WordOfBitOT_dummy_le wIn wOut C Cset Z'' κ
    (2 * (budget κ).env.steps) z (ProbOracleComp.isQueryBounded_simulate_withSamples
      (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
      (hZ'q κ z))
  rwa [advantage, ← hreal, ← hideal] at hadv

/-! ### Emulation into the execution-capped target -/

/-- Intermediate synchronous-barrier step of `#1212` (not `Computational.BoundedEmulation`,
`Computational.Realizes`, or ITM UC [Canetti2020]; two-party static corruption, pull-based word-port
model directly over ideal `fot Bool` with inline authenticated channels, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` `#5293` specialized here to `dummyAdversary`, and uniform
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`):
`maliciousGMW2WordDummySimOfBitOT wIn wOut C` simulates `dummyAdversary` across all four static
corruption sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C`. -/
theorem maliciousGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut)
      (maliciousGMW2WordOfBitOTExecCutSource wIn wOut
        (maliciousGMW2WordOfBitOTRealNetPort wIn wOut))
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C (maliciousGMW2WordOfBitOTRealNetPort wIn wOut))
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySimOfBitOT wIn wOut C) where
  eligible := ⟨maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C) Cset Z hZ.2⟩
  close Cset Z hZ :=
    have hD := maliciousGMW2WordOfBitOTSource_eligible_dummy wIn wOut
    (close_maliciousGMW2WordOfBitOT_of_cost wIn wOut C hD.1 hD.2.requestCostBounded Cset Z
      hZ.1 hZ.2).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])

/-- Intermediate synchronous-barrier step of `#1212` (not `Computational.BoundedEmulation`,
`Computational.Realizes`, or ITM UC [Canetti2020]; two-party static corruption, pull-based word-port
model directly over ideal `fot Bool` with inline authenticated channels, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`):
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A` simulates every
`maliciousGMW2WordOfBitOTExecCutSource`-eligible adversary `A` across all four static corruption
sets and carries full `Computational.ExecCap` into
`maliciousGMWAuthExecCutTarget 2 wIn wOut C control`. -/
theorem maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) where
  eligible := ⟨isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite wIn wOut C hA.2, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C
    (isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite wIn wOut C hA.2) Cset Z hZ.2⟩
  close Cset Z hZ :=
    close_maliciousGMW2WordOfBitOT_of_cost wIn wOut C hA.1 hA.2.requestCostBounded Cset Z hZ.1 hZ.2

/-- Intermediate synchronous-barrier step of `#1212` (not `Computational.BoundedEmulation`,
`Computational.Realizes`, or ITM UC [Canetti2020]; two-party static corruption, pull-based word-port
model directly over ideal `fot Bool` with inline authenticated channels, fixed `(wIn, wOut, C)`
`#5285`, `SteadyAdversaryAdmissible` adversaries `#5293`, and uniform polynomial-time unary
environment `WordInterface.requestCost` bound `#10521`): uniform strict-PPT emulation of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocolOfBitOT wIn wOut C`
directly over `fot Bool` into `maliciousGMWAuthExecCutTarget 2 wIn wOut C control`, across all four
static corruption sets `Cset ∈ {∅, {0}, {1}, {0, 1}}` and every control port. -/
theorem maliciousGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control)
      (maliciousGMWAuthExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2WordProtocolOfBitOT wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier C control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and any
`maliciousGMW2WordOfBitOTExecCutSource`-admitted environment `Z`, one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with
`compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A`, at fixed `(wIn, wOut, C)` and every
static corruption set (`#1212`, `#10521`, `#5285`, `#5293`; not ITM UC [Canetti2020]). -/
theorem isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (compSim (maliciousGMW2WordDummySimOfBitOT wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite wIn wOut C
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost 2 wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort 2 wIn wOut)
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control hcostA Cset Z hZ.2)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 wIn wOut C).toProtocol hS
    (hZ.1.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfePartyPort 2 wIn wOut)).replyCapOn_of_cost Cset Z hZ.2))
    Cset hcaps.1 hcaps.2

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and any
`maliciousGMW2WordOfBitOTExecCutSource`-admitted environment `Z`, one uniform closed strict-PPT
machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMW2WordProtocolOfBitOT wIn wOut C` with `A`, at fixed `(wIn, wOut, C)` and every static
corruption set (`#1212`, `#10521`, `#5285`, `#5293`; not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R}
    (hA : A.IsPPT (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMW2WordOfBitOTRealNetPort wIn wOut) control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : (maliciousGMW2WordOfBitOTExecCutSource wIn wOut control).Tests
      (sfePartyPort 2 wIn wOut) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (maliciousGMW2WordProtocolOfBitOT wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2WordProtocolOfBitOT_of_cost wIn wOut C hA hcostA Cset Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite wIn wOut C) hA hZ.1 Cset
    hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
