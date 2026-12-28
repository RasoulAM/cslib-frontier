/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `comAndWordProtocol`

`ComAnd.WordRealize` emulates `(fHComAndWord cap).toProtocol` by `comAndWordProtocol cap` over
ideal `fHCom2Word (extCap cap)` into the uncapped target `comAndTarget`
(`Computational.Profile.all comAndIdealNetPort`), which imposes no `Computational.ExecCap` on the
untruncated ideal execution (`#10521`). This module restates both the `Computational.RuntimeBudget`
concrete emulation and the asymptotic emulation into the `Computational.Profile.execCut` target
`comAndWordExecCutTarget`, proves minimal-hypothesis ideal and real `Computational.ProtocolCap` and
`Computational.ExecCap` bounds, and certifies uniform closed strict-PPT output laws
(`Cslib.Probability.IsPPT`) for both untruncated executions without `SteadyAdversaryAdmissible`
(`#1212`, `#5293`, `#10521`).

## Where the caps come from

* **Ideal `Computational.ProtocolCap` (arbitrary `cap`).** Like `fHComWord` and `fHCom2Word`,
  `fHComAndWord cap` echoes queried slot indices and index lists (`HComAndOutput.committed`,
  `HComAndOutput.openedLin`), and on `HComAndBackdoor.queryAnd` returns
  `HComAndOutput.andVerified` carrying the operand slot indices `(idA, idB)` recorded by an earlier
  `HComAndInput.proveAnd`. Thus `fHComAndWord cap` is not globally `Machine.IsReplyBounded`, and
  `Computational.Profile.tests_execCut_iff` on `comAndWordExecCutTarget` retains both
  `Computational.AdversaryCap` and `Computational.ProtocolCap`. Along any execution of the exposed
  abstract `fHComAnd cap` starting from `HComAndState.init (cap κ)` whose queries have total
  `WordInterface.requestCost` at most `B`, every stored pending or verified AND slot satisfies
  `(encNat idA).length + (encNat idB).length ≤ B`, so every routed reply encodes in at most
  `3 * B + 13` bits independently of `cap`, `κ`, and `C`. Because `fHComAndWord` is unexposed
  outside `Functionality.HomomorphicCommitment.AndWordState`, a Boolean reply-length monitor
  transfers `RepliesFitOn` from `fHComAnd cap` to `fHComAndWord cap` via `runWith_lowerWith_empty`
  and `eval_exec_fHComAndWord_eq`. Hence `protocolCap_fHComAnd_of_cost` and
  `protocolCap_fHComAndWord_of_cost` hold for every `cap : ℕ → ℕ` with no computability or growth
  assumption on `cap` and no efficiency assumption on the simulator or environment.
* **Ideal `Computational.ExecCap` (arbitrary `cap`, steadiness-free).** Pairing
  `protocolCap_fHComAndWord_of_cost` with `Machine.IsPPTFamily.replyCapOn_of_cost` and
  `hasPolyRequestCost_absorbAdversary` yields `execCap_fHComAndWord_of_cost` for every strict-PPT
  `AdversaryRequestCostBounded` simulator `S` and arbitrary `cap : ℕ → ℕ`. For composed simulators
  `compSim S A`, `execCap_fHComAndWord_compSim_of_cost` uses
  `Computational.adversaryCap_compSim_of_cost` and `AdversaryRequestCostBounded.compSim`, requiring
  only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `S` and `A` (neither
  `SteadyAdversaryAdmissible` nor any assumption on `cap`).
* **Environment restriction.** Because a strict-PPT certificate bounds a reply only relative to the
  incoming request and stored state, an environment feeding replies back as requests can double
  their length each round. The source profile `comAndWordExecCutSource` therefore restricts
  environments to those with a polynomial-time computable unary bound on their total
  `WordInterface.requestCost` over `WordInterface.exec hcomAndPartyPort control` (definitionally
  equal to `HasPolyRequestCost`, written out directly so `PPT.Concrete` and `PPT.CompAdversaryCap`
  remain private imports). The condition depends only on the environment, not on the adversary,
  simulator, protocol, capacity schedule, or corruption set.
* **Real `Computational.ExecCap` (internal).** To feed `isPPT_real_exec_comAndWord_execCut`, a
  `private` helper transports the environment's request-cost bound through any strict-PPT
  `AdversaryRequestCostBounded` adversary `A` via `hasPolyRequestCost_absorbAdversary` and applies
  `Machine.IsPPTFamily.replyCapOn_of_cost` to `comAndWordProtocol_isPPT`. It drops
  `SteadyAdversaryAdmissible`, `Environment.IsPPT`, and `PolynomiallyBounded cap` (admitting e.g.
  `cap κ = 2 ^ κ`), retaining `ComputableInPolyTime cap encUnary encNat` so it reuses
  `comAndWordProtocol_isPPT` without duplicating the private step-invariant machinery of
  `comAndWordProtocol`.
* **Closed strict-PPT output laws (steadiness-free).** `isPPT_real_exec_comAndWord_execCut` pairs
  this private real-side `Computational.ExecCap` helper with `isPPT_exec_of_reachable`.
  `isPPT_ideal_exec_comAndWord_execCut` absorbs `A` into `Z` along `exec_compSim` via
  `Environment.IsPPT.absorbAdversary_of_reachable` and `hasPolyRequestCost_absorbAdversary`, then
  applies `execCap_fHComAndWord_of_cost` and `isPPT_exec_of_reachable` to `comAndSimWord cap`
  (reusing `comAndSimWord_isPPT` and `steadyAdversaryAdmissible_comAndSimWord`), so
  `compSim (comAndSimWord cap) A` itself need not be certified strict PPT. Neither theorem requires
  `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap`.

The protocol, simulator `comAndSimWord cap`, and concrete pointwise distinguishing advantage bound
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ` (`advantage_comAndWordProtocol_compSim_le`) are unchanged from
`ComAnd.WordRealize`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed:

* **Adversaries (`#5293`):** `comAndWordExecCutSource` (and `comAndWordExecCutRuntimeSource`)
  inherits `SteadyAdversaryAdmissible` from `comAndSource` so that `isPPT_compSim_comAndSimWord`
  certifies strict PPT of `compSim (comAndSimWord cap) A` in the witness and emulation theorems
  (`comAndSimWord` emits `κ`-bit challenges and stored proof-announcement indices, so
  `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply` does not apply). Against
  `dummyAdversary`, `comAndWordExecCutSource_eligible_dummy` establishes eligibility and
  `comAndWord_execCut_dummy_witness` pairs it directly with `comAndSimWord cap`. By contrast, all
  `Computational.ProtocolCap`, `Computational.ExecCap`, and closed `Cslib.Probability.IsPPT`
  theorems drop `SteadyAdversaryAdmissible`.
* **Environments (`#10521`):** the uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of replies, not only reachable ones, excluding strict-PPT environments
  with unbounded reply feedback that `comAndSource` admits.
* **Concrete runtime profiles (`#11047`):** `comAndWordExecCutRuntimeSource` and
  `comAndWordExecCutRuntimeTarget` use `Computational.ConcreteProfile.ofRuntime` with reply-cap
  floor `0`, bounding only the environment and sampler `(Z, draw)` (valid here because the
  statistical error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` is independent of `A`, `Z`, and `b`), while carrying
  the uniform `WordInterface.requestCost` bound on the source and `Computational.ExecCap` on the
  target.
* **Hybrid functionality and inline channels (`#1212`):** `comAndWordProtocol cap` runs over ideal
  `fHCom2Word (extCap cap)` (not a realization over bit OT) and retains the authenticated
  proof-announcement check (authOk) in `ComAndNetQ.sendChallenge` for honest provers and
  unauthenticated challenge delivery in `ComAndNetQ.deliverChallenge`.
* **Static corruption, samplers, and capacity schedule:** `C : Finset (Fin 2)` is static (not
  adaptive), and `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers
  rather than non-uniform advice. `protocolCap_fHComAnd_of_cost`,
  `protocolCap_fHComAndWord_of_cost`, `execCap_fHComAndWord_of_cost`, and
  `execCap_fHComAndWord_compSim_of_cost` hold for arbitrary
  `cap : ℕ → ℕ`; `comAndWord_execCut_concreteWitness`, `comAndWord_execCut_concreteEmulates`,
  `isPPT_ideal_exec_comAndWord_execCut`, and `isPPT_real_exec_comAndWord_execCut` require only
  `ComputableInPolyTime cap encUnary encNat` (no `PolynomiallyBounded cap`); only the asymptotic
  witness and emulation theorems additionally require `PolynomiallyBounded cap` so that
  `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` is negligible.

## Main definitions

* `Cslib.Crypto.Protocols.UC.comAndWordExecCutSource`: `comAndSource` restricted to environments
  with a polynomial-time computable unary `WordInterface.requestCost` bound.
* `Cslib.Crypto.Protocols.UC.comAndWordExecCutTarget`: `Computational.Profile.execCut` target for
  `(fHComAndWord cap).toProtocol` on `(hcomAndPartyPort, hcomAndBackPort)` (routed network port
  `comAndIdealNetPort`).
* `Cslib.Crypto.Protocols.UC.comAndWordExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.comAndWordExecCutRuntimeTarget`: `Computational.RuntimeBudget`-indexed
  concrete profiles lifting `comAndWordExecCutSource` and `comAndWordExecCutTarget` with reply-cap
  floor `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndWordExecCutSource_eligible_dummy`: eligibility of
  `dummyAdversary` under `comAndWordExecCutSource comAndRealNetPort`.
* `Cslib.Crypto.Protocols.UC.protocolCap_fHComAnd_of_cost`,
  `Cslib.Crypto.Protocols.UC.protocolCap_fHComAndWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fHComAndWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fHComAndWord_compSim_of_cost`: capacity-independent,
  steadiness-free ideal-side `Computational.ProtocolCap` and `Computational.ExecCap` bounds for
  `(fHComAnd cap).toProtocol` and `(fHComAndWord cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.comAndWord_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.comAndWord_execCut_concreteEmulates`:
  `Computational.RuntimeBudget`-indexed concrete witness and emulation into
  `comAndWordExecCutRuntimeTarget` (no `PolynomiallyBounded cap`).
* `Cslib.Crypto.Protocols.UC.comAndWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.comAndWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.comAndWord_emulatesOn_execCut_admissible`,
  `Cslib.Crypto.Protocols.UC.comAndWord_emulatesOn_execCut_fHComAnd_admissible`: asymptotic
  `Computational.Witness` and `Computational.EmulatesOn` into `comAndWordExecCutTarget` (and the
  matching `Computational.Profile.execCut` target for abstract `(fHComAnd cap).toProtocol`).
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_comAndWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_comAndWord_execCut`: steadiness-free uniform closed
  strict-PPT output laws for the untruncated ideal and real executions (no
  `PolynomiallyBounded cap`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped profiles and dummy eligibility -/

/-- Library definition (no cited definition): `comAndSource control` restricted to environments
whose total `WordInterface.requestCost` on `WordInterface.exec hcomAndPartyPort control` is at most
a polynomial-time computable unary-encoded (hence polynomially bounded) function of `(1^κ, z)`,
whatever replies they receive (`#10521`, `#5293`). The added condition is independent of the
adversary, simulator, protocol, capacity schedule, and corruption set. -/
@[expose] def comAndWordExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R :=
  { comAndSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomAndPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): the `Computational.Profile.execCut` target for
`(fHComAndWord cap).toProtocol` at control port `control` (`#10521`), using the unrouted backdoor
port `hcomAndBackPort` so its routed network port is `WordPort.sum hcomAndPartyPort hcomAndBackPort`
(definitionally `comAndIdealNetPort`). Unlike `comAndTarget`, it admits a test only when both links
of the untruncated ideal execution carry reachable reply caps (`Computational.ExecCap`). -/
@[expose] def comAndWordExecCutTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComAndInput HComAndOutput
      HComAndBackdoor (Option HComAndOutput) Q R :=
  Computational.Profile.execCut hcomAndPartyPort hcomAndBackPort control
    (fHComAndWord cap).toProtocol

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed concrete source
profile lifting `comAndWordExecCutSource control` with reply-cap floor `0` (`#10521`, `#11047`). -/
@[expose] def comAndWordExecCutRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomAndPartyPort control
    (comAndWordExecCutSource control) (fun _ => 0)

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed concrete target
profile lifting `comAndWordExecCutTarget cap control` with reply-cap floor `0` (`#10521`,
`#11047`). -/
@[expose] def comAndWordExecCutRuntimeTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComAndInput HComAndOutput
      HComAndBackdoor (Option HComAndOutput) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomAndPartyPort control
    (comAndWordExecCutTarget cap control) (fun _ => 0)

/-- `dummyAdversary` satisfies `comAndWordExecCutSource` eligibility over `comAndRealNetPort`. -/
theorem comAndWordExecCutSource_eligible_dummy :
    (comAndWordExecCutSource comAndRealNetPort).Eligible comAndRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR)) :=
  comAndSource_eligible_dummy

/-! ### 2. Capacity-independent ideal-side and steadiness-free execution caps -/

/-- Boolean monitor returning `true` iff every observed oracle reply along a run of `prog` encodes
in at most `L` bits under `iE`. -/
private def checkFits {ι α : Type} {E : ι → Type} (iE : WordInterface E) (L : ℕ) :
    ProbOracleComp E α → ProbOracleComp E Bool
  | .pure _ => pure true
  | .liftBind (.inl k) cont => .liftBind (.inl k) fun u => checkFits iE L (cont u)
  | .liftBind (.inr q) cont => .liftBind (.inr q) fun r =>
      if (iE.reply q r).length ≤ L then checkFits iE L (cont r) else pure false

private theorem repliesFitOn_empty_iff_checkFits {ι α State : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (iE : WordInterface E) (b L : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (s : M.State) (sO : State) :
    RepliesFitOn M WordInterface.empty iE b L oracle prog s sO ↔
      false ∉ ((Machine.closeEval (M.runFrom (checkFits iE L prog) s)).map Prod.fst).support := by
  induction prog generalizing s sO with
  | pure a => exact ⟨fun _ => by simp [checkFits], fun _ => .pure a s sO⟩
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      have hrun : (Machine.closeEval (M.runFrom (checkFits iE L (.liftBind (.inl k) cont)) s)).map
          Prod.fst = (PMF.uniformOfFintype (Fin (k + 1))).bind fun u =>
            (Machine.closeEval (M.runFrom (checkFits iE L (cont u)) s)).map Prod.fst := by
        change (Machine.closeEval (M.runFrom (ProbOracleComp.sample (.unifFin k) >>=
          fun u => checkFits iE L (cont u)) s)).map Prod.fst = _
        simp [Machine.closeEval_runFrom, PMF.map_bind]
      rw [hrun, PMF.mem_support_bind_iff, not_exists]
      exact ⟨fun h u ⟨_, hu⟩ => by cases h with | coin next => exact (ih u s sO).mp (next u) hu,
        fun h => .coin fun u => (ih u s sO).mpr fun hu =>
          h u ⟨by simp [PMF.uniformOfFintype_apply], hu⟩⟩
    | inr q =>
      have hrun : (Machine.closeEval (M.runFrom (checkFits iE L (.liftBind (.inr q) cont)) s)).map
          Prod.fst = (Machine.closeEval ((M.handle q).run s)).bind fun y =>
            (Machine.closeEval (M.runFrom (if (iE.reply q y.1).length ≤ L
              then checkFits iE L (cont y.1) else pure false) y.2)).map Prod.fst := by
        change (Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= fun r =>
          if (iE.reply q r).length ≤ L then checkFits iE L (cont r) else pure false) s)).map
            Prod.fst = _
        simp [Machine.closeEval_runFrom, PMF.map_bind]
      rw [hrun, PMF.mem_support_bind_iff]
      simp only [not_exists, not_and]
      have hmem (x) : x ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith
          WordInterface.empty b ((M.handle q).run s)) sO).support ↔
          ∃ y ∈ (Machine.closeEval ((M.handle q).run s)).support, (y, sO) = x := by
        rw [runWith_lowerWith_empty, PMF.mem_support_map_iff]
      refine ⟨fun h y hy => ?_, fun h => ?_⟩
      · cases h with
        | query fits next =>
          have hx := (hmem (y, sO)).mpr ⟨y, hy, rfl⟩
          rw [ite_eq_left (fits (y, sO) hx)]
          exact (ih y.1 y.2 sO).mp (next (y, sO) hx)
      · have hstep (x) (hx : ∃ y ∈ (Machine.closeEval ((M.handle q).run s)).support, (y, sO) = x) :
            (iE.reply q x.1.1).length ≤ L ∧
              RepliesFitOn M WordInterface.empty iE b L oracle (cont x.1.1) x.1.2 x.2 := by
          rcases hx with ⟨y, hy, rfl⟩
          have hne := h y hy
          by_cases hle : (iE.reply q y.1).length ≤ L
          · rw [ite_eq_left hle] at hne
            exact ⟨hle, (ih y.1 y.2 sO).mpr hne⟩
          · rw [ite_eq_right hle] at hne
            exact absurd (by simp) hne
        exact .query (fun x hx => (hstep x ((hmem x).mp hx)).1)
          (fun x hx => (hstep x ((hmem x).mp hx)).2)

private def andSlotOk (B : ℕ) : AndSlotState → Prop
  | .pending idA idB | .verified idA idB => (encNat idA).length + (encNat idB).length ≤ B
  | .idle | .aborted => True

private def andSlotsBounded (B : ℕ) (s : HComAndState) : Prop :=
  ∀ sender idD, andSlotOk B (s.andSlots sender idD)

private theorem andSlotsBounded_setAnd {B : ℕ} {s : HComAndState} (hs : andSlotsBounded B s)
    (sender : Fin 2) (idD : ℕ) {st : AndSlotState} (hst : andSlotOk B st) :
    andSlotsBounded B (s.setAnd sender idD st) := fun p k => by
  by_cases hp : p = sender <;> by_cases hk : k = idD <;>
    simp [HComAndState.setAnd, hp, hk, hst, show ∀ a b, andSlotOk B (s.andSlots a b) from hs]

private theorem length_optHComAndOut_le (o : Option HComAndOutput) :
    (encSilentOption encHComAndOutput o).length ≤
      (match o with
        | none | some .aborted => 0
        | some (.committed id) => (encNat id).length
        | some (.openedLin ids _) => 2 * (encList encNat ids).length
        | some (.andVerified _ idA idB idD) =>
          2 * (encNat idA).length + 2 * (encNat idB).length + (encNat idD).length) + 12 := by
  rcases o with _ | (id | ⟨ids, v⟩ | ⟨sender, idA, idB, idD⟩ | _)
  · decide
  · enc_len [encSilentOption_some, encHComAndOutput_apply, encHComAndOutput_toSum]
  · have hv : (encBool v).length = 1 := by cases v <;> rfl
    enc_len [encSilentOption_some, encHComAndOutput_apply, encHComAndOutput_toSum, hv]
  · have hs : (encFinEnum (Fin 2) sender).length ≤ 1 := by fin_cases sender <;> decide
    enc_len [encSilentOption_some, encHComAndOutput_apply, encHComAndOutput_toSum, hs]
  · decide

private theorem fHComAnd_stepInput_bounds {B : ℕ} {s : HComAndState} (hs : andSlotsBounded B s)
    (i : Fin 2) (x : HComAndInput) (hq : (hcomAndPartyPort.query (i, x)).length ≤ B) :
    (hcomAndPartyPort.reply (s.stepInput i x).1).length ≤ 3 * B + 12 ∧
      andSlotsBounded B (s.stepInput i x).2 := by
  have hx : (encHComAndInput x).length ≤ B := (show _ ≤
    (encProd (encFinEnum (Fin 2)) encHComAndInput (i, x)).length by enc_len).trans hq
  cases x <;> dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
    HComState.stepReceiver]
  case commit | openLin => split_ifs <;> exact ⟨Nat.zero_le _, hs⟩
  case queryCommit id =>
    have : (encNat id).length ≤ B :=
      le_trans (by enc_len [encHComAndInput_apply, encHComAndInput_toSum]) hx
    refine ⟨(length_optHComAndOut_le _).trans ?_, hs⟩
    split_ifs <;> dsimp only [Option.map, HComOutput.toAnd] <;> omega
  case queryOpen ids =>
    have : (encList encNat ids).length ≤ B :=
      le_trans (by enc_len [encHComAndInput_apply, encHComAndInput_toSum]) hx
    refine ⟨(length_optHComAndOut_le _).trans ?_, hs⟩
    split_ifs <;> cases (s.hcom.bank (1 - i)).opened ids <;>
      dsimp only [Option.map, HComOutput.toAnd] <;> omega
  case proveAnd idA idB idD =>
    have := (length_proveAnd_le_hcomAndPartyPort i idA idB idD).trans hq
    split_ifs <;> exact ⟨Nat.zero_le _, by
      first | exact andSlotsBounded_setAnd hs i idD (show _ + _ ≤ B by omega) | exact hs⟩
  case queryAnd idA idB idD =>
    have : 2 * (encNat idA).length + 2 * (encNat idB).length + (encNat idD).length ≤ B :=
      le_trans (by enc_len [encHComAndInput_apply, encHComAndInput_toSum]) hx
    cases s.andSlots (1 - i) idD <;> dsimp only <;> (try split_ifs) <;>
      refine ⟨(length_optHComAndOut_le _).trans ?_, hs⟩ <;> dsimp only <;> omega

private theorem fHComAnd_stepBackdoor_bounds {B : ℕ} {s : HComAndState} (hs : andSlotsBounded B s)
    (q : HComAndBackdoor) (hq : (encHComAndBackdoor q).length ≤ B) :
    (hcomAndBackPort.reply (s.stepBackdoor q).1).length ≤ 3 * B + 12 ∧
      andSlotsBounded B (s.stepBackdoor q).2 := by
  rcases q with ⟨sender, cmd⟩ | ⟨sender, idD⟩ | ⟨sender, idD⟩ | ⟨sender, idD⟩ <;>
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  · have hcmd : (encHComBackdoor cmd).length ≤ B := le_trans (by enc_len [encHComAndBackdoor_apply,
      encHComAndBackdoor_toSum, encHCom2Backdoor_apply, encHCom2BackdoorFields]) hq
    refine ⟨(length_optHComAndOut_le _).trans ?_, hs⟩
    cases cmd <;> dsimp only
    case deliverCommit | deliverOpen | abort =>
      (try split_ifs) <;> dsimp only [Option.map] <;> omega
    case queryCommit id =>
      have : (encNat id).length ≤ B :=
        le_trans (by enc_len [encHComBackdoor_apply, encHComBackdoor_toSum]) hcmd
      split_ifs <;> dsimp only [Option.map, HComOutput.toAnd] <;> omega
    case queryOpen ids =>
      have : (encList encNat ids).length ≤ B :=
        le_trans (by enc_len [encHComBackdoor_apply, encHComBackdoor_toSum]) hcmd
      cases (s.hcom.bank sender).opened ids <;> split_ifs <;>
        dsimp only [Option.map, HComOutput.toAnd] <;> omega
  · have : (encNat idD).length ≤ B :=
      le_trans (by enc_len [encHComAndBackdoor_apply, encHComAndBackdoor_toSum]) hq
    have hslot := hs sender idD
    cases hst : s.andSlots sender idD <;> rw [hst] at hslot <;>
      dsimp only [andSlotOk] at hslot <;> split_ifs <;>
      refine ⟨(length_optHComAndOut_le _).trans ?_, hs⟩ <;> dsimp only <;> omega
  · have hslot := hs sender idD
    split_ifs <;> try exact ⟨Nat.zero_le _, hs⟩
    cases hst : s.andSlots sender idD <;> rw [hst] at hslot <;>
      exact ⟨Nat.zero_le _, by first | exact hs | exact andSlotsBounded_setAnd hs _ _ hslot⟩
  · cases s.andSlots sender idD <;>
      exact ⟨Nat.zero_le _, by first | exact hs | exact andSlotsBounded_setAnd hs _ _ trivial⟩

/-- The abstract ideal functionality `(fHComAnd cap).toProtocol` satisfies
`Computational.ProtocolCap` whenever the absorbed environment `absorbAdversary C S Z` has a
polynomial-time computable unary `WordInterface.requestCost` bound, for every capacity schedule
`cap : ℕ → ℕ` (no computability or growth assumption on `cap`, and no efficiency or
`SteadyAdversaryAdmissible` assumption on `S` or `Z`, `#10521`). Every routed reply along a
cost-`B` execution starting from `HComAndState.init (cap κ)` encodes in at most `3 * B + 13` bits.
-/
theorem protocolCap_fHComAnd_of_cost (cap : ℕ → ℕ) {Q R : Type}
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R}
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort comAndIdealNetPort).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap hcomAndPartyPort hcomAndBackPort
      (fHComAnd cap).toProtocol S C Z := by
  obtain ⟨B, hB, hZ⟩ := hcost
  refine ⟨fun e => 3 * B (e.secParam, e.aux) + 13, by realize_ppt, fun e _ oracle sO s₀ hs₀ => ?_⟩
  have hs₀' : s₀ = HComAndState.init (cap e.secParam) := (PMF.mem_support_pure_iff _ _).mp (by
    simpa only [corruptRouter, IdealFunctionality.toProtocol, fHComAnd, ProbComp.eval_pure]
      using hs₀)
  refine repliesFitOn_of_cost_inv (andSlotsBounded (B (e.secParam, e.aux)))
    (fun q s y hs hq hy => ?_) oracle _ (hZ e.secParam e.aux) s₀ (hs₀' ▸ fun _ _ => trivial) sO
  have hmem {r : _} {s' : HComAndState} (he : ((corruptRouter C ((fHComAnd cap).toProtocol
      e.secParam C)).handle q).run s = pure (r, s')) := WordInterface.eq_of_mem_lowerWith_pure
        (he ▸ hy)
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · rw [hmem (r := none) (s' := s) (by
        simp only [corruptRouter, hi, ↓reduceIte]
        rfl)]
      exact ⟨Nat.zero_le _, hs⟩
    · rw [hmem (r := (s.stepInput i x).1) (s' := (s.stepInput i x).2)
        (by simp [corruptRouter, hi, IdealFunctionality.toProtocol, fHComAnd, StateT.run])]
      exact (fHComAnd_stepInput_bounds hs i x (Nat.le_of_succ_le hq)).imp_left Nat.le_succ_of_le
  · by_cases hi : i ∈ C
    · rw [hmem (r := .inl (s.stepInput i x).1) (s' := (s.stepInput i x).2) (by
        simp [corruptRouter, hi, IdealFunctionality.toProtocol, fHComAnd, StateT.run,
          Functor.map, StateT.map])]
      exact (fHComAnd_stepInput_bounds hs i x
        (Nat.le_of_succ_le (Nat.le_of_succ_le hq))).imp_left Nat.succ_le_succ
    · rw [hmem (r := .inl none) (s' := s) (by
        simp only [corruptRouter, routeNet_inl, hi, ↓reduceIte]
        rfl)]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _), hs⟩
  · rw [hmem (r := .inr (s.stepBackdoor bq).1) (s' := (s.stepBackdoor bq).2) (by
      simp [corruptRouter, IdealFunctionality.toProtocol, fHComAnd, StateT.run,
        Functor.map, StateT.map])]
    exact (fHComAnd_stepBackdoor_bounds hs bq
      (Nat.le_of_succ_le (Nat.le_of_succ_le hq))).imp_left Nat.succ_le_succ

/-- The word-state ideal functionality `(fHComAndWord cap).toProtocol` satisfies
`Computational.ProtocolCap` whenever the absorbed environment `absorbAdversary C S Z` has a
polynomial-time computable unary `WordInterface.requestCost` bound, for every capacity schedule
`cap : ℕ → ℕ` (no computability or growth assumption on `cap`, and no efficiency or
`SteadyAdversaryAdmissible` assumption on `S` or `Z`, `#10521`). Transferred from
`protocolCap_fHComAnd_of_cost` via `eval_exec_fHComAndWord_eq` without unfolding `fHComAndWord`. -/
theorem protocolCap_fHComAndWord_of_cost (cap : ℕ → ℕ) {Q R : Type}
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R}
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort comAndIdealNetPort).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap hcomAndPartyPort hcomAndBackPort
      (fHComAndWord cap).toProtocol S C Z := by
  obtain ⟨L, hL, hfit⟩ := protocolCap_fHComAnd_of_cost cap C Z hcost
  refine ⟨L, hL, fun e State oracle sO s₀ hs₀ => ?_⟩
  let iE := WordInterface.exec hcomAndPartyPort comAndIdealNetPort
  let prog := absorbAdversary C S Z e.secParam e.aux
  refine (repliesFitOn_empty_iff_checkFits _ iE e.replyBound (L e) oracle prog s₀ sO).mpr
    fun hf => ?_
  have heq := eval_exec_fHComAndWord_eq cap (dummyAdversary 2 _ _) C
    (fun _ _ => checkFits iE (L e) prog) e.secParam e.aux
  rw [exec_dummyAdversary, exec_dummyAdversary] at heq
  have hm : false ∈ ((corruptRouter C ((fHComAndWord cap).toProtocol e.secParam C)).run
      (checkFits iE (L e) prog)).eval.support := by
    rw [Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff]
    exact ⟨s₀, hs₀, hf⟩
  rw [heq, Machine.eval_run_eq_bind_closeEval, PMF.mem_support_bind_iff] at hm
  rcases hm with ⟨s₂, hs₂, hf₂⟩
  exact (repliesFitOn_empty_iff_checkFits _ iE e.replyBound (L e) oracle prog s₂ sO).mp
    (hfit e State oracle sO s₂ hs₂) hf₂

/-- For an environment of polynomially bounded unary-computable `WordInterface.requestCost`, every
strict-PPT `AdversaryRequestCostBounded` simulator `S` carries full `Computational.ExecCap` against
`(fHComAndWord cap).toProtocol` for every capacity schedule `cap : ℕ → ℕ` (no computability or
growth assumption on `cap`, no `SteadyAdversaryAdmissible` on `S`, and no `Environment.IsPPT` on
`Z`, `#10521`, `#5293`). -/
theorem execCap_fHComAndWord_of_cost (cap : ℕ → ℕ) {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R}
    (hS : S.IsPPT comAndIdealNetPort control)
    (hScost : AdversaryRequestCostBounded comAndIdealNetPort control S)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomAndPartyPort hcomAndBackPort control
      (fHComAndWord cap).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := hcomAndPartyPort)).replyCapOn_of_cost C Z hcost,
    protocolCap_fHComAndWord_of_cost cap C Z
      (hasPolyRequestCost_absorbAdversary hcomAndPartyPort comAndIdealNetPort control
        hScost C Z hcost)⟩

/-- Steadiness-free composed ideal-side execution cap (`#10521`, `#5293`): for every strict-PPT
`AdversaryRequestCostBounded` simulator `S` and adversary `A` (neither requiring
`SteadyAdversaryAdmissible`) and every environment `Z` with a polynomial-time computable unary
`WordInterface.requestCost` bound (not requiring `Environment.IsPPT`), `compSim S A` carries full
`Computational.ExecCap` against `(fHComAndWord cap).toProtocol` for every `cap : ℕ → ℕ` (no
computability or growth assumption on `cap`). -/
theorem execCap_fHComAndWord_compSim_of_cost (cap : ℕ → ℕ)
    {NetQ NetR Q R : Type} {net : WordPort NetQ NetR} {control : WordPort Q R}
    {S : ExecAdversary 2 HComAndInput HComAndOutput
      HComAndBackdoor (Option HComAndOutput) NetQ NetR}
    {A : Adversary 2 Q R NetQ NetR}
    (hS : S.IsPPT comAndIdealNetPort net)
    (hScost : AdversaryRequestCostBounded comAndIdealNetPort net S)
    (hA : A.IsPPT net control)
    (hAcost : AdversaryRequestCostBounded net control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomAndPartyPort hcomAndBackPort control
      (fHComAndWord cap).toProtocol (compSim S A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost hcomAndPartyPort net comAndIdealNetPort control
      hS hA hAcost C Z hcost,
    protocolCap_fHComAndWord_of_cost cap C Z
      (hasPolyRequestCost_absorbAdversary hcomAndPartyPort comAndIdealNetPort control
        (hScost.compSim hAcost) C Z hcost)⟩

/-- Private helper feeding `isPPT_real_exec_comAndWord_execCut`: for every strict-PPT
`AdversaryRequestCostBounded` adversary `A` (not requiring `SteadyAdversaryAdmissible`) and every
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound (not
requiring `Environment.IsPPT`), the untruncated real execution of `comAndWordProtocol cap` carries
full `Computational.ExecCap` across every static corruption set `C : Finset (Fin 2)`
(`#10521`, `#5293`). Requires `ComputableInPolyTime cap encUnary encNat` (to reuse
`comAndWordProtocol_isPPT`); `PolynomiallyBounded cap` is not required. -/
private theorem execCap_comAndWordProtocol_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : A.IsPPT comAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded comAndRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomAndPartyPort comAndFullNetPort control
      (comAndWordProtocol cap) A C Z :=
  ⟨(hA.liftAdversary (party := hcomAndPartyPort)).replyCapOn_of_cost C Z hcost,
    ((comAndWordProtocol_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex
        (WordPort.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary hcomAndPartyPort comAndRealNetPort control
        hAcost C Z hcost)⟩

/-! ### 3. Concrete and asymptotic emulation into the execution-capped target -/

/-- Intermediate step toward `#1212` (neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; restricted to
`SteadyAdversaryAdmissible` adversaries `#5293`, environments with a uniform polynomial-time unary
`WordInterface.requestCost` bound `#10521`, and the pull-based word-port model over ideal
`fHCom2Word (extCap cap)` with the authenticated proof-announcement check (authOk) in
`ComAndNetQ.sendChallenge` and unauthenticated `ComAndNetQ.deliverChallenge`):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any
`comAndWordExecCutSource`-eligible adversary `A` with `compSim (comAndSimWord cap) A` into
`comAndWordExecCutRuntimeTarget cap control`, with identity budget map and statistical error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ` across all static corruption sets `C : Finset (Fin 2)`.
`PolynomiallyBounded cap` is not required (`#11047`). -/
theorem comAndWord_execCut_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : (comAndWordExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness (comAndWordExecCutRuntimeSource control)
      (comAndWordExecCutRuntimeTarget cap control)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol A (compSim (comAndSimWord cap) A)
      (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) where
  eligible := ⟨isPPT_compSim_comAndSimWord hcap hA.2, trivial⟩
  carry _ _ C Z _ h := ⟨execCap_fHComAndWord_compSim_of_cost cap
    (comAndSimWord_isPPT hcap) (steadyAdversaryAdmissible_comAndSimWord hcap).requestCostBounded
    hA.1 hA.2.requestCostBounded C Z h.1, h.2⟩
  bound κ b C Z draw h :=
    (comAndWord_concreteWitness hcap control hA).bound κ b C Z draw ⟨trivial, h.2⟩

/-- Intermediate step toward `#1212` (same model boundary as `comAndWord_execCut_concreteWitness`:
neither `Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020];
`SteadyAdversaryAdmissible` `#5293`, uniform polynomial-time unary `WordInterface.requestCost`
bound `#10521`, ideal `fHCom2Word (extCap cap)`, and the authOk check in
`ComAndNetQ.sendChallenge`): `Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates`
of `(fHComAndWord cap).toProtocol` by `comAndWordProtocol cap` into
`comAndWordExecCutRuntimeTarget cap control` over any control port, with identity budget map and
statistical error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. `PolynomiallyBounded cap` is not required
(`#11047`). -/
theorem comAndWord_execCut_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (comAndWordExecCutRuntimeSource control)
      (comAndWordExecCutRuntimeTarget cap control)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol
      (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨compSim (comAndSimWord cap) _, comAndWord_execCut_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (asymptotic `Computational.Witness`, neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; restricted to
environments with a uniform polynomial-time unary `WordInterface.requestCost` bound `#10521`, and
the pull-based word-port model over ideal `fHCom2Word (extCap cap)` with the authenticated
proof-announcement check (authOk) in `ComAndNetQ.sendChallenge` and unauthenticated
`ComAndNetQ.deliverChallenge`): `comAndSimWord cap` directly simulates `dummyAdversary` against
`comAndWordProtocol cap` for `(fHComAndWord cap).toProtocol` across all static corruption sets
`C : Finset (Fin 2)` and carries full `Computational.ExecCap` into `comAndWordExecCutTarget` (no
`SteadyAdversaryAdmissible` premise, `#5293`). -/
theorem comAndWord_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomAndPartyPort comAndRealNetPort
      (comAndWordExecCutSource comAndRealNetPort)
      (comAndWordExecCutTarget cap comAndRealNetPort)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR))
      (comAndSimWord cap) where
  eligible := ⟨comAndSimWord_isPPT hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComAndWord_of_cost cap (comAndSimWord_isPPT hcap)
    (steadyAdversaryAdmissible_comAndSimWord hcap).requestCostBounded C Z hZ.2⟩
  close C Z hZ := (comAndWordDummyWitness hcap hcapPoly).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` (asymptotic `Computational.Witness`, neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; restricted to
`SteadyAdversaryAdmissible` adversaries `#5293`, environments with a uniform polynomial-time unary
`WordInterface.requestCost` bound `#10521`, and the pull-based word-port model over ideal
`fHCom2Word (extCap cap)` with the authenticated proof-announcement check (authOk) in
`ComAndNetQ.sendChallenge` and unauthenticated `ComAndNetQ.deliverChallenge`):
`compSim (comAndSimWord cap) A` simulates every `comAndWordExecCutSource`-eligible adversary `A` for
`(fHComAndWord cap).toProtocol` across all static corruption sets `C : Finset (Fin 2)` and carries
full `Computational.ExecCap` into `comAndWordExecCutTarget`. -/
theorem comAndWord_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : (comAndWordExecCutSource control).Eligible control A) :
    Computational.Witness hcomAndPartyPort control
      (comAndWordExecCutSource control) (comAndWordExecCutTarget cap control)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol
      A (compSim (comAndSimWord cap) A) where
  eligible := ⟨isPPT_compSim_comAndSimWord hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComAndWord_compSim_of_cost cap
    (comAndSimWord_isPPT hcap) (steadyAdversaryAdmissible_comAndSimWord hcap).requestCostBounded
    hA.1 hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ := (comAndWordWitness hcap hcapPoly control hA).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` proving asymptotic `Computational.EmulatesOn` (neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; restricted to
`SteadyAdversaryAdmissible` adversaries `#5293`, environments with a uniform polynomial-time unary
`WordInterface.requestCost` bound `#10521`, and the pull-based word-port model over ideal
`fHCom2Word (extCap cap)` with the authenticated proof-announcement check (authOk) in
`ComAndNetQ.sendChallenge` and unauthenticated `ComAndNetQ.deliverChallenge`): uniform strict-PPT
emulation of `(fHComAndWord cap).toProtocol` by `comAndWordProtocol cap` into
`comAndWordExecCutTarget cap control` across all static corruption sets `C : Finset (Fin 2)` and
every control port, with zero computational hardness assumptions. -/
theorem comAndWord_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomAndPartyPort control
      (comAndWordExecCutSource control) (comAndWordExecCutTarget cap control)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol :=
  fun _ hA => ⟨compSim (comAndSimWord cap) _,
    comAndWord_execCut_admissible_witness hcap hcapPoly control hA⟩

/-- Intermediate step toward `#1212` (same model boundary as
`comAndWord_emulatesOn_execCut_admissible`: neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; `SteadyAdversaryAdmissible` `#5293`,
uniform polynomial-time unary `WordInterface.requestCost` bound `#10521`, ideal
`fHCom2Word (extCap cap)`, and the authOk check in `ComAndNetQ.sendChallenge`): transfers
`comAndWord_emulatesOn_execCut_admissible` to the `Computational.Profile.execCut` target for the
abstract ideal functionality `(fHComAnd cap).toProtocol`, matching
`comAndWord_emulatesOn_admissible` in `ComAnd.WordRealize`. Because `fHComAnd` stores uncountable
function state without an `IsPPT` certificate, apply `Computational.Witness.isPPT_ideal_exec` to
`comAndWordExecCutTarget` (`fHComAndWord`) or transfer `isPPT_ideal_exec_comAndWord_execCut` along
`eval_exec_fHComAndWord_eq`. -/
theorem comAndWord_emulatesOn_execCut_fHComAnd_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomAndPartyPort control
      (comAndWordExecCutSource control)
      (Computational.Profile.execCut hcomAndPartyPort hcomAndBackPort control
        (fHComAnd cap).toProtocol)
      (comAndWordProtocol cap) (fHComAnd cap).toProtocol :=
  fun A hA =>
    let w := comAndWord_execCut_admissible_witness hcap hcapPoly control hA
    ⟨compSim (comAndSimWord cap) A, w.eligible,
      fun C Z hZ => ⟨hZ.1, (w.carry C Z hZ).2.1,
        protocolCap_fHComAnd_of_cost cap C Z
          (hasPolyRequestCost_absorbAdversary hcomAndPartyPort comAndIdealNetPort control
            ((steadyAdversaryAdmissible_comAndSimWord hcap).requestCostBounded.compSim
              hA.2.requestCostBounded) C Z hZ.2)⟩,
      fun C Z hZ => (w.close C Z hZ).trans
        (Computational.Close.of_eval_eq (eval_exec_fHComAndWord_eq cap _ C Z))⟩

/-! ### 4. Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`(fHComAndWord cap).toProtocol` with `compSim (comAndSimWord cap) A` for each static corruption
set `C : Finset (Fin 2)` (`#1212`, `#5293`, `#10521`; not ITM UC [Canetti2020]). Proved by absorbing
`A` into `Z` along `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and applying
`isPPT_exec_of_reachable` to `comAndSimWord cap`, so `compSim (comAndSimWord cap) A` itself need not
be strict PPT. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_comAndWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : A.IsPPT comAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded comAndRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComAndInput HComAndOutput Q R}
    (hZ : Z.IsPPT hcomAndPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fHComAndWord cap).toProtocol (compSim (comAndSimWord cap) A) C Z κ z) := by
  have hS := comAndSimWord_isPPT hcap
  have hZA := hZ.absorbAdversary_of_reachable hA C
    ((hA.liftAdversary (party := hcomAndPartyPort)).replyCapOn_of_cost C Z hcost)
  have hcaps := execCap_fHComAndWord_of_cost cap hS
    (steadyAdversaryAdmissible_comAndSimWord hcap).requestCostBounded C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomAndPartyPort comAndRealNetPort control
      hAcost C Z hcost)
  exact (isPPT_exec_of_reachable
    (WordPort.computable_partyIndex (WordPort.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder))
    (fHComAndWord_isPPT hcap).toProtocol hS hZA C hcaps.1 hcaps.2).congr
    fun κ z => by rw [exec_compSim]

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a uniform polynomial-time
computable unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of `comAndWordProtocol cap`
with `A` for each static corruption set `C : Finset (Fin 2)` (`#1212`, `#5293`, `#10521`; not
ITM UC [Canetti2020]). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_comAndWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : A.IsPPT comAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded comAndRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComAndInput HComAndOutput Q R}
    (hZ : Z.IsPPT hcomAndPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomAndPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (comAndWordProtocol cap) A C Z κ z) :=
  have hcaps := execCap_comAndWordProtocol_of_cost hcap hA hAcost C Z hcost
  isPPT_exec_of_reachable
    (WordPort.computable_partyIndex (WordPort.ofDecoder hcomAndInputDecoder hcomAndOutputDecoder))
    (comAndWordProtocol_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
