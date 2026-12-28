/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.WordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `hComProtocol0Word`

`HCom.WordRealize` emulates `fHComWord 0 cap` by `hComProtocol0Word cap` in the dynamic-SID
`fotFixedLen (hComOTLen cap)` hybrid model into the uncapped targets `hComTarget` and
`hComRuntimeTarget`, which impose no `Computational.ExecCap` on the untruncated ideal execution
(#10521). This module defines the shared `Computational.Profile.execCut` target
`hComBitOTExecCutTarget` (also re-exported by the downstream bit-OT leaf `HCom.BitOTExecCut`) and
its runtime-indexed counterpart `hComExecCutRuntimeTarget`, proves the shared ideal-side execution
caps for `fHComWord`, weakens the real-side `hComProtocol0Word` execution cap to
`Cslib.PolynomiallyBounded cap`, restates both the `Computational.RuntimeBudget`-indexed concrete
emulation and the asymptotic emulation into the execution-capped targets, and certifies uniform
closed strict-PPT output laws (`IsPPT encBool`) for both untruncated executions without requiring
`SteadyAdversaryAdmissible` (#1212, #10521).

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Because `fHComWord sender cap` echoes queried slot indices
  and index lists (via `HComOutput.committed` and `HComOutput.openedLin`), it is not globally
  `Machine.IsReplyBounded`, and `Computational.Profile.tests_execCut_iff` on
  `hComBitOTExecCutTarget` retains both `Computational.AdversaryCap` and
  `Computational.ProtocolCap`. Every routed reply of `fHComWord sender cap` encodes in at most
  `2 * |q| + 7` bits of its query word `q` (independently of `sender`, `cap`, `κ`, `C`, and state),
  yielding `protocolCap_fHComWord` and `execCap_fHComWord_of_cost` for every `sender : Fin 2` and
  every `cap : ℕ → ℕ` with no computability or growth hypothesis on `cap`.
* **Steadiness-free composed ideal `ExecCap`.** `execCap_fHComWord_compSim_of_cost` pairs
  `Computational.adversaryCap_compSim_of_cost` with `protocolCap_fHComWord`,
  `AdversaryRequestCostBounded.compSim`, and `hasPolyRequestCost_absorbAdversary`, giving full
  `Computational.ExecCap` for `compSim S A` from strict PPT and `AdversaryRequestCostBounded` of
  `S` and `A` alone (no `SteadyAdversaryAdmissible`, no `Environment.IsPPT`, and no assumption on
  `cap`).
* **Simulator request cost.** `adversaryRequestCostBounded_hComSim0Word` (`HCom.SimWord.PPT`)
  supplies the `cap`-free `3 * |q| + 20` per-activation ideal-network request-cost bound for
  `hComSim0Word cap`.
* **Environment restriction and `AdversaryCap`.** Because a strict-PPT certificate bounds a reply
  only relative to the incoming request and stored state, an environment feeding replies back as
  requests can double their length per round. `hComExecCutSource` adds a polynomial-time computable
  unary-encoded bound on the environment's total `WordInterface.requestCost` over
  `WordInterface.exec hcomPartyPort control` (definitionally equal to `HasPolyRequestCost`, written
  out inline so `UC.PPT.Concrete` need not be publicly imported). The predicate depends only on the
  environment and mentions neither the adversary, simulator, protocol, capacity schedule, nor
  corruption set.
* **Real `ExecCap` under `Cslib.PolynomiallyBounded cap`.** `execCap_hComProtocol0Word_of_cost`
  requires only `Cslib.PolynomiallyBounded cap` (not `ComputableInPolyTime cap encUnary encUnary`):
  majorizing `cap κ ≤ c * (κ + 1) ^ d`, combining the shared reachable fixed-length OT-session
  invariant `FixedLenOTWf` (`msgLen = cap κ + κ` and exact-width `senderMsgs`, so every
  `fotFixedLen` reply fits in `cap κ + κ + 12` bits) with `length_hComHybrid0Word_handle_le` and
  `length_hComHybrid0Word_reply_le` bounds both `encHComHybridWordState` growth and routed reply
  lengths per activation, which integrates along `hasPolyRequestCost_absorbAdversary` to a
  polynomial-time computable reply cap.
* **Closed output laws.** Both `isPPT_ideal_exec_hComWord_execCut` and
  `isPPT_real_exec_hComWord_execCut` require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on `A` (not `SteadyAdversaryAdmissible`): on the ideal side,
  rewriting along `exec_compSim` absorbs `A` into `Z` via
  `Environment.IsPPT.absorbAdversary_of_reachable` before calling `isPPT_exec_of_reachable` on
  `hComSim0Word cap`, so `compSim (hComSim0Word cap) A` itself need not be strict PPT.

The protocol `hComProtocol0Word cap`, simulator `hComSim0Word cap`, and pointwise distinguishing
advantage bound `(κ + 1) * 2⁻¹ ^ κ` (independent of `cap` and of the query count; exact `0`
whenever `0 ∉ C ∨ 1 ∈ C` via `eval_exec_hCom0_dummy_eq_of_not_corruptCommitter`,
`eval_exec_hComProtocol0Word_eq`, and `eval_exec_fHComWord_hComSim0Word_eq`) are unchanged from
`HCom.WordRealize`.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with no computational
hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Hybrid functionality and outer channel (#1212).** String OT remains the local ideal
  `fotFixedLen (hComOTLen cap)` stored in a finite association list via `composeDynWord` (the
  bit-OT realization is `HCom.BitOTExecCut`, which imports this module). Messages between honest
  parties on `HCom.HComNetQ` are authenticated inline rather than factored over an explicit
  authenticated-channel functionality.
* **Adversaries (#5293).** `hComExecCutSource` and `hComExecCutRuntimeSource` retain
  `SteadyAdversaryAdmissible` from `hComSource` so `isPPT_compSim_hComSim0Word` proves target
  eligibility (`hComSource_eligible_dummy` applies definitionally to `dummyAdversary`). The
  standalone cap theorems and both closed strict-PPT output-law theorems drop
  `SteadyAdversaryAdmissible` and require at most `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`.
* **Environments (#10521).** The uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of oracle replies, not only reachable ones, excluding reply-feedback
  strict-PPT environments that `hComSource` admits.
* **Ideal endpoint.** Only the word-state `fHComWord 0 cap` is targeted, matching
  `hComBitOTExecCutTarget`; the abstract functionality `fHCom 0 cap` stores function-valued
  `HComState` and carries no `WordCodec` or `IdealFunctionality.IsPPT` certificate (its execution
  law agrees with `fHComWord 0 cap` via `eval_exec_fHComWord_eq`).
* **Capacity schedule.** `protocolCap_fHComWord`, `execCap_fHComWord_of_cost`, and
  `execCap_fHComWord_compSim_of_cost` hold for an arbitrary `cap : ℕ → ℕ` (as does
  `adversaryRequestCostBounded_hComSim0Word` in `HCom.SimWord.PPT`).
  `execCap_hComProtocol0Word_of_cost` assumes only `Cslib.PolynomiallyBounded cap` (without
  computability, matching the `cap κ + κ`-bit string width). The concrete and asymptotic witnesses,
  emulation, and closed output-law theorems assume `ComputableInPolyTime cap encUnary encUnary`.
* **Static corruption, auxiliary input, and computability.** `C : Finset (Fin 2)` is static (not
  adaptive), and `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers
  rather than non-uniform advice. `hComExecCutSource` and `hComExecCutRuntimeSource` are
  `noncomputable` (inheriting from `hComSource` and `hComRealNetPort`), while
  `hComExecCutRuntimeTarget`, `hComBitOTExecCutTarget`, `hComProtocol0Word`, and `hComSim0Word` are
  computable.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `hComBitOTExecCutTarget`: the shared `Computational.Profile.execCut` target for
  `(fHComWord 0 cap).toProtocol` on `(hcomPartyPort, hcomBackPort)` (preserved under its existing
  name and re-exported by `HCom.BitOTExecCut`).
* `hComExecCutSource`: `hComSource` restricted to environments with a polynomial-time computable
  unary `WordInterface.requestCost` bound.
* `hComExecCutRuntimeSource`, `hComExecCutRuntimeTarget`: `Computational.RuntimeBudget`-indexed
  forms of `hComExecCutSource` and `hComBitOTExecCutTarget` with reply-cap floor `0`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `protocolCap_fHComWord`, `execCap_fHComWord_of_cost`, `execCap_fHComWord_compSim_of_cost`:
  ideal-side `Computational.ProtocolCap` and steadiness-free `Computational.ExecCap` for
  `fHComWord sender cap` at arbitrary `sender : Fin 2` and arbitrary `cap : ℕ → ℕ`.
* `execCap_hComProtocol0Word_of_cost`: real-side `Computational.ExecCap` under
  `Cslib.PolynomiallyBounded cap` alone (without `ComputableInPolyTime cap`,
  `SteadyAdversaryAdmissible`, or `Environment.IsPPT`).
* `hComWord_execCut_concreteWitness`, `hComWord_execCut_concreteEmulates`:
  `Computational.RuntimeBudget`-indexed concrete emulation into `hComExecCutRuntimeTarget` with the
  identity budget map and error `(κ + 1) * 2⁻¹ ^ κ`.
* `hComWord_execCut_dummy_witness`, `hComWord_execCut_admissible_witness`,
  `hComWord_emulatesOn_execCut_admissible`: asymptotic `Computational.Profile.execCut` witnesses
  and `Computational.EmulatesOn` into `hComBitOTExecCutTarget`.
* `isPPT_ideal_exec_hComWord_execCut`, `isPPT_real_exec_hComWord_execCut`: uniform closed
  strict-PPT output laws for the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `fHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM HCom
open Cslib.ForMathlib.List (mem_upsertAssoc_cases)
open scoped NNReal

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): the `Computational.Profile.execCut` target for
`(fHComWord 0 cap).toProtocol` at control port `control` (#10521), using the unrouted backdoor port
`hcomBackPort` so its routed network port is `WordPort.sum hcomPartyPort hcomBackPort` (that is,
`hComIdealNetPort`). Unlike `hComTarget`, it admits a test only when both links of the untruncated
ideal execution carry reply caps. -/
@[expose] def hComBitOTExecCutTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R :=
  Computational.Profile.execCut hcomPartyPort hcomBackPort control (fHComWord 0 cap).toProtocol

/-- Library definition (no cited definition): `hComSource control` restricted to environments whose
total `WordInterface.requestCost` on `WordInterface.exec hcomPartyPort control` is at most a
polynomial-time computable unary function of `(1^κ, z)`, whatever replies they receive (#10521,
#5293). It retains `SteadyAdversaryAdmissible` on adversaries (so `hComSource_eligible_dummy`
applies definitionally), and its `tester` is independent of the adversary, simulator, protocol,
capacity schedule, and corruption set. -/
@[expose] noncomputable def hComExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R :=
  { hComSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): `hComExecCutSource control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (#11047, #1212, #10521). -/
@[expose] noncomputable def hComExecCutRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hComExecCutSource control)
    (fun _ => 0)

/-- Library definition (no cited definition): `hComBitOTExecCutTarget cap control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (#11047, #1212, #10521). -/
@[expose] def hComExecCutRuntimeTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control
    (hComBitOTExecCutTarget cap control) (fun _ => 0)

/-! ### 2. Ideal-side `fHComWord` reply bounds and execution caps -/

private theorem length_optHComOut_le (o : Option HComOutput) :
    (encSilentOption encHComOutput o).length ≤
      (match o with
        | none | some .aborted => 0
        | some (.committed id) => (encNat id).length
        | some (.openedLin ids _) => 2 * (encList encNat ids).length) + 6 := by
  rcases o with _ | (id | ⟨ids, v⟩ | _)
  · decide
  · enc_len [encHComOutput_apply, encHComOutput_toSum]
  · have hv : (encBool v).length = 1 := by cases v <;> rfl
    enc_len [encHComOutput_apply, encHComOutput_toSum, hv]
  · decide

private theorem length_stepInput_reply_le (sender i : Fin 2) (x : HComInput) (s : HComWordState) :
    (hcomPartyPort.reply (s.stepInput sender i x).1).length ≤
      2 * (hcomPartyPort.query (i, x)).length + 6 := by
  have ho := length_optHComOut_le (s.stepInput sender i x).1
  have hprod : (encHComInput x).length ≤ (hcomPartyPort.query (i, x)).length := by
    change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length
    rw [length_encProd]
    dsimp only
    omega
  refine ho.trans ?_
  dsimp only [HComWordState.stepInput]
  split_ifs
  · cases x <;> dsimp only [HComWordState.stepSender] <;>
      first | omega | (split_ifs <;> dsimp only <;> omega)
  · cases x with
    | commit _ _ | openLin _ => exact Nat.add_le_add_right (Nat.zero_le _) 6
    | queryCommit id =>
      have hid : (encNat id).length ≤ (encHComInput (.queryCommit id)).length := by
        enc_len [encHComInput_apply, encHComInput_toSum]
      dsimp only [HComWordState.stepReceiver]
      split_ifs <;> dsimp only <;> omega
    | queryOpen ids =>
      have hids : (encList encNat ids).length ≤ (encHComInput (.queryOpen ids)).length := by
        enc_len [encHComInput_apply, encHComInput_toSum]
      dsimp only [HComWordState.stepReceiver]
      split_ifs
      · cases s.opened.lookup ids <;> dsimp only <;> omega
      · dsimp only
        omega
      · dsimp only
        omega

private theorem length_stepBackdoor_reply_le (bq : HComBackdoor) (s : HComWordState) :
    (hcomBackPort.reply (s.stepBackdoor bq).1).length ≤
      2 * (hcomBackPort.query bq).length + 6 := by
  refine (length_optHComOut_le (s.stepBackdoor bq).1).trans ?_
  cases bq with
  | deliverCommit _ | deliverOpen _ | abort =>
    dsimp only [HComWordState.stepBackdoor]
    first | omega | (split_ifs <;> dsimp only <;> omega)
  | queryCommit id =>
    have hid : (encNat id).length ≤ (encHComBackdoor (.queryCommit id)).length := by
      enc_len [encHComBackdoor_apply, encHComBackdoor_toSum]
    dsimp only [HComWordState.stepBackdoor, hcomBackPort, WordPort.ofDecoder]
    split_ifs <;> dsimp only <;> omega
  | queryOpen ids =>
    have hids : (encList encNat ids).length ≤ (encHComBackdoor (.queryOpen ids)).length := by
      enc_len [encHComBackdoor_apply, encHComBackdoor_toSum]
    dsimp only [HComWordState.stepBackdoor, hcomBackPort, WordPort.ofDecoder]
    cases s.opened.lookup ids <;> dsimp only <;>
      first | omega | (split_ifs <;> dsimp only <;> omega)

private theorem length_fHComWord_routed_reply_le (sender : Fin 2) (cap : ℕ → ℕ)
    (κ b : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput HComBackdoor)
    (s : HComWordState)
    (x : execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput)) q × HComWordState)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fHComWord sender cap).toProtocol κ C)).handle q).run s))) :
    ((WordInterface.exec hcomPartyPort hComIdealNetPort).reply q x.1).length ≤
      2 * ((WordInterface.exec hcomPartyPort hComIdealNetPort).request q).length + 7 := by
  refine (routeCorrupt_step_bounds ((fHComWord sender cap).toProtocol κ C) C WordInterface.empty b
    hcomPartyPort hcomBackPort (fun _ => 0) (fun L => 2 * L + 7) (fun _ => by omega)
    (Nat.zero_le _) hx (fun i req _ r _ hr => ⟨?_, Nat.zero_le _⟩)
    (fun bq _ r _ hr => ⟨?_, Nat.zero_le _⟩)).1.trans_eq (Nat.zero_add _)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    exact (length_stepInput_reply_le sender i req s).trans (by omega)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    exact (length_stepBackdoor_reply_le bq s).trans (by omega)

/-- `fHComWord sender cap` satisfies `Computational.ProtocolCap` whenever the absorbed environment
`absorbAdversary C S Z` has a polynomial-time computable unary `requestCost` bound, because every
routed reply of `fHComWord` encodes in at most `2 * |q| + 7` bits. No computability or growth
assumption on `cap` is required. -/
theorem protocolCap_fHComWord (sender : Fin 2) (cap : ℕ → ℕ) {Q R : Type}
    {S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R}
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort hComIdealNetPort).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap hcomPartyPort hcomBackPort (fHComWord sender cap).toProtocol S C Z :=
  by
  obtain ⟨B, hB, hZ⟩ := hcost
  exact ⟨fun e => 2 * B (e.secParam, e.aux) + 7, by realize_ppt, fun e _ oracle sO s0 _ =>
    repliesFitOn_of_cost
      (fun q s x hq hx =>
        (length_fHComWord_routed_reply_le sender cap e.secParam e.replyBound C q s x hx).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hq)) 7))
      oracle (absorbAdversary C S Z e.secParam e.aux) (hZ e.secParam e.aux) s0 sO⟩

/-- For an environment of polynomially bounded `requestCost`, every strict-PPT,
`AdversaryRequestCostBounded` simulator `S` carries full `Computational.ExecCap` against
`(fHComWord sender cap).toProtocol` (#10521). No computability or growth assumption on `cap` is
required. -/
theorem execCap_fHComWord_of_cost (sender : Fin 2) (cap : ℕ → ℕ) {Q R : Type}
    {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R}
    (hS : S.IsPPT hComIdealNetPort control)
    (hScost : AdversaryRequestCostBounded hComIdealNetPort control S)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcomBackPort control
      (fHComWord sender cap).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost,
    protocolCap_fHComWord sender cap C Z
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hComIdealNetPort control hScost C Z hcost)⟩

/-- Steadiness-free ideal-side execution cap for composed simulators (#10521, #5293): for every
strict-PPT `AdversaryRequestCostBounded` simulator `S` and adversary `A` (without requiring
`SteadyAdversaryAdmissible` or strict PPT of `compSim S A`), and every environment `Z` with a
polynomial-time computable unary `WordInterface.requestCost` bound (without requiring
`Environment.IsPPT`), `compSim S A` carries full `Computational.ExecCap` against
`(fHComWord sender cap).toProtocol`, for every `sender : Fin 2` and every `cap : ℕ → ℕ`. -/
theorem execCap_fHComWord_compSim_of_cost (sender : Fin 2) (cap : ℕ → ℕ)
    {NetQ NetR Q R : Type} {net : WordPort NetQ NetR} {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) NetQ NetR}
    {A : Adversary 2 Q R NetQ NetR}
    (hS : S.IsPPT hComIdealNetPort net)
    (hScost : AdversaryRequestCostBounded hComIdealNetPort net S)
    (hA : A.IsPPT net control)
    (hAcost : AdversaryRequestCostBounded net control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcomBackPort control
      (fHComWord sender cap).toProtocol (compSim S A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost hcomPartyPort net hComIdealNetPort control
      hS hA hAcost C Z hcost,
    protocolCap_fHComWord sender cap C Z
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hComIdealNetPort control
        (hScost.compSim hAcost) C Z hcost)⟩

/-! ### 3. Real-side execution cap under `Cslib.PolynomiallyBounded cap` -/

private noncomputable abbrev otRoutedIface :=
  WordInterface.protocol fotFixedLenPartyPort fotFixedLenIdealNetPort

private noncomputable abbrev otSessIface :=
  WordInterface.dynSession Decoder.nat otRoutedIface

private noncomputable abbrev otDynIface :=
  WordInterface.net (WordPort.dynParty Decoder.nat fotFixedLenPartyPort)

/-- Reachable well-formedness for a `fotFixedLen` session table. -/
private abbrev otTableWf (l : ℕ) (tbl : List (ℕ × FixedLenOTState)) : Prop :=
  ∀ p ∈ tbl, FixedLenOTWf l p.2

private theorem step_otRouter_wf {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sid : ℕ) (e : (Fin 2 × OTInput (List Bool)) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (tbl : List (ℕ × FixedLenOTState))
    (ht : otTableWf (hComOTLen cap κ) tbl) :
    ∃ (r : protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) e)
      (tbl' : (dynSessionRouterWord (SID := ℕ) C
        ((fotFixedLen (hComOTLen cap)).toProtocol κ C)).State),
      ((dynSessionRouterWord (SID := ℕ) C
        ((fotFixedLen (hComOTLen cap)).toProtocol κ C)).handle (sid, e)).run tbl = pure (r, tbl') ∧
        otTableWf (hComOTLen cap κ) tbl' ∧
        (otSessIface.reply (sid, e) r).length ≤ hComOTLen cap κ + 12 := by
  set l := hComOTLen cap κ
  let st : FixedLenOTState := (tbl.lookup sid).getD { msgLen := l }
  have hwf : FixedLenOTWf l st := by
    cases hl : tbl.lookup sid with
    | none => simpa only [st, hl, Option.getD_none] using fixedLenOTWf_init l
    | some s =>
      obtain ⟨_, _, htbl, _⟩ := List.lookup_eq_some_iff.mp hl
      simpa only [st, hl, Option.getD_some] using ht (sid, s) (htbl ▸ by simp)
  have hnone : (fotFixedLenPartyPort.reply none).length = 0 :=
    length_fotFixedLenPartyPort_reply none
  obtain ⟨r, st', heq, hwf', hr⟩ : ∃ (r : _) (st' : FixedLenOTState),
      ((corruptRouter C ((fotFixedLen (hComOTLen cap)).toProtocol κ C)).handle e).run st =
        pure (r, st') ∧ FixedLenOTWf l st' ∧ (otRoutedIface.reply e r).length ≤ l + 12 := by
    rcases e with ⟨i, x⟩ | ⟨i, x⟩ | bq
    · by_cases hi : i ∈ C
      · refine ⟨none, st, ?_, hwf, ?_⟩
        · rw [corruptRouter_handle_inl_of_mem _ _ hi]
          rfl
        · change (fotFixedLenPartyPort.reply none).length ≤ _
          omega
      · have h := fixedLenOTWf_input i x hwf
        refine ⟨_, _, ?_, h.1, h.2.trans (by omega)⟩
        rw [corruptRouter_handle_inl_of_notMem _ _ hi]
        rfl
    · by_cases hi : i ∈ C
      · have h := fixedLenOTWf_input i x hwf
        refine ⟨.inl _, _, ?_, h.1, Nat.succ_le_succ (h.2.trans (by omega))⟩
        rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
        rfl
      · refine ⟨.inl none, st, ?_, hwf, Nat.succ_le_succ (by omega)⟩
        rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        rfl
    · have h := fixedLenOTWf_backdoor bq hwf
      exact ⟨.inr _, _, rfl, h.1, Nat.succ_le_succ (h.2.trans (by omega))⟩
  refine ⟨r, Cslib.ForMathlib.List.upsertAssoc sid st' tbl, ?_, fun p hp =>
    (mem_upsertAssoc_cases hp).elim (fun h => h ▸ hwf') (ht p), hr⟩
  cases hl : tbl.lookup sid <;>
    simp only [dynSessionRouterWord, parFinLazyWord, StateT.run, hl, st, Option.getD_some,
      Option.getD_none, corruptRouter, IdealFunctionality.toProtocol, fotFixedLen,
      ProbOracleComp.sample_pure, pure_bind] at heq ⊢ <;>
    rw [heq, pure_bind]

private theorem runFrom_otRouter_wf {cap : ℕ → ℕ} {κ b : ℕ} {C : Finset (Fin 2)} {α : Type}
    (prog : ProbOracleComp (SSP.dynSessionSpec ℕ
      (protocolSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))) α)
    (tbl : (dynSessionRouterWord (SID := ℕ) C ((fotFixedLen (hComOTLen cap)).toProtocol κ C)).State)
    (ht : otTableWf (hComOTLen cap κ) tbl)
    {x : α ×
      (dynSessionRouterWord (SID := ℕ) C ((fotFixedLen (hComOTLen cap)).toProtocol κ C)).State}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      ((dynSessionRouterWord (SID := ℕ) C
        ((fotFixedLen (hComOTLen cap)).toProtocol κ C)).runFrom prog tbl))) :
    x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith otSessIface (hComOTLen cap κ + 12) prog) ∧
      otTableWf (hComOTLen cap κ) x.2 := by
  let M := dynSessionRouterWord (SID := ℕ) C ((fotFixedLen (hComOTLen cap)).toProtocol κ C)
  change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
    (M.runFrom prog tbl)) at hx
  induction prog using ProbOracleComp.induction generalizing tbl with
  | pure a =>
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], ht⟩
  | sample_bind _ _ ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left] at hx
    obtain ⟨u, -, hu⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
    exact ⟨WordInterface.mem_lowerWith_bind_iff.mpr ⟨u,
      by simp [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample], (ih u tbl ht hu).1⟩,
      (ih u tbl ht hu).2⟩
  | query_bind q _ ih =>
    obtain ⟨r, tbl', heq, ht', hrep⟩ := step_otRouter_wf q.1 q.2 tbl ht
    rw [Machine.runFrom_bind, Machine.runFrom_query] at hx
    have heq' : (M.handle q).run tbl = pure (r, tbl') := heq
    rw [heq', pure_bind] at hx
    exact ⟨WordInterface.mem_lowerWith_bind_iff.mpr
      ⟨r, WordInterface.mem_support_lowerWith_query otSessIface q r _ hrep,
        (ih r tbl' ht' hx).1⟩, (ih r tbl' ht' hx).2⟩

private theorem step_hComProtocol0Word_unrouted (cap : ℕ → ℕ) (κ b : ℕ) (C : Finset (Fin 2))
    (pq : (Fin 2 × HComInput) ⊕ HComCompNetQ)
    (st : (hComProtocol0Word cap κ C).State) (ht : otTableWf (hComOTLen cap κ) st.2)
    {z : protocolSpec 2 HComInput HComOutput HComCompNetQ HComCompNetR pq ×
      (hComProtocol0Word cap κ C).State}
    (hz : z ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((hComProtocol0Word cap κ C).handle pq).run st))) :
    let G0 := 64 * ((κ + 1) * (2 * (cap κ + κ) + 13))
    let reqLen := ((WordInterface.protocol hcomPartyPort hComCompNetPort).request pq).length
    ((WordInterface.protocol hcomPartyPort hComCompNetPort).reply pq z.1).length ≤
        (encHComHybridWordState st.1).length + (18 * reqLen + G0 + 5) ∧
      (encHComHybridWordState z.2.1).length ≤
        (encHComHybridWordState st.1).length + (18 * reqLen + G0 + 5) ∧
      otTableWf (hComOTLen cap κ) z.2.2 := by
  rcases st with ⟨s, tbl⟩
  set l := hComOTLen cap κ
  have hG0 : 64 * ((κ + 1) * (cap κ + κ + (l + 12) + 1)) =
      64 * ((κ + 1) * (2 * (cap κ + κ) + 13)) := by
    dsimp only [l, hComOTLen]
    ring
  have hR (cq : DynSessionCall ℕ 2 (OTInput (List Bool))) :
      ∀ (u : List Bool), u.length ≤ l + 12 → ∀ m,
        otDynIface.decodeReply cq u = some (.delivered m) → m.length ≤ l + 12
    | [], _, _, h | [_], _, _, h => nomatch h
    | _ :: _ :: t, hu, m, h => by
      cases (show some (OTOutput.delivered t) = some (OTOutput.delivered m) from h)
      exact (Nat.le_succ _).trans ((Nat.le_succ _).trans hu)
  simp only [hComProtocol0Word, composeDynWord, Machine.comp, StateT.run,
    ProbOracleComp.lowerWith_map] at hz
  obtain ⟨⟨⟨r, s'⟩, tbl'⟩, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
  rcases pq with ⟨i, x⟩ | nq | ⟨sid, rq⟩
  · obtain ⟨hcall, htbl'⟩ := runFrom_otRouter_wf _ tbl ht hv
    dsimp only [dynHybridWrap, hybridWrapWith, StateT.run] at hcall
    rw [support_lowerWith_liftDynParty] at hcall
    have hg := hG0 ▸ length_hComHybrid0Word_handle_le cap κ C otDynIface hR (.inl (i, x)) s hcall
    have hr := length_hComHybrid0Word_reply_le cap κ C otDynIface (.inl (i, x)) s hcall
    simp only [Equiv.prodAssoc_apply, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, Sum.elim_inl] at hg hr ⊢
    exact ⟨by omega, by omega, htbl'⟩
  · obtain ⟨hcall, htbl'⟩ := runFrom_otRouter_wf _ tbl ht hv
    dsimp only [dynHybridWrap, hybridWrapWith, DynNetQ.split, StateT.run] at hcall
    rw [support_lowerWith_liftDynParty] at hcall
    obtain ⟨⟨r₀, s₀⟩, hz₀, heq⟩ := mem_support_lowerWith_stateMap (iI := otDynIface)
      (f := Sum.inl (β := RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
      (m := (hComHybrid0Word cap κ C).handle (.inr nq)) (s := s) (y := (r, s')) hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hg := hG0 ▸ length_hComHybrid0Word_handle_le cap κ C otDynIface hR (.inr nq) s hz₀
    have hr := length_hComHybrid0Word_reply_le cap κ C otDynIface (.inr nq) s hz₀
    have hql : (hComNetPort.query nq).length ≤ (hComCompNetPort.query (.outer nq)).length :=
      Nat.le_succ _
    have hrl : (hComCompNetPort.reply (.inl r₀)).length = (hComNetPort.reply r₀).length + 1 := rfl
    simp only [Equiv.prodAssoc_apply, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, Sum.elim_inr] at hg hr ⊢
    exact ⟨by omega, by omega, htbl'⟩
  · obtain ⟨r₀, tbl₀, heq, htbl', hrep⟩ := step_otRouter_wf sid (.inr rq) tbl ht
    let R := dynSessionRouterWord (SID := ℕ) C ((fotFixedLen (hComOTLen cap)).toProtocol κ C)
    change ((r, s'), tbl') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (R.runFrom ((Sum.inr <$> ProbOracleComp.query (sid, Sum.inr rq)) >>=
        fun a => pure (a, s)) tbl)) at hv
    rw [bind_map_left, Machine.runFrom_bind, Machine.runFrom_query,
      show (R.handle (sid, Sum.inr rq)).run tbl = pure (r₀, tbl₀) from heq,
      pure_bind, Machine.runFrom_pure] at hv
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hv)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have hrl : (hComCompNetPort.reply (.inr r₀)).length =
        (fotFixedLenIdealNetPort.reply r₀).length + 1 := rfl
    have hlG : l + 13 ≤ 64 * ((κ + 1) * (2 * (cap κ + κ) + 13)) := by
      nlinarith [show l = cap κ + κ from rfl]
    simp only [Equiv.prodAssoc_apply, otRoutedIface, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, Sum.elim_inr] at hrep ⊢
    exact ⟨by omega, Nat.le_add_right _ _, htbl'⟩

private theorem step_hComProtocol0Word_wf (cap : ℕ → ℕ) (κ b : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput HComCompNetQ)
    (st : (corruptRouter C (hComProtocol0Word cap κ C)).State)
    (ht : otTableWf (hComOTLen cap κ) st.2)
    {y : execSpec 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR) q × (corruptRouter C (hComProtocol0Word cap κ C)).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (hComProtocol0Word cap κ C)).handle q).run st))) :
    let G := 64 * ((κ + 1) * (2 * (cap κ + κ) + 13)) + 24
    let reqLen := ((WordInterface.exec hcomPartyPort hComRealNetPort).request q).length
    ((WordInterface.exec hcomPartyPort hComRealNetPort).reply q y.1).length ≤
        (encHComHybridWordState st.1).length + G * (reqLen + 1) ∧
      (encHComHybridWordState y.2.1).length ≤
        (encHComHybridWordState st.1).length + G * (reqLen + 1) ∧
      otTableWf (hComOTLen cap κ) y.2.2 := by
  set G0 := 64 * ((κ + 1) * (2 * (cap κ + κ) + 13))
  have hmul (L : ℕ) : 18 * L + G0 + 6 ≤ (G0 + 24) * (L + 1) := by nlinarith
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _, ht⟩
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hy
      obtain ⟨hr, hg, hwf⟩ := step_hComProtocol0Word_unrouted cap κ b C (.inl (i, x)) st ht hy
      have hm := hmul (hcomPartyPort.query (i, x)).length
      simp only [WordInterface.exec, WordInterface.protocol, WordInterface.sum, WordInterface.net,
        Sum.elim_inl] at hr hg ⊢
      exact ⟨by omega, by omega, hwf⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hy
      obtain ⟨z, hz, rfl⟩ := mem_support_lowerWith_stateMap (iI := WordInterface.empty)
        (f := Sum.inl (β := HComCompNetR))
        (m := (hComProtocol0Word cap κ C).handle (.inl (i, x))) (s := st) (y := y) hy
      obtain ⟨hr, hg, hwf⟩ := step_hComProtocol0Word_unrouted cap κ b C (.inl (i, x)) st ht hz
      have hql : (hComRealNetPort.query (.inl (i, x))).length =
          (hcomPartyPort.query (i, x)).length + 1 := rfl
      have hrl : (hComRealNetPort.reply (.inl z.1)).length =
          (hcomPartyPort.reply z.1).length + 1 := rfl
      have hm := hmul ((hcomPartyPort.query (i, x)).length + 1)
      simp only [WordInterface.exec, WordInterface.protocol, WordInterface.sum, WordInterface.net,
        Sum.elim_inl, Sum.elim_inr, hql, hrl] at hr hg ⊢
      exact ⟨by omega, by omega, hwf⟩
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      have h1 : 1 ≤ (G0 + 24) * ((hComRealNetPort.query (.inl (i, x))).length + 1) := by nlinarith
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inr]
      exact ⟨(show (hComRealNetPort.reply (.inl none)).length = 1 from rfl).le.trans
        (by omega), Nat.le_add_right _ _, ht⟩
  · rw [corruptRouter_handle_inr_inr] at hy
    obtain ⟨z, hz, rfl⟩ := mem_support_lowerWith_stateMap (iI := WordInterface.empty)
      (f := Sum.inr (α := Option HComOutput))
      (m := (hComProtocol0Word cap κ C).handle (.inr nq)) (s := st) (y := y) hy
    obtain ⟨hr, hg, hwf⟩ := step_hComProtocol0Word_unrouted cap κ b C (.inr nq) st ht hz
    have hql : (hComRealNetPort.query (.inr nq)).length = (hComCompNetPort.query nq).length + 1 :=
      rfl
    have hrl : (hComRealNetPort.reply (.inr z.1)).length = (hComCompNetPort.reply z.1).length + 1 :=
      rfl
    have hm := hmul ((hComCompNetPort.query nq).length + 1)
    simp only [WordInterface.exec, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      Sum.elim_inr, hql, hrl] at hr hg ⊢
    exact ⟨by omega, by omega, hwf⟩

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (without requiring
`SteadyAdversaryAdmissible`), an environment `Z` with a polynomial-time computable unary
`WordInterface.requestCost` bound (without requiring `Environment.IsPPT`), and any
`Cslib.PolynomiallyBounded` capacity schedule `cap` (without requiring `ComputableInPolyTime cap`),
the untruncated real execution of `hComProtocol0Word cap` carries full `Computational.ExecCap`
across every static corruption set (#10521, #5293). -/
theorem execCap_hComProtocol0Word_of_cost {cap : ℕ → ℕ}
    (hcap : Cslib.PolynomiallyBounded cap) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hComCompNetPort control
      (hComProtocol0Word cap) A C Z := by
  refine ⟨(hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost, ?_⟩
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hcap
  obtain ⟨B, hB, hZ⟩ := hasPolyRequestCost_absorbAdversary hcomPartyPort hComRealNetPort control
    hAcost C Z hcost
  let S0 : ℕ := (encHComHybridWordState {}).length
  let G (κ : ℕ) : ℕ := 64 * ((κ + 1) * (2 * (c * (κ + 1) ^ d + κ) + 13)) + 24
  let L (e : EnvParam) : ℕ := S0 + B (e.secParam, e.aux) * G e.secParam
  refine ⟨L, by realize_ppt [L, G], fun e State oracle sO s0 hs0 => ?_⟩
  let M := corruptRouter C (hComProtocol0Word cap e.secParam C)
  let iE := WordInterface.exec hcomPartyPort hComRealNetPort
  have hs0_eq : s0 = ({}, []) := (PMF.mem_support_pure_iff _ _).mp (by
    simpa only [M, corruptRouter, hComProtocol0Word, composeDynWord, Machine.comp, dynHybridWrap,
      hybridWrapWith, hComHybrid0Word, dynSessionRouterWord, parFinLazyWord, pure_bind,
      ProbComp.eval_pure] using hs0)
  have hGle : 64 * ((e.secParam + 1) * (2 * (cap e.secParam + e.secParam) + 13)) + 24 ≤
      G e.secParam := by
    have hc := hcd e.secParam
    dsimp only [G]
    gcongr
  have hrec : ∀ {α : Type} {prog : ProbOracleComp _ α} {k : ℕ},
      OracleComp.IsCostBounded iE.requestCost prog k → ∀ (s : M.State) (sO : State),
        otTableWf (hComOTLen cap e.secParam) s.2 →
        (encHComHybridWordState s.1).length + k * G e.secParam ≤ L e →
        RepliesFitOn M WordInterface.empty iE e.replyBound (L e) oracle prog s sO := fun hk => by
    induction hk with
    | pure a _ => exact fun s sO _ _ => .pure (m := M) a s sO
    | liftBind op cont k _ ih =>
      intro s sO hwf hsz
      rcases op with _ | q
      · exact .coin fun u => ih u s sO hwf
          (by simpa only [WordInterface.requestCost, Sum.elim_inl, Nat.add_zero] using hsz)
      · have hsz' : (encHComHybridWordState s.1).length +
            (k + ((iE.request q).length + 1)) * G e.secParam ≤ L e := hsz
        rw [Nat.add_mul] at hsz'
        have hstep (x : _) (hx : x ∈ (ProbOracleComp.runWith oracle
            (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
              ((M.handle q).run s)) sO).support) :
            (iE.reply q x.1.1).length ≤ L e ∧
              (encHComHybridWordState x.1.2.1).length + k * G e.secParam ≤ L e ∧
              otTableWf (hComOTLen cap e.secParam) x.1.2.2 := by
          obtain ⟨hr, hg, hwf'⟩ := step_hComProtocol0Word_wf cap e.secParam e.replyBound C q s
            hwf (ProbOracleComp.mem_support_of_mem oracle hx)
          have hmul := Nat.mul_le_mul_left ((iE.request q).length + 1) hGle
          rw [Nat.mul_comm] at hmul
          dsimp only [iE] at hmul hsz' ⊢
          exact ⟨hr.trans (by omega), by omega, hwf'⟩
        exact .query (fun x hx => (hstep x hx).1)
          fun x hx => ih x.1.1 x.1.2 x.2 (hstep x hx).2.2 (hstep x hx).2.1
  exact hrec (hZ e.secParam e.aux) s0 sO (hs0_eq ▸ fun _ hp => nomatch hp) (hs0_eq ▸ le_rfl)

/-! ### 4. Concrete and asymptotic emulation into the execution-capped target -/

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fotFixedLen (hComOTLen cap)` with inline authenticated outer channels;
`SteadyAdversaryAdmissible` adversaries `#5293` and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing every `hComExecCutSource`-eligible adversary `A` with
`compSim (hComSim0Word cap) A` into `hComExecCutRuntimeTarget cap control`, with the identity
budget map and error `(κ + 1) * 2⁻¹ ^ κ`. -/
theorem hComWord_execCut_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness (hComExecCutRuntimeSource control)
      (hComExecCutRuntimeTarget cap control) (hComProtocol0Word cap)
      (fHComWord 0 cap).toProtocol A (compSim (hComSim0Word cap) A)
      (fun _ b => b) (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) where
  eligible := ⟨isPPT_compSim_hComSim0Word hcap hA.2, trivial⟩
  carry _ _ C Z _ h :=
    ⟨execCap_fHComWord_compSim_of_cost 0 cap (hComSim0Word_isPPT hcap)
      (adversaryRequestCostBounded_hComSim0Word cap) hA.1 hA.2.requestCostBounded C Z h.1, h.2⟩
  bound κ b C Z draw h :=
    (hComWord_concreteWitness hcap control hA).bound κ b C Z draw ⟨trivial, h.2⟩

/-- Intermediate step toward `#1212` (same model boundary as `hComWord_execCut_concreteWitness`:
ideal `fotFixedLen (hComOTLen cap)`, inline authenticated outer channels, static corruption,
`SteadyAdversaryAdmissible` `#5293`, polynomial-time unary environment `WordInterface.requestCost`
bound `#10521`; neither `Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC
[Canetti2020]): `Computational.ConcreteEmulates` of `(fHComWord 0 cap).toProtocol` by
`hComProtocol0Word cap` into `hComExecCutRuntimeTarget cap control` over any control port, with the
identity budget map and error `(κ + 1) * 2⁻¹ ^ κ`. -/
theorem hComWord_execCut_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComExecCutRuntimeSource control)
      (hComExecCutRuntimeTarget cap control) (hComProtocol0Word cap)
      (fHComWord 0 cap).toProtocol
      (fun _ b => b) (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨_, hComWord_execCut_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fotFixedLen (hComOTLen cap)` with inline authenticated outer channels and
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]):
`hComSim0Word cap` simulates `dummyAdversary` against `hComProtocol0Word cap` and carries full
`Computational.ExecCap` into `hComBitOTExecCutTarget cap hComRealNetPort`. -/
theorem hComWord_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hComRealNetPort
      (hComExecCutSource hComRealNetPort) (hComBitOTExecCutTarget cap hComRealNetPort)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
        (RoutedNetR HComOutput HComCompNetR))
      (hComSim0Word cap) where
  eligible := ⟨hComSim0Word_isPPT hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_of_cost 0 cap (hComSim0Word_isPPT hcap)
    (adversaryRequestCostBounded_hComSim0Word cap) C Z hZ.2⟩
  close C Z hZ := (hComWordDummyWitness hcap).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` (same model boundary as `hComWord_execCut_dummy_witness`, plus
`SteadyAdversaryAdmissible` adversaries `#5293` and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `compSim (hComSim0Word cap) A` simulates every
`hComExecCutSource`-eligible adversary `A` for every static `C : Finset (Fin 2)` and carries full
`Computational.ExecCap` into `hComBitOTExecCutTarget cap control`. -/
theorem hComWord_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComExecCutSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control
      (hComExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol
      A (compSim (hComSim0Word cap) A) where
  eligible := ⟨isPPT_compSim_hComSim0Word hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_compSim_of_cost 0 cap (hComSim0Word_isPPT hcap)
    (adversaryRequestCostBounded_hComSim0Word cap) hA.1 hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ := (hComWordWitness hcap control hA).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fotFixedLen (hComOTLen cap)` with inline authenticated outer channels,
`SteadyAdversaryAdmissible` adversaries `#5293`, and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fHComWord 0 cap).toProtocol` by `hComProtocol0Word cap` into `hComBitOTExecCutTarget cap control`,
for every static corruption set `C : Finset (Fin 2)` and every control port, with no computational
hardness assumption. -/
theorem hComWord_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control
      (hComExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol :=
  fun _ hA => ⟨_, hComWord_execCut_admissible_witness hcap control hA⟩

/-! ### 5. Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a polynomial-time computable
unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in `(1^κ, z)`
realizes the output law of the untruncated ideal execution of `(fHComWord 0 cap).toProtocol` with
`compSim (hComSim0Word cap) A` across every static corruption set (#1212, #10521, #5293; not ITM UC
[Canetti2020]). Absorbs `A` into `Z` along `exec_compSim` so `compSim (hComSim0Word cap) A` itself
need not be strict PPT. -/
theorem isPPT_ideal_exec_hComWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) A) C Z κ z := by
  have hS := hComSim0Word_isPPT hcap
  have hcaps := execCap_fHComWord_of_cost 0 cap hS
    (adversaryRequestCostBounded_hComSim0Word cap) C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomPartyPort hComRealNetPort control hAcost C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a polynomial-time computable
unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in `(1^κ, z)`
realizes the output law of the untruncated real execution of `hComProtocol0Word cap` with `A`
across every static corruption set (#1212, #10521, #5293; not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_hComWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z => exec (hComProtocol0Word cap) A C Z κ z :=
  have hcaps := execCap_hComProtocol0Word_of_cost hcap.polynomiallyBounded hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (hComProtocol0Word_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
