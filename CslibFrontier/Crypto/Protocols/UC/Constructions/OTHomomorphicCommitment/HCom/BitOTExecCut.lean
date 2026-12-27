/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTWordRealize
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `fHComWord` over Bit OT

`HCom.BitOTWordRealize` emulates `Cslib.Crypto.Protocols.UC.fHComWord 0 cap` directly over nested
dynamic-SID 1-out-of-2 bit OT (`Cslib.Crypto.Protocols.UC.fot` on Booleans) by
`Cslib.Crypto.Protocols.UC.hComBitOTWordProtocol cap` into the uncapped target
`Cslib.Crypto.Protocols.UC.hComTarget`, which imposes no
`Cslib.Crypto.Protocols.UC.Computational.ExecCap` on the untruncated ideal execution
(#10521). This module restates the emulation into the
`Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` target
`Cslib.Crypto.Protocols.UC.hComBitOTExecCutTarget` and certifies that both untruncated closed
executions have uniform strict-PPT output laws (#1212), mirroring `JointStateSignature.Realize`.

## Where the caps come from

* **Ideal `ProtocolCap`.** Unlike a constant-reply functionality, `fHComWord sender cap` echoes the
  queried slot index `id` on `.queryCommit id` and the queried index list `ids` on `.queryOpen ids`
  (via `some (.committed id)` and `some (.openedLin ids v)`), so `ProtocolCap` does not hold
  unconditionally for an arbitrary self-echoing simulator, and
  `Computational.Profile.tests_execCut_iff` on `hComBitOTExecCutTarget` retains both
  `AdversaryCap` and `ProtocolCap`. However, every routed reply of `fHComWord` encodes in at most
  `2 * |q| + 7` bits of its query word `q` (independently of `sender`, `cap`, `κ`, `C`, and state).
  Hence `Computational.ProtocolCap` holds whenever the absorbed environment `absorbAdversary C S Z`
  has a polynomial-time computable unary `requestCost` bound, with no computability or growth
  assumption on `cap`.
* **Simulator request cost.** In `hComBitOTSimWord cap`, party queries and inner string-OT session
  queries `.inr (.sub sid sq)` make zero calls to `hComIdealNetPort`, and outer queries
  `.inr (.outer nq)` invoke `HComSimWordState.netHandle`, whose ideal-network `requestCost` is at
  most `3 * |nq| + 32` independently of `cap`, `κ`, `C`, and state. Thus
  `adversaryRequestCostBounded_hComBitOTSimWord` holds for every `cap : ℕ → ℕ`.
* **Ideal `AdversaryCap` and `ExecCap`.** Because a strict-PPT certificate bounds a reply only
  relative to the request and stored state, an environment feeding replies back as requests can
  double their length per round. The simulator-independent source profile `hComBitOTExecCutSource`
  therefore adds a polynomial-time computable unary bound on the environment's total
  `WordInterface.requestCost`. Under it every strict-PPT, `AdversaryRequestCostBounded` simulator
  carries full `ExecCap` against `fHComWord` (again for any `cap : ℕ → ℕ`), and
  `hComBitOTWord_execCut_admissible_witness` lifts it to `compSim (hComBitOTSimWord cap) A` by
  transporting the request-cost bound through `A` and `hComBitOTSimWord cap`.
* **Real `ExecCap`.** On the real side, `hComBitOTWordProtocol cap` echoes queried index lists as
  well, so `execCap_hComBitOTWordProtocol_of_cost` transports the environment's request-cost bound
  through any `AdversaryRequestCostBounded` strict-PPT adversary `A` and applies
  `Machine.IsPPTFamily.replyCapOn_of_cost` to `hComBitOTWordProtocol_isPPT hcap`.

The simulators are unchanged from `HCom.BitOTWordRealize`, so the unconditional distinguishing
advantage bound remains `max (κ + 1) (2 * κ) * 2⁻¹ ^ κ` (and exact `0` when
`(0 : Fin 2) ∈ C ↔ (1 : Fin 2) ∈ C`).

## Model boundary

Every result is an intermediate step toward #1212, neither
`Cslib.Crypto.Protocols.UC.Computational.Realizes` nor
`Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation`, in this library's two-party,
single-session, static-corruption (`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port
UC model, with no computational hardness assumption. No equivalence with interactive Turing machine
UC [Canetti2020] is claimed. The remaining restrictions are:

* **Adversaries (#5293):** `SteadyAdversaryAdmissible` in `hComBitOTExecCutSource`, inherited from
  `hComBitOTSource` (`execCap_hComBitOTWordProtocol_of_cost` requires only the weaker
  `AdversaryRequestCostBounded`).
* **Environments (#10521):** the uniform request-cost bound on `Z` holds over every sequence of
  replies, not only reachable ones, so it excludes some strict-PPT environments that
  `hComBitOTSource` admits.
* **Pull-based execution and inline authenticated channels:** executions are pull-based rather than
  ITM-scheduled (with sequential setup-before-commit/open delivery via explicit network queries),
  and honest-party messages on both `HCom.HComNetQ` and `StringOTNetQ` are authenticated inline
  rather than factored over an explicit `fauth` functionality.
* **Hybrid functionality:** `hComBitOTWordProtocol cap` sits directly over nested dynamic-SID
  `fot Bool` (no `fotFixedLen` string-OT hybrid remains).
* **Static corruption and auxiliary input:** `C : Finset (Fin 2)` is static (not adaptive), and
  `Computational.Close` quantifies over uniform strict-PPT samplers rather than non-uniform advice.
* **Capacity schedule:** `adversaryRequestCostBounded_hComBitOTSimWord` (along with the internal
  `fHComWord` routed-reply bound) holds for an arbitrary `cap : ℕ → ℕ`. The real-side cap,
  witnesses, emulation, and closed-execution PPT theorems require
  `ComputableInPolyTime cap encUnary encUnary` (matching the string width `cap κ + κ`, which already
  implies polynomial growth; no separate `PolynomiallyBounded cap` hypothesis is added).

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComBitOTExecCutSource`: `hComBitOTSource` extended with a
  polynomial-time unary `WordInterface.requestCost` bound on the environment.
* `Cslib.Crypto.Protocols.UC.hComBitOTExecCutTarget`: the `Computational.Profile.execCut` target
  for `(fHComWord 0 cap).toProtocol` on `(hcomPartyPort, hcomBackPort)` (whose routed network port
  is `hComIdealNetPort`).

## Main results

* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_hComBitOTSimWord`: simulator
  ideal-network request-cost bound (no assumption on `cap`).
* `Cslib.Crypto.Protocols.UC.execCap_hComBitOTWordProtocol_of_cost`: real-side execution cap.
* `Cslib.Crypto.Protocols.UC.hComBitOTWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.hComBitOTWord_emulatesOn_execCut_admissible`: `Profile.execCut`
  witnesses and `Computational.EmulatesOn` for `(fHComWord 0 cap).toProtocol` over `fot Bool`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_hComBitOTWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_hComBitOTWord_execCut`: uniform closed strict-PPT
  output laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  UC realization and composition in the hybrid model, adapted here to this library's word-port
  framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `Cslib.Crypto.Protocols.UC.fHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM HCom

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): `hComBitOTSource control` restricted to environments
whose total `WordInterface.requestCost` on `WordInterface.exec hcomPartyPort control` is at most a
polynomial-time computable unary function of `(1^κ, z)`, whatever replies they receive (#10521).
The condition is independent of the adversary, simulator, protocol, and corruption set. -/
@[expose] noncomputable def hComBitOTExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R :=
  { hComBitOTSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): the `Computational.Profile.execCut` target for
`(fHComWord 0 cap).toProtocol` at control port `control` (#10521), using the unrouted backdoor port
`hcomBackPort` so its routed network port is `WordPort.sum hcomPartyPort hcomBackPort` (that is,
`hComIdealNetPort`). Unlike `hComTarget`, it admits a test only when both links of the untruncated
ideal execution carry reply caps. -/
@[expose] def hComBitOTExecCutTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R :=
  Computational.Profile.execCut hcomPartyPort hcomBackPort control (fHComWord 0 cap).toProtocol

/-! ### 2. Request-cost transport and `fHComWord` reply bounds -/

/-- Transport a polynomial-time unary request-cost bound through `absorbAdversary C A` whenever `A`
satisfies `AdversaryRequestCostBounded`. -/
private theorem exists_requestCost_absorbAdversary {n : ℕ} {In Out NetQ NetR Q R : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {control : WordPort Q R} {A : Adversary n Q R NetQ NetR}
    (hA : AdversaryRequestCostBounded net control A) (C : Finset (Fin n))
    {Z : Environment n In Out Q R}
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec party control).requestCost (Z κ z) (B (κ, z))) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec party net).requestCost (absorbAdversary C A Z κ z) (B (κ, z)) := by
  obtain ⟨budget, hbudget, hsends⟩ := hA
  obtain ⟨B, hB, hZ⟩ := hcost
  obtain ⟨c, d, hle⟩ := hbudget.exists_le
  let param (κ : ℕ) : PPTParam n := ⟨κ, 0, C⟩
  let step (p : ℕ × List Bool) : ℕ :=
    c * (2 * (encPPTParam n (param p.1)).length + B p + 2) ^ d
  have hparam : ComputableInPolyTime (fun p : ℕ × List Bool => param p.1)
      (encProd encUnary encBits) (encPPTParam n) := by
    dsimp only [param]
    fun_prop
  refine ⟨fun p => B p * max 1 (step p), by realize_ppt [step], fun κ z =>
    isCostBounded_absorbAdversary_of_inv party net control A C Z κ z (B (κ, z)) (step (κ, z))
      (fun _ => True) (fun _ _ => trivial) (fun q s _ hq => ⟨?_, fun _ _ => trivial⟩) (hZ κ z)⟩
  have h := hsends (param κ) (control.query q) s
  rw [control.queryDecoder.decode_enc] at h
  refine h.mono ((hle (param κ, control.query q)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))
  enc_len

private theorem repliesFitOn_of_cost_linear {ιI ιE α State : Type} {I : ιI → Type}
    {E : ιE → Type} (m : Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (b c d B : ℕ) (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (hstep : ∀ q s (x : E q × m.State),
      x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iE.reply q x.1).length ≤ c * (iE.request q).length + d)
    (prog : ProbOracleComp E α) (s : m.State) (sO : State)
    (hprog : OracleComp.IsCostBounded iE.requestCost prog B) :
    RepliesFitOn m iI iE b (c * B + d) oracle prog s sO := by
  induction prog generalizing s sO with
  | pure a => exact .pure a s sO
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
    cases op with
    | inl _ =>
      exact .coin fun a => ih a s sO ((hcont a).mono (Nat.sub_le _ _))
    | inr q =>
      have hq : (iE.request q).length ≤ B := Nat.le_of_succ_le hle
      exact .query
        (fun x hx => (hstep q s x.1 (ProbOracleComp.mem_support_of_mem oracle hx)).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left c hq) d))
        (fun x _ => ih x.1.1 x.1.2 x.2 ((hcont x.1.1).mono (Nat.sub_le _ _)))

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

/-! ### 3. Request-cost bound for `hComBitOTSimWord` -/

private noncomputable abbrev idealReqCost :
    ℕ ⊕ RoutedNetQ 2 HComInput HComBackdoor → ℕ :=
  (WordInterface.net hComIdealNetPort).requestCost

private theorem isCostBounded_qIdeal_bind {α : Type} (q : RoutedNetQ 2 HComInput HComBackdoor)
    {k : RoutedNetR HComOutput (Option HComOutput) → ProbOracleComp HComIdealNetSpec α} {m B : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded idealReqCost (k r) m)
    (hq : (hComIdealNetPort.query q).length + 1 + m ≤ B) :
    OracleComp.IsCostBounded idealReqCost (qIdeal q >>= k) B :=
  ((OracleComp.IsCostBounded.query (Sum.inr q)).bind hk).mono hq

private theorem length_idealNet_abort :
    (hComIdealNetPort.query (.inr .abort)).length ≤ 8 := by
  decide

private theorem length_idealNet_commit (id : ℕ) (b : Bool) :
    (hComIdealNetPort.query (.inl (0, .commit id b))).length ≤ 2 * (encNat id).length + 10 := by
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  change (false :: encProd (encFinEnum (Fin 2)) encHComInput (0, .commit id b)).length ≤ _
  enc_len [encFinEnum_fin_apply, encHComInput_apply, encHComInput_toSum, hb]

private theorem length_idealNet_openLin (ids : List ℕ) :
    (hComIdealNetPort.query (.inl (0, .openLin ids))).length ≤
      (encList encNat ids).length + 10 := by
  change (false :: encProd (encFinEnum (Fin 2)) encHComInput (0, .openLin ids)).length ≤ _
  enc_len [encFinEnum_fin_apply, encHComInput_apply, encHComInput_toSum]

private theorem length_idealNet_backdoor_le (bq : HComBackdoor) :
    (hComIdealNetPort.query (.inr bq)).length ≤
      (match bq with
        | .queryCommit id | .deliverCommit id => (encNat id).length
        | .queryOpen ids | .deliverOpen ids => (encList encNat ids).length
        | .abort => 0) + 10 := by
  have hu : (encUnit ()).length = 0 := rfl
  cases bq <;> change (true :: encHComBackdoor _).length ≤ _ <;>
    enc_len [encHComBackdoor_apply, encHComBackdoor_toSum, hu]

private theorem isCostBounded_settleOpen (κ : ℕ) (ids : List ℕ) (y : Bool)
    (tag delta : List Bool) (s : HComSimWordState) :
    OracleComp.IsCostBounded idealReqCost (s.settleOpen κ ids y tag delta)
      (2 * (encList encNat ids).length + 24) := by
  have ho := length_idealNet_openLin ids
  have hd : (hComIdealNetPort.query (.inr (.deliverOpen ids))).length ≤
      (encList encNat ids).length + 10 := length_idealNet_backdoor_le (.deliverOpen ids)
  have ha := length_idealNet_abort
  dsimp only [HComSimWordState.settleOpen]
  split_ifs
  · exact isCostBounded_qIdeal_bind _ (fun _ =>
      isCostBounded_qIdeal_bind _ (fun _ => .pure _ 0) le_rfl) (by omega)
  · exact isCostBounded_qIdeal_bind _ (fun _ => .pure _ 0) (by omega)

private theorem isCostBounded_hComSim0Word_netHandle (c κ : ℕ) (C : Finset (Fin 2))
    (nq : HComNetQ) (s : HComSimWordState) :
    OracleComp.IsCostBounded idealReqCost (s.netHandle c κ C nq)
      (3 * (hComNetPort.query nq).length + 32) := by
  have ha := length_idealNet_abort
  cases nq with
  | startCommitterSetup | startVerifierSetup => exact .pure _ _
  | sendSetupChallenge =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendSetupChallenge]
    cases s.chalEs <;> dsimp only <;> split_ifs <;> try exact .pure _ _
    all_goals cases pollFixedLenSubState (s.sub.toSub (c + κ)) (4 * κ) with
      | aborted => exact isCostBounded_qIdeal_bind _ (fun _ => .pure _ 0) (by omega)
      | pending => exact .pure _ _
      | ready _ => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
  | sendSetupResponse _ =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendSetupResponse]
    cases s.setupResp <;> dsimp only <;> split_ifs <;> try exact .pure _ _
    all_goals exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
  | verifySetup _ =>
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netVerifySetup]
    cases s.chalEs <;> dsimp only <;> split_ifs <;> try exact .pure _ _
    refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    split_ifs <;> first
      | exact .pure _ _
      | exact isCostBounded_qIdeal_bind _ (fun _ => .pure _ 0) (by omega)
  | sendCommit id =>
    have hid := length_sendCommit_le_hComNetPort id
    have hq : _ ≤ (encNat id).length + 10 := length_idealNet_backdoor_le (.queryCommit id)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendCommit]
    cases s.sentD.lookup id <;> dsimp only <;> split_ifs <;> try exact .pure _ _
    refine isCostBounded_qIdeal_bind (m := 0) _ (fun r => ?_) (by omega)
    rcases r with _ | (_ | (_ | _ | _)) <;>
      first | exact .pure _ 0 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  | recvCommit id d =>
    have hid := length_recvCommit_le_hComNetPort id d
    have hc := length_idealNet_commit id (d ^^ (s.extractedU.getD []).getD id false)
    have hd : _ ≤ (encNat id).length + 10 := length_idealNet_backdoor_le (.deliverCommit id)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netRecvCommit]
    split_ifs <;> first
      | exact .pure _ _
      | exact isCostBounded_qIdeal_bind _ (fun _ =>
          isCostBounded_qIdeal_bind _ (fun _ => .pure _ 0) le_rfl) (by omega)
      | exact isCostBounded_qIdeal_bind _ (fun _ => .pure _ 0) (by omega)
  | sendOpen ids =>
    have hids := length_sendOpen_le_hComNetPort ids
    have hq : _ ≤ (encList encNat ids).length + 10 := length_idealNet_backdoor_le (.queryOpen ids)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netSendOpen]
    cases s.sentOpen.lookup ids <;> dsimp only <;> split_ifs <;> try exact .pure _ _
    refine isCostBounded_qIdeal_bind (m := 0) _ (fun r => ?_) (by omega)
    rcases r with _ | (_ | (_ | _ | _)) <;>
      first | exact .pure _ 0 | exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  | recvOpen ids y tag =>
    have hids := length_recvOpen_le_hComNetPort ids y tag
    have hd : _ ≤ (encList encNat ids).length + 10 := length_idealNet_backdoor_le (.deliverOpen ids)
    dsimp only [HComSimWordState.netHandle, HComSimWordState.netRecvOpen]
    split_ifs <;> first
      | exact .pure _ _
      | exact (isCostBounded_settleOpen κ ids y tag _ s).mono (by omega)
      | exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          (isCostBounded_settleOpen κ ids y tag _ _).mono (by omega)
      | exact isCostBounded_qIdeal_bind _ (fun _ => .pure _ 0) (by omega)

private def sim0ExtCost : RoutedNetQ 2 HComInput HComCompNetQ → ℕ
  | .inr (.outer nq) => 3 * (hComNetPort.query nq).length + 32
  | _ => 0

private theorem isCostBounded_hComSim0Word (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComInput HComCompNetQ) (s : HComSimWordState) :
    OracleComp.IsCostBounded idealReqCost (((hComSim0Word cap κ C).handle q).run s)
      (sim0ExtCost q) := by
  rcases q with _ | (nq | ⟨_, _⟩)
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isCostBounded_hComSim0Word_netHandle (cap κ) κ C nq s)
  · dsimp only [hComSim0Word, sim0ExtCost]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_sample _ _)
    · exact .pure _ _

private theorem isCostBounded_liftDynSubNet_zero {α : Type} (sid : ℕ)
    (prog : ProbOracleComp StringOT.IdealNetSpec α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) sim0ExtCost)
      (liftDynSubNet (In := HComInput) (Out := HComOutput) (NetQ := HComNetQ) (NetR := HComNetR)
        sid prog) 0 :=
  (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) prog).interpret
    (cost' := Sum.elim (fun _ => 0) sim0ExtCost) fun
      | Sum.inl m => OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => 0) sim0ExtCost) (Sum.inl m)
      | Sum.inr rq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) sim0ExtCost)
            (Sum.inr (Sum.inr (DynNetQ.sub sid rq))))

/-- `hComBitOTSimWord cap` has per-activation ideal-network `requestCost` at most `3 * |q| + 32`,
independently of `cap`, `κ`, `C`, and state (party queries and nested string-OT subroutine queries
emit zero calls to `hComIdealNetPort`). -/
theorem adversaryRequestCostBounded_hComBitOTSimWord (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded hComIdealNetPort hComBitOTRoutedNetPort (hComBitOTSimWord cap) := by
  let budget : PPTParam 2 → List Bool → ℕ := fun _ req =>
    3 * (hComBitOTRoutedNetPort.query (hComBitOTRoutedNetPort.queryDecoder.decode req)).length + 32
  have hB : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := hComBitOTRoutedNetPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [budget]
  refine ⟨budget, hB.polyBounded, fun p req ⟨tbl, sH⟩ => ?_⟩
  change OracleComp.IsCostBounded idealReqCost (Equiv.prodAssoc _ _ _ <$>
    (hComSim0Word cap p.secParam p.corrupted).runFrom
      (((dynHybridSimWord (stringOTSimWord (hComOTLen cap)) p.secParam p.corrupted).handle
        (hComBitOTRoutedNetPort.queryDecoder.decode req)).run tbl) sH) _
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsCostBounded.run_interpret
      (isCostBounded_hComSim0Word cap p.secParam p.corrupted) ?_ sH)
  dsimp only [budget]
  generalize hComBitOTRoutedNetPort.queryDecoder.decode req = q
  rcases q with pq | (nq | ⟨sid, sq⟩)
  · dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run_lift]
    exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) sim0ExtCost)
        (Sum.inr (Sum.inl pq)))).bind_pure).mono (Nat.zero_le _)
  · dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run_lift]
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) sim0ExtCost)
        (Sum.inr (Sum.inr (DynNetQ.outer nq))))).bind_pure).mono ?_
    change 3 * (hComNetPort.query nq).length + 32 ≤
      3 * (true :: false :: hComNetPort.query nq).length + 32
    simp only [List.length_cons]
    omega
  · have htbl (t : List (ℕ × StringOTSimWordState)) :
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) sim0ExtCost)
          (((dynHybridSimWord (Out := HComOutput) (NetR := HComNetR)
            (stringOTSimWord (hComOTLen cap)) p.secParam p.corrupted).handle
            (.inr (.sub sid sq))).run t) 0 := by
      dsimp only [dynHybridSimWord, dynHybridSimWordMachine, stringOTSimWord, StateT.run]
      cases t.lookup sid with
      | some st => exact (OracleComp.IsCostBounded.pure st 0).bind_zero_left fun _ =>
          isCostBounded_liftDynSubNet_zero sid _
      | none => exact (ProbOracleComp.isCostBounded_sample _ _).bind_zero_left fun _ =>
          isCostBounded_liftDynSubNet_zero sid _
    exact (htbl tbl).mono (Nat.zero_le _)

/-! ### 4. Ideal-side execution caps -/

/-- `fHComWord sender cap` satisfies `Computational.ProtocolCap` whenever the absorbed environment
`absorbAdversary C S Z` has a polynomial-time computable unary `requestCost` bound, because every
routed reply of `fHComWord` encodes in at most `2 * |q| + 7` bits. No computability or growth
assumption on `cap` is required. -/
private theorem protocolCap_fHComWord (sender : Fin 2) (cap : ℕ → ℕ) {Q R : Type}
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
    repliesFitOn_of_cost_linear _ WordInterface.empty
      (WordInterface.exec hcomPartyPort hComIdealNetPort) e.replyBound 2 7
      (B (e.secParam, e.aux)) oracle
      (length_fHComWord_routed_reply_le sender cap e.secParam e.replyBound C)
      (absorbAdversary C S Z e.secParam e.aux) s0 sO (hZ e.secParam e.aux)⟩

/-- For an environment of polynomially bounded `requestCost`, every strict-PPT,
`AdversaryRequestCostBounded` simulator `S` carries full `Computational.ExecCap` against
`(fHComWord sender cap).toProtocol` (#10521). No computability or growth assumption on `cap` is
required. -/
private theorem execCap_fHComWord_of_cost (sender : Fin 2) (cap : ℕ → ℕ) {Q R : Type}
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
    protocolCap_fHComWord sender cap C Z (exists_requestCost_absorbAdversary hScost C hcost)⟩

private theorem execCap_fHComWord_compSim_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : SteadyAdversaryAdmissible hComBitOTRoutedNetPort control A) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcomBackPort control
      (fHComWord 0 cap).toProtocol (compSim (hComBitOTSimWord cap) A) C Z := by
  refine ⟨((isPPT_compSim_hComBitOTSimWord hcap hA).liftAdversary
      (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost, ?_⟩
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (hComBitOTSimWord cap) A) Z)
  have habs : absorbAdversary C (compSim (hComBitOTSimWord cap) A) Z =
      absorbAdversary C (hComBitOTSimWord cap) (absorbAdversary C A Z) :=
    funext fun _ => funext fun _ => by
      dsimp only [absorbAdversary, compSim, liftAdversary]
      rw [Machine.liftRight_comp, Machine.link_comp]
  rw [habs]
  exact protocolCap_fHComWord 0 cap C _
    (exists_requestCost_absorbAdversary (adversaryRequestCostBounded_hComBitOTSimWord cap) C
      (exists_requestCost_absorbAdversary hA.requestCostBounded C hcost))

/-! ### 5. Real-side execution cap -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and an environment of polynomially
bounded `requestCost`, the untruncated real execution of `hComBitOTWordProtocol cap` carries full
`Computational.ExecCap` (#10521). -/
theorem execCap_hComBitOTWordProtocol_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : A.IsPPT hComBitOTRoutedNetPort control)
    (hAcost : AdversaryRequestCostBounded hComBitOTRoutedNetPort control A) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hComBitOTRealNetPort control
      (hComBitOTWordProtocol cap) A C Z :=
  ⟨(hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost,
    ((hComBitOTWordProtocol_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex hcomIn)).replyCapOn_of_cost C _
      (exists_requestCost_absorbAdversary hAcost C hcost)⟩

/-! ### 6. Emulation into the execution-capped target -/

/-- Intermediate step of `#1212` (not `Computational.BoundedEmulation`, `Computational.Realizes`, or
ITM UC [Canetti2020]; pull-based word-port model directly over nested dynamic-SID `fot Bool` with
inline authenticated channels and static `C : Finset (Fin 2)`): `hComBitOTSimWord cap` simulates
`dummyAdversary` against `hComBitOTWordProtocol cap` and carries full `Computational.ExecCap` into
`hComBitOTExecCutTarget` (#10521). -/
theorem hComBitOTWord_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hComBitOTRoutedNetPort
      (hComBitOTExecCutSource hComBitOTRoutedNetPort)
      (hComBitOTExecCutTarget cap hComBitOTRoutedNetPort)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComBitOTCompNetQ)
        (RoutedNetR HComOutput HComBitOTCompNetR))
      (hComBitOTSimWord cap) where
  eligible := ⟨hComBitOTSimWord_isPPT hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_of_cost 0 cap (hComBitOTSimWord_isPPT hcap)
    (adversaryRequestCostBounded_hComBitOTSimWord cap) C Z hZ.2⟩
  close C Z hZ := (hComBitOTWordDummyWitness hcap).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step of `#1212` (same restrictions as `hComBitOTWord_execCut_dummy_witness`, plus
`SteadyAdversaryAdmissible` #5293 and the environment `requestCost` bound #10521):
`compSim (hComBitOTSimWord cap) A` simulates every `hComBitOTExecCutSource`-eligible adversary `A`
for every static `C : Finset (Fin 2)` and carries full `Computational.ExecCap` into
`hComBitOTExecCutTarget`. -/
theorem hComBitOTWord_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control
      (hComBitOTExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol
      A (compSim (hComBitOTSimWord cap) A) where
  eligible := ⟨isPPT_compSim_hComBitOTSimWord hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_compSim_of_cost hcap hA.2 C Z hZ.2⟩
  close C Z hZ := (hComBitOTWordWitness hcap control hA).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step of `#1212` (neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]; restricted to `SteadyAdversaryAdmissible` #5293
and environments with polynomial-time unary `requestCost` #10521): uniform strict-PPT emulation of
`(fHComWord 0 cap).toProtocol` by `hComBitOTWordProtocol cap` directly over nested dynamic-SID
`fot Bool` into `hComBitOTExecCutTarget`, for every static corruption set `C : Finset (Fin 2)` and
every control port. -/
theorem hComBitOTWord_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control
      (hComBitOTExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComBitOTWordProtocol cap) (fHComWord 0 cap).toProtocol :=
  fun _ hA => ⟨_, hComBitOTWord_execCut_admissible_witness hcap control hA⟩

/-! ### 7. Strict-PPT output laws of the untruncated executions -/

/-- Under `hComBitOTExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `(fHComWord 0 cap).toProtocol` with
`compSim (hComBitOTSimWord cap) A` (#10521, #5293). -/
theorem isPPT_ideal_exec_hComBitOTWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hComBitOTExecCutSource control).Tests hcomPartyPort control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fHComWord 0 cap).toProtocol (compSim (hComBitOTSimWord cap) A) C Z κ z) :=
  have hcaps := execCap_fHComWord_compSim_of_cost hcap hA.2 C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol
    (isPPT_compSim_hComBitOTSimWord hcap hA.2) hZ.1 C hcaps.1 hcaps.2

/-- Under `hComBitOTExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `hComBitOTWordProtocol cap` with `A` (#10521,
#5293). -/
theorem isPPT_real_exec_hComBitOTWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComBitOTCompNetQ HComBitOTCompNetR Q R}
    (hA : (hComBitOTExecCutSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : (hComBitOTExecCutSource control).Tests hcomPartyPort control A C Z) :
    IsPPT encBool (fun κ z => exec (hComBitOTWordProtocol cap) A C Z κ z) :=
  have hcaps := execCap_hComBitOTWordProtocol_of_cost hcap hA.1 hA.2.requestCostBounded C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (hComBitOTWordProtocol_isPPT hcap) hA.1 hZ.1 C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
