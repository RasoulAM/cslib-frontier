/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `n`-Party Homomorphic Commitment

`AuthGMWMultiParty.MultiHComWordRealize` emulates `fMultiHComWord n cap` by
`multiHComWordProtocol n cap` over ideal pairwise `fHCom2Word` sessions, into the uncapped target
`multiHComTarget`, which imposes no `Computational.ExecCap` on the untruncated ideal execution
(#10521). This module restates the emulation into the `Computational.Profile.execCut` target
`multiHComExecCutTarget` and shows that both untruncated executions have uniform strict-PPT output
laws (#1212).

## Where the caps come from

* **Ideal `ProtocolCap`.** `fMultiHComWord n cap` echoes the queried slot index or index list in its
  `committed` and `openedLin` replies. Its replies are therefore not globally bounded: they encode
  in at most `2 * |q| + 4` bits (`length_reply_multiHComPartyPort_le`,
  `length_reply_multiHComBackPort_le`), which grows with the request `q`. So `ProtocolCap` is a real
  obligation, `Computational.Profile.tests_execCut_iff` keeps both halves of
  `Computational.ExecCap`,
  and `protocolCap_fMultiHComWord_of_cost` needs a bound on the requests that reach the
  functionality (without any computability or growth assumption on `cap`).
* **`AdversaryCap`.** A strict-PPT certificate bounds a reply only relative to the request and the
  stored state, so an environment that feeds replies back as requests can double their length in
  each round. The source profile `multiHComExecCutSource` therefore asks for a polynomial-time bound
  on the total `WordInterface.requestCost` of the environment, a condition on the environment
  alone.
* **Transport to the functionality.** `execCap_fMultiHComWord_of_cost` holds for every strict-PPT
  simulator that is `AdversaryRequestCostBounded` and every `cap : ℕ → ℕ`, because absorbing it into
  the environment via `hasPolyRequestCost_absorbAdversary` keeps the request cost polynomial. This
  covers `multiHComSimWord n cap`, and applying the transport twice with `absorbAdversary_compSim`
  covers `compSim (multiHComSimWord n cap) A`.
* **Real side.** `execCap_multiHComWordProtocol_of_cost` transports the same bound through any
  strict-PPT `AdversaryRequestCostBounded` adversary (in particular, any
  `SteadyAdversaryAdmissible` one) for any `cap : ℕ → ℕ`, using `multiHComWordProtocol_reply_le`.

The statistical error is that of `advantage_multiHComWord_compSim_le`, namely
`multiHComErr n cap C κ`: the simulators are unchanged, and only the admitted environments and the
obligations on the ideal side differ.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed. The remaining restrictions are:
* **Implicit broadcast and synchronous abort (#1212):** `multiHComHybridWord` keeps its control
  messages in the shared write-once transcript `MultiHComHybridWordState.pub`, which acts as a
  non-equivocating authenticated broadcast, and aborts all honest parties at once through
  `MultiHComHybridWordState.setAbortAll` when `C.Nonempty` (no-op when `C = ∅`). Neither is
  realized from `fbc` or from point-to-point channels. The suffix `_of_implicitBroadcast` marks the
  witnesses and the emulation theorem that depend on these two stand-ins.
* **Hybrid model (#1212):** the pairwise `fHCom2Word (multiHComPairCap n cap)` sessions are ideal
  functionalities, not realizations of them.
* **Adversaries (#5293):** `SteadyAdversaryAdmissible`, as in `multiHComSource`.
* **Environments (#10521):** the request-cost bound above, on every sequence of replies and not only
  on reachable ones. It excludes some strict-PPT environments that `multiHComSource` admits.
* **Party count:** `n ≥ 1` is a constant, not a function of `κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComExecCutSource`: `multiHComSource` with a polynomial-time bound
  on the request cost of the environment.
* `Cslib.Crypto.Protocols.UC.multiHComExecCutTarget`: the `Computational.Profile.execCut` target for
  `fMultiHComWord n cap`.
* `Cslib.Crypto.Protocols.UC.multiHComExecCutRuntimeTarget`: the
  `Computational.RuntimeBudget`-indexed form of `multiHComExecCutTarget` with reply-cap floor `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.protocolCap_fMultiHComWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fMultiHComWord_of_cost`: ideal-side execution caps.
* `Cslib.Crypto.Protocols.UC.execCap_multiHComWordProtocol_of_cost`: real-side execution caps.
* `Cslib.Crypto.Protocols.UC.multiHComWord_execCut_dummy_witness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWord_execCut_admissible_witness_of_implicitBroadcast`,
  `Cslib.Crypto.Protocols.UC.multiHComWord_emulatesOn_execCut_admissible_of_implicitBroadcast`:
  witnesses and emulation into the execution-capped target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_fMultiHComWord_compSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_multiHComWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_multiHComWord_execCut`: strict-PPT output laws of the
  untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Execution-capped profiles -/

/-- Library definition (no cited definition): `multiHComSource n control` restricted to environments
whose total `WordInterface.requestCost` is at most a polynomially bounded, polynomial-time
computable (unary-encoded) function of `(1^κ, z)`, whatever replies they receive (#10521). The
condition mentions neither the simulator nor the protocol. -/
@[expose] def multiHComExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R :=
  { multiHComSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): the `Computational.Profile.execCut` target for
`(fMultiHComWord n cap).toProtocol` at control port `control` (#10521). Unlike `multiHComTarget`, it
admits a test only when both links of the untruncated ideal execution carry reply caps. -/
@[expose] def multiHComExecCutTarget (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R :=
  Computational.Profile.execCut (multiHComPartyPort n) (multiHComBackPort n) control
    (fMultiHComWord n cap).toProtocol

/-- Library definition (no cited definition): `Computational.RuntimeBudget`-indexed form of the
execution-capped target `multiHComExecCutTarget` with reply-cap floor `0` (#10521). -/
@[expose] def multiHComExecCutRuntimeTarget (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComExecCutTarget n cap control) (fun _ => 0)

/-! ### Execution caps -/

private theorem length_fMultiHComWord_routed_reply_le (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n)) (lim : ℕ)
    (q : (Fin n × MultiHComInput n) ⊕ RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
    (s : MultiHComWordState)
    (y : execSpec n (MultiHComInput n) (MultiHComOutput n)
        (RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
        (RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n))) q × MultiHComWordState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C ((fMultiHComWord n cap).toProtocol κ C)).handle q).run s))) :
    ((WordInterface.exec (multiHComPartyPort n) (multiHComIdealNetPort n)).reply q y.1).length ≤
      2 * ((WordInterface.exec (multiHComPartyPort n) (multiHComIdealNetPort n)).request
        q).length + 4 := by
  refine (routeCorrupt_step_bounds ((fMultiHComWord n cap).toProtocol κ C) C WordInterface.empty
    lim (multiHComPartyPort n) (multiHComBackPort n) (fun _ => 0) (fun L => 2 * L + 4)
    (fun _ => by omega) (by
      change (encSilentOption (encMultiHComOutput n) none).length ≤ 4
      simp) hy
    (fun i x _ r _ hr => ⟨?_, Nat.zero_le _⟩)
    (fun bq _ r _ hr => ⟨?_, Nat.zero_le _⟩)).1.trans_eq (Nat.zero_add _)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    have h1 := congrArg Prod.fst (s.stepInput_toMultiHComState i x)
    dsimp only [Prod.map_fst, id_eq] at h1
    change ((multiHComPartyPort n).reply (s.stepInput i x).1).length ≤
      0 + (2 * ((multiHComPartyPort n).query (i, x)).length + 4)
    rw [Nat.zero_add, h1]
    exact length_reply_multiHComPartyPort_le i x (s.toMultiHComState n)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hr)
    have h1 := congrArg Prod.fst (s.stepBackdoor_toMultiHComState bq)
    dsimp only [Prod.map_fst, id_eq] at h1
    change ((multiHComBackPort n).reply (s.stepBackdoor bq).1).length ≤
      0 + (2 * ((multiHComBackPort n).query bq).length + 4)
    rw [Nat.zero_add, h1]
    exact length_reply_multiHComBackPort_le bq (s.toMultiHComState n)

private theorem protocolCap_of_cost_linear {n : ℕ} {In Out NetQ NetR Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (π : Protocol n In Out NetQ NetR) (c d : ℕ)
    (hstep : ∀ κ C lim q s
      (y : protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) q ×
        (π κ C).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
        (((corruptRouter C (π κ C)).handle q).run s)) →
      ((WordInterface.exec party (WordPort.sum party net)).reply q y.1).length ≤
        c * ((WordInterface.exec party (WordPort.sum party net)).request q).length + d)
    {S : ExecAdversary n In Out NetQ NetR Q R}
    (C : Finset (Fin n)) (Z : Environment n In Out Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec party (WordPort.sum party net)).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap party net π S C Z := by
  let iE := WordInterface.exec party (WordPort.sum party net)
  obtain ⟨B, hB, hZ⟩ := hcost
  have hcap : ComputableInPolyTime (fun e : EnvParam => c * B (e.secParam, e.aux) + d)
      encEnvParam encUnary := by
    have _ : ComputableInPolyTime (fun _ : EnvParam => c) encEnvParam encUnary := .const c
    have _ : ComputableInPolyTime (fun _ : EnvParam => d) encEnvParam encUnary := .const d
    realize_ppt
  refine ⟨fun e => c * B (e.secParam, e.aux) + d, hcap, fun e State oracle sO s0 _ => ?_⟩
  have hfit : ∀ {α : Type} (prog : ProbOracleComp (execSpec n In Out (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR)) α) (s : (corruptRouter C (π e.secParam C)).State) (sO : State),
      OracleComp.IsCostBounded iE.requestCost prog (B (e.secParam, e.aux)) →
      RepliesFitOn (corruptRouter C (π e.secParam C)) WordInterface.empty iE e.replyBound
        (c * B (e.secParam, e.aux) + d) oracle prog s sO := by
    intro α prog
    induction prog with
    | pure a => exact fun s sO _ => .pure a s sO
    | liftBind op cont ih =>
      intro s sO hprog
      obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      cases op with
      | inl _ => exact .coin fun a => ih a s sO ((hcont a).mono (Nat.sub_le _ _))
      | inr q =>
        have hq : (iE.request q).length ≤ B (e.secParam, e.aux) := Nat.le_of_succ_le hle
        exact .query
          (fun x hx => (hstep e.secParam C e.replyBound q s x.1
            (ProbOracleComp.mem_support_of_mem oracle hx)).trans
            (Nat.add_le_add_right (Nat.mul_le_mul_left c hq) d))
          (fun x _ => ih x.1.1 x.1.2 x.2 ((hcont x.1.1).mono (Nat.sub_le _ _)))
  exact hfit (absorbAdversary C S Z e.secParam e.aux) s0 sO (hZ e.secParam e.aux)

/-- The ideal functionality `fMultiHComWord n cap` satisfies `Computational.ProtocolCap` against `S`
and `Z` when the requests that reach it, those of `absorbAdversary C S Z`, have polynomially bounded
total cost, for every `cap : ℕ → ℕ` (no computability or growth assumption on `cap` is
required). -/
theorem protocolCap_fMultiHComWord_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R}
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) (multiHComIdealNetPort n)).requestCost
        (absorbAdversary C S Z κ z) (B (κ, z))) :
    Computational.ProtocolCap (multiHComPartyPort n) (multiHComBackPort n)
      (fMultiHComWord n cap).toProtocol S C Z :=
  protocolCap_of_cost_linear (multiHComPartyPort n) (multiHComBackPort n)
    (fMultiHComWord n cap).toProtocol 2 4 (length_fMultiHComWord_routed_reply_le n cap) C Z hcost

/-- For an environment of polynomially bounded request cost, every strict-PPT simulator `S` that is
`AdversaryRequestCostBounded` carries the full `Computational.ExecCap` against
`fMultiHComWord n cap`, for every `cap : ℕ → ℕ` (no computability or growth assumption on `cap` is
required) (#10521). -/
theorem execCap_fMultiHComWord_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R}
    (hS : S.IsPPT (multiHComIdealNetPort n) control)
    (hcostS : AdversaryRequestCostBounded (multiHComIdealNetPort n) control S)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n) control
      (fMultiHComWord n cap).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    protocolCap_fMultiHComWord_of_cost n cap C Z
      (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComIdealNetPort n)
        control hcostS C Z hcost)⟩

private theorem execCap_fMultiHComWord_compSim_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : SteadyAdversaryAdmissible (multiHComRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n) control
      (fMultiHComWord n cap).toProtocol (compSim (multiHComSimWord n cap) A) C Z := by
  refine ⟨((isPPT_compSim_multiHComSimWord n hcap hA).liftAdversary
    (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    protocolCap_fMultiHComWord_of_cost n cap C Z ?_⟩
  rw [absorbAdversary_compSim]
  exact hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComIdealNetPort n)
    (multiHComRealNetPort n) (steadyAdversaryAdmissible_multiHComSimWord n hcap).requestCostBounded
    C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComRealNetPort n) control
      hA.requestCostBounded C Z hcost)

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary and an environment of polynomially
bounded request cost, the untruncated real execution of `multiHComWordProtocol n cap`, with the
implicit broadcast and synchronous abort of `multiHComHybridWord`, carries the full
`Computational.ExecCap`, for every `cap : ℕ → ℕ` (via `multiHComWordProtocol_reply_le`; no
computability or growth assumption on `cap` is required). -/
theorem execCap_multiHComWordProtocol_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : A.IsPPT (multiHComRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComRealNetPort n) control A) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComCompNetPort n) control
      (multiHComWordProtocol n cap) A C Z :=
  ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost,
    protocolCap_of_cost_linear (multiHComPartyPort n) (multiHComCompNetPort n)
      (multiHComWordProtocol n cap) 2 (2 * (pairCount n + 1) + 20)
      (fun κ C lim q s y hy => multiHComWordProtocol_reply_le cap κ C lim q s y hy) C Z
      (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComRealNetPort n) control
        hcostA C Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Implicit-broadcast hybrid-model step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub` and `MultiHComHybridWordState.setAbortAll` over ideal pairwise
`fHCom2Word`; not ITM UC [Canetti2020]): `multiHComSimWord n cap` simulates `dummyAdversary` for
every static corruption set and carries the full `Computational.ExecCap` against
`fMultiHComWord n cap` (#10521). -/
theorem multiHComWord_execCut_dummy_witness_of_implicitBroadcast (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComRealNetPort n)
      (multiHComExecCutSource n (multiHComRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComRealNetPort n))
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) (multiHComSimWord n cap) where
  eligible := ⟨multiHComSimWord_isPPT n hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_of_cost n cap (multiHComSimWord_isPPT n hcap)
    (steadyAdversaryAdmissible_multiHComSimWord n hcap).requestCostBounded C Z hZ.2⟩
  close C Z hZ := (multiHComDummyWitness n hcap hpoly).close C Z ⟨hZ.1, trivial⟩

/-- Implicit-broadcast hybrid-model step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub` and `MultiHComHybridWordState.setAbortAll` over ideal pairwise
`fHCom2Word`, and `SteadyAdversaryAdmissible` #5293; not ITM UC [Canetti2020]):
`compSim (multiHComSimWord n cap) A` simulates every `multiHComExecCutSource`-eligible adversary `A`
for every static corruption set and carries the full `Computational.ExecCap` against
`fMultiHComWord n cap` (#10521). -/
theorem multiHComWord_execCut_admissible_witness_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComExecCutSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWord n cap) A) where
  eligible := ⟨isPPT_compSim_multiHComSimWord n hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_compSim_of_cost n hcap hA.2 C Z hZ.2⟩
  close C Z hZ := (multiHComWitness n hcap hpoly control hA).close C Z ⟨hZ.1, trivial⟩

/-- Implicit-broadcast hybrid-model step of `#1212` (restrictions as in the module docstring:
`MultiHComHybridWordState.pub` and `MultiHComHybridWordState.setAbortAll` over ideal pairwise
`fHCom2Word`, and `SteadyAdversaryAdmissible` #5293; neither `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): uniform strict-PPT emulation of `fMultiHComWord n cap` by
`multiHComWordProtocol n cap` into the execution-capped target, for every constant `n ≥ 1`, every
static corruption set, and every polynomially bounded, polynomial-time computable `cap`. In contrast
to `multiHCom_emulatesOn_fMultiHComWord_admissible`, the simulator must keep the untruncated ideal
execution within `Computational.ExecCap` (#10521). -/
theorem multiHComWord_emulatesOn_execCut_admissible_of_implicitBroadcast (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWord_execCut_admissible_witness_of_implicitBroadcast n hcap hpoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- One uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated
ideal execution of `fMultiHComWord n cap` with `compSim S A` (#10521), for every corruption set,
when the simulator `S` and the adversary `A` are strict PPT and `AdversaryRequestCostBounded` and
the strict-PPT environment has polynomially bounded request cost. The composed adversary
`compSim S A` need not be strict PPT: `A` is absorbed into the environment. -/
theorem isPPT_ideal_exec_fMultiHComWord_compSim_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {NetQ NetR Q R : Type}
    {net : WordPort (RoutedNetQ n (MultiHComInput n) NetQ) (RoutedNetR (MultiHComOutput n) NetR)}
    {control : WordPort Q R}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n) (MultiHComBackdoor n)
      (Option (MultiHComOutput n)) (RoutedNetQ n (MultiHComInput n) NetQ)
      (RoutedNetR (MultiHComOutput n) NetR)}
    (hS : S.IsPPT (multiHComIdealNetPort n) net)
    (hcostS : AdversaryRequestCostBounded (multiHComIdealNetPort n) net S)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n) NetQ NetR Q R}
    (hA : A.IsPPT net control) (hcostA : AdversaryRequestCostBounded net control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fMultiHComWord n cap).toProtocol (compSim S A) C Z κ z) := by
  have hcaps := execCap_fMultiHComWord_of_cost n cap hS hcostS C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) net control hcostA C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n hcap).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- Under `multiHComExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `fMultiHComWord n cap` with
`compSim (multiHComSimWord n cap) A` (#10521, #5293). `PolynomiallyBounded cap` is not required. -/
theorem isPPT_ideal_exec_multiHComWord_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComExecCutSource n control).Eligible control A) (C : Finset (Fin n))
    {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : (multiHComExecCutSource n control).Tests (multiHComPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (fMultiHComWord n cap).toProtocol (compSim (multiHComSimWord n cap) A) C Z κ z) :=
  have hcaps := execCap_fMultiHComWord_compSim_of_cost n hcap hA.2 C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n hcap).toProtocol (isPPT_compSim_multiHComSimWord n hcap hA.2) hZ.1 C
    hcaps.1 hcaps.2

/-- Under `multiHComExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated real execution of `multiHComWordProtocol n cap` with `A` (#10521,
#5293), where the protocol has the implicit broadcast and synchronous abort of
`multiHComHybridWord`. `PolynomiallyBounded cap` is not required. -/
theorem isPPT_real_exec_multiHComWord_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComExecCutSource n control).Eligible control A) (C : Finset (Fin n))
    {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : (multiHComExecCutSource n control).Tests (multiHComPartyPort n) control A C Z) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocol n cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocol_of_cost n cap hA.1 hA.2.requestCostBounded C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocol_isPPT n hcap) hA.1 hZ.1 C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
