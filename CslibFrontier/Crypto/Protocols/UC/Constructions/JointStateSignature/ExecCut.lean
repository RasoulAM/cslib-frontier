/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.RuntimeRunFits
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped Target Hardening for Joint-State Signatures

Advancing `#10521` (and still subject to static corruption `C : Finset (Fin 2)`, fixed session
count `m ≥ 1`, pulled scheduling `#8377`, and the shared ideal copy of `fsig` `#6043`; see Scope
below).

`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Realize.lean` hardens the
uncapped ideal target `jucSigTarget m Q R := Computational.Profile.all (jucIdealNetPort m)` with
`jucSigExecCutTarget m control := Computational.Profile.execCut (jucPartyPort m) (jucBackPort m)
control (fsig.multiSession (Fin m)).toProtocol`, and proves `Computational.Witness` / `EmulatesOn`
along with closed `IsPPT` laws under `JucSigAdversaryAdmissible` (which enforces `.steady`).

This module closes the remaining `#10521` gaps for `jucSigProtocol m` without duplicating
`Realize.lean`:

* **Unrouted real network port and concrete `RuntimeBudget` profiles:** defines
  `jucSigProtocolNetPort m` (splitting `jucRealNetPort m = WordPort.sum (jucPartyPort m)
  (jucSigProtocolNetPort m)`), lifts `jucSigExecCutSource` / `jucSigExecCutTarget` to
  zero-error `Computational.RuntimeBudget` concrete profiles `jucSigExecCutRuntimeSource` and
  `jucSigExecCutRuntimeTarget`, and proves `jucSig_execCut_concreteWitness` and
  `jucSig_execCut_concreteEmulates` across arbitrary control ports.
* **Steadiness-free `ExecCap` on both endpoints:** proves ideal-side
  `execCap_multiSig_compSim_jucSigSim_of_cost` (via `Computational.adversaryCap_compSim_of_cost`
  and `protocolCap_multiSig_jucSigSim_of_cost`) and real-side `execCap_jucSigProtocol_of_cost`
  (composing `Computational.AdversaryCap` of `jucSigSim m` and
  `protocolCap_multiSig_jucSigSim_of_cost` via `RunFits.of_comp_reachable`, then transporting along
  `JucSim`) requiring only
  `Adversary.IsPPT`, `AdversaryRequestCostBounded`, and a `PolyBounded`
  `WordInterface.requestCost` bound on `Z` (without requiring `ComputableInPolyTime` on the bound)
  — with zero `SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypotheses.
* **Steadiness-free closed strict-PPT output laws:** derives `isPPT_ideal_exec_jucSig_of_cost`
  and `isPPT_real_exec_jucSig_of_cost` directly by absorbing any `AdversaryRequestCostBounded`
  strict-PPT `A` into `Z` before closing `jucSigSim m` against `fsig.multiSession (Fin m)`, again
  with zero `SteadyAdversaryAdmissible` hypotheses (`#5293`, `#10521`).

## Scope

* Fixed `m ≥ 1`, static corruption `C : Finset (Fin 2)`, pulled adversarial scheduling (`#8377`),
  and the shared ideal `fsig` functionality (`#6043`); replacing `fsig` by an EUF-CMA signature
  scheme belongs to `JointStateSignature/Composed/`.
* Removing `JucSigAdversaryAdmissible.steady` from `Computational.Witness` / `EmulatesOn`
  (`jucSigExecCutTarget` requires `(compSim (jucSigSim m) A).IsPPT`) and lifting the environment
  `PolyBounded` `WordInterface.requestCost` bound to unrestricted `Computational.BoundedEmulation`
  remain open under `#5293` and `#10521`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigProtocolNetPort`: unrouted network port of `jucSigProtocol m`.
* `Cslib.Crypto.Protocols.UC.jucSigExecCutRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.jucSigExecCutRuntimeTarget`: zero-error `RuntimeBudget` source and
  ideal target profiles wrapping `jucSigExecCutSource` and `jucSigExecCutTarget`.

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_multiSig_compSim_jucSigSim_of_cost`: steadiness-free
  ideal-side `Computational.ExecCap` for `fsig.multiSession (Fin m)` and `compSim (jucSigSim m) A`.
* `Cslib.Crypto.Protocols.UC.execCap_jucSigProtocol_of_cost`: steadiness-free real-side
  `Computational.ExecCap` for `jucSigProtocol m` and `A`.
* `Cslib.Crypto.Protocols.UC.jucSig_execCut_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.jucSig_execCut_concreteEmulates`: zero-error `RuntimeBudget`
  concrete witness and emulation into `jucSigExecCutRuntimeTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_jucSig_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_jucSig_of_cost`: steadiness-free uniform closed
  strict-PPT output laws for untruncated ideal and real executions.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Unrouted real network port and concrete `RuntimeBudget` profiles -/

/-- Unrouted network port of `jucSigProtocol m` (scheduling ticks `jucTickPort m` summed with the
shared `fsig` routed network port `sigIdealNetPort`), so `jucRealNetPort m` equals
`WordPort.sum (jucPartyPort m) (jucSigProtocolNetPort m)` definitionally. -/
abbrev jucSigProtocolNetPort (m : ℕ) [NeZero m] :
    WordPort (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (Unit ⊕ RoutedNetR SigOutput SigBackR) :=
  WordPort.sum (jucTickPort m) sigIdealNetPort

/-- Concrete `Computational.RuntimeBudget` source profile wrapping `jucSigExecCutSource` at control
port `control`. -/
def jucSigExecCutRuntimeSource (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (jucPartyPort m) control
    (jucSigExecCutSource m control) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget` ideal target profile wrapping `jucSigExecCutTarget` at
control port `control`. -/
def jucSigExecCutRuntimeTarget (m : ℕ) [NeZero m] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (jucPartyPort m) control
    (jucSigExecCutTarget m control) (fun _ => 0)

/-! ### Private `RunFits` transport along `JucSim` and request-cost helper -/

private theorem repliesFitOn_jucReal_of_runFits {m κ b L : ℕ} [NeZero m] {C : Finset (Fin 2)}
    {σ α : Type} {o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)}
    {sO : σ}
    {prog : ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR) α}
    {y : SigState × MultiSessionState 2 (Fin m) SigState}
    (hfit : RunFits (WordInterface.exec (jucPartyPort m) (jucRealNetPort m))
      (fun q st => Machine.closeEval (((jucIdealMachine m κ C).handle q).run st)) L prog y) :
    ∀ {x : JucState m × SigState}, JucSim C x y →
      RepliesFitOn (jucRealMachine m κ C) WordInterface.empty
        (WordInterface.exec (jucPartyPort m) (jucRealNetPort m)) b L o prog x sO := by
  induction hfit with
  | pure a _ => exact fun _ => .pure a _ sO
  | coin _ ih => exact fun h => .coin fun u => ih u h
  | @query q _ y fits _ ih =>
    rintro ⟨s, e⟩ h
    obtain ⟨e', t⟩ := y
    suffices ∃ r x' y',
        ((jucRealMachine m κ C).handle q).run (s, e) = pure (r, x') ∧
        ((jucIdealMachine m κ C).handle q).run (e', t) = pure (r, y') ∧
        JucSim C x' y' by
      obtain ⟨r, x', y', hR, hI, h'⟩ := this
      have hm : (r, y') ∈
          (Machine.closeEval (((jucIdealMachine m κ C).handle q).run (e', t))).support := by
        rw [hI, Machine.closeEval_pure]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      exact .query_of_run_eq_pure q (s, e) x' hR (fits _ hm) (ih _ hm h')
    rcases q with ⟨i, req⟩ | q
    · by_cases hi : i ∈ C
      · exact ⟨_, _, _, jucRealMachine_handle_inl_of_mem m κ C hi req s e,
          jucIdealMachine_handle_inl_of_mem m κ C hi req e' t, h⟩
      · exact ⟨_, _, _, jucRealMachine_handle_inl_of_notMem m κ C hi req s e,
          (h.party i req).1 ▸ jucIdealMachine_handle_inl_of_notMem m κ C hi req e' t,
          (h.party i req).2⟩
    · exact ⟨_, _, _, jucRealMachine_handle_net m κ C q s e,
        (h.net q).1 ▸ jucIdealMachine_handle_net m κ C q e' t, (h.net q).2⟩

private theorem hasPolyRequestCost_of_polyBounded {n : ℕ} {In Out Q R : Type}
    {party : WordPort (Fin n × In) (Option Out)} {control : WordPort Q R}
    {Z : Environment n In Out Q R}
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec party control).requestCost (Z κ z) (B (κ, z))) :
    HasPolyRequestCost party control Z := by
  obtain ⟨B, hB, hZ⟩ := hCost
  obtain ⟨c, d, hcd⟩ := hB.exists_le
  refine ⟨fun p => c * (2 * p.1 + p.2.length + 2) ^ d, by realize_ppt, fun κ z =>
    (hZ κ z).mono ((hcd (κ, z)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)))⟩
  enc_len

/-! ### Public steadiness-free `ExecCap`, concrete `RuntimeBudget`, and closed `IsPPT` laws -/

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to be
`ComputableInPolyTime`), the untruncated ideal execution of `fsig.multiSession (Fin m)` with
`compSim (jucSigSim m) A` carries full `Computational.ExecCap` (`#10521`, `#5293`). -/
theorem execCap_multiSig_compSim_jucSigSim_of_cost (m : ℕ) [NeZero m] {Q R : Type}
    {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (jucPartyPort m) (jucBackPort m) control
      (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) A) C Z := by
  have hCost' := hasPolyRequestCost_of_polyBounded hCost
  refine ⟨Computational.adversaryCap_compSim_of_cost (jucPartyPort m) (jucRealNetPort m)
      (jucIdealNetPort m) control (isPPT_jucSigSim m) hA hAcost C Z hCost', ?_⟩
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (jucSigSim m) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_multiSig_jucSigSim_of_cost m C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucRealNetPort m) control hAcost C Z
      hCost')

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to be
`ComputableInPolyTime`), the untruncated real execution of `jucSigProtocol m` with `A` carries full
`Computational.ExecCap` (`#10521`, `#5293`). -/
theorem execCap_jucSigProtocol_of_cost (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (jucPartyPort m) (jucSigProtocolNetPort m) control (jucSigProtocol m)
      A C Z := by
  have hCost' := hasPolyRequestCost_of_polyBounded hCost
  refine ⟨(hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost', ?_⟩
  have hAbs := hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucRealNetPort m) control
    hAcost C Z hCost'
  obtain ⟨capS, hcapS, hfitS⟩ :=
    ((isPPT_jucSigSim m).liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C
      (absorbAdversary C A Z) hAbs
  obtain ⟨capP, hcapP, hfitP⟩ :=
    protocolCap_multiSig_jucSigSim_of_cost m C (absorbAdversary C A Z) hAbs
  refine ⟨fun e => capS ⟨e.secParam, capP e, e.aux⟩, by realize_ppt, fun e σ o sO s0 hs0 => ?_⟩
  let e₀ : SigState := { signerCorrupt := decide ((0 : Fin 2) ∈ C) }
  let t₀ : MultiSessionState 2 (Fin m) SigState :=
    { secParam := e.secParam, corrupted := C, sessions := fun _ => none }
  obtain rfl : s0 = (({} : JucState m), e₀) := (PMF.mem_support_pure_iff _ _).mp hs0
  have he₀ : e₀ ∈ (jucSigSim m e.secParam C).init.eval.support :=
    (PMF.mem_support_pure_iff _ _).mpr rfl
  have hP := RunFits.of_sample_bind (RunFits.of_repliesFitOn_empty
    (hfitP e σ o sO t₀ ((PMF.mem_support_pure_iff _ _).mpr rfl))) e₀ he₀
  rw [← bind_pure_comp] at hP
  exact repliesFitOn_jucReal_of_runFits
    (RunFits.of_comp_reachable (hfitS ⟨e.secParam, capP e, e.aux⟩ _ _ t₀ e₀ he₀)
      (RunFits.of_bind hP).1)
    (JucSim.init C e.secParam)

/-- Zero-error `Computational.RuntimeBudget` concrete witness pairing any `jucSigExecCutSource`
eligible adversary `A` with `compSim (jucSigSim m) A` into `jucSigExecCutRuntimeTarget`
(`#10521`). -/
theorem jucSig_execCut_concreteWitness (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : (jucSigExecCutSource m control).Eligible control A) :
    Computational.ConcreteWitness (jucSigExecCutRuntimeSource m control)
      (jucSigExecCutRuntimeTarget m control) (jucSigProtocol m)
      (fsig.multiSession (Fin m)).toProtocol A (compSim (jucSigSim m) A)
      (fun _ b => b) (fun _ _ => 0) :=
  let hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A :=
    let ⟨c, k, hsends⟩ := hA.2.sends
    have hcomp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
        c * (x.1.secParam + (control.query (control.queryDecoder.decode x.2)).length + 1) ^ k)
        (encProd (encPPTParam 2) encBits) encUnary := by
      realize_ppt
    ⟨fun p w =>
        c * (p.secParam + (control.query (control.queryDecoder.decode w)).length + 1) ^ k,
      by simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length,
      fun p w s => hsends p.secParam p.corrupted (control.queryDecoder.decode w) s⟩
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_compSim_jucSigSim m hA.2, trivial⟩
    (fun _ _ C Z _ h =>
      let ⟨B, hB, hZ⟩ := h.1
      ⟨execCap_multiSig_compSim_jucSigSim_of_cost m hA.1 hAcost C Z
        ⟨B, by simpa only [encUnary_apply, List.length_replicate] using hB.polyBounded_length, hZ⟩,
        h.2⟩)
    (eval_exec_jucSig_compSim_eq m A)

/-- Zero-error `Computational.RuntimeBudget` concrete emulation of
`(fsig.multiSession (Fin m)).toProtocol` by `jucSigProtocol m` from `jucSigExecCutRuntimeSource`
into `jucSigExecCutRuntimeTarget` (`#10521`). -/
theorem jucSig_execCut_concreteEmulates (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (jucSigExecCutRuntimeSource m control)
      (jucSigExecCutRuntimeTarget m control) (jucSigProtocol m)
      (fsig.multiSession (Fin m)).toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, jucSig_execCut_concreteWitness m control hA⟩

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
strict-PPT environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to
be `ComputableInPolyTime`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output
law of the untruncated ideal execution of `fsig.multiSession (Fin m)` with
`compSim (jucSigSim m) A` (`#5293`, `#10521`, `#8377`, `#6043`). -/
theorem isPPT_ideal_exec_jucSig_of_cost (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin m)).toProtocol
      (compSim (jucSigSim m) A) C Z κ z) := by
  have hCost' := hasPolyRequestCost_of_polyBounded hCost
  have hAbs := hasPolyRequestCost_absorbAdversary (jucPartyPort m) (jucRealNetPort m) control
    hAcost C Z hCost'
  have hS := isPPT_jucSigSim m
  have hZA := hZ.absorbAdversary_of_reachable hA C
    ((hA.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C Z hCost')
  have hcapA := (hS.liftAdversary (party := jucPartyPort m)).replyCapOn_of_cost C
    (absorbAdversary C A Z) hAbs
  have hcapP := protocolCap_multiSig_jucSigSim_of_cost m C (absorbAdversary C A Z) hAbs
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (jucIOPort m))
    (fsig_multiSession_isPPT m).toProtocol hS hZA C hcapA hcapP).congr fun κ z => by
      simp only [exec_compSim]

/-- For every strict-PPT, `AdversaryRequestCostBounded` adversary `A` (with zero
`SteadyAdversaryAdmissible` or `JucSigAdversaryAdmissible.steady` hypothesis) and every
strict-PPT environment `Z` with a `PolyBounded` `WordInterface.requestCost` bound (not required to
be `ComputableInPolyTime`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output
law of the untruncated real execution of `jucSigProtocol m` with `A` (`#5293`, `#10521`, `#8377`,
`#6043`). -/
theorem isPPT_real_exec_jucSig_of_cost (m : ℕ) [NeZero m] {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT (jucRealNetPort m) control)
    (hAcost : AdversaryRequestCostBounded (jucRealNetPort m) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R}
    (hZ : Z.IsPPT (jucPartyPort m) control)
    (hCost : ∃ B : ℕ × List Bool → ℕ,
      PolyBounded (fun p => (encProd encUnary encBits p).length) B ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort m) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (jucSigProtocol m) A C Z κ z) :=
  (isPPT_ideal_exec_jucSig_of_cost m hA hAcost C hZ hCost).congr fun κ z =>
    (eval_exec_jucSig_compSim_eq m A C Z κ z).symm

end Cslib.Crypto.Protocols.UC

end
