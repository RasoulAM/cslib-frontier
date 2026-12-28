/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.ClampedReal
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Target Hardening (`Profile.execCut`) for UC Random-Oracle Commitment

Replaces the uncapped target profile `Cslib.Crypto.Protocols.UC.roCommitTarget` from
`ROCommitment.Realize` with `Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` on
`Cslib.Crypto.Protocols.UC.fcomPartyPort` and `Cslib.Crypto.Protocols.UC.fcomBackPort` for
`Cslib.Crypto.Protocols.UC.fcom`, while restricting environments in
`Cslib.Crypto.Protocols.UC.roCommitExecCutSource` to a unary-encoded polynomially bounded
`Cslib.Crypto.Protocols.UC.WordInterface.requestCost` budget (#10521). Reuses the concrete and
asymptotic dummy/admissible distinguishing bounds from `ROCommitment.Realize` without editing any
existing library module.

## Main definitions

* `Cslib.Crypto.Protocols.UC.roCommitExecCutSource`: execution-capped computational source
  profile for `Cslib.Crypto.Protocols.UC.roCommitProtocol` over
  `Cslib.Crypto.Protocols.UC.ROCommitFullNetQ`, keeping the
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` adversary class of
  `Cslib.Crypto.Protocols.UC.roCommitSource` and replacing its `tester` with the unary
  `Cslib.Crypto.Protocols.UC.WordInterface.requestCost` polynomial bound on environments.
* `Cslib.Crypto.Protocols.UC.roCommitExecCutTarget`:
  `Cslib.Crypto.Protocols.UC.Computational.Profile.execCut` target profile for
  `Cslib.Crypto.Protocols.UC.fcom`.
* `Cslib.Crypto.Protocols.UC.roCommitExecCutRuntimeSource` and
  `Cslib.Crypto.Protocols.UC.roCommitExecCutRuntimeTarget`: concrete
  `Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget` profile wrappers for
  `roCommitExecCutSource` and `roCommitExecCutTarget`.

## Main results

* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_roCommitSim`: unconditional
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded` bound for
  `Cslib.Crypto.Protocols.UC.roCommitSim`.
* `Cslib.Crypto.Protocols.UC.fcom_isPPT`, `Cslib.Crypto.Protocols.UC.protocolCap_fcom`,
  `Cslib.Crypto.Protocols.UC.tests_roCommitExecCutTarget_iff`, and
  `Cslib.Crypto.Protocols.UC.execCap_fcom_of_cost`: strict-PPT and execution-cap results for
  `Cslib.Crypto.Protocols.UC.fcom`.
* `Cslib.Crypto.Protocols.UC.execCap_roCommitProtocol_of_cost`: real-protocol
  `Cslib.Crypto.Protocols.UC.Computational.ExecCap` under strictly minimal
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded` and
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT` hypotheses (without requiring
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible`).
* `Cslib.Crypto.Protocols.UC.roCommit_execCut_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.roCommit_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.roCommit_execCut_admissible_witness`, and
  `Cslib.Crypto.Protocols.UC.roCommit_emulatesOn_execCut_admissible`: concrete and asymptotic
  `Profile.execCut` witnesses and `EmulatesOn` emulation theorem.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_roCommit_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_roCommit_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_roCommit_of_cost`, and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_roCommit_execCut`: closed untruncated ideal and real
  execution output PPT laws.

## Model boundaries

Every result lives in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model in the local
programmable random-oracle hybrid (`froDyadic`), with no computational hardness assumption and
standard Lean axioms only: propext, Classical.choice, and Quot.sound.

* **Local vs. global RO and ITM UC [Canetti2020]:** No equivalence with interactive Turing machine
  UC [Canetti2020] is claimed. The random oracle `froDyadic` is composed as a local subroutine
  inside `Cslib.Crypto.Protocols.UC.roCommitProtocol` rather than a global setup, and both
  protocols rely on pull-based network scheduling.
* **`#10521` `Profile.execCut` scope and environment assumption:** Because every encoded reply of
  `Cslib.Crypto.Protocols.UC.fcomIdealNetPort` has at most `4` bits,
  `Cslib.Crypto.Protocols.UC.protocolCap_fcom` holds unconditionally, and
  `Cslib.Crypto.Protocols.UC.tests_roCommitExecCutTarget_iff` reduces target acceptance to
  `Cslib.Crypto.Protocols.UC.Environment.IsPPT` together with
  `Cslib.Crypto.Protocols.UC.Computational.AdversaryCap`.
  `Cslib.Crypto.Protocols.UC.roCommitExecCutSource` restricts environments to a polynomial-time
  computable unary `Cslib.Crypto.Protocols.UC.WordInterface.requestCost` bound over all reply
  sequences, rejecting feedback environments with exponentially growing control replies that the
  uncapped target `Cslib.Crypto.Protocols.UC.roCommitTarget` accepts (replacing
  `Cslib.Crypto.Protocols.UC.roCommitSource`'s `tester` predicate with the explicit unary-polytime
  `WordInterface.requestCost` bound on environments, which implies
  `Cslib.Crypto.Protocols.UC.Computational.AdversaryCap` for every strict-PPT adversary via
  `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.replyCapOn_of_cost`).
* **Clamped reachable proxy for `roCommitProtocol`:** `Cslib.Crypto.Protocols.UC.RandomOracleState`
  stores `secParam` inside its state rather than receiving `κ` in `onBackdoor`, so
  `dyadicSample outBits s.secParam` can depend on `s.secParam` rather than the machine parameter
  `κ` on unreachable off-invariant states. We therefore certify a clamped proxy protocol
  that replaces `s.secParam` with `κ` and clamps off-invariant cache entries at or above
  `2 ^ outBits κ` to `0`, then transfer `RepliesFitOn` (`ProtocolCap`) and `exec` distributions via
  the invariant `s.secParam = κ` (`Cslib.Crypto.Protocols.UC.roCommitProtocol_preserves_secParam`)
  and `< 2 ^ outBits κ`.
* **Adversary assumption (#5293):** `Cslib.Crypto.Protocols.UC.roCommitExecCutSource` retains
  `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible` from
  `Cslib.Crypto.Protocols.UC.roCommitSource` because `Cslib.Crypto.Protocols.UC.roCommitSim` is
  not globally `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded`, whereas
  `Cslib.Crypto.Protocols.UC.execCap_roCommitProtocol_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_roCommit_of_cost`, and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_roCommit_of_cost` require only
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT` and
  `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  realization and composition in the hybrid model, adapted here to the static-corruption pull-based
  word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment functionality `fcom`.
-/

open Cslib.OracleComp
open Cslib.Probability
open Turing.MultiTapeTM

namespace Cslib.Crypto.Protocols.UC

/-! ### Execution-capped source, target, and runtime profiles -/

/-- Execution-capped computational source profile for `roCommitProtocol` over `ROCommitFullNetQ`.

Retains `roCommitSource`'s `SteadyAdversaryAdmissible` class on strict-PPT adversaries and
constrains environments via a unary-encoded polynomially bounded `WordInterface.requestCost`
budget while remaining independent of both `roCommitProtocol` and `roCommitSim`. -/
@[expose] public noncomputable def roCommitExecCutSource {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR :=
  { roCommitSource control with
    tester := fun _ _ Z =>
      ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ (κ : ℕ) (z : List Bool),
          IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost
            (Z κ z) (B (κ, z)) }

/-- Exec-cut target profile for `fcom` under `Computational.Profile.execCut`. -/
@[expose] public noncomputable def roCommitExecCutTarget {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR :=
  Computational.Profile.execCut fcomPartyPort fcomBackPort control fcom.toProtocol

/-- Concrete `Computational.RuntimeBudget` source profile wrapping `roCommitExecCutSource`. -/
@[expose] public noncomputable def roCommitExecCutRuntimeSource (saltBits outBits : ℕ → ℕ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 CommitmentInput CommitmentOutput ROCommitFullNetQ
      ROCommitFullNetR AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fcomPartyPort control (roCommitExecCutSource control)
    (roCommitReplyCap saltBits outBits)

/-- Concrete `Computational.RuntimeBudget` target profile wrapping `roCommitExecCutTarget`. -/
@[expose] public noncomputable def roCommitExecCutRuntimeTarget {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fcomPartyPort control (roCommitExecCutTarget control)
    (fun _ => 0)

/-- The dummy adversary is eligible for `roCommitExecCutSource roCommitRealNetPort`. -/
public theorem roCommitExecCutSource_eligible_dummy :
    (roCommitExecCutSource roCommitRealNetPort).Eligible roCommitRealNetPort
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) :=
  roCommitSource_eligible_dummy

/-! ### Ideal-side `fcom` PPT, unconditional `ProtocolCap`, and `roCommitSim` request cost -/

/-- `roCommitSim` makes at most `3` calls per activation (`roCommitSim_polyBounded`), and every
operation on `fcomIdealNetPort` has `WordInterface.requestCost` at most `7`, yielding an
unconditional `AdversaryRequestCostBounded` budget of `21` for any `saltBits` and `outBits`. -/
public theorem adversaryRequestCostBounded_roCommitSim (saltBits outBits : ℕ → ℕ) :
    AdversaryRequestCostBounded fcomIdealNetPort roCommitRealNetPort
      (roCommitSim saltBits outBits) := by
  refine ⟨fun _ _ => 21, PolyBounded.const 21, fun p req s => ?_⟩
  have hq := (roCommitSim_polyBounded saltBits outBits p.secParam p.corrupted).2
    (roCommitRealNetPort.queryDecoder.decode req) s
  rw [Polynomial.eval_ofNat] at hq
  refine hq.isCostBounded_mul_of_forall_le (c := 7) fun op => ?_
  rcases op with _ | (⟨i, x⟩ | bq)
  · exact Nat.zero_le 7
  · fin_cases i <;> rcases x with (_ | _) | _ | _ <;> decide
  · cases bq <;> decide

private def commitmentStateEquiv : CommitmentState ≃ Option (Bool × CommitmentPhase) where
  toFun
    | .idle => none
    | .active v phase => some (v, phase)
  invFun
    | none => .idle
    | some (v, phase) => .active v phase
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

private theorem finite_commitmentState : Finite CommitmentState :=
  Finite.of_equiv _ commitmentStateEquiv.symm

/-- `fcom` is uniform strict PPT over `fcomPartyPort` and `fcomBackPort`. -/
public theorem fcom_isPPT : fcom.IsPPT fcomPartyPort fcomBackPort := by
  have : Finite CommitmentState := finite_commitmentState
  have : Nonempty CommitmentState := ⟨.idle⟩
  have : Finite CommitmentInput := finite_commitmentInput
  have : Finite CommitmentBackdoor := finite_commitmentBackdoor
  let dS : Decoder (encFinite CommitmentState) := Decoder.finite CommitmentState
  let sc : WordCodec CommitmentState := WordCodec.ofDecoder dS
  refine ⟨{
    stateCodec := sc
    init := (ComputableInPolyTime.const (encIn := encProd encUnary (encFinite (Finset (Fin 2))))
      (encFinite CommitmentState .idle)).isPPTOn
    normalize := dS.computableInPolyTime.encoding_comp
    onInput := wordStep_pure_of_narrow_isPPT fcomPartyPort dS id id
      (fun q s => ValComState.stepInput 0 q.1 q.2 s)
      (fcomPartyPort.queryDecoder.computableInPolyTime) (fun _ _ => rfl)
    onBackdoor := wordStep_pure_of_narrow_isPPT fcomBackPort dS id id
      (fun q s => ValComState.stepBackdoor q s)
      (fcomBackPort.queryDecoder.computableInPolyTime) (fun _ _ => rfl)
    growth := fun _ => Nat.card CommitmentState
    growth_poly := PolyBounded.const (Nat.card CommitmentState)
    preserve_onInput := fun _ _ x _ => by
      have : Finite fcom.State := finite_commitmentState
      exact (length_encFinite_lt x.2).le.trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ x _ => by
      have : Finite fcom.State := finite_commitmentState
      exact (length_encFinite_lt x.2).le.trans (Nat.le_add_left _ _) }⟩

private theorem fcom_corruptRouter_isReplyBounded :
    Machine.IsReplyBounded (fun κ C => corruptRouter C (fcom.toProtocol κ C))
      WordInterface.empty (WordInterface.exec fcomPartyPort fcomIdealNetPort) := by
  refine ⟨fun _ => 4, PolyBounded.const 4, fun _ q _ ⟨r, _⟩ _ => ?_⟩
  rcases q with _ | _
  · exact (length_fcomPartyPort_reply_le r).trans (Nat.le_succ 3)
  · rcases r with r | r <;> exact Nat.succ_le_succ (length_fcomPartyPort_reply_le r)

/-- Every routed reply of `fcom.toProtocol` has at most `4` bits, so `ProtocolCap` holds
unconditionally for `fcom` against every simulator and every environment. -/
public theorem protocolCap_fcom {AdvQ AdvR : Type}
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) :
    Computational.ProtocolCap fcomPartyPort fcomBackPort fcom.toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C fcom_corruptRouter_isReplyBounded

/-- Under `roCommitExecCutTarget`, `ProtocolCap` is automatic and test acceptance reduces to
`Environment.IsPPT` together with `Computational.AdversaryCap`. -/
@[simp] public theorem tests_roCommitExecCutTarget_iff {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR) :
    (roCommitExecCutTarget control).Tests fcomPartyPort control S C Z ↔
      Z.IsPPT fcomPartyPort control ∧
        Computational.AdversaryCap fcomPartyPort fcomIdealNetPort control S C Z := by
  simp only [roCommitExecCutTarget, Computational.Profile.tests_execCut_iff,
    Computational.ExecCap, and_congr_right_iff]
  exact fun _ => ⟨fun h => h.1, fun h => ⟨h, protocolCap_fcom S C Z⟩⟩

/-- Every strict-PPT simulator for `fcom` paired with an environment of polynomially bounded
`WordInterface.requestCost` satisfies full `Computational.ExecCap`. -/
public theorem execCap_fcom_of_cost {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR}
    (hS : S.IsPPT fcomIdealNetPort control) (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    Computational.ExecCap fcomPartyPort fcomBackPort control fcom.toProtocol S C Z :=
  ⟨Machine.IsPPTFamily.replyCapOn_of_cost hS.liftAdversary C Z hcost,
    protocolCap_fcom S C Z⟩

/-! ### Clamped real-protocol proxy, strict PPT, and real `ExecCap` -/

private def ROCacheInv (outBits : ℕ → ℕ) (κ : ℕ) (ro : RandomOracleState ROCommitQuery ℕ) :
    Prop :=
  ro.secParam = κ ∧ ∀ e ∈ ro.cache, e.2 < 2 ^ outBits κ

private theorem evalRandomOracle_eq_clamped {outBits : ℕ → ℕ} {κ : ℕ}
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro)
    (q : ROCommitQuery) :
    (evalRandomOracle (fun κ' _ => dyadicSample outBits κ') q).run ro =
      evalClampedRO outBits κ q ro := by
  rcases ro with ⟨sec, cache⟩
  obtain rfl := hinv.1
  dsimp only [evalRandomOracle, evalClampedRO, StateT.run, get, getThe, MonadStateOf.get,
    set, modify, modifyGet, MonadState.modifyGet]
  cases hl : cache.lookup q with
  | none =>
    simp only [Cslib.memoize_of_none _ _ _ hl, bind_assoc, pure_bind]
  | some v =>
    have hmem : (q, v) ∈ cache := by
      obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hl
      rw [hEq]
      simp
    have hlt := hinv.2 (q, v) hmem
    simp only [Cslib.memoize_of_some _ _ _ v hl, pure_bind, hlt, ↓reduceIte]

private theorem roCacheInv_evalClampedRO {outBits : ℕ → ℕ} {κ : ℕ}
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro)
    (q : ROCommitQuery) {v : ℕ} {ro' : RandomOracleState ROCommitQuery ℕ}
    (hv : (v, ro') ∈ (evalClampedRO outBits κ q ro).eval.support) :
    ROCacheInv outBits κ ro' := by
  rw [eval_evalClampedRO] at hv
  cases hl : ro.cache.lookup q with
  | some u =>
    simp only [hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
    exact hv.2 ▸ hinv
  | none =>
    simp only [hl, PMF.mem_support_map_iff, Prod.mk.injEq] at hv
    obtain ⟨w, hw, -, rfl⟩ := hv
    refine ⟨hinv.1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact ROCommitmentInternal.lt_two_pow_dyadic hw
    · exact hinv.2 e he'

private theorem closeEval_corruptRouter_eq_inv {In Out NetQ NetR S : Type}
    (C : Finset (Fin 2)) (init₁ init₂ : ProbComp S)
    (h₁ h₂ : (q : (Fin 2 × In) ⊕ NetQ) →
      StateT S (ProbOracleComp OracleSpec.empty) (protocolSpec 2 In Out NetQ NetR q))
    (inv : S → Prop) {s : S} (hs : inv s)
    (hstep : ∀ q, Machine.closeEval ((h₁ q).run s) = Machine.closeEval ((h₂ q).run s) ∧
      ∀ r s', (r, s') ∈ (Machine.closeEval ((h₁ q).run s)).support → inv s')
    (q : (Fin 2 × In) ⊕ RoutedNetQ 2 In NetQ) :
    Machine.closeEval (((corruptRouter C ⟨S, init₁, h₁⟩).handle q).run s) =
      Machine.closeEval (((corruptRouter C ⟨S, init₂, h₂⟩).handle q).run s) ∧
    ∀ r s', (r, s') ∈ (Machine.closeEval
      (((corruptRouter C ⟨S, init₁, h₁⟩).handle q).run s)).support → inv s' := by
  have hmap : ∀ {α β : Type} (f : α → β) {d₁ d₂ : PMF (α × S)},
      d₁ = d₂ ∧ (∀ r s', (r, s') ∈ d₁.support → inv s') →
      d₁.map (fun p => (f p.1, p.2)) = d₂.map (fun p => (f p.1, p.2)) ∧
        ∀ r s', (r, s') ∈ (d₁.map (fun p => (f p.1, p.2))).support → inv s' := by
    rintro _ _ f _ _ ⟨he, hi⟩
    refine ⟨congrArg (PMF.map _) he, fun _ _ hm => ?_⟩
    obtain ⟨⟨r₁, s₁⟩, hr₁, hmk⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    exact (Prod.mk.inj hmk).2 ▸ hi r₁ s₁ hr₁
  have hpure : ∀ {α : Type} (a : α),
      PMF.pure (a, s) = PMF.pure (a, s) ∧
        ∀ r s', (r, s') ∈ (PMF.pure (a, s)).support → inv s' :=
    fun _ => ⟨rfl, fun _ _ hm => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ hs⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · rw [closeEval_corruptRouter_inl, closeEval_corruptRouter_inl]
    split_ifs
    · exact hpure none
    · exact hstep (.inl (i, x))
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C _ hi, closeEval_corruptRouter_inr_inl_mem C _ hi]
      exact hmap Sum.inl (hstep (.inl (i, x)))
    · rw [closeEval_corruptRouter_inr_inl_notMem C _ hi,
        closeEval_corruptRouter_inr_inl_notMem C _ hi]
      exact hpure (Sum.inl none)
  · rw [closeEval_corruptRouter_inr_inr, closeEval_corruptRouter_inr_inr]
    exact hmap Sum.inr (hstep (.inr bq))

private theorem closeEval_fro_eq_clamped {outBits : ℕ → ℕ} {κ : ℕ} (C : Finset (Fin 2))
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro)
    (q : (Fin 2 × ROCommitQuery) ⊕ ROCommitQuery) :
    Machine.closeEval ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle q).run ro) =
      Machine.closeEval (((roFixedDyadic outBits κ C).handle q).run ro) ∧
    ∀ r ro', (r, ro') ∈ (Machine.closeEval
      ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle q).run ro)).support →
      ROCacheInv outBits κ ro' := by
  rcases q with ⟨i, x⟩ | x
  · have h1 : Machine.closeEval
        ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle (.inl (i, x))).run ro) =
        (evalClampedRO outBits κ x ro).eval.map (fun p => (some p.1, p.2)) := by
      refine (Machine.closeEval_sample _).trans ?_
      dsimp only [froDyadic, fro]
      rw [StateT.run_bind, evalRandomOracle_eq_clamped hinv x]
      exact (ProbComp.eval_bind (evalClampedRO outBits κ x ro)
        (fun p => pure (some p.1, p.2))).trans rfl
    have h2 : Machine.closeEval (((roFixedDyadic outBits κ C).handle (.inl (i, x))).run ro) =
        (evalClampedRO outBits κ x ro).eval.map (fun p => (some p.1, p.2)) :=
      (Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)
    refine ⟨h1.trans h2.symm, fun _ _ hm => ?_⟩
    obtain ⟨⟨_, _⟩, hv, hmk⟩ := (PMF.mem_support_map_iff _ _ _).mp (h1 ▸ hm)
    exact (Prod.mk.inj hmk).2 ▸ roCacheInv_evalClampedRO hinv x hv
  · have h1 : Machine.closeEval
        ((((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle (.inr x)).run ro) =
        (evalClampedRO outBits κ x ro).eval :=
      (Machine.closeEval_sample _).trans
        (congrArg ProbComp.eval (evalRandomOracle_eq_clamped hinv x))
    exact ⟨h1.trans (Machine.closeEval_sample _).symm, fun _ _ hm =>
      roCacheInv_evalClampedRO hinv x (h1 ▸ hm)⟩

private theorem closeEval_runFrom_fro_eq_clamped {outBits : ℕ → ℕ} {κ : ℕ} (C : Finset (Fin 2))
    {α : Type} (prog : ProbOracleComp (protocolSpec 2 ROCommitQuery ℕ
      (RoutedNetQ 2 ROCommitQuery ROCommitQuery) (RoutedNetR ℕ ℕ)) α)
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro) :
    Machine.closeEval
        ((corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).runFrom
          prog ro) =
      Machine.closeEval ((corruptRouter C (roFixedDyadic outBits κ C)).runFrom prog ro) ∧
    ∀ (a : α) (ro' : RandomOracleState ROCommitQuery ℕ),
      (a, ro') ∈ (Machine.closeEval
        ((corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).runFrom
          prog ro)).support → ROCacheInv outBits κ ro' := by
  have hstep := fun q s (hs : ROCacheInv outBits κ s) =>
    closeEval_corruptRouter_eq_inv C
      ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).init
      (roFixedDyadic outBits κ C).init
      ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C).handle
      (roFixedDyadic outBits κ C).handle
      (ROCacheInv outBits κ) hs (closeEval_fro_eq_clamped C hs) q
  let M₁ := corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)
  let M₂ := corruptRouter C (roFixedDyadic outBits κ C)
  have hr1 := Machine.closeEval_runFrom M₁ prog ro
  have hr2 := Machine.closeEval_runFrom M₂ prog ro
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (fun q (t : RandomOracleState ROCommitQuery ℕ) => Machine.closeEval ((M₁.handle q).run t))
    (fun q (t : RandomOracleState ROCommitQuery ℕ) => Machine.closeEval ((M₂.handle q).run t))
    id (ROCacheInv outBits κ) (fun q s hs => (hstep q s hs).2)
    (fun q s hs => (PMF.map_id _).trans (hstep q s hs).1) prog ro hinv
  exact ⟨hr1.trans (((PMF.map_id _).symm.trans hsim).trans hr2.symm), fun a ro' hm =>
    ProbOracleComp.runWith_invariant
      (fun q (t : RandomOracleState ROCommitQuery ℕ) => Machine.closeEval ((M₁.handle q).run t))
      (ROCacheInv outBits κ) (fun q s hs => (hstep q s hs).2) prog ro hinv a ro' (hr1 ▸ hm)⟩

private theorem roCommitProtocol_closeEval_eq_clamped (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    {ro : RandomOracleState ROCommitQuery ℕ} (hinv : ROCacheInv outBits κ ro) :
    Machine.closeEval
        (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle q).run (st, ro)) =
      Machine.closeEval
        (((corruptRouter C (roCommitClamped saltBits outBits κ C)).handle q).run (st, ro)) ∧
    ∀ (r : protocolSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR) q)
      (s' : RealSt), (r, s') ∈ (Machine.closeEval (((corruptRouter C
        (roCommitProtocol saltBits outBits κ C)).handle q).run (st, ro))).support →
      ROCacheInv outBits κ s'.2 := by
  refine closeEval_corruptRouter_eq_inv C
    (roCommitProtocol saltBits outBits κ C).init (roCommitClamped saltBits outBits κ C).init
    (roCommitProtocol saltBits outBits κ C).handle (roCommitClamped saltBits outBits κ C).handle
    (fun s : RealSt => ROCacheInv outBits κ s.2) hinv (fun q' => ?_) q
  have h1 := Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ C))
    (corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)) q' st ro
  have h2 := Machine.closeEval_comp_handle (hybridWrap (roCommitHybrid saltBits κ C))
    (corruptRouter C (roFixedDyadic outBits κ C)) q' st ro
  obtain ⟨hc, hs⟩ := closeEval_runFrom_fro_eq_clamped C
    (((hybridWrap (roCommitHybrid saltBits κ C)).handle q').run st) hinv
  refine ⟨h1.trans ((congrArg (PMF.map _) hc).trans h2.symm), fun _ _ hrs' => ?_⟩
  obtain ⟨⟨⟨r₁, st₁⟩, ro₁⟩, hm₁, hm₂⟩ := (PMF.mem_support_map_iff _ _ _).mp (h1 ▸ hrs')
  exact (congrArg Prod.snd (Prod.mk.inj hm₂).2.symm) ▸ hs (r₁, st₁) ro₁ hm₁

private theorem repliesFitOn_of_sameState_closeEval_inv
    {ιE α State : Type} {E : ιE → Type}
    (m₂ : Machine OracleSpec.empty E) (init₁ : ProbComp m₂.State)
    (h₁ : (q : ιE) → StateT m₂.State (ProbOracleComp OracleSpec.empty) (E q))
    (iE : WordInterface E) (b L : ℕ) (inv : m₂.State → Prop)
    (heq : ∀ q s, inv s →
      Machine.closeEval ((h₁ q).run s) = Machine.closeEval ((m₂.handle q).run s) ∧
      ∀ r s', (r, s') ∈ (Machine.closeEval ((h₁ q).run s)).support → inv s')
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (s0 : m₂.State) (h0 : inv s0) (sO : State)
    (hfit : RepliesFitOn m₂ WordInterface.empty iE b L oracle prog s0 sO) :
    RepliesFitOn ⟨m₂.State, init₁, h₁⟩ WordInterface.empty iE b L oracle prog s0 sO := by
  induction hfit with
  | pure a st t => exact RepliesFitOn.pure (m := ⟨m₂.State, init₁, h₁⟩) a st t
  | coin next ih => exact RepliesFitOn.coin (m := ⟨m₂.State, init₁, h₁⟩) fun a => ih a h0
  | @query q cont st t fits next ih =>
    obtain ⟨hclose, hinv⟩ := heq q st h0
    refine RepliesFitOn.query (m := ⟨m₂.State, init₁, h₁⟩) (fun x hx => ?_) (fun x hx => ?_)
    · rw [runWith_lowerWith_empty, hclose, ← runWith_lowerWith_empty] at hx
      exact fits x hx
    · have hx' : x ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith WordInterface.empty b ((h₁ q).run st)) t).support := hx
      rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx'
      obtain ⟨⟨r, s'⟩, hrs', hxEq⟩ := hx'
      have hs' : s' = x.1.2 := (Prod.mk.inj (Prod.mk.inj hxEq).1).2
      have hinv' := hinv r s' hrs'
      rw [hs'] at hinv'
      rw [runWith_lowerWith_empty, hclose, ← runWith_lowerWith_empty] at hx
      exact ih x hx hinv'

private theorem closeEval_clamped_init (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (roCommitClamped saltBits outBits κ C)).init.eval =
      PMF.pure ((.idle, .waiting), { secParam := κ, cache := [] }) := by
  simp only [corruptRouter, roCommitClamped, compose, Machine.comp, hybridWrap,
    hybridWrapWith, roCommitHybrid, roFixedDyadic, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind]

private theorem exec_roCommitProtocol_eval_eq_clamped
    (saltBits outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol saltBits outBits) A C Z κ z).eval =
      (exec (roCommitClamped saltBits outBits) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (roCommitProtocol saltBits outBits), exec_dummyAdversary,
    exec_eq_exec_dummy (roCommitClamped saltBits outBits), exec_dummyAdversary,
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ C),
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_clamped_init saltBits outBits κ C)]
  exact ProbOracleComp.runWith_map_fst_of_invariant _ _ id
    (fun s : RealSt => ROCacheInv outBits κ s.2)
    (fun q s hs => (roCommitProtocol_closeEval_eq_clamped saltBits outBits κ C q s.1 hs).2)
    (fun q s hs =>
      (PMF.map_id _).trans (roCommitProtocol_closeEval_eq_clamped saltBits outBits κ C q s.1 hs).1)
    (absorbAdversary C A Z κ z) ((.idle, .waiting), { secParam := κ, cache := [] })
    ⟨rfl, fun _ h => False.elim (by cases h)⟩

private theorem protocolCap_roCommitProtocol_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    Computational.ProtocolCap fcomPartyPort roCommitFullNetPort (roCommitProtocol saltBits outBits)
      A C Z := by
  obtain ⟨cap, hcap, hfit⟩ := ((roCommitClamped_isPPT hp).corruptRouter
    (WordPort.computable_partyIndex (valComInputPort Decoder.bool))).replyCapOn_of_cost
    C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary fcomPartyPort roCommitRealNetPort control hAcost C Z hcost)
  refine ⟨cap, hcap, fun e State oracle sO s0 hs0 => ?_⟩
  have hs0' : s0 = ((.idle, .waiting), { secParam := e.secParam, cache := [] }) :=
    (PMF.mem_support_pure_iff _ _).mp (closeEval_real_init saltBits outBits e.secParam C ▸ hs0)
  subst hs0'
  have hs0'' : (((.idle, .waiting), { secParam := e.secParam, cache := [] }) : RealSt) ∈
      (corruptRouter C (roCommitClamped saltBits outBits e.secParam C)).init.eval.support :=
    (closeEval_clamped_init saltBits outBits e.secParam C).symm ▸
      (PMF.mem_support_pure_iff _ _).mpr rfl
  exact repliesFitOn_of_sameState_closeEval_inv
    (corruptRouter C (roCommitClamped saltBits outBits e.secParam C))
    (corruptRouter C (roCommitProtocol saltBits outBits e.secParam C)).init
    (corruptRouter C (roCommitProtocol saltBits outBits e.secParam C)).handle
    (WordInterface.exec fcomPartyPort roCommitRealNetPort) e.replyBound (cap e)
    (fun s => ROCacheInv outBits e.secParam s.2)
    (fun q s hs => roCommitProtocol_closeEval_eq_clamped saltBits outBits e.secParam C q s.1 hs)
    oracle ((absorbAdversary C A Z) e.secParam e.aux)
    ((.idle, .waiting), { secParam := e.secParam, cache := [] })
    ⟨rfl, fun _ h => False.elim (by cases h)⟩ sO (hfit e State oracle sO _ hs0'')

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` and an environment of
polynomially bounded `WordInterface.requestCost`, `roCommitProtocol saltBits outBits` satisfies
full `Computational.ExecCap`. Does not require `SteadyAdversaryAdmissible`. -/
public theorem execCap_roCommitProtocol_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT roCommitRealNetPort control)
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    Computational.ExecCap fcomPartyPort roCommitFullNetPort control
      (roCommitProtocol saltBits outBits) A C Z :=
  ⟨Machine.IsPPTFamily.replyCapOn_of_cost hA.liftAdversary C Z hcost,
    protocolCap_roCommitProtocol_of_cost hp hAcost C Z hcost⟩

/-! ### `Profile.execCut` concrete/asymptotic witnesses and emulation -/

/-- Concrete `Computational.RuntimeBudget` witness for `roCommitProtocol saltBits outBits` into
`roCommitExecCutRuntimeTarget`, pairing `dummyAdversary` with `roCommitSim saltBits outBits`
for every `ROCommitParamsEfficient` schedule `(saltBits, outBits)`. -/
public theorem roCommit_execCut_dummy_concreteWitness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    Computational.ConcreteWitness
      (roCommitExecCutRuntimeSource saltBits outBits roCommitRealNetPort)
      (roCommitExecCutRuntimeTarget roCommitRealNetPort)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim saltBits outBits)
      (fun _ b => b)
      (fun κ b => roCommitConcreteDummyError saltBits outBits κ (2 * b.env.steps)) := by
  have hd := roCommit_dummy_concreteWitness hp
  refine ⟨⟨isPPT_roCommitSim hp, trivial⟩, fun κ b C Z draw hZ => ?_,
    fun κ b C Z draw hZ => ?_⟩
  · refine ⟨execCap_fcom_of_cost (isPPT_roCommitSim hp) C Z hZ.1, ⟨Nat.zero_le _, hZ.2.2⟩⟩
  · exact hd.bound κ b C Z draw
      ⟨Machine.IsPPTFamily.replyCapOn_of_cost
        (Adversary.isPPT_dummyAdversary 2 roCommitRealNetPort).liftAdversary C Z hZ.1, hZ.2⟩

/-- `Profile.execCut`-hardened dummy-adversary witness for `roCommitProtocol saltBits outBits`
against `fcom`. -/
public theorem roCommit_execCut_dummy_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ) :
    Computational.Witness fcomPartyPort roCommitRealNetPort
      (roCommitExecCutSource roCommitRealNetPort) (roCommitExecCutTarget roCommitRealNetPort)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) (roCommitSim saltBits outBits) :=
  { eligible := ⟨isPPT_roCommitSim hp, trivial⟩
    carry := fun C Z hZ => ⟨hZ.1, execCap_fcom_of_cost (isPPT_roCommitSim hp) C Z hZ.2⟩
    close := fun C Z hZ =>
      (roCommit_dummy_witness hp hSalt hOut).close C Z
        ⟨hZ.1, Machine.IsPPTFamily.replyCapOn_of_cost
          (Adversary.isPPT_dummyAdversary 2 roCommitRealNetPort).liftAdversary C Z hZ.2⟩ }

/-- `Profile.execCut`-hardened witness lifting `roCommitSim saltBits outBits` via `compSim` to any
`roCommitExecCutSource`-eligible adversary `A`. -/
public theorem roCommit_execCut_admissible_witness {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : (roCommitExecCutSource control).Eligible control A) :
    Computational.Witness fcomPartyPort control
      (roCommitExecCutSource control) (roCommitExecCutTarget control)
      (roCommitProtocol saltBits outBits) fcom.toProtocol
      A (compSim (roCommitSim saltBits outBits) A) :=
  { eligible := ⟨isPPT_compSim_roCommitSim hp hA.2, trivial⟩
    carry := fun C Z hZ =>
      ⟨hZ.1, execCap_fcom_of_cost (isPPT_compSim_roCommitSim hp hA.2) C Z hZ.2⟩
    close := fun C Z hZ =>
      (roCommit_admissible_witness hp hSalt hOut control hA).close C Z
        ⟨hZ.1, Machine.IsPPTFamily.replyCapOn_of_cost hA.1.liftAdversary C Z hZ.2⟩ }

/-- Asymptotic uniform strict-PPT `Computational.EmulatesOn` of `fcom.toProtocol` by
`roCommitProtocol saltBits outBits` into `roCommitExecCutTarget`, for every static corruption
set `C : Finset (Fin 2)` and every control port. -/
public theorem roCommit_emulatesOn_execCut_admissible {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits)
    (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn fcomPartyPort control
      (roCommitExecCutSource control) (roCommitExecCutTarget control)
      (roCommitProtocol saltBits outBits) fcom.toProtocol :=
  fun _ hA => ⟨_, roCommit_execCut_admissible_witness hp hSalt hOut control hA⟩

/-! ### Closed untruncated ideal and real execution `IsPPT` output laws -/

/-- Closed untruncated ideal-world execution output PPT law for `fcom.toProtocol` and
`compSim (roCommitSim saltBits outBits) A` under minimal `AdversaryRequestCostBounded`
hypotheses (does not require `SteadyAdversaryAdmissible`). -/
public theorem isPPT_ideal_exec_roCommit_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT roCommitRealNetPort control)
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : Z.IsPPT fcomPartyPort control)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ z := by
  have hcapA : Computational.AdversaryCap fcomPartyPort roCommitRealNetPort control A C Z :=
    Machine.IsPPTFamily.replyCapOn_of_cost hA.liftAdversary C Z hcost
  have hAZ : (absorbAdversary C A Z).IsPPT fcomPartyPort roCommitRealNetPort :=
    hZ.absorbAdversary_of_reachable hA C hcapA
  have hcostAZ := hasPolyRequestCost_absorbAdversary fcomPartyPort roCommitRealNetPort control
    hAcost C Z hcost
  have hcaps := execCap_fcom_of_cost (isPPT_roCommitSim hp) C (absorbAdversary C A Z) hcostAZ
  refine (isPPT_exec_of_reachable (WordPort.computable_partyIndex (valComInputPort Decoder.bool))
    fcom_isPPT.toProtocol (isPPT_roCommitSim hp) hAZ C hcaps.1 hcaps.2).congr fun κ z => ?_
  rw [exec_compSim]

/-- Closed untruncated ideal-world execution output PPT law under `roCommitExecCutSource`. -/
public theorem isPPT_ideal_exec_roCommit_execCut {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : (roCommitExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : (roCommitExecCutSource control).Tests fcomPartyPort control A C Z) :
    IsPPT encBool fun κ z =>
      exec fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ z :=
  isPPT_ideal_exec_roCommit_of_cost hp hA.1 hA.2.requestCostBounded C hZ.1 hZ.2

/-- Closed untruncated real-world execution output PPT law for `roCommitProtocol saltBits outBits`
under minimal `AdversaryRequestCostBounded` hypotheses (does not require
`SteadyAdversaryAdmissible`). -/
public theorem isPPT_real_exec_roCommit_of_cost {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : A.IsPPT roCommitRealNetPort control)
    (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : Z.IsPPT fcomPartyPort control)
    (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ (κ : ℕ) (z : List Bool),
        IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
          (B (κ, z))) :
    IsPPT encBool fun κ z => exec (roCommitProtocol saltBits outBits) A C Z κ z := by
  have hcapA : Computational.AdversaryCap fcomPartyPort roCommitRealNetPort control A C Z :=
    Machine.IsPPTFamily.replyCapOn_of_cost hA.liftAdversary C Z hcost
  have hcostAZ := hasPolyRequestCost_absorbAdversary fcomPartyPort roCommitRealNetPort control
    hAcost C Z hcost
  have hrouted := (roCommitClamped_isPPT hp).corruptRouter
    (WordPort.computable_partyIndex (valComInputPort Decoder.bool))
  have hcapC := hrouted.replyCapOn_of_cost C (absorbAdversary C A Z) hcostAZ
  refine ((hZ.absorbAdversary_of_reachable hA C hcapA).isPPT_run_of_reachable
    hrouted C hcapC).congr fun κ z => ?_
  symm
  rw [exec_roCommitProtocol_eval_eq_clamped saltBits outBits A C Z κ z,
    exec_eq_exec_dummy (roCommitClamped saltBits outBits) A C Z κ z, exec_dummyAdversary]

/-- Closed untruncated real-world execution output PPT law under `roCommitExecCutSource`. -/
public theorem isPPT_real_exec_roCommit_execCut {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : (roCommitExecCutSource control).Eligible control A)
    (C : Finset (Fin 2)) {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : (roCommitExecCutSource control).Tests fcomPartyPort control A C Z) :
    IsPPT encBool fun κ z => exec (roCommitProtocol saltBits outBits) A C Z κ z :=
  isPPT_real_exec_roCommit_of_cost hp hA.1 hA.2.requestCostBounded C hZ.1 hZ.2

end Cslib.Crypto.Protocols.UC
