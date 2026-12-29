/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionRealize
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.RuntimeRunFits
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-capped (`Profile.execCut`) dynamic-SID UC composition

Library infrastructure (no cited theorem) toward `#6043` and `#10521` (related scope: `#5293`,
`#5285`, `#11047`): lifts dynamic multi-session UC composition (`composeDyn` and `composeDynWord`
from `CslibFrontier/Crypto/Protocols/UC/PPT/DynamicMultiSessionRealize.lean`) directly onto matched
`Computational.Profile.execCut` profiles, dropping the separate `PolyBounded` clauses on both the
adversary and the environment via finite-control runtime extraction
(`Computational.exists_polyRuntimeSchedule`, `RunFits`, `exec_eq_queryBounded_of_withinEnv`).

## Main definitions and results

* **Profiles and dummy admission:** `dynComposeExecCutTarget`, `dynComposeExecCutSource`,
  `dynComposeSteadyExecCutSource`, `dynComposeExecCutRuntimeSource`,
  `dynComposeExecCutRuntimeTarget`, `dynComposeExecCutSource_eligible_dummy`,
  `dynComposeSteadyExecCutSource_eligible_dummy`, `dynComposeExecCutRuntimeSource_adversary_dummy`,
  `dynComposeExecCutSource_tests_dummy`.
* **Reply-cap transfer and component certificates:** `repliesWithin_alloc_parFin`,
  `protocolCap_composeDynWord_iff`, `execCap_composeDynWord_iff`,
  `protocolCap_composeDyn_of_repliesWithin`, `DynComposeReplyCaps.execCap_compSim`,
  `execCap_composeDyn_of_cost`, `dynComposeSteadyExecCutSource_tests_of_cost`.
* **Concrete `RuntimeBudget` composition:** `composeDyn_execCut_concreteWitness_runtime`,
  `composeDyn_execCut_concreteEmulates_runtime`,
  `composeDyn_execCut_concreteWitness_runtime_of_uniform`,
  `composeDyn_execCut_concreteEmulates_runtime_of_uniform`.
* **Asymptotic `EmulatesOn` composition (no adversary or environment `PolyBounded`):**
  `composeDyn_execCut_dummyWitness_of_uniform`, `composeDyn_execCut_witness_of_uniform`,
  `composeDyn_execCut_emulatesOn_of_uniform`, `composeDyn_execCut_emulatesOn_of_calls`,
  `eval_run_dynUniformHopEnv_eq_of_replyCap`, `exists_dynCompose_telescoping_cap`,
  `composeDyn_execCut_dummyWitness`,
  `composeDyn_execCut_witness`, `composeDyn_execCut_emulatesOn`,
  `composeDyn_execCut_witness_of_steady_uniform`,
  `composeDyn_execCut_emulatesOn_of_steady_uniform`,
  `composeDyn_steadyExecCut_emulatesOn_of_uniform`, `emulatesOn_composeDynWord_execCut_iff`.
* **Closed `IsPPT encBool` execution laws and infinite-SID boundary:**
  `isPPT_exec_composeDyn_of_execCap`, `isPPT_real_exec_composeDyn_execCut`,
  `isPPT_ideal_exec_composeDyn_execCut`, `not_isPPT_composeDyn_of_infinite`.
Sharp `#10521` echo-doubling separations, the concrete `SID = ℕ` multi-session instantiation, and
unbounded-session separations live in the companion module
`CslibFrontier/Crypto/Protocols/UC/PPT/DynamicMultiSessionExecCut/Separations.lean` so callers of
the composition theorems do not pull in concrete sharpness fixtures.

## Model boundary

Pull-based, fixed-`n`-party, depth-1 dynamic-SID, static-corruption, uniform strict-PPT word-port
UC model. No equivalence to Canetti's ITM UC theorem ([Canetti2020], Theorem 22) is claimed.
Because `dynHybridSimWord` stores `List (SID × S.State)`, `dynComposeExecCutSource` retains
`AdversaryRequestCostBounded` on the adversary (`#5293`, without `SteadyAdversaryAdmissible.steady`
or `PolyBounded`) when `S` is globally `Machine.IsReplyBounded`, while
`dynComposeSteadyExecCutSource` assumes `SteadyAdversaryAdmissible` and `HasPolyRequestCost` to drop
all global reply bounds on `ρ`, `π`, `φ`, and `S` (with `S` also `SteadyAdversaryAdmissible`).
`dynComposeExecCutRuntimeSource` fixes explicit adversary call and reply-cap schedules (`#5285`).
Asymptotic theorems keep a `PolynomiallyBounded` per-activation call budget on `ρ` and
uniform strict-PPT samplers (`IsPPTOn encUnary encBits`). The conditional wrappers
`execCap_composeDyn_of_cost`, `dynComposeSteadyExecCutSource_tests_of_cost`,
`isPPT_exec_composeDyn_of_execCap`, and `isPPT_ideal_exec_composeDyn_execCut` take
`(composeDynWord ρ σ).IsPPT`, discharged via `composeDynWord_isPPT_of_replyBounded` or
`composeDynWord_isPPT_of_steady`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 6.1 and 6.3 (Theorem 22).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open Computational
open scoped ENNReal NNReal

/-! ### 1. Matched `Profile.execCut` and `RuntimeBudget` profiles -/

section Profiles

variable {SID : Type} {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  (dSID : Decoder encSID) (party : WordPort (Fin n × In) (Option Out))
  (net : WordPort NetQ NetR) (subParty : WordPort (Fin n × SubIn) (Option SubOut))

/-- Execution-capped target profile for a dynamic-SID composed endpoint `F` (`#6043`, `#10521`). -/
@[expose] noncomputable def dynComposeExecCutTarget (nq₂ : WordPort NQ₂ NR₂)
    (control : WordPort AdvQ AdvR)
    (F : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂)) :
    Profile n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR :=
  Profile.execCut party (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control F

/-- Execution-capped source profile for `X`: `Profile.execCut` plus `AdversaryRequestCostBounded`
(`#5293`), dropping both `PolyBounded` clauses of `dynComposeSource` (`#6043`, `#10521`). -/
@[expose] noncomputable def dynComposeExecCutSource (nq₁ : WordPort NQ₁ NR₁)
    (control : WordPort AdvQ AdvR)
    (X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)) :
    Profile n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR :=
  { Profile.execCut party (WordPort.dynNet dSID net (WordPort.sum subParty nq₁)) control X with
    adversary := AdversaryRequestCostBounded (dynOuterNetPort dSID party net subParty nq₁) control }

/-- Steady-adversary, `HasPolyRequestCost`-tested `Profile.execCut` profile for dynamic-SID
composition without global `Machine.IsReplyBounded` hypotheses (`#5293`, `#10521`). -/
@[expose] noncomputable def dynComposeSteadyExecCutSource (nq₁ : WordPort NQ₁ NR₁)
    (control : WordPort AdvQ AdvR)
    (X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)) :
    Profile n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR :=
  { (Profile.execCut party (WordPort.dynNet dSID net (WordPort.sum subParty nq₁))
      control X).andTester (fun _ _ Z => HasPolyRequestCost party control Z) with
    adversary := SteadyAdversaryAdmissible (dynOuterNetPort dSID party net subParty nq₁) control }

/-- Concrete `RuntimeBudget` source profile refining `dynComposeRuntimeSource` with `ExecCap`. -/
@[expose] noncomputable def dynComposeExecCutRuntimeSource (nq₁ : WordPort NQ₁ NR₁)
    (control : WordPort AdvQ AdvR) (qA netCap minCap : ℕ → ℕ)
    (X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)) :
    ConcreteProfile n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR RuntimeBudget :=
  ConcreteProfile.ofRuntime party control
    { dynComposeExecCutSource dSID party net subParty nq₁ control X with
      adversary := fun A =>
        AdversaryRequestCostBounded (dynOuterNetPort dSID party net subParty nq₁) control A ∧
          (∀ κ C, (A κ C).IsBounded (qA κ)) ∧
          Machine.RepliesWithin A (WordInterface.net (dynOuterNetPort dSID party net subParty nq₁))
            (WordInterface.net control) netCap minCap } minCap

/-- Concrete `RuntimeBudget` target profile wrapping `dynComposeExecCutTarget`. -/
@[expose] noncomputable def dynComposeExecCutRuntimeTarget (nq₂ : WordPort NQ₂ NR₂)
    (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ)
    (F : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂)) :
    ConcreteProfile n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR RuntimeBudget :=
  ConcreteProfile.ofRuntime party control
    (dynComposeExecCutTarget dSID party net subParty nq₂ control F) minCap

/-- `dummyAdversary` is unconditionally eligible in `dynComposeExecCutSource`. -/
theorem dynComposeExecCutSource_eligible_dummy (nq₁ : WordPort NQ₁ NR₁)
    (X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeExecCutSource dSID party net subParty nq₁ outer X).Eligible outer
      (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩

/-- `dummyAdversary` is unconditionally eligible in `dynComposeSteadyExecCutSource`. -/
theorem dynComposeSteadyExecCutSource_eligible_dummy (nq₁ : WordPort NQ₁ NR₁)
    (X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeSteadyExecCutSource dSID party net subParty nq₁ outer X).Eligible outer
      (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-- `dummyAdversary` is admitted by `dynComposeExecCutRuntimeSource` when `1 ≤ qA κ` and
`netCap κ ≤ minCap κ`. -/
theorem dynComposeExecCutRuntimeSource_adversary_dummy (nq₁ : WordPort NQ₁ NR₁)
    {qA netCap minCap : ℕ → ℕ} (hqA : ∀ κ, 1 ≤ qA κ) (hcap : ∀ κ, netCap κ ≤ minCap κ)
    (X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ outer qA netCap minCap
      X).adversary (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _,
    fun κ C => (dummyAdversary_polyBounded n _ _ κ C).mono (by simpa using hqA κ),
    (Machine.repliesWithin_id _ netCap).mono hcap⟩

/-- Any strict-PPT environment with `ProtocolCap` against `dummyAdversary` is admitted by
`dynComposeExecCutSource` (no `PolyBounded` premise). -/
theorem dynComposeExecCutSource_tests_dummy (nq₁ : WordPort NQ₁ NR₁)
    {X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)} (C : Finset (Fin n))
    {Z : Environment n In Out (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    (hZ : Z.IsPPT party (dynOuterNetPort dSID party net subParty nq₁))
    (hcapX : ProtocolCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq₁)) X
      (dummyAdversary n _ _) C Z) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeExecCutSource dSID party net subParty nq₁ outer X).Tests party outer
      (dummyAdversary n _ _) C Z :=
  ⟨hZ, adversaryCap_dummy party _ C Z, hcapX⟩

end Profiles

/-! ### 2. Reply-cap transfer and component PPT certificates -/

section CapsAndCerts

private theorem mem_supportWith_empty_of_lowerWith {α : Type} {b c : ℕ}
    {p : ProbOracleComp OracleSpec.empty α} {x : α}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b p)) :
    x ∈ OracleComp.supportWith (WordInterface.empty.fittingReplies c) p := by
  induction p using OracleComp.induction with
  | pure a =>
    rw [ProbOracleComp.lowerWith_pure] at hx
    simp [OracleComp.eq_of_mem_supportWith_pure hx]
  | query_bind q cont ih =>
    rcases q with k | q
    · change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (OracleComp.query (spec := probOracleSpec OracleSpec.empty) (Sum.inl k) >>= cont)) at hx
      rw [ProbOracleComp.lowerWith_bind] at hx
      obtain ⟨a, _, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      refine OracleComp.mem_supportWith_freeMBind_iff.mpr ⟨a, ?_, ih a ha⟩
      simp [WordInterface.fittingReplies]
    · exact q.elim

/-- A closed machine family satisfying `Machine.RepliesWithin` with a `PolynomiallyBounded` output
cap is globally `Machine.IsReplyBounded`. -/
private theorem Machine.RepliesWithin.isReplyBounded_empty {n : ℕ} {ιE : Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E} {iE : WordInterface E}
    {inCap outCap : ℕ → ℕ} (h : Machine.RepliesWithin M WordInterface.empty iE inCap outCap)
    (hout : PolynomiallyBounded outCap) : Machine.IsReplyBounded M WordInterface.empty iE := by
  have hsec : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hout
  obtain ⟨cs, ds, hcs⟩ := hsec.polyBounded.exists_le
  refine ⟨fun p => outCap p.secParam, ?_, fun p q s x hx =>
    h p.secParam p.corrupted q s x (mem_supportWith_empty_of_lowerWith hx)⟩
  refine ⟨fun k => c * (cs * (k + 1) ^ ds + 1) ^ d, by fun_prop, fun p => (hcd p.secParam).trans ?_⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (hcs p) 1) d)

/-- Composing `SSP.allocMachine` with `SSP.parFin G` preserves a uniform per-slot reply cap `cap`,
independently of the slot count `m`. -/
theorem repliesWithin_alloc_parFin {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n m : ℕ} {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
    (G : Fin (m + 1) → Machine OracleSpec.empty E) (cap : ℕ)
    (hG : ∀ i q s, ∀ x ∈ OracleComp.supportWith (WordInterface.empty.fittingReplies 0)
      (((G i).handle q).run s), (iE.reply q x.1).length ≤ cap) :
    Machine.RepliesWithin (n := n) (fun _ _ => (SSP.allocMachine SID m E).comp (SSP.parFin G))
      WordInterface.empty (WordInterface.dynSession dSID iE) (fun _ => 0) (fun _ => cap) := by
  rintro _ _ ⟨sid, e⟩ ⟨seen, sf⟩ x hx
  obtain ⟨⟨⟨r, seen'⟩, sf'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (by exact hx)
  dsimp only [SSP.allocMachine, StateT.run] at hy
  rw [Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle] at hy
  obtain ⟨⟨r', sf''⟩, hr, hp⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain ⟨y, hy', heq⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  rw [Machine.runFrom_pure] at hp
  cases OracleComp.eq_of_mem_supportWith_pure hp
  cases heq
  exact hG _ e _ y hy'

variable {SID : Type} {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq : WordPort NQ NR} {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂}
  {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {σ : Protocol n SubIn SubOut NQ NR}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}

/-- `ProtocolCap` agrees between `composeDynWord ρ σ` and `composeDyn ρ σ`. -/
theorem protocolCap_composeDynWord_iff [DecidableEq SID] (dSID : Decoder encSID)
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) :
    ProtocolCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq))
        (composeDynWord ρ σ) A C Z ↔
      ProtocolCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq))
        (composeDyn ρ σ) A C Z := by
  have hrun (κ : ℕ) (p : ProbOracleComp _ Bool) :
      ((corruptRouter C (composeDynWord ρ σ κ C)).run p).eval =
        ((corruptRouter C (composeDyn ρ σ κ C)).run p).eval := by
    simpa only [exec_dummyAdversary] using congrArg ProbComp.eval
      (exec_composeDynWord ρ σ (dummyAdversary n _ _) C (fun _ _ => p) κ [])
  exact ⟨fun ⟨cap, hc, hf⟩ => ⟨cap, hc, fun e St o sO _ hs =>
      RepliesFitOn.of_eval_run_eq (fun p => (hrun e.secParam p).symm) hs (hf e St o sO)⟩,
    fun ⟨cap, hc, hf⟩ => ⟨cap, hc, fun e St o sO _ hs =>
      RepliesFitOn.of_eval_run_eq (hrun e.secParam) hs (hf e St o sO)⟩⟩

/-- `ExecCap` agrees between `composeDynWord ρ σ` and `composeDyn ρ σ`. -/
theorem execCap_composeDynWord_iff [DecidableEq SID] (dSID : Decoder encSID)
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) :
    ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq)) control
        (composeDynWord ρ σ) A C Z ↔
      ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq)) control
        (composeDyn ρ σ) A C Z :=
  and_congr_right fun _ => protocolCap_composeDynWord_iff dSID A C Z

/-- Component `Machine.RepliesWithin` bounds with polynomially bounded `dynComposeReplyCap`
discharge `ProtocolCap` for `composeDyn ρ σ`. -/
theorem protocolCap_composeDyn_of_repliesWithin [DecidableEq SID] (dSID : Decoder encSID)
    {ρCap subCap : ℕ → ℕ}
    (hρ : Machine.RepliesWithin ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net) (fun κ => subCap κ + (subParty.reply none).length + 1)
      ρCap)
    (hσ : Machine.RepliesWithin σ WordInterface.empty (WordInterface.protocol subParty nq)
      (fun _ => 0) subCap)
    (hcap : PolynomiallyBounded (dynComposeReplyCap party subParty ρCap subCap))
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) :
    ProtocolCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq))
      (composeDyn ρ σ) A C Z :=
  ReplyCap.of_global (absorbAdversary C A Z) C
    ((repliesWithin_corruptRouter_composeDyn dSID hρ hσ).isReplyBounded_empty hcap)

/-- `DynComposeReplyCaps` transfers an `AdversaryCap` on `A` into paired real and ideal `ExecCap`
witnesses for `(composeDyn ρ π, A)` and `(composeDyn ρ φ, compSim (dynHybridSimWord S) A)`. -/
theorem DynComposeReplyCaps.execCap_compSim [DecidableEq SID] {dSID : Decoder encSID}
    {ρCap subCap simCap netCap minCap : ℕ → ℕ}
    (h : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap)
    (hcap : PolynomiallyBounded (dynComposeReplyCap party subParty ρCap subCap))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    (hcapA : AdversaryCap party (dynOuterNetPort dSID party net subParty nq₁) control A C Z) :
    ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq₁)) control
        (composeDyn ρ π) A C Z ∧
      ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control
        (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) C Z :=
  ⟨⟨hcapA, protocolCap_composeDyn_of_repliesWithin dSID h.hybrid h.real hcap A C Z⟩,
    ⟨adversaryCap_compSim (hSR.dynHybridSimWord dSID party net) hcapA,
      protocolCap_composeDyn_of_repliesWithin dSID h.hybrid h.ideal hcap _ C Z⟩⟩

/-- Pure component strict-PPT certificate for `execMachine φ T` from a globally reply-bounded
strict-PPT protocol `φ` and a strict-PPT `AdversaryRequestCostBounded` adversary `T`. -/
private theorem execMachine_isPPT_of_replyBounded_cost {Q R : Type} {ctrl : WordPort Q R}
    {T : ExecAdversary n SubIn SubOut NQ₂ NR₂ Q R}
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hφ : φ.IsPPT subParty nq₂)
    (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
    (hT : T.IsPPT (WordPort.sum subParty nq₂) ctrl)
    (hTcost : AdversaryRequestCostBounded (WordPort.sum subParty nq₂) ctrl T) :
    Machine.IsPPTFamily (fun κ C => execMachine φ T κ C) WordInterface.empty
      (WordInterface.exec subParty ctrl) := by
  obtain ⟨b, hb, hsends⟩ := hTcost
  have hp : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      (subParty.query (subParty.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam n) encBits) encUnary := by
    have := subParty.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  refine (hT.liftAdversary (party := subParty)).comp_of_replyBounded_cost
    (hφ.routeCorrupt hsubParty) hφR.routeCorrupt
    (fun p w => b p w + ((subParty.query (subParty.queryDecoder.decode w)).length + 1))
    (hb.add hp.polyBounded) ?_
  rintro p ⟨⟨⟩ | ⟨⟩, w⟩ s
  · exact ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol subParty (WordPort.sum subParty nq₂)).requestCost)
      (Sum.inr (.inl (subParty.queryDecoder.decode w)))).bind fun _ => .pure _ 0).mono
        (Nat.le_add_left _ _)
  · exact (isCostBounded_liftRightProgram (WordInterface.net subParty)
      (WordInterface.net (WordPort.sum subParty nq₂)) (hsends p w s)).mono (Nat.le_add_right _ _)

/-- Conditional `ExecCap` for `composeDyn ρ σ` from `(composeDynWord ρ σ).IsPPT`,
`AdversaryRequestCostBounded` on `A`, and `HasPolyRequestCost` on `Z`. -/
theorem execCap_composeDyn_of_cost [DecidableEq SID] (dSID : Decoder encSID)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hW : (composeDynWord ρ σ).IsPPT party (WordPort.dynNet dSID net (WordPort.sum subParty nq)))
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR}
    (hA : A.IsPPT (dynOuterNetPort dSID party net subParty nq) control)
    (hAcost : AdversaryRequestCostBounded (dynOuterNetPort dSID party net subParty nq) control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR}
    (hZ : HasPolyRequestCost party control Z) :
    ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq)) control
      (composeDyn ρ σ) A C Z :=
  (execCap_composeDynWord_iff dSID A C Z).mp
    (execCap_of_cost party _ control hparty hW hA hAcost C Z hZ)

/-- Conditional tester admission for `dynComposeSteadyExecCutSource` on `composeDyn ρ π` from
`(composeDynWord ρ π).IsPPT` and `HasPolyRequestCost` on `Z`. -/
theorem dynComposeSteadyExecCutSource_tests_of_cost [DecidableEq SID] (dSID : Decoder encSID)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hW : (composeDynWord ρ π).IsPPT party (WordPort.dynNet dSID net (WordPort.sum subParty nq₁)))
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    (hA : A.IsPPT (dynOuterNetPort dSID party net subParty nq₁) control)
    (hAcost : AdversaryRequestCostBounded (dynOuterNetPort dSID party net subParty nq₁) control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR}
    (hZ : Z.IsPPT party control) (hZcost : HasPolyRequestCost party control Z) :
    (dynComposeSteadyExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π)).Tests
      party control A C Z :=
  ⟨hZ, execCap_composeDyn_of_cost dSID hparty hW hA hAcost C hZcost, hZcost⟩

end CapsAndCerts

/-! ### 3. Concrete `RuntimeBudget` composition into `Profile.execCut` -/

section ConcreteRuntime

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂} {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {qρ qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ}
  {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
    (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}

private theorem lift_runtime_to_execCut (dSID : Decoder encSID) {err : ℕ → RuntimeBudget → ℝ≥0}
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap₁)
    (hcap : PolynomiallyBounded (dynComposeReplyCap party subParty ρCap subCap))
    (w : ConcreteWitness (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap
        minCap₁) (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) (fun _ b => b) err) :
    ConcreteWitness (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ control qA netCap
        minCap₁ (composeDyn ρ π))
      (dynComposeExecCutRuntimeTarget dSID party net subParty nq₂ control minCap₂ (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) (fun _ b => b) err :=
  w.mono (fun _ b => b) (fun _ b => b) err id (fun _ _ _ _ _ ⟨_, hle, hwr⟩ => ⟨trivial, hle, hwr⟩)
    (fun _ _ _ _ _ ⟨⟨hcapA, _⟩, _, _⟩ ⟨_, hle, hwr⟩ =>
      ⟨(hcaps.execCap_compSim hcap hSR hcapA).2, hle, hwr⟩) (fun _ _ => le_rfl)

section Calls
variable (dSID : Decoder encSID) {qπ qφ qS : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
  (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
  (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ)) (hS_q : ∀ κ C, (S κ C).IsBounded (qS κ))
  (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
  (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
    (WordInterface.net (WordPort.sum subParty nq₁)))
  (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
    minCap₁)
  (hcap : PolynomiallyBounded (dynComposeReplyCap party subParty ρCap subCap))
  (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
  (hsingle : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε)
include hρ hπ hφ hS_q hS hSR hcaps hcap hmin hsingle

/-- Execution-capped `RuntimeBudget` witness lifting `composeDyn_concreteWitness_runtime`. -/
theorem composeDyn_execCut_concreteWitness_runtime
    (hA : (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ control qA netCap minCap₁
      (composeDyn ρ π)).adversary A) :
    ConcreteWitness (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ control qA netCap
        minCap₁ (composeDyn ρ π))
      (dynComposeExecCutRuntimeTarget dSID party net subParty nq₂ control minCap₂ (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) (fun _ b => b)
      (fun κ b => let r := ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)
        ((r + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound r (qπ κ) (qφ κ) (qS κ))) :=
  lift_runtime_to_execCut dSID hSR hcaps hcap
    (composeDyn_concreteWitness_runtime dSID hρ hπ hφ hS_q hS hSR hA hcaps hmin hsingle)

/-- Execution-capped `RuntimeBudget` emulation from a `ucWithinCalls` single-session bound. -/
theorem composeDyn_execCut_concreteEmulates_runtime :
    ConcreteEmulates (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ control qA netCap
        minCap₁ (composeDyn ρ π))
      (dynComposeExecCutRuntimeTarget dSID party net subParty nq₂ control minCap₂ (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) (fun _ b => b)
      (fun κ b => let r := ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)
        ((r + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound r (qπ κ) (qφ κ) (qS κ))) :=
  fun _ hA => ⟨_, composeDyn_execCut_concreteWitness_runtime dSID hρ hπ hφ hS_q hS hSR hcaps hcap
    hmin hsingle hA⟩
end Calls

section Uniform
variable (dSID : Decoder encSID) {ε : ℕ → ℝ≥0} (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
  (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
  (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
    (WordInterface.net (WordPort.sum subParty nq₁)))
  (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
    minCap₁)
  (hcap : PolynomiallyBounded (dynComposeReplyCap party subParty ρCap subCap))
  (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
  (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ)
include hρ hS hSR hcaps hcap hmin hstat

/-- Execution-capped `RuntimeBudget` witness lifting
`composeDyn_concreteWitness_runtime_of_uniform`. -/
theorem composeDyn_execCut_concreteWitness_runtime_of_uniform
    (hA : (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ control qA netCap minCap₁
      (composeDyn ρ π)).adversary A) :
    ConcreteWitness (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ control qA netCap
        minCap₁ (composeDyn ρ π))
      (dynComposeExecCutRuntimeTarget dSID party net subParty nq₂ control minCap₂ (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) (fun _ b => b)
      (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) :=
  lift_runtime_to_execCut dSID hSR hcaps hcap
    (composeDyn_concreteWitness_runtime_of_uniform dSID hρ hS hSR hA hcaps hmin hstat)

/-- Execution-capped `RuntimeBudget` emulation from a uniform statistical single-session bound. -/
theorem composeDyn_execCut_concreteEmulates_runtime_of_uniform :
    ConcreteEmulates (dynComposeExecCutRuntimeSource dSID party net subParty nq₁ control qA netCap
        minCap₁ (composeDyn ρ π))
      (dynComposeExecCutRuntimeTarget dSID party net subParty nq₂ control minCap₂ (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) (fun _ b => b)
      (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) :=
  fun _ hA => ⟨_, composeDyn_execCut_concreteWitness_runtime_of_uniform dSID hρ hS hSR hcaps hcap
    hmin hstat hA⟩
end Uniform

end ConcreteRuntime

/-! ### 4. Asymptotic `EmulatesOn` into `Profile.execCut` (no `A`/`Z` `PolyBounded`) -/

section Asymptotic

private theorem close_of_execCap_ind {n : ℕ} {In Out N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂}
    {ctrl : WordPort Q R} {X : Protocol n In Out N₁ R₁} {F : Protocol n In Out N₂ R₂}
    {A : ExecAdversary n In Out N₁ R₁ Q R} {T : ExecAdversary n In Out N₂ R₂ Q R}
    {C : Finset (Fin n)} {Z : Environment n In Out Q R} {ε : ℕ → ℕ → ℝ≥0}
    (hZ : Z.IsPPT party ctrl) (hcapX : ExecCap party net₁ ctrl X A C Z)
    (hcapF : ExecCap party net₂ ctrl F T C Z)
    (hInd : Game.IndistinguishableWithin (ucGame X A) (ucGame F T) ucWithinCalls ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    Close (exec X A C Z) (exec F T C Z) := by
  intro draw hdraw
  obtain ⟨cD, dD, hD⟩ := hdraw.length_le
  have hmk : ∀ {N R' : Type} {nt : WordPort N R'} {P : Protocol n In Out N R'}
      {D : ExecAdversary n In Out N R' Q R}, ExecCap party nt ctrl P D C Z →
      ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧ ∀ κ rc, L κ ≤ rc → ∀ z ∈ (draw κ).eval.support,
        ∀ s ∈ (execMachine P D κ C).init.eval.support,
          RunFits (WordInterface.exec party ctrl)
            (fun q st => Machine.closeEval (((execMachine P D κ C).handle q).run st))
            rc (Z κ z) s := by
    rintro N R' nt P D ⟨⟨capD, hcapD, hfitD⟩, ⟨capP, hcapP, hfitP⟩⟩
    obtain ⟨cP, dP, hP⟩ := hcapP.polyBounded.exists_le
    obtain ⟨cA, dA, hA⟩ := hcapD.polyBounded.exists_le
    let Lz (κ : ℕ) := cD * (κ + 1) ^ dD
    let LP (κ : ℕ) := cP * (2 * κ + Lz κ + 3) ^ dP
    refine ⟨fun κ => cA * (2 * κ + 2 * LP κ + Lz κ + 3) ^ dA, by fun_prop,
      fun κ rc hrc z hz s hs => ?_⟩
    have hz' : z.length ≤ Lz κ := by
      simpa only [Lz, encUnary_apply, List.length_replicate, encBits_apply] using hD κ z hz
    have hPe : capP ⟨κ, 0, z⟩ ≤ LP κ := (hP ⟨κ, 0, z⟩).trans (Nat.mul_le_mul_left cP
      (Nat.pow_le_pow_left (by enc_len [encEnvParam_apply, encEnvParamFields]) dP))
    have hAe : capD ⟨κ, capP ⟨κ, 0, z⟩, z⟩ ≤ rc := ((hA ⟨κ, capP ⟨κ, 0, z⟩, z⟩).trans
      (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left
        (by enc_len [encEnvParam_apply, encEnvParamFields]) dA))).trans hrc
    simp only [execMachine, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] at hs
    obtain ⟨sP, hsP, hs2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain ⟨sD, hsD, hs3⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs2
    have hseq : s = (sD, sP) := (PMF.mem_support_pure_iff _ _).mp hs3
    subst hseq
    have hrf := RunFits.of_sample_bind (RunFits.of_repliesFitOn_empty
      (hfitP ⟨κ, 0, z⟩ PUnit (fun _ => pure []) PUnit.unit sP hsP)) sD hsD
    rw [map_eq_bind_pure_comp] at hrf
    exact RunFits.of_comp_reachable
      ((hfitD ⟨κ, capP ⟨κ, 0, z⟩, z⟩ _ _ sP sD hsD).mono_cap hAe) (RunFits.of_bind hrf).1
  obtain ⟨LX, hLX, hfitX⟩ := hmk hcapX
  obtain ⟨LF, hLF, hfitF⟩ := hmk hcapF
  obtain ⟨budget, hbp, hrc, hwr⟩ :=
    exists_polyRuntimeSchedule hZ hdraw (fun κ => LX κ + LF κ) (hLX.add hLF)
  refine negligible_of_le (hneg _ ((PolynomiallyBounded.const 2).mul hbp.env_poly.steps_poly))
    fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  obtain ⟨hEnv, _, haux⟩ := hwr κ
  obtain ⟨Zq, hZq, heq⟩ := exec_eq_queryBounded_of_withinEnv hEnv (hrc κ) (haux z hz)
  change Game.advantage ((execMachine X A κ C).run (Z κ z)).eval
    ((execMachine F T κ C).run (Z κ z)).eval ≤ _
  rw [heq _ (hfitX κ _ (Nat.le_add_right _ _) z hz), heq _ (hfitF κ _ (Nat.le_add_left _ _) z hz)]
  exact hInd κ (2 * (budget κ).env.steps) ⟨C, fun _ _ => Zq, z⟩ hZq

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂} {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
    (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}

private theorem ind_composeDyn_dummy_of_uniform {qρ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hρ_q : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ) :
    Game.IndistinguishableWithin (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSimWord S)) ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) := by
  intro κ qZ test hZ
  simp only [ucDummyGame, ucGame, exec_dynHybridSimWord]
  have hb := isQueryBounded_absorbDynHybrid_concrete test.corrupted (hρ_q κ test.corrupted) hZ
  exact (advantage_composeDyn_le_sum ρ π φ S test.corrupted test.env κ test.aux hb).trans
    ((Finset.sum_le_sum fun _ _ => hstat test.corrupted _ κ test.aux).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]))

private theorem lift_dummyWitness_execCut (dSID : Decoder encSID)
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hdum : Witness party (dynOuterNetPort dSID party net subParty nq₁)
      (dynComposeExecCutSource dSID party net subParty nq₁
        (dynOuterNetPort dSID party net subParty nq₁) (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂
        (dynOuterNetPort dSID party net subParty nq₁) (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S))
    (hA : (dynComposeExecCutSource dSID party net subParty nq₁ control
      (composeDyn ρ π)).Eligible control A) :
    Witness party control
      (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) :=
  let ⟨hAppt, hAcost⟩ := hA
  hdum.of_dummy ⟨isPPT_compSim_dynHybridSimWord dSID party net hS hSR hAppt hAcost, trivial⟩
    (fun C _ ⟨hZ, hcapA, hcapX⟩ => ⟨hZ.absorbAdversary_of_reachable hAppt C hcapA,
      adversaryCap_dummy party _ C _,
      by simpa only [ProtocolCap, absorbAdversary_dummy] using hcapX⟩)
    (fun _ _ ⟨hZ, hcapA, _⟩ ⟨_, _, hcapF⟩ =>
      ⟨hZ, adversaryCap_compSim (hSR.dynHybridSimWord dSID party net) hcapA,
        by simpa only [ProtocolCap, absorbAdversary_compSim] using hcapF⟩)

section UniformAsym
variable (dSID : Decoder encSID) {qρ ρCap subCap : ℕ → ℕ} {ε : ℕ → ℝ≥0}
  (hρ_q : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hqρ : PolynomiallyBounded qρ) (hε : Negligible ε)
  (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
  (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
    (WordInterface.net (WordPort.sum subParty nq₁)))
  (hρ_rep : Machine.RepliesWithin ρ (WordInterface.net (WordPort.dynParty dSID subParty))
    (WordInterface.protocol party net) (fun κ => subCap κ + (subParty.reply none).length + 1) ρCap)
  (hφ_rep : Machine.RepliesWithin φ WordInterface.empty (WordInterface.protocol subParty nq₂)
    (fun _ => 0) subCap)
  (hcap : PolynomiallyBounded (dynComposeReplyCap party subParty ρCap subCap))
  (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ)
include hρ_q hqρ hε hS hSR hρ_rep hφ_rep hcap hstat

/-- Dummy-adversary `Profile.execCut` witness from a uniform statistical single-session bound
(no `Z.PolyBounded`). -/
theorem composeDyn_execCut_dummyWitness_of_uniform :
    let outer₁ := dynOuterNetPort dSID party net subParty nq₁
    Witness party outer₁ (dynComposeExecCutSource dSID party net subParty nq₁ outer₁
        (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ outer₁ (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S) := by
  have hcarry (C : Finset (Fin n)) (Z : Environment n In Out _ _) :
      ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq₂))
        (dynOuterNetPort dSID party net subParty nq₁) (composeDyn ρ φ) (dynHybridSimWord S) C Z :=
    ⟨ReplyCap.of_global Z C ((hSR.dynHybridSimWord dSID party net).liftRight
        (iL := WordInterface.net party)),
      protocolCap_composeDyn_of_repliesWithin dSID hρ_rep hφ_rep hcap _ C Z⟩
  exact ⟨⟨hS.dynHybridSimWord dSID party net, trivial⟩, fun C Z ⟨hZ, _⟩ => ⟨hZ, hcarry C Z⟩,
    fun C Z ⟨hZ, hcapX⟩ => close_of_execCap_ind hZ hcapX (hcarry C Z)
      (ind_composeDyn_dummy_of_uniform hρ_q hstat) fun q hq =>
        hε.polynomiallyBounded_mul (by
          unfold ucAbsorbBound
          fun_prop)⟩

/-- General-adversary `Profile.execCut` witness from a uniform statistical single-session bound
(no `PolyBounded` on `A` or `Z`). -/
theorem composeDyn_execCut_witness_of_uniform
    (hA : (dynComposeExecCutSource dSID party net subParty nq₁ control
      (composeDyn ρ π)).Eligible control A) :
    Witness party control
      (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) :=
  lift_dummyWitness_execCut dSID hS hSR (composeDyn_execCut_dummyWitness_of_uniform dSID hρ_q hqρ
    hε hS hSR hρ_rep hφ_rep hcap hstat) hA

/-- Asymptotic `Profile.execCut` emulation from a uniform statistical single-session bound
(no `PolyBounded` on `A` or `Z`). -/
theorem composeDyn_execCut_emulatesOn_of_uniform (control : WordPort AdvQ AdvR) :
    EmulatesOn party control
      (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) :=
  fun _ hA => ⟨_, composeDyn_execCut_witness_of_uniform dSID hρ_q hqρ hε hS hSR hρ_rep hφ_rep hcap
    hstat hA⟩
end UniformAsym

/-- Asymptotic `Profile.execCut` emulation from a `ucWithinCalls` single-session bound negligible
along every polynomially bounded call schedule (no `PolyBounded` on `A` or `Z`). -/
theorem composeDyn_execCut_emulatesOn_of_calls (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR) {qρ qπ qφ qS ρCap subCap : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_q : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hqρ : PolynomiallyBounded qρ)
    (hπ_q : ∀ κ C, (π κ C).IsBounded (qπ κ)) (hqπ : PolynomiallyBounded qπ)
    (hφ_q : ∀ κ C, (φ κ C).IsBounded (qφ κ)) (hqφ : PolynomiallyBounded qφ)
    (hS_q : ∀ κ C, (S κ C).IsBounded (qS κ)) (hqS : PolynomiallyBounded qS)
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hρ_rep : Machine.RepliesWithin ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net) (fun κ => subCap κ + (subParty.reply none).length + 1)
      ρCap)
    (hφ_rep : Machine.RepliesWithin φ WordInterface.empty (WordInterface.protocol subParty nq₂)
      (fun _ => 0) subCap)
    (hcap : PolynomiallyBounded (dynComposeReplyCap party subParty ρCap subCap))
    (hsingle : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible (fun κ => ε κ (q κ))) :
    EmulatesOn party control
      (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) := by
  have hcarry (C : Finset (Fin n)) (Z : Environment n In Out _ _) :
      ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq₂))
        (dynOuterNetPort dSID party net subParty nq₁) (composeDyn ρ φ) (dynHybridSimWord S) C Z :=
    ⟨ReplyCap.of_global Z C ((hSR.dynHybridSimWord dSID party net).liftRight
        (iL := WordInterface.net party)),
      protocolCap_composeDyn_of_repliesWithin dSID hρ_rep hφ_rep hcap _ C Z⟩
  have hInd : Game.IndistinguishableWithin (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSimWord S)) ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) *
        ε κ (dynSessionHopBound (ucAbsorbBound qZ (qρ κ)) (qπ κ) (qφ κ) (qS κ))) :=
    fun κ qZ test hZ => by
      simpa only [ucGame, exec_dynHybridSimWord] using
        indistinguishableWithin_composeDyn_dummy hρ_q hπ_q hφ_q hS_q hsingle κ qZ test hZ
  have hdum : Witness party (dynOuterNetPort dSID party net subParty nq₁)
      (dynComposeExecCutSource dSID party net subParty nq₁
        (dynOuterNetPort dSID party net subParty nq₁) (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂
        (dynOuterNetPort dSID party net subParty nq₁) (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S) :=
    ⟨⟨hS.dynHybridSimWord dSID party net, trivial⟩, fun C Z ⟨hZ, _⟩ => ⟨hZ, hcarry C Z⟩,
      fun C Z ⟨hZ, hcapX⟩ => close_of_execCap_ind hZ hcapX (hcarry C Z) hInd fun q hq =>
        (hneg _ (by
          unfold dynSessionHopBound ucAbsorbBound ucSessionUnitBound
          fun_prop)).polynomiallyBounded_mul (by
          unfold ucAbsorbBound
          fun_prop)⟩
  exact fun _ hA => ⟨_, lift_dummyWitness_execCut dSID hS hSR hdum hA⟩

/-- Congruence of `dynUniformHopEnv` under two environments agreeing on every closed outer machine
whose replies fit within `rc` bits, given uniform per-slot reply cap `sCap` and wrapper cap
`wCap ≤ rc`. -/
theorem eval_run_dynUniformHopEnv_eq_of_replyCap (dSID : Decoder encSID) (C : Finset (Fin n))
    (Z Z' : Environment n In Out (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (b : ℕ → ℕ) (κ : ℕ) (z : List Bool) {sCap wCap rc : ℕ} (hw : wCap ≤ rc)
    (M : Machine OracleSpec.empty
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (hW : ∀ q s, ∀ x ∈ OracleComp.supportWith
        ((WordInterface.dynSession dSID
          (WordInterface.protocol subParty (WordPort.sum subParty nq₁))).fittingReplies sCap)
        (((routeCorrupt C (dynHybridWrap (ρ κ C))).handle q).run s),
      ((WordInterface.exec party
        (dynOuterNetPort dSID party net subParty nq₁)).reply q x.1).length ≤ wCap)
    (hR : ∀ q s, ∀ x ∈ OracleComp.supportWith (WordInterface.empty.fittingReplies 0)
        (((corruptRouter C (π κ C)).handle q).run s),
      ((WordInterface.protocol subParty (WordPort.sum subParty nq₁)).reply q x.1).length ≤ sCap)
    (hI : ∀ q s, ∀ x ∈ OracleComp.supportWith (WordInterface.empty.fittingReplies 0)
        (((execMachine φ S κ C).handle q).run s),
      ((WordInterface.protocol subParty (WordPort.sum subParty nq₁)).reply q x.1).length ≤ sCap)
    (hM : ∀ q s, ∀ x ∈ OracleComp.supportWith (WordInterface.empty.fittingReplies 0)
        ((M.handle q).run s),
      ((WordInterface.protocol subParty (WordPort.sum subParty nq₁)).reply q x.1).length ≤ sCap)
    (heq : ∀ K : Machine OracleSpec.empty
        (execSpec n In Out (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))),
      (∀ q s, ∀ x ∈ (Machine.closeEval ((K.handle q).run s)).support,
        ((WordInterface.exec party (dynOuterNetPort dSID party net subParty nq₁)).reply
          q x.1).length ≤ rc) →
      (K.run (Z κ z)).eval = (K.run (Z' κ z)).eval) :
    (M.run (dynUniformHopEnv C ρ π φ S Z b κ z)).eval =
      (M.run (dynUniformHopEnv C ρ π φ S Z' b κ z)).eval := by
  let iSub := WordInterface.protocol subParty (WordPort.sum subParty nq₁)
  let iOut := WordInterface.exec party (dynOuterNetPort dSID party net subParty nq₁)
  simp only [eval_run_dynUniformHopEnv_eq]
  refine congrArg (PMF.bind _) (funext fun j => ?_)
  split_ifs with hj
  · let G := Function.update (Game.hybridFamily (fun _ : Fin (b κ + 1) =>
      corruptRouter C (π κ C)) (fun _ => execMachine φ S κ C) j) ⟨j, hj⟩ M
    let B := (SSP.allocMachine SID (b κ) _).comp (SSP.parFin G)
    have hB := repliesWithin_alloc_parFin (n := n) (iE := iSub) dSID G sCap fun i => by
      by_cases hi : i = ⟨j, hj⟩
      · subst hi
        rw [show G ⟨j, hj⟩ = M from Function.update_self _ _ _]
        exact hM
      · by_cases hlt : i.val < j
        · rw [show G i = execMachine φ S κ C by
            simp only [G, Function.update_of_ne hi, Game.hybridFamily, hlt, ↓reduceIte]]
          exact hI
        · rw [show G i = corruptRouter C (π κ C) by
            simp only [G, Function.update_of_ne hi, Game.hybridFamily, hlt, ↓reduceIte]]
          exact hR
    have hWB := (Machine.RepliesWithin.comp (A := fun _ _ =>
      routeCorrupt C (dynHybridWrap (ρ κ C))) (fun _ _ => hW) hB) κ C
    have hred (E : Environment n In Out _ _) :
        (M.run (dynSessionHopEnv C ρ π φ S E κ z (b κ) ⟨j, hj⟩ κ z)).eval =
          (((routeCorrupt C (dynHybridWrap (ρ κ C))).comp B).run (E κ z)).eval := by
      simp only [dynSessionHopEnv, and_self, ite_true, SSP.hybridDistinguisher]
      rw [← Machine.run_comp, SSP.eval_run_hybridReduction_comp]
      simp only [absorbDynHybrid, ← Machine.run_comp, B, G]
    rw [hred Z, hred Z']
    refine heq _ fun q s x hx => ?_
    cases RunFits.of_repliesFitOn_empty (RepliesFitOn.of_global _ WordInterface.empty iOut 0 wCap
      (fun _ => (pure [] : StateT PUnit PMF _))
      (fun q' s' y hy => hWB q' s' y (mem_supportWith_empty_of_lowerWith hy))
      (ProbOracleComp.query q) s PUnit.unit) with
    | query fits _ => exact (fits x hx).trans hw
  · rfl

/-- Finite-control sampled telescoping for `composeDyn` without `Z.PolyBounded`: globally
reply-bounded components admit a single `PolynomiallyBounded` reply cap `rc` (independent of `b`)
yielding the exact `Probability.dyadicSize (b κ + 1)` identity against `dynUniformHopEnv`. -/
theorem exists_dynCompose_telescoping_cap (dSID : Decoder encSID)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁))) :
    ∃ rc : ℕ → ℕ, PolynomiallyBounded rc ∧
      ∀ (C : Finset (Fin n))
        (Z : Environment n In Out (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
        (b : ℕ → ℕ) (draw : Sampler) (κ qρ rcMax auxLen : ℕ) (bEnv : StageControlBudget),
        (ρ κ C).IsBounded qρ → ucAbsorbBound (2 * bEnv.steps) qρ ≤ b κ →
        WithinEnvControlTime party (dynOuterNetPort dSID party net subParty nq₁)
          κ rcMax auxLen bEnv Z → rc κ ≤ rcMax →
        (∀ z ∈ (draw κ).eval.support, z.length ≤ auxLen) →
        Game.advantage (sampled (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z) draw κ)
            (sampled (exec (composeDyn ρ φ) (dynHybridSimWord S) C Z) draw κ) =
          (Probability.dyadicSize (b κ + 1) : ℝ≥0) * Game.advantage
            (sampled (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z b)) draw κ)
            (sampled (exec φ S C (dynUniformHopEnv C ρ π φ S Z b)) draw κ) := by
  let iOut := WordInterface.exec party (dynOuterNetPort dSID party net subParty nq₁)
  obtain ⟨rCap, hrP, hR⟩ := hπR.routeCorrupt.exists_repliesWithin (.const 0)
  obtain ⟨iCap, hiP, hI⟩ := ((hSR.liftRight (iL := WordInterface.net subParty)).comp
    hφR.routeCorrupt).exists_repliesWithin (.const 0)
  obtain ⟨wCap, hwP, hW⟩ := ((hρR.dynHybridWrap dSID (WordPort.sum subParty nq₁)).routeCorrupt
    ).exists_repliesWithin (hrP.add hiP)
  obtain ⟨_, _, _, floor, hfP, hcaps⟩ := exists_dynComposeReplyCaps dSID hρR hπR hφR hSR
  refine ⟨fun κ => wCap κ + floor κ, hwP.add hfP,
    fun C Z b draw κ qρ rcMax auxLen bEnv hρ_q hb hEnv hrc haux => ?_⟩
  obtain ⟨Z', hZ'q, _, hZ'eq⟩ := exists_queryBounded_equiv_of_withinEnvControlTime hEnv hrc
  have hrun (M : Machine OracleSpec.empty (execSpec n In Out _ _)) (inv : M.State → Prop)
      (hi : ∀ s ∈ M.init.eval.support, inv s)
      (hs : ∀ q s, inv s → ∀ x ∈ (Machine.closeEval ((M.handle q).run s)).support,
        (iOut.reply q x.1).length ≤ wCap κ + floor κ ∧ inv x.2)
      {z : List Bool} (hz : z ∈ (draw κ).eval.support) :
      (M.run (Z κ z)).eval = (M.run (Z' κ z)).eval := by
    rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun s h0 =>
      hZ'eq z (haux z hz) _ inv hs s (hi s h0)
  obtain ⟨⟨invR, hiR, hsR⟩, ⟨invI, hiI, hsI⟩⟩ := (hcaps floor floor (fun _ => le_rfl)
    (fun _ => le_rfl)).execReplyBoundedOn (Machine.repliesWithin_id _ floor) κ C
  have hreal : sampled (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z) draw κ =
      sampled (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z') draw κ :=
    Probability.PMF.bind_congr_on_support _ _ _ fun _ hz => hrun _ invR hiR
      (fun q s h x hx => ⟨(hsR q s x h hx).1.trans (Nat.le_add_left _ _), (hsR q s x h hx).2⟩) hz
  have hideal : sampled (exec (composeDyn ρ φ) (dynHybridSimWord S) C Z) draw κ =
      sampled (exec (composeDyn ρ φ) (dynHybridSim S) C Z') draw κ :=
    Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      have he : (exec (composeDyn ρ φ) (compSim (dynHybridSimWord S) (dummyAdversary n _ _))
          C Z κ z).eval = (exec (composeDyn ρ φ)
          (compSim (dynHybridSimWord S) (dummyAdversary n _ _)) C Z' κ z).eval :=
        hrun _ invI hiI
          (fun q s h x hx => ⟨(hsI q s x h hx).1.trans (Nat.le_add_left _ _), (hsI q s x h hx).2⟩)
          hz
      simpa only [exec_compSim, absorbAdversary_dummy, exec_dynHybridSimWord] using he
  have hR' := fun q s x hx => (hR κ C q s x hx).trans (Nat.le_add_right _ (iCap κ))
  have hI' := fun q s x hx => (hI κ C q s x hx).trans (Nat.le_add_left _ (rCap κ))
  have hhop (M : Machine OracleSpec.empty _) (hM : ∀ q s, ∀ x ∈ OracleComp.supportWith
      (WordInterface.empty.fittingReplies 0) ((M.handle q).run s),
      ((WordInterface.protocol subParty (WordPort.sum subParty nq₁)).reply q x.1).length ≤
        rCap κ + iCap κ) :
      (draw κ).eval.bind (fun z => (M.run (dynUniformHopEnv C ρ π φ S Z b κ z)).eval) =
        (draw κ).eval.bind (fun z => (M.run (dynUniformHopEnv C ρ π φ S Z' b κ z)).eval) :=
    Probability.PMF.bind_congr_on_support _ _ _ fun z hz =>
      eval_run_dynUniformHopEnv_eq_of_replyCap dSID C Z Z' b κ z (Nat.le_add_right _ _) M
        (hW κ C) hR' hI' hM fun K hK =>
          hrun K (fun _ => True) (fun _ _ => trivial) (fun q s _ x hx => ⟨hK q s x hx, trivial⟩) hz
  have hUR : sampled (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z b)) draw κ =
      sampled (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z' b)) draw κ := by
    simp only [sampled, exec_dummyAdversary]
    exact hhop _ hR'
  have hUI := hhop (execMachine φ S κ C) hI'
  rw [hreal, hideal, hUR]
  change _ = _ * Game.advantage _ ((draw κ).eval.bind fun z =>
    ((execMachine φ S κ C).run (dynUniformHopEnv C ρ π φ S Z b κ z)).eval)
  rw [hUI]
  exact advantage_sampled_composeDyn_eq_dyadicSize_mul ρ π φ S C Z' b draw κ fun z _ =>
    (isQueryBounded_absorbDynHybrid_concrete C hρ_q (hZ'q κ z)).mono hb

section CompAsym
variable (dSID : Decoder encSID) {qρ : ℕ → ℕ}
  (hρ_q : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hqρ : PolynomiallyBounded qρ)
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hρ : ρ.IsPPT dSID party net subParty)
  (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
    (WordInterface.protocol party net))
  (hπ : π.IsPPT subParty nq₁)
  (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
  (hφ : φ.IsPPT subParty nq₂)
  (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
  (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
  (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
    (WordInterface.net (WordPort.sum subParty nq₁)))
  (hScost : AdversaryRequestCostBounded (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁) S)
  (hsingle : ∀ C (D : Environment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
    (Profile.execCut subParty nq₁ (WordPort.sum subParty nq₁) π).Tests
      subParty (WordPort.sum subParty nq₁) (dummyAdversary n _ _) C D →
    Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D))
include hρ_q hqρ hparty hsubParty hρ hρR hπ hπR hφ hφR hS hSR hScost hsingle

/-- Computational dummy-adversary `Profile.execCut` witness for `composeDyn` from pure component
premises (no `execMachine` premises and no `Z.PolyBounded`). -/
theorem composeDyn_execCut_dummyWitness :
    let outer₁ := dynOuterNetPort dSID party net subParty nq₁
    Witness party outer₁ (dynComposeExecCutSource dSID party net subParty nq₁ outer₁
        (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ outer₁ (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S) := by
  have hφS := execMachine_isPPT_of_replyBounded_cost hsubParty hφ hφR hS hScost
  have hφSR := (hSR.liftRight (iL := WordInterface.net subParty)).comp hφR.routeCorrupt
  obtain ⟨rc, hrcP, htele⟩ := exists_dynCompose_telescoping_cap dSID hρR hπR hφR hSR
  obtain ⟨cQ, dQ, hQ⟩ := Cslib.polynomiallyBounded_iff_le.mp hqρ
  refine ⟨⟨hS.dynHybridSimWord dSID party net, trivial⟩, fun C Z ⟨hZ, _⟩ => ⟨hZ,
      ReplyCap.of_global Z C ((hSR.dynHybridSimWord dSID party net).liftRight
        (iL := WordInterface.net party)),
      ReplyCap.of_global _ C (hρR.composeDyn dSID hφR).routeCorrupt⟩,
    fun C Z ⟨hZ, _⟩ draw hdraw => ?_⟩
  obtain ⟨budget, hbp, hrc, hwr⟩ := exists_polyRuntimeSchedule hZ hdraw rc hrcP
  obtain ⟨cT, dT, hT⟩ := Cslib.polynomiallyBounded_iff_le.mp hbp.env_poly.steps_poly
  let b : ℕ → ℕ := fun κ => ucAbsorbBound (2 * (cT * (κ + 1) ^ dT)) (cQ * (κ + 1) ^ dQ)
  have hb : ComputableInPolyTime b encUnary encUnary := by
    dsimp only [b, ucAbsorbBound]
    polytime
  have hD := hZ.dynUniformHopEnv dSID C hb hparty hsubParty hρ hρR hπ hπR
    (hφS.toPackage C) (hφSR.toPackage C)
  have hneg := hsingle C _ ⟨hD, adversaryCap_dummy subParty _ C _,
    ReplyCap.of_global _ C hπR.routeCorrupt⟩ draw hdraw
  negligible using fun κ => by
    obtain ⟨hEnv, _, haux⟩ := hwr κ
    have hble : ucAbsorbBound (2 * (budget κ).env.steps) (qρ κ) ≤ b κ := by
      have h1 := hT κ
      have h2 := hQ κ
      dsimp only [b, ucAbsorbBound]
      gcongr
    exact le_of_eq (htele C Z b draw κ (qρ κ) _ _ _ (hρ_q κ C) hble hEnv (hrc κ) haux)

/-- Computational general-adversary `Profile.execCut` witness for `composeDyn` from pure component
premises (no `execMachine` premises and no `PolyBounded` on `A` or `Z`). -/
theorem composeDyn_execCut_witness
    (hA : (dynComposeExecCutSource dSID party net subParty nq₁ control
      (composeDyn ρ π)).Eligible control A) :
    Witness party control
      (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) :=
  lift_dummyWitness_execCut dSID hS hSR (composeDyn_execCut_dummyWitness dSID hρ_q hqρ hparty
    hsubParty hρ hρR hπ hπR hφ hφR hS hSR hScost hsingle) hA

/-- Computational asymptotic `Profile.execCut` emulation for `composeDyn` from pure component
premises (no `execMachine` premises and no `PolyBounded` on `A` or `Z`). -/
theorem composeDyn_execCut_emulatesOn (control : WordPort AdvQ AdvR) :
    EmulatesOn party control
      (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) :=
  fun _ hA => ⟨_, composeDyn_execCut_witness dSID hρ_q hqρ hparty hsubParty hρ hρR hπ hπR hφ hφR
    hS hSR hScost hsingle hA⟩
end CompAsym

section SteadyAsym
variable (dSID : Decoder encSID) {qρ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  (certρ : PPTCertificate ρ (WordInterface.net (WordPort.dynParty dSID subParty))
    (WordInterface.protocol party net))
  (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
    certρ.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ certρ.growth p w)
  (budget : PPTParam n → List Bool → ℕ)
  (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
    (encProd (encPPTParam n) encBits x).length) (fun x => budget x.1 x.2))
  (sends : ∀ (p : PPTParam n) (req : (WordInterface.protocol party net).Channel × List Bool)
    (s : (ρ p.secParam p.corrupted).State),
    OracleComp.IsCostBounded (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost
      (((ρ p.secParam p.corrupted).handle
        ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s) (budget p req.2))
  (hρ_q : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hqρ : PolynomiallyBounded qρ) (hε : Negligible ε)
  (hφ : φ.IsPPT subParty nq₂)
  (hS : SteadyAdversaryAdmissible (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁) S)
  (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ)
include hparty hsubParty certρ steady budget hbudget sends hρ_q hqρ hε hφ hS hstat

/-- Steady-simulator `Profile.execCut` witness for `composeDyn` from a uniform statistical
single-session bound, with NO `Machine.IsReplyBounded` on `ρ`, `π`, `φ`, or `S` and NO
`PolyBounded` on `A` or `Z`. -/
theorem composeDyn_execCut_witness_of_steady_uniform
    (hA : (dynComposeSteadyExecCutSource dSID party net subParty nq₁ control
      (composeDyn ρ π)).Eligible control A) :
    Witness party control
      (dynComposeSteadyExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) := by
  rcases hA with ⟨hAppt, hAst⟩
  obtain ⟨certS, _⟩ := hS.steady
  have hWφ := composeDynWord_isPPT_of_steady dSID hsubParty certρ steady budget hbudget sends hφ
  have hSW := Adversary.IsPPT.dynHybridSimWord dSID party net ⟨certS⟩
  have hSWst := hS.dynHybridSimWord dSID party net
  have hSim := hAst.isPPT_compSim hSW
  refine ⟨⟨hSim, trivial⟩, fun C _ ⟨hZ, _, hZc⟩ => ⟨hZ, execCap_composeDyn_of_cost dSID hparty hWφ
      hSim (hAst.compSim hSWst).requestCostBounded C hZc⟩,
    fun C Z ⟨hZ, ⟨hcapA, hcapX⟩, hZc⟩ draw hdraw => ?_⟩
  let Z' := absorbAdversary C A Z
  have hcl := close_of_execCap_ind (hZ.absorbAdversary_of_reachable hAppt C hcapA)
    ⟨adversaryCap_dummy party _ C Z',
      by simpa only [ProtocolCap, absorbAdversary_dummy] using hcapX⟩
    (execCap_composeDyn_of_cost dSID hparty hWφ hSW hSWst.requestCostBounded C
      (hasPolyRequestCost_absorbAdversary party _ control hAst.requestCostBounded C Z hZc))
    (ind_composeDyn_dummy_of_uniform hρ_q hstat) fun q hq =>
      hε.polynomiallyBounded_mul (by
        unfold ucAbsorbBound
        fun_prop)
  simpa only [sampled, exec_eq_exec_dummy (composeDyn ρ π) A, exec_compSim] using hcl draw hdraw

/-- Steady-simulator `Profile.execCut` emulation into `dynComposeExecCutTarget` without global reply
bounds on `ρ`, `π`, `φ`, or `S`. -/
theorem composeDyn_execCut_emulatesOn_of_steady_uniform (control : WordPort AdvQ AdvR) :
    EmulatesOn party control
      (dynComposeSteadyExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) :=
  fun _ hA => ⟨_, composeDyn_execCut_witness_of_steady_uniform dSID hparty hsubParty certρ steady
    budget hbudget sends hρ_q hqρ hε hφ hS hstat hA⟩

/-- Steady-simulator `Profile.execCut` emulation preserving `dynComposeSteadyExecCutSource` at the
target endpoint for transitive chaining via `EmulatesOn.trans`. -/
theorem composeDyn_steadyExecCut_emulatesOn_of_uniform (control : WordPort AdvQ AdvR) :
    EmulatesOn party control
      (dynComposeSteadyExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
      (dynComposeSteadyExecCutSource dSID party net subParty nq₂ control (composeDyn ρ φ))
      (composeDyn ρ π) (composeDyn ρ φ) := fun _ hA =>
  ⟨_, (composeDyn_execCut_witness_of_steady_uniform dSID hparty hsubParty certρ steady budget
    hbudget sends hρ_q hqρ hε hφ hS hstat hA).mono
    (fun hE => ⟨hE.1, hA.2.compSim (hS.dynHybridSimWord dSID party net)⟩)
    (fun _ _ hz => hz) (fun _ _ ⟨_, _, hc⟩ ⟨hZ, hcap⟩ => ⟨hZ, hcap, hc⟩)⟩
end SteadyAsym

/-- Exact `EmulatesOn` equivalence between `composeDynWord` and `composeDyn` on matched
`dynComposeExecCutSource` / `dynComposeExecCutTarget` profiles. -/
theorem emulatesOn_composeDynWord_execCut_iff (dSID : Decoder encSID) :
    EmulatesOn party control
        (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDynWord ρ π))
        (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDynWord ρ φ))
        (composeDynWord ρ π) (composeDynWord ρ φ) ↔
      EmulatesOn party control
        (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π))
        (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
        (composeDyn ρ π) (composeDyn ρ φ) :=
  ⟨fun h => ((emulatesOn_composeDynWord_iff ρ π φ).mp h).mono (fun _ hA => hA) (fun _ hS => hS)
      (fun A _ C Z ⟨hZ, hc⟩ => ⟨hZ, (execCap_composeDynWord_iff dSID A C Z).mpr hc⟩)
      (fun _ T _ _ C Z _ ⟨hZ, hc⟩ => ⟨hZ, (execCap_composeDynWord_iff dSID T C Z).mp hc⟩),
    fun h => (emulatesOn_composeDynWord_iff ρ π φ).mpr (h.mono (fun _ hA => hA) (fun _ hS => hS)
      (fun A _ C Z ⟨hZ, hc⟩ => ⟨hZ, (execCap_composeDynWord_iff dSID A C Z).mp hc⟩)
      (fun _ T _ _ C Z _ ⟨hZ, hc⟩ => ⟨hZ, (execCap_composeDynWord_iff dSID T C Z).mpr hc⟩))⟩

end Asymptotic

/-! ### 5. Closed `IsPPT encBool` execution laws and infinite-`SID` boundary -/

section ClosedExec

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq : WordPort NQ NR} {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂}
  {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {σ : Protocol n SubIn SubOut NQ NR}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}

/-- Conditional closed `IsPPT encBool` execution law for `composeDyn ρ σ` (valid even for infinite
`SID`) from `(composeDynWord ρ σ).IsPPT` and `ExecCap`. -/
theorem isPPT_exec_composeDyn_of_execCap (dSID : Decoder encSID)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hW : (composeDynWord ρ σ).IsPPT party (WordPort.dynNet dSID net (WordPort.sum subParty nq)))
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR}
    (hA : A.IsPPT (dynOuterNetPort dSID party net subParty nq) control)
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hcap : ExecCap party (WordPort.dynNet dSID net (WordPort.sum subParty nq)) control
      (composeDyn ρ σ) A C Z) :
    IsPPT encBool (fun κ z => exec (composeDyn ρ σ) A C Z κ z) := by
  obtain ⟨capA, capW⟩ := (execCap_composeDynWord_iff dSID A C Z).mpr hcap
  simpa only [exec_composeDynWord] using isPPT_exec_of_reachable hparty hW hA hZ C capA capW

/-- Closed real-world `IsPPT encBool` execution law for `composeDyn ρ π` from pure component
premises and a `dynComposeExecCutSource`-admitted test. -/
theorem isPPT_real_exec_composeDyn_execCut (dSID : Decoder encSID)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty) (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length) (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : (WordInterface.protocol party net).Channel × List Bool)
      (s : (ρ p.secParam p.corrupted).State),
      OracleComp.IsCostBounded (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s) (budget p req.2))
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    (hA : A.IsPPT (dynOuterNetPort dSID party net subParty nq₁) control)
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    (htest : (dynComposeExecCutSource dSID party net subParty nq₁ control (composeDyn ρ π)).Tests
      party control A C Z) :
    IsPPT encBool (fun κ z => exec (composeDyn ρ π) A C Z κ z) :=
  isPPT_exec_composeDyn_of_execCap dSID hparty
    (composeDynWord_isPPT_of_replyBounded dSID hsubParty hρ hπ hπR budget hbudget sends)
    hA htest.1 htest.2

/-- Conditional closed ideal-world `IsPPT encBool` execution law for any `Witness` targeting
`dynComposeExecCutTarget` on `composeDyn ρ φ`, given `(composeDynWord ρ φ).IsPPT`. -/
theorem isPPT_ideal_exec_composeDyn_execCut {N₁ R₁ : Type} (dSID : Decoder encSID)
    {p : Profile n In Out N₁ R₁ AdvQ AdvR} {X : Protocol n In Out N₁ R₁}
    {A : ExecAdversary n In Out N₁ R₁ AdvQ AdvR}
    {T : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR}
    (w : Witness party control p
      (dynComposeExecCutTarget dSID party net subParty nq₂ control (composeDyn ρ φ))
      X (composeDyn ρ φ) A T)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hW : (composeDynWord ρ φ).IsPPT party (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)))
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    (hz : p.Tests party control A C Z) :
    IsPPT encBool (fun κ z => exec (composeDyn ρ φ) T C Z κ z) :=
  let ⟨hZ, hcap⟩ := w.carry C Z hz
  isPPT_exec_composeDyn_of_execCap dSID hparty hW w.eligible.1 hZ hcap

/-- Over any infinite `SID`, `composeDyn ρ σ` has an uncountable state space and therefore admits no
`Protocol.IsPPT` certificate (motivating `composeDynWord`). -/
theorem not_isPPT_composeDyn_of_infinite [Infinite SID]
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (party : WordPort (Fin n × In) (Option Out))
    (netPort : WordPort (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR)) : ¬ (composeDyn ρ σ).IsPPT party netPort := by
  classical
  rintro ⟨cert⟩
  obtain ⟨sρ, _⟩ := (ρ 0 ∅).init.eval.support_nonempty
  obtain ⟨sσ, _⟩ := (σ 0 ∅).init.eval.support_nonempty
  have hinj : Function.Injective (fun f : SID → Bool =>
      (cert.codec 0 ∅).enc (sρ, fun sid => if f sid then some sσ else none)) := by
    intro f g hfg
    have h := congrArg Prod.snd ((cert.codec 0 ∅).enc.injective hfg)
    funext sid
    have hs := congrFun h sid
    cases hf : f sid <;> cases hg : g sid <;> simp [hf, hg] at hs ⊢
  have : Countable (SID → Bool) := hinj.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (SID → Bool)
  let e := Infinite.natEmbedding SID
  obtain ⟨k, hk⟩ := hg (fun s => decide (∀ j, e j = s → g j s = false))
  have hke := congrFun hk (e k)
  cases hval : g k (e k) <;> simp [hval, e.injective.eq_iff] at hke

end ClosedExec

end Cslib.Crypto.Protocols.UC
