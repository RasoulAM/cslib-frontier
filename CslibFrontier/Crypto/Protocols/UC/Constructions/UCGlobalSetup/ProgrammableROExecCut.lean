/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# `Profile.execCut` Target Hardening and Strict-PPT Certificates for `ProgrammableRO`

Original library infrastructure (no cited theorem endpoint is claimed) advancing `#10521`, `#6043`,
and `#11047` on top of `ProgrammableROConcrete` and `ProgrammableRO`:

* **`Profile.execCut` profiles & global interface (`progRO*`):** matched
  `Profile.execCut`/`RuntimeBudget` profiles parameterized over arbitrary `(party, back, control)`
  word ports (concrete callers can supply `roUnitNetPort` and `roBitsPort` from
  `CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ExecCut`), and an exposed
  `2`-channel authenticated `WordInterface` (`progROGlobalInterface`) with `@[simp]` field lemmas.
* **Dyadic-free, arbitrary-`X` caps & realization:** global reply bounds, unconditional
  `ProtocolCap`, steadiness-free `ExecCap`, and `0`-error concrete/asymptotic `Profile.execCut`
  realization of `indepTypedROFunc` by `localProgROProto`.
* **Fixed-instance strict PPT, closed execution & sharpness (`#5285`):** `IsPPT` certificates for
  `indepTypedROFunc`, `localProgROProto`, and `localProgRODriftProto` under `[Finite X]` and
  `∃ k, card Val = 2 ^ k` (giving `BoundedEmulation` and exact sharpness converses), plus closed
  `IsPPT encBool` execution laws over **arbitrary** `X` (without `[Finite X]`) via a list-cached
  `memoize` proxy.
* **Authenticated global-setup strict PPT:** polytime batch writes (`computable_progRO_patch`,
  `computable_progRO_program`), `GlobalSetup.IsPPT` for `ProgrammableRO.resource`,
  `GlobalProtocol.IsPPT` for `progROReaderProto`/`progROReinstallProto`, and closed `GlobalExec`
  `IsPPT encBool` laws over **arbitrary** `Sid` (without `[Finite Sid]`) and fixed finite `X`.
* **Sharp `Profile.execCut` drift separation:** sharp `< 1` programming-drift emulation
  (`(card Val)⁻¹`) with concrete/asymptotic/`BoundedEmulation` refutations.

## Model boundary

* **Pull-based word-port UC (`#10521`, `#6043`, `#11047`):** `1`-party, static-corruption,
  pull-based, uniform strict-PPT word-port UC with zero hardness assumptions and `PPT.GlobalSetup`.
  No equivalence with ITM UC [Canetti2020] or GUC [CanettiDPW2007] is claimed.
* **Fixed-instance strict PPT (`#5285`):** `*_isPPT_of_fixedFinite` certificates are uniform in
  `(κ, replyBound, C, req, state)` (including arbitrary `.program` batch lengths on `resource`),
  not uniform in `Nat.card X`, `Nat.card Sid`, or `Fintype.card Val`. The closed execution laws
  `isPPT_real_exec_localProgRO_execCut` and `isPPT_ideal_exec_indepTypedRO_execCut` drop
  `[Finite X]`, and `isPPT_globalExec_progROReader_of_fixedFinite` and
  `isPPT_globalExec_progROReinstall_of_fixedFinite` drop `[Finite Sid]` (retaining `[Finite X]`
  for arbitrary unrelated `party` and `decX`), because they observe only the closed `Bool` output
  via list-cached proxies; `localProgRODriftCheckEnv_isPPT` requires only `[DecidableEq Val]`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROExecCutTarget`, `progROExecCutSource`,
  `progRODriftExecCutTarget`, `progROExecCutRuntimeSource`, `progROExecCutRuntimeTarget`,
  `progRODriftExecCutRuntimeTarget`, `progROCallerEquiv`, `encProgROCaller`, `progROCallerDecoder`,
  `progROGlobalInterface`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROExecCutSource_eligible_dummy`,
  `progROExecCutSource_tests_dummy`, `tests_progROExecCutTarget_iff`,
  `tests_progROExecCutSource_iff`: dummy-adversary eligibility and admission, and test-admission
  characterizations for the `Profile.execCut` profiles.

## Main results

* Caps & realization: `Cslib.Crypto.Protocols.UC.ProgrammableRO.indepTypedROFunc_isReplyBounded`,
  `localProgROProto_isReplyBounded`, `localProgRODriftProto_isReplyBounded`,
  `protocolCap_indepTypedROFunc`, `protocolCap_localProgROProto`,
  `protocolCap_localProgRODriftProto`, `execCap_indepTypedROFunc_of_cost`,
  `execCap_localProgROProto_of_cost`, `execCap_localProgRODriftProto_of_cost`,
  `localProgRO_execCut_concreteWitness`, `localProgRO_execCut_concreteEmulates`,
  `localProgRO_execCut_witness`, `localProgRO_execCut_emulatesOn`.
* Fixed-instance strict PPT & sharpness: `indepTypedROFunc_isPPT_of_fixedFinite`,
  `localProgROProto_isPPT_of_fixedFinite`, `localProgRODriftProto_isPPT_of_fixedFinite`,
  `localProgRO_boundedEmulation_of_fixedFinite`, `isPPT_real_exec_localProgRO_execCut`,
  `isPPT_ideal_exec_indepTypedRO_execCut`, `not_indepTypedROFunc_isPPT_of_not_dyadic`,
  `not_localProgROProto_isPPT_of_not_dyadic`, `not_localProgRODriftProto_isPPT_of_not_dyadic`,
  `not_indepTypedROFunc_isPPT_of_infinite`, `not_localProgROProto_isPPT_of_infinite`,
  `not_localProgRODriftProto_isPPT_of_infinite`.
* Global-setup PPT: `computable_progRO_patch`, `computable_progRO_program`,
  `progROResource_isReplyBounded`, `progROResource_isPPT_of_fixedFinite`,
  `progROReaderProto_isReplyBounded`, `progROReinstallProto_isReplyBounded`,
  `progROReaderProto_isPPT_of_fixedFinite`, `progROReinstallProto_isPPT_of_fixedFinite`,
  `isPPT_globalExec_progROReader_of_fixedFinite`, `isPPT_globalExec_progROReinstall_of_fixedFinite`.
* Drift separation: `localProgRO_drift_execCut_concreteEmulates`, `localProgRODriftCheckEnv_isPPT`,
  `localProgRODriftCheckEnv_hasPolyRequestCost`,
  `exists_budget_not_localProgRO_drift_concreteEmulates`,
  `not_localProgRO_drift_execCut_emulatesOn`, `not_localProgRO_drift_boundedEmulation`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, rev. Feb 2020).
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (TCC 2007 / ePrint 2006/432).
-/

public section

namespace Cslib.Crypto.Protocols.UC.ProgrammableRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. `Profile.execCut` Profiles -/

section Profiles

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]
variable {AdvQ AdvR : Type} (party : WordPort (Fin 1 × X) (Option Val))
  (back : WordPort Unit Unit) (control : WordPort AdvQ AdvR)

/-- `Profile.execCut`-hardened ideal target profile for `(indepTypedROFunc X Val).toProtocol`. -/
@[expose] noncomputable def progROExecCutTarget :
    Computational.Profile 1 X Val Unit Unit AdvQ AdvR :=
  Computational.Profile.execCut party back control (indepTypedROFunc X Val).toProtocol

/-- `Profile.execCut`-hardened source profile for `localProgROProto X Val`. -/
@[expose] noncomputable def progROExecCutSource :
    Computational.Profile 1 X Val Unit Unit AdvQ AdvR :=
  Computational.Profile.execCut party back control (localProgROProto X Val)

/-- `Profile.execCut`-hardened target profile for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
@[expose] noncomputable def progRODriftExecCutTarget [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val) :
    Computational.Profile 1 X Val Unit Unit AdvQ AdvR :=
  Computational.Profile.execCut party back control (localProgRODriftProto X Val x₀ v₀ v₁)

/-- Concrete `RuntimeBudget` source profile wrapping `progROExecCutSource`. -/
@[expose] noncomputable def progROExecCutRuntimeSource (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (progROExecCutSource X Val party back control) minCap

/-- Concrete `RuntimeBudget` ideal target profile wrapping `progROExecCutTarget`. -/
@[expose] noncomputable def progROExecCutRuntimeTarget (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (progROExecCutTarget X Val party back control) minCap

/-- Concrete `RuntimeBudget` drift target profile wrapping `progRODriftExecCutTarget`. -/
@[expose] noncomputable def progRODriftExecCutRuntimeTarget [DecidableEq Val]
    (x₀ : X) (v₀ v₁ : Val) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (progRODriftExecCutTarget X Val party back control x₀ v₀ v₁) minCap

/-- The dummy adversary is eligible under `progROExecCutSource` at `WordPort.sum party back`. -/
theorem progROExecCutSource_eligible_dummy :
    (progROExecCutSource X Val party back (WordPort.sum party back)).Eligible
      (WordPort.sum party back) (dummyAdversary 1 (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)) :=
  ⟨Adversary.isPPT_dummyAdversary 1 (WordPort.sum party back), trivial⟩

/-! ### 2. Dyadic-Free, Arbitrary-`X` Reply Bounds, `ProtocolCap`, and `ExecCap` -/

/-- Global constant reply bound for `(indepTypedROFunc X Val).toProtocol` (dyadic-free). -/
theorem indepTypedROFunc_isReplyBounded :
    Machine.IsReplyBounded (indepTypedROFunc X Val).toProtocol WordInterface.empty
      (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Global constant reply bound for `localProgROProto X Val` (dyadic-free). -/
theorem localProgROProto_isReplyBounded :
    Machine.IsReplyBounded (localProgROProto X Val) WordInterface.empty
      (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Global constant reply bound for `localProgRODriftProto X Val x₀ v₀ v₁` (dyadic-free). -/
theorem localProgRODriftProto_isReplyBounded [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val) :
    Machine.IsReplyBounded (localProgRODriftProto X Val x₀ v₀ v₁) WordInterface.empty
      (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Unconditional `ProtocolCap` for `(indepTypedROFunc X Val).toProtocol`. -/
theorem protocolCap_indepTypedROFunc (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    Computational.ProtocolCap party back (indepTypedROFunc X Val).toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (indepTypedROFunc_isReplyBounded X Val party back).routeCorrupt

/-- Unconditional `ProtocolCap` for `localProgROProto X Val`. -/
theorem protocolCap_localProgROProto (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    Computational.ProtocolCap party back (localProgROProto X Val) A C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C A Z) C
    (localProgROProto_isReplyBounded X Val party back).routeCorrupt

/-- Unconditional `ProtocolCap` for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
theorem protocolCap_localProgRODriftProto [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (C : Finset (Fin 1))
    (Z : Environment 1 X Val AdvQ AdvR) :
    Computational.ProtocolCap party back (localProgRODriftProto X Val x₀ v₀ v₁) S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (localProgRODriftProto_isReplyBounded X Val party back x₀ v₀ v₁).routeCorrupt

/-- Every strict-PPT environment is admitted by `progROExecCutSource` against `dummyAdversary`. -/
theorem progROExecCutSource_tests_dummy (C : Finset (Fin 1))
    {Z : Environment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)}
    (hZ : Z.IsPPT party (WordPort.sum party back)) :
    (progROExecCutSource X Val party back (WordPort.sum party back)).Tests party
      (WordPort.sum party back) (dummyAdversary 1 (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
      C Z :=
  ⟨hZ, Computational.adversaryCap_dummy party (WordPort.sum party back) C Z,
    protocolCap_localProgROProto X Val party back _ C Z⟩

/-- `progROExecCutTarget` test admission reduces to `Z.IsPPT ∧ AdversaryCap`. -/
theorem tests_progROExecCutTarget_iff (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    (progROExecCutTarget X Val party back control).Tests party control S C Z ↔
      Z.IsPPT party control ∧
        Computational.AdversaryCap party (WordPort.sum party back) control S C Z := by
  simp only [progROExecCutTarget, Computational.Profile.tests_execCut_iff, Computational.ExecCap,
    protocolCap_indepTypedROFunc X Val party back S C Z, and_true]

/-- `progROExecCutSource` test admission reduces to `Z.IsPPT ∧ AdversaryCap`. -/
theorem tests_progROExecCutSource_iff (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    (progROExecCutSource X Val party back control).Tests party control A C Z ↔
      Z.IsPPT party control ∧
        Computational.AdversaryCap party (WordPort.sum party back) control A C Z := by
  simp only [progROExecCutSource, Computational.Profile.tests_execCut_iff, Computational.ExecCap,
    protocolCap_localProgROProto X Val party back A C Z, and_true]

/-- Steadiness-free `ExecCap` for `(indepTypedROFunc X Val).toProtocol` (`#10521`). -/
theorem execCap_indepTypedROFunc_of_cost {S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum party back) control) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR} (hcost : HasPolyRequestCost party control Z) :
    Computational.ExecCap party back control (indepTypedROFunc X Val).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := party)).replyCapOn_of_cost C Z hcost,
    protocolCap_indepTypedROFunc X Val party back S C Z⟩

/-- Steadiness-free `ExecCap` for `localProgROProto X Val` (`#10521`). -/
theorem execCap_localProgROProto_of_cost {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum party back) control) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR} (hcost : HasPolyRequestCost party control Z) :
    Computational.ExecCap party back control (localProgROProto X Val) A C Z :=
  ⟨(hA.liftAdversary (party := party)).replyCapOn_of_cost C Z hcost,
    protocolCap_localProgROProto X Val party back A C Z⟩

/-- Steadiness-free `ExecCap` for `localProgRODriftProto X Val x₀ v₀ v₁` (`#10521`). -/
theorem execCap_localProgRODriftProto_of_cost [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    {S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum party back) control) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR} (hcost : HasPolyRequestCost party control Z) :
    Computational.ExecCap party back control (localProgRODriftProto X Val x₀ v₀ v₁) S C Z :=
  ⟨(hS.liftAdversary (party := party)).replyCapOn_of_cost C Z hcost,
    protocolCap_localProgRODriftProto X Val party back x₀ v₀ v₁ S C Z⟩

/-! ### 3. Concrete & Asymptotic `Profile.execCut` Realization -/

/-- Zero-error `RuntimeBudget` witness for `localProgROProto` into `progROExecCutRuntimeTarget`. -/
theorem localProgRO_execCut_concreteWitness (minCap : ℕ → ℕ)
    {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) :
    Computational.ConcreteWitness
      (progROExecCutRuntimeSource X Val party back control minCap)
      (progROExecCutRuntimeTarget X Val party back control minCap)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol A A
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq hA
    (fun _ _ C Z _ ⟨⟨hAdv, _⟩, hRt⟩ =>
      ⟨⟨hAdv, protocolCap_indepTypedROFunc X Val party back A C Z⟩, hRt⟩)
    (eval_exec_localProgROProto X Val A)

/-- Zero-error `RuntimeBudget` concrete emulation of `indepTypedROFunc` by `localProgROProto`. -/
theorem localProgRO_execCut_concreteEmulates (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (progROExecCutRuntimeSource X Val party back control minCap)
      (progROExecCutRuntimeTarget X Val party back control minCap)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, localProgRO_execCut_concreteWitness X Val party back control minCap hA⟩

/-- Asymptotic `Profile.execCut` witness for `localProgROProto` realizing `indepTypedROFunc`. -/
theorem localProgRO_execCut_witness {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) :
    Computational.Witness party control
      (progROExecCutSource X Val party back control)
      (progROExecCutTarget X Val party back control)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol A A where
  eligible := hA
  carry C Z := fun ⟨hZ, hAdv, _⟩ =>
    ⟨hZ, hAdv, protocolCap_indepTypedROFunc X Val party back A C Z⟩
  close C Z _ := Computational.Close.of_eval_eq (eval_exec_localProgROProto X Val A C Z)

/-- Asymptotic `EmulatesOn` of `indepTypedROFunc` by `localProgROProto` in `Profile.execCut`. -/
theorem localProgRO_execCut_emulatesOn :
    Computational.EmulatesOn party control
      (progROExecCutSource X Val party back control)
      (progROExecCutTarget X Val party back control)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol :=
  fun _ hA => ⟨_, localProgRO_execCut_witness X Val party back control hA⟩

end Profiles

/-! ### 4. Uniform Strict-PPT Certificates, `BoundedEmulation`, and Sharpness Boundaries -/

section StrictPPTAndSharpness

private theorem computable_partyIndex_fin1 {X Val : Type}
    (party : WordPort (Fin 1 × X) (Option Val)) :
    ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits (encFinite (Fin 1)) :=
  (ComputableInPolyTime.const (0 : Fin 1)).of_enc_eq fun _ => congrArg _ (Fin.eq_zero _)

private theorem isPPTOn_uniform_dyadic {α Val : Type} [Fintype Val] [Nonempty Val]
    (encIn : α ↪ List Bool) (encVal : Val ↪ List Bool)
    (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    IsPPTOn encIn encVal (fun _ => ProbComp.uniform Val) := by
  obtain ⟨k, hk⟩ := hdyad
  exact isPPTOn_fixedDyadic encIn encVal _ ((OracleComp.queriesSatisfy_map_iff _ _).mpr
    (OracleComp.QueriesSatisfy.query ⟨k, (Nat.sub_add_cancel Fintype.card_pos).trans hk⟩))

private theorem queriesSatisfy_read_dyadic {Sid X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (sid : Sid) (x : X) (s : State (X := X) Sid (fun _ => Val)) :
    OracleComp.QueriesSatisfy IsDyadicDraw (read (X := X) (V := fun _ => Val) sid x s) := by
  cases h : s.cells sid x with
  | some v =>
    rw [read_hit sid x s v h]
    exact .pure _
  | none =>
    obtain ⟨k, hk⟩ := hdyad
    rw [read_miss sid x s h, OracleComp.queriesSatisfy_map_iff]
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (OracleComp.QueriesSatisfy.query ⟨k, (Nat.sub_add_cancel Fintype.card_pos).trans hk⟩)

private theorem areDyadicDraws_sample {ι : Type} {S : ι → Type} {α : Type} {p : ProbComp α}
    (hp : OracleComp.QueriesSatisfy IsDyadicDraw p) :
    AreDyadicDraws (ProbOracleComp.sample (spec := S) p) := by
  induction p using OracleComp.induction with
  | pure _ => exact .pure _
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun a => ih a (hk a)⟩

private theorem progRO_closed_protocol_isPPT {X Val : Type} [Finite X]
    (π : Protocol 1 X Val Unit Unit) (hconst : ∀ κ C, π κ C = π 0 ∅)
    (hfin : Finite (π 0 ∅).State)
    (hinit : OracleComp.QueriesSatisfy IsDyadicDraw (π 0 ∅).init)
    (hstep : ∀ q s, AreDyadicDraws (((π 0 ∅).handle q).run s))
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit) :
    π.IsPPT party back := by
  let _ : ∀ q : Empty, Finite (OracleSpec.empty q) := fun q => q.elim
  let _ : ∀ _ : Finset (Fin 1), Finite (π 0 ∅).State := fun _ => hfin
  have hEq : π = fun _ _ => π 0 ∅ := funext fun κ => funext fun C => hconst κ C
  rw [hEq]
  obtain ⟨cert, _, _⟩ := PPTCertificate.exists_of_fixedFinite (n := 1) (fun _ => π 0 ∅)
    WordInterface.empty (WordInterface.protocol party back) (fun _ => hinit) (fun _ => hstep)
  exact ⟨cert⟩

section FixedFinitePlainUC

variable (X Val : Type) [Finite X] [DecidableEq X] [Fintype Val] [Nonempty Val]
  (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)

/-- Fixed-instance (`#5285`) strict-PPT certificate for `indepTypedROFunc X Val` (sharp). -/
theorem indepTypedROFunc_isPPT_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    (indepTypedROFunc X Val).IsPPT party back := by
  let _ : Nonempty (State (X := X) Unit (fun _ => Val)) := ⟨empty⟩
  let decS := Decoder.finite (State (X := X) Unit (fun _ => Val))
  let codec := WordCodec.ofDecoder decS
  let _ := party.queryDecoder.computableInPolyTime
  let _ := decS.computableInPolyTime
  refine ⟨{
    stateCodec := codec
    init := (ComputableInPolyTime.const (codec.enc empty)).isPPTOn.congr fun _ => by
      simp only [indepTypedROFunc, map_pure]
      rfl
    onInput := (IsPPTOn.finite_cases
      (tag := fun p : List Bool × List Bool => (party.queryDecoder.decode p.1, decS.decode p.2))
      (tagEncoding := encProd party.query (encFinite (State (X := X) Unit (fun _ => Val))))
      (branch := fun ⟨⟨_, x⟩, s⟩ _ => (fun r => (party.reply r.1, codec.enc r.2)) <$>
        (((indepTypedROFunc X Val).onInput 0 x).run s))
      (by polytime) fun ⟨⟨_, x⟩, s⟩ =>
        isPPTOn_fixedDyadic (encProd encBits encBits) (encProd encBits encBits) _ (by
          dsimp only [indepTypedROFunc, StateT.run]
          rw [OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
          exact queriesSatisfy_read_dyadic hdyad () x s)).congr fun ⟨w, sw⟩ => by
        dsimp only [IdealFunctionality.wordStep, codec, WordCodec.ofDecoder]
        rw [Fin.eq_zero (party.queryDecoder.decode w).1]
        rfl
    onBackdoor := IdealFunctionality.wordStep_isPPTOn decS (fun p => ((), p.2))
      (indepTypedROFunc X Val).onBackdoor (fun _ _ => rfl) (ComputableInPolyTime.of_finite _)
    normalize := decS.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card (State (X := X) Unit (fun _ => Val))
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ res _ =>
      (@length_encFinite_lt (State (X := X) Unit (fun _ => Val)) _ res.2).le.trans
        (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ res _ =>
      (@length_encFinite_lt (State (X := X) Unit (fun _ => Val)) _ res.2).le.trans
        (Nat.le_add_left _ _) }⟩

/-- Fixed-instance (`#5285`) strict-PPT certificate for `localProgROProto X Val` (sharp). -/
theorem localProgROProto_isPPT_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    (localProgROProto X Val).IsPPT party back := by
  refine progRO_closed_protocol_isPPT (localProgROProto X Val) (fun _ _ => rfl)
    (inferInstanceAs (Finite (Unit × State (X := X) Unit (fun _ => Val))))
    (.pure _) (fun q ⟨⟨⟩, s⟩ => ?_) party back
  rcases q with ⟨_, x⟩ | ⟨⟩
  · change AreDyadicDraws (Equiv.prodAssoc (Option Val) Unit (localProgROSetup X Val 0 ∅).State <$>
      (localProgROSetup X Val 0 ∅).runFrom
        ((some <$> ProbOracleComp.query (spec := fun _ : X => Val) x) >>= fun a => pure (a, ())) s)
    rw [bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query,
      AreDyadicDraws, OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
    exact areDyadicDraws_sample (queriesSatisfy_read_dyadic hdyad () x s)
  · exact .pure _

/-- Fixed-instance (`#5285`) strict-PPT certificate for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
theorem localProgRODriftProto_isPPT_of_fixedFinite [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    (localProgRODriftProto X Val x₀ v₀ v₁).IsPPT party back := by
  refine progRO_closed_protocol_isPPT (localProgRODriftProto X Val x₀ v₀ v₁) (fun _ _ => rfl)
    (inferInstanceAs (Finite (Unit × State (X := X) Unit (fun _ => Val))))
    (.pure _) (fun q ⟨⟨⟩, s⟩ => ?_) party back
  rcases q with ⟨_, x⟩ | ⟨⟩
  · change AreDyadicDraws
      (Equiv.prodAssoc (Option Val) Unit (localProgRODriftSetup X Val x₀ v₀ v₁ 0 ∅).State <$>
        (localProgRODriftSetup X Val x₀ v₀ v₁ 0 ∅).runFrom
          ((some <$> ProbOracleComp.query (spec := fun _ : X => Val) x) >>=
            fun a => pure (a, ())) s)
    rw [bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query,
      AreDyadicDraws, OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
    exact areDyadicDraws_sample ((queriesSatisfy_read_dyadic hdyad () x s).bind fun _ => by
      dsimp only
      split_ifs <;> exact .pure _)
  · exact .pure _

/-- Fixed-instance (`#5285`) `Computational.BoundedEmulation` for `localProgROProto` (`#10521`). -/
theorem localProgRO_boundedEmulation_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.BoundedEmulation party control back back
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol where
  routing := computable_partyIndex_fin1 party
  real := localProgROProto_isPPT_of_fixedFinite X Val party back hdyad
  ideal := (indepTypedROFunc_isPPT_of_fixedFinite X Val party back hdyad).toProtocol
  emulates := localProgRO_execCut_emulatesOn X Val party back control

end FixedFinitePlainUC

section ClosedExecPPT

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]

private noncomputable def listTypedROFunc : IdealFunctionality 1 X Val Unit Unit where
  State := List (X × Val)
  init := fun _ _ => pure []
  onInput := fun _ x s =>
    (fun r => (some r.1, r.2)) <$> memoize (fun _ => ProbComp.uniform Val) x s
  onBackdoor := fun _ s => pure ((), s)

private theorem listTypedROFunc_isPPT (party : WordPort (Fin 1 × X) (Option Val))
    (back : WordPort Unit Unit) (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    (listTypedROFunc X Val).toProtocol.IsPPT party back := by
  let encX : X ↪ List Bool :=
    ⟨fun x => party.query (0, x), fun _ _ h => (Prod.mk.inj (party.query.injective h)).2⟩
  let decX : Decoder encX := party.queryDecoder.map Prod.snd (fun x => (0, x)) (fun _ => rfl)
    fun ⟨i, x⟩ => congrArg (fun j => party.query (j, x)) (Fin.eq_zero i).symm
  let encC := encMemoCache encX (encFinite Val)
  let decC : Decoder encC := (decX.pair (Decoder.finite Val)).list
  let codec := WordCodec.ofDecoder decC
  have hdecX := decX.computableInPolyTime
  have hdecC := decC.computableInPolyTime
  have hmem := IsPPTOn.memoize (compute := fun _ _ => ProbComp.uniform Val)
    (isPPTOn_uniform_dyadic (encProd encBits encBits) (encFinite Val) hdyad)
    (query := fun p => decX.decode p.1) (cache := fun p => decC.decode p.2)
    (by polytime) (by polytime)
  have hpost : ComputableInPolyTime (fun r : Val × List (X × Val) =>
      (party.reply (some r.1), codec.enc r.2))
      (encProd (encFinite Val) encC) (encProd encBits encBits) :=
    ((ComputableInPolyTime.of_finite fun v : Val => party.reply (some v)).comp (.fst _ _)).prod
      (ComputableInPolyTime.snd _ _).encoding_comp
  exact IdealFunctionality.IsPPT.toProtocol ⟨{
    stateCodec := codec
    init := (ComputableInPolyTime.const (codec.enc [])).isPPTOn.congr fun _ => rfl
    onInput := (hmem.map hpost).congr fun _ => by
      simp only [IdealFunctionality.wordStep, listTypedROFunc, StateT.run, Functor.map_map]
      rfl
    onBackdoor := ((ComputableInPolyTime.const (back.reply ())).prod
      (hdecC.encoding_comp.comp (.snd _ _))).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, listTypedROFunc, StateT.run, map_pure]
      rfl
    normalize := hdecC.encoding_comp
    growth := fun req => 4 * (encX (decX.decode req)).length + (2 * Nat.card Val + 3)
    growth_poly := ((PolyBounded.const 4).mul hdecX.polyBounded_length).add (.const _)
    preserve_onInput := fun req s res hres => by
      change List (X × Val) at s
      change res ∈ ((fun r => (some r.1, r.2)) <$>
        memoize (fun _ => ProbComp.uniform Val) (decX.decode req) s).eval.support at hres
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hres
      obtain ⟨r, hr, rfl⟩ := hres
      rw [ProbComp.eval_memoize] at hr
      exact (memoize_cache_growth_le encX (encFinite Val)
        (fun _ => (ProbComp.uniform Val).eval) (decX.decode req) s (Nat.card Val)
        (fun v _ => (length_encFinite_lt v).le) r hr).trans_eq
        ((by omega : ∀ a b c d : ℕ, a + b + c + d = a + (b + (c + d))) _ _ _ _)
    preserve_onBackdoor := fun _ _ _ hres => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
      exact Nat.le_add_right _ _ }⟩

private theorem eval_exec_listTypedROFunc {AdvQ AdvR : Type}
    (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (listTypedROFunc X Val).toProtocol A C Z κ z).eval =
      (exec (indepTypedROFunc X Val).toProtocol A C Z κ z).eval := by
  let rep : List (X × Val) → State (X := X) Unit (fun _ => Val) :=
    fun c => ⟨fun _ y => c.lookup y⟩
  refine eval_exec_eq_of_protocol_represent (listTypedROFunc X Val).toProtocol
    (indepTypedROFunc X Val).toProtocol A C Z κ z rep (PMF.pure_map rep []) fun q c => ?_
  change List (X × Val) at c
  rcases q with ⟨_, x⟩ | ⟨⟩
  · simp only [IdealFunctionality.toProtocol, listTypedROFunc, indepTypedROFunc, StateT.run,
      Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp]
    cases h : c.lookup x with
    | some v =>
      rw [memoize_of_some _ _ _ v h, read_hit () x (rep c) v h, ProbComp.eval_pure,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
      rfl
    | none =>
      rw [memoize_of_none _ _ _ h, read_miss () x (rep c) h, bind_pure_comp, ProbComp.eval_map,
        ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun v => ?_)
      refine Prod.ext rfl (congrArg State.mk (funext fun ⟨⟩ => funext fun y => ?_))
      by_cases hy : y = x
      · subst hy
        simp only [List.lookup_cons_self, Function.update_self, patch_apply,
          List.dlookup_cons_eq, Option.some_or]
      · simp only [rep, List.lookup, beq_false_of_ne hy, Function.update_self, patch_apply,
          List.dlookup_cons_ne (β := fun _ : X => Val) [] ⟨x, v⟩ hy, List.dlookup_nil,
          Option.none_or]
  · simp only [IdealFunctionality.toProtocol, listTypedROFunc, indepTypedROFunc, StateT.run,
      Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]

variable (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)

/-- Closed untruncated real-world `IsPPT encBool` law for `localProgROProto` over arbitrary `X`
(without `[Finite X]`, `#10521`). -/
theorem isPPT_real_exec_localProgRO_execCut (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR}
    (hZ : (progROExecCutSource X Val party back control).Tests party control A C Z) :
    IsPPT encBool fun κ z => exec (localProgROProto X Val) A C Z κ z :=
  let ⟨hZppt, hAdv, _⟩ := hZ
  (isPPT_exec_of_reachable (computable_partyIndex_fin1 party)
    (listTypedROFunc_isPPT X Val party back hdyad) hA.1 hZppt C hAdv
    (Computational.ReplyCap.of_global (absorbAdversary C A Z) C
      (Machine.isReplyBounded_protocol_of_finite _ _ party back).routeCorrupt)).congr
    fun κ z => (eval_exec_listTypedROFunc X Val A C Z κ z).trans
      (eval_exec_localProgROProto X Val A C Z κ z).symm

/-- Closed untruncated ideal-world `IsPPT encBool` law for `indepTypedROFunc` over arbitrary `X`
(without `[Finite X]`, `#10521`). -/
theorem isPPT_ideal_exec_indepTypedRO_execCut (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hS : (progROExecCutTarget X Val party back control).Eligible control S) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR}
    (hZ : (progROExecCutTarget X Val party back control).Tests party control S C Z) :
    IsPPT encBool fun κ z => exec (indepTypedROFunc X Val).toProtocol S C Z κ z :=
  let ⟨hZppt, hAdv, _⟩ := hZ
  (isPPT_exec_of_reachable (computable_partyIndex_fin1 party)
    (listTypedROFunc_isPPT X Val party back hdyad) hS.1 hZppt C hAdv
    (Computational.ReplyCap.of_global (absorbAdversary C S Z) C
      (Machine.isReplyBounded_protocol_of_finite _ _ party back).routeCorrupt)).congr
    (eval_exec_listTypedROFunc X Val S C Z)

end ClosedExecPPT

/-! #### Sharpness of the dyadic-range and finite-domain hypotheses for `IsPPT` -/

private def progROPeekEnv {X Val : Type} [DecidableEq Val] (x₀ : X) (v₀ : Val) :
    Environment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit) := fun _ _ =>
  (fun r => decide (r = some v₀)) <$> ProbOracleComp.query
    (spec := execSpec 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)) (.inl ((0 : Fin 1), x₀))

private theorem progROPeekEnv_isPPT {X Val : Type} [Finite Val] [DecidableEq Val]
    (x₀ : X) (v₀ : Val) (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit) :
    (progROPeekEnv x₀ v₀).IsPPT party (WordPort.sum party back) := by
  let iE := WordInterface.exec party (WordPort.sum party back)
  refine (iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inl ((0 : Fin 1), x₀) : (Fin 1 × X) ⊕ RoutedNetQ 1 X Unit))
    (k := fun _ w => pure (decide (party.replyDecoder.decode w = some v₀)))
    (.const _) (.const _) (by realize_ppt)
    (iE.isOraclePPTOn_lowerWith_pure (lim := fun p : EnvParam × List Bool => p.1.replyBound)
      ((ComputableInPolyTime.of_finite fun r : Option Val => decide (r = some v₀)).comp
        (party.replyDecoder.computableInPolyTime.comp (.snd encEnvParam encBits))))).congr
    fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _) ?_
  rw [progROPeekEnv, map_eq_bind_pure_comp]
  congr 1
  funext r
  change pure (decide (party.replyDecoder.decode (party.reply r) = some v₀)) = _
  rw [party.replyDecoder.decode_enc]
  rfl

private theorem not_isPPT_of_eval_peek_uniform {X Val : Type} [Fintype Val] [Nonempty Val]
    [DecidableEq Val] (x₀ : X) (v₀ : Val) (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k)
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)
    {π : Protocol 1 X Val Unit Unit} (hπ : π.IsPPT party back)
    (heval : (exec π (dummyAdversary 1 _ _) ∅ (progROPeekEnv x₀ v₀) 0 []).eval =
      (PMF.uniformOfFintype Val).map fun v => decide (v = v₀)) : False := by
  have hp : IsPPT encBool fun κ z => exec π (dummyAdversary 1 _ _) ∅ (progROPeekEnv x₀ v₀) κ z :=
    isPPT_exec (computable_partyIndex_fin1 party) hπ
      (Machine.isReplyBounded_protocol_of_finite _ _ party back)
      (Adversary.isPPT_dummyAdversary 1 (WordPort.sum party back))
      (Machine.isReplyBounded_id (WordInterface.net (WordPort.sum party back)))
      (progROPeekEnv_isPPT x₀ v₀ party back) ∅
  obtain ⟨_, _, _, machine, _, _, hrun⟩ := hp.on.exists_halting_polyClock
  have htm := congrArg (fun d : PMF (List Bool) => d (encBool true)) (hrun (0, [])).1
  have hne : encBool true ≠ encBool false := fun h => Bool.noConfusion (encBool.injective h)
  have hmap : ((exec π (dummyAdversary 1 _ _) ∅ (progROPeekEnv x₀ v₀) 0 []).eval.map encBool)
      (encBool true) = (Fintype.card Val : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, heval,
      Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
    simp only [hne, ↓reduceIte, add_zero]
  exact machine.eval_runClosed_apply_ne_inv_of_not_two_pow _ _ (encBool true) hnd
    (htm.symm.trans hmap)

private theorem eval_exec_indepTypedRO_peek {X Val : Type} [DecidableEq X] [Fintype Val]
    [Nonempty Val] [DecidableEq Val] (x₀ : X) (v₀ : Val) :
    (exec (indepTypedROFunc X Val).toProtocol (dummyAdversary 1 _ _) ∅
        (progROPeekEnv x₀ v₀) 0 []).eval =
      (PMF.uniformOfFintype Val).map fun v => decide (v = v₀) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  uc_norm [corruptRouter, IdealFunctionality.toProtocol, indepTypedROFunc, progROPeekEnv,
    Finset.notMem_empty, ↓reduceIte, StateT.run, read_miss () x₀ empty rfl, ProbComp.eval_uniform,
    Option.some.injEq]

private theorem not_injective_state_listBool {X Val : Type} [Infinite X] [Nonempty Val]
    (enc : State (X := X) Unit (fun _ => Val) → List Bool) (hinj : Function.Injective enc) :
    False := by
  classical
  let emb : ℕ ↪ X := Infinite.natEmbedding X
  let toState : (ℕ → Bool) → State (X := X) Unit (fun _ => Val) := fun f =>
    ⟨fun _ x => if h : ∃ n, emb n = x then if f (Classical.choose h) then
      some (Classical.arbitrary Val) else none else none⟩
  have htoState : Function.Injective toState := fun f g hfg => funext fun n => by
    have hcell := congrFun (congrFun (congrArg State.cells hfg) ()) (emb n)
    have hch : ∀ h : ∃ m, emb m = emb n, Classical.choose h = n :=
      fun h => emb.injective (Classical.choose_spec h)
    simp only [toState, dite_eq_left (⟨n, rfl⟩ : ∃ m, emb m = emb n), hch] at hcell
    cases hf : f n <;> cases hg : g n <;>
      simp only [hf, hg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hcell ⊢
  have _ : Countable (ℕ → Bool) := Function.Injective.countable (hinj.comp htoState)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he fun n => !(e n n)
  have hkk := congrFun hk k
  cases h : e k k <;> simp only [h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    Bool.true_eq_false] at hkk

section SharpnessTheorems

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]
  (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)

/-- Dyadic sharpness for `indepTypedROFunc X Val` (holds without `[Finite X]`). -/
theorem not_indepTypedROFunc_isPPT_of_not_dyadic (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k) :
    ¬ (indepTypedROFunc X Val).IsPPT party back :=
  fun hF => by
    classical
    exact not_isPPT_of_eval_peek_uniform (party.queryDecoder.decode []).2
      (Classical.arbitrary Val) hnd party back hF.toProtocol (eval_exec_indepTypedRO_peek _ _)

/-- Dyadic sharpness for `localProgROProto X Val` (holds without `[Finite X]`). -/
theorem not_localProgROProto_isPPT_of_not_dyadic (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k) :
    ¬ (localProgROProto X Val).IsPPT party back :=
  fun hP => by
    classical
    exact not_isPPT_of_eval_peek_uniform (party.queryDecoder.decode []).2
      (Classical.arbitrary Val) hnd party back hP
      ((eval_exec_localProgROProto X Val _ _ _ _ _).trans (eval_exec_indepTypedRO_peek _ _))

/-- Dyadic sharpness for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
theorem not_localProgRODriftProto_isPPT_of_not_dyadic [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k) :
    ¬ (localProgRODriftProto X Val x₀ v₀ v₁).IsPPT party back := fun hP => by
  refine not_isPPT_of_eval_peek_uniform x₀ v₀ hnd party back hP ?_
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  uc_norm [corruptRouter, localProgRODriftProto, HybridFunctionality.close,
    HybridFunctionality.toMachine, Machine.comp, localProgROFront, localProgRODriftSetup,
    progROPeekEnv, Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.lift, Equiv.prodAssoc_apply,
    read_miss () x₀ empty rfl, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  by_cases hv : v = v₀ <;>
    simp only [hv, empty_cells, and_self, and_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      Function.comp_apply]
  · change PMF.pure (decide (some v₀ = some v₀)) = PMF.pure true
    simp only [decide_true]
  · change PMF.pure (decide (some v = some v₀)) = PMF.pure false
    simp only [Option.some.injEq, hv, decide_false]

/-- Finite-domain sharpness for `indepTypedROFunc X Val` (`[Infinite X]`). -/
theorem not_indepTypedROFunc_isPPT_of_infinite [Infinite X] :
    ¬ (indepTypedROFunc X Val).IsPPT party back :=
  fun ⟨cert⟩ => not_injective_state_listBool cert.stateCodec.enc cert.stateCodec.enc.injective

/-- Finite-domain sharpness for `localProgROProto X Val` (`[Infinite X]`). -/
theorem not_localProgROProto_isPPT_of_infinite [Infinite X] :
    ¬ (localProgROProto X Val).IsPPT party back :=
  fun ⟨cert⟩ => not_injective_state_listBool (fun s => (cert.codec 0 ∅).enc ((), s))
    ((cert.codec 0 ∅).enc.injective.comp fun _ _ h => (Prod.mk.inj h).2)

/-- Finite-domain sharpness for `localProgRODriftProto X Val x₀ v₀ v₁` (`[Infinite X]`). -/
theorem not_localProgRODriftProto_isPPT_of_infinite [Infinite X] [DecidableEq Val]
    (x₀ : X) (v₀ v₁ : Val) : ¬ (localProgRODriftProto X Val x₀ v₀ v₁).IsPPT party back :=
  fun ⟨cert⟩ => not_injective_state_listBool (fun s => (cert.codec 0 ∅).enc ((), s))
    ((cert.codec 0 ∅).enc.injective.comp fun _ _ h => (Prod.mk.inj h).2)

end SharpnessTheorems

end StrictPPTAndSharpness

/-! ### 5. Authenticated Global-Setup Word Interface and Strict-PPT Certificates -/

section GlobalSetupPPT

/-- Equivalence flattening authenticated `ProgrammableRO` callers `Caller (Position Sid n)` to
`Bool ⊕ Sid × Option (Fin n)` (`false` for `.environment`, `true` for `.adversary`). -/
@[expose] def progROCallerEquiv (Sid : Type) (n : ℕ) :
    Caller (Position Sid n) ≃ Bool ⊕ Sid × Option (Fin n) :=
  ⟨fun
    | .environment => .inl false
    | .adversary => .inl true
    | .component p => .inr (p.sid, p.party),
   fun
    | .inl false => .environment
    | .inl true => .adversary
    | .inr (sid, party) => .component ⟨sid, party⟩,
   fun c => by rcases c with _ | _ | ⟨_, _⟩ <;> rfl,
   fun x => by rcases x with (_ | _) | ⟨_, _⟩ <;> rfl⟩

/-- Word encoding of authenticated `ProgrammableRO` callers `Caller (Position Sid n)`.

Bit layout (via `progROCallerEquiv`, `encSum`, `encBool`, `encProd`, and `encFinite`):
* `.environment` encodes as `[false, false]`;
* `.adversary` encodes as `[false, true]`;
* `.component ⟨sid, party⟩` encodes as
  `true :: (delimit (encSid sid) ++ encFinite (Option (Fin n)) party)`: leading tag bit `true`,
  then `encSid sid` framed by `delimit` (each bit `b` written as `[true, b]`, terminated by
  `false`, length `2 * (encSid sid).length + 1`), then the unary `true`-run rank of `party` in a
  fixed `Option (Fin n)` enumeration (length `< n + 1`). -/
noncomputable abbrev encProgROCaller (n : ℕ) {Sid : Type} (encSid : Sid ↪ List Bool) :
    Caller (Position Sid n) ↪ List Bool :=
  (progROCallerEquiv Sid n).toEmbedding.trans
    (encSum encBool (encProd encSid (encFinite (Option (Fin n)))))

/-- Total polynomial-time decoder for `encProgROCaller n encSid`. -/
@[expose] noncomputable def progROCallerDecoder (n : ℕ) {Sid : Type} {encSid : Sid ↪ List Bool}
    (decSid : Decoder encSid) : Decoder (encProgROCaller n encSid) :=
  Decoder.mapEquiv
    (Decoder.sum Decoder.bool (Decoder.pair decSid (Decoder.finite (Option (Fin n)))))
    (progROCallerEquiv Sid n)

/-- Two-channel `WordInterface` for
`Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))`: channel `false` carries `.read sid x`
(reply `Val`) and channel `true` carries `.program w` batch writes (reply `Bool`). -/
@[expose] noncomputable def progROGlobalInterface (n : ℕ) {Sid X Val : Type}
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal) :
    WordInterface (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) :=
  let writesEquiv : Writes (fun _ : X => Val) ≃ List (X × Val) :=
    ⟨fun w => w.map fun e => (e.1, e.2), fun l => l.map fun p => ⟨p.1, p.2⟩,
     fun w => by induction w with | nil => rfl | cons e _ ih => exact congrArg (List.cons e) ih,
     fun l => by induction l with | nil => rfl | cons p _ ih => exact congrArg (List.cons p) ih⟩
  let encRead := encProd (encProgROCaller n encSid) (encProd encSid encX)
  let encProg := encProd (encProgROCaller n encSid)
    (writesEquiv.toEmbedding.trans (encMemoCache encX encVal))
  let dRead : Decoder encRead := (progROCallerDecoder n decSid).pair (decSid.pair decX)
  let dProg : Decoder encProg :=
    (progROCallerDecoder n decSid).pair ((decX.pair decVal).list.mapEquiv writesEquiv)
  { Channel := Bool
    channel := fun | (_, .read _ _) => false | (_, .program _) => true
    request := fun | (c, .read sid x) => encRead (c, (sid, x)) | (c, .program w) => encProg (c, w)
    decodeQuery := fun
      | false, w => let ⟨c, sid, x⟩ := dRead.decode w; (c, .read sid x)
      | true, w => let ⟨c, ws⟩ := dProg.decode w; (c, .program ws)
    decodeQuery_request
      | (_, .read _ _) => by simp only [dRead.decode_enc]
      | (_, .program _) => by simp only [dProg.decode_enc]
    reply := fun | (_, .read _ _) => encVal | (_, .program _) => encBool
    decodeReply := fun | (_, .read _ _) => decVal.decode | (_, .program _) => Decoder.bool.decode
    decodeReply_reply
      | (_, .read _ _), v => decVal.decode_enc v
      | (_, .program _), b => Decoder.bool.decode_enc b
    replyNormalize := fun
      | false, w => encVal (decVal.decode w)
      | true, w => encBool (Decoder.bool.decode w)
    reply_decodeReply | (_, .read _ _), _ => rfl | (_, .program _), _ => rfl
    computable_replyNormalize := by
      exact (ComputableInPolyTime.finite_cases (tag := Prod.fst)
        (branch := fun b (p : Bool × List Bool) =>
          cond b (encBool (Decoder.bool.decode p.2)) (encVal (decVal.decode p.2)))
        (.fst _ _) fun
          | false => decVal.computableInPolyTime.encoding_comp.comp (.snd _ _)
          | true => Decoder.bool.computableInPolyTime.encoding_comp.comp (.snd _ _)).of_enc_eq
        fun ⟨b, _⟩ => by cases b <;> rfl
    requestNormalize := fun
      | false, w => encRead (dRead.decode w)
      | true, w => encProg (dProg.decode w)
    request_decodeQuery | false, _ => ⟨rfl, rfl⟩ | true, _ => ⟨rfl, rfl⟩
    computable_requestNormalize := by
      exact (ComputableInPolyTime.finite_cases (tag := Prod.fst)
        (branch := fun b (p : Bool × List Bool) =>
          cond b (encProg (dProg.decode p.2)) (encRead (dRead.decode p.2)))
        (.fst _ _) fun
          | false => dRead.computableInPolyTime.encoding_comp.comp (.snd _ _)
          | true => dProg.computableInPolyTime.encoding_comp.comp (.snd _ _)).of_enc_eq
        fun ⟨b, _⟩ => by cases b <;> rfl }

section GlobalInterfaceSimp

variable (n : ℕ) {Sid X Val : Type}
  {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
  (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal)

/-- `progROGlobalInterface` uses `Bool` as its channel type. -/
@[simp] theorem progROGlobalInterface_Channel :
    (progROGlobalInterface n decSid decX decVal).Channel = Bool := rfl

/-- `.read` queries on `progROGlobalInterface` use channel `false`. -/
@[simp] theorem progROGlobalInterface_channel_read
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) :
    (progROGlobalInterface n decSid decX decVal).channel (c, .read sid x) = false := rfl

/-- `.program` queries on `progROGlobalInterface` use channel `true`. -/
@[simp] theorem progROGlobalInterface_channel_program
    (c : Caller (Position Sid n)) (w : Writes (fun _ : X => Val)) :
    (progROGlobalInterface n decSid decX decVal).channel (c, .program w) = true := rfl

/-- Request encoding of a `.read` query on `progROGlobalInterface`. -/
@[simp] theorem progROGlobalInterface_request_read
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) :
    (progROGlobalInterface n decSid decX decVal).request (c, .read sid x) =
      encProd (encProgROCaller n encSid) (encProd encSid encX) (c, (sid, x)) := rfl

/-- Request encoding of a `.program` query on `progROGlobalInterface`. -/
@[simp] theorem progROGlobalInterface_request_program
    (c : Caller (Position Sid n)) (w : Writes (fun _ : X => Val)) :
    (progROGlobalInterface n decSid decX decVal).request (c, .program w) =
      encProd (encProgROCaller n encSid) (encMemoCache encX encVal)
        (c, w.map fun e => (e.1, e.2)) := rfl

/-- Reply encoding of a `.read` query on `progROGlobalInterface`. -/
@[simp] theorem progROGlobalInterface_reply_read
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) :
    (progROGlobalInterface n decSid decX decVal).reply (c, .read sid x) = encVal := rfl

/-- Reply encoding of a `.program` query on `progROGlobalInterface`. -/
@[simp] theorem progROGlobalInterface_reply_program
    (c : Caller (Position Sid n)) (w : Writes (fun _ : X => Val)) :
    (progROGlobalInterface n decSid decX decVal).reply (c, .program w) = encBool := rfl

/-- Reply decoder of a `.read` query on `progROGlobalInterface`. -/
@[simp] theorem progROGlobalInterface_decodeReply_read
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) :
    (progROGlobalInterface n decSid decX decVal).decodeReply (c, .read sid x) =
      decVal.decode := rfl

/-- Reply decoder of a `.program` query on `progROGlobalInterface`. -/
@[simp] theorem progROGlobalInterface_decodeReply_program
    (c : Caller (Position Sid n)) (w : Writes (fun _ : X => Val)) :
    (progROGlobalInterface n decSid decX decVal).decodeReply (c, .program w) =
      Decoder.bool.decode := rfl

end GlobalInterfaceSimp

private theorem progROGlobal_isReplyBounded (n : ℕ) {Sid X Val : Type} [Finite Val]
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal)
    (G : GlobalSetup (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => G κ)
      WordInterface.empty (progROGlobalInterface n decSid decX decVal) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun v : Val => (encVal v).length).bddAbove
  refine ⟨fun _ => max B 1, PolyBounded.const _, fun _ q _ x _ => ?_⟩
  rcases q with ⟨_, ⟨_, _⟩ | _⟩
  · exact (hB ⟨x.1, rfl⟩).trans (le_max_left _ _)
  · exact (show (encBool x.1).length ≤ 1 by cases x.1 <;> decide).trans (le_max_right _ _)

/-- Global reply bound for `ProgrammableRO.resource n Sid (fun _ => Val)` (dyadic-free). -/
theorem progROResource_isReplyBounded (n : ℕ) {Sid X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val]
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => resource n Sid (fun _ => Val) κ)
      WordInterface.empty (progROGlobalInterface n decSid decX decVal) :=
  progROGlobal_isReplyBounded n decSid decX decVal (resource n Sid (fun _ => Val))

private theorem finite_progROCaller (n : ℕ) (Sid : Type) [Finite Sid] :
    Finite (Caller (Position Sid n)) :=
  Finite.of_equiv _ (progROCallerEquiv Sid n).symm

/-- Polynomial-time evaluation of `ProgrammableRO.patch` on arbitrary-length write lists
`List (X × Val)` over a fixed finite domain `X` (`#5285`). -/
theorem computable_progRO_patch {X Val : Type} [Finite X] [DecidableEq X] [Finite Val]
    {encX : X ↪ List Bool} {encVal : Val ↪ List Bool} :
    ComputableInPolyTime
      (fun p : List (X × Val) × (X → Option Val) =>
        patch (X := X) (V := fun _ => Val) (p.1.map fun q => ⟨q.1, q.2⟩) p.2)
      (encProd (encMemoCache encX encVal) (encFinite (X → Option Val)))
      (encFinite (X → Option Val)) := by
  let _ := Fintype.ofFinite X
  have hrec : ∀ xs : List X, ComputableInPolyTime
      (fun w : List (X × Val) => fun x : X => if x ∈ xs then w.lookup x else none)
      (encList (encProd encX encVal)) (encFinite (X → Option Val)) := fun xs => by
    induction xs with
    | nil =>
      exact (ComputableInPolyTime.const (fun _ : X => (none : Option Val))).of_enc_eq fun _ =>
        congrArg _ (funext fun _ => by simp only [List.not_mem_nil, ↓reduceIte])
    | cons x₀ rest ih =>
      refine ((ComputableInPolyTime.of_finite
          (encIn := encProd (encSilentOption encVal) (encFinite (X → Option Val)))
          fun p => Function.update p.2 x₀ p.1).comp
        ((ComputableInPolyTime.listLookup_with (encK := encX) (encV := encVal) .id'
          (.const x₀)).prod ih)).of_enc_eq fun _ => congrArg _ (funext fun x => by
            by_cases hx : x = x₀
            · subst hx
              simp only [Function.comp_apply, Function.update_self, List.mem_cons, true_or,
                ↓reduceIte]
            · simp only [Function.comp_apply, Function.update_of_ne hx, List.mem_cons, hx,
                false_or])
  have htbl : ComputableInPolyTime (fun w : List (X × Val) => fun x : X => w.lookup x)
      (encList (encProd encX encVal)) (encFinite (X → Option Val)) :=
    (hrec Finset.univ.toList).of_enc_eq fun _ =>
      congrArg _ (funext fun _ => by simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte])
  refine ((ComputableInPolyTime.of_finite
      (encIn := encProd (encFinite (X → Option Val)) (encFinite (X → Option Val)))
      (fun p : (X → Option Val) × (X → Option Val) => fun x => (p.1 x).or (p.2 x))).comp
    ((htbl.comp (.fst _ _)).prod (.snd _ _))).of_enc_eq fun ⟨w, c⟩ =>
    congrArg _ (funext fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [patch_apply]
  induction w with
  | nil => rfl
  | cons q ws ih =>
    rcases q with ⟨y, v⟩
    by_cases h : x = y
    · subst h
      simp only [List.map_cons, List.lookup_cons_self, List.dlookup_cons_eq]
    · simp only [List.map_cons, List.lookup, beq_false_of_ne h]
      rw [List.dlookup_cons_ne (β := fun _ : X => Val) _ ⟨y, v⟩ h, ih]

/-- Polynomial-time evaluation of authenticated batch writes `ProgrammableRO.program` on
arbitrary-length `List (X × Val)` batches for fixed finite `Sid, X, Val` (`#5285`). -/
theorem computable_progRO_program (n : ℕ) {Sid X Val : Type}
    [Finite Sid] [DecidableEq Sid] [Finite X] [DecidableEq X] [Finite Val]
    {encC : Caller (Position Sid n) ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool} :
    ComputableInPolyTime
      (fun ⟨c, ls, s⟩ => program c (ls.map fun q => ⟨q.1, q.2⟩) s)
      (encProd encC
        (encProd (encMemoCache encX encVal) (encFinite (State (X := X) Sid (fun _ => Val)))))
      (encProd encBool (encFinite (State (X := X) Sid (fun _ => Val)))) := by
  let _ := finite_progROCaller n Sid
  let applyTab : Caller (Position Sid n) × (X → Option Val) × State (X := X) Sid (fun _ => Val) →
      Bool × State (X := X) Sid (fun _ => Val) := fun
    | ⟨.component ⟨i, none⟩, tab, s⟩ =>
      (true, ⟨Function.update s.cells i fun x => (tab x).or (s.cells i x)⟩)
    | ⟨_, _, s⟩ => (false, s)
  refine ((ComputableInPolyTime.of_finite
    (encIn := encProd encC (encProd (encFinite (X → Option Val))
      (encFinite (State (X := X) Sid (fun _ => Val))))) applyTab).comp
    ((ComputableInPolyTime.fst _ _).prod
      ((((computable_progRO_patch (encX := encX) (encVal := encVal)).comp
          (.prod .id' (.const fun _ => none))).comp
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (.snd _ _))))).of_enc_eq fun ⟨c, ls, s⟩ =>
    congrArg _ ?_
  rcases c with _ | _ | ⟨i, _ | _⟩ <;> try rfl
  simp only [Function.comp_apply, applyTab, program_component_none, commit, Prod.mk.injEq, true_and,
    State.mk.injEq]
  congr 1
  funext x
  simp only [patch_apply, Option.or_none]

/-- Fixed-instance (`#5285`) uniform strict-PPT certificate (`GlobalSetup.IsPPT`) for
`ProgrammableRO.resource n Sid (fun _ => Val)` over `progROGlobalInterface` (handling
arbitrary-length `.program` batches in polynomial time). -/
theorem progROResource_isPPT_of_fixedFinite (n : ℕ) {Sid X Val : Type}
    [Finite Sid] [DecidableEq Sid] [Finite X] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal) :
    (resource n Sid (fun _ => Val)).IsPPT (progROGlobalInterface n decSid decX decVal) := by
  let _ : Nonempty (State (X := X) Sid (fun _ => Val)) := ⟨empty⟩
  let _ := finite_progROCaller n Sid
  let decS := Decoder.finite (State (X := X) Sid (fun _ => Val))
  let codec := WordCodec.ofDecoder decS
  let encCall := encHandlerCall (encPPTParam 0) (encFinite Bool) encBits
  let dRead := (progROCallerDecoder n decSid).pair (decSid.pair decX)
  let dPairs := (progROCallerDecoder n decSid).pair (decX.pair decVal).list
  let getCh : ComputableInPolyTime (fun ⟨_, ⟨ch, _⟩, _⟩ => ch) encCall (encFinite Bool) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  let getW : ComputableInPolyTime (fun ⟨_, ⟨_, w⟩, _⟩ => w) encCall encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  let getS : ComputableInPolyTime (fun ⟨_, _, sw⟩ => sw) encCall encBits :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  refine ⟨{
    codec := fun _ _ => codec
    init := (ComputableInPolyTime.const (codec.enc empty)).isPPTOn.congr fun _ => rfl
    handle := by
      change IsOraclePPTOn encCall (encProd encBits encBits) _
      refine (IsOraclePPTOn.finite_cases (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch)
          (branch := fun b ⟨p, ⟨_, w⟩, sw⟩ => wordHandle (n := 0)
            (fun κ _ => resource n Sid (fun _ => Val) κ) WordInterface.empty
            (progROGlobalInterface n decSid decX decVal) (fun _ _ => codec) p (b, w) sw)
          getCh fun b => ?_).congr fun ⟨_, ⟨ch, _⟩, _⟩ _ _ _ => by cases ch <;> rfl
      cases b
      · refine (IsPPTOn.finite_cases
          (tag := fun ⟨_, ⟨_, w⟩, sw⟩ => (dRead.decode w, decS.decode sw))
          (tagEncoding := encProd (encProd (encProgROCaller n encSid) (encProd encSid encX))
            (encFinite (State (X := X) Sid (fun _ => Val))))
          (branch := fun ⟨⟨_, sid, x₀⟩, s⟩ _ => (fun r => (encVal r.1, codec.enc r.2)) <$>
            read (X := X) (V := fun _ => Val) sid x₀ s)
          ((dRead.computableInPolyTime.comp getW).prod (decS.computableInPolyTime.comp getS))
          fun ⟨⟨_, sid, x₀⟩, s⟩ => isPPTOn_fixedDyadic encCall (encProd encBits encBits) _
            ((OracleComp.queriesSatisfy_map_iff _ _).mpr
              (queriesSatisfy_read_dyadic hdyad sid x₀ s))).isOraclePPTOn.congr
          fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _)
            ((ProbOracleComp.sample_map (Prod.map encVal codec.enc) _).trans
              (congrArg (Prod.map encVal codec.enc <$> ·)
                (ProbOracleComp.lowerWith_sample WordInterface.empty p.replyBound _).symm))
      · refine ((((ComputableInPolyTime.fst _ _).encoding_comp).prod
          ((ComputableInPolyTime.snd _ _).encoding_comp)).comp
            ((computable_progRO_program n (encC := encProgROCaller n encSid) (encX := encX)
              (encVal := encVal)).comp
              (((ComputableInPolyTime.fst _ _).comp (dPairs.computableInPolyTime.comp getW)).prod
                (((ComputableInPolyTime.snd _ _).comp (dPairs.computableInPolyTime.comp getW)).prod
                  (decS.computableInPolyTime.comp getS))))).isPPTOn.isOraclePPTOn.congr
          fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _)
            ((ProbOracleComp.sample_pure _).trans ((map_pure _ _).symm.trans
              (congrArg (Prod.map encBool codec.enc <$> ·)
                (ProbOracleComp.lowerWith_pure WordInterface.empty p.replyBound _).symm)))
    normalize := WordCodec.computable_normalize_ofDecoder decS
    growth := fun _ _ => Nat.card (State (X := X) Sid (fun _ => Val))
    growth_poly := PolyBounded.const _
    preserve := fun _ _ _ res hr => by
      obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (@length_encFinite_lt (State (X := X) Sid (fun _ => Val)) _ v.2).le.trans
        (Nat.le_add_left _ _) }⟩

private def listProgROStep (n : ℕ) {Sid X Val : Type}
    (c : Caller (Position Sid n)) (w : Writes (fun _ : X => Val)) :
    Bool × List ((Sid × X) × Val) :=
  match c with
  | .component ⟨sid, none⟩ => (true, w.map fun e => ((sid, e.1), e.2))
  | _ => (false, [])

private noncomputable def listProgROResource (n : ℕ) (Sid X Val : Type)
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val] :
    GlobalSetup (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) := fun _ => {
  State := List ((Sid × X) × Val)
  init := pure []
  handle
    | (_, .read sid x) => fun s =>
      ProbOracleComp.sample (memoize (fun _ => ProbComp.uniform Val) (sid, x) s)
    | (c, .program w) => fun s =>
      let r := listProgROStep n c w
      pure (r.1, r.2 ++ s) }

private theorem computable_listProgROStep (n : ℕ) {Sid X Val : Type}
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool} :
    ComputableInPolyTime (fun p : Caller (Position Sid n) × List (X × Val) =>
        listProgROStep n p.1 (p.2.map fun q => ⟨q.1, q.2⟩))
      (encProd (encProgROCaller n encSid) (encMemoCache encX encVal))
      (encProd encBool (encMemoCache (encProd encSid encX) encVal)) := by
  let In := Caller (Position Sid n) × List (X × Val)
  let encOut := encProd encBool (encMemoCache (encProd encSid encX) encVal)
  have hc : ComputableInPolyTime (fun p : In => progROCallerEquiv Sid n p.1)
      (encProd (encProgROCaller n encSid) (encMemoCache encX encVal))
      (encSum encBool (encProd encSid (encFinite (Option (Fin n))))) :=
    (ComputableInPolyTime.fst _ _).of_enc_eq fun _ => rfl
  let br (o : Option (Fin n)) : In × Sid × Option (Fin n) → Bool × List ((Sid × X) × Val) :=
    fun ⟨⟨_, ls⟩, sid, _⟩ => match o with
      | none => (true, ls.map fun q => ((sid, q.1), q.2))
      | some _ => (false, [])
  refine (ComputableInPolyTime.sumElimWithInput (ed := encOut) hc (left := fun _ _ => (false, []))
    (right := fun p sp => br sp.2 (p, sp)) (.const (false, [])) ?_).of_enc_eq fun ⟨c, ls⟩ => by
      rcases c with _ | _ | ⟨_, _ | _⟩ <;>
        simp only [encOut, listProgROStep, progROCallerEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
          Sum.elim_inr, br, List.map_map, Function.comp_def]
  have hreassoc : ComputableInPolyTime (fun p : Sid × X × Val => ((p.1, p.2.1), p.2.2))
      (encProd encSid (encProd encX encVal)) (encProd (encProd encSid encX) encVal) := by polytime
  exact ComputableInPolyTime.finite_cases (tag := fun ⟨_, _, o⟩ => o)
    (tagEncoding := encFinite (Option (Fin n))) (branch := br)
    (ComputableInPolyTime.snd _ _).snd' fun
      | none => (ComputableInPolyTime.const true).prod (ComputableInPolyTime.mapWith hreassoc
          (ComputableInPolyTime.snd _ _).fst' (ComputableInPolyTime.fst _ _).snd')
      | some _ => .const (false, [])

private theorem listProgROResource_isPPT (n : ℕ) {Sid X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal) :
    (listProgROResource n Sid X Val).IsPPT (progROGlobalInterface n decSid decX decVal) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun v : Val => (encVal v).length).bddAbove
  let encK := encProd encSid encX
  let decC : Decoder (encMemoCache encK encVal) := ((decSid.pair decX).pair decVal).list
  let codec := WordCodec.ofDecoder decC
  let encCall := encHandlerCall (encPPTParam 0) (encFinite Bool) encBits
  let dRead := (progROCallerDecoder n decSid).pair (decSid.pair decX)
  let dPairs := (progROCallerDecoder n decSid).pair (decX.pair decVal).list
  let stepW w := listProgROStep n (dPairs.decode w).1 ((dPairs.decode w).2.map fun q => ⟨q.1, q.2⟩)
  have hkey := dRead.computableInPolyTime.snd'
  have hstep : ComputableInPolyTime stepW encBits (encProd encBool (encMemoCache encK encVal)) :=
    (computable_listProgROStep n).comp dPairs.computableInPolyTime
  have getW : ComputableInPolyTime (fun ⟨_, ⟨_, w⟩, _⟩ => w) encCall encBits := by
    realize_ppt [encCall, encHandlerCall]
  have getS : ComputableInPolyTime (fun ⟨_, _, sw⟩ => decC.decode sw) encCall _ :=
    decC.computableInPolyTime.comp (ComputableInPolyTime.snd _ _).snd'
  have hread := ((IsPPTOn.memoize (compute := fun _ _ => ProbComp.uniform Val)
    (isPPTOn_uniform_dyadic encCall encVal hdyad) (hkey.comp getW) getS).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).isOraclePPTOn (Operation := Empty)
  have hprog := (((hstep.fst'.comp getW).encoding_comp).prod
    (((ComputableInPolyTime.listAppend (encProd encK encVal)).comp
      ((hstep.snd'.comp getW).prod getS)).encoding_comp)).isPPTOn.isOraclePPTOn (Operation := Empty)
  have hsnd := ComputableInPolyTime.snd (encPPTParam 0) encBits
  refine ⟨{
    codec := fun _ _ => codec
    init := (ComputableInPolyTime.const (codec.enc [])).isPPTOn.congr fun _ => rfl
    handle := (IsOraclePPTOn.finite_cases (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch)
      (branch := fun b ⟨p, ⟨_, w⟩, sw⟩ => wordHandle (n := 0)
        (fun κ _ => listProgROResource n Sid X Val κ) WordInterface.empty
        (progROGlobalInterface n decSid decX decVal) (fun _ _ => codec) p (b, w) sw)
      (ComputableInPolyTime.snd _ _).fst'.fst' fun
      | false => hread.congr fun ⟨p, _, _⟩ _ _ _ => congrArg (ProbOracleComp.runWith _ · _) <|
          (ProbOracleComp.sample_map (Prod.map encVal codec.enc) _).trans <|
            congrArg (Prod.map encVal codec.enc <$> ·)
              (ProbOracleComp.lowerWith_sample WordInterface.empty p.replyBound _).symm
      | true => hprog.congr fun _ _ _ _ => congrArg (ProbOracleComp.runWith _ · _) rfl).congr
      fun ⟨_, ⟨ch, _⟩, _⟩ _ _ _ => by cases ch <;> rfl
    normalize := WordCodec.computable_normalize_ofDecoder decC
    growth := fun _ w => 4 * (encK (dRead.decode w).2).length + (2 * B + 3) +
      (codec.enc (stepW w).2).length
    growth_poly := (((PolyBounded.const 4).mul (hkey.comp hsnd).polyBounded_length).add
      (.const _)).add (hstep.snd'.comp hsnd).polyBounded_length
    preserve := fun _ (req : Bool × List Bool) (s : List ((Sid × X) × Val)) _ hr => by
      rcases req with ⟨_ | _, w⟩ <;> obtain ⟨r, h, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      · change Val × List ((Sid × X) × Val) at r
        have hcl : r ∈ (Machine.closeEval (ProbOracleComp.sample (memoize
            (fun _ => ProbComp.uniform Val) (dRead.decode w).2
            (codec.decode (codec.enc s))))).support := mem_closeEval_of_mem_lowerWith_empty h
        rw [codec.decode_enc, Machine.closeEval_sample, ProbComp.eval_memoize] at hcl
        exact (memoize_cache_growth_le encK encVal (fun _ => (ProbComp.uniform Val).eval)
          (dRead.decode w).2 s B (fun v _ => hB ⟨v, rfl⟩) r hcl).trans
          ((by omega : ∀ a b c d e : ℕ, a + b + c + d ≤ a + (b + (c + d) + e)) _ _ _ _ _)
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
        have happ := (congrArg List.length (Cslib.Encoding.encList_append (encProd encK encVal)
          (stepW w).2 s)).trans (List.length_append ..)
        exact (congrArg (fun t => (codec.enc ((stepW w).2 ++ t)).length)
          (codec.decode_enc s)).le.trans (happ.le.trans
            ((Nat.add_comm _ _).le.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _))) }⟩

private theorem eval_globalExec_listProgROResource {n : ℕ} {Sid X Val AdvQ AdvR : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (π : GlobalProtocol n X Val Unit Unit
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))))
    (A : GlobalExecAdversary n X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n X Val AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))) (κ : ℕ) (z : List Bool) :
    (GlobalExec (listProgROResource n Sid X Val) π A C Z κ z).eval =
      (GlobalExec (resource n Sid (fun _ => Val)) π A C Z κ z).eval := by
  let rep : List ((Sid × X) × Val) → State (X := X) Sid (fun _ => Val) :=
    fun s => ⟨fun sid x => s.lookup (sid, x)⟩
  have hrep : ∀ (i : Sid) (w : Writes (fun _ : X => Val)) (s : List ((Sid × X) × Val)),
      rep (w.map (fun e => ((i, e.1), e.2)) ++ s) = commit i w (rep s) := fun i w s => by
    refine congrArg State.mk (funext fun sid => funext fun x => ?_)
    induction w with
    | nil =>
      by_cases hs : sid = i
      · subst hs
        simp only [List.map_nil, List.nil_append, Function.update_self, patch_apply,
          List.dlookup_nil, Option.none_or, rep]
      · simp only [List.map_nil, List.nil_append, Function.update_of_ne hs, rep]
    | cons e ws ih =>
      rcases e with ⟨y, v⟩
      by_cases h : sid = i ∧ x = y
      · rcases h with ⟨rfl, rfl⟩
        simp only [List.map_cons, List.cons_append, List.lookup_cons_self, Function.update_self,
          patch_apply, List.dlookup_cons_eq, Option.some_or]
      · have hne : (sid, x) ≠ (i, y) := fun heq => h (Prod.mk.inj heq)
        simp only [List.map_cons, List.cons_append, List.lookup, beq_false_of_ne hne, ih]
        by_cases hs : sid = i
        · subst hs
          have hx : x ≠ y := fun hx => h ⟨rfl, hx⟩
          simp only [Function.update_self, patch_apply,
            List.dlookup_cons_ne (β := fun _ : X => Val) ws ⟨y, v⟩ hx]
        · simp only [Function.update_of_ne hs]
  simp only [GlobalExec, gExecMachine, Machine.run_comp]
  refine SSP.eval_run_eq_of_represent (listProgROResource n Sid X Val κ)
    (resource n Sid (fun _ => Val) κ) rep (PMF.pure_map rep []) (fun q s => ?_) _
  change List ((Sid × X) × Val) at s
  rcases q with ⟨c, ⟨sid, x⟩ | w⟩
  · change (Machine.closeProgram (ProbOracleComp.sample
        (memoize (fun _ => ProbComp.uniform Val) (sid, x) s))).eval.map
        (fun r => (r.1, rep r.2)) =
      (Machine.closeProgram (ProbOracleComp.sample (read sid x (rep s)))).eval
    rw [Machine.closeProgram_sample, Machine.closeProgram_sample]
    cases h : s.lookup (sid, x) with
    | some v =>
      rw [memoize_of_some _ _ _ v h, read_hit sid x (rep s) v h, ProbComp.eval_pure, PMF.pure_map,
        ProbComp.eval_pure]
    | none =>
      rw [memoize_of_none _ _ _ h, read_miss sid x (rep s) h, bind_pure_comp, ProbComp.eval_map,
        ProbComp.eval_map, PMF.map_comp]
      exact congrArg (fun f => PMF.map f _) (funext fun v => Prod.ext rfl (hrep sid [⟨x, v⟩] s))
  · rcases c with _ | _ | ⟨i, _ | _⟩
    · exact PMF.pure_map _ _
    · exact PMF.pure_map _ _
    · exact (PMF.pure_map (fun r : Bool × List ((Sid × X) × Val) => (r.1, rep r.2))
        (true, w.map (fun e => ((i, e.1), e.2)) ++ s)).trans
        (congrArg (fun t => PMF.pure (true, t)) (hrep i w s))
    · exact PMF.pure_map _ _

section GlobalProtocols

variable {n : ℕ} {Sid X Val : Type}
variable {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
variable (t : Sid) (D : Set (Position Sid n))
variable (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal)
variable (party : WordPort (Fin n × X) (Option Val)) (back : WordPort Unit Unit)

private theorem progRO_globalProto_isPPT [Finite X] [Finite Val]
    (π : GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))))
    (hconst : ∀ κ C, π κ C = π 0 ∅)
    (hfin : ∀ C, Finite (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π 0 C).State)
    (hinit : ∀ C, OracleComp.QueriesSatisfy IsDyadicDraw
      (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) π 0 C).init)
    (hstep : ∀ C q s, AreDyadicDraws
      (((bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) π 0 C).handle q).run s)) :
    (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π).IsPPT party back (progROGlobalInterface n decSid decX decVal) := by
  let _ : ∀ q : Caller (Position Sid n) × Request Sid (fun _ : X => Val),
      Finite (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)) q) := fun
    | (_, .read _ _) => inferInstanceAs (Finite Val)
    | (_, .program _) => inferInstanceAs (Finite Bool)
  have hEq : bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π = fun _ C => bindTarget (inside D) π 0 C :=
    funext fun κ => funext fun C => congrArg
      (fun m : Machine (Inside D (Reply Sid (fun _ : X => Val))) _ =>
        ({ State := m.State, init := m.init
           handle := fun q s => ProbOracleComp.simulate
             (fun x => ProbOracleComp.query (inside D x)) ((m.handle q).run s) } :
          Machine (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) _))
      ((hconst κ C).trans (hconst 0 C).symm)
  rw [hEq]
  obtain ⟨cert, _, _⟩ := PPTCertificate.exists_of_fixedFinite (n := n)
    (fun C => bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π 0 C) (progROGlobalInterface n decSid decX decVal)
    (WordInterface.protocol party back) hinit hstep
  exact ⟨cert⟩

/-- Global reply bound for `bindTarget (inside D) (progROReaderProto X Val t D ht_party)`. -/
theorem progROReaderProto_isReplyBounded [Finite Val]
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    Machine.IsReplyBounded
      (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) (progROReaderProto X Val t D ht_party))
      (progROGlobalInterface n decSid decX decVal) (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Global reply bound for `bindTarget (inside D) (progROReinstallProto ...)`. -/
theorem progROReinstallProto_isReplyBounded [Finite Val]
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    Machine.IsReplyBounded
      (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party))
      (progROGlobalInterface n decSid decX decVal) (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Fixed-instance (`#5285`) uniform strict-PPT certificate for `progROReaderProto`. -/
theorem progROReaderProto_isPPT_of_fixedFinite [Finite X] [Finite Val]
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) (progROReaderProto X Val t D ht_party)).IsPPT
      party back (progROGlobalInterface n decSid decX decVal) :=
  progRO_globalProto_isPPT D decSid decX decVal party back (progROReaderProto X Val t D ht_party)
    (fun _ _ => rfl) (fun _ => inferInstanceAs (Finite Unit)) (fun _ => .pure _) fun _ q _ => by
      rcases q with ⟨_, _⟩ | ⟨⟩
      · simp only [bindTarget, progROReaderProto, StateT.run]
        exact OracleComp.QueriesSatisfy.bind (.query trivial) fun _ => .pure _
      · exact .pure _

/-- Fixed-instance (`#5285`) uniform strict-PPT certificate for `progROReinstallProto`. -/
theorem progROReinstallProto_isPPT_of_fixedFinite [Finite X] [Finite Val]
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)).IsPPT
      party back (progROGlobalInterface n decSid decX decVal) :=
  progRO_globalProto_isPPT D decSid decX decVal party back
    (progROReinstallProto X Val t D ht_ctrl ht_party) (fun _ _ => rfl)
    (fun _ => inferInstanceAs (Finite Unit)) (fun _ => .pure _) fun _ q _ => by
      rcases q with ⟨_, _⟩ | ⟨⟩
      · simp only [bindTarget, progROReinstallProto, StateT.run]
        exact OracleComp.QueriesSatisfy.bind (.query trivial) fun _ =>
          OracleComp.QueriesSatisfy.bind (.query trivial) fun _ => .pure _
      · exact .pure _

section GlobalExecPPT

variable {AdvQ AdvR : Type} [DecidableEq Sid] [Finite X] [DecidableEq X]
  [Fintype Val] [Nonempty Val] (adv : WordPort AdvQ AdvR)
  {A : GlobalExecAdversary n X Val Unit Unit AdvQ AdvR
    (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))}
  {Z : GlobalEnvironment n X Val AdvQ AdvR
    (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))}

/-- Closed untruncated `GlobalExec` `IsPPT encBool` law for `progROReaderProto` over arbitrary
`Sid` (without `[Finite Sid]`) and fixed finite `X` (`#6043`). -/
theorem isPPT_globalExec_progROReader_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (hA : A.IsPPT (WordPort.sum party back) adv (progROGlobalInterface n decSid decX decVal))
    (hAR : Machine.IsReplyBounded A
      ((WordInterface.net (WordPort.sum party back)).sum
        (progROGlobalInterface n decSid decX decVal)) (WordInterface.net adv))
    (hZ : Z.IsPPT party adv (progROGlobalInterface n decSid decX decVal)) (C : Finset (Fin n)) :
    IsPPT encBool fun κ z => GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) A C Z κ z :=
  (isPPT_globalExec (WordPort.computable_partyIndex_of_finite party)
    (listProgROResource_isPPT n hdyad decSid decX decVal)
    (progROGlobal_isReplyBounded n decSid decX decVal (listProgROResource n Sid X Val))
    (progROReaderProto_isPPT_of_fixedFinite t D decSid decX decVal party back ht_party)
    (progROReaderProto_isReplyBounded t D decSid decX decVal party back ht_party)
    hA hAR hZ C).congr (eval_globalExec_listProgROResource _ A C Z)

/-- Closed untruncated `GlobalExec` `IsPPT encBool` law for `progROReinstallProto` over arbitrary
`Sid` (without `[Finite Sid]`) and fixed finite `X` (`#6043`). -/
theorem isPPT_globalExec_progROReinstall_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (hA : A.IsPPT (WordPort.sum party back) adv (progROGlobalInterface n decSid decX decVal))
    (hAR : Machine.IsReplyBounded A
      ((WordInterface.net (WordPort.sum party back)).sum
        (progROGlobalInterface n decSid decX decVal)) (WordInterface.net adv))
    (hZ : Z.IsPPT party adv (progROGlobalInterface n decSid decX decVal)) (C : Finset (Fin n)) :
    IsPPT encBool fun κ z => GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)) A C Z κ z :=
  (isPPT_globalExec (WordPort.computable_partyIndex_of_finite party)
    (listProgROResource_isPPT n hdyad decSid decX decVal)
    (progROGlobal_isReplyBounded n decSid decX decVal (listProgROResource n Sid X Val))
    (progROReinstallProto_isPPT_of_fixedFinite t D decSid decX decVal party back ht_ctrl ht_party)
    (progROReinstallProto_isReplyBounded t D decSid decX decVal party back ht_ctrl ht_party)
    hA hAR hZ C).congr (eval_globalExec_listProgROResource _ A C Z)

end GlobalExecPPT

end GlobalProtocols

end GlobalSetupPPT

/-! ### 6. Sharp `< 1` Programming-Drift `Profile.execCut` Bound and Refutations -/

section Separations

/-- `localProgRODriftCheckEnv X Val x₀` is uniform strict oracle PPT over arbitrary `X`, arbitrary
`Val` with decidable equality, and arbitrary `(party, control)` (dyadic-free). -/
theorem localProgRODriftCheckEnv_isPPT (X Val : Type) [DecidableEq Val]
    {AdvQ AdvR : Type} (x₀ : X) (party : WordPort (Fin 1 × X) (Option Val))
    (control : WordPort AdvQ AdvR) :
    (localProgRODriftCheckEnv X Val (AdvQ := AdvQ) (AdvR := AdvR) x₀).IsPPT party control := by
  let iE := WordInterface.exec party control
  have hpost : ComputableInPolyTime
      (fun ⟨⟨_, w₁⟩, w₂⟩ => decide (party.replyDecoder.decode w₁ = party.replyDecoder.decode w₂))
      (encProd (encProd encEnvParam encBits) encBits) encBool :=
    ComputableInPolyTime.decide_eq'
      (party.replyDecoder.computableInPolyTime.comp
        ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
      (party.replyDecoder.computableInPolyTime.comp (.snd _ _))
  have hlim₂ : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.replyBound)
      (encProd encEnvParam encBits) encUnary := by realize_ppt
  have hinner := iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam × List Bool => (.inl ((0 : Fin 1), x₀) : (Fin 1 × X) ⊕ AdvQ))
    (k := fun p w₂ => pure (decide (party.replyDecoder.decode p.2 = party.replyDecoder.decode w₂)))
    (.const _) (.const _) hlim₂
    (iE.isOraclePPTOn_lowerWith_pure (lim := fun ⟨⟨e, _⟩, _⟩ => e.replyBound) hpost)
  refine (iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inl ((0 : Fin 1), x₀) : (Fin 1 × X) ⊕ AdvQ))
    (k := fun _ w₁ => ProbOracleComp.query (.inl ((0 : Fin 1), x₀)) >>= fun r₂ =>
      pure (decide (party.replyDecoder.decode w₁ = party.replyDecoder.decode (party.reply r₂))))
    (.const _) (.const _) (by realize_ppt)
    (hinner.congr fun _ _ _ _ => rfl)).congr fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _) ?_
  dsimp only [localProgRODriftCheckEnv]
  congr 1
  funext r₁
  congr 1
  funext r₂
  change pure (decide (party.replyDecoder.decode (party.reply r₁) =
    party.replyDecoder.decode (party.reply r₂))) = _
  rw [party.replyDecoder.decode_enc, party.replyDecoder.decode_enc]

/-- `localProgRODriftCheckEnv X Val x₀` satisfies `HasPolyRequestCost` unconditionally. -/
theorem localProgRODriftCheckEnv_hasPolyRequestCost (X Val : Type) [DecidableEq Val]
    {AdvQ AdvR : Type} (x₀ : X) (party : WordPort (Fin 1 × X) (Option Val))
    (control : WordPort AdvQ AdvR) :
    HasPolyRequestCost party control
      (localProgRODriftCheckEnv X Val (AdvQ := AdvQ) (AdvR := AdvR) x₀) :=
  ⟨fun _ => 2 * (WordInterface.exec party control).requestCost (.inr (.inl ((0 : Fin 1), x₀))),
    .const _, fun _ _ => ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by
          dsimp only
          omega)⟩

private def constReplyAdv {X Val AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    ExecAdversary 1 X Val Unit Unit AdvQ AdvR :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun _ _ => pure (control.replyDecoder.decode [], .unit)⟩

private theorem constReplyAdv_isPPT {X Val AdvQ AdvR : Type}
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)
    (control : WordPort AdvQ AdvR) :
    (constReplyAdv (X := X) (Val := Val) control).IsPPT (WordPort.sum party back) control :=
  ⟨{ codec := fun _ _ => punitWordCodec
     init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
     handle := (ComputableInPolyTime.const
       (control.reply (control.replyDecoder.decode []), ([] : List Bool))).isOraclePPTOn.congr
       fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
     normalize := ComputableInPolyTime.const []
     growth := fun _ _ => 0
     growth_poly := PolyBounded.const 0
     preserve := fun _ _ _ _ hx => by
       obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
       exact le_rfl }⟩

section DriftExecCut

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val] [DecidableEq Val]
  (x₀ : X) (v₀ v₁ : Val) {AdvQ AdvR : Type}
  (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)
  (control : WordPort AdvQ AdvR)

/-- Concrete `RuntimeBudget` `Profile.execCut` emulation between `localProgROProto X Val` and
`localProgRODriftProto X Val x₀ v₀ v₁` with sharp error `(Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem localProgRO_drift_execCut_concreteEmulates (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (progROExecCutRuntimeSource X Val party back control minCap)
      (progRODriftExecCutRuntimeTarget X Val party back control x₀ v₀ v₁ minCap)
      (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁)
      (fun _ b => b) (fun _ _ => (Fintype.card Val : ℝ≥0)⁻¹) := fun A hA =>
  ⟨A, hA,
    fun _ _ C Z _ ⟨⟨hAdv, _⟩, hRt⟩ =>
      ⟨⟨hAdv, protocolCap_localProgRODriftProto X Val party back x₀ v₀ v₁ A C Z⟩, hRt⟩,
    fun κ _ C Z draw _ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        localProgROProto_drift_advantage_le X Val x₀ v₀ v₁ A C Z κ z⟩

/-- Sharp concrete `< 1` drift refutation in `Profile.execCut`: along a polynomial `RuntimeBudget`
schedule, no `ConcreteEmulates` into **any** target profile achieves error `< (card Val)⁻¹`. -/
theorem exists_budget_not_localProgRO_drift_concreteEmulates (hv : v₁ ≠ v₀)
    (minCap : ℕ → ℕ) (hcap : PolynomiallyBounded minCap) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ {Res : Type*}
        (tgt : Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res)
        (Φ : ℕ → Computational.RuntimeBudget → Res)
        (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ),
        ε κ (budget κ) < (Fintype.card Val : ℝ≥0)⁻¹ →
        ¬ Computational.ConcreteEmulates
            (progROExecCutRuntimeSource X Val party back control minCap) tgt
            (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) Φ ε := by
  have hdraw : IsPPTOn encUnary encBits (fun _ => pure []) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨budget, hpoly, hmin, hrt⟩ := Computational.exists_polyRuntimeSchedule
    (localProgRODriftCheckEnv_isPPT X Val x₀ party control) hdraw minCap hcap
  refine ⟨budget, hpoly, fun _ _ _ κ hlt hem => ?_⟩
  have hA₀ := constReplyAdv_isPPT (X := X) (Val := Val) party back control
  obtain ⟨S, w⟩ := hem (constReplyAdv control) ⟨hA₀, trivial⟩
  exact not_concreteWitness_localProgRO_drift_of_lt X Val x₀ v₀ v₁ hv (constReplyAdv control) S κ
    (budget κ)
    (show (progROExecCutRuntimeSource X Val party back control minCap).tester κ (budget κ)
        (constReplyAdv control) ∅ (localProgRODriftCheckEnv X Val x₀) (fun _ => pure []) from
      ⟨execCap_localProgROProto_of_cost X Val party back control hA₀ ∅
        (localProgRODriftCheckEnv_hasPolyRequestCost X Val x₀ party control), hmin κ, hrt κ⟩)
    hlt w

/-- Asymptotic programming-drift refutation in `Profile.execCut` into **any** target profile `tgt`
whenever `v₁ ≠ v₀` (dyadic-free and arbitrary `X`). -/
theorem not_localProgRO_drift_execCut_emulatesOn (hv : v₁ ≠ v₀)
    (tgt : Computational.Profile 1 X Val Unit Unit AdvQ AdvR) :
    ¬ Computational.EmulatesOn party control
        (progROExecCutSource X Val party back control) tgt
        (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) := by
  intro hem
  have hA₀ := constReplyAdv_isPPT (X := X) (Val := Val) party back control
  obtain ⟨S, w⟩ := hem (constReplyAdv control) ⟨hA₀, trivial⟩
  have hneg := w.close ∅ (localProgRODriftCheckEnv X Val x₀)
    ⟨localProgRODriftCheckEnv_isPPT X Val x₀ party control,
      execCap_localProgROProto_of_cost X Val party back control hA₀ ∅
        (localProgRODriftCheckEnv_hasPolyRequestCost X Val x₀ party control)⟩
    (fun _ => pure []) (ComputableInPolyTime.const ([] : List Bool)).isPPTOn 0
  have hpos : (0 : ℝ≥0) < (Fintype.card Val : ℝ≥0)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨κ, hκ⟩ := (hneg.eventually_lt_const hpos).exists
  have hadv := localProgROProto_drift_advantage_eq X Val x₀ v₀ v₁ hv (constReplyAdv control) S κ []
  dsimp only [advantage] at hadv
  simp only [pow_zero, one_mul, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    hadv] at hκ
  exact lt_irrefl _ hκ

/-- `localProgROProto X Val` does not satisfy `Computational.BoundedEmulation` against
`localProgRODriftProto X Val x₀ v₀ v₁` whenever `v₁ ≠ v₀` (dyadic-free and arbitrary `X`). -/
theorem not_localProgRO_drift_boundedEmulation (hv : v₁ ≠ v₀) :
    ¬ Computational.BoundedEmulation party control back back
        (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) :=
  fun h => not_localProgRO_drift_execCut_emulatesOn X Val x₀ v₀ v₁ party back control hv _
    h.emulates

end DriftExecCut

end Separations

end Cslib.Crypto.Protocols.UC.ProgrammableRO
