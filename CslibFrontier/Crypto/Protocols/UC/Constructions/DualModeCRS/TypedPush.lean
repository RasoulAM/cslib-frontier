/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics (`UC.TypedPush`) Lift of the Dual-Mode DDH CRS

Standalone leaf module lifting `dualModeDDHCRSProtocol` and `dualModeMessyCRSProtocol` (`fcrs` over
`CRSTriple`) into the statically typed three-role single-token push runtime `UC.TypedPush`. All
declarations are original to this library (no cited quantitative theorem; background context in
[CanettiFischlin2001], [PeikertVaikuntanathanWaters2008], and [Canetti2020]).

## Model and scope

* **Embedded pull-to-push bridge (not ITM UC):** Except for the two fuel-free exact-uniform
  `CloseTo` theorems (arbitrary native `TypedPush.PushComponent` and `TypedPush.EnvComponent` in
  `TypedPush.execSystem`, specializing to `TypedPush.ucTypedPushSystem` by `rfl`), all theorems
  use embedded pull wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`). They retain the fixed-party
  (`Fin n`, `[NeZero n]` only where word ports or a nonempty party set are needed), single-session,
  static-corruption (`C : Finset (Fin n)`), local eager-init `fcrs` model with
  `PrimeOrderGroupFamily.sampleExp` (`1 / 2 ^ κ` error per draw), deterministic setup
  `fun k => PMF.pure (d k)`, and uniform strict-PPT auxiliary-input samplers (not non-uniform
  advice). No equivalence with [Canetti2020] ITM UC is claimed.
* **Identity simulator and tight budgets:** Mode-switching uses `S = A` with unchanged budget `tA`
  and threshold `TypedPush.ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1`. Pointwise equality and
  zero timeout are reused directly from `TypedPush.eval_exec_ucTypedPushSystem` and
  `TypedPush.eval_run_ucTypedPushSystem_none_eq_zero`. Since `fcrs` samples once in `init`, the
  sampling budgets pay CRS sampling once rather than `fuel + 1` times as in
  `TypedPush.isQueryBounded_run_ucTypedPushSystem`.
* **Minimal hypotheses and omitted wrappers:** Positive lifts take `Machine.IsExtQueryBounded` on
  `A`, `ProbOracleComp.IsQueryBounded` on `Z` (support-only in the concrete bound), and separate
  `fuelR`, `fuelI`. Messy-to-DDH follows from `Game.advantage_comm` and
  `Game.Indistinguishable.symm`, `CloseTo` on `TypedPush.exec` from `Game.closeTo_iff_advantage_le`
  (or `CloseTo.map`), finite-control DDH from `PrimeOrderGroupFamily.ddh_of_controlWithin`, closed
  strict-PPT output laws (without DDH) from `isPPT_exec_dualModeDDHCRS_execCut` and
  `isPPT_exec_dualModeMessyCRS_execCut` via `IsPPT.congr` and
  `TypedPush.eval_exec_ucTypedPushSystem`, and dummy-adversary cases from
  `Adversary.isPPT_dummyAdversary`, `dualModeCRSSource_tests_dummy`,
  `Machine.isExtQueryBounded_id`, and `absorbAdversary_dummy`. No pre-adversary
  `RuntimeBudget`-to-`ControlProfile` map exists for interactive oracle-PTM UC environments, so no
  constructed-distinguisher-premise or post-adversary existential concrete
  `Game.IndistinguishableWithin` theorem is added.
* **Separations and fuel sharpness:** For `i ∉ C`, `dualModeCRSSepEnv` and `dualModeZeroEnv` bypass
  `.adv` and finish at `fuel = 3` (below `ucPullBridgeFuel 1 1 = 5`) for every unbounded `S` and
  arbitrary `fuelI`; `fuel < 3` drops both to `false` (advantage `0`), and for `i ∈ C`,
  `queryParty i ()` returns `none` so both output `false`. Reusing `TypedPush.pushProbeEnv`
  (`bZ = 1`, query `.inr ()`) with `dummyAdversary` (`tA = 1`), `ucPullBridgeFuel 1 1 = 5` is exact
  to one step on both modes (building on `TypedPush.eval_run_typedPush_pushProbeEnv_four` and
  `TypedPush.eval_run_typedPush_pushProbeEnv_five`; see also
  `TypedPush.advantage_ucTypedPushGame_pushProbeEnv` and
  `TypedPush.not_ucTypedPushGame_indistinguishableWithin_four` for generic pull-vs-push
  `ucTypedPushGame` bounds): equal fuel `< 5` drops both to `false` (identical 1-step timing for
  `S = A`), while under-fueling either side below `5` gives advantage `1` against the other at
  `≥ 5` and against `UC.exec`, refuting `Computational.Close` on an admitted
  `dualModeCRSExecCutSource` test.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_run_dualModeDDHCRS_typedPush`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_run_dualModeMessyCRS_typedPush`: eager-init sampling
  budgets.
* `Cslib.Crypto.Protocols.UC.closeTo_run_dualModeDDHCRS_typedPush_uniform`,
  `Cslib.Crypto.Protocols.UC.closeTo_run_dualModeMessyCRS_typedPush_uniform`: fuel-free closeness to
  exact-uniform CRS runs over arbitrary native push components.
* `Cslib.Crypto.Protocols.UC.advantage_dualModeCRS_typedPush_le`: sampled DDH advantage reduction.
* `Cslib.Crypto.Protocols.UC.close_dualModeCRS_typedPush_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_execCutSource_typedPush_of_ddh`: asymptotic closeness and
  execution-capped lift with extracted unary polynomial-time fuel threshold.
* `Cslib.Crypto.Protocols.UC.dualModeCRSSep_typedPush_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSSep_typedPush_not_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.dualModeZero_typedPush_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.dualModeZero_typedPush_not_close`: honest-party separations.
* `Cslib.Crypto.Protocols.UC.dualModeCRS_typedPush_party_fuel_sharpness`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_typedPush_fuel_sharpness`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_typedPush_not_close_of_fuel_lt`: single-step fuel-timeout
  sharpness and truncation separations.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]
* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open TypedPush hiding exec
open scoped ENNReal NNReal

-- Keep `whnf` from unfolding `sampleExp` into `Nat.binaryRec` during local `isDefEq` checks.
attribute [local irreducible] PrimeOrderGroupFamily.sampleExp

private abbrev CRSNetQ (n : ℕ) := RoutedNetQ n Unit Unit
private abbrev CRSNetR := RoutedNetR CRSTriple CRSTriple
private abbrev CRSAdv (n : ℕ) := ExecAdversary n Unit CRSTriple Unit CRSTriple (CRSNetQ n) CRSNetR
private abbrev CRSEnv (n : ℕ) := Environment n Unit CRSTriple (CRSNetQ n) CRSNetR
private abbrev crsDummy (n : ℕ) : CRSAdv n := dummyAdversary n (CRSNetQ n) CRSNetR

/-! ### 1. Eager-initialization sampling budgets and fuel-free exact-uniform closeness -/

section FcrsInit

variable {n : ℕ} {CRS AdvQ AdvR : Type} (C : Finset (Fin n))
  (A : PushComponent (ucAdvSig n Unit CRS Unit CRS AdvQ AdvR))
  (Z : EnvComponent (ucEnvSig n Unit CRS AdvQ AdvR)) (κ : ℕ)

private abbrev fcrsSys (s : ℕ → ProbComp CRS) :=
  execSystem (ucProtoComp (fcrs n s).toProtocol κ C) A Z

private def castFcrsState {s₁ s₂ : ℕ → ProbComp CRS}
    (st : SystemState (fcrsSys C A Z κ s₁)) : SystemState (fcrsSys C A Z κ s₂) :=
  ⟨st.env, fun j => PushRole.casesOn j (st.node .adv) (st.node .proto)⟩

private theorem runFrom_execSystem_fcrs (s₁ s₂ : ℕ → ProbComp CRS) (fuel : ℕ)
    (ts : SchedulerState _ _) (st : SystemState (fcrsSys C A Z κ s₁)) :
    TypedPush.runFrom (fcrsSys C A Z κ s₂) fuel ts (castFcrsState C A Z κ st) =
      (fun x => (x.1, castFcrsState C A Z κ x.2)) <$>
        TypedPush.runFrom (fcrsSys C A Z κ s₁) fuel ts st := by
  have hstep (t : SchedulerState _ _) (u : SystemState (fcrsSys C A Z κ s₁)) :
      TypedPush.step (fcrsSys C A Z κ s₂) t (castFcrsState C A Z κ u) =
        (fun x => (x.1, castFcrsState C A Z κ x.2)) <$>
          TypedPush.step (fcrsSys C A Z κ s₁) t u := by
    cases ho : t.output with
    | some _ => simp [TypedPush.step, ho]
    | none =>
      cases ht : t.token with
      | env _ => simp [TypedPush.step, ho, ht, castFcrsState, fcrsSys, execSystem]
      | node j _ =>
        by_cases hh : j ∈ t.halted
        · simp [TypedPush.step, ho, ht, hh]
        · cases j <;> simp only [TypedPush.step, ho, ht, hh, ↓reduceIte, map_bind, map_pure,
            fcrsSys, execSystem, castFcrsState, SystemState.updateNode]
          all_goals
            refine congrArg (Bind.bind _) (funext fun x => ?_)
            apply congrArg pure
            refine Prod.ext rfl ?_
            refine congrArg (SystemState.mk (S := fcrsSys C A Z κ s₂) u.env) (funext fun r => ?_)
            cases r <;> rfl
  induction fuel generalizing ts st with
  | zero => simp [TypedPush.runFrom_zero]
  | succ f ih => simp only [TypedPush.runFrom_succ, hstep, bind_map_left, map_bind, ih]

private theorem eval_run_execSystem_fcrs (sample : ℕ → ProbComp CRS) (z : List Bool) (fuel : ℕ) :
    (run (fcrsSys C A Z κ sample) z fuel).eval =
      (sample κ).eval.bind fun crs => (run (fcrsSys C A Z κ (fun _ => pure crs)) z fuel).eval := by
  have hmap (e : Z.State) (sA : A.State) (crs : CRS) :=
    (congrArg (fun p => p.eval.map fun x => x.1.output) (runFrom_execSystem_fcrs C A Z κ
      (fun _ => pure crs) sample fuel (SchedulerState.initial z)
      ⟨e, fun j => PushRole.casesOn j sA crs⟩)).trans (by rw [ProbComp.eval_map, PMF.map_comp])
  have hinit (s : ℕ → ProbComp CRS) : (ucProtoComp (fcrs n s).toProtocol κ C).init = s κ := rfl
  simp only [eval_run, eval_initSystem_execSystem, hinit, pmf_norm, Function.comp_def]
  pmf_swap with e sA
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs : CRS => ?_)
  let g (x : CRS) := (TypedPush.runFrom (fcrsSys C A Z κ fun _ => pure crs) fuel
    (SchedulerState.initial z) ⟨e, fun j => PushRole.casesOn j sA x⟩).eval.map fun y => y.1.output
  exact (hmap e sA crs).trans ((congrArg (fun p : PMF CRS => p.bind g)
    (ProbComp.eval_pure crs)).trans (PMF.pure_bind crs g)).symm

end FcrsInit

private theorem isQueryBounded_run_fcrs {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample : ℕ → ProbComp CRS} {A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n Unit CRS AdvQ AdvR} {κ tS tA tZ : ℕ} {z : List Bool}
    (hsample : (sample κ).IsQueryBounded tS) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (fcrs n sample).toProtocol A C Z κ) z fuel).IsQueryBounded
      (tA + tS + fuel * max tZ tA) := by
  let S := ucTypedPushSystem (fcrs n sample).toProtocol A C Z κ
  have hinit : (initSystem S).IsQueryBounded (tA + tS) := by
    have hpi := OracleComp.isCostBounded_pi_sum
      (programs := fun k : Fin 2 => (S.comp (pushRoleEquivFin2.symm k)).init)
      (c := fun k => if k = 0 then tA else tS) fun k => by
        fin_cases k
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hA.1
        · exact hsample
    refine ((OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
      hpi.bind fun _ => .pure _ 0).mono (by simp [Fin.sum_univ_two])
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (hinit.bind_on_support fun st₀ hst₀ => ?_)
  rw [← ProbComp.support_eval, eval_init_ucTypedPushSystem] at hst₀
  supp_cases hst₀ with ⟨sA, _, crs₀, _, rfl⟩
  let s₀ : ℕ → ProbComp CRS := fun _ => pure crs₀
  let S₀ := ucTypedPushSystem (fcrs n s₀).toProtocol A C Z κ
  have hrf := runFrom_execSystem_fcrs C (ucAdvComp A κ C) (ucEnvComp Z κ) κ s₀ sample fuel
    (SchedulerState.initial z) ⟨none, fun j => PushRole.casesOn j (.idle sA) crs₀⟩
  refine Eq.mpr (congrArg (OracleComp.IsQueryBounded · _) hrf)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr ?_)
  let inv (x : SchedulerState (ucEnvSig n Unit CRS AdvQ AdvR)
      (ucNodeSig n Unit CRS Unit CRS AdvQ AdvR) × SystemState S₀) : Prop :=
    (∀ z', x.1.token = .env (.start z') → z' = z) ∧
    (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
    (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA)
  suffices h : ∀ f x, inv x → (TypedPush.runFrom S₀ f x.1 x.2).IsQueryBounded (f * max tZ tA) from
    h fuel (SchedulerState.initial z, _)
      ⟨fun _ h => (EnvDelivery.start.inj (ActiveToken.env.inj h)).symm,
        (fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  intro f
  induction f with
  | zero => exact fun _ _ => by simpa only [TypedPush.runFrom_zero, Nat.zero_mul] using .pure _ 0
  | succ f ih =>
    intro x hx
    obtain ⟨hbd, hinv⟩ := isQueryBounded_step_ucTypedPushSystem
      (fcrs_isBounded (sample := s₀) (κ := κ) (.pure _ 0) C) hA hZ x hx
    rw [TypedPush.runFrom_succ]
    refine (hbd.bind_on_support fun y hy => ih y (hinv y (by rwa [ProbComp.support_eval]))).mono ?_
    rw [Nat.max_zero, Nat.succ_mul, Nat.add_comm]

section Budgets

variable (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {n : ℕ} {AdvQ AdvR : Type}
  (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR) (C : Finset (Fin n))
  (Z : Environment n Unit CRSTriple AdvQ AdvR)

/-- Eager-init sampling-call budget for DDH-mode `ucTypedPushSystem` at arbitrary `fuel`, paying
`2 * (κ + (encNat (F.order (d κ))).length)` once rather than per step (strictly tighter than
`TypedPush.isQueryBounded_run_ucTypedPushSystem` when `1 ≤ fuel` and `max tZ tA` is smaller). -/
theorem isQueryBounded_run_dualModeDDHCRS_typedPush {κ tA tZ : ℕ} {z : List Bool}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (dualModeDDHCRSProtocol F d n) A C Z κ) z fuel).IsQueryBounded
      (tA + 2 * (κ + (encNat (F.order (d κ))).length) + fuel * max tZ tA) :=
  isQueryBounded_run_fcrs (dualModeDDHSample_isQueryBounded F d κ) hA hZ fuel

/-- Eager-init sampling-call budget for messy-mode `ucTypedPushSystem` at arbitrary `fuel`, paying
`3 * (κ + (encNat (F.order (d κ))).length)` once rather than per scheduler step. -/
theorem isQueryBounded_run_dualModeMessyCRS_typedPush {κ tA tZ : ℕ} {z : List Bool}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (dualModeMessyCRSProtocol F d n) A C Z κ) z fuel).IsQueryBounded
      (tA + 3 * (κ + (encNat (F.order (d κ))).length) + fuel * max tZ tA) :=
  isQueryBounded_run_fcrs (dualModeMessySample_isQueryBounded F d κ) hA hZ fuel

/-- Fuel-free exact-uniform closeness (`2 / 2 ^ κ`) for DDH-mode `fcrs` on the full `Option Bool`
`TypedPush.run` law over arbitrary native push components (including `ucTypedPushSystem`). -/
theorem closeTo_run_dualModeDDHCRS_typedPush_uniform
    (A : PushComponent (ucAdvSig n Unit CRSTriple Unit CRSTriple AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n Unit CRSTriple AdvQ AdvR)) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    CloseTo ((dualModeDDHUniform F (d κ)).bind fun c =>
        (run (execSystem (ucProtoComp (fcrs n (fun _ => pure c)).toProtocol κ C) A Z) z fuel).eval)
      (run (execSystem (ucProtoComp (dualModeDDHCRSProtocol F d n) κ C) A Z) z fuel).eval
      (2 / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  rw [dualModeDDHCRSProtocol, eval_run_execSystem_fcrs]
  exact (closeTo_dualModeDDHSample F d κ).bind_left _

/-- Fuel-free exact-uniform closeness (`3 / 2 ^ κ`) for messy-mode `fcrs` on the full `Option Bool`
`TypedPush.run` law over arbitrary native push components (including `ucTypedPushSystem`). -/
theorem closeTo_run_dualModeMessyCRS_typedPush_uniform
    (A : PushComponent (ucAdvSig n Unit CRSTriple Unit CRSTriple AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n Unit CRSTriple AdvQ AdvR)) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    CloseTo ((dualModeMessyUniform F (d κ)).bind fun c =>
        (run (execSystem (ucProtoComp (fcrs n (fun _ => pure c)).toProtocol κ C) A Z) z fuel).eval)
      (run (execSystem (ucProtoComp (dualModeMessyCRSProtocol F d n) κ C) A Z) z fuel).eval
      (3 / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  rw [dualModeMessyCRSProtocol, eval_run_execSystem_fcrs]
  exact (closeTo_dualModeMessySample F d κ).bind_left _

/-! ### 2. Concrete DDH advantage reduction -/

/-- Sampled pointwise DDH advantage reduction in `TypedPush.ucTypedPushSystem` (`S = A`) with
separate `fuelR`, `fuelI`, support-only `ProbOracleComp.IsQueryBounded` on `Z`, and
`Machine.IsExtQueryBounded` on `A` (certified via `isPPT_dualModeCRSDistinguisher`). -/
theorem advantage_dualModeCRS_typedPush_le (draw : Computational.Sampler) (κ : ℕ)
    {bZ fuelR fuelI : List Bool → ℕ} {tA : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelI z) :
    Game.advantage
        ((draw κ).eval.bind fun z => (TypedPush.exec
          (ucTypedPushSystem (dualModeDDHCRSProtocol F d n) A C Z κ) z (fuelR z)).eval)
        ((draw κ).eval.bind fun z => (TypedPush.exec
          (ucTypedPushSystem (dualModeMessyCRSProtocol F d n) A C Z κ) z (fuelI z)).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw) κ)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw) κ) + 5 / (2 : ℝ≥0) ^ κ := by
  have hcongr (π : Protocol n Unit CRSTriple Unit CRSTriple) (fl : List Bool → ℕ)
      (hfl : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fl z) :=
    PMF.bind_congr_on_support (draw κ).eval
      (fun z => (TypedPush.exec (ucTypedPushSystem π A C Z κ) z (fl z)).eval)
      (fun z => (exec π A C Z κ z).eval)
      fun z hz => eval_exec_ucTypedPushSystem π A C Z κ z (hZ z hz) hA (hfl z hz)
  rw [hcongr _ fuelR hfuelR, hcongr _ fuelI hfuelI]
  exact advantage_dualModeCRS_le F d A C Z draw κ

end Budgets

/-! ### 3. Asymptotic `Computational.Close` and `Profile.execCut` lifts -/

section Asymptotic

variable (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} {n : ℕ} [NeZero n] {AdvQ AdvR : Type}
  (control : WordPort AdvQ AdvR) {A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR}
  (C : Finset (Fin n)) {Z : Environment n Unit CRSTriple AdvQ AdvR}

/-- Asymptotic `Computational.Close` lift of dual-mode DDH CRS mode-switching (`S = A`) under
`F.DDH`, with separate `fuelR`, `fuelI` and no growth or computability assumption on `d`. -/
theorem close_dualModeCRS_typedPush_of_ddh
    (hDDH : F.DDH (fun k => PMF.pure (d k)))
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control)
    (hZ : (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelI κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (dualModeDDHCRSProtocol F d n) A C Z κ)
        z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (dualModeMessyCRSProtocol F d n) A C Z κ)
        z (fuelI κ z)) := by
  intro draw hdraw
  rcases hZ with ⟨hZppt, -, hcap⟩
  have hε := hDDH _ (isPPT_dualModeCRSDistinguisher F C
    (hZppt.absorbAdversary_of_reachable hA C hcap) hdraw)
  negligible using fun κ => advantage_dualModeCRS_typedPush_le F d A C Z draw κ
    (fun z _ => hZq κ z) (hAq κ) (fun z _ => hfuelR κ z) (fun z _ => hfuelI κ z)

/-- Execution-capped lift from `dualModeCRSExecCutSource` (no computability of `d` and no separate
query bound on `Z`): carries `(A, C, Z)` into both `Profile.execCut` targets and extracts a
`(Z, tA)`-dependent unary polynomial-time fuel threshold `fuel₀` giving zero timeout and
`Computational.Close` for any separate `fuelR, fuelI ≥ fuel₀`. -/
theorem dualModeCRS_execCutSource_typedPush_of_ddh
    (hB : PolynomiallyBounded fun κ => F.elemLenBound (d κ))
    (hDDH : F.DDH (fun k => PMF.pure (d k)))
    (hA : A.IsPPT (dualModeCRSRoutedNetPort n) control)
    (hZ : (dualModeCRSExecCutSource n control).Tests
      (crsPartyPort n crsTripleDecoder) control A C Z)
    {tA : ℕ → ℕ} (htA : PolynomiallyBounded tA)
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) :
    (dualModeDDHCRSExecCutTarget F d n control).Tests
        (crsPartyPort n crsTripleDecoder) control A C Z ∧
      (dualModeMessyCRSExecCutTarget F d n control).Tests
        (crsPartyPort n crsTripleDecoder) control A C Z ∧
      ∃ fuel₀ : ℕ × List Bool → ℕ,
        ComputableInPolyTime fuel₀ (encProd encUnary encBits) encUnary ∧
          ∀ {fuelR fuelI : ℕ → List Bool → ℕ},
            (∀ κ z, fuel₀ (κ, z) ≤ fuelR κ z) → (∀ κ z, fuel₀ (κ, z) ≤ fuelI κ z) →
            (∀ κ z, (run (ucTypedPushSystem (dualModeDDHCRSProtocol F d n) A C Z κ)
              z (fuelR κ z)).eval none = 0) ∧
            (∀ κ z, (run (ucTypedPushSystem (dualModeMessyCRSProtocol F d n) A C Z κ)
              z (fuelI κ z)).eval none = 0) ∧
            Computational.Close
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (dualModeDDHCRSProtocol F d n) A C Z κ) z (fuelR κ z))
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (dualModeMessyCRSProtocol F d n) A C Z κ) z (fuelI κ z)) := by
  have hZsrc := dualModeCRSSource_tests_of_execCutSource n control hA C hZ
  obtain ⟨B, hBcomp, hBcost⟩ := hZ.2
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp htA
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (B (κ, z)) := fun κ z =>
    (hBcost κ z).of_le fun q => by cases q <;> simp
  let fuel₀ : ℕ × List Bool → ℕ := fun p => 2 * B p * (c * (p.1 + 1) ^ k + 1) + 1
  have hle : ∀ κ z, ucPullBridgeFuel (B (κ, z)) (tA κ) ≤ fuel₀ (κ, z) := fun κ z => by
    dsimp only [ucPullBridgeFuel, fuel₀]
    nlinarith [hck κ]
  refine ⟨(dualModeMessy_execCut_witness_dualModeDDH_of_ddh F hB control hDDH hA).carry C Z hZsrc,
    (dualModeCRS_execCut_witness_of_ddh F hB control hDDH hA).carry C Z hZsrc,
    fun p => 2 * B p * (c * (p.1 + 1) ^ k + 1) + 1, by fun_prop, fun hfR hfI => ?_⟩
  exact ⟨fun κ z => eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z
      (hZq κ z) (hAq κ) ((hle κ z).trans (hfR κ z)),
    fun κ z => eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z
      (hZq κ z) (hAq κ) ((hle κ z).trans (hfI κ z)),
    close_dualModeCRS_typedPush_of_ddh F control C hDDH hA hZsrc hZq hAq
      (fun κ z => (hle κ z).trans (hfR κ z)) (fun κ z => (hle κ z).trans (hfI κ z))⟩

end Asymptotic

/-! ### 4. Honest-party separations and exact 3-step party-query threshold -/

private theorem eval_exec_eq_pure_false_of_none_eq_one {Node : Type} [DecidableEq Node]
    [FinEnum Node] {eSig : PortSig} {nSig : Node → PortSig} (S : TypedSystem eSig nSig)
    (z : List Bool) {fuel : ℕ} (hnone : (run S z fuel).eval none = 1) :
    (TypedPush.exec S z fuel).eval = PMF.pure false := by
  have hsum := (run S z fuel).eval.tsum_coe
  rw [tsum_fintype, Fintype.sum_option, Fintype.sum_bool, hnone] at hsum
  have hzero := (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)
  exact PMF.ext_bool <| (eval_typedPushGame_true S z fuel).trans <|
    (add_eq_zero.mp hzero).1.trans (by simp)

private theorem eval_run_fcrs_queryParty {n : ℕ} (sample : ℕ → ProbComp CRSTriple)
    (S : CRSAdv n) (C : Finset (Fin n)) (i : Fin n) (Z : CRSEnv n)
    (f : Option CRSTriple → Bool) (κ : ℕ) (z : List Bool)
    (hZ : Z κ z = (queryParty i () >>= fun r => pure (f r))) :
    let sys := ucTypedPushSystem (fcrs n sample).toProtocol S C Z κ
    (∀ fuel < 3, (run sys z fuel).eval none = 1) ∧
      (∀ fuel ≥ 3, (run sys z fuel).eval none = 0 ∧
        (TypedPush.exec sys z fuel).eval =
          (sample κ).eval.map (fun crs => f (if i ∈ C then none else some crs))) := by
  intro sys
  have h1 : sys.env.handle (.start z) none =
      pure (.emit .partyQuery (i, ()), some ⟨.inl (i, ()), fun o => pure (f o)⟩) := by
    simp only [sys, ucTypedPushSystem, execSystem, ucEnvComp, hZ, queryParty]
    rfl
  have h2 (crs : CRSTriple) : (sys.comp .proto).handle ⟨.partyQuery, (i, ())⟩ crs =
      pure (.emit .partyReply (if i ∈ C then none else some crs), crs) := by
    by_cases hi : i ∈ C
    · simp only [sys, ucTypedPushSystem, execSystem, ucProtoComp,
        corruptRouter_handle_inl_of_mem _ _ hi, hi, ↓reduceIte]
      rfl
    · simp only [sys, ucTypedPushSystem, execSystem, ucProtoComp,
        corruptRouter_handle_inl_of_notMem _ _ hi, IdealFunctionality.toProtocol, fcrs, hi,
        ↓reduceIte]
      rfl
  have h3 (o : Option CRSTriple) :
      sys.env.handle (.deliver ⟨.partyReply, o⟩) (some ⟨.inl (i, ()), fun r => pure (f r)⟩) =
        pure (.decide (f o), none) := rfl
  have hgo (k : ℕ) (r : CRSTriple → Option Bool) (hk : ∀ (sA : (S κ C).State) (crs : CRSTriple),
      (fun x => x.1.output) <$> TypedPush.runFrom sys k (SchedulerState.initial z)
        ⟨none, fun j => PushRole.casesOn j (.idle sA) crs⟩ = pure (r crs)) :
      (run sys z k).eval = (sample κ).eval.bind fun c => PMF.pure (r c) := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    simp only [pmf_norm, Function.comp_def]
    exact (congrArg (PMF.bind _) (funext fun sA => congrArg (PMF.bind _) (funext fun crs => by
      simpa only [ProbComp.eval_map, ProbComp.eval_pure] using
        congrArg ProbComp.eval (hk sA crs)))).trans (PMF.bind_const _ _)
  have hrm : (run sys z 2).eval = PMF.pure none := (hgo 2 (fun _ => none) fun _ crs => by
    rw [runFrom_succ_env_of_pure sys 1 rfl rfl h1,
      runFrom_succ_node_of_pure sys 0 rfl rfl (by simp [SchedulerState.initial]) (h2 crs),
      runFrom_zero, map_pure]
    rfl).trans (PMF.bind_const _ _)
  have hrs : (run sys z 3).eval =
      (sample κ).eval.map (fun c => some (f (if i ∈ C then none else some c))) :=
    (hgo 3 _ fun _ crs => by
      rw [runFrom_succ_env_of_pure sys 2 rfl rfl h1,
        runFrom_succ_node_of_pure sys 1 rfl rfl (by simp [SchedulerState.initial]) (h2 crs),
        runFrom_succ_env_of_pure sys 0 rfl rfl (h3 _), runFrom_zero, map_pure]
      rfl).trans (PMF.bind_pure_comp _ _)
  have h0 : (run sys z 3).eval none = 0 := by simp [hrs, PMF.map_apply]
  refine ⟨fun fl hf => le_antisymm (PMF.coe_le_one _ none)
      ((by simp [hrm] : (run sys z 2).eval none = 1) ▸
        eval_run_none_antitone sys z (Nat.lt_succ_iff.mp hf)), fun fl hf => ?_⟩
  have heq := eval_run_eq_of_none_eq_zero sys z h0 hf
  refine ⟨heq ▸ h0, ?_⟩
  rw [eval_exec, heq, hrs, PMF.map_comp]
  rfl

private theorem succProb_bind_queryParty_le {n : ℕ} (sample : ℕ → ProbComp CRSTriple)
    (S : CRSAdv n) (C : Finset (Fin n)) (i : Fin n) (Z : CRSEnv n)
    (f : Option CRSTriple → Bool) (κ : ℕ) (draw : Computational.Sampler) (fuelI : List Bool → ℕ)
    (hZ : ∀ z, Z κ z = (queryParty i () >>= fun r => pure (f r))) :
    Game.succProbability ((draw κ).eval.bind fun z =>
      (TypedPush.exec (ucTypedPushSystem (fcrs n sample).toProtocol S C Z κ) z (fuelI z)).eval) ≤
      Game.succProbability ((sample κ).eval.map fun crs => f (if i ∈ C then none else some crs)) :=
  ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) <|
    PMF.bind_apply_le_on_support (draw κ).eval fun z _ => by
      let sys := ucTypedPushSystem (fcrs n sample).toProtocol S C Z κ
      have hm := ((eval_run_fcrs_queryParty sample S C i Z f κ z (hZ z)).2
        (max (fuelI z) 3) (le_max_right _ _)).2
      exact (eval_typedPushGame_true sys z (fuelI z)).le.trans <|
        (eval_run_some_mono sys z (le_max_left _ _) true).trans <|
          (eval_typedPushGame_true sys z (max (fuelI z) 3)).symm.le.trans_eq
            (DFunLike.congr_fun hm true)

private noncomputable def sepPred (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    Option CRSTriple → Bool
  | some c => @decide (∃ x s : ZMod (F.order desc), c = crsOfExponents F desc x s (x * s))
      (Classical.propDecidable _)
  | none => false

private def zeroPred (F : PrimeOrderGroupFamily) (desc : F.Desc) : Option CRSTriple → Bool
  | some crs => decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0)
  | none => false

private theorem dualModeCRSSepEnv_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {n : ℕ}
    (i : Fin n) (κ : ℕ) (z : List Bool) :
    dualModeCRSSepEnv F d i κ z = (queryParty i () >>= fun r => pure (sepPred F (d κ) r)) :=
  congrArg (queryParty i () >>= ·) <| funext fun r => match r with
    | none => rfl
    | some _ => congrArg pure (congrArg _ (Subsingleton.elim _ _))

private theorem dualModeZeroEnv_eq (F : PrimeOrderGroupFamily) (desc : F.Desc) {n : ℕ}
    (i : Fin n) (κ : ℕ) (z : List Bool) :
    dualModeZeroEnv F desc i κ z = (queryParty i () >>= fun r => pure (zeroPred F desc r)) :=
  congrArg (queryParty i () >>= ·) <| funext fun r => by cases r <;> rfl

private theorem map_sepPred_ddh (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {n : ℕ}
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (κ : ℕ) :
    (dualModeDDHSample F d κ).eval.map
      (fun crs => sepPred F (d κ) (if i ∈ C then none else some crs)) = PMF.pure true := by
  simp only [hi, ↓reduceIte, dualModeDDHSample, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, sepPred]
  have hc (a b : ℕ) : @decide (∃ x s : ZMod (F.order (d κ)),
      crsOfExponents F (d κ) a b (a * b) = crsOfExponents F (d κ) x s (x * s))
      (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨a, b, rfl⟩
  simp only [hc, PMF.bind_const]

section Separations

variable (F : PrimeOrderGroupFamily) {n : ℕ}

/-- Single-party-query statistical separation for honest `i ∉ C`, unbounded `S`, arbitrary `draw`
and `fuelI` (even `< 3`), and `3 ≤ fuelR z` on `(draw κ).eval.support`. Both `i ∉ C` and
`3 ≤ fuelR z` are sharp (see `dualModeCRS_typedPush_party_fuel_sharpness`). -/
theorem dualModeCRSSep_typedPush_advantage_ge (d : ℕ → F.Desc)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (κ : ℕ) (draw : Computational.Sampler) {fuelR fuelI : List Bool → ℕ}
    (hfuelR : ∀ z ∈ (draw κ).eval.support, 3 ≤ fuelR z) :
    1 - ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ≤
      Game.advantage
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (ucTypedPushSystem (dualModeDDHCRSProtocol F d n)
            (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
            C (dualModeCRSSepEnv F d i) κ) z (fuelR z)).eval)
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (ucTypedPushSystem (dualModeMessyCRSProtocol F d n)
            S C (dualModeCRSSepEnv F d i) κ) z (fuelI z)).eval) := by
  have hR : ((draw κ).eval.bind fun z =>
      (TypedPush.exec (ucTypedPushSystem (dualModeDDHCRSProtocol F d n)
        (dummyAdversary n _ _) C (dualModeCRSSepEnv F d i) κ) z (fuelR z)).eval) = PMF.pure true :=
    (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun z hz =>
      ((eval_run_fcrs_queryParty _ _ C i _ _ κ z (dualModeCRSSepEnv_eq F d i κ z)).2
        (fuelR z) (hfuelR z hz)).2.trans (map_sepPred_ddh F d hi κ)).trans (PMF.bind_const _ _)
  have hZq : ProbOracleComp.IsQueryBounded (dualModeCRSSepEnv F d i κ []) 1 :=
    (dualModeCRSSepEnv_isQueryBounded F d i κ []).of_le fun q => by cases q <;> simp
  have hpull (s : ℕ → ProbComp CRSTriple) :
      ucGame (fcrs n s).toProtocol (crsDummy n) ⟨C, dualModeCRSSepEnv F d i, []⟩ κ =
        (s κ).eval.map (fun crs => sepPred F (d κ) (if i ∈ C then none else some crs)) :=
    (eval_exec_ucTypedPushSystem _ (crsDummy n) C _ κ [] hZq (Machine.isExtQueryBounded_id _)
      (fuel := 5) (by decide)).symm.trans ((eval_run_fcrs_queryParty s _ C i _ _ κ []
        (dualModeCRSSepEnv_eq F d i κ [])).2 5 (by decide)).2
  have hbase := dualModeCRSSep_advantage_ge F d hi (crsDummy n) κ []
  change _ ≤ Game.advantage (ucGame (fcrs n (dualModeDDHSample F d)).toProtocol (crsDummy n) _ κ)
    (ucGame (fcrs n (dualModeMessySample F d)).toProtocol (crsDummy n) _ κ) at hbase
  rw [hpull, hpull, map_sepPred_ddh F d hi κ, Game.advantage_pure_true_left,
    Game.failProbability_eq] at hbase
  have hIle := succProb_bind_queryParty_le (dualModeMessySample F d) S C i
    (dualModeCRSSepEnv F d i) (sepPred F (d κ)) κ draw fuelI (dualModeCRSSepEnv_eq F d i κ)
  rw [hR, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact hbase.trans (tsub_le_tsub_left hIle 1)

/-- Refutes `Game.IndistinguishableWithin` on `TypedPush.ucTypedPushGame` over `ucWithinCalls` (and
hence a fortiori over `ProbOracleComp.IsQueryBounded` via `Game.IndistinguishableWithin.of_within`)
against every unbounded simulator `S` and arbitrary ideal fuel `fuelI`. -/
theorem dualModeCRSSep_typedPush_not_indistinguishableWithin [NeZero n] (d : ℕ → F.Desc)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (fuelR fuelI : ℕ → List Bool → ℕ) (ε : ℕ → ℕ → ℝ≥0)
    (hκ : ∃ κ qZ aux, 1 ≤ qZ ∧ 3 ≤ fuelR κ aux ∧
      ε κ qZ < 1 - ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ)) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (dualModeDDHCRSProtocol F d n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) fuelR)
      (ucTypedPushGame (dualModeMessyCRSProtocol F d n) S fuelI) ucWithinCalls ε := by
  rintro hInd
  obtain ⟨κ, qZ, aux, hq, hfR, hlt⟩ := hκ
  have hbd := hInd κ qZ ⟨∅, dualModeCRSSepEnv F d (0 : Fin n), aux⟩
    ((dualModeCRSSepEnv_isQueryBounded F d 0 κ aux).mono hq)
  dsimp only [ucTypedPushGame, typedPushGame] at hbd
  have hge := dualModeCRSSep_typedPush_advantage_ge F d (Finset.notMem_empty (0 : Fin n)) S κ
    (fun _ => pure aux) (fuelR := fuelR κ) (fuelI := fuelI κ) fun z hz => by
      supp_cases hz
      exact hfR
  simp only [ProbComp.eval_pure, PMF.pure_bind] at hge
  exact (hge.trans hbd).not_gt hlt

/-- Strict-PPT constant-group separation for any `desc : F.Desc`, honest `i ∉ C`, unbounded `S`,
arbitrary `draw` and `fuelI` (even `< 3`), and `3 ≤ fuelR z` on `(draw κ).eval.support`. -/
theorem dualModeZero_typedPush_advantage_ge (desc : F.Desc)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (κ : ℕ) (draw : Computational.Sampler) {fuelR fuelI : List Bool → ℕ}
    (hfuelR : ∀ z ∈ (draw κ).eval.support, 3 ≤ fuelR z) :
    ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ ≤
      Game.advantage
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (ucTypedPushSystem (dualModeDDHCRSProtocol F (fun _ => desc) n)
            (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
            C (dualModeZeroEnv F desc i) κ) z (fuelR z)).eval)
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (ucTypedPushSystem (dualModeMessyCRSProtocol F (fun _ => desc) n)
            S C (dualModeZeroEnv F desc i) κ) z (fuelI z)).eval) := by
  set q := F.order desc
  have hqp : q.Prime := F.prime_order desc
  have : NeZero q := ⟨hqp.ne_zero⟩
  have henc (a : ZMod q) : F.encode desc (a • F.generator desc) = F.encode desc 0 ↔ a = 0 := by
    rw [(F.encode_injective desc).eq_iff, ← zero_smul (ZMod q) (F.generator desc)]
    exact (F.smul_generator_injective desc).eq_iff
  let z0 (x : ZMod q) : Bool := decide (x = 0)
  let u := PMF.uniformOfFintype (ZMod q)
  let pD : Game := (F.sampleExp κ desc).eval.bind fun x => PMF.pure (z0 x)
  let pM : Game := (F.sampleExp κ desc).eval.bind fun x =>
    (F.sampleExp κ desc).eval.bind fun t => PMF.pure (z0 x && z0 t)
  have hddh (x s : ZMod q) : (x = 0 ∧ x * s = 0) ↔ x = 0 := ⟨And.left, fun h => ⟨h, by simp [h]⟩⟩
  have hR : ((draw κ).eval.bind fun z =>
      (TypedPush.exec (ucTypedPushSystem (dualModeDDHCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n _ _) C (dualModeZeroEnv F desc i) κ) z (fuelR z)).eval) = pD :=
    (PMF.bind_congr_on_support _ _ (fun _ => pD) fun z hz => by
      rw [dualModeDDHCRSProtocol, ((eval_run_fcrs_queryParty _ _ C i _ (zeroPred F desc) κ z
        (dualModeZeroEnv_eq F desc i κ z)).2 (fuelR z) (hfuelR z hz)).2]
      simp only [hi, ↓reduceIte, dualModeDDHSample, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, zeroPred, crsOfExponents, henc, hddh, PMF.bind_const,
        pD, z0]).trans (PMF.bind_const _ _)
  let gI := Game.succProbability ((draw κ).eval.bind fun z =>
    (TypedPush.exec (ucTypedPushSystem (dualModeMessyCRSProtocol F (fun _ => desc) n)
      S C (dualModeZeroEnv F desc i) κ) z (fuelI z)).eval)
  have hIle : gI ≤ pM.succProbability :=
    (succProb_bind_queryParty_le (dualModeMessySample F (fun _ => desc)) S C i _
      (zeroPred F desc) κ draw fuelI (dualModeZeroEnv_eq F desc i κ)).trans_eq (by
        simp only [hi, ↓reduceIte, dualModeMessySample, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, zeroPred, crsOfExponents, henc, Bool.decide_and,
          PMF.bind_const, pM, z0])
  have huD : Game.succProbability (u.bind fun x => PMF.pure (z0 x)) = (q : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability, z0, u, PMF.uniformOfFintype_apply, ZMod.card] using
      PMF.bind_pure_decide_eq_apply_true' u 0
  have huM : Game.succProbability (u.bind fun x => u.bind fun t => PMF.pure (z0 x && z0 t)) =
      (q : ℝ≥0)⁻¹ * (q : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability, z0, u, PMF.uniformOfFintype_apply, ZMod.card] using
      PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true u u 0 0
  have hD : (q : ℝ≥0)⁻¹ ≤ pD.succProbability + 1 / (2 : ℝ≥0) ^ κ :=
    huD ▸ tsub_le_iff_left.mp ((le_max_right _ _).trans (by
      simpa only [Game.advantage, NNReal.nnDist_eq] using
        F.advantage_bind_sampleExp_le κ desc fun x => PMF.pure (z0 x)))
  have hM : gI ≤ (q : ℝ≥0)⁻¹ * (q : ℝ≥0)⁻¹ + 2 / (2 : ℝ≥0) ^ κ :=
    hIle.trans (huM ▸ tsub_le_iff_left.mp ((le_max_left _ _).trans (by
      simpa only [Game.advantage, NNReal.nnDist_eq] using
        F.advantage_bind_sampleExp_pair_le κ desc fun x t => PMF.pure (z0 x && z0 t))))
  have hsub : pD.succProbability ≤ (pD.succProbability - gI) + gI := le_tsub_add
  refine tsub_le_iff_right.mpr ?_
  rw [hR, Game.advantage, NNReal.nnDist_eq]
  refine (add_le_add (le_max_left _ _) le_rfl).trans' ?_
  change ((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0) ^ 2 ≤ (pD.succProbability - gI) + 3 / (2 : ℝ≥0) ^ κ
  rw [← NNReal.coe_le_coe] at hD hM hsub ⊢
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one] at hD hM hsub ⊢
  have hqeq : ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 = (q : ℝ)⁻¹ - (q : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
    have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
    rw [Nat.cast_sub hqp.one_le, Nat.cast_one]
    field_simp
  linarith [show (1 : ℝ) / 2 ^ κ + 2 / 2 ^ κ = 3 / 2 ^ κ by ring]

/-- Refutes `Computational.Close` for `dualModeZeroEnv F desc i` on `fun _ => desc` against any
unbounded `S` and `fuelI` whenever `fuelR ≥ 3` on the support of a strict-PPT `draw`. -/
theorem dualModeZero_typedPush_not_close (desc : F.Desc)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hfuelR : ∀ κ, ∀ z ∈ (draw κ).eval.support, 3 ≤ fuelR κ z) :
    ¬ Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (dualModeDDHCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        C (dualModeZeroEnv F desc i) κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem (dualModeMessyCRSProtocol F (fun _ => desc) n)
        S C (dualModeZeroEnv F desc i) κ) z (fuelI κ z)) := by
  intro hclose
  have hpos : (0 : ℝ≥0) < ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 :=
    div_pos (by exact_mod_cast Nat.sub_pos_of_lt (F.prime_order desc).two_le)
      (pow_pos (Nat.cast_pos.mpr (F.prime_order desc).pos) 2)
  have hc := hclose draw hdraw
  dsimp only [Computational.sampled] at hc
  exact not_negligible_const hpos.ne' (negligible_of_le
    (hc.add (negligible_const_div_two_pow 3)) fun κ =>
      tsub_le_iff_right.mp (dualModeZero_typedPush_advantage_ge F desc hi S κ draw (hfuelR κ)))

/-- Exact `fuel = 3` threshold for `dualModeCRSSepEnv` and `dualModeZeroEnv` on both modes against
unbounded `A`, `S`: `fuel < 3` times out (masking both to advantage `0`), `fuel ≥ 3` never times
out, and for `i ∉ C`, `fuel = 2` vs `3` shifts DDH-mode `dualModeCRSSepEnv` by advantage `1`. -/
theorem dualModeCRS_typedPush_party_fuel_sharpness (d : ℕ → F.Desc) (C : Finset (Fin n)) (i : Fin n)
    (A S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) (κ : ℕ) (z : List Bool) :
    let sepR := ucTypedPushSystem (dualModeDDHCRSProtocol F d n) A C (dualModeCRSSepEnv F d i) κ
    let sepI := ucTypedPushSystem (dualModeMessyCRSProtocol F d n) S C (dualModeCRSSepEnv F d i) κ
    let zR := ucTypedPushSystem (dualModeDDHCRSProtocol F d n) A C (dualModeZeroEnv F (d κ) i) κ
    let zI := ucTypedPushSystem (dualModeMessyCRSProtocol F d n) S C (dualModeZeroEnv F (d κ) i) κ
    (∀ fuel < 3, (run sepR z fuel).eval none = 1 ∧ (run sepI z fuel).eval none = 1 ∧
      (run zR z fuel).eval none = 1 ∧ (run zI z fuel).eval none = 1) ∧
    (∀ fuel ≥ 3, (run sepR z fuel).eval none = 0 ∧ (run sepI z fuel).eval none = 0 ∧
      (run zR z fuel).eval none = 0 ∧ (run zI z fuel).eval none = 0) ∧
    (∀ fR < 3, ∀ fI < 3,
      Game.advantage (TypedPush.exec sepR z fR).eval (TypedPush.exec sepI z fI).eval = 0 ∧
      Game.advantage (TypedPush.exec zR z fR).eval (TypedPush.exec zI z fI).eval = 0) ∧
    (i ∉ C → Game.advantage (TypedPush.exec sepR z 2).eval (TypedPush.exec sepR z 3).eval = 1) := by
  intro sepR sepI zR zI
  have hq := fun s M => eval_run_fcrs_queryParty s M C i _ _ κ z (dualModeCRSSepEnv_eq F d i κ z)
  have hz := fun s M => eval_run_fcrs_queryParty s M C i _ _ κ z (dualModeZeroEnv_eq F (d κ) i κ z)
  obtain ⟨sR1, sR2⟩ := hq (dualModeDDHSample F d) A
  obtain ⟨sI1, sI2⟩ := hq (dualModeMessySample F d) S
  obtain ⟨zR1, zR2⟩ := hz (dualModeDDHSample F d) A
  obtain ⟨zI1, zI2⟩ := hz (dualModeMessySample F d) S
  refine ⟨fun f hf => ⟨sR1 f hf, sI1 f hf, zR1 f hf, zI1 f hf⟩,
    fun f hf => ⟨(sR2 f hf).1, (sI2 f hf).1, (zR2 f hf).1, (zI2 f hf).1⟩,
    fun fR hfR fI hfI => ?_, fun hi => ?_⟩
  · rw [eval_exec_eq_pure_false_of_none_eq_one sepR z (sR1 fR hfR),
      eval_exec_eq_pure_false_of_none_eq_one sepI z (sI1 fI hfI),
      eval_exec_eq_pure_false_of_none_eq_one zR z (zR1 fR hfR),
      eval_exec_eq_pure_false_of_none_eq_one zI z (zI1 fI hfI), Game.advantage_self]
    exact ⟨rfl, rfl⟩
  · rw [eval_exec_eq_pure_false_of_none_eq_one sepR z (sR1 2 (by decide)),
      show (TypedPush.exec sepR z 3).eval = PMF.pure true from
        (sR2 3 le_rfl).2.trans (map_sepPred_ddh F d hi κ),
      Game.advantage_pure_of_ne (by decide)]

end Separations

/-! ### 5. Exact single-step `ucPullBridgeFuel` sharpness and truncation separations -/

private abbrev crsProbe (n : ℕ) : CRSEnv n := pushProbeEnv (.inr ())

private theorem isQueryBounded_probeEnv (n κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (crsProbe n κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem isExtQueryBounded_probeEnv (n κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (crsProbe n κ z) 1 :=
  (isQueryBounded_probeEnv n κ z).of_le fun q => by cases q <;> simp

private theorem eval_run_pushProbeEnv_bounds {n : ℕ}
    (π : Protocol n Unit CRSTriple Unit CRSTriple) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    let sys := ucTypedPushSystem π (crsDummy n) C (crsProbe n) κ
    (∀ fuel < 5, (run sys z fuel).eval none = 1) ∧
      (∀ fuel ≥ 5, (run sys z fuel).eval none = 0 ∧
        (TypedPush.exec sys z fuel).eval = PMF.pure true) := by
  intro sys
  have h4 : (run sys z 4).eval = PMF.pure none :=
    eval_run_typedPush_pushProbeEnv_four π C (.inr ()) κ z
  refine ⟨fun fl hf => le_antisymm (PMF.coe_le_one _ none)
      ((by simp [h4] : (run sys z 4).eval none = 1) ▸
        eval_run_none_antitone sys z (Nat.lt_succ_iff.mp hf)), fun fl hf => ?_⟩
  have h5 : (run sys z fl).eval = PMF.pure (some true) :=
    eval_run_typedPush_pushProbeEnv_five π C (.inr ()) κ z hf
  exact ⟨by simp [h5], by simp [eval_exec, h5]⟩

private theorem tests_probeEnv (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    (dualModeCRSExecCutSource n (dualModeCRSRoutedNetPort n)).Tests
      (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
      (crsDummy n) C (crsProbe n) := by
  let iface := WordInterface.exec (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
  let q₀ : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit := .inr (.inr ())
  have hq := IsOraclePPTOn.iff_encoded.mpr (iface.isOraclePPTOn_lowerWith_query
    (query := fun _ : EnvParam => q₀) (limit := EnvParam.replyBound)
    (.const _) (.const _) (by fun_prop))
  have hppt : (crsProbe n).IsPPT
      (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n) :=
    (hq.map (ComputableInPolyTime.const (encOut := encBool) true)).congr fun _ _ o s => by
      apply congrArg (fun p => ProbOracleComp.runWith o p s)
      simp only [crsProbe, pushProbeEnv, queryAdv, map_eq_bind_pure_comp, Function.comp_def,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, q₀, iface]
  refine ⟨hppt, fun _ => (iface.request q₀).length + 1, .const _, fun _ _ => ?_⟩
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query (cost := iface.requestCost) (Sum.inr q₀))).mono
      (by simp [WordInterface.requestCost])

/-- Exact `ucPullBridgeFuel 1 1 = 5` sharpness on `TypedPush.pushProbeEnv (.inr ())` with
`dummyAdversary` on both modes (extending `eval_run_typedPush_pushProbeEnv_four` and
`eval_run_typedPush_pushProbeEnv_five` to all `fuel < 5` and asymmetric push-vs-push pairs): `< 5`
times out, `≥ 5` decides `true`, `fuel = 4` vs `UC.exec` has advantage `1`, and any asymmetric pair
straddling `5` has advantage `1`. -/
theorem dualModeCRS_typedPush_fuel_sharpness (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)
    let Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit)
        (RoutedNetR CRSTriple CRSTriple) := pushProbeEnv (.inr ())
    let SR := ucTypedPushSystem (dualModeDDHCRSProtocol F d n) D C Z κ
    let SI := ucTypedPushSystem (dualModeMessyCRSProtocol F d n) D C Z κ
    ProbOracleComp.IsQueryBounded (Z κ z) 1 ∧
      (∀ fuel < 5, (run SR z fuel).eval none = 1 ∧ (run SI z fuel).eval none = 1) ∧
      (∀ fuel ≥ 5, (run SR z fuel).eval none = 0 ∧ (run SI z fuel).eval none = 0 ∧
        (TypedPush.exec SR z fuel).eval = PMF.pure true ∧
        (TypedPush.exec SI z fuel).eval = PMF.pure true) ∧
      Game.advantage (TypedPush.exec SR z 4).eval
        (exec (dualModeDDHCRSProtocol F d n) D C Z κ z).eval = 1 ∧
      Game.advantage (TypedPush.exec SI z 4).eval
        (exec (dualModeMessyCRSProtocol F d n) D C Z κ z).eval = 1 ∧
      (∀ fR fI, (fR < 5 ∧ 5 ≤ fI) ∨ (5 ≤ fR ∧ fI < 5) →
        Game.advantage (TypedPush.exec SR z fR).eval (TypedPush.exec SI z fI).eval = 1) := by
  intro D Z SR SI
  obtain ⟨hRlt, hRge⟩ := eval_run_pushProbeEnv_bounds (dualModeDDHCRSProtocol F d n) C κ z
  obtain ⟨hIlt, hIge⟩ := eval_run_pushProbeEnv_bounds (dualModeMessyCRSProtocol F d n) C κ z
  refine ⟨isExtQueryBounded_probeEnv n κ z, fun fl hf => ⟨hRlt fl hf, hIlt fl hf⟩,
    fun fl hf => ⟨(hRge fl hf).1, (hIge fl hf).1, (hRge fl hf).2, (hIge fl hf).2⟩, ?_, ?_, ?_⟩
  · rw [eval_exec_eq_pure_false_of_none_eq_one SR z (hRlt 4 (by decide)),
      eval_exec_pushProbeEnv, Game.advantage_pure_of_ne (by decide)]
  · rw [eval_exec_eq_pure_false_of_none_eq_one SI z (hIlt 4 (by decide)),
      eval_exec_pushProbeEnv, Game.advantage_pure_of_ne (by decide)]
  · rintro fR fI (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [eval_exec_eq_pure_false_of_none_eq_one SR z (hRlt fR h1), (hIge fI h2).2,
        Game.advantage_pure_of_ne (by decide)]
    · rw [(hRge fR h1).2, eval_exec_eq_pure_false_of_none_eq_one SI z (hIlt fI h2),
        Game.advantage_pure_of_ne (by decide)]

/-- Asymptotic truncation separation: `TypedPush.pushProbeEnv (.inr ())` is admitted by
`dualModeCRSExecCutSource` against `dummyAdversary`, yet for any strict-PPT `draw`, whenever one
side stays `< 5` and the other `≥ 5` on `(draw κ).eval.support` at each `κ`, sampled advantage is
`1` at every `κ` and `Computational.Close` fails unconditionally. -/
theorem dualModeCRS_typedPush_not_close_of_fuel_lt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] (C : Finset (Fin n))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hfuel : ∀ κ, (∀ z ∈ (draw κ).eval.support, fuelR κ z < 5 ∧ 5 ≤ fuelI κ z) ∨
      (∀ z ∈ (draw κ).eval.support, 5 ≤ fuelR κ z ∧ fuelI κ z < 5)) :
    let D := dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)
    let Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit)
        (RoutedNetR CRSTriple CRSTriple) := pushProbeEnv (.inr ())
    let runR : Computational.Run := fun κ z =>
      TypedPush.exec (ucTypedPushSystem (dualModeDDHCRSProtocol F d n) D C Z κ) z (fuelR κ z)
    let runI : Computational.Run := fun κ z =>
      TypedPush.exec (ucTypedPushSystem (dualModeMessyCRSProtocol F d n) D C Z κ) z (fuelI κ z)
    (dualModeCRSExecCutSource n (dualModeCRSRoutedNetPort n)).Tests
        (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n) D C Z ∧
      (∀ κ, Game.advantage (Computational.sampled runR draw κ)
        (Computational.sampled runI draw κ) = 1) ∧
      ¬ Computational.Close runR runI := by
  intro D Z runR runI
  have hadv (κ : ℕ) : Game.advantage (Computational.sampled runR draw κ)
      (Computational.sampled runI draw κ) = 1 := by
    have hbind (r : Computational.Run) (b : Bool)
        (hb : ∀ z ∈ (draw κ).eval.support, (r κ z).eval = PMF.pure b) :
        Computational.sampled r draw κ = PMF.pure b :=
      (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) hb).trans (PMF.bind_const _ _)
    have hR (z) := eval_run_pushProbeEnv_bounds (dualModeDDHCRSProtocol F d n) C κ z
    have hI (z) := eval_run_pushProbeEnv_bounds (dualModeMessyCRSProtocol F d n) C κ z
    rcases hfuel κ with h | h
    · rw [hbind runR false fun z hz =>
          eval_exec_eq_pure_false_of_none_eq_one _ z ((hR z).1 _ (h z hz).1),
        hbind runI true fun z hz => ((hI z).2 _ (h z hz).2).2,
        Game.advantage_pure_of_ne (by decide)]
    · rw [hbind runR true fun z hz => ((hR z).2 _ (h z hz).1).2,
        hbind runI false fun z hz =>
          eval_exec_eq_pure_false_of_none_eq_one _ z ((hI z).1 _ (h z hz).2),
        Game.advantage_pure_of_ne (by decide)]
  exact ⟨tests_probeEnv n C, hadv, fun hc =>
    not_negligible_const one_ne_zero (by simpa only [hadv] using hc draw hdraw)⟩

/-! ### 6. Closed non-vacuous inline witnesses -/

private def demoSchnorrDesc : SchnorrGroup.Desc :=
  ⟨7, 3, 2, by decide, by decide, by decide, by decide, by decide⟩
private noncomputable abbrev demoD : ℕ → schnorrGroups.Desc := fun _ => demoSchnorrDesc

/-- Closed `schnorrGroups` witness (`p = 7, q = 3, g = 2`, `n = 2`, `C = {0}`): strict eager-init
budget improvement, exact-uniform `CloseTo` at `fuel = 2`, and `IsPPT` at `fuel = 5`. -/
private example :
    let Z := crsProbe 2
    let L := fun κ => 2 * (κ + (encNat (schnorrGroups.order (demoD κ))).length)
    let πR := dualModeDDHCRSProtocol schnorrGroups demoD 2
    (∀ κ z, (run (ucTypedPushSystem πR (crsDummy 2) {0} Z κ) z 5).IsQueryBounded
          (1 + L κ + 5 * max 1 1) ∧ 1 + L κ + 5 * max 1 1 < 1 + L κ + 5 * max 1 (max 1 (L κ))) ∧
      (∀ κ z, CloseTo ((dualModeDDHUniform schnorrGroups (demoD κ)).bind fun crs =>
          (run (ucTypedPushSystem (fcrs 2 (fun _ => pure crs)).toProtocol
            (crsDummy 2) {0} Z κ) z 2).eval)
        (run (ucTypedPushSystem πR (crsDummy 2) {0} Z κ) z 2).eval (2 / (2 : ℝ≥0) ^ κ : ℝ≥0)) ∧
      IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem πR (crsDummy 2) {0} Z κ) z 5 := by
  intro Z L πR
  have hlen : 1 ≤ (encNat (schnorrGroups.order demoSchnorrDesc)).length := by decide
  have hZsrc := dualModeCRSSource_tests_of_execCutSource 2 (dualModeCRSRoutedNetPort 2)
    (Adversary.isPPT_dummyAdversary 2 _) {0} (tests_probeEnv 2 {0})
  refine ⟨fun κ z => ⟨isQueryBounded_run_dualModeDDHCRS_typedPush schnorrGroups demoD (crsDummy 2)
      {0} Z (Machine.isBounded_id _) (isQueryBounded_probeEnv 2 κ z) 5, by
        dsimp only [L, demoD]
        omega⟩,
    fun κ z => closeTo_run_dualModeDDHCRS_typedPush_uniform schnorrGroups demoD {0} _ _ κ z 2,
    (isPPT_exec_dualModeDDHCRS_execCut schnorrGroups (.const demoSchnorrDesc) _
      (Adversary.isPPT_dummyAdversary 2 _) {0} hZsrc).congr fun κ z =>
      (eval_exec_ucTypedPushSystem _ (crsDummy 2) {0} Z κ z (isExtQueryBounded_probeEnv 2 κ z)
        (Machine.isExtQueryBounded_id _) (by decide)).symm⟩

/-- Closed `schnorrGroups` witness (`n = 2`, `C = {0}`, `BitString.sampleList`): `fuel = 4` vs
`UC.exec` has advantage `1` on both modes; alternating `(4, 5)` / `(5, 4)` refutes `Close`. -/
private example :
    let Z := crsProbe 2
    let πR := dualModeDDHCRSProtocol schnorrGroups demoD 2
    let πI := dualModeMessyCRSProtocol schnorrGroups demoD 2
    let rR : Computational.Run := fun κ z =>
      TypedPush.exec (ucTypedPushSystem πR (crsDummy 2) {0} Z κ) z (if κ % 2 = 0 then 4 else 5)
    let rI : Computational.Run := fun κ z =>
      TypedPush.exec (ucTypedPushSystem πI (crsDummy 2) {0} Z κ) z (if κ % 2 = 0 then 5 else 4)
    (∀ κ z, Game.advantage (TypedPush.exec (ucTypedPushSystem πR (crsDummy 2) {0} Z κ) z 4).eval
          (exec πR (crsDummy 2) {0} Z κ z).eval = 1 ∧
        Game.advantage (TypedPush.exec (ucTypedPushSystem πI (crsDummy 2) {0} Z κ) z 4).eval
          (exec πI (crsDummy 2) {0} Z κ z).eval = 1) ∧
      (∀ κ, Game.advantage (Computational.sampled rR BitString.sampleList κ)
        (Computational.sampled rI BitString.sampleList κ) = 1) ∧
      ¬ Computational.Close rR rI := by
  intro Z πR πI rR rI
  obtain ⟨_, hadv, hnc⟩ := dualModeCRS_typedPush_not_close_of_fuel_lt schnorrGroups demoD
    ({0} : Finset (Fin 2)) isPPTOn_sampleList
    (fuelR := fun κ _ => if κ % 2 = 0 then 4 else 5)
    (fuelI := fun κ _ => if κ % 2 = 0 then 5 else 4) fun κ => by
      by_cases h : κ % 2 = 0 <;> simp [h]
  refine ⟨fun κ z => ?_, hadv, hnc⟩
  obtain ⟨_, _, _, hR, hI, _⟩ := dualModeCRS_typedPush_fuel_sharpness schnorrGroups demoD 2 {0} κ z
  exact ⟨hR, hI⟩

/-- Closed `schnorrGroups` witness (`q = 3`, `n = 2`, unbounded `S`, `BitString.sampleList`):
refutes external-query `IndistinguishableWithin` at `1 / 2` (`C = ∅, κ = 3`), and at `C = {1}`
masks `dualModeCRSSepEnv` at `fuel = 2` and refutes `Close` for `dualModeZeroEnv` at `(3, 0)`. -/
private example (S : CRSAdv 2) :
    let πR := dualModeDDHCRSProtocol schnorrGroups demoD 2
    let πI := dualModeMessyCRSProtocol schnorrGroups demoD 2
    let Zs := dualModeCRSSepEnv schnorrGroups demoD 0
    let Z0 := dualModeZeroEnv schnorrGroups demoSchnorrDesc 0
    ¬ Game.IndistinguishableWithin (ucTypedPushGame πR (crsDummy 2) (fun _ _ => 3))
        (ucTypedPushGame πI S (fun _ _ => 0))
        (fun κ qZ test => ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ)
        (fun _ _ => 1 / 2) ∧
      (∀ κ z, Game.advantage (TypedPush.exec (ucTypedPushSystem πR (crsDummy 2) {1} Zs κ) z 2).eval
        (TypedPush.exec (ucTypedPushSystem πI S {1} Zs κ) z 2).eval = 0) ∧
      ¬ Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem πR (crsDummy 2) {1} Z0 κ) z 3)
        (fun κ z => TypedPush.exec (ucTypedPushSystem πI S {1} Z0 κ) z 0) := by
  intro πR πI Zs Z0
  refine ⟨fun hInd => dualModeCRSSep_typedPush_not_indistinguishableWithin schnorrGroups demoD S
      (fun _ _ => 3) (fun _ _ => 0) (fun _ _ => 1 / 2)
      ⟨3, 1, [true], le_rfl, le_rfl, lt_tsub_iff_right.mpr (by
        change (1 / 2 : ℝ≥0) + ((3 : ℝ≥0)⁻¹ + 1 / 2 ^ 3) < 1
        norm_num)⟩
      (hInd.of_within (fun _ q => q) fun _ _ _ hw => hw.of_le fun q => by cases q <;> simp),
    fun κ z => ?_, dualModeZero_typedPush_not_close schnorrGroups demoSchnorrDesc
      (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) S isPPTOn_sampleList
      (fun _ _ _ => le_rfl)⟩
  obtain ⟨_, _, hmask, _⟩ :=
    dualModeCRS_typedPush_party_fuel_sharpness schnorrGroups demoD {1} 0 (crsDummy 2) S κ z
  exact (hmask 2 (by decide) 2 (by decide)).1

end Cslib.Crypto.Protocols.UC
