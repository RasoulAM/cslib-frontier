/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# Unconditional `0`-Error vs. `≥ 1 / 2` Coin-Exposure Separation for Write-Once Adaptive UC

Original library formalization (no cited theorem) extending
`CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage` (`AdaptiveProtocol.withWriteOnce`) and
`CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary` in the statistical, call-bounded,
fixed-`n`-party snapshot adaptive UC port model (#6043, #11047).

Compared with `UCAdaptiveOTPChannel.Separation` (whose erasing-mode security for `bhOTPChannel` is
computational/DDH-based and whose separating environment uses `10` queries + `1` coin draw) and
with the test-only ephemeral-coin witness in the adaptive-storage test suite (which compares
against a bare erasing ideal functionality), this module gives a self-contained `2`-party protocol
pair (`otpReal`, `otpIdeal`) with:

1. **Unconditional `0`-error equality without coin logs:** `adaptiveExec_otpReal_eq_otpIdeal`
   proves identical `adaptiveExec` output laws for every `CorruptionMode`, adversary, and
   environment (via `Machine.eval_run_eq_of_kernel`), yielding exact `0`-error emulation for
   `otpReal.withWriteOnce .erasing` against `otpIdeal.withWriteOnce .erasing`
   (`otpReal_withWriteOnce_erasing_adaptiveEmulatesWithin`). Because `view := ()` reveals nothing
   on corruption, this equality isolates what `withWriteOnce .nonErasing`'s coin log exposes beyond
   `view`.
2. **`4`-query `≥ 1 / 2` separation under `withWriteOnce .nonErasing`:** Against
   `otpIdeal.withWriteOnce .nonErasing` (giving every simulator full write-once tape access), the
   `4`-query environment `otpSepEnv` (using `firstLoggedCoin`) accepts with probability `1` on
   `otpReal.withWriteOnce .nonErasing` (`succProbability_otpSep_real_eq_one`) and at most `1 / 2`
   against every unbounded simulator `S` (`succProbability_otpSep_ideal_le_half`, via
   `Machine.closeEval_runFrom_le_intertwine`), giving distinguishing advantage `≥ 1 / 2`
   (`advantage_otpSep_ge_half`) and refuting `AdaptiveEmulatesWithin` below `1 / 2`
   (`not_adaptiveEmulatesWithin_otpReal_withWriteOnce`).

## Scope

All bounds are in the call-bounded snapshot adaptive port model (#6043, #11047); local computation
is unbounded and budgets count external oracle queries and private `ProbComp.unifFin` draws. No PPT
interactive Turing machine runtime model of [Canetti2020] §7.1.1 is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.otpReal`, `Cslib.Crypto.Protocols.UC.otpIdeal`: `2`-party one-time-pad
  protocol pair (`view := ()`, `memory := .erasing`) isolating coin-log exposure.
* `Cslib.Crypto.Protocols.UC.otpSepEnv`: `4`-query adaptive distinguishing environment reading
  party `1`'s coin log via `firstLoggedCoin`.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveExec_otpReal_eq_otpIdeal`: unconditional equality of
  `adaptiveExec` distributions across all modes, adversaries, and environments.
* `Cslib.Crypto.Protocols.UC.otpReal_withWriteOnce_erasing_adaptiveEmulatesWithin`: `0`-error
  concrete emulation of `otpReal.withWriteOnce .erasing` and `otpIdeal.withWriteOnce .erasing`.
* `Cslib.Crypto.Protocols.UC.otpSepEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_otpSep_real_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_otpSep_ideal_le_half`,
  `Cslib.Crypto.Protocols.UC.advantage_otpSep_ge_half`,
  `Cslib.Crypto.Protocols.UC.not_adaptiveEmulatesWithin_otpReal_withWriteOnce`: `4`-query `≥ 1 / 2`
  advantage lower bound and concrete `AdaptiveEmulatesWithin` impossibility under
  `withWriteOnce .nonErasing`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped ENNReal NNReal

variable {AdvQ AdvR : Type}

/-! ### 1. Protocol pair and unconditional `0`-error kernel equivalence -/

/-- `2`-party `.erasing` protocol isolating what `withWriteOnce .nonErasing`'s coin log exposes
beyond `view`: party `1` draws a uniform pad bit `r` once into shared machine state and party `0`
outputs `xor x r` once and clears `r`. Because `view := ()` reveals nothing on corruption,
`adaptiveExec_otpReal_eq_otpIdeal` holds independently of erasure; only the write-once coin log
exposes `r`. -/
@[expose] def otpReal : AdaptiveProtocol 2 Bool Bool Unit Unit Unit where
  machine _ := {
    State := Bool × Option Bool
    init := pure (false, none)
    handle
      | .inl (⟨0, _⟩, x) => fun s =>
          match s.1, s.2 with
          | false, some r => pure (some (xor x r), (true, none))
          | _, _ => pure (none, s)
      | .inl (⟨1, _⟩, _) => fun s =>
          match s.1, s.2 with
          | false, none => do
              let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
              pure (some true, (false, some (decide (k.val = 0))))
          | _, _ => pure (none, s)
      | .inr () => fun s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

/-- Ideal companion to `otpReal`: party `1` records readiness `(false, true)` without drawing a
coin, and party `0` outputs an input-independent uniform coin bit once. -/
@[expose] def otpIdeal : AdaptiveProtocol 2 Bool Bool Unit Unit Unit where
  machine _ := {
    State := Bool × Bool
    init := pure (false, false)
    handle
      | .inl (⟨0, _⟩, _) => fun s =>
          if !s.1 && s.2 then do
            let k ← ProbOracleComp.sample (ProbComp.unifFin 1)
            pure (some (decide (k.val = 0)), (true, false))
          else pure (none, s)
      | .inl (⟨1, _⟩, _) => fun s =>
          if !s.1 && !s.2 then pure (some true, (false, true))
          else pure (none, s)
      | .inr () => fun s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private noncomputable def unifBit : PMF Bool :=
  (ProbComp.unifFin 1).eval.map fun k => decide (k.val = 0)

private theorem unifBit_map_xor (x : Bool) : unifBit.map (xor x) = unifBit := by
  dsimp only [unifBit]
  rw [PMF.map_comp, ProbComp.eval_unifFin]
  let e : Fin 2 ≃ Fin 2 := if x then Equiv.swap 0 1 else Equiv.refl _
  relabel_uniform e with k
  fin_cases k <;> cases x <;> rfl

private noncomputable def otpStateDist (κ : ℕ) :
    (otpIdeal.machine κ).State → PMF ((otpReal.machine κ).State)
  | (false, false) => PMF.pure (false, none)
  | (false, true) => unifBit.map fun r => (false, some r)
  | (true, _) => PMF.pure (true, none)

private theorem otpHandle_kernel (κ : ℕ) (i : Fin 2) (x : Bool)
    (s₂ : (otpIdeal.machine κ).State) :
    (otpStateDist κ s₂).bind (fun s₁ =>
        closeEval (((otpReal.machine κ).handle (.inl (i, x))).run s₁)) =
      (closeEval (((otpIdeal.machine κ).handle (.inl (i, x))).run s₂)).bind fun y =>
        (otpStateDist κ y.2).map fun s₁ => (y.1, s₁) := by
  rcases s₂ with ⟨_ | _, _ | _⟩ <;> fin_cases i <;>
    simp only [otpStateDist, otpReal, otpIdeal, StateT.run, Bool.not_false, Bool.not_true,
      Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Fin.zero_eta, Fin.isValue, Fin.mk_one]
  case false.false.«1» =>
    uc_norm [unifBit]
  case false.true.«0» =>
    uc_norm
    have hx := congrArg
      (PMF.map fun r : Bool => ((some r, (true, none)) : Option Bool × (Bool × Option Bool)))
      (unifBit_map_xor x)
    simpa only [PMF.map_comp, PMF.map, unifBit, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind] using hx
  all_goals
    uc_norm [otpStateDist, unifBit]

/-- Markov kernel lifting `otpIdeal` router states to `otpReal` router states by sampling the
hidden one-time-pad bit when party `1` is ready and party `0` has not yet run. -/
noncomputable def otpRouterKernel (κ : ℕ)
    (rs₂ : AdaptiveRouterState ((otpIdeal.machine κ).State) Unit 2) :
    PMF (AdaptiveRouterState ((otpReal.machine κ).State) Unit 2) :=
  (otpStateDist κ rs₂.inner).map fun s₁ =>
    { inner := s₁, corrupted := rs₂.corrupted, trace := rs₂.trace }

private theorem otpRouter_party_kernel {γ S₁ S₂ : Type} (κ : ℕ) (i : Fin 2) (x : Bool)
    (s₂ : (otpIdeal.machine κ).State) (wrap : Option Bool → γ)
    (mk₁ : (otpReal.machine κ).State → S₁) (mk₂ : (otpIdeal.machine κ).State → S₂)
    (μ : S₂ → PMF S₁) (hμ : ∀ s₂', μ (mk₂ s₂') = (otpStateDist κ s₂').map mk₁) :
    (otpStateDist κ s₂).bind (fun s₁ => closeEval ((((otpReal.machine κ).handle (.inl (i, x))).run
        s₁) >>= fun res => pure (wrap res.1, mk₁ res.2))) =
      (closeEval ((((otpIdeal.machine κ).handle (.inl (i, x))).run s₂) >>= fun res =>
        pure (wrap res.1, mk₂ res.2))).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁) := by
  have h := congrArg (PMF.map (Prod.map wrap mk₁)) (otpHandle_kernel κ i x s₂)
  simp only [closeEval_bind, closeEval_pure, PMF.bind_bind, PMF.pure_bind]
  simp_rw [hμ]
  simp only [PMF.map, Prod.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] at h ⊢
  exact h

/-- One-step Markov-kernel intertwining between `adaptiveRouter mode otpReal` and
`adaptiveRouter mode otpIdeal` along `otpRouterKernel`. -/
theorem otpRouter_handle_kernel (mode : CorruptionMode) (κ : ℕ) (C₀ : Finset (Fin 2))
    (q : AdaptivePartyQ 2 Bool ⊕ AdaptiveNetQ 2 Bool Unit)
    (rs₂ : AdaptiveRouterState ((otpIdeal.machine κ).State) Unit 2) :
    (otpRouterKernel κ rs₂).bind (fun rs₁ =>
        closeEval (((adaptiveRouter mode otpReal κ C₀).handle q).run rs₁)) =
      (closeEval (((adaptiveRouter mode otpIdeal κ C₀).handle q).run rs₂)).bind fun y =>
        (otpRouterKernel κ y.2).map fun rs₁ => (y.1, rs₁) := by
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | _)
  · refine (PMF.bind_map _ _ _).trans ?_
    dsimp only [adaptiveRouter, StateT.run, Function.comp_def]
    by_cases hi : i ∈ rs₂.corrupted <;> simp only [hi, ↓reduceIte]
    · uc_norm [otpRouterKernel]
    · dsimp only [AdaptiveProtocol.recordSnapshot, otpReal, otpIdeal]
      exact otpRouter_party_kernel κ i x rs₂.inner id
        (fun s₁ => ⟨s₁, rs₂.corrupted, fun j => rs₂.trace j ++ [()]⟩)
        (fun s₂ => ⟨s₂, rs₂.corrupted, fun j => rs₂.trace j ++ [()]⟩)
        (otpRouterKernel κ) fun _ => rfl
  · uc_norm [adaptiveRouter, StateT.run, otpRouterKernel]
  · refine (PMF.bind_map _ _ _).trans ?_
    dsimp only [adaptiveRouter, StateT.run, Function.comp_def]
    by_cases hi : i ∈ rs₂.corrupted <;> simp only [hi, ↓reduceIte]
    · dsimp only [AdaptiveProtocol.recordSnapshot, otpReal, otpIdeal]
      exact otpRouter_party_kernel κ i x rs₂.inner AdaptiveNetR.party
        (fun s₁ => ⟨s₁, rs₂.corrupted, fun j => rs₂.trace j ++ [()]⟩)
        (fun s₂ => ⟨s₂, rs₂.corrupted, fun j => rs₂.trace j ++ [()]⟩)
        (otpRouterKernel κ) fun _ => rfl
    · uc_norm [otpRouterKernel]
  · refine (PMF.bind_map _ _ _).trans ?_
    dsimp only [adaptiveRouter, StateT.run, Function.comp_def, AdaptiveProtocol.corruptionReport,
      otpReal, otpIdeal]
    cases mode <;> by_cases hi : i ∈ rs₂.corrupted <;>
      simp only [hi, ↓reduceIte] <;> uc_norm [otpRouterKernel]
  · uc_norm [adaptiveRouter, StateT.run, otpRouterKernel, otpReal, otpIdeal,
      AdaptiveProtocol.recordSnapshot]

/-- `otpRouterKernel` maps `otpIdeal`'s initial router distribution to `otpReal`'s. -/
theorem otpRouter_init_kernel (mode : CorruptionMode) (κ : ℕ) (C₀ : Finset (Fin 2)) :
    (adaptiveRouter mode otpReal κ C₀).init.eval =
      (adaptiveRouter mode otpIdeal κ C₀).init.eval.bind (otpRouterKernel κ) := by
  have hfold : ∀ {α : Type} (l : List (Fin 2)) (a : α),
      List.foldl (fun acc (_ : Fin 2) => acc) a l = a := fun l a => by
    induction l generalizing a <;> simp [*]
  have hR : (adaptiveRouter mode otpReal κ C₀).init.eval =
      PMF.pure (⟨((false, none) : (otpReal.machine κ).State), C₀, fun _ => [()]⟩ :
        AdaptiveRouterState (otpReal.machine κ).State Unit 2) := by
    simp [adaptiveRouter, otpReal, AdaptiveProtocol.applyInitialCorruptions, List.finRange, hfold]
  have hI : (adaptiveRouter mode otpIdeal κ C₀).init.eval =
      PMF.pure (⟨((false, false) : (otpIdeal.machine κ).State), C₀, fun _ => [()]⟩ :
        AdaptiveRouterState (otpIdeal.machine κ).State Unit 2) := by
    simp [adaptiveRouter, otpIdeal, AdaptiveProtocol.applyInitialCorruptions, List.finRange, hfold]
  rw [hR, hI]
  exact Eq.trans (by
    dsimp only [otpRouterKernel, otpStateDist]
    exact (PMF.pure_map (fun s₁ : (otpReal.machine κ).State =>
      ({ inner := s₁, corrupted := C₀, trace := fun _ => [()] } :
        AdaptiveRouterState (otpReal.machine κ).State Unit 2)) (false, none)).symm)
    (PMF.pure_bind _ _).symm

private theorem adaptiveExecMachine_init_unit (mode : CorruptionMode)
    (P : AdaptiveProtocol 2 Bool Bool Unit Unit Unit)
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR) (κ : ℕ)
    {s₀ : (P.machine κ).State} (hinit : (P.machine κ).init = pure s₀)
    (hcor : ∀ i s, P.onCorrupt κ i s = s) :
    (adaptiveExecMachine mode P A κ).init.eval =
      (A.machine κ).init.eval.map fun sA =>
        ((sA, ⟨s₀, A.initial κ, fun _ => [()]⟩) : (adaptiveExecMachine mode P A κ).State) := by
  have hfold : ∀ (l : List (Fin 2)) (acc : (P.machine κ).State),
      List.foldl (fun s i => if i ∈ A.initial κ then P.onCorrupt κ i s else s) acc l = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons _ _ ih => intro acc; simp [hcor]
  simp [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
    adaptiveRouter, hinit, AdaptiveProtocol.applyInitialCorruptions, hfold]

/-- `otpReal` and `otpIdeal` induce identical `adaptiveExec` distributions for every mode,
adversary, environment, `κ`, and `z` (proved via `Machine.eval_run_eq_of_kernel`). -/
theorem adaptiveExec_otpReal_eq_otpIdeal (mode : CorruptionMode)
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 Bool Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode otpReal A Z κ z).eval = (adaptiveExec mode otpIdeal A Z κ z).eval := by
  let μ : (adaptiveExecMachine mode otpIdeal A κ).State →
      PMF (adaptiveExecMachine mode otpReal A κ).State :=
    fun ⟨sA, rs₂⟩ => (otpRouterKernel κ rs₂).map (sA, ·)
  refine Machine.eval_run_eq_of_kernel (adaptiveExecMachine mode otpReal A κ)
    (adaptiveExecMachine mode otpIdeal A κ) (fun _ => True) μ ?_ (fun _ _ _ _ _ => trivial)
    ?_ (fun _ _ => trivial) (Z κ z)
  · intro q ⟨sA, rs₂⟩ _
    have hconst {γ : Type} (c : γ) :
        (otpStateDist κ rs₂.inner).bind (fun s₁ =>
            closeEval (pure (c, (sA, ⟨s₁, rs₂.corrupted, rs₂.trace⟩)))) =
          (closeEval (pure (c, (sA, rs₂)))).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁) := by
      simp only [closeEval_pure]
      refine Eq.trans ?_ (PMF.pure_bind _ _).symm
      dsimp only [μ, otpRouterKernel]
      exact (PMF.map_comp _ _ _).symm.trans (congrArg (PMF.map _) (PMF.map_comp _ _ _).symm)
    rcases q with (⟨i, x⟩ | _) | a
    · refine ((PMF.bind_map _ _ _).trans (PMF.bind_map _ _ _)).trans ?_
      have hL := congrArg (PMF.bind (otpStateDist κ rs₂.inner)) (funext fun s₁ =>
        congrArg closeEval (adaptiveExecMachine_handle_inl_party mode otpReal A κ i x sA
          ⟨s₁, rs₂.corrupted, rs₂.trace⟩))
      have hR := congrArg (fun p => (closeEval p).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
        (adaptiveExecMachine_handle_inl_party mode otpIdeal A κ i x sA rs₂)
      refine hL.trans (Eq.trans ?_ hR.symm)
      by_cases hi : i ∈ rs₂.corrupted <;> simp only [hi, ↓reduceIte]
      · exact hconst none
      · dsimp only [AdaptiveProtocol.recordSnapshot, otpReal, otpIdeal]
        exact otpRouter_party_kernel κ i x rs₂.inner id
          (fun s₁ => (sA, ⟨s₁, rs₂.corrupted, fun j => rs₂.trace j ++ [()]⟩))
          (fun s₂ => (sA, ⟨s₂, rs₂.corrupted, fun j => rs₂.trace j ++ [()]⟩))
          μ fun _ => PMF.map_comp _ _ _
    · refine ((PMF.bind_map _ _ _).trans (PMF.bind_map _ _ _)).trans ?_
      have hL := congrArg (PMF.bind (otpStateDist κ rs₂.inner)) (funext fun s₁ =>
        congrArg closeEval (adaptiveExecMachine_handle_inl_status mode otpReal A κ sA
          ⟨s₁, rs₂.corrupted, rs₂.trace⟩))
      have hR := congrArg (fun p => (closeEval p).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
        (adaptiveExecMachine_handle_inl_status mode otpIdeal A κ sA rs₂)
      exact hL.trans ((hconst rs₂.corrupted).trans hR.symm)
    · have hk := congrArg (PMF.map (Equiv.prodAssoc _ _ _))
        (Machine.closeEval_runFrom_kernel (adaptiveRouter mode otpReal κ (A.initial κ))
          (adaptiveRouter mode otpIdeal κ (A.initial κ)) (fun _ => True) (otpRouterKernel κ)
          (fun q' rs' _ => otpRouter_handle_kernel mode κ (A.initial κ) q' rs')
          (fun _ _ _ _ _ => trivial) (liftAdaptiveNet (((A.machine κ).handle a).run sA)) rs₂
          trivial)
      refine (PMF.bind_map _ _ _).trans ?_
      have hL := congrArg (PMF.bind (otpRouterKernel κ rs₂)) (funext fun rs₁ =>
        Machine.closeEval_comp_handle (liftAdaptiveAdversary (A.machine κ))
          (adaptiveRouter mode otpReal κ (A.initial κ)) (.inr a) sA rs₁)
      have hR := congrArg (fun p => p.bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
        (Machine.closeEval_comp_handle (liftAdaptiveAdversary (A.machine κ))
          (adaptiveRouter mode otpIdeal κ (A.initial κ)) (.inr a) sA rs₂)
      refine hL.trans (Eq.trans ?_ hR.symm)
      refine (((PMF.map_bind _ _ _).symm.trans hk).trans (PMF.map_bind _ _ _)).trans
        ((congrArg (PMF.bind _) (funext fun ⟨⟨r, sA'⟩, rs'⟩ => ?_)).trans
          (PMF.bind_map _ _ _).symm)
      dsimp only [μ, Function.comp, Equiv.prodAssoc, Equiv.coe_fn_mk]
      exact (PMF.map_comp _ _ _).trans
        (PMF.map_comp (fun x => (sA', x)) (otpRouterKernel κ rs') (fun s₁ => (r, s₁))).symm
  · rw [adaptiveExecMachine_init_unit mode otpReal A κ rfl (fun _ _ => rfl),
      adaptiveExecMachine_init_unit mode otpIdeal A κ rfl (fun _ _ => rfl)]
    uc_norm [μ, otpRouterKernel, otpStateDist]

/-- Unconditional `0`-error concrete emulation of `otpReal.withWriteOnce .erasing` and
`otpIdeal.withWriteOnce .erasing` across all modes and polynomial budgets. -/
theorem otpReal_withWriteOnce_erasing_adaptiveEmulatesWithin (mode : CorruptionMode) :
    AdaptiveEmulatesWithin mode (otpReal.withWriteOnce .erasing)
      (otpIdeal.withWriteOnce .erasing) Polynomial.X (fun _ _ _ => 0) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, fun κ => by simp, fun Z _ _ κ z => ?_⟩
  have heq : (adaptiveExec mode (otpReal.withWriteOnce .erasing) A Z κ z).eval =
      (adaptiveExec mode (otpIdeal.withWriteOnce .erasing) A Z κ z).eval := by
    rw [adaptiveExec_withWriteOnce_erasing_eq mode otpReal rfl,
      adaptiveExec_withWriteOnce_erasing_eq mode otpIdeal rfl]
    exact adaptiveExec_otpReal_eq_otpIdeal mode (mapNetRAdversary liftWriteOnceErasingNetR A) Z κ z
  rw [adaptiveAdvantage, heq, Game.advantage_self]

/-! ### 2. `4`-query `≥ 1 / 2` coin-exposure separation under `withWriteOnce .nonErasing` -/

/-- `4`-query separating adaptive environment against `withWriteOnce .nonErasing`: initializes
party `1`, runs party `0` on input `false`, corrupts party `1`, checks `0 ∉ status`, and checks
whether party `1`'s first logged coin (`firstLoggedCoin`) matches party `0`'s output bit. -/
@[expose] def otpSepEnv : AdaptiveEnvironment 2 Bool Bool
    (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 1 false))
    let out₀ ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 0 false))
    let r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) ←
      ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1))
    let cor : Finset (Fin 2) ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool)))
    return out₀.elim false fun c =>
      match r₁ with
      | .corrupt (some rep₁) =>
          decide ((0 : Fin 2) ∉ cor) &&
            (firstLoggedCoin rep₁.current.tape == some (if c then 0 else 1))
      | _ => false

/-- `otpSepEnv κ z` makes at most `4` calls (`4` oracle queries, `0` private coins). -/
theorem otpSepEnv_isQueryBounded {κ qZ : ℕ} {z : List Bool} (hq : 4 ≤ qZ) :
    OracleComp.IsQueryBounded (otpSepEnv κ z) qZ := by
  dsimp only [otpSepEnv]
  refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono hq

/-- Under `withWriteOnce .nonErasing` and the adaptive dummy adversary `(∅)`, `otpReal` triggers
`otpSepEnv` with probability `1`. -/
theorem succProbability_otpSep_real_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability (adaptiveExec .adaptive (otpReal.withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) otpSepEnv κ z).eval = 1 := by
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [otpSepEnv]
  let R := adaptiveRouter .adaptive (otpReal.withWriteOnce .nonErasing) κ ∅
  have hinit : R.init.eval =
      PMF.pure ⟨⟨(false, none), fun _ => []⟩, ∅, fun _ => [⟨(), some []⟩]⟩ := by
    simp [R, adaptiveRouter, AdaptiveProtocol.withWriteOnce, otpReal,
      AdaptiveProtocol.applyInitialCorruptions, List.finRange]
  rw [hinit, Game.succProbability_eq_one_iff]
  refine (PMF.pure_bind _ _).trans ?_
  have hq1 := congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom_query_bind R
    (Sum.inl (AdaptivePartyQ.party 1 false)) (fun _ =>
      ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 0 false)) >>= fun out₀ =>
      ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1)) >>= fun r₁ =>
      ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool))) >>=
      fun (cor : Finset (Fin 2)) => pure (out₀.elim false fun c =>
        match r₁ with
        | .corrupt (some rep₁) =>
            decide ((0 : Fin 2) ∉ cor) &&
              (firstLoggedCoin rep₁.current.tape == some (if c then 0 else 1))
        | _ => false))
    ⟨⟨(false, none), fun _ => []⟩, ∅, fun _ => [⟨(), some []⟩]⟩)
  refine hq1.trans ((PMF.map_bind _ _ _).trans ?_)
  have h1 : closeEval ((R.handle (Sum.inl (AdaptivePartyQ.party 1 false))).run
      ⟨⟨(false, none), fun _ => []⟩, ∅, fun _ => [⟨(), some []⟩]⟩) =
      (ProbComp.unifFin 1).eval.map fun k =>
        (some true, ⟨⟨(false, some (decide (k.val = 0))), fun j => if j = 1 then
          [{ input := false, output := some true, coins := [⟨1, k⟩], postView := () }]
          else []⟩, ∅, fun j => [⟨(), some []⟩, ⟨(), some (if j = 1 then
            [{ input := false, output := some true, coins := [⟨1, k⟩], postView := () }]
            else [])⟩]⟩) := by
    dsimp only [R, adaptiveRouter, AdaptiveProtocol.withWriteOnce, otpReal, recordCoins,
      AdaptiveProtocol.recordSnapshot, StateT.run]
    rw [map_eq_pure_bind, recordCoinsFrom_bind, recordCoinsFrom_sample_unifFin, bind_map_left]
    simp only [recordCoinsFrom_pure, ProbComp.eval_unifFin]
    rfl
  rw [h1]
  refine (PMF.bind_map _ _ _).trans ?_
  drop_uniform with k
  dsimp only [Function.comp]
  uc_norm [R, adaptiveRouter, AdaptiveProtocol.withWriteOnce, otpReal, recordCoins,
    AdaptiveProtocol.recordSnapshot, StateT.run, Finset.notMem_empty, ↓reduceIte,
    recordCoinsFrom_pure, AdaptiveProtocol.corruptionReport, firstLoggedCoin]
  fin_cases k <;> simp

private abbrev OtpIdealRS : Type :=
  AdaptiveRouterState (WriteOnceState (Bool × Bool) Bool Bool Unit 2)
    (WriteOnceView Bool Bool Unit) 2

private abbrev OtpNetR : Type :=
  AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)

private abbrev OtpIdealSpec :=
  adaptiveProtocolSpec 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)

private def OtpHideZeroRel (a₁ a₂ : OtpIdealRS) : Prop :=
  a₁.corrupted = a₂.corrupted ∧ a₁.inner.inner = a₂.inner.inner ∧
    a₁.inner.tapes 1 = a₂.inner.tapes 1 ∧ a₁.trace 1 = a₂.trace 1

private theorem otpIdeal_hideZero_router_le (κ : ℕ) (C₀ : Finset (Fin 2)) {γ : Type}
    (p : ProbOracleComp
      (adaptiveProtocolSpec 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)) γ)
    (a₁ a₂ : OtpIdealRS) (hR : OtpHideZeroRel a₁ a₂)
    (f : γ × OtpIdealRS → ProbOracleComp OracleSpec.empty Bool)
    (hfg : ∀ x s₁ s₂, OtpHideZeroRel s₁ s₂ →
      closeEval (f (x, s₁)) true ≤ closeEval (f (x, s₂)) true)
    (htrap : ∀ x s₁, (0 : Fin 2) ∈ s₁.corrupted → closeEval (f (x, s₁)) true = 0) :
    let R := adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ C₀
    closeEval (R.runFrom p a₁ >>= f) true ≤ closeEval (R.runFrom p a₂ >>= f) true := by
  intro R
  let Pwo := otpIdeal.withWriteOnce .nonErasing
  refine Machine.closeEval_runFrom_le_intertwine R R (fun _ => True) OtpHideZeroRel
    (fun s => (0 : Fin 2) ∈ s.corrupted) p
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) a₁ a₂ hR f f true hfg
    htrap (fun q s₁ {z} _ h0 hz =>
      (mem_support_closeEval_adaptiveRouter_withWriteOnce_tapePrefix .adaptive otpIdeal .nonErasing
        κ C₀ (.query q) s₁ (x := z) (Machine.runFrom_query R q s₁ ▸ hz)).2 h0)
    fun q s₁ s₂ k₁ k₂ _ ⟨hcor, hinn, ht1, htr1⟩ hcont htrap_k => ?_
  have hparty {δ : Type} (wrap : Option Bool → δ) (i : Fin 2) (x : Bool)
      (c₁ c₂ : δ × OtpIdealRS → ProbOracleComp OracleSpec.empty Bool)
      (hc : ∀ out t₁ t₂, OtpHideZeroRel t₁ t₂ →
        closeEval (c₁ (wrap out, t₁)) true ≤ closeEval (c₂ (wrap out, t₂)) true) :
      let run (s : OtpIdealRS) := ((Pwo.machine κ).handle (.inl (i, x))).run s.inner >>=
        fun res => pure (wrap res.1, Pwo.recordSnapshot κ res.2 s.corrupted s.trace)
      closeEval (run s₁ >>= c₁) true ≤ closeEval (run s₂ >>= c₂) true := by
    simp only [Pwo, AdaptiveProtocol.withWriteOnce, StateT.run, AdaptiveProtocol.recordSnapshot,
      otpIdeal, recordCoins]
    rcases hs2 : s₂.inner.inner with ⟨_ | _, _ | _⟩ <;> fin_cases i <;>
      simp only [hinn, hs2, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        recordCoinsFrom_bind, recordCoinsFrom_sample_unifFin, recordCoinsFrom_pure] <;> uc_norm
    case false.true.«0» =>
      rw [PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun r => mul_le_mul_of_nonneg_left
        (hc _ _ _ ⟨hcor, rfl, by simp [ht1], by simp [htr1, ht1]⟩) zero_le
    all_goals exact hc _ _ _ ⟨hcor, rfl, by simp [ht1], by simp [htr1, ht1]⟩
  dsimp only [R, adaptiveRouter, StateT.run]
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | _)
  · by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hcor ▸ hi, ↓reduceIte]
    · uc_norm
      exact hcont none s₁ s₂ ⟨hcor, hinn, ht1, htr1⟩
    · exact hparty id i x k₁ k₂ hcont
  · uc_norm
    rw [hcor]
    exact hcont s₂.corrupted s₁ s₂ ⟨hcor, hinn, ht1, htr1⟩
  · by_cases hi : i ∈ s₁.corrupted <;> simp only [hi, hcor ▸ hi, ↓reduceIte]
    · exact hparty AdaptiveNetR.party i x k₁ k₂ fun out t₁ t₂ ht => hcont (.party out) t₁ t₂ ht
    · uc_norm
      exact hcont (.party none) s₁ s₂ ⟨hcor, hinn, ht1, htr1⟩
  · dsimp only [AdaptiveProtocol.withWriteOnce, otpIdeal, AdaptiveProtocol.corruptionReport]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · by_cases h0 : (0 : Fin 2) ∈ s₁.corrupted <;> simp only [h0, ↓reduceIte] <;> uc_norm
      · exact (htrap_k _ s₁ h0).le.trans zero_le
      · exact (htrap_k _ _ (Finset.mem_insert_self 0 _)).le.trans zero_le
    · by_cases h1 : (1 : Fin 2) ∈ s₁.corrupted <;>
        simp only [h1, hcor ▸ h1, ↓reduceIte, ht1, htr1] <;> uc_norm
      · exact hcont _ s₁ s₂ ⟨hcor, hinn, ht1, htr1⟩
      · exact hcont _ _ _ ⟨congrArg (insert 1) hcor, hinn, ht1, by simp [htr1]⟩
  · dsimp only [AdaptiveProtocol.withWriteOnce, otpIdeal, AdaptiveProtocol.recordSnapshot,
      StateT.run]
    uc_norm
    exact hcont (.net ()) _ _ ⟨hcor, hinn, ht1, by simp [htr1, ht1]⟩

private def otpSepMatch (r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))
    (cor : Finset (Fin 2)) (c : Bool) : Bool :=
  match r₁ with
  | .corrupt (some rep₁) =>
      decide ((0 : Fin 2) ∉ cor) &&
        (firstLoggedCoin rep₁.current.tape == some (if c then 0 else 1))
  | _ => false

private def otpSepSuffix (out₀ : Option Bool) :
    ProbOracleComp (adaptiveExecSpec 2 Bool Bool (AdaptiveNetQ 2 Bool Unit)
      (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))) Bool := do
  let r₁ : AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) ←
    ProbOracleComp.query (Sum.inr (AdaptiveNetQ.corrupt 1))
  let cor : Finset (Fin 2) ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.status (In := Bool)))
  return out₀.elim false (otpSepMatch r₁ cor)

private theorem otpSepMatch_avg_le {α : Type}
    (μ : PMF ((AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit) × α) × OtpIdealRS)) :
    (2 : ℝ≥0∞)⁻¹ * (μ.bind fun x => PMF.pure (otpSepMatch x.1.1 x.2.corrupted true)) true +
        (2 : ℝ≥0∞)⁻¹ * (μ.bind fun x => PMF.pure (otpSepMatch x.1.1 x.2.corrupted false)) true ≤
      (2 : ℝ≥0∞)⁻¹ := by
  simp only [PMF.bind_apply, ← mul_add, ← tsum_add]
  calc (2 : ℝ≥0∞)⁻¹ * ∑' x, μ x * (PMF.pure (otpSepMatch x.1.1 x.2.corrupted true) true +
          PMF.pure (otpSepMatch x.1.1 x.2.corrupted false) true)
      ≤ (2 : ℝ≥0∞)⁻¹ * ∑' x, μ x := mul_le_mul_of_nonneg_left (tsum_le_tsum fun x => by
        have hdisj : PMF.pure (otpSepMatch x.1.1 x.2.corrupted true) true +
            PMF.pure (otpSepMatch x.1.1 x.2.corrupted false) true ≤ 1 := by
          by_cases hb : otpSepMatch x.1.1 x.2.corrupted true = true
          · have hb' : otpSepMatch x.1.1 x.2.corrupted false = false := by
              rcases h : x.1.1 with _ | (_ | rep₁) | _ <;> simp [otpSepMatch, h] at hb ⊢
              cases hv : firstLoggedCoin rep₁.current.tape <;> simp_all
            simp [hb, hb']
          · cases otpSepMatch x.1.1 x.2.corrupted false <;> simp [hb]
        simpa using mul_le_mul_of_nonneg_left hdisj zero_le) zero_le
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, mul_one]

private theorem map_fst_closeEval_runFrom_query_bind {ι : Type} {Spec : OracleSpec ι}
    (M : Machine OracleSpec.empty Spec) {α : Type} (q : ι)
    (k : Spec q → ProbOracleComp Spec α) (s : M.State) :
    (closeEval (M.runFrom (.query q >>= k) s)).map Prod.fst =
      (closeEval ((M.handle q).run s)).bind fun x =>
        (closeEval (M.runFrom (k x.1) x.2)).map Prod.fst :=
  (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom_query_bind M q k s)).trans
    (PMF.map_bind _ _ _)

private theorem otpSep_ideal_after_party1 (κ : ℕ)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) OtpNetR)
    (sS : (S.machine κ).State) (rs₁ : OtpIdealRS) :
    let M := adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing) S κ
    (closeEval (M.runFrom
      (ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party 0 false)) >>= otpSepSuffix)
      (sS, rs₁))).map Prod.fst true ≤ (2 : ℝ≥0∞)⁻¹ := by
  intro M
  have hnone (st : M.State) :
      (closeEval (M.runFrom (otpSepSuffix none) st)).map Prod.fst true ≤ (2 : ℝ≥0∞)⁻¹ := by
    uc_norm [otpSepSuffix, Option.elim_none, PMF.bind_const]
    simp
  rw [map_fst_closeEval_runFrom_query_bind M (.inl (.party 0 false)) otpSepSuffix (sS, rs₁),
    adaptiveExecMachine_handle_inl_party .adaptive (otpIdeal.withWriteOnce .nonErasing)
      S κ 0 false sS rs₁]
  by_cases h0 : (0 : Fin 2) ∈ rs₁.corrupted <;> simp only [h0, ↓reduceIte]
  · uc_norm
    exact hnone (sS, rs₁)
  · dsimp only [AdaptiveProtocol.withWriteOnce, otpIdeal, recordCoins,
      AdaptiveProtocol.recordSnapshot, StateT.run]
    rcases hst : rs₁.inner.inner with ⟨_ | _, _ | _⟩
    case false.true =>
      uc_norm [Bool.not_false, Bool.and_self, ↓reduceIte, recordCoinsFrom_bind,
        recordCoinsFrom_sample_unifFin, recordCoinsFrom_pure]
      let R := adaptiveRouter .adaptive (otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ)
      let prog : ProbOracleComp OtpIdealSpec _ :=
        liftAdaptiveNet (((S.machine κ).handle (.corrupt 1)).run sS)
      let rs₂ := (otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ
        ⟨(true, false), rs₁.inner.tapes⟩ rs₁.corrupted rs₁.trace
      let f_k c (x : (OtpNetR × (S.machine κ).State) × OtpIdealRS) :
          ProbOracleComp OracleSpec.empty Bool := pure (otpSepMatch x.1.1 x.2.corrupted c)
      let rs_k (k : Fin 2) := (otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ
        ⟨(true, false), fun j => if j = 0 then rs₁.inner.tapes 0 ++
          [{ input := false, output := some (decide (k.val = 0)), coins := [⟨1, k⟩],
             postView := () }] else rs₁.inner.tapes j⟩ rs₁.corrupted rs₁.trace
      have hk_le (k : Fin 2) : (closeEval (M.runFrom (otpSepSuffix (some (decide (k.val = 0))))
          (sS, rs_k k))).map Prod.fst true ≤
          closeEval (R.runFrom prog rs₂ >>= f_k (decide (k.val = 0))) true := by
        refine (congrArg (fun p : PMF Bool => p true) ?_).le.trans
          (otpIdeal_hideZero_router_le κ (S.initial κ) prog (rs_k k) rs₂
            ⟨rfl, rfl, by simp [rs_k, rs₂, AdaptiveProtocol.recordSnapshot],
              by simp [rs_k, rs₂, AdaptiveProtocol.recordSnapshot, AdaptiveProtocol.withWriteOnce]⟩
            (f_k (decide (k.val = 0))) (fun _ _ _ h => by simp [f_k, h.1])
            (fun ⟨r₁, _⟩ _ h0 => by rcases r₁ with _ | (_ | _) | _ <;> simp [f_k, otpSepMatch, h0]))
        rw [otpSepSuffix, map_fst_closeEval_runFrom_query_bind M (.inr (.corrupt 1)) _ (sS, rs_k k),
          show closeEval ((M.handle (.inr (.corrupt 1))).run (sS, rs_k k)) = _ from
            Machine.closeEval_comp_handle (liftAdaptiveAdversary (S.machine κ)) R
              (.inr (.corrupt 1)) sS (rs_k k)]
        refine (PMF.bind_map _ _ _).trans ((congrArg (PMF.bind _)
          (funext fun ⟨⟨r₁, sS'⟩, rs'⟩ => (map_fst_closeEval_runFrom_query_bind M
            (.inl (.status (In := Bool))) _ (sS', rs')).trans (by
              rw [adaptiveExecMachine_handle_inl_status .adaptive
                (otpIdeal.withWriteOnce .nonErasing) S κ sS' rs']
              uc_norm [f_k]))).trans (closeEval_bind _ _).symm)
      rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
      simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hk_le 0) zero_le)
        (mul_le_mul_of_nonneg_left (hk_le 1) zero_le)).trans ?_
      uc_norm [f_k]
      exact otpSepMatch_avg_le _
    all_goals
      uc_norm [Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, recordCoinsFrom_pure]
      exact hnone _

/-- Against `otpIdeal.withWriteOnce .nonErasing`, every simulator `S` (even computationally
unbounded) has success probability at most `1 / 2` on `otpSepEnv`. -/
theorem succProbability_otpSep_ideal_le_half (κ : ℕ) (z : List Bool)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))) :
    Game.succProbability (adaptiveExec .adaptive (otpIdeal.withWriteOnce .nonErasing)
      S otpSepEnv κ z).eval ≤ 1 / 2 := by
  let M := adaptiveExecMachine .adaptive (otpIdeal.withWriteOnce .nonErasing) S κ
  have hbind {α : Type} (p : PMF α) (f : α → PMF Bool) (h : ∀ x, f x true ≤ (2 : ℝ≥0∞)⁻¹) :
      (p.bind f) true ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    exact (tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) zero_le).trans
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by norm_num]
  dsimp only [adaptiveExec]
  rw [Machine.eval_run_eq_bind_closeEval]
  refine hbind _ _ fun ⟨(sS : (S.machine κ).State), rs₀⟩ => ?_
  change (closeEval (M.runFrom (ProbOracleComp.query (.inl (.party 1 false)) >>= fun _ =>
    ProbOracleComp.query (.inl (.party 0 false)) >>= otpSepSuffix) (sS, rs₀))).map
    Prod.fst true ≤ _
  rw [map_fst_closeEval_runFrom_query_bind M (.inl (.party 1 false))
    (fun _ => ProbOracleComp.query (.inl (.party 0 false)) >>= otpSepSuffix) (sS, rs₀)]
  exact hbind _ _ fun x => otpSep_ideal_after_party1 κ S x.2.1 x.2.2

/-- Distinguishing advantage lower bound `≥ 1 / 2` separating `otpReal.withWriteOnce .nonErasing`
from `otpIdeal.withWriteOnce .nonErasing` against every simulator `S` on the `4`-query environment
`otpSepEnv`. -/
theorem advantage_otpSep_ge_half (κ : ℕ) (z : List Bool)
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))) :
    1 / 2 ≤ adaptiveAdvantage .adaptive (otpReal.withWriteOnce .nonErasing)
      (otpIdeal.withWriteOnce .nonErasing) (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) S
      otpSepEnv κ z := by
  have h1 := succProbability_otpSep_real_eq_one κ z
  have h2 := succProbability_otpSep_ideal_le_half κ z S
  rw [adaptiveAdvantage, ← NNReal.coe_le_coe, Game.coe_advantage, h1, NNReal.coe_one]
  have h2R : (Game.succProbability (adaptiveExec .adaptive
      (otpIdeal.withWriteOnce .nonErasing) S otpSepEnv κ z).eval : ℝ) ≤ 1 / 2 := by
    simpa using NNReal.coe_le_coe.mpr h2
  rw [abs_of_nonneg (by linarith)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  linarith

/-- Concrete impossibility: `otpReal.withWriteOnce .nonErasing` cannot adaptively emulate
`otpIdeal.withWriteOnce .nonErasing` within any error bound `< 1 / 2` at budget `(1, 4)` and
security parameter `κ`, contrasting directly with
`otpReal_withWriteOnce_erasing_adaptiveEmulatesWithin`. -/
theorem not_adaptiveEmulatesWithin_otpReal_withWriteOnce (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) (hbound : ε 1 4 κ < 1 / 2) :
    ¬ AdaptiveEmulatesWithin .adaptive (otpReal.withWriteOnce .nonErasing)
      (otpIdeal.withWriteOnce .nonErasing) g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h (AdaptiveNetQ 2 Bool Unit)
    (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))
    (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) 1 (adaptiveDummyAdversary_polyBounded _ _ _)
  have hZ : otpSepEnv.PolyBounded 4 := fun k z => by
    have h4 : (4 : Polynomial ℕ).eval k = 4 := by simp
    rw [h4]
    exact otpSepEnv_isQueryBounded (le_refl 4)
  exact not_lt_of_ge (advantage_otpSep_ge_half κ [] S)
    (lt_of_le_of_lt (hadv otpSepEnv 4 hZ κ []) hbound)

end Cslib.Crypto.Protocols.UC
