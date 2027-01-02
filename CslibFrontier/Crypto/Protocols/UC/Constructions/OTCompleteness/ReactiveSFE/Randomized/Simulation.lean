/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Semantics
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Coupling
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# Randomized Multi-Round Reactive SFE: Exact Simulation

Original library proof (no cited external theorem; historical background `#1212`, `#5285`, and
`#10521`) establishing exact zero-error UC simulation of `fReactiveRandSFE n cfg wRand F` by the
per-round XOR coin-sharing protocol `reactiveRandProtocol n cfg wRand F` over ideal deterministic
`fReactiveSFE`, for every constant party count `n : ℕ` (including `n = 0`), every static corruption
set `Cset`, every transition function `F`, every adversary, and every unbounded environment.

When some party `i₀ ∉ Cset` is honest, both executions are compared against `ghostMachine` on
`ReactiveRandGhost n` via `Machine.eval_run_eq_of_kernel`, reusing the handler reductions of
`ReactiveSFE.Randomized.Operation` and the multi-round product posterior of
`ReactiveSFE.Randomized.Coupling`. When `Cset = Finset.univ` (including `n = 0`),
`eval_exec_fullCorruptionSim_univ` handles full corruption directly.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_reactiveRandHonestSim_eq`: exact simulation by the stateless
  simulator `reactiveRandHonestSim` whenever some party is honest (`Cset ≠ Finset.univ`).
* `Cslib.Crypto.Protocols.UC.eval_exec_reactiveRandSim_eq`: exact dummy-adversary simulation by
  `reactiveRandSim` across every static corruption set `Cset` and every `n : ℕ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_reactiveRand_compSim_eq`: exact general-adversary simulation
  with `compSim (reactiveRandSim n cfg wRand F) A` for every adversary and environment.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640): coin-sharing reduction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

section Ghost

variable {n : ℕ} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool)

private def ghostMachine (κ : ℕ) (Cset : Finset (Fin n)) :
    Machine OracleSpec.empty (protocolSpec n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandRealQ n) (ReactiveRandRealR n)) where
  State := ReactiveRandGhost n
  init := pure ⟨{ base := { secParam := κ, canAbort := decide Cset.Nonempty }
                  tapes := List.replicate (cfg.maxRounds κ) (List.replicate (wRand κ) false) },
                fun _ _ => []⟩
  handle q := fun g => ProbOracleComp.sample ((fun y => (ReactiveRandOp.wrapReply q y.1, y.2)) <$>
    g.step cfg wRand F κ (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q))

private theorem admissible_ofQuery {κ : ℕ} {Cset : Finset (Fin n)} {i₀ : Fin n} (h₀ : i₀ ∉ Cset)
    (q : (Fin n × ReactiveSFEInput) ⊕ ReactiveRandRealQ n) :
    (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q).Admissible (wRand κ) i₀ := by
  rcases q with ⟨i, ⟨_, _⟩ | ⟨_⟩⟩ | (_ | (_ | (⟨i, ⟨_, y⟩ | ⟨_⟩⟩ | _))) <;>
    dsimp only [ReactiveRandOp.ofQuery] <;> try trivial
  all_goals try (split_ifs <;> trivial)
  split_ifs with hi hy
  · exact ⟨by rw [List.length_drop, hy, Nat.add_sub_cancel_left], fun h => h₀ (h ▸ hi)⟩
  all_goals trivial

private theorem eval_real_eq_ghost (κ : ℕ) {Cset : Finset (Fin n)} {i₀ : Fin n} (h₀ : i₀ ∉ Cset)
    (prog : ProbOracleComp (protocolSpec n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandRealQ n) (ReactiveRandRealR n)) Bool) :
    ((corruptRouter Cset (reactiveRandProtocol n cfg wRand F κ Cset)).run prog).eval =
      ((ghostMachine cfg wRand F κ Cset).run prog).eval := by
  let G := ghostMachine cfg wRand F κ Cset
  let M := corruptRouter Cset (reactiveRandProtocol n cfg wRand F κ Cset)
  let μ (g : ReactiveRandGhost n) : PMF (PUnit × ReactiveSFEState n) :=
    (g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).map fun ts => (PUnit.unit, g.toReal i₀ ts)
  have hG (q) (g : ReactiveRandGhost n) : Machine.closeEval ((G.handle q).run g) =
      (g.step cfg wRand F κ (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q)).eval.map
        fun y => (ReactiveRandOp.wrapReply q y.1, y.2) :=
    (Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)
  refine Machine.eval_run_eq_of_kernel M G (ReactiveRandGhost.Valid cfg wRand κ i₀) μ
    (fun q g hg => ?_) (fun q g hg y hy => ?_) ?_ (fun g hg => ?_) prog
  · have hstep := g.bind_tapesPosterior_realStep cfg wRand F hg
      (admissible_ofQuery cfg wRand (κ := κ) h₀ q)
    refine (PMF.bind_map _ _ _).trans ((congrArg (PMF.bind _) (funext fun ts =>
      closeEval_reactiveRand_real_handle cfg wRand F κ Cset q PUnit.unit (g.toReal i₀ ts)
        hg.secParam_eq)).trans ((PMF.map_bind _ _ _).symm.trans ((congrArg (PMF.map _) hstep).trans
          ((PMF.map_bind _ _ _).trans ?_))))
    refine Eq.trans ?_ (congrArg (PMF.bind · _) (hG q g)).symm
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    exact congrArg (PMF.bind _) (funext fun y =>
      (PMF.map_comp _ _ _).trans (PMF.map_comp (fun ts => (PUnit.unit, y.2.toReal i₀ ts))
        (y.2.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀)
        fun s₁ => (ReactiveRandOp.wrapReply q y.1, s₁)).symm)
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      ((congrArg (y ∈ PMF.support ·) (hG q g)).mp hy)
    exact g.valid_step cfg wRand F hg (admissible_ofQuery cfg wRand (κ := κ) h₀ q) hy'
  · refine Eq.trans ?_ (PMF.pure_bind _ _).symm
    exact (PMF.map_const _ _).symm
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hg
    refine ⟨rfl, (fun _ _ _ h => nomatch h), List.length_replicate,
      fun r hr => by simp [List.getD_eq_getElem?_getD, hr], (fun _ _ _ h => nomatch h)⟩

private theorem eval_ideal_eq_ghost (κ : ℕ) (Cset : Finset (Fin n))
    (prog : ProbOracleComp (protocolSpec n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandRealQ n) (ReactiveRandRealR n)) Bool) :
    ((execMachine (fReactiveRandSFE n cfg wRand F).toProtocol
      (reactiveRandHonestSim n cfg wRand) κ Cset).run prog).eval =
      ((ghostMachine cfg wRand F κ Cset).run prog).eval := by
  let π := (fReactiveRandSFE n cfg wRand F).toProtocol
  let G := ghostMachine cfg wRand F κ Cset
  let μ (g : ReactiveRandGhost n) : PMF (PUnit × ReactiveRandSFEState n) :=
    PMF.pure (PUnit.unit, g.ideal)
  have hG (q) (g : ReactiveRandGhost n) : Machine.closeEval ((G.handle q).run g) =
      (g.step cfg wRand F κ (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q)).eval.map
        fun y => (ReactiveRandOp.wrapReply q y.1, y.2) :=
    (Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)
  refine Machine.eval_run_eq_of_kernel (execMachine π (reactiveRandHonestSim n cfg wRand) κ Cset) G
    (fun _ => True) μ (fun q g _ => ?_) (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) prog
  · refine (PMF.pure_bind _ _).trans ((closeEval_reactiveRand_ideal_handle cfg wRand F κ Cset q
      PUnit.unit g.ideal).trans ?_)
    refine (congrArg (PMF.map _) (g.eval_step_ideal cfg wRand F κ
      (ReactiveRandOp.ofQuery Cset (cfg.wIn κ) (wRand κ) q)).symm).trans
        ((PMF.map_comp _ _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (PMF.bind · _) (hG q g)).symm
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    exact congrArg (PMF.bind _) (funext fun y =>
      (PMF.pure_map (fun s₁ => (ReactiveRandOp.wrapReply q y.1, s₁)) (PUnit.unit, y.2.ideal)).symm)
  · simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, reactiveRandHonestSim,
      IdealFunctionality.toProtocol, fReactiveRandSFE, corruptRouter, G, ghostMachine, μ, π]

end Ghost

/-! ### Exact simulation headlines -/

/-- Whenever some party is honest (`Cset ≠ Finset.univ`), the stateless simulator
`reactiveRandHonestSim` simulates `reactiveRandProtocol` against `fReactiveRandSFE` with exact
`ProbComp.eval` equality for every transition `F`, environment `Z`, `κ`, and `z`. -/
theorem eval_exec_reactiveRandHonestSim_eq (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) {Cset : Finset (Fin n)} (hCset : Cset ≠ Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandRealQ n) (ReactiveRandRealR n)) (κ : ℕ) (z : List Bool) :
    (exec (reactiveRandProtocol n cfg wRand F) (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (reactiveRandHonestSim n cfg wRand) Cset Z κ z).eval := by
  obtain ⟨i₀, h₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hCset)
  rw [exec_dummyAdversary]
  exact (eval_real_eq_ghost cfg wRand F κ h₀ (Z κ z)).trans
    (eval_ideal_eq_ghost cfg wRand F κ Cset (Z κ z)).symm

/-- Exact dummy-adversary simulation of `fReactiveRandSFE n cfg wRand F` by
`reactiveRandProtocol n cfg wRand F` with `reactiveRandSim n cfg wRand F` for every `n : ℕ`
(including `n = 0`), every static corruption set `Cset` (including `∅` and `Finset.univ`), every
transition `F`, and every unbounded environment. -/
theorem eval_exec_reactiveRandSim_eq (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandRealQ n) (ReactiveRandRealR n)) (κ : ℕ) (z : List Bool) :
    (exec (reactiveRandProtocol n cfg wRand F) (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (reactiveRandSim n cfg wRand F) Cset Z κ z).eval := by
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    exact eval_exec_fullCorruptionSim_univ _ _ _ Z κ z
  · rw [reactiveRandSim, exec_fullCorruptionSim_of_ne _ _ _ hCset]
    exact eval_exec_reactiveRandHonestSim_eq n cfg wRand F hCset Z κ z

/-- Exact general-adversary simulation of `fReactiveRandSFE n cfg wRand F` by
`reactiveRandProtocol n cfg wRand F` with `compSim (reactiveRandSim n cfg wRand F) A` for every
`n : ℕ`, every adversary `A`, every static corruption set `Cset`, and every environment `Z`. -/
theorem eval_exec_reactiveRand_compSim_eq (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ ReactiveSFEIdealQ n) (Unit ⊕ ReactiveSFEIdealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (reactiveRandProtocol n cfg wRand F) A Cset Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSim n cfg wRand F) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, eval_exec_reactiveRandSim_eq, exec_compSim]

end Cslib.Crypto.Protocols.UC

end
