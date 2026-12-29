/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Hybrid
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Coupling

/-!
# Randomized SFE from Deterministic SFE: Exact Simulation

The real execution of `randSFEProtocol` and the ideal execution of `fsfeRandCircuitFamily` with
`randSFESim` have the same output distribution, for every corruption set and every (unbounded)
environment. No computational assumption and no statistical error is involved.

If some party is honest, both executions are compared with a machine on the states `RandSFEGhost` of
the `Coupling` module. Its activations have the effects of the `Operation` module. The ideal
execution is a projection of this machine, and the coupling of the tape shares carries it to the
real execution by `Machine.eval_run_eq_of_kernel`. If every party is corrupted, `randSFESim` runs
the real protocol and `eval_exec_fullCorruptionSim_univ` applies.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_randSFEHonestSim_eq`: exact simulation by the stateless
  simulator if some party is honest.
* `Cslib.Crypto.Protocols.UC.eval_exec_randSFESim_eq`: exact simulation for every corruption set.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640): the coin-sharing reduction for private
  (semi-honest) computation. The simulation theorem here is an original library result.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability RandSFEOp RandSFEGhost

section Ghost

variable {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))

/-- The comparison machine, with the ports of the real execution. -/
private def ghostMachine (κ : ℕ) (Cset : Finset (Fin n)) :
    Machine OracleSpec.empty (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ n) (RandSFERealR n)) where
  State := RandSFEGhost n
  init := pure ⟨⟨{ secParam := κ }, List.replicate (wRand κ) false⟩, fun _ => []⟩
  handle q := fun g => ProbOracleComp.sample ((fun y => (wrapReply q y.1, y.2)) <$>
    step wIn wRand wOut C κ (ofQuery Cset (wIn κ) (wRand κ) q) g)

private theorem closeEval_ghostMachine_handle (κ : ℕ) (Cset : Finset (Fin n))
    (q : (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n) (g : RandSFEGhost n) :
    Machine.closeEval (((ghostMachine wIn wRand wOut C κ Cset).handle q).run g) =
      (step wIn wRand wOut C κ (ofQuery Cset (wIn κ) (wRand κ) q) g).eval.map
        fun y => (wrapReply q y.1, y.2) :=
  (Machine.closeEval_sample _).trans (ProbComp.eval_map _ _)

private theorem admissible_ofQuery {κ : ℕ} {Cset : Finset (Fin n)} {i₀ : Fin n} (h₀ : i₀ ∉ Cset)
    (q : (Fin n × SFEInput (List Bool)) ⊕ RandSFERealQ n) :
    (ofQuery Cset (wIn κ) (wRand κ) q).Admissible (wRand κ) i₀ := by
  rcases q with ⟨i, _ | _⟩ | (_ | (_ | (⟨i, y | _⟩ | _))) <;>
    dsimp only [ofQuery, ofSubroutineInput] <;> try trivial
  all_goals try (split_ifs <;> trivial)
  split_ifs with hi hy
  · exact ⟨by rw [List.length_drop, hy, Nat.add_sub_cancel_left], fun h => h₀ (h ▸ hi)⟩
  all_goals trivial

/-- The real execution agrees with the comparison machine. -/
private theorem eval_real_eq_ghost (κ : ℕ) {Cset : Finset (Fin n)} {i₀ : Fin n} (h₀ : i₀ ∉ Cset)
    (prog : ProbOracleComp (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ n) (RandSFERealR n)) Bool) :
    ((corruptRouter Cset (randSFEProtocol n wIn wRand wOut C κ Cset)).run prog).eval =
      ((ghostMachine wIn wRand wOut C κ Cset).run prog).eval := by
  let F := fsfeCircuitFamily n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)
  let G := ghostMachine wIn wRand wOut C κ Cset
  let M := corruptRouter Cset (randSFEProtocol n wIn wRand wOut C κ Cset)
  let μ (g : RandSFEGhost n) : PMF (PUnit × SFEFamilyState n) :=
    (tapePosterior (wRand κ) i₀ g).map fun r => (PUnit.unit, toReal i₀ g r)
  have hG := closeEval_ghostMachine_handle wIn wRand wOut C κ Cset
  have hM (q) (s : SFEFamilyState n) (hs : s.secParam = κ) :
      Machine.closeEval ((M.handle q).run (PUnit.unit, s)) =
      (realStep (randSFEDetInput wIn wRand wOut C) SFEFamilyState.backdoor (wRand κ)
        (ofQuery Cset (wIn κ) (wRand κ) q) s).map fun y => (wrapReply q y.1, (PUnit.unit, y.2)) :=
    closeEval_randSFE_real_handle wRand κ (wIn κ) Cset (F.toProtocol κ Cset) _ _
      (fun _ _ _ => Machine.closeEval_sample _) (fun _ _ => Machine.closeEval_sample _)
      (fun i x s => by
        change (randSFEDetInput wIn wRand wOut C i (.input x) s).1 = none
        dsimp only [randSFEDetInput, SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.input]
        split_ifs <;> rfl)
      q PUnit.unit s fun i y hy => congrArg Prod.snd (SFEFamilyState.input_of_length_ne _ _ _ i
        (hs ▸ hy))
  refine Machine.eval_run_eq_of_kernel M G (RandSFEGhost.Valid wIn wRand κ i₀) μ
    (fun q g hg => ?_) (fun q g hg y hy => ?_) ?_ (fun g hg => ?_) prog
  · have hstep := bind_tapePosterior_realStep wIn wRand wOut C hg
      (admissible_ofQuery wIn wRand (κ := κ) h₀ q)
    refine (PMF.bind_map _ _ _).trans ((congrArg (PMF.bind _) (funext fun r =>
      hM q (toReal i₀ g r) hg.base.secParam_eq)).trans ((PMF.map_bind _ _ _).symm.trans
        ((congrArg (PMF.map _) hstep).trans ((PMF.map_bind _ _ _).trans ?_))))
    refine Eq.trans ?_ (congrArg (PMF.bind · _) (hG q g)).symm
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    exact congrArg (PMF.bind _) (funext fun y =>
      (PMF.map_comp _ _ _).trans (PMF.map_comp (fun r => (PUnit.unit, toReal i₀ y.2 r))
        (tapePosterior (wRand κ) i₀ y.2) fun s₁ => (wrapReply q y.1, s₁)).symm)
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      ((congrArg (y ∈ PMF.support ·) (hG q g)).mp hy)
    exact valid_step wIn wRand wOut C hg (admissible_ofQuery wIn wRand (κ := κ) h₀ q) hy'
  · refine Eq.trans ?_ (PMF.pure_bind _ _).symm
    exact (PMF.map_const _ _).symm
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hg
    exact ⟨⟨rfl, fun _ _ h => nomatch h⟩, List.length_replicate, fun _ _ h => nomatch h⟩

private theorem input_map_none (i : Fin n) (x : List Bool) (s : RandSFEFamilyState n) :
    (RandSFEFamilyState.input wIn wRand wOut C i (.input x) s).eval.map (fun y => (none, y.2)) =
      (RandSFEFamilyState.input wIn wRand wOut C i (.input x) s).eval := by
  dsimp only [RandSFEFamilyState.input, RandSFEFamilyState.inputWith]
  split_ifs
  · rw [ProbComp.eval_map, PMF.map_comp]
    rfl
  · exact PMF.pure_map _ _

private theorem eval_ideal_eq_ghost (κ : ℕ) (Cset : Finset (Fin n))
    (prog : ProbOracleComp (protocolSpec n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ n) (RandSFERealR n)) Bool) :
    ((execMachine (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      (randSFEHonestSim n wIn wRand) κ Cset).run prog).eval =
      ((ghostMachine wIn wRand wOut C κ Cset).run prog).eval := by
  let π := (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
  let G := ghostMachine wIn wRand wOut C κ Cset
  let μ (g : RandSFEGhost n) : PMF (PUnit × RandSFEFamilyState n) := PMF.pure (PUnit.unit, g.ideal)
  have hG := closeEval_ghostMachine_handle wIn wRand wOut C κ Cset
  have hM (q) (s : RandSFEFamilyState n) : Machine.closeEval (((execMachine π
      (randSFEHonestSim n wIn wRand) κ Cset).handle q).run (PUnit.unit, s)) =
      (idealStep (fun i x s => (RandSFEFamilyState.input wIn wRand wOut C i x s).eval)
        RandSFEFamilyState.backdoor (ofQuery Cset (wIn κ) (wRand κ) q) s).map
          fun y => (wrapReply q y.1, (PUnit.unit, y.2)) :=
    closeEval_randSFE_ideal_handle wIn wRand κ Cset π _ _
      (fun _ _ _ => Machine.closeEval_sample _) (fun _ _ => Machine.closeEval_sample _)
      (input_map_none wIn wRand wOut C)
      (fun _ _ => PMF.pure_map _ _) (fun _ => rfl) q PUnit.unit s
  refine Machine.eval_run_eq_of_kernel (execMachine π (randSFEHonestSim n wIn wRand) κ Cset) G
    (fun _ => True) μ
    (fun q g _ => ?_) (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) prog
  · refine (PMF.pure_bind _ _).trans ((hM q g.ideal).trans ?_)
    refine (congrArg (PMF.map _) (eval_step_ideal wIn wRand wOut C κ
      (ofQuery Cset (wIn κ) (wRand κ) q) g).symm).trans ((PMF.map_comp _ _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (PMF.bind · _) (hG q g)).symm
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    exact congrArg (PMF.bind _) (funext fun y =>
      (PMF.pure_map (fun s₁ => (wrapReply q y.1, s₁)) (PUnit.unit, y.2.ideal)).symm)
  · exact (PMF.pure_bind (⟨⟨{ secParam := κ }, List.replicate (wRand κ) false⟩, fun _ => []⟩ :
      RandSFEGhost n) μ).symm

end Ghost

/-- If some party is honest, the stateless simulator `randSFEHonestSim` is exact against every
environment: its execution with `fsfeRandCircuitFamily` has the output distribution of
`randSFEProtocol` with the dummy adversary. This holds for every circuit family, uniform or not. -/
theorem eval_exec_randSFEHonestSim_eq (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {Cset : Finset (Fin n)} (hCset : Cset ≠ Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ n) (RandSFERealR n)) (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocol n wIn wRand wOut C) (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (randSFEHonestSim n wIn wRand) Cset Z κ z).eval := by
  obtain ⟨i₀, h₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hCset)
  rw [exec_dummyAdversary]
  exact (eval_real_eq_ghost wIn wRand wOut C κ h₀ (Z κ z)).trans
    (eval_ideal_eq_ghost wIn wRand wOut C κ Cset (Z κ z)).symm

/-- The simulator `randSFESim` is exact against every environment and every corruption set,
including the empty and the full one, for every number `n` of parties and every circuit
family. -/
theorem eval_exec_randSFESim_eq (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ n) (RandSFERealR n)) (κ : ℕ) (z : List Bool) :
    (exec (randSFEProtocol n wIn wRand wOut C) (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (randSFESim n wIn wRand wOut C) Cset Z κ z).eval := by
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    exact eval_exec_fullCorruptionSim_univ _ _ _ Z κ z
  · rw [randSFESim, exec_fullCorruptionSim_of_ne _ _ _ hCset]
    exact eval_exec_randSFEHonestSim_eq n wIn wRand wOut C hCset Z κ z

end Cslib.Crypto.Protocols.UC
