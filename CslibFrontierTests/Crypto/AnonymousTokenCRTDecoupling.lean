/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling

/-!
# CRT batch simulation and correction-only boundary tests
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenCRTDecoupling

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open CRTDecoupling CRTHazard Unlinkability
open Probability
open scoped ENNReal NNReal

variable {CommitKey C Nullifier Context IV : Type} {nMult lam nMask qTok : ℕ}

private noncomputable def toyCom : OpeningCommitment Unit (CommitMsg Bool Bool) Unit
    (Fin 1 → ZMod 2) where
  keyGen := pure ()
  openSample := ProbComp.uniform (Fin 1 → ZMod 2)
  eval _ _ _ := ()

private noncomputable def adaptiveBatch : G85Setup Unit Unit Bool Bool (Fin 4) 1 1 1 4 where
  Com := toyCom
  msgs _ j := ⟨j.val == 0, false, 3⟩
  ivGen _ j := pure j
  baseLabel _ _ _ := 0
  adv _ tokens := do
    let t := tokens 0
    let first ← ProbOracleComp.query ⟨t.iv, 0, t.d⟩
    let second ← ProbOracleComp.query ⟨t.iv, 0, t.d + first⟩
    return decide (first = second)

example : g85Game adaptiveBatch = g85SimulatorGame adaptiveBatch :=
  g85Game_eq_simulator adaptiveBatch

/-- The correction-only `G9` operation on the batch model: use a fresh uniform `d` in each
visible bundle while retaining the old table and `H5` correlation. This is not a model of the full
FAEST signature game ([BaumEtAl2026FAEST], §10.10, p. 118). -/
private noncomputable def correctionOnlyBatchGame [Fintype IV] [DecidableEq IV]
    (setup : G85Setup CommitKey C Nullifier Context IV nMult lam nMask qTok) : Game :=
  g8Game { setup with adv := fun ck tokens => do
    let d ← ProbOracleComp.sample (ProbComp.uniform (Fin qTok → Fin lam → ZMod 2))
    setup.adv ck (fun j => { tokens j with d := d j }) }

private noncomputable def knownOpeningSetup :
    G85Setup Unit (Fin 1 → ZMod 2) Unit Unit Unit 1 1 1 1 where
  Com := {
    keyGen := pure ()
    openSample := ProbComp.uniform (Fin 1 → ZMod 2)
    eval := fun _ _ r => r
  }
  msgs _ _ := ⟨(), (), 1⟩
  ivGen _ _ := pure ()
  baseLabel _ _ _ := 0
  adv _ tokens := do
    let t := tokens 0
    let h ← ProbOracleComp.query ⟨t.iv, 0, t.d + t.com⟩
    return decide (t.cmult 0 = h)

/-- In the raw-`H5` batch model, replacing just `d` need not preserve the joint law. With a known
opening, the `r`-first complementary-label query (`candidateLabel` at zero active label) always
recovers its table entry in `G8`, but not after independent resampling. The same label dependency
is used by `rFirst_distinguishes_uniformSim` for honest CRT tables and parity checks. The raw-table
separation below is a one-gate counterexample in the batch model, not an EUF-CMA attack. -/
private theorem correctionOnlyBatchGame_can_change_advantage :
    ∃ setup : G85Setup Unit (Fin 1 → ZMod 2) Unit Unit Unit 1 1 1 1,
      0 < Game.advantage (g8Game setup) (correctionOnlyBatchGame setup) := by
  refine ⟨knownOpeningSetup, ?_⟩
  have cancel (r u : Fin 1 → ZMod 2) : (r + u) + r = u := by
    funext i
    exact (by decide : ∀ a b : ZMod 2, a + b + a = b) (r i) (u i)
  have hg8 : g8Game knownOpeningSetup = PMF.pure true := by
    let ivLaw := ProbComp.eval (samplePi 1 (fun _ => pure ()))
    have hmap : ivLaw.map (fun _ => true) = PMF.pure true := PMF.map_const _ _
    simpa [g8Game, knownOpeningSetup, cancel, PMF.bind_const, ivLaw] using hmap
  have rejected : false ∈ (correctionOnlyBatchGame knownOpeningSetup).support := by
    simp only [correctionOnlyBatchGame, g8Game, knownOpeningSetup, samplePi,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.pure_bind]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨fun q _ => q.label 0,
      Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨Fin.cases (0 : Fin 1 → ZMod 2) Fin.elim0, ?_, ?_⟩
    · exact (PMF.mem_support_bind_iff _ _ _).mpr
        ⟨0, Probability.PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
    -- Use a nonzero real offset: the active and complementary labels are distinct.
    refine (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨fun _ _ => 1, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨0, Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    simp only [Pi.zero_apply, Fin.isValue, Pi.add_apply, add_zero, Nat.reduceAdd, Fin.cases_zero,
      PMF.support_pure, Set.mem_singleton_iff, false_eq_decide_iff]
    decide
  have hpos : 0 < (correctionOnlyBatchGame knownOpeningSetup false).toReal := by
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp rejected) (PMF.apply_ne_top _ _)
  rw [hg8, Game.advantage_pure_true_left]
  exact NNReal.coe_pos.mp (by simpa only [Game.coe_failProbability] using hpos)

/-- Concrete ordinary-import unfolding check for `@[expose]` `g85Handler` and `g8Handler` on both
a bad complementary query (`badH5Key`) and an unrelated non-bad query. -/
example :
    let iv : Fin 1 → Unit := fun _ => ()
    let d : Fin 1 → Fin 1 → ZMod 2 := fun _ _ => 0
    let r : Fin 1 → Fin 1 → ZMod 2 := fun _ _ => 1
    let cmult : Fin 1 → Fin 1 → Fin 1 → ZMod 2 := fun _ _ _ => 1
    let h5 : H5Query Unit 1 1 → Fin 1 → ZMod 2 := fun _ _ => 0
    let qBad := badH5Key knownOpeningSetup () iv d r 0 0
    let qGood : H5Query Unit 1 1 := ⟨(), 0, fun _ => 0⟩
    g85Handler knownOpeningSetup () iv d r h5 qBad false = pure (h5 qBad, true) ∧
    g85Handler knownOpeningSetup () iv d r h5 qGood false = pure (h5 qGood, false) ∧
    g8Handler knownOpeningSetup () iv d r cmult h5 qBad false = pure (fun _ => 1, true) ∧
    g8Handler knownOpeningSetup () iv d r cmult h5 qGood false = pure (fun _ => 0, false) := by
  intro iv d r cmult h5 qBad qGood
  have hbad : ∃ p : Fin 1 × Fin 1, qBad = badH5Key knownOpeningSetup () iv d r p.1 p.2 :=
    ⟨(0, 0), rfl⟩
  have hgood : ¬ ∃ p : Fin 1 × Fin 1, qGood = badH5Key knownOpeningSetup () iv d r p.1 p.2 := by
    rintro ⟨⟨j, e⟩, heq⟩
    have hj : j = 0 := Subsingleton.elim j 0
    have he : e = 0 := Subsingleton.elim e 0
    subst hj he
    have h0 := congrArg (fun q => q.label 0) heq
    simp [qGood, badH5Key, knownOpeningSetup, d, r] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq : isBadH5Query knownOpeningSetup () iv d r qBad = true :=
      decide_eq_true ⟨0, 0, rfl⟩
    simp only [g85Handler, hq, Bool.false_or]
  · have hq : isBadH5Query knownOpeningSetup () iv d r qGood = false := by
      rw [isBadH5Query, decide_eq_false_iff_not]
      rintro ⟨j, e, heq⟩
      exact hgood ⟨(j, e), heq⟩
    simp only [g85Handler, hq, Bool.false_or]
  · simp only [g8Handler, hbad, ↓reduceDIte]
    rfl
  · simp only [g8Handler, hgood, ↓reduceDIte]
    rfl

end CslibFrontierTests.Crypto.AnonymousTokenCRTDecoupling
