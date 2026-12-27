/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security and Simulator-Failure Boundaries for `MPC.BarIlanBeaver`

This module equips `CslibFrontier/Crypto/Protocols/MPC/BarIlanBeaver.lean` with concrete
`0`-error `Game.IndistinguishableWithin` simulation wrappers (built atop `JointDistinguisher`,
`jointIdealGame`, and `jointRealGame` from `MPC.Advantage.Concrete`) together with concrete
distinguishers recording where the named simulators `invSim` and `divSim` fail outside the
hypotheses of `idealJoint_eq_realJoint_invProtocol` and `idealJoint_eq_realJoint_divProtocol`.

## Scope

* **Ideal-oracle hybrid model without runtime bounds (`#5293`):**
  `invProtocol_indistinguishableWithin` and `divProtocol_indistinguishableWithin` hold in the
  memoryless `invWorld` hybrid model with the unrestricted `noncomputable` `ProbComp` simulators
  `invSim` and `divSim`; polynomial-time runtime certificates are out of scope (`#5293`).
* **Named-simulator failure witnesses (not protocol leakage):**
  `advantage_invProtocol_zero_sum_eq_one`, `advantage_divProtocol_zero_denom_eq_one`, and
  `advantage_divProtocol_univ_eq` witness defects of the specific simulators `invSim` and `divSim`
  when `∑ x = 0`, `∑ b = 0`, or `I = Finset.univ` (`0 < m`); they do not assert privacy leakage of
  `invProtocol` or `divProtocol` (for `I = Finset.univ` the coalition already holds every input and
  output, and `divSim` fails because `composeSim` draws independent simulated `y_i` rather than
  matching `(∑ i, b_i)⁻¹`). They compose directly with `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invZeroOpenDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divZeroDenomDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divUnivInvSumDistinguisher`: explicit coalition
  distinguishers witnessing zero-sum opening (`= 1`) and full-coalition `divSim` (`I = Finset.univ`,
  `= 1 - |F|⁻¹`) failures.

## Main results

* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.invProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.divProtocol_indistinguishableWithin`: concrete
  `0`-error `Game.IndistinguishableWithin` simulation security over arbitrary `{Resource, Within}`.
* `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.advantage_invProtocol_zero_sum_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.advantage_divProtocol_zero_denom_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BarIlanBeaver.advantage_divProtocol_univ_eq`: exact concrete
  distinguishing advantages against `invSim`/`divSim` (`= 1` for zero input/denominator sum;
  `= 1 - |F|⁻¹` for `divSim` at `I = Finset.univ`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BarIlanBeaver

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.ProbComp
open scoped ENNReal NNReal

/-! ### 1. Concrete `0`-error simulation security (`Game.IndistinguishableWithin`) -/

/-- **Concrete `0`-error simulation security of `invProtocol`:** for every field family `F`, party
counts `m`, coalitions `I`, and nonzero-sum inputs `x` (`∀ n, ∑ i, x n i ≠ 0`), `jointIdealGame`
and `jointRealGame` are `0`-indistinguishable over arbitrary `{Resource, Within}` (`#5293`). -/
theorem invProtocol_indistinguishableWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (I : ∀ n, Finset (Fin (m n))) (x : ∀ n, Fin (m n) → F n)
    (hx : ∀ n, ∑ i : Fin (m n), x n i ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (invSchedule (F n) (m n)) (fun _ => F n) (fun _ => Unit)
        (fun _ => F n) (I n)) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (invFunctionality (F n) (m n)) (I n) (invSim (F n) (m n) (I n))
        (x n) (D n) n)
      (fun D n => jointRealGame (invProtocol (F n) (m n)) (invWorld (F n) (m n)) (I n)
        (x n) (D n) n)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_forall_idealJoint_eq
    (fun n => idealJoint_eq_realJoint_invProtocol (I n) (x n) (hx n)) Within

/-- **Concrete `0`-error simulation security of `divProtocol`:** for every proper coalition
`I n ≠ Finset.univ` and nonzero-denominator input tuple `ab` (`∀ n, ∑ i, (ab n i).2 ≠ 0`),
`jointIdealGame` and `jointRealGame` are `0`-indistinguishable over arbitrary `{Resource, Within}`
(`#5293`). -/
theorem divProtocol_indistinguishableWithin {Resource : Type*} (F : ℕ → Type) (m : ℕ → ℕ)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (I : ∀ n, Finset (Fin (m n))) (hI : ∀ n, I n ≠ Finset.univ)
    (ab : ∀ n, Fin (m n) → F n × F n) (hb : ∀ n, ∑ i : Fin (m n), (ab n i).2 ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (divSchedule (F n) (m n)) (fun _ => F n × F n) (divCoins (m n))
        (fun _ => F n) (I n)) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (divFunctionality (F n) (m n)) (I n) (divSim (F n) (m n) (I n))
        (ab n) (D n) n)
      (fun D n => jointRealGame (divProtocol (F n) (m n)) (invWorld (F n) (m n)) (I n)
        (ab n) (D n) n)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_forall_idealJoint_eq
    (fun n => idealJoint_eq_realJoint_divProtocol (I n) (hI n) (ab n) (hb n)) Within

/-! ### 2. Concrete simulator-failure witnesses (`invSim` and `divSim`) -/

/-- Explicit coalition distinguisher for `invProtocol`: tests whether the opened broadcast sum
observed by corrupted party `i₀ : I` vanishes (`∑ s, msgs s = 0`). -/
@[expose] def invZeroOpenDistinguisher (F : Type) [AddCommMonoid F] [DecidableEq F] (m : ℕ)
    (I : Finset (Fin m)) (i₀ : I) :
    JointDistinguisher (invSchedule F m) (fun _ => F) (fun _ => Unit) (fun _ => F) I :=
  fun (views, _) =>
    let (_, _, inbox) := (views i₀).received
    pure (decide (∑ s : Fin m, sumReceivedMsgs (allPairs m) i₀.val inbox s = 0))

/-- **Failure of `invSim` on zero-sum inputs (`= 1` advantage):** whenever `i₀ : I` and
`∑ i, x i = 0`, `invZeroOpenDistinguisher` achieves distinguishing advantage `1` between
`jointIdealGame` under `invSim` and `jointRealGame`. -/
theorem advantage_invProtocol_zero_sum_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (x : Fin m → F)
    (hx : ∑ i : Fin m, x i = 0) {n : ℕ} :
    Game.advantage
        (jointIdealGame (invFunctionality F m) I (invSim F m I) x
          (invZeroOpenDistinguisher F m I i₀) n)
        (jointRealGame (invProtocol F m) (invWorld F m) I x
          (invZeroOpenDistinguisher F m I i₀) n) = 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt i₀.val.pos⟩
  refine Game.advantage_eq_one_of_support Bool.false_ne_true (fun b hb => ?_) (fun b hb => ?_)
  · supp_cases hb [jointIdealGame, eval_idealJoint_invSim, invZeroOpenDistinguisher, invViewOf]
      with ⟨_, ⟨_, _, u, w, hw, rfl⟩, rfl⟩
    simp [sumReceivedMsgs_receivedScheduleOfInbox, ProbComp.sum_sampleAdditiveShares _ hw,
      u.ne_zero]
  · supp_cases hb [jointRealGame, Protocol.realJoint, evalWith_invProtocol,
      invZeroOpenDistinguisher, invViewOf, Prod.map_apply, Finset.restrict, sharedMulFunctionality]
      with ⟨_, ⟨_, ⟨_, _, _, w, hw, rfl⟩, rfl⟩, rfl⟩
    simp [sumReceivedMsgs_receivedScheduleOfInbox, ProbComp.sum_sampleAdditiveShares _ hw, hx]

private theorem mem_subCoalition_refl {m : ℕ} {I : Finset (Fin m)} (i : I) :
    i.val ∈ Composition.subCoalition (Function.Embedding.refl (Fin m)) I :=
  Composition.mem_subCoalition.mpr i.prop

private theorem pull_refl_pushRestrict {m : ℕ} {spec : MultiOracleSpec}
    (I : Finset (Fin m)) (sc : Schedule m spec)
    (recv : (i : Composition.subCoalition (Function.Embedding.refl (Fin m)) I) →
      sc.Received i.val)
    (i : I) :
    Composition.pullScheduleReceived (Function.Embedding.refl (Fin m)) sc rfl
        (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin m)) I sc
          recv i) =
      recv ⟨i.val, mem_subCoalition_refl i⟩ := by
  rcases i with ⟨s, hs⟩
  exact Composition.pullScheduleReceived_pushScheduleReceivedRestrict
    (Function.Embedding.refl (Fin m)) I sc recv hs

/-- Explicit coalition distinguisher for `divProtocol`: extracts party `i₀`'s embedded
`invProtocol` broadcast inbox from its `divSchedule` view and tests whether the opened sum
vanishes. -/
@[expose] def divZeroDenomDistinguisher (F : Type) [AddCommMonoid F] [DecidableEq F] (m : ℕ)
    (I : Finset (Fin m)) (i₀ : I) :
    JointDistinguisher (divSchedule F m) (fun _ => F × F) (divCoins m) (fun _ => F) I :=
  fun (views, _) =>
    let (recvInv, _) :=
      Schedule.Received.split
        (sc₁ := (invSchedule F m).map (Round.embed (Function.Embedding.refl (Fin m))))
        (views i₀).received
    let (_, _, inbox) :=
      Composition.pullScheduleReceived (Function.Embedding.refl (Fin m)) (invSchedule F m) rfl
        recvInv
    pure (decide (∑ s : Fin m, sumReceivedMsgs (allPairs m) i₀.val inbox s = 0))

/-- **Failure of `divSim` on zero-denominator inputs (`= 1` advantage):** whenever `i₀ : I` and
`∑ i, (ab i).2 = 0`, `divZeroDenomDistinguisher` achieves distinguishing advantage `1` between
`jointIdealGame` under `divSim` and `jointRealGame`. -/
theorem advantage_divProtocol_zero_denom_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {I : Finset (Fin m)} (i₀ : I) (ab : Fin m → F × F)
    (hb : ∑ i : Fin m, (ab i).2 = 0) {n : ℕ} :
    Game.advantage
        (jointIdealGame (divFunctionality F m) I (divSim F m I) ab
          (divZeroDenomDistinguisher F m I i₀) n)
        (jointRealGame (divProtocol F m) (invWorld F m) I ab
          (divZeroDenomDistinguisher F m I i₀) n) = 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt i₀.val.pos⟩
  refine Game.advantage_eq_one_of_support Bool.false_ne_true (fun b hb' => ?_) (fun b hb' => ?_)
  · supp_cases hb' [jointIdealGame, eval_idealJoint_divSim, divZeroDenomDistinguisher, invViewOf]
      with ⟨_, ⟨_, _, _, u, w, hw, rfl⟩, rfl⟩
    simp [Schedule.Received.split_append, pull_refl_pushRestrict,
      sumReceivedMsgs_receivedScheduleOfInbox, ProbComp.sum_sampleAdditiveShares _ hw, u.ne_zero]
  · supp_cases hb' [jointRealGame, realJoint_divProtocol_eq, evalWith_invProtocol,
      divZeroDenomDistinguisher, invViewOf, sharedMulFunctionality]
      with ⟨_, ⟨_, ⟨_, _, _, w, hw, rfl⟩, _, _, rfl⟩, rfl⟩
    simp [Schedule.Received.split_append, pull_refl_pushRestrict,
      sumReceivedMsgs_receivedScheduleOfInbox, ProbComp.sum_sampleAdditiveShares _ hw, hb]

/-- Explicit full-coalition (`Finset.univ`) distinguisher against `divSim`: reconstructs every
party's sub-protocol inversion output `yi` and denominator share `vi.input.2` from its
`divSchedule` view and tests whether `∑ i, yi = (∑ i, vi.input.2)⁻¹`. -/
@[expose] def divUnivInvSumDistinguisher (F : Type) [Field F] [DecidableEq F] (m : ℕ) :
    JointDistinguisher (divSchedule F m) (fun _ => F × F) (divCoins m) (fun _ => F)
      Finset.univ :=
  fun v =>
    let yi (i : Fin m) : F :=
      let vi := v.1 ⟨i, Finset.mem_univ i⟩
      let recvInv :=
        Composition.pullScheduleReceived (Function.Embedding.refl (Fin m)) (invSchedule F m) rfl
          (Schedule.Received.split
            (sc₁ := (invSchedule F m).map (Round.embed (Function.Embedding.refl (Fin m))))
            vi.received).1
      (invProtocol F m).steps.outputAt i (vi.input.2, ()) recvInv
    pure (decide ((∑ i : Fin m, yi i) =
      (∑ i : Fin m, (v.1 ⟨i, Finset.mem_univ i⟩).input.2)⁻¹))

private theorem eval_uniform_univ_sum_decide {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (target : F) :
    ((PMF.uniformOfFintype (↥(Finset.univ : Finset (Fin m)) → F)).bind fun yI =>
      PMF.pure (decide ((∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩) = target))) true =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let e : (↥(Finset.univ : Finset (Fin m)) → F) ≃ (Fin m → F) :=
    Equiv.piCongrLeft' (fun _ => F) (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hrel : (PMF.uniformOfFintype (↥(Finset.univ : Finset (Fin m)) → F)).map
      (fun yI => ∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩) =
      (PMF.uniformOfFintype (Fin m → F)).map (fun r => ∑ i : Fin m, r i) := by
    relabel_uniform e with yI
  have hsum : (PMF.uniformOfFintype (Fin m → F)).map (fun r => ∑ i : Fin m, r i) =
      PMF.uniformOfFintype F := by
    simpa [PMF.map_comp, Function.comp_def, ProbComp.eval_uniform, PMF.map, PMF.bind_const] using
      congrArg (PMF.map Prod.snd)
        (ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares (G := F) m)
  have hbm := (PMF.bind_map (PMF.uniformOfFintype (↥(Finset.univ : Finset (Fin m)) → F))
    (fun yI => ∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩)
    (fun s => PMF.pure (decide (s = target)))).symm
  simp only [Function.comp_def] at hbm
  rw [hbm, hrel, hsum, Probability.PMF.bind_pure_decide_eq_apply_true',
    PMF.uniformOfFintype_apply]

private theorem bind_divUnivInvSum_ideal_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (ab : Fin m → F × F) {n : ℕ} :
    (jointIdealGame (divFunctionality F m) Finset.univ (divSim F m Finset.univ) ab
      (divUnivInvSumDistinguisher F m) n) true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [jointIdealGame, ProbComp.eval_bind, eval_idealJoint_divSim]
  simp only [divUnivInvSumDistinguisher, pmf_norm, Schedule.Received.split_append,
    pull_refl_pushRestrict, invViewOf]
  have hinner : ∀ (yI : ↥(Finset.univ : Finset (Fin m)) → F) (u : Fˣ),
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (u : F))).bind fun w =>
        PMF.pure (decide ((∑ i : Fin m, (invProtocol F m).steps.outputAt i ((ab i).2, ())
          (Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sampleMask) i
            ((u : F) * yI ⟨(Function.Embedding.refl (Fin m)) i,
              Composition.mem_subCoalition.1 (mem_subCoalition_refl
                ⟨i, Finset.mem_univ i⟩)⟩),
           Round.receivedOracleRefl (spec := invHybridSpec F m) (op := .sharedMul) i (w i),
           receivedScheduleOfInbox i w (allPairs m))) = (∑ i : Fin m, (ab i).2)⁻¹))) =
        PMF.pure (decide ((∑ i : Fin m, yI ⟨i, Finset.mem_univ i⟩) =
          (∑ i : Fin m, (ab i).2)⁻¹)) := fun yI u =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ hw => by
      rw [Finset.sum_congr rfl fun i _ => by
        rw [outputAt_invProtocol, ProbComp.sum_sampleAdditiveShares _ hw,
          inv_mul_cancel_left₀ u.ne_zero]]
      rfl
  simp only [hinner, PMF.bind_const]
  exact eval_uniform_univ_sum_decide hm (∑ i : Fin m, (ab i).2)⁻¹

/-- **Full-coalition defect of `divSim` (`I = Finset.univ`, `1 - |F|⁻¹` advantage):** whenever
`0 < m`, `divUnivInvSumDistinguisher` achieves distinguishing advantage
`1 - (Fintype.card F : ℝ≥0)⁻¹` between `jointIdealGame` under `divSim F m Finset.univ` and
`jointRealGame` (in particular `≥ 1 / 2` for every finite field `F`). -/
theorem advantage_divProtocol_univ_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 0 < m) (ab : Fin m → F × F) {n : ℕ} :
    Game.advantage
        (jointIdealGame (divFunctionality F m) Finset.univ (divSim F m Finset.univ) ab
          (divUnivInvSumDistinguisher F m) n)
        (jointRealGame (divProtocol F m) (invWorld F m) Finset.univ ab
          (divUnivInvSumDistinguisher F m) n) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ := by
  have hid : Game.succProbability (jointIdealGame (divFunctionality F m) Finset.univ
      (divSim F m Finset.univ) ab (divUnivInvSumDistinguisher F m) n) =
      (Fintype.card F : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, bind_divUnivInvSum_ideal_eq hm ab, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  have hre : Game.succProbability (jointRealGame (divProtocol F m) (invWorld F m) Finset.univ ab
      (divUnivInvSumDistinguisher F m) n) = 1 := by
    refine Game.succProbability_eq_one_of_support fun b hb => ?_
    supp_cases hb [jointRealGame, realJoint_divProtocol_eq, divUnivInvSumDistinguisher]
      with ⟨_, ⟨res, hres, _, _, rfl⟩, rfl⟩
    have hsnd := Protocol.snd_eq_outputOfView_of_mem_support_evalWith hres
    have hsum := sum_output_invProtocol (fun i => (ab i).2) hres
    have hout : ∀ i : Fin m,
        (invProtocol F m).steps.outputAt i ((ab i).2, ()) (res.1 i).received = res.2 i := by
      intro i
      supp_cases hres [evalWith_invProtocol] with ⟨_, _, _, _, _, rfl⟩
      exact congrFun hsnd.symm i
    simp [Schedule.Received.split_append, pull_refl_pushRestrict, hout, hsum]
  rw [Game.advantage, hid, hre, NNReal.nnDist_eq,
    tsub_eq_zero_of_le (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := F))),
    zero_max]

end Cslib.Crypto.Protocols.MPC.BarIlanBeaver
