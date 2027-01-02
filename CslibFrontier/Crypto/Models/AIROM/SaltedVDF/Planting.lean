/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Target-Planting Cylinder-Sum Coupling for Salted Wesolowski VDF

Proves the per-index cylinder-sum coupling used by
`CslibFrontier.Crypto.Models.AIROM.SaltedVDF.Reduction`:

* `Cslib.Crypto.AIROM.SaltedVDF.expected_saltedVdfTrack_le_root`: over a uniform salt-`a` slice
  `h : VdfStatement G Time -> Chall`, the probability that the prover cheats with statement at
  distinct-query index `targetIdx` is bounded by the two-stage adaptive-root game
  `vdfRootStage1 a H0 h targetIdx p [] >>= vdfRootStage2 steps lOf`.
-/

namespace Cslib.Crypto.AIROM.SaltedVDF

open Cslib.Crypto.Protocols
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Public Slice-Planting and Fresh-Query Tracking Definitions -/

/-- Deterministic oracle wrapper answering from `H` while prepending each fresh salt-`a` statement
to the seen list. -/
@[expose] public def freshSaltDetOracle {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H : SaltedVdfDomain Salt G Time → Chall) :
    SaltedVdfDomain Salt G Time → StateT (List (VdfStatement G Time)) ProbComp Chall :=
  fun q seen =>
    let (a', s) := q
    let seen' := if a' = a ∧ s ∉ seen then s :: seen else seen
    pure (H (a', s), seen')

/-- Prepend `claim.stmt` to `seen` if the prover did not already query it on salt `a` (modeling the
verifier's final RO query). -/
@[expose] public def finalSeen {G Time : Type} [DecidableEq G] [DecidableEq Time]
    (claim : VdfClaim G Time) (seen : List (VdfStatement G Time)) : List (VdfStatement G Time) :=
  if claim.stmt ∈ seen then seen else claim.stmt :: seen

/-- Soundness winning predicate for `claim` against deterministic oracle `H` at salt `a`. -/
@[expose] public def vdfWinPred {Salt G Time Chall : Type} [CommGroup G] [DecidableEq G]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt) (H : SaltedVdfDomain Salt G Time → Chall)
    (claim : VdfClaim G Time) : Bool :=
  let ⟨stmt, proof⟩ := claim
  let ⟨x, y, time⟩ := stmt
  let t := steps time
  decide (y ≠ PietrzakVDF.eval x t ∧ WesolowskiVDF.verify x y proof t (lOf (H (a, stmt))))

private theorem plantSlice_update_eq_plantTarget {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H0 : SaltedVdfDomain Salt G Time → Chall) (h : VdfStatement G Time → Chall)
    (sTarget : VdfStatement G Time) (lStar : Chall) :
    plantSlice a H0 (Function.update h sTarget lStar) =
      plantTargetOracle a H0 h sTarget lStar := by
  funext ⟨a', s'⟩
  by_cases ha : a' = a
  · subst ha
    by_cases hs : s' = sTarget
    · simp [plantSlice, plantTargetOracle, hs]
    · simp [plantSlice, plantTargetOracle, hs]
  · simp [plantSlice, plantTargetOracle, ha]

/-- Running `freshSaltDetOracle` leaves the output distribution unchanged when projecting to the
returned claim. -/
public theorem map_fst_freshSaltDet {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H : SaltedVdfDomain Salt G Time → Chall)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) :
    (ProbComp.eval ((ProbOracleComp.runState p (freshSaltDetOracle a H)).run seen)).map Prod.fst =
      ProbComp.eval (ProbOracleComp.run p fun q => pure (H q)) := by
  have hmap := runWith_map_state
    (fun q s => ProbComp.eval (freshSaltDetOracle a H q s))
    (fun q (_ : Unit) => ProbComp.eval (StateT.lift (pure (H q)) ()))
    (fun _ => ()) (fun ⟨a', s⟩ st => by
      dsimp only [freshSaltDetOracle, StateT.lift, pure, StateT.pure]
      simp [ProbComp.eval_pure, PMF.pure_map]) p seen
  rw [eval_runState, ← show Prod.fst ∘ (fun z : VdfClaim G Time × List (VdfStatement G Time) =>
      (z.1, ())) = Prod.fst from rfl, ← PMF.map_comp, hmap, ← eval_runState, runState_lift,
    ProbComp.eval_map, PMF.map_comp]
  exact PMF.map_id _

private theorem freshSalt_suffix_invariant {Salt G Time Chall : Type}
    [DecidableEq Salt] [DecidableEq G] [DecidableEq Time]
    (a : Salt) (H : SaltedVdfDomain Salt G Time → Chall)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time))
    {seen seen' : List (VdfStatement G Time)} {claim : VdfClaim G Time}
    (hmem : (claim, seen') ∈
      (ProbComp.eval ((ProbOracleComp.runState p (freshSaltDetOracle a H)).run seen)).support) :
    ∃ rest, seen' = rest ++ seen := by
  rw [eval_runState] at hmem
  exact runWith_invariant (fun q s => ProbComp.eval (freshSaltDetOracle a H q s))
    (fun s => ∃ rest, s = rest ++ seen)
    (fun ⟨a', s'⟩ st ⟨rest, hst⟩ _ st' hm => by
      dsimp only [freshSaltDetOracle] at hm
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩
      by_cases hcond : a' = a ∧ s' ∉ st
      · exact ⟨s' :: rest, by rw [ite_eq_left hcond, hst, List.cons_append]⟩
      · exact ⟨rest, by rw [ite_eq_right hcond, hst]⟩)
    p seen ⟨[], by simp⟩ claim seen' hmem

/-- **Post-Target Root Extraction Coupling.** Once statement `s` has been recorded at index
`seen.length` (in query order, i.e. `(s :: seen).reverse[seen.length]?`) with challenge `lStar`
planted via `plantTargetOracle`, every subsequent winning execution whose `seen.length`-th distinct
salt-`a` statement equals the output claim yields an `lStar`-th root of
`s.y * (vdfEval s.x (steps s.time))^-1`. -/
private theorem vdfTrack_after_target_le_root {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (h : VdfStatement G Time → Chall)
    (s : VdfStatement G Time) (lStar : Chall) (seen : List (VdfStatement G Time))
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    Pr[(ProbOracleComp.runState p
        (freshSaltDetOracle a (plantSlice a H0 (Function.update h s lStar)))).run
        (s :: seen) >>= fun ⟨claim, seen'⟩ =>
        pure (vdfWinPred steps lOf a (plantSlice a H0 (Function.update h s lStar)) claim &&
          decide ((finalSeen claim seen').reverse[seen.length]? = some claim.stmt))] ≤
      Pr[ProbOracleComp.run p (fun q => pure (plantTargetOracle a H0 h s lStar q)) >>= fun claim =>
        let t := steps s.time
        let u := s.y * (PietrzakVDF.eval s.x t)⁻¹
        let w := claim.proof * (WesolowskiVDF.prove s.x t (lOf lStar))⁻¹
        pure (decide (u ≠ 1 ∧ w ^ lOf lStar = u))] := by
  let H := plantTargetOracle a H0 h s lStar
  let μ := ProbComp.eval ((ProbOracleComp.runState p (freshSaltDetOracle a H)).run (s :: seen))
  rw [plantSlice_update_eq_plantTarget]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  change (μ.map (fun z => vdfWinPred steps lOf a H z.1 &&
      decide ((finalSeen z.1 z.2).reverse[seen.length]? = some z.1.stmt)) true).toReal ≤
    ((ProbComp.eval (ProbOracleComp.run p fun q => pure (H q))).map _ true).toReal
  rw [← map_fst_freshSaltDet a H p (s :: seen), PMF.map_comp]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (Probability.PMF.map_true_mono μ fun ⟨claim, seen'⟩ hcs hw => ?_)
  obtain ⟨rest, rfl⟩ := freshSalt_suffix_invariant a H p hcs
  have hget : (finalSeen claim (rest ++ s :: seen)).reverse[seen.length]? = some s := by
    unfold finalSeen
    split_ifs <;> simp [List.reverse_append, List.reverse_cons]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hget, Option.some.injEq] at hw
  have hH : H (a, claim.stmt) = lStar := by rw [← hw.2]; simp [H, plantTargetOracle]
  simp only [vdfWinPred, hH, decide_eq_true_eq] at hw
  obtain ⟨hu, _, _, hpow⟩ := WesolowskiVDF.extractRoot_of_verify hw.1.1 hw.1.2
  simp only [Function.comp_apply, hw.2]
  exact decide_eq_true ⟨hu, hpow⟩

/-! ### Per-Index Coupling Induction -/

private noncomputable def vdfTrackProb {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) (h : VdfStatement G Time → Chall) : ℝ :=
  Pr[(ProbOracleComp.runState p (freshSaltDetOracle a (plantSlice a H0 h))).run seen >>=
    fun ⟨claim, seen'⟩ => pure (vdfWinPred steps lOf a (plantSlice a H0 h) claim &&
      decide ((finalSeen claim seen').reverse[targetIdx]? = some claim.stmt))]

private noncomputable def vdfRootProb {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) (h : VdfStatement G Time → Chall) : ℝ :=
  Pr[vdfRootStage1 a H0 h targetIdx p seen >>= vdfRootStage2 steps lOf]

private theorem prob_vdfRootStage2_some {G Time Chall : Type}
    [CommGroup G] [DecidableEq G] [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (s : VdfStatement G Time)
    (resume : Chall → ProbComp (VdfClaim G Time)) :
    Pr[vdfRootStage2 steps lOf (some (s, resume))] =
      (Fintype.card Chall : ℝ)⁻¹ * ∑ c : Chall,
        Pr[resume c >>= fun claim =>
          let t := steps s.time
          let u := s.y * (PietrzakVDF.eval s.x t)⁻¹
          let w := claim.proof * (WesolowskiVDF.prove s.x t (lOf c))⁻¹
          pure (decide (u ≠ 1 ∧ w ^ lOf c = u))] := by
  simp only [vdfRootStage2, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]

private theorem vdfTrackProb_pure {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ)
    (claim : VdfClaim G Time) (seen : List (VdfStatement G Time))
    (h : VdfStatement G Time → Chall) :
    vdfTrackProb steps lOf a H0 targetIdx (.pure claim) seen h =
      if (finalSeen claim seen).reverse[targetIdx]? = some claim.stmt then
        Pr[pure (vdfWinPred steps lOf a (plantSlice a H0 h) claim)]
      else 0 := by
  change Pr[(ProbOracleComp.runState (pure claim) _).run seen >>= _] = _
  rw [runState_pure, StateT.run_pure, pure_bind]
  split_ifs with hget
  · simp [hget]
  · simp [hget]

private theorem vdfTrackProb_inl {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall)
      (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) (h : VdfStatement G Time → Chall) :
    vdfTrackProb steps lOf a H0 targetIdx (.liftBind (Sum.inl n) cont) seen h =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1),
        vdfTrackProb steps lOf a H0 targetIdx (cont c) seen h := by
  have hs : (ProbOracleComp.runState (.liftBind (Sum.inl n) cont)
      (freshSaltDetOracle a (plantSlice a H0 h))).run seen =
      ProbComp.unifFin n >>= fun c =>
        (ProbOracleComp.runState (cont c)
          (freshSaltDetOracle a (plantSlice a H0 h))).run seen := by
    change (ProbOracleComp.runState (OracleComp.query (Sum.inl n) >>= cont) _).run seen = _
    rw [runState_bind]
    rfl
  simp only [vdfTrackProb, hs, bind_assoc, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin, ← Finset.mul_sum]

private theorem vdfTrackProb_inr {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a a' : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ) (s : VdfStatement G Time)
    (cont : Chall → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) (h : VdfStatement G Time → Chall) :
    vdfTrackProb steps lOf a H0 targetIdx (.liftBind (Sum.inr (a', s)) cont) seen h =
      vdfTrackProb steps lOf a H0 targetIdx (cont (plantSlice a H0 h (a', s)))
        (if a' = a ∧ s ∉ seen then s :: seen else seen) h := by
  have hstep : (ProbOracleComp.runState (.liftBind (Sum.inr (a', s)) cont)
      (freshSaltDetOracle a (plantSlice a H0 h))).run seen =
      (ProbOracleComp.runState (cont (plantSlice a H0 h (a', s)))
        (freshSaltDetOracle a (plantSlice a H0 h))).run
          (if a' = a ∧ s ∉ seen then s :: seen else seen) := by
    change (ProbOracleComp.runState
        (ProbOracleComp.query (spec := fun _ : SaltedVdfDomain Salt G Time => Chall)
          (a', s) >>= cont) _).run seen = _
    rw [runState_bind, runState_query, StateT.run_bind]
    simp [freshSaltDetOracle, StateT.run]
  simp only [vdfTrackProb, hstep]

private theorem vdfRootProb_pure {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ)
    (claim : VdfClaim G Time) (seen : List (VdfStatement G Time))
    (h : VdfStatement G Time → Chall) :
    vdfRootProb steps lOf a H0 targetIdx (.pure claim) seen h =
      if claim.stmt ∉ seen ∧ seen.length = targetIdx then
        (Fintype.card Chall : ℝ)⁻¹ * ∑ c : Chall,
          let t := steps claim.stmt.time
          let u := claim.stmt.y * (PietrzakVDF.eval claim.stmt.x t)⁻¹
          let w := claim.proof * (WesolowskiVDF.prove claim.stmt.x t (lOf c))⁻¹
          Pr[pure (decide (u ≠ 1 ∧ w ^ lOf c = u))]
      else 0 := by
  dsimp only [vdfRootProb, vdfRootStage1]
  split_ifs
  · rw [pure_bind, prob_vdfRootStage2_some]
    rfl
  · simp [vdfRootStage2]

private theorem vdfRootProb_inl {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall)
      (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) (h : VdfStatement G Time → Chall) :
    vdfRootProb steps lOf a H0 targetIdx (.liftBind (Sum.inl n) cont) seen h =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1),
        vdfRootProb steps lOf a H0 targetIdx (cont c) seen h := by
  simp only [vdfRootProb, vdfRootStage1, bind_assoc, ProbComp.probability_bind,
    ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin,
    ← Finset.mul_sum]

private theorem vdfRootProb_inr {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [DecidableEq G] [DecidableEq Time]
    [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a a' : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ) (s : VdfStatement G Time)
    (cont : Chall → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) (h : VdfStatement G Time → Chall) :
    vdfRootProb steps lOf a H0 targetIdx (.liftBind (Sum.inr (a', s)) cont) seen h =
      if a' ≠ a then vdfRootProb steps lOf a H0 targetIdx (cont (H0 (a', s))) seen h
      else if s ∈ seen then vdfRootProb steps lOf a H0 targetIdx (cont (h s)) seen h
      else if seen.length = targetIdx then
        (Fintype.card Chall : ℝ)⁻¹ * ∑ lStar : Chall,
          Pr[ProbOracleComp.run (cont lStar)
              (fun q' => pure (plantTargetOracle a H0 h s lStar q')) >>= fun claim =>
            let t := steps s.time
            let u := s.y * (PietrzakVDF.eval s.x t)⁻¹
            let w := claim.proof * (WesolowskiVDF.prove s.x t (lOf lStar))⁻¹
            pure (decide (u ≠ 1 ∧ w ^ lOf lStar = u))]
      else vdfRootProb steps lOf a H0 targetIdx (cont (h s)) (s :: seen) h := by
  dsimp only [vdfRootProb, vdfRootStage1]
  split_ifs
  · rfl
  · rfl
  · rw [pure_bind, prob_vdfRootStage2_some]
  · rfl

section Coupling

variable {Salt G Time Chall : Type}
  [DecidableEq Salt] [CommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] [DecidableEq Chall]

private theorem cylSum_track_pure_le (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ) (claim : VdfClaim G Time)
    (seen : List (VdfStatement G Time)) (hlen : seen.length ≤ targetIdx)
    (z : VdfStatement G Time → Chall) :
    cylSum seen.toFinset z (vdfTrackProb steps lOf a H0 targetIdx (.pure claim) seen) ≤
      cylSum seen.toFinset z (vdfRootProb steps lOf a H0 targetIdx (.pure claim) seen) := by
  rcases claim with ⟨⟨x, y, time⟩, proof⟩
  by_cases hcond : (⟨x, y, time⟩ : VdfStatement G Time) ∉ seen ∧ seen.length = targetIdx
  · rcases hcond with ⟨hns, heq⟩
    have hns' : (⟨x, y, time⟩ : VdfStatement G Time) ∉ seen.toFinset := by simpa
    have hget : (finalSeen ⟨⟨x, y, time⟩, proof⟩ seen).reverse[targetIdx]? =
        some ⟨x, y, time⟩ := by
      simp [finalSeen, hns, ← heq, List.reverse_cons]
    have ht : vdfTrackProb steps lOf a H0 targetIdx (.pure ⟨⟨x, y, time⟩, proof⟩) seen = _ :=
      funext fun h => (vdfTrackProb_pure steps lOf a H0 targetIdx _ seen h).trans (ite_eq_left hget)
    have hr : vdfRootProb steps lOf a H0 targetIdx (.pure ⟨⟨x, y, time⟩, proof⟩) seen = _ :=
      funext fun h =>
        (vdfRootProb_pure steps lOf a H0 targetIdx _ seen h).trans (ite_eq_left ⟨hns, heq⟩)
    refine le_of_eq ?_
    rw [ht, hr, cylSum_update_avg _ _ hns', cylSum_const_mul, cylSum_fin_sum]
    refine congrArg _ (Finset.sum_congr rfl fun c _ => cylSum_congr _ _ fun _ _ => ?_)
    simp [vdfWinPred, plantSlice, mul_inv_eq_one,
      (WesolowskiVDF.verify_iff (x := x) (y := y) (π := proof) (T := steps time)
        (ℓ := lOf c)).symm]
  · have hnone : (finalSeen ⟨⟨x, y, time⟩, proof⟩ seen).reverse[targetIdx]? = none := by
      unfold finalSeen
      split_ifs with hm
      · exact List.getElem?_eq_none (by simpa using hlen)
      · exact List.getElem?_eq_none (by
          simpa using Nat.succ_le_of_lt (lt_of_le_of_ne hlen fun heq => hcond ⟨hm, heq⟩))
    refine cylSum_le _ _ fun h _ => le_of_eq ?_
    rw [vdfTrackProb_pure, vdfRootProb_pure, hnone, ite_eq_right (by simp), ite_eq_right hcond]

private theorem cylSum_track_inr_le (steps : Time → ℕ) (lOf : Chall → ℕ) (a a' : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ) (s : VdfStatement G Time)
    (cont : Chall → ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall)
      (VdfClaim G Time))
    (seen : List (VdfStatement G Time)) (hlen : seen.length ≤ targetIdx)
    (z : VdfStatement G Time → Chall)
    (ih : ∀ (c : Chall) (seen' : List (VdfStatement G Time)), seen'.length ≤ targetIdx →
      ∀ z', cylSum seen'.toFinset z' (vdfTrackProb steps lOf a H0 targetIdx (cont c) seen') ≤
        cylSum seen'.toFinset z' (vdfRootProb steps lOf a H0 targetIdx (cont c) seen')) :
    cylSum seen.toFinset z
        (vdfTrackProb steps lOf a H0 targetIdx (.liftBind (Sum.inr (a', s)) cont) seen) ≤
      cylSum seen.toFinset z
        (vdfRootProb steps lOf a H0 targetIdx (.liftBind (Sum.inr (a', s)) cont) seen) := by
  rcases eq_or_ne a' a with rfl | ha
  · by_cases hs : s ∈ seen
    · exact cylSum_congr_le _ _
        (fun _ hh => by
          simp only [vdfTrackProb_inr, plantSlice, hs, not_true_eq_false, and_false, ↓reduceIte,
            hh s (List.mem_toFinset.mpr hs)])
        (fun _ hh => by
          simp only [vdfRootProb_inr, ne_eq, not_true_eq_false, ↓reduceIte, hs,
            hh s (List.mem_toFinset.mpr hs)])
        (ih (z s) seen hlen z)
    · have hs' : s ∉ seen.toFinset := by simpa
      by_cases heq : seen.length = targetIdx
      · rw [cylSum_congr _ _ (g₂ := fun h =>
            vdfTrackProb steps lOf a' H0 targetIdx (cont (h s)) (s :: seen) h)
            fun _ _ => by simp only [vdfTrackProb_inr, plantSlice, hs, not_false_eq_true,
              and_self, ↓reduceIte],
          cylSum_update_avg _ _ hs']
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lStar _ =>
          cylSum_le _ _ fun h _ => by
            simpa only [vdfTrackProb, Function.update_self, ← heq] using
              vdfTrack_after_target_le_root steps lOf a' H0 h s lStar seen (cont lStar))
          (by positivity)).trans_eq ?_
        rw [← cylSum_fin_sum, ← cylSum_const_mul]
        exact cylSum_congr _ _ fun _ _ => by
          simp only [vdfRootProb_inr, ne_eq, not_true_eq_false, ↓reduceIte, hs, heq]
      · exact cylSum_split_le seen z hs
          (fun _ _ hc => by
            simp only [vdfTrackProb_inr, plantSlice, hs, not_false_eq_true, and_self, ↓reduceIte,
              hc])
          (fun _ _ hc => by
            simp only [vdfRootProb_inr, ne_eq, not_true_eq_false, ↓reduceIte, hs, heq, hc])
          fun c => ih c (s :: seen) (Nat.succ_le_of_lt (lt_of_le_of_ne hlen heq))
            (Function.update z s c)
  · exact cylSum_congr_le _ _
      (fun _ _ => by simp only [vdfTrackProb_inr, plantSlice, ha, false_and, ↓reduceIte])
      (fun _ _ => by rw [vdfRootProb_inr, ite_eq_left ha])
      (ih (H0 (a', s)) seen hlen z)

end Coupling

private theorem cylSum_vdfTrack_le_root {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall] [DecidableEq Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    ∀ (seen : List (VdfStatement G Time)), seen.length ≤ targetIdx →
      ∀ (z : VdfStatement G Time → Chall),
        cylSum seen.toFinset z (vdfTrackProb steps lOf a H0 targetIdx p seen) ≤
          cylSum seen.toFinset z (vdfRootProb steps lOf a H0 targetIdx p seen) := by
  induction p with
  | pure claim => exact cylSum_track_pure_le steps lOf a H0 targetIdx claim
  | liftBind q cont ih =>
    intro seen hlen z
    cases q with
    | inl n =>
      rw [funext (vdfTrackProb_inl steps lOf a H0 targetIdx n cont seen),
        funext (vdfRootProb_inl steps lOf a H0 targetIdx n cont seen),
        cylSum_const_mul, cylSum_const_mul, cylSum_fin_sum, cylSum_fin_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c seen hlen z)
        (by positivity)
    | inr q =>
      rcases q with ⟨a', s⟩
      exact cylSum_track_inr_le steps lOf a a' H0 targetIdx s cont seen hlen z ih

/-- **Per-Index Salt-Slice Target-Planting Coupling.** Averaged over a uniform salt-`a` slice
`h : VdfStatement G Time -> Chall`, the probability that `p` wins `vdfWinPred` with its output
statement appearing at index `targetIdx` of `(finalSeen claim seen').reverse` is at most the
success probability of `vdfRootStage1 a H0 h targetIdx p [] >>= vdfRootStage2 steps lOf`. -/
public theorem expected_saltedVdfTrack_le_root {Salt G Time Chall : Type}
    [DecidableEq Salt] [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype Time] [DecidableEq Time] [Fintype Chall] [Nonempty Chall]
    (steps : Time → ℕ) (lOf : Chall → ℕ) (a : Salt)
    (H0 : SaltedVdfDomain Salt G Time → Chall) (targetIdx : ℕ)
    (p : ProbOracleComp (fun _ : SaltedVdfDomain Salt G Time => Chall) (VdfClaim G Time)) :
    (∑ h : VdfStatement G Time → Chall, (uniformOracle (VdfStatement G Time) Chall h).toReal *
      Pr[(ProbOracleComp.runState p (freshSaltDetOracle a (plantSlice a H0 h))).run [] >>=
        fun ⟨claim, seen'⟩ => pure (vdfWinPred steps lOf a (plantSlice a H0 h) claim &&
          decide ((finalSeen claim seen').reverse[targetIdx]? = some claim.stmt))]) ≤
    ∑ h : VdfStatement G Time → Chall, (uniformOracle (VdfStatement G Time) Chall h).toReal *
      Pr[vdfRootStage1 a H0 h targetIdx p [] >>= vdfRootStage2 steps lOf] := by
  classical
  have hc := cylSum_vdfTrack_le_root steps lOf a H0 targetIdx p [] (Nat.zero_le _)
    (fun _ => Classical.choice ‹Nonempty Chall›)
  simpa only [List.toFinset_nil, cylSum, vdfTrackProb, vdfRootProb, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, ↓reduceIte] using hc

end Cslib.Crypto.AIROM.SaltedVDF
