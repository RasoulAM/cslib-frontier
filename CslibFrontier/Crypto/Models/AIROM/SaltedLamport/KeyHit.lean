/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Planting
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Positivity

/-!
# Internal Key-Hit Decomposition Helpers for Salted Lamport

Decomposes a planted salted Lamport execution (`plantAll`) into a key-hit/key-guess bad event
(`badKeyProg`, averaging to at most `(2 * T + 1) / |K|` over `sk`) and a blind target-preimage
game (`blindWin`) that answers revealed coordinates via `ProbOracleComp.simulate` and
`interceptHandler`.
-/

namespace Cslib.Crypto.AIROM.SaltedLamport.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K R State : Type} {L : ℕ}

/-! ### Predicates, Continuations, and Basic Helpers -/

/-- Pick a differing index `i : Fin L` between `m1` and `m2` (falling back to `0` when equal). -/
private noncomputable def firstDiff (hL : 0 < L) (m1 m2 : BitString L) : Fin L :=
  open scoped Classical in
  if h : ∃ i : Fin L, m1 i ≠ m2 i then Classical.choose h else ⟨0, hL⟩

private theorem firstDiff_spec (hL : 0 < L) {m1 m2 : BitString L} (hne : m1 ≠ m2) :
    m1 (firstDiff hL m1 m2) ≠ m2 (firstDiff hL m1 m2) := by
  classical
  have hex : ∃ i : Fin L, m1 i ≠ m2 i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  unfold firstDiff
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Exact probability that a uniform function `iota -> K` matches `v` at coordinate `i`. -/
public theorem avg_eq_coord_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype K] [Nonempty K] [DecidableEq K] (i : ι) (v : K) :
    (Fintype.card (ι → K) : ℝ)⁻¹ * ∑ f : ι → K, (if f i = v then (1 : ℝ) else 0) =
      1 / (Fintype.card K : ℝ) := by
  have h := uniformOracle_cylinder_toReal (D := ι) (R := K) {i} (fun _ => v)
  rw [Probability.PMF.toOuterMeasure_apply_toReal] at h
  simp only [Finset.card_singleton, pow_one] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : f i = v
  · simp [uniformOracle, hf]
  · simp [hf]

/-- Stage-1 key-hit predicate matching `(a, ib, sk ib)`. -/
private def badKeyPred1 [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (sk : LamportSK L K) : LamportOracleDom Salt L K → Bool :=
  fun (a', ib, k) => decide (a' = a ∧ k = sk ib)

/-- Stage-2 unrevealed key-hit predicate matching `(a, (i, b), sk (i, b))` with `b != m0 i`. -/
private def badKeyPred2 [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (m0 : BitString L) (sk : LamportSK L K) : LamportOracleDom Salt L K → Bool :=
  fun (a', (i, b), k) => decide (a' = a ∧ b ≠ m0 i ∧ k = sk (i, b))

/-- Predicate stating that `f` avoids the target public key `y` on all salt-`a` entries of `S`. -/
@[expose] public def avoidsTargets (a : Salt) (y : LamportPK L R)
    (S : Finset (LamportOracleDom Salt L K)) (f : LamportOracleDom Salt L K → R) : Prop :=
  ∀ a' ib k, (a', ib, k) ∈ S → a' = a → f (a', ib, k) ≠ y ib

/-- Stage-2 key-guess continuation after the adversary outputs its second-stage action. -/
private noncomputable def badKeyCont2 [DecidableEq K] (hL : 0 < L) (m0 : BitString L)
    (sk : LamportSK L K) : SaltedLamportQuery L K State → ProbComp Bool
  | .sign _ _ => pure false
  | .forge m sig =>
    if m ≠ m0 then
      let i0 : Fin L := firstDiff hL m m0
      pure (decide (sig i0 = sk (i0, m i0)))
    else pure false

/-- Single blind preimage check against target `y ib` at query `(a, ib, k)`. -/
private def blindForge [DecidableEq R] (a : Salt) (y : LamportPK L R)
    (ib : Fin L × Bool) (k : K) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool :=
  ProbOracleComp.query (a, ib, k) >>= fun r => pure (decide (r = y ib))

/-- Stage-2 blind forgery continuation after the adversary outputs its second-stage action. -/
private noncomputable def blindCont2 [DecidableEq R] (hL : 0 < L) (a : Salt)
    (y : LamportPK L R) (m0 : BitString L) :
    SaltedLamportQuery L K State → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
  | .sign _ _ => pure false
  | .forge m sig =>
    if m ≠ m0 then
      let i0 : Fin L := firstDiff hL m m0
      blindForge a y (i0, m i0) (sig i0)
    else pure false

/-- Key-hit and unrevealed-key-guess bad event across both stages of the `EUF-1-CMA` game. -/
public noncomputable def badKeyProg [DecidableEq Salt] [DecidableEq K] (hL : 0 < L)
    (a : Salt) (sk : LamportSK L K) (y : LamportPK L R) (H : LamportOracleDom Salt L K → R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    ProbComp Bool :=
  evalLatch H (badKeyPred1 a sk) false (B ⟨a, y, none⟩) fun
    | .forge m sig =>
      let i0 : Fin L := ⟨0, hL⟩
      pure (decide (sig i0 = sk (i0, m i0)))
    | .sign m0 st =>
      let skRev : LamportSig L K := lamportSign sk m0
      evalLatch (plantRevSq a m0 skRev H y) (badKeyPred2 a m0 sk) false
        (B ⟨a, y, some (st, skRev)⟩) (badKeyCont2 hL m0 sk)

/-- Blind target-preimage experiment produced after separating key-recovery hits. -/
public noncomputable def blindWin [DecidableEq Salt] [DecidableEq K] [DecidableEq R]
    (hL : 0 < L) (a : Salt) (sk : LamportSK L K) (y : LamportPK L R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool :=
  B ⟨a, y, none⟩ >>= fun
    | .forge m sig =>
      let i0 : Fin L := ⟨0, hL⟩
      blindForge a y (i0, m i0) (sig i0)
    | .sign m0 st =>
      let skRev : LamportSig L K := lamportSign sk m0
      ProbOracleComp.simulate (interceptHandler a m0 skRev y) (B ⟨a, y, some (st, skRev)⟩) >>=
        blindCont2 hL a y m0

/-! ### Pointwise Decomposition into `badKeyProg` and `blindWin` -/

private theorem verify_split_le [DecidableEq Salt] [DecidableEq K] [DecidableEq R]
    (a : Salt) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R)
    (m : BitString L) (sig : LamportSig L K) (i0 : Fin L) :
    Pr[(pure (lamportVerify y a (plantAll a sk H y) m sig) : ProbComp Bool)] ≤
      Pr[(pure (decide (sig i0 = sk (i0, m i0))) : ProbComp Bool)] +
        Pr[(pure (decide (H (a, (i0, m i0), sig i0) = y (i0, m i0))) : ProbComp Bool)] := by
  by_cases hv : lamportVerify y a (plantAll a sk H y) m sig = true
  · have hi : plantAll a sk H y (a, (i0, m i0), sig i0) = y (i0, m i0) := by
      simpa [lamportVerify] using decide_eq_true_eq.mp hv i0
    by_cases hsk : sig i0 = sk (i0, m i0)
    · simp only [hv, hsk, decide_true, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte,
        ENNReal.toReal_one, le_add_iff_nonneg_right, ENNReal.toReal_nonneg]
    · have hh : H (a, (i0, m i0), sig i0) = y (i0, m i0) := by simpa [plantAll, hsk] using hi
      simp only [hv, hsk, hh, decide_true, decide_false, ProbComp.eval_pure, PMF.pure_apply,
        ↓reduceIte, Bool.true_eq_false, ENNReal.toReal_one, ENNReal.toReal_zero, zero_add, le_refl]
  · simp only [Bool.eq_false_iff.mpr hv, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toReal_zero]
    positivity

private theorem plantAll_eq_plantRevSq_of_badKeyPred2_false
    [DecidableEq Salt] [DecidableEq K] (a : Salt) (m0 : BitString L) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R)
    (q : LamportOracleDom Salt L K) (hq : badKeyPred2 a m0 sk q = false) :
    plantAll a sk H y q = plantRevSq a m0 (lamportSign sk m0) H y q := by
  rcases q with ⟨a', ⟨i, b⟩, k⟩
  have hnot := decide_eq_false_iff_not.mp hq
  by_cases h1 : a' = a ∧ k = sk (i, b)
  · have hm : b = m0 i := by_contra fun hn => hnot ⟨h1.1, hn, h1.2⟩
    subst hm
    simp [plantAll, plantRevSq, lamportSign, h1.1, h1.2]
  · have h2 : ¬ (a' = a ∧ b = m0 i ∧ k = lamportSign sk m0 i) := by
      rintro ⟨ha, hm, hk⟩
      subst hm
      exact h1 ⟨ha, hk⟩
    simp [plantAll, plantRevSq, h1, h2]

private theorem real_stage2_le_blind [DecidableEq Salt] [DecidableEq K] [DecidableEq R]
    (hL : 0 < L) (a : Salt) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R) (m0 : BitString L) (st : State)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    let skRev : LamportSig L K := lamportSign sk m0
    Pr[(B ⟨a, y, some (st, skRev)⟩ >>= fun
        | .sign _ _ => pure false
        | .forge m sig =>
          pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)).run
        fun x => pure (plantAll a sk H y x)] ≤
      Pr[evalLatch (plantRevSq a m0 skRev H y) (badKeyPred2 a m0 sk) false
          (B ⟨a, y, some (st, skRev)⟩) (badKeyCont2 hL m0 sk)] +
        Pr[(ProbOracleComp.simulate (interceptHandler a m0 skRev y)
            (B ⟨a, y, some (st, skRev)⟩) >>= blindCont2 hL a y m0).run fun x => pure (H x)] := by
  intro skRev
  have hc2 : (ProbOracleComp.simulate (interceptHandler a m0 skRev y)
        (B ⟨a, y, some (st, skRev)⟩) >>= blindCont2 hL a y m0).run (fun x => pure (H x)) =
      (B ⟨a, y, some (st, skRev)⟩ >>= blindCont2 hL a y m0).run
        (fun x => pure (plantRevSq a m0 skRev H y x)) := by
    rw [run_bind, run_bind, run_simulate_intercept]
    refine congrArg (_ >>= ·) (funext fun
      | .sign _ _ => rfl
      | .forge m sig => by
        dsimp only [blindCont2, blindForge]
        by_cases hne : m ≠ m0
        · simp only [ite_eq_left hne, run_bind, run_query, run_pure, pure_bind, plantRevSq,
            firstDiff_spec hL hne, false_and, and_false, ↓reduceIte]
        · simp [ite_eq_right hne])
  rw [hc2]
  refine run_plant_le_evalLatch (plantAll a sk H y) (plantRevSq a m0 skRev H y)
    (badKeyPred2 a m0 sk) (plantAll_eq_plantRevSq_of_badKeyPred2_false a m0 sk H y)
    (p := B ⟨a, y, some (st, skRev)⟩) _ _ _ fun
      | .sign _ _ => by simp [badKeyCont2, blindCont2, run_pure]
      | .forge m sig => by
        dsimp only [badKeyCont2, blindCont2, blindForge]
        by_cases hne : m ≠ m0
        · simp only [decide_eq_true hne, Bool.true_and, ite_eq_left hne, run_bind, run_query,
            run_pure, pure_bind, plantRevSq, firstDiff_spec hL hne, false_and, and_false,
            ↓reduceIte]
          exact verify_split_le a sk H y m sig (firstDiff hL m m0)
        · simp [hne, run_pure]

/-- Pointwise separation of a planted execution into `badKeyProg` and `blindWin`. -/
public theorem real_le_badKey_add_blindWin [DecidableEq Salt] [DecidableEq K]
    [Nonempty R] [DecidableEq R] (hL : 0 < L) (a : Salt) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    Pr[(saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x)] ≤
      Pr[badKeyProg hL a sk y H B] + Pr[(blindWin hL a sk y B).run fun x => pure (H x)] := by
  rw [run_saltedLamportBody, show lamportPk a (plantAll a sk H y) sk = y from
    funext fun ib => by simp [lamportPk, plantAll], badKeyProg, blindWin]
  dsimp only
  let c₁ : SaltedLamportQuery L K State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
    | .forge m sig => pure (lamportVerify y a (plantAll a sk H y) m sig)
    | .sign m0 st => B ⟨a, y, some (st, lamportSign sk m0)⟩ >>= fun
        | .sign _ _ => pure false
        | .forge m sig => pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)
  let c₂ : SaltedLamportQuery L K State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
    | .forge m sig => blindForge a y (⟨0, hL⟩, m ⟨0, hL⟩) (sig ⟨0, hL⟩)
    | .sign m0 st =>
      ProbOracleComp.simulate (interceptHandler a m0 (lamportSign sk m0) y)
        (B ⟨a, y, some (st, lamportSign sk m0)⟩) >>= blindCont2 hL a y m0
  have hbody : (B ⟨a, y, none⟩).run (fun x => pure (plantAll a sk H y x)) >>= (fun
      | .forge m sig => pure (lamportVerify y a (plantAll a sk H y) m sig)
      | .sign m0 st =>
        (B ⟨a, y, some (st, lamportSign sk m0)⟩).run (fun x => pure (plantAll a sk H y x)) >>=
          fun
          | .sign _ _ => pure false
          | .forge m sig => pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)) =
      (B ⟨a, y, none⟩ >>= c₁).run (fun x => pure (plantAll a sk H y x)) := by
    rw [run_bind]
    refine congrArg (_ >>= ·) (funext fun
      | .forge _ _ => rfl
      | .sign _ _ => by
        rw [run_bind]
        refine congrArg (_ >>= ·) (funext fun r => ?_)
        cases r
        · rfl
        · rfl)
  refine (congrArg (fun p : ProbComp Bool => Pr[p]) hbody).trans_le ?_
  refine (run_plant_le_evalLatch (plantAll a sk H y) H (badKeyPred1 a sk)
    (fun ⟨a', ib, k⟩ hq => by simp [plantAll, decide_eq_false_iff_not.mp hq])
    (p := B ⟨a, y, none⟩) c₁ c₂
    (fun
      | .forge m sig => pure (decide (sig ⟨0, hL⟩ = sk (⟨0, hL⟩, m ⟨0, hL⟩)))
      | .sign m0 st =>
        let skRev : LamportSig L K := lamportSign sk m0
        evalLatch (plantRevSq a m0 skRev H y) (badKeyPred2 a m0 sk) false
          (B ⟨a, y, some (st, skRev)⟩) (badKeyCont2 hL m0 sk))
    fun
      | .forge m sig => by
        simp only [c₁, c₂, blindForge, run_bind, run_query, run_pure, pure_bind]
        exact verify_split_le a sk H y m sig ⟨0, hL⟩
      | .sign m0 st => real_stage2_le_blind hL a sk H y m0 st B).trans_eq (by rw [run_bind])

/-! ### Averaging Bound for `badKeyProg` -/

private theorem prob_eval_pure_decide_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype K] [Nonempty K] [DecidableEq K] (i : ι) (v : K) :
    (Fintype.card (ι → K) : ℝ)⁻¹ * ∑ f : ι → K, Pr[(pure (decide (v = f i)) : ProbComp Bool)] =
      1 / (Fintype.card K : ℝ) := by
  rw [← avg_eq_coord_eq i v]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : f i = v
  · subst hf
    simp [ProbComp.eval_pure, PMF.pure_apply]
  · simp [ProbComp.eval_pure, PMF.pure_apply, hf, Ne.symm hf]

private theorem avg_badKeyStage2_le [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq Salt] {T : ℕ} (hL : 0 < L) (a : Salt) (y : LamportPK L R)
    (H : LamportOracleDom Salt L K → R) (m0 : BitString L) (st : State)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K,
      Pr[let skRev := lamportSign sk m0
         evalLatch (plantRevSq a m0 skRev H y) (badKeyPred2 a m0 sk) false
           (B ⟨a, y, some (st, skRev)⟩) (badKeyCont2 hL m0 sk)] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hSig_pos : (0 : ℝ) < Fintype.card (LamportSig L K) := by
    exact_mod_cast Fintype.card_pos (α := LamportSig L K)
  rw [← Fintype.sum_equiv (splitSKEquiv m0) _ _ (fun _ => rfl), Fintype.sum_prod_type,
    show Fintype.card (LamportSK L K) =
      Fintype.card (LamportSig L K) * Fintype.card (LamportSig L K) by
        rw [← Fintype.card_congr (splitSKEquiv m0), Fintype.card_prod],
    Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ =>
    ((T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ)) fun skRev _ => ?_)
    (by positivity)).trans_eq ?_
  · have hrew (skU : LamportSig L K) : lamportSign (splitSKEquiv m0 (skRev, skU)) m0 = skRev :=
      funext fun _ => by simp [splitSKEquiv, mergeSK, lamportSign]
    simp_rw [hrew]
    refine (avg_evalLatch_le (ι := LamportSig L K) (plantRevSq a m0 skRev H y)
      (fun skU => badKeyPred2 a m0 (mergeSK m0 skRev skU)) (hB ⟨a, y, some (st, skRev)⟩)
      (fun skU => badKeyCont2 hL m0 (mergeSK m0 skRev skU))
      (C := 1 / (Fintype.card K : ℝ))
      (fun ⟨a', ⟨i, b⟩, k⟩ => by
        by_cases hc : a' = a ∧ b ≠ m0 i
        · simpa [badKeyPred2, mergeSK, hc, eq_comm] using
            (avg_eq_coord_eq (ι := Fin L) (K := K) i k).le
        · have hfalse (skU : LamportSig L K) :
              badKeyPred2 a m0 (mergeSK m0 skRev skU) (a', (i, b), k) = false :=
            decide_eq_false fun ⟨ha, hb, _⟩ => hc ⟨ha, hb⟩
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero]
          positivity)
      (fun
        | .sign _ _ => by simp [badKeyCont2, ProbComp.eval_pure, PMF.pure_apply]
        | .forge m sig => by
          dsimp only [badKeyCont2]
          by_cases hne : m ≠ m0
          · simp only [ite_eq_left hne, mergeSK, firstDiff_spec hL hne, ↓reduceIte]
            exact (prob_eval_pure_decide_eq (firstDiff hL m m0) (sig (firstDiff hL m m0))).le
          · simp [ite_eq_right hne, ProbComp.eval_pure, PMF.pure_apply])).trans_eq ?_
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hSig_pos.ne']

/-- Average of `badKeyProg` over a uniform Lamport secret key `sk` is at most
`(2 * T + 1) / |K|`. -/
private theorem avg_badKeyProg_le [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq Salt] {T : ℕ} (hL : 0 < L) (a : Salt) (y : LamportPK L R)
    (H : LamportOracleDom Salt L K → R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K, Pr[badKeyProg hL a sk y H B] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let next1 (sk : LamportSK L K) : SaltedLamportQuery L K State → ProbComp Bool
    | .forge m sig => pure (decide (sig ⟨0, hL⟩ = sk (⟨0, hL⟩, m ⟨0, hL⟩)))
    | .sign m0 st =>
      let skRev : LamportSig L K := lamportSign sk m0
      evalLatch (plantRevSq a m0 skRev H y) (badKeyPred2 a m0 sk) false
        (B ⟨a, y, some (st, skRev)⟩) (badKeyCont2 hL m0 sk)
  refine (avg_evalLatch_le (ι := LamportSK L K) H (badKeyPred1 a) (hB ⟨a, y, none⟩) next1
    (C := ((T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ))
    (fun ⟨a', ib, k⟩ => by
      by_cases ha : a' = a
      · simpa [badKeyPred1, ha, eq_comm] using
          (avg_eq_coord_eq (ι := Fin L × Bool) (K := K) ib k).le
      · have hfalse (sk : LamportSK L K) : badKeyPred1 a sk (a', ib, k) = false :=
          decide_eq_false fun ⟨h, _⟩ => ha h
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero]
        positivity)
    (fun
      | .forge m sig =>
        (prob_eval_pure_decide_eq (ι := Fin L × Bool)
          (⟨0, hL⟩, m ⟨0, hL⟩) (sig ⟨0, hL⟩)).le.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos T) (by positivity))
      | .sign m0 st => avg_badKeyStage2_le hL a y H m0 st B hB)).trans_eq ?_
  push_cast
  ring

/-- Averages `avg_badKeyProg_le` over uniform salt `a`, public key `y`, and `O.toPMF`. -/
public theorem avg_badKeyProg_total_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] {P T : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) (hL : 0 < L)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
      ∑ sk : LamportSK L K, (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
        ∑ H : LamportOracleDom Salt L K → R,
          (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hPK_pos : (0 : ℝ) < Fintype.card (LamportPK L R) := by
    exact_mod_cast Fintype.card_pos (α := LamportPK L R)
  have hinner (a : Salt) :
      (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K,
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
          ∑ H : LamportOracleDom Salt L K → R,
            (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    have hswap : (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K,
          (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
            ∑ H : LamportOracleDom Salt L K → R,
              (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] =
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
          ∑ H : LamportOracleDom Salt L K → R, (O.toPMF H).toReal *
            ((Fintype.card (LamportSK L K) : ℝ)⁻¹ *
              ∑ sk : LamportSK L K, Pr[badKeyProg hL a sk y H B]) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
      (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (avg_badKeyProg_le hL a y H B hB) ENNReal.toReal_nonneg).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]))
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hPK_pos.ne']
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hinner a)
    (by positivity)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hSalt_pos.ne']

/-! ### Blind Target-Preimage Bound -/

private theorem cylinderAcc_query_hitTargets_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P m : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) {a : Salt}
    {y : LamportPK L R} (hyI : avoidsTargets a y O.fixed O.vals)
    {J : Finset (LamportOracleDom Salt L K)} (hJI : Disjoint J O.fixed)
    {z : LamportOracleDom Salt L K → R} (hyJ : avoidsTargets a y J z)
    {qa : Salt} {qib : Fin L × Bool} {qk : K}
    (f : R → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool)
    (hstep : ∀ J' z' r, Disjoint J' O.fixed → avoidsTargets a y J' z' →
      (qa = a → r ≠ y qib) →
      cylinderAcc O.toPMF J' z' (f r) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr (qa, qib, qk)) >>= f) ≤
      ((m + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  let q : LamportOracleDom Salt L K := (qa, qib, qk)
  have hm := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
    (show (0 : ℝ) ≤ (Fintype.card R : ℝ) ^ (J.card + 1) by positivity)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ h => (O.mem_support_toPMF_iff _).mp h) hqI]
    exact (hstep J z (O.vals q) hJI hyJ (hyI qa qib qk hqI)).trans hm
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (hstep J z (z q) hJI hyJ (hyJ qa qib qk hqJ)).trans hm
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  rw [cylinderAcc_split_coord O.toPMF z hqJ f]
  refine (Finset.sum_le_sum (g := fun r =>
    (if r = y qib then 1 / (Fintype.card R : ℝ) ^ (J.card + 1) else 0) +
      (m : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 2)) fun r _ => ?_).trans_eq ?_
  · by_cases hry : r = y qib
    · rw [ite_eq_left hry, ← Finset.card_insert_of_notMem hqJ,
        ← O.toPMF_cylinder_toReal hJI' (Function.update z q r)]
      exact (cylinderAcc_le_cylinder _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hry, zero_add]
      have hyIns : avoidsTargets a y (insert q J) (Function.update z q r) :=
        fun a' ib' k' hu hua => (Finset.mem_insert.mp hu).elim
          (fun h => by
            dsimp only [q] at h
            cases h
            simp [q, hry])
          (fun h => by
            simp [show (a', ib', k') ≠ q from fun e => hqJ (e ▸ h), hyJ a' ib' k' h hua])
      exact (hstep _ _ r hJI' hyIns (fun _ => hry)).trans_eq
        (by rw [Finset.card_insert_of_notMem hqJ])
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ite_eq_left (Finset.mem_univ _), pow_succ _ (J.card + 1), ← mul_div_assoc,
      mul_comm (Fintype.card R : ℝ), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr
        Fintype.card_ne_zero), ← add_div, Nat.cast_add, Nat.cast_one, add_comm]

private theorem cylinderAcc_bind_hitTargets_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P k m : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) {a : Salt}
    {y : LamportPK L R} (hyI : avoidsTargets a y O.fixed O.vals)
    {α : Type} {p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α}
    (hp : p.IsQueryBounded k)
    (cont : α → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool)
    (hcont : ∀ v J z, Disjoint J O.fixed → avoidsTargets a y J z →
      cylinderAcc O.toPMF J z (cont v) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1)) :
    ∀ J z, Disjoint J O.fixed → avoidsTargets a y J z →
      cylinderAcc O.toPMF J z (p >>= cont) ≤
        ((k + m : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure v n =>
    intro J z hJI hyJ
    exact (hcont v J z hJI hyJ).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left m n) (by positivity))
  | liftBind q contP n _ ih =>
    intro J z hJI hyJ
    rw [bind_assoc]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl, Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J z hJI hyJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      rcases q with ⟨qa, qib, qk⟩
      simp only [Sum.elim_inr]
      refine (cylinderAcc_query_hitTargets_le (m := n + m) O hyI hJI hyJ _
        fun J' z' r hJ' hyJ' _ => ih r J' z' hJ' hyJ').trans_eq ?_
      congr 2
      omega

private theorem cylinderAcc_blindForge_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) {a : Salt} {y : LamportPK L R}
    (hyI : avoidsTargets a y O.fixed O.vals) (ib : Fin L × Bool) (k : K)
    {J : Finset (LamportOracleDom Salt L K)} {z : LamportOracleDom Salt L K → R}
    (hJI : Disjoint J O.fixed) (hyJ : avoidsTargets a y J z) :
    cylinderAcc O.toPMF J z (blindForge a y ib k) ≤
      (1 : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  simpa only [blindForge, ProbOracleComp.query, zero_add, Nat.cast_one] using
    cylinderAcc_query_hitTargets_le (m := 0) O hyI hJI hyJ
      (qa := a) (qib := ib) (qk := k) (fun r => pure (decide (r = y ib))) fun _ _ r _ _ hr => by
        rw [decide_eq_false (hr rfl), cylinderAcc_pure_false]
        simp

private theorem cylinderAcc_blindCont2_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) (hL : 0 < L)
    {a : Salt} {y : LamportPK L R} (hyI : avoidsTargets a y O.fixed O.vals)
    (m0 : BitString L) (resp2 : SaltedLamportQuery L K State)
    (J' : Finset (LamportOracleDom Salt L K)) (z' : LamportOracleDom Salt L K → R)
    (hJ' : Disjoint J' O.fixed) (hyJ' : avoidsTargets a y J' z') :
    cylinderAcc O.toPMF J' z' (blindCont2 hL a y m0 resp2) ≤
      ((1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1) := by
  cases resp2 with
  | sign _ _ =>
    dsimp only [blindCont2]
    rw [cylinderAcc_pure_false]
    positivity
  | forge m sig =>
    dsimp only [blindCont2]
    by_cases hne : m ≠ m0
    · rw [ite_eq_left hne, Nat.cast_one]
      exact cylinderAcc_blindForge_le O hyI
        (firstDiff hL m m0, m (firstDiff hL m m0)) (sig (firstDiff hL m m0)) hJ' hyJ'
    · rw [ite_eq_right hne, cylinderAcc_pure_false]
      positivity

/-- Bounds the blind target-preimage experiment `blindWin` against an oracle `O` whose fixed
points on salt `a` avoid the target public key `y`. -/
public theorem prob_blindWin_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P T : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P)
    (hL : 0 < L) (a : Salt) (sk : LamportSK L K) (y : LamportPK L R)
    (hyI : avoidsTargets a y O.fixed O.vals)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have h0 := cylinderAcc_bind_hitTargets_le (k := T) (m := T + 1) O hyI (hB ⟨a, y, none⟩)
    (fun
      | .forge m sig => blindForge a y (⟨0, hL⟩, m ⟨0, hL⟩) (sig ⟨0, hL⟩)
      | .sign m0 st =>
        ProbOracleComp.simulate (interceptHandler a m0 (lamportSign sk m0) y)
          (B ⟨a, y, some (st, lamportSign sk m0)⟩) >>= blindCont2 hL a y m0)
    (fun
      | .forge m sig, J, z, hJI, hyJ =>
        (cylinderAcc_blindForge_le O hyI (⟨0, hL⟩, m ⟨0, hL⟩) (sig ⟨0, hL⟩) hJI hyJ).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos T) (by positivity))
      | .sign m0 st, J, z, hJI, hyJ =>
        cylinderAcc_bind_hitTargets_le (k := T) (m := 1) O hyI
          (isQueryBounded_simulate_intercept a m0 (lamportSign sk m0) y (hB ⟨a, y, some (st, _)⟩))
          (blindCont2 hL a y m0) (cylinderAcc_blindCont2_le O hL hyI m0) J z hJI hyJ)
    ∅ O.vals (Finset.disjoint_empty_left _) (by simp [avoidsTargets])
  rw [cylinderAcc_empty, Finset.card_empty, zero_add, pow_one] at h0
  refine h0.trans_eq ?_
  congr 2
  omega

end Cslib.Crypto.AIROM.SaltedLamport.Internal
