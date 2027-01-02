/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCALoop
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.FieldSimp

/-!
# Trapdoor-Free Decapsulation Simulation Bound for Salted Explicit-Rejection KEM

On any salt `a` disjoint from `O.fixed`, this module combines the pointwise per-round forgery
bound of `CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCALoop` with a unified cylinder invariant
on the uniform `a`-slice to bound the distinguishing gap between `saltedKEMCCARealLoop` and
`saltedKEMCCASimLoop` by `q / 2 ^ kLen` for all three challenge modes (real, ideal, and blind).

## Main results

* `Cslib.Crypto.AIROM.adv_unfixed_ccaReal_sim_le`: real challenge gap `<= q / 2 ^ kLen`.
* `Cslib.Crypto.AIROM.adv_unfixed_ccaIdeal_sim_le`: ideal-key challenge gap `<= q / 2 ^ kLen`.
* `Cslib.Crypto.AIROM.adv_unfixed_ccaBlind_sim_le`: blind-`(t, u)` challenge gap `<= q / 2 ^ kLen`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Uniform Salt-Slice Simulation and Cylinder Forgery Bound -/

section SliceCylinder

variable {Salt PK X State : Type} {kLen : ℕ}

private def plantSalt [DecidableEq Salt] (a : Salt)
    (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (h : (PK × X) ⊕ (PK × X) → BitString kLen) :
    SaltedKEMDomain Salt PK X → BitString kLen :=
  fun (a', q) => if a' = a then h q else H (a', q)

private def sliceHandler [DecidableEq Salt] (a : Salt)
    (H : SaltedKEMDomain Salt PK X → BitString kLen) :
    SaltedKEMDomain Salt PK X →
      ProbOracleComp (fun _ : (PK × X) ⊕ (PK × X) => BitString kLen) (BitString kLen) :=
  fun (a', q) => if a' = a then ProbOracleComp.query q else pure (H (a', q))

private theorem run_simulate_sliceHandler [DecidableEq Salt] {α : Type} (a : Salt)
    (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (h : (PK × X) ⊕ (PK × X) → BitString kLen)
    (p : ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) α) :
    (ProbOracleComp.simulate (sliceHandler a H) p).run (fun q => pure (h q)) =
      p.run fun q => pure (plantSalt a H h q) := by
  change OracleComp.interpret _ (ProbOracleComp.simulate _ p) = _
  rw [ProbOracleComp.interpret_simulate]
  congr 2
  funext ⟨a', q⟩
  by_cases ha : a' = a <;> simp [sliceHandler, plantSalt, ha]

private theorem toPMF_bind_plantSalt
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (a : Salt) (hfree : ∀ q, (a, q) ∉ O.fixed) {ε : Type}
    (g : (SaltedKEMDomain Salt PK X → BitString kLen) → PMF ε) :
    (O.toPMF.bind fun H => (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)).bind fun h =>
      g (plantSalt a H h)) = O.toPMF.bind g := by
  have hext (H : SaltedKEMDomain Salt PK X → BitString kLen)
      (h : (PK × X) ⊕ (PK × X) → BitString kLen) :
      Function.extend (fun q => (a, q)) h H = plantSalt a H h := by
    funext ⟨a', q⟩
    by_cases ha : a' = a
    · subst ha
      have hinj : Function.Injective (fun q : (PK × X) ⊕ (PK × X) => (a', q)) :=
        fun _ _ hq => by simpa using hq
      simp [plantSalt, hinj.extend_apply]
    · have hnot : ¬ ∃ q' : (PK × X) ⊕ (PK × X), (a, q') = (a', q) := by
        rintro ⟨_, hq⟩
        exact ha (Prod.mk.inj hq).1.symm
      simp [plantSalt, ha, Function.extend_apply' _ _ _ hnot]
  simpa only [hext] using O.toPMF_bind_bind_extend (e := fun q => (a, q))
    (fun _ _ hq => by simpa using hq) hfree g

private def TagInv (a : Salt) (pk : PK) (xStar : X) (ctStar : SaltedKEMCCACiphertext X kLen)
    (J : Finset ((PK × X) ⊕ (PK × X))) (z : (PK × X) ⊕ (PK × X) → BitString kLen)
    (log : List (SaltedKEMDomain Salt PK X × BitString kLen)) : Prop :=
  ∀ x : X, Sum.inr (pk, x) ∈ J →
    (∃ m, ((a, Sum.inr (pk, x)), m) ∈ log) ∨ (x = xStar ∧ z (Sum.inr (pk, xStar)) = ctStar.tag)

private theorem tagInv_append {a : Salt} {pk : PK} {xStar : X}
    {ctStar : SaltedKEMCCACiphertext X kLen}
    {J : Finset ((PK × X) ⊕ (PK × X))} {z : (PK × X) ⊕ (PK × X) → BitString kLen}
    {log : List (SaltedKEMDomain Salt PK X × BitString kLen)}
    (h : TagInv a pk xStar ctStar J z log) (entry : SaltedKEMDomain Salt PK X × BitString kLen) :
    TagInv a pk xStar ctStar J z (log ++ [entry]) := fun x hx =>
  (h x hx).imp (fun ⟨m, hm⟩ => ⟨m, List.mem_append_left _ hm⟩) id

private theorem tagInv_insert_logged [DecidableEq PK] [DecidableEq X] {a : Salt} {pk : PK}
    {xStar : X} {ctStar : SaltedKEMCCACiphertext X kLen}
    {J : Finset ((PK × X) ⊕ (PK × X))} {z : (PK × X) ⊕ (PK × X) → BitString kLen}
    {log : List (SaltedKEMDomain Salt PK X × BitString kLen)}
    (h : TagInv a pk xStar ctStar J z log) {q : (PK × X) ⊕ (PK × X)} (hq : q ∉ J)
    (y : BitString kLen) (hlog : ∀ x, q = Sum.inr (pk, x) → ∃ m, ((a, Sum.inr (pk, x)), m) ∈ log) :
    TagInv a pk xStar ctStar (insert q J) (Function.update z q y) log := fun x hx => by
  rcases Finset.mem_insert.mp hx with heq | hxJ
  · exact Or.inl (hlog x heq.symm)
  · rcases h x hxJ with h1 | ⟨rfl, hz⟩
    · exact Or.inl h1
    · have hne : Sum.inr (pk, x) ≠ q := fun he => hq (he ▸ hxJ)
      exact Or.inr ⟨rfl, by simp [hne, hz]⟩

private theorem cylinderAcc_slice_query_le
    [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    (a : Salt) (pk : PK) (xStar : X) (ctStar : SaltedKEMCCACiphertext X kLen)
    (q : (PK × X) ⊕ (PK × X))
    (cont : BitString kLen →
      ProbOracleComp (fun _ : (PK × X) ⊕ (PK × X) => BitString kLen) Bool)
    {J : Finset ((PK × X) ⊕ (PK × X))} {z : (PK × X) ⊕ (PK × X) → BitString kLen}
    {log : List (SaltedKEMDomain Salt PK X × BitString kLen)} {C : ℝ}
    (hinv : TagInv a pk xStar ctStar J z log)
    (hlog : ∀ x, q = Sum.inr (pk, x) → ∃ m, ((a, Sum.inr (pk, x)), m) ∈ log)
    (hcont : ∀ y J' z', TagInv a pk xStar ctStar J' z' log →
      cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J' z' (cont y) ≤
        C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J'.card)) :
    cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J z
      (ProbOracleComp.query q >>= cont) ≤
      C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card (BitString kLen) := by
    exact_mod_cast Fintype.card_pos (α := BitString kLen)
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr q) >>= cont) ≤ _
  by_cases hq : q ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hq]
    exact hcont (z q) J z hinv
  · rw [cylinderAcc_split_coord _ z hq]
    calc ∑ y : BitString kLen, cylinderAcc (uniformOracle _ _) (insert q J)
            (Function.update z q y) (cont y)
        ≤ ∑ _y : BitString kLen, C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ (J.card + 1)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          simpa only [Finset.card_insert_of_notMem hq] using
            hcont y (insert q J) (Function.update z q y) (tagInv_insert_logged hinv hq y hlog)
      _ = C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          field_simp [hR_pos.ne']

private theorem cylinderAcc_simulate_log_inr [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
    [Fintype X] [DecidableEq X] (a a' : Salt) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (pk : PK) (xStar : X) (ctStar : SaltedKEMCCACiphertext X kLen) (q' : (PK × X) ⊕ (PK × X))
    (next : BitString kLen → ProbOracleComp (fun _ : (PK × X) ⊕ (PK × X) => BitString kLen) Bool)
    {log : List (SaltedKEMDomain Salt PK X × BitString kLen)}
    {J : Finset ((PK × X) ⊕ (PK × X))} {z : (PK × X) ⊕ (PK × X) → BitString kLen} {C : ℝ}
    (hinv : TagInv a pk xStar ctStar J z log)
    (ih : ∀ y J' z', TagInv a pk xStar ctStar J' z' (log ++ [((a', q'), y)]) →
      cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J' z' (next y) ≤
        C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J'.card)) :
    cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J z
      (sliceHandler a H (a', q') >>= next) ≤
      C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card) := by
  by_cases ha : a' = a
  · subst ha
    simp only [sliceHandler, ↓reduceIte]
    have hR_pos : (0 : ℝ) < Fintype.card (BitString kLen) := by
      exact_mod_cast Fintype.card_pos (α := BitString kLen)
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr q') >>= next) ≤ _
    by_cases hqJ : q' ∈ J
    · rw [cylinderAcc_query_inr_mem _ z hqJ]
      exact ih (z q') J z (tagInv_append hinv _)
    · rw [cylinderAcc_split_coord _ z hqJ]
      calc ∑ y : BitString kLen, cylinderAcc (uniformOracle _ _) (insert q' J)
              (Function.update z q' y) (next y)
          ≤ ∑ _y : BitString kLen, C *
              (1 / (Fintype.card (BitString kLen) : ℝ) ^ (J.card + 1)) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have hinv' := tagInv_insert_logged (tagInv_append hinv ((a', q'), y)) hqJ y
              fun x hx => ⟨y, by simp [hx]⟩
            simpa only [Finset.card_insert_of_notMem hqJ] using ih y _ _ hinv'
        _ = C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
            field_simp [hR_pos.ne']
  · simp only [sliceHandler, ha, ↓reduceIte, pure_bind]
    exact ih (H (a', q')) J z (tagInv_append hinv _)

private theorem cylinderAcc_simulate_log_le
    [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X] {α : Type}
    (a : Salt) (H : SaltedKEMDomain Salt PK X → BitString kLen) (pk : PK) (xStar : X)
    (ctStar : SaltedKEMCCACiphertext X kLen)
    (p : ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) α)
    (cont : α × List (SaltedKEMDomain Salt PK X × BitString kLen) →
      ProbOracleComp (fun _ : (PK × X) ⊕ (PK × X) => BitString kLen) Bool)
    {C : ℝ}
    (hcont : ∀ v log' J' z', TagInv a pk xStar ctStar J' z' log' →
      cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J' z' (cont (v, log')) ≤
        C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J'.card)) :
    ∀ (log : List (SaltedKEMDomain Salt PK X × BitString kLen))
      (J : Finset ((PK × X) ⊕ (PK × X))) (z : (PK × X) ⊕ (PK × X) → BitString kLen),
      TagInv a pk xStar ctStar J z log →
      cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J z
        (ProbOracleComp.simulate (sliceHandler a H)
          ((simulateState logHandler p).run log) >>= cont) ≤
        C * (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card) := by
  induction p using OracleComp.induction with
  | pure v =>
    intro log J z hinv
    simpa [simulateState_pure, StateT.run_pure, ProbOracleComp.simulate_pure, pure_bind] using
      hcont v log J z hinv
  | query_bind q contP ih =>
    intro log J z hinv
    cases q with
    | inl m =>
      have hrew : ProbOracleComp.simulate (sliceHandler a H)
          ((simulateState logHandler
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) contP)).run log) >>= cont =
          OracleComp.query (Sum.inl m) >>= fun c => ProbOracleComp.simulate (sliceHandler a H)
            ((simulateState logHandler (contP c)).run log) >>= cont := by
        change ProbOracleComp.simulate (sliceHandler a H)
          ((simulateState logHandler
            (ProbOracleComp.sample (ProbComp.unifFin m) >>= contP)).run log) >>= cont = _
        simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, bind_assoc, pure_bind]
        rfl
      rw [hrew, cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c log J z hinv)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      rcases q with ⟨a', q'⟩
      have hrew : ProbOracleComp.simulate (sliceHandler a H)
          ((simulateState logHandler
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (a', q'))) contP)).run log) >>= cont =
          sliceHandler a H (a', q') >>= fun y => ProbOracleComp.simulate (sliceHandler a H)
            ((simulateState logHandler (contP y)).run
              (log ++ [((a', q'), y)])) >>= cont := by
        change ProbOracleComp.simulate (sliceHandler a H)
          ((simulateState logHandler
            (ProbOracleComp.query (a', q') >>= contP)).run log) >>= cont = _
        rw [simulateState_bind, simulateState_query, StateT.run_bind,
          show (logHandler (a', q')).run log =
            ProbOracleComp.query (a', q') >>= fun r => pure (r, log ++ [((a', q'), r)]) from rfl]
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc,
          pure_bind]
      rw [hrew]
      exact cylinderAcc_simulate_log_inr a a' H pk xStar ctStar q' _ hinv fun y J' z' h' =>
        ih y _ J' z' h'

private theorem cylinderAcc_simBadAt_base
    [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK) (xStar : X) (ctStar : SaltedKEMCCACiphertext X kLen)
    (hhead : ctStar.head = f pk xStar) (ct : SaltedKEMCCACiphertext X kLen) (hct : ct ≠ ctStar)
    {log : List (SaltedKEMDomain Salt PK X × BitString kLen)}
    (hnone : saltedKEMFindTagPreimage (fun pk => f pk) a pk ct.head log = none)
    {J : Finset ((PK × X) ⊕ (PK × X))} {z : (PK × X) ⊕ (PK × X) → BitString kLen}
    (hinv : TagInv a pk xStar ctStar J z log) :
    cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J z
      (ProbOracleComp.query (Sum.inr (pk, (f pk).symm ct.head)) >>=
        fun t' => pure (decide (ct.tag = t'))) ≤
      (1 / (Fintype.card (BitString kLen) : ℝ)) *
        (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card (BitString kLen) := by
    exact_mod_cast Fintype.card_pos (α := BitString kLen)
  change cylinderAcc _ _ _
    (OracleComp.query (Sum.inr (Sum.inr (pk, (f pk).symm ct.head))) >>= _) ≤ _
  by_cases hmem : Sum.inr (pk, (f pk).symm ct.head) ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hmem]
    rcases hinv ((f pk).symm ct.head) hmem with ⟨m, hm⟩ | ⟨hx, hz⟩
    · have hbad :=
        List.findSome?_eq_none_iff.mp hnone ((a, Sum.inr (pk, (f pk).symm ct.head)), m) hm
      simp at hbad
    · have htag_ne : ct.tag ≠ z (Sum.inr (pk, (f pk).symm ct.head)) := by
        rw [hx, hz]
        intro htag
        apply hct
        cases ct
        cases ctStar
        simp only [SaltedKEMCCACiphertext.mk.injEq] at hhead htag ⊢
        exact ⟨by rw [hhead, ← hx, Equiv.apply_symm_apply], htag⟩
      simp only [htag_ne, decide_false, cylinderAcc_pure_false]
      positivity
  · rw [cylinderAcc_split_coord _ z hmem, Finset.sum_eq_single ct.tag]
    · simp only [decide_true, cylinderAcc_pure_true, uniformOracle_cylinder_toReal,
        Finset.card_insert_of_notMem hmem, pow_succ]
      exact (show (1 : ℝ) / ((Fintype.card (BitString kLen) : ℝ) ^ J.card *
          (Fintype.card (BitString kLen) : ℝ)) =
        (1 / (Fintype.card (BitString kLen) : ℝ)) *
          (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card) by field_simp [hR_pos.ne']).le
    · intro y _ hne
      simp [Ne.symm hne, cylinderAcc_pure_false]
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem cylinderAcc_simBadAt_le
    [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (pk : PK) (xStar : X) (ctStar : SaltedKEMCCACiphertext X kLen)
    (hhead : ctStar.head = f pk xStar) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ∀ (i : ℕ) (log : List (SaltedKEMDomain Salt PK X × BitString kLen))
      (prev : Option (State × Option (BitString kLen)))
      (J : Finset ((PK × X) ⊕ (PK × X))) (z : (PK × X) ⊕ (PK × X) → BitString kLen),
      TagInv a pk xStar ctStar J z log →
      cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) J z
        (ProbOracleComp.simulate (sliceHandler a H)
          (saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i log prev)) ≤
        (1 / (Fintype.card (BitString kLen) : ℝ)) *
          (1 / (Fintype.card (BitString kLen) : ℝ) ^ J.card)
  | 0, log, prev, J, z, hinv => by
    simp only [saltedKEMCCASimBadAtExperiment, ProbOracleComp.simulate_bind]
    refine cylinderAcc_simulate_log_le a H pk xStar ctStar _ _ (fun resp log' J' z' hinv' => ?_)
      log J z hinv
    cases resp with
    | inr _ =>
      rw [saltedKEMCCASimBadZeroStep, ProbOracleComp.simulate_pure, cylinderAcc_pure_false]
      positivity
    | inl p =>
      rcases p with ⟨ct, _⟩
      by_cases hct : ct = ctStar
      · simp only [saltedKEMCCASimBadZeroStep, hct, ↓reduceIte, ProbOracleComp.simulate_pure,
          cylinderAcc_pure_false]
        positivity
      · simp only [saltedKEMCCASimBadZeroStep, hct, ↓reduceIte]
        cases hf : saltedKEMFindTagPreimage (fun pk => f pk) a pk ct.head log' with
        | some _ =>
          rw [ProbOracleComp.simulate_pure, cylinderAcc_pure_false]
          positivity
        | none =>
          simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
            ProbOracleComp.simulate_pure, sliceHandler, ↓reduceIte]
          exact cylinderAcc_simBadAt_base f a pk xStar ctStar hhead ct hct hf hinv'
  | i + 1, log, prev, J, z, hinv => by
    simp only [saltedKEMCCASimBadAtExperiment, ProbOracleComp.simulate_bind]
    refine cylinderAcc_simulate_log_le a H pk xStar ctStar _ _ (fun resp log' J' z' hinv' => ?_)
      log J z hinv
    cases resp with
    | inr _ =>
      rw [saltedKEMCCASimDecapsCont, ProbOracleComp.simulate_pure, cylinderAcc_pure_false]
      positivity
    | inl p =>
      rcases p with ⟨ct, st'⟩
      by_cases hct : ct = ctStar
      · simp only [saltedKEMCCASimDecapsCont, hct, ↓reduceIte]
        exact cylinderAcc_simBadAt_le f a H pk xStar ctStar hhead kStar B i log' _ J' z' hinv'
      · simp only [saltedKEMCCASimDecapsCont, hct, ↓reduceIte]
        cases hf : saltedKEMFindTagPreimage (fun pk => f pk) a pk ct.head log' with
        | none =>
          exact cylinderAcc_simBadAt_le f a H pk xStar ctStar hhead kStar B i log' _ J' z' hinv'
        | some x' =>
          obtain ⟨-, m, hm⟩ := findTagPreimage_some_spec f a pk ct.head hf
          simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, sliceHandler,
            ↓reduceIte]
          refine cylinderAcc_slice_query_le a pk xStar ctStar (Sum.inr (pk, x')) _ hinv'
            (fun x hx => by cases hx; exact ⟨m, hm⟩) fun t' J₁ z₁ hinv₁ => ?_
          by_cases ht : ct.tag = t'
          · simp only [ht, ↓reduceIte, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
              sliceHandler, ↓reduceIte]
            exact cylinderAcc_slice_query_le a pk xStar ctStar (Sum.inl (pk, x')) _ hinv₁
              (fun _ h => nomatch h) fun k J₂ z₂ hinv₂ =>
                cylinderAcc_simBadAt_le f a H pk xStar ctStar hhead kStar B i log' _ J₂ z₂ hinv₂
          · simp only [ht, ↓reduceIte]
            exact cylinderAcc_simBadAt_le f a H pk xStar ctStar hhead kStar B i log' _ J₁ z₁ hinv₁

private theorem cylinderAcc_split_tag_le [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    (a : Salt) (pk : PK) (xStar : X) (f : PK → X ≃ X)
    (cont : BitString kLen →
      ProbOracleComp (fun _ : (PK × X) ⊕ (PK × X) => BitString kLen) Bool)
    (hcont : ∀ t, let z₀ : (PK × X) ⊕ (PK × X) → BitString kLen := fun _ _ => false
      TagInv a pk xStar ⟨f pk xStar, t⟩ {Sum.inr (pk, xStar)}
        (Function.update z₀ (Sum.inr (pk, xStar)) t) [] →
      cylinderAcc (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)) {Sum.inr (pk, xStar)}
          (Function.update z₀ (Sum.inr (pk, xStar)) t) (cont t) ≤
        (1 / (Fintype.card (BitString kLen) : ℝ)) * (1 / (Fintype.card (BitString kLen) : ℝ))) :
    Pr[evalAgainstOracle (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen))
      (ProbOracleComp.query (Sum.inr (pk, xStar)) >>= cont)] ≤ 1 / (2 : ℝ) ^ kLen := by
  have hcard : (Fintype.card (BitString kLen) : ℝ) = (2 : ℝ) ^ kLen := by simp
  let z₀ : (PK × X) ⊕ (PK × X) → BitString kLen := fun _ _ => false
  rw [← cylinderAcc_empty _ z₀]
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr (Sum.inr (pk, xStar))) >>= cont) ≤ _
  rw [cylinderAcc_split_coord _ z₀ (Finset.notMem_empty _)]
  refine (Finset.sum_le_sum fun t _ =>
    hcont t fun x hx => Or.inr ⟨by simpa using hx, by simp⟩).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp [show (2 : ℝ) ^ kLen ≠ 0 by positivity]

end SliceCylinder

/-! ### Exported Unfixed-Salt Real-vs-Simulated Bounds -/

section ExportedSimBounds

variable {Salt PK X State : Type} {kLen : ℕ}
  [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]

omit [Fintype Salt] [Fintype PK] [Fintype X] in
private theorem adv_realLoop_simLoop_le_ennreal (f : PK → X ≃ X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (H : SaltedKEMDomain Salt PK X → BitString kLen) (r : ℕ) :
    (Game.advantage
      (ProbComp.eval ((saltedKEMCCARealLoop f a pk ctStar kStar B r none).run fun q => pure (H q)))
      (ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ctStar kStar B r [] none).run
        fun q => pure (H q))) : ℝ≥0∞) ≤
      ∑ i ∈ Finset.range r,
        ProbComp.eval ((saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i [] none).run
          fun q => pure (H q)) true := by
  have hne : ∑ i ∈ Finset.range r,
      ProbComp.eval ((saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i [] none).run
        fun q => pure (H q)) true ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_le_toReal ENNReal.coe_ne_top hne,
    ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  simpa only [ENNReal.coe_toReal] using adv_realLoop_simLoop_le f a pk ctStar kStar B H r

private theorem adv_bind_sum_le {α : Type} {q : ℕ} (μ : PMF α) (g₁ g₂ : α → Game)
    (b : ℕ → α → Game)
    (h : ∀ v, (Game.advantage (g₁ v) (g₂ v) : ℝ≥0∞) ≤ ∑ i ∈ Finset.range q, b i v true) :
    (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ≥0∞) ≤
      ∑ i ∈ Finset.range q, (μ.bind (b i)) true := by
  refine (Game.coe_advantage_bind_le_tsum μ _ _).trans ?_
  simp_rw [PMF.bind_apply, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun v => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h v) zero_le

private theorem adv_unfixed_real_sim_core
    {P q : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (a : Salt) (hfree : ∀ q', (a, q') ∉ O.fixed)
    (pReal pSim : ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool)
    (pBad : ℕ → ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool)
    (hpt : ∀ H : SaltedKEMDomain Salt PK X → BitString kLen,
      (Game.advantage (ProbComp.eval (pReal.run fun q' => pure (H q')))
        (ProbComp.eval (pSim.run fun q' => pure (H q'))) : ℝ≥0∞) ≤
        ∑ i ∈ Finset.range q, ProbComp.eval ((pBad i).run fun q' => pure (H q')) true)
    (hcyl : ∀ (H : SaltedKEMDomain Salt PK X → BitString kLen) (i : ℕ),
      Pr[evalAgainstOracle (uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen))
        (ProbOracleComp.simulate (sliceHandler a H) (pBad i))] ≤ 1 / (2 : ℝ) ^ kLen) :
    (Game.advantage (evalAgainstOracle O.toPMF pReal) (evalAgainstOracle O.toPMF pSim) : ℝ) ≤
      (q : ℝ) / (2 : ℝ) ^ kLen := by
  have h1 := adv_bind_sum_le O.toPMF
    (fun H => ProbComp.eval (pReal.run fun q' => pure (H q')))
    (fun H => ProbComp.eval (pSim.run fun q' => pure (H q')))
    (fun i H => ProbComp.eval ((pBad i).run fun q' => pure (H q'))) hpt
  have h2 : (Game.advantage (evalAgainstOracle O.toPMF pReal)
      (evalAgainstOracle O.toPMF pSim) : ℝ≥0∞) ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen := by
    refine h1.trans <| (Finset.sum_le_sum fun i _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv])
    rw [← toPMF_bind_plantSalt O a hfree, PMF.bind_apply]
    refine (tsum_le_tsum fun H => mul_le_mul_of_nonneg_left (show
      ((uniformOracle ((PK × X) ⊕ (PK × X)) (BitString kLen)).bind fun h =>
        ProbComp.eval ((pBad i).run fun q' => pure (plantSalt a H h q'))) true ≤
        ((2 : ℝ≥0∞) ^ kLen)⁻¹ by
          have he := hcyl H i
          simp only [evalAgainstOracle, run_simulate_sliceHandler] at he
          rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (by simp [ENNReal.inv_eq_top])]
          simpa [one_div] using he) zero_le).trans_eq ?_
    rw [ENNReal.tsum_mul_right, O.toPMF.tsum_coe, one_mul]
  have hd : (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hd h2

/-- Real-vs-simulated decapsulation gap for the real IND-CCA challenge on an unfixed salt `a`. -/
public theorem adv_unfixed_ccaReal_sim_le {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : ∀ q', (a, q') ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
          ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
            saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ k B q none))
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
          ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
            saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ k B q [] none)) : ℝ) ≤
      (q : ℝ) / (2 : ℝ) ^ kLen :=
  adv_unfixed_real_sim_core O a hfree _ _
    (fun i => ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
      ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
        saltedKEMCCASimBadAtExperiment f a pk ⟨f pk x, t⟩ k B i [] none)
    (fun H => by
      simp only [run_bind, run_query, pure_bind]
      exact adv_realLoop_simLoop_le_ennreal f a pk _ _ B H q)
    (fun H i => by
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, sliceHandler,
        ↓reduceIte]
      refine cylinderAcc_split_tag_le a pk x f _ fun t hinv => ?_
      simpa only [Finset.card_singleton, pow_one] using
        cylinderAcc_slice_query_le a pk x ⟨f pk x, t⟩ (Sum.inl (pk, x)) _ hinv
          (fun _ h => nomatch h) fun k J' z' hinv' =>
            cylinderAcc_simBadAt_le f a H pk x ⟨f pk x, t⟩ rfl k B i [] none J' z' hinv')

/-- Real-vs-simulated decapsulation gap for the ideal-key IND-CCA challenge on an unfixed salt
`a`. -/
public theorem adv_unfixed_ccaIdeal_sim_le {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : ∀ q', (a, q') ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
            saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ u B q none))
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
            saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)) : ℝ) ≤
      (q : ℝ) / (2 : ℝ) ^ kLen :=
  adv_unfixed_real_sim_core O a hfree _ _
    (fun i => ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
      ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
        saltedKEMCCASimBadAtExperiment f a pk ⟨f pk x, t⟩ u B i [] none)
    (fun H => by
      simp only [run_bind, run_query, run_sample, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      exact adv_bind_sum_le (PMF.uniformOfFintype (BitString kLen)) _ _ _ fun u =>
        adv_realLoop_simLoop_le_ennreal f a pk _ _ B H q)
    (fun H i => by
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_sample, sliceHandler, ↓reduceIte]
      refine cylinderAcc_split_tag_le a pk x f _ fun t hinv =>
        cylinderAcc_sample_le _ _ _ _ _ fun u => ?_
      simpa only [Finset.card_singleton, pow_one] using
        cylinderAcc_simBadAt_le f a H pk x ⟨f pk x, t⟩ rfl u B i [] none _ _ hinv)

/-- Real-vs-simulated decapsulation gap for the blind-`(t, u)` IND-CCA challenge on an unfixed
salt `a`. -/
public theorem adv_unfixed_ccaBlind_sim_le {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : ∀ q', (a, q') ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
            saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ u B q none))
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
            saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)) : ℝ) ≤
      (q : ℝ) / (2 : ℝ) ^ kLen :=
  adv_unfixed_real_sim_core O a hfree _ _
    (fun i => ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
      ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
        saltedKEMCCASimBadAtExperiment f a pk ⟨f pk x, t⟩ u B i [] none)
    (fun H => by
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact adv_bind_sum_le (PMF.uniformOfFintype (BitString kLen)) _ _ _ fun t =>
        adv_bind_sum_le (PMF.uniformOfFintype (BitString kLen)) _ _ _ fun u =>
          adv_realLoop_simLoop_le_ennreal f a pk _ _ B H q)
    (fun H i => by
      have hcard : (Fintype.card (BitString kLen) : ℝ) = (2 : ℝ) ^ kLen := by simp
      let z₀ : (PK × X) ⊕ (PK × X) → BitString kLen := fun _ _ => false
      rw [← cylinderAcc_empty _ z₀]
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      refine cylinderAcc_sample_le _ _ _ _ _ fun t => cylinderAcc_sample_le _ _ _ _ _ fun u => ?_
      simpa only [Finset.card_empty, pow_zero, div_one, mul_one, hcard] using
        cylinderAcc_simBadAt_le f a H pk x ⟨f pk x, t⟩ rfl u B i [] none ∅ z₀ (fun _ h => by
          simp at h))

end ExportedSimBounds

end Cslib.Crypto.AIROM
