/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.OuterStage
import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.PrefixWalk
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Completions
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Inner-Cascade Lazy-Table Coupling and Collision Bound

Bounds the advantage between `saltedCascadeHybridExp` and `saltedCascadeIdealExp` against any
`P`-bit-fixing oracle `O` by reusing `SaltedGGM.completeMap` and
`SaltedCascade.cylinderAcc_checkCascade_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedCascade

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Small `ProbComp` Helpers (No `[Fintype]` Needed on Continuation Type) -/

private theorem prob_bind_unifFin {γ : Type} (m : ℕ) (f : Fin (m + 1) → ProbComp γ)
    (g : γ → ProbComp Bool) :
    Pr[(OracleComp.query m >>= f) >>= g] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[f c >>= g] := by
  change Pr[ProbComp.unifFin m >>= fun c => f c >>= g] = _
  rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem prob_bind_eq_one_of_forall {γ : Type} (p : ProbComp γ) (f : γ → ProbComp Bool)
    (hf : ∀ x, Pr[f x] = 1) : Pr[p >>= f] = 1 := by
  induction p using OracleComp.induction with
  | pure x => exact hf x
  | query_bind m cont ih =>
    change Pr[(OracleComp.query m >>= cont) >>= f] = 1
    rw [prob_bind_unifFin]
    simp_rw [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by positivity)

private theorem prob_bind_le {γ : Type} (p : ProbComp γ) (f g : γ → ProbComp Bool)
    (hle : ∀ x, Pr[f x] ≤ Pr[g x]) : Pr[p >>= f] ≤ Pr[p >>= g] := by
  induction p using OracleComp.induction with
  | pure x => exact hle x
  | query_bind m cont ih =>
    change Pr[(OracleComp.query m >>= cont) >>= f] ≤ Pr[(OracleComp.query m >>= cont) >>= g]
    rw [prob_bind_unifFin, prob_bind_unifFin]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)

private theorem abs_prob_bind_sub_le {γ : Type} (p : ProbComp γ) (f g h : γ → ProbComp Bool)
    (hle : ∀ x, |Pr[f x] - Pr[g x]| ≤ Pr[h x]) :
    |Pr[p >>= f] - Pr[p >>= g]| ≤ Pr[p >>= h] := by
  induction p using OracleComp.induction with
  | pure x => exact hle x
  | query_bind m cont ih =>
    change |Pr[(OracleComp.query m >>= cont) >>= f] - Pr[(OracleComp.query m >>= cont) >>= g]| ≤
      Pr[(OracleComp.query m >>= cont) >>= h]
    rw [prob_bind_unifFin, prob_bind_unifFin, prob_bind_unifFin,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)

private theorem prob_bind_uniform_comm {K γ : Type} [Fintype K] [Nonempty K]
    (p : ProbComp γ) (f : γ → K → ProbComp Bool) :
    Pr[p >>= fun x => ProbComp.uniform K >>= fun k => f x k] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, Pr[p >>= fun x => f x k] := by
  induction p using OracleComp.induction with
  | pure x =>
    simp only [pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  | query_bind m cont ih =>
    change Pr[(OracleComp.query m >>= cont) >>= fun x => ProbComp.uniform K >>= fun k => f x k] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, Pr[(OracleComp.query m >>= cont) >>= fun x => f x k]
    rw [prob_bind_unifFin]
    simp_rw [ih, prob_bind_unifFin, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem abs_prob_sub_le_one (p₁ p₂ : ProbComp Bool) : |Pr[p₁] - Pr[p₂]| ≤ 1 := by
  have h := NNReal.coe_le_one.mpr (Game.advantage_le_one (ProbComp.eval p₁) (ProbComp.eval p₂))
  rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at h

/-! ### Generic Lazy-Table Loop and Equivalence -/

section LazyTable

variable {Salt K M α State : Type} [Fintype K] [Nonempty K]

private noncomputable def lazyCascadeLoop [DecidableEq α] (L : ℕ) (a : Salt)
    (eval : BlockMsg M L → α)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    (α → Option K) → ℕ → Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool
  | tbl, r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (xs, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if h : xs.length ≤ L then
          match tbl (eval ⟨xs, h⟩) with
          | some y => lazyCascadeLoop L a eval B tbl r' (some (st', y))
          | none =>
            let y ← ProbOracleComp.sample ($ᵗ K)
            lazyCascadeLoop L a eval B (Function.update tbl (eval ⟨xs, h⟩) (some y)) r'
              (some (st', y))
        else return false

private theorem eval_lazyCascadeLoop_eq [Fintype α] [DecidableEq α] (L : ℕ) (a : Salt)
    (eval : BlockMsg M L → α) (H : OracleDom Salt K M → K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (tbl : α → Option K) (r : ℕ) (st : Option (State × K)),
      (SaltedGGM.completeMap tbl).bind (fun f =>
        ProbComp.eval ((saltedCascadeLoop L a (fun m => pure (f (eval m))) B r st).run
          fun q => pure (H q))) =
        ProbComp.eval ((lazyCascadeLoop L a eval B tbl r st).run fun q => pure (H q))
  | tbl, r, st => by
    unfold saltedCascadeLoop lazyCascadeLoop
    simp only [run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    refine congrArg (ProbComp.eval ((B (a, st)).run fun q => pure (H q)) |>.bind ·) (funext ?_)
    rintro (⟨xs, st'⟩ | b)
    · cases r with
      | zero => simp [PMF.bind_const]
      | succ r' =>
        by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte]
          have hrep (t : α → Option K) (y : K) (ht : t (eval ⟨xs, h⟩) = some y) :
              (SaltedGGM.completeMap t).bind (fun f =>
                ProbComp.eval ((saltedCascadeLoop L a (fun m => pure (f (eval m))) B r'
                  (some (st', f (eval ⟨xs, h⟩)))).run fun q => pure (H q))) =
                ProbComp.eval ((lazyCascadeLoop L a eval B t r' (some (st', y))).run
                  fun q => pure (H q)) :=
            (Cslib.Probability.PMF.bind_congr_on_support (SaltedGGM.completeMap t) _ _ fun f hf =>
              congrArg
                (fun v => ProbComp.eval ((saltedCascadeLoop L a (fun m => pure (f (eval m))) B r'
                  (some (st', v))).run fun q => pure (H q)))
                (SaltedGGM.completeMap_support_of_some t _ y ht hf)).trans
              (eval_lazyCascadeLoop_eq L a eval H B t r' (some (st', y)))
          cases htbl : tbl (eval ⟨xs, h⟩) with
          | some y => simpa only [pure_bind, run_pure] using hrep tbl y htbl
          | none =>
            rw [← SaltedGGM.completeMap_bind_update_none tbl htbl, PMF.bind_bind]
            have heq := Cslib.Probability.PMF.bind_congr_on_support (PMF.uniformOfFintype K) _ _
              fun y _ => hrep (Function.update tbl (eval ⟨xs, h⟩) (some y)) y (by simp)
            simpa only [run_bind, run_pure, pure_bind, run_sample, ProbComp.eval_bind,
              ProbComp.eval_uniform] using heq
        · simp [h, PMF.bind_const]
    · simp [PMF.bind_const]

private theorem prob_empty_lazy_eq [Fintype α] [DecidableEq α] (L : ℕ) (a : Salt)
    (eval : BlockMsg M L → α) (H : OracleDom Salt K M → K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) (q : ℕ) :
    ∑ f : α → K, (PMF.uniformOfFintype (α → K) f).toReal *
      Pr[(saltedCascadeLoop L a (fun m => pure (f (eval m))) B q none).run fun q => pure (H q)] =
    Pr[(lazyCascadeLoop L a eval B (fun _ => none) q none).run fun q => pure (H q)] := by
  have hev := eval_lazyCascadeLoop_eq L a eval H B (fun _ => none) q none
  rw [SaltedGGM.completeMap_none] at hev
  have h1 := congrArg (fun g : Game => (g true).toReal) hev
  rwa [Probability.PMF.bind_apply_toReal] at h1

end LazyTable

/-! ### Ideal Key-Logging Loop, Collision Coupling, and `cylinderAcc` Bound -/

section Coupling

variable {Salt K M State : Type} [Fintype K] [Nonempty K]

private def trackInKey [DecidableEq Salt] [DecidableEq K] (a : Salt)
    (q : OracleDom Salt K M) (S : Finset K) : Finset K :=
  match q with
  | (a', Sum.inl (k, _)) => if a' = a then insert k S else S
  | (_, Sum.inr _) => S

private noncomputable def keyLogHandler [DecidableEq Salt] [DecidableEq K] (a : Salt)
    (q : OracleDom Salt K M) :
    StateT (Finset K) (ProbOracleComp (fun _ : OracleDom Salt K M => K)) K :=
  fun S => ProbOracleComp.query q >>= fun r => pure (r, trackInKey a q S)

omit [Fintype K] [Nonempty K] in
private theorem run_keyLog_map_fst [DecidableEq Salt] [DecidableEq K]
    (H : OracleDom Salt K M → K) (a : Salt) {α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt K M => K) α) (S : Finset K) :
    Prod.fst <$> (((simulateState (keyLogHandler a) p).run S).run fun q => pure (H q)) =
      p.run fun q => pure (H q) := by
  induction p using OracleComp.induction generalizing S with
  | pure v => simp [simulateState_pure, StateT.run_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Prod.fst <$> (ProbComp.unifFin m >>= fun c =>
        ProbOracleComp.run ((simulateState (keyLogHandler a) (cont c)).run S)
          fun q => pure (H q)) =
        ProbComp.unifFin m >>= fun c => ProbOracleComp.run (cont c) fun q => pure (H q)
      simp only [map_bind, ih]
    | inr q =>
      change Prod.fst <$> (ProbOracleComp.run ((simulateState (keyLogHandler a)
        (ProbOracleComp.query q >>= cont)).run S) fun x => pure (H x)) =
        (ProbOracleComp.query q >>= cont).run fun x => pure (H x)
      simp only [simulateState_bind, simulateState_query, StateT.run_bind,
        run_bind, run_query, pure_bind]
      exact ih (H q) (trackInKey a q S)

private noncomputable def idealMsgsLoop [DecidableEq Salt] [DecidableEq K] [DecidableEq M]
    (L : ℕ) (a : Salt)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    (BlockMsg M L → Option K) → List (BlockMsg M L) → Finset K → ℕ → Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) (Finset K × List (BlockMsg M L))
  | tbl, msgs, S, r, st => do
    let (resp, S') ← (simulateState (keyLogHandler a) (B (a, st))).run S
    match resp with
    | Sum.inr _ => return (S', msgs)
    | Sum.inl (xs, st') =>
      match r with
      | 0 => return (S', msgs)
      | r' + 1 =>
        if h : xs.length ≤ L then
          match tbl ⟨xs, h⟩ with
          | some y => idealMsgsLoop L a B tbl msgs S' r' (some (st', y))
          | none =>
            let y ← ProbOracleComp.sample ($ᵗ K)
            idealMsgsLoop L a B (Function.update tbl ⟨xs, h⟩ (some y)) (⟨xs, h⟩ :: msgs) S' r'
              (some (st', y))
        else return (S', msgs)

private noncomputable def hasColl [DecidableEq K] [DecidableEq M] {L : ℕ}
    (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) (msgs : List (BlockMsg M L)) : Bool :=
  decide (∃ m₁ ∈ msgs, ∃ m₂ ∈ msgs, m₁.val ≠ m₂.val ∧
    cascadeState H a k1 m₁.val = cascadeState H a k1 m₂.val)

private theorem prob_idealMsgs_hasColl_eq_one [DecidableEq Salt] [DecidableEq K] [DecidableEq M]
    (L : ℕ) (H : OracleDom Salt K M → K) (a : Salt) (k1 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (tbl : BlockMsg M L → Option K) (msgs : List (BlockMsg M L)) (S : Finset K) (r : ℕ)
      (st : Option (State × K)), hasColl H a k1 msgs = true →
      Pr[(idealMsgsLoop L a B tbl msgs S r st >>= fun p =>
        pure (hasColl H a k1 p.2)).run fun q => pure (H q)] = 1
  | tbl, msgs, S, r, st, hcoll => by
    unfold idealMsgsLoop
    simp only [bind_assoc, run_bind]
    refine prob_bind_eq_one_of_forall _ _ ?_
    rintro ⟨⟨xs, st'⟩ | _, S'⟩
    · cases r with
      | zero => simp [run_pure, hcoll]
      | succ r' =>
        by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte]
          cases tbl ⟨xs, h⟩ with
          | some y =>
            simpa only [← run_bind] using
              prob_idealMsgs_hasColl_eq_one L H a k1 B tbl msgs S' r' _ hcoll
          | none =>
            simp only [bind_assoc, run_bind, run_sample]
            refine prob_bind_eq_one_of_forall _ _ fun y => ?_
            have hcons : hasColl H a k1 (⟨xs, h⟩ :: msgs) = true := by
              obtain ⟨m₁, hm₁, m₂, hm₂, hne, heq⟩ := of_decide_eq_true hcoll
              exact decide_eq_true ⟨m₁, List.mem_cons_of_mem _ hm₁, m₂, List.mem_cons_of_mem _ hm₂,
                hne, heq⟩
            simpa only [← run_bind] using
              prob_idealMsgs_hasColl_eq_one L H a k1 B _ (⟨xs, h⟩ :: msgs) S' r' _ hcons
        · simp [h, run_pure, hcoll]
    · simp [run_pure, hcoll]

private theorem abs_lazy_hybrid_sub_ideal_le [DecidableEq Salt] [DecidableEq K] [DecidableEq M]
    (L : ℕ) (H : OracleDom Salt K M → K) (a : Salt) (k1 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (outTbl : K → Option K) (msgTbl : BlockMsg M L → Option K) (msgs : List (BlockMsg M L))
      (S : Finset K) (r : ℕ) (st : Option (State × K)),
      (∀ m y, msgTbl m = some y → outTbl (cascadeState H a k1 m.val) = some y) →
      (∀ s, (outTbl s).isSome → ∃ m ∈ msgs, cascadeState H a k1 m.val = s) →
      (∀ m, (msgTbl m).isSome ↔ m ∈ msgs) →
      |Pr[(lazyCascadeLoop L a (fun m => cascadeState H a k1 m.val) B outTbl r st).run
          fun q => pure (H q)] -
        Pr[(lazyCascadeLoop L a id B msgTbl r st).run fun q => pure (H q)]| ≤
        Pr[(idealMsgsLoop L a B msgTbl msgs S r st >>= fun p =>
          pure (hasColl H a k1 p.2)).run fun q => pure (H q)]
  | outTbl, msgTbl, msgs, S, r, st, hinv, hseen, hmsgs => by
    unfold lazyCascadeLoop idealMsgsLoop
    simp only [bind_assoc, run_bind]
    rw [← run_keyLog_map_fst H a (B (a, st)) S, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    refine abs_prob_bind_sub_le _ _ _ _ ?_
    rintro ⟨⟨xs, st'⟩ | b, S'⟩
    · cases r with
      | zero => simp [run_pure]
      | succ r' =>
        by_cases h : xs.length ≤ L
        · simp only [Function.comp_apply, pure_bind, h, ↓reduceDIte, id_eq]
          cases hm : msgTbl ⟨xs, h⟩ with
          | some y =>
            rw [hinv ⟨xs, h⟩ y hm]
            simpa only [← run_bind] using
              abs_lazy_hybrid_sub_ideal_le L H a k1 B outTbl msgTbl msgs S' r' _ hinv hseen hmsgs
          | none =>
            cases ho : outTbl (cascadeState H a k1 xs) with
            | some y' =>
              obtain ⟨m', hm', hm'eq⟩ := hseen (cascadeState H a k1 xs) (by simp [ho])
              have hne : m'.val ≠ xs := fun heq => by
                have hs := (hmsgs ⟨xs, h⟩).mpr ((Subtype.ext heq : m' = ⟨xs, h⟩) ▸ hm')
                simp [hm] at hs
              have hcoll : hasColl H a k1 (⟨xs, h⟩ :: msgs) = true :=
                decide_eq_true ⟨⟨xs, h⟩, List.mem_cons_self, m', List.mem_cons_of_mem _ hm',
                  hne.symm, hm'eq.symm⟩
              simpa only [← run_bind, bind_assoc, show Pr[(ProbOracleComp.sample ($ᵗ K) >>= fun y =>
                  idealMsgsLoop L a B (Function.update msgTbl ⟨xs, h⟩ (some y)) (⟨xs, h⟩ :: msgs)
                    S' r' (some (st', y)) >>= fun p => pure (hasColl H a k1 p.2)).run
                    fun q => pure (H q)] = 1 by
                simp only [run_bind, run_sample]
                exact prob_bind_eq_one_of_forall _ _ fun y => by
                  simpa only [← run_bind] using
                    prob_idealMsgs_hasColl_eq_one L H a k1 B _ _ S' r' _ hcoll] using
                abs_prob_sub_le_one _ _
            | none =>
              simp only [bind_assoc, run_bind, run_sample]
              refine abs_prob_bind_sub_le _ _ _ _ fun y => ?_
              simpa only [← run_bind] using abs_lazy_hybrid_sub_ideal_le L H a k1 B
                (Function.update outTbl (cascadeState H a k1 xs) (some y))
                (Function.update msgTbl ⟨xs, h⟩ (some y)) (⟨xs, h⟩ :: msgs) S' r' (some (st', y))
                (fun m y0 hm0 => by
                  by_cases he : m = ⟨xs, h⟩
                  · subst he
                    simp_all
                  · simp only [Function.update_of_ne he] at hm0
                    have hne_s : cascadeState H a k1 m.val ≠ cascadeState H a k1 xs := fun hst => by
                      have := (hinv m y0 hm0).symm.trans (hst ▸ ho)
                      cases this
                    simp [hne_s, hinv m y0 hm0])
                (fun s hs => if he : s = cascadeState H a k1 xs then
                    ⟨⟨xs, h⟩, List.mem_cons_self, he.symm⟩
                  else (hseen s (by simpa [he] using hs)).imp fun _ ⟨hm', hst⟩ =>
                    ⟨List.mem_cons_of_mem _ hm', hst⟩)
                (fun m => by by_cases he : m = ⟨xs, h⟩ <;> simp [he, hmsgs m])
        · simp [h, run_pure]
    · simp [run_pure]

private theorem prob_avg_hasColl_le_checkCascade [DecidableEq K] [DecidableEq M]
    {L : ℕ} (H : OracleDom Salt K M → K) (a : Salt)
    (p : ProbComp (Finset K × List (BlockMsg M L))) :
    (Fintype.card K : ℝ)⁻¹ * ∑ k1 : K, Pr[p >>= fun x => pure (hasColl H a k1 x.2)] ≤
      Pr[p >>= fun x =>
        (checkCascade a x.1 (bfsEdges L (x.2.map Subtype.val))).run (pure <| H ·)] :=
  (prob_bind_uniform_comm p _).symm.trans_le <| prob_bind_le p _ _ fun ⟨S, msgs⟩ => by
    rw [ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
    have hmlen : ∀ m ∈ msgs.map Subtype.val, m.length ≤ L := fun _ hm =>
      (List.mem_map.mp hm).elim fun b ⟨_, hb⟩ => hb ▸ b.property
    by_cases hemp : (bfsEdges L (msgs.map Subtype.val)).isEmpty
    · have hbe : bfsEdges L (msgs.map Subtype.val) = [] := List.isEmpty_iff.mp hemp
      have hc (k1 : K) : hasColl H a k1 msgs = false := by
        refine Bool.eq_false_iff.mpr fun h => ?_
        obtain ⟨m₁, hm₁, m₂, hm₂, hne, _⟩ := of_decide_eq_true h
        have hnil m (hm : m ∈ msgs.map Subtype.val) :=
          (bfsEdges_covers hm (hmlen m hm)).elim id fun ⟨e, he, _⟩ => by
            rw [hbe] at he
            cases he
        exact hne (by rw [hnil _ (List.mem_map_of_mem hm₁), hnil _ (List.mem_map_of_mem hm₂)])
      simp [hc, checkCascade]
    · simp only [checkCascade, hemp, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample,
        ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k1 _ => ?_) (by positivity)
      by_cases hc : hasColl H a k1 msgs = true
      · obtain ⟨m₁, hm₁, m₂, hm₂, hne, heq⟩ := of_decide_eq_true hc
        have h1 := prob_checkCascade_eq_one_of_collision H a S hmlen k1
          ⟨_, List.mem_map_of_mem hm₁, _, List.mem_map_of_mem hm₂, hne, heq⟩
        by_cases hkS : k1 ∈ S
        · simp [hc, hkS]
        · have h1' : Pr[(checkCascadeWalk a (bfsEdges L (msgs.map Subtype.val)) (insert k1 S)
              (fun _ => k1)).run (pure <| H ·)] = 1 := by
            simpa only [hkS, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply,
              ENNReal.toReal_one] using congrArg (Pr[·]) h1
          simp only [hc, hkS, ↓reduceIte, h1', ProbComp.eval_pure, PMF.pure_apply,
            ENNReal.toReal_one, le_refl]
      · simp [Bool.eq_false_iff.mpr hc]

omit [Fintype K] [Nonempty K] in
private theorem run_saltedCascadeLoop_bind_eq
    (L : ℕ) (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) (fOut : K → K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × K)),
      (saltedCascadeLoop L a (fun m => cascadeStateM a k1 m.val >>= (pure <| fOut ·)) B r st).run
        (pure <| H ·) =
      (saltedCascadeLoop L a (fun m => pure (fOut (cascadeState H a k1 m.val))) B r st).run
        (pure <| H ·)
  | 0, st => by
    unfold saltedCascadeLoop
    simp only [run_bind]
  | r' + 1, st => by
    unfold saltedCascadeLoop
    simp only [run_bind]
    refine congrArg ((B (a, st)).run (pure <| H ·) >>= ·) (funext ?_)
    rintro (⟨xs, st'⟩ | _)
    · by_cases h : xs.length ≤ L
      · simp only [h, ↓reduceDIte, run_bind, run_cascadeStateM, pure_bind, run_pure,
          run_saltedCascadeLoop_bind_eq L H a k1 fOut B r']
      · simp [h]
    · rfl

private theorem cylinderAcc_keyLog_le
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M]
    {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt)
    {α : Type} {p : ProbOracleComp (fun _ : OracleDom Salt K M => K) α} {t : ℕ}
    (hp : p.IsQueryBounded t)
    (cont : α × Finset K → ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool) {C : ℝ} :
    ∀ (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K) (S : Finset K),
      Disjoint J O.fixed → badInKeys O.fixed a ⊆ S →
      (∀ u x, (a, Sum.inl (u, x)) ∈ J → u ∈ S) →
      (∀ v S' J' z', S'.card ≤ S.card + t → Disjoint J' O.fixed → badInKeys O.fixed a ⊆ S' →
        (∀ u x, (a, Sum.inl (u, x)) ∈ J' → u ∈ S') →
        cylinderAcc O.toPMF J' z' (cont (v, S')) ≤ C * (1 / (Fintype.card K : ℝ) ^ J'.card)) →
      cylinderAcc O.toPMF J z ((simulateState (keyLogHandler a) p).run S >>= cont) ≤
        C * (1 / (Fintype.card K : ℝ) ^ J.card) := by
  induction hp with
  | pure v m => exact fun J z S hJD hbad hJk hk => hk v S J z (by omega) hJD hbad hJk
  | liftBind q contP m _ ih =>
    intro J z S hJD hbad hJk hk
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero] at hk ⊢
      rw [show (simulateState (keyLogHandler a) (OracleComp.query (Sum.inl d) >>= contP)).run S
          >>= cont = OracleComp.query (Sum.inl d) >>= fun c =>
            (simulateState (keyLogHandler a) (contP c)).run S >>= cont from rfl,
        cylinderAcc_query_inl]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J z S hJD hbad hJk hk)
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (by positivity)])
    | inr q =>
      simp only [Sum.elim_inr] at hk ⊢
      change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= fun r =>
        (simulateState (keyLogHandler a) (contP r)).run (trackInKey a q S) >>= cont) ≤ _
      have htrk (h : ∀ u x, q = (a, Sum.inl (u, x)) → u ∈ S) : trackInKey a q S = S := by
        rcases q with ⟨a', ⟨u, x⟩ | _⟩
        · by_cases ha : a' = a
          · simp [trackInKey, ha, h u x (by simp [ha])]
          · simp [trackInKey, ha]
        · rfl
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ hH => (O.mem_support_toPMF_iff _).mp hH)
          hqI, htrk fun u x he => hbad ((mem_badInKeys_iff _ a u).mpr ⟨x, he ▸ hqI⟩)]
        exact ih (O.vals q) J z S hJD hbad hJk fun v S' J' z' hS => hk v S' J' z' (by omega)
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ, htrk fun u x he => hJk u x (he ▸ hqJ)]
          exact ih (z q) J z S hJD hbad hJk fun v S' J' z' hS => hk v S' J' z' (by omega)
        · rw [cylinderAcc_split_coord O.toPMF z hqJ]
          have ⟨hsub, hsc⟩ : S ⊆ trackInKey a q S ∧ (trackInKey a q S).card ≤ S.card + 1 := by
            rcases q with ⟨a', ⟨_, _⟩ | _⟩
            · by_cases ha : a' = a <;>
                simp [trackInKey, ha, Finset.subset_insert, Finset.card_insert_le]
            · simp [trackInKey]
          refine (Finset.sum_le_sum fun r _ => ih r (insert q J) (Function.update z q r)
            (trackInKey a q S) (Finset.disjoint_insert_left.mpr ⟨hqI, hJD⟩) (hbad.trans hsub)
            (fun u x hm => (Finset.mem_insert.mp hm).elim (fun he => by simp [trackInKey, he.symm])
              fun hm => hsub (hJk u x hm))
            fun v S' J' z' hS => hk v S' J' z' (by omega)).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.card_insert_of_notMem hqJ,
            pow_succ]
          field_simp [hK_pos.ne']

private theorem cylinderAcc_idealMsgs_check_le
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K] [Fintype M] [DecidableEq M]
    {P L q T : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt)
    {B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (tbl : BlockMsg M L → Option K) (msgs : List (BlockMsg M L)) (S : Finset K)
      (st : Option (State × K)) (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K),
      msgs.length + r ≤ q → S.card + (r + 1) * T ≤ (badInKeys O.fixed a).card + (q + 1) * T →
      Disjoint J O.fixed → badInKeys O.fixed a ⊆ S →
      (∀ u x, (a, Sum.inl (u, x)) ∈ J → u ∈ S) →
      cylinderAcc O.toPMF J z (idealMsgsLoop L a B tbl msgs S r st >>= fun p =>
        checkCascade a p.1 (bfsEdges L (p.2.map Subtype.val))) ≤
        ((((q * L + 1) * ((badInKeys O.fixed a).card + (q + 1) * T) +
          (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (1 / (Fintype.card K : ℝ) ^ J.card)
  | r, tbl, msgs, S, st, J, z, hqlen, hScard, hJD, hbad, hJk => by
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    unfold idealMsgsLoop
    simp only [bind_assoc]
    refine cylinderAcc_keyLog_le O a (hB (a, st)) _ J z S hJD hbad hJk
      fun resp S' J' z' hS'c hJD' hbad' hJk' => ?_
    have hbase := (cylinderAcc_checkCascade_le O a L (msgs.map Subtype.val) J' z' S' hJD' hbad'
      hJk').trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
        have he : (bfsEdges L (msgs.map Subtype.val)).length ≤ q * L := by
          simpa using (bfsEdges_length_le L (msgs.map Subtype.val)).trans
            (Nat.mul_le_mul_right L (by simpa using (by omega : msgs.length ≤ q)))
        have hS'le : S'.card ≤ (badInKeys O.fixed a).card + (q + 1) * T := by
          have : (r + 1) * T = r * T + T := by ring
          omega
        exact Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right he 1) hS'le)
          (Nat.choose_le_choose 2 (Nat.add_le_add_right he 1)))) hK_pos.le) (by positivity))
    rcases resp with ⟨xs, st'⟩ | _
    · cases r with
      | zero => exact hbase
      | succ r' =>
        have hSstep : S'.card + (r' + 1) * T ≤ (badInKeys O.fixed a).card + (q + 1) * T := by
          have : (r' + 1 + 1) * T = (r' + 1) * T + T := by ring
          omega
        by_cases h : xs.length ≤ L
        · simp only [h, ↓reduceDIte]
          cases tbl ⟨xs, h⟩ with
          | some y =>
            exact cylinderAcc_idealMsgs_check_le (q := q) O a hB r' tbl msgs S'
              (some (st', y)) J' z' (by omega) hSstep hJD' hbad' hJk'
          | none =>
            dsimp only []
            rw [bind_assoc, cylinderAcc_sample_unif_eq]
            exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              cylinderAcc_idealMsgs_check_le (q := q) O a hB r'
                (Function.update tbl ⟨xs, h⟩ (some y)) (⟨xs, h⟩ :: msgs) S' (some (st', y)) J' z'
                ((show (⟨xs, h⟩ :: msgs).length + r' = msgs.length + (r' + 1) by
                  simp [List.length_cons, Nat.add_assoc, Nat.add_comm]) ▸ hqlen)
                hSstep hJD' hbad' hJk')
              (by positivity)).trans_eq (by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  inv_mul_cancel_left₀ hK_pos.ne'])
        · simpa [h] using hbase
    · exact hbase

end Coupling

/-! ### Main Inner-Cascade `BF-ROM` Bound -/

private theorem prob_bfrom_id_eq {Salt K M : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P)
    (body : Salt → ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool)
    (g : Salt → (OracleDom Salt K M → K) → ℝ)
    (hg : ∀ a H, Pr[(body a).run (pure <| H ·)] = g a H) :
    letI : Fintype (OracleDom Salt K M → K) := Pi.instFintype
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal * g a H := by
  have h := prob_bfrom_salt_eq (Equiv.refl _) O body g hg
  simpa [Equiv.refl_symm] using h

/-- **Inner-Cascade Stage Bound (`BF-ROM`).** Replacing `fOut (cascadeState H a k1 xs)` in
`saltedCascadeHybridExp` by an independent uniform random function `f : BlockMsg M L -> K` changes
the acceptance probability against any `P`-bit-fixing oracle `O` by at most
`(q * L + 1) * P / (|Salt| * |K|) + ((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2) / |K|`. -/
public theorem bfrom_saltedCascade_inner_le {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M]
    {P L q T : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCascadeHybridExp L q) B)
      (bfromGame O (saltedCascadeIdealExp L q) B) : ℝ) ≤
      ((q * L + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) /
          (Fintype.card K : ℝ) := by
  let : Fintype (OracleDom Salt K M → K) := Pi.instFintype
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  let c : ℝ := (Fintype.card K : ℝ)⁻¹
  let lh a H k1 := (lazyCascadeLoop L a (fun m => cascadeState H a k1 m.val) B
    (fun _ => none) q none).run (pure <| H ·)
  let li a (H : OracleDom Salt K M → K) := (lazyCascadeLoop L a id B (fun _ => none) q none).run
    (pure <| H ·)
  have hreal_eq : Pr[bfromGame O (saltedCascadeHybridExp L q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, ∑ H, (O.toPMF H).toReal * (c * ∑ k1, Pr[lh a H k1]) := by
    rw [bfromGame, saltedCascadeHybridExp, prob_bfrom_id_eq O _ (fun a H => c * ∑ k1, Pr[lh a H k1])
      fun a H => by
        have ht (k1 : K) : ∑ fOut : K → K, (PMF.uniformOfFintype (K → K) fOut).toReal *
            Pr[(saltedCascadeLoop L a (fun m => cascadeStateM a k1 m.val >>=
              fun st => pure (fOut st)) B q none).run (pure <| H ·)] = Pr[lh a H k1] := by
          simpa only [run_saltedCascadeLoop_bind_eq L H a k1 _ B q none] using
            prob_empty_lazy_eq L a (fun m : BlockMsg M L => cascadeState H a k1 m.val) H B q
        simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform, ht]
        rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]]
  have hideal_eq : Pr[bfromGame O (saltedCascadeIdealExp L q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, ∑ H, (O.toPMF H).toReal * (c * ∑ _k1 : K, Pr[li a H]) := by
    rw [bfromGame, saltedCascadeIdealExp, prob_bfrom_id_eq O _
      (fun a H => c * ∑ _k1 : K, Pr[li a H]) fun a H => by
        simpa only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform, id_eq,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c, inv_mul_cancel_left₀ hK.ne'] using
          prob_empty_lazy_eq L a (id : BlockMsg M L → BlockMsg M L) H B q]
  have hpoint a : |∑ H, (O.toPMF H).toReal * (c * ∑ k1, Pr[lh a H k1] - c * ∑ _k1 : K, Pr[li a H])|
      ≤ (((q * L + 1) * ((badInKeys O.fixed a).card + (q + 1) * T) +
        (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    have hcheck := cylinderAcc_idealMsgs_check_le (L := L) (q := q) O a hB q (fun _ => none) []
      (badInKeys O.fixed a) none ∅ (fun _ => Classical.choice ‹Nonempty K›) (by simp) (by simp)
      (Finset.disjoint_empty_left _) (Finset.Subset.refl _) (by simp)
    rw [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one,
      evalAgainstOracle, Probability.PMF.bind_apply_toReal] at hcheck
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun H _ => ?_).trans hcheck)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _)
      |>.trans (Finset.sum_le_sum fun k1 _ => abs_lazy_hybrid_sub_ideal_le L H a k1 B
        (fun _ => none) (fun _ => none) [] (badInKeys O.fixed a) q none
        (fun _ _ h => by cases h) (fun _ h => by simp at h) (fun _ => by simp)))
      (by positivity)).trans ?_) ENNReal.toReal_nonneg
    simpa only [run_bind, run_pure] using prob_avg_hasColl_le_checkCascade H a
      ((idealMsgsLoop L a B (fun _ => none) [] (badInKeys O.fixed a) q none).run (pure <| H ·))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal_eq, hideal_eq,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun a _ => by simpa only [← Finset.sum_sub_distrib, ← mul_sub] using hpoint a))
    (by positivity)).trans ?_
  have hbad : (∑ a : Salt, ((badInKeys O.fixed a).card : ℝ)) ≤ P := by
    exact_mod_cast (sum_card_badInKeys_le O.fixed).trans O.card_le
  refine (le_of_eq (show _ = ((q * L + 1 : ℕ) : ℝ) * (∑ a, ((badInKeys O.fixed a).card : ℝ)) /
      ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      (((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) by
    simp only [← Finset.sum_div, Nat.cast_add, Nat.cast_mul, mul_add, add_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hSalt.ne', hK.ne'])).trans (by gcongr)

end Cslib.Crypto.AIROM.SaltedCascade
