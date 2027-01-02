/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.ChainPlant
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# `latchHandler` Difference Lemma and Adaptive Query-Hit Bounds

Provides `evalBad` (reusing `OracleComp.latchHandler`), `abs_run_diff_le_evalBad`, the adaptive
query-hit bound `avg_patch_evalBad_le`, and helper averaging lemmas used by `BelowCut`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `latchHandler` Difference Lemma and Adaptive Query-Hit Bounds -/

/-- Run `p` against deterministic oracle `H0` while latching `true` on any query satisfying
`bad`, reusing `OracleComp.latchHandler`. -/
@[expose] public def evalBad {D R α : Type} (H₀ : D → R) (bad : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) α) : ProbComp Bool :=
  (ProbOracleComp.runState p
    (OracleComp.latchHandler (fun q => (pure (H₀ q) : ProbComp R)) (fun q _ => bad q))).run false
    >>= fun vb => pure vb.2

private theorem prob_run_bind_inl {D R α : Type} (H : D → R) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) α) (c : α → ProbComp Bool) :
    Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
        (fun q => pure (H q)) >>= c] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1),
        Pr[ProbOracleComp.run (cont a) (fun q => pure (H q)) >>= c] := by
  change Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
    (fun q => pure (H q)) >>= c] = _
  rw [run_bind]
  change Pr[(ProbComp.unifFin m >>= fun a =>
    ProbOracleComp.run (cont a) fun q => pure (H q)) >>= c] = _
  rw [bind_assoc, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem prob_run_bind_inr {D R α : Type} (H : D → R) (x : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α) (c : α → ProbComp Bool) :
    Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inr x)) cont)
        (fun q => pure (H q)) >>= c] =
      Pr[ProbOracleComp.run (cont (H x)) (fun q => pure (H q)) >>= c] := by
  change Pr[ProbOracleComp.run (ProbOracleComp.query (spec := fun _ : D => R) x >>= cont)
    (fun q => pure (H q)) >>= c] = _
  simp

/-- Two oracles agreeing wherever `bad = false` induce runs of `p >>= c` differing in acceptance
probability by at most `Pr[evalBad H2 bad p]`. -/
public theorem abs_run_diff_le_evalBad {D R α : Type}
    (H₁ H₂ : D → R) (bad : D → Bool)
    (hagree : ∀ q : D, bad q = false → H₁ q = H₂ q)
    (p : ProbOracleComp (fun _ : D => R) α) (c : α → ProbComp Bool) :
    |Pr[ProbOracleComp.run p (fun q => pure (H₁ q)) >>= c] -
      Pr[ProbOracleComp.run p (fun q => pure (H₂ q)) >>= c]| ≤
      Pr[evalBad H₂ bad p] := by
  have hiub := identicalUntilBad_latchHandler
    (fun q => PMF.pure (H₁ q)) (fun q => PMF.pure (H₂ q)) (fun q _ => bad q)
    fun q _ hq => by rw [hagree q hq]
  have hdiff := hiub.abs_sub_le p false (fun x => ProbComp.eval (c x.1)) true
  have hfst (K : D → R) :
      (runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (fun q _ => bad q)) p
          false).bind (fun x => ProbComp.eval (c x.1)) =
        ProbComp.eval (ProbOracleComp.run p (fun q => pure (K q)) >>= c) := by
    have hmap := runWith_latchHandler_map_fst (fun q => PMF.pure (K q)) (fun q _ => bad q) p false
    rw [show (runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (fun q _ => bad q)) p
          false).bind (fun x => ProbComp.eval (c x.1)) =
        ((runWith (OracleComp.latchHandler (fun q => PMF.pure (K q)) (fun q _ => bad q)) p
          false).map Prod.fst).bind (fun a => ProbComp.eval (c a)) by
      rw [PMF.bind_map]
      rfl, hmap, ProbComp.eval_bind, eval_run]
    simp [OracleComp.interpret]
  have heval :
      ((runWith (OracleComp.latchHandler (fun q => PMF.pure (H₂ q)) (fun q _ => bad q)) p
        false).toOuterMeasure {x | x.2 = true}).toReal = Pr[evalBad H₂ bad p] := by
    have hlaw : ProbComp.eval (evalBad H₂ bad p) =
        (runWith (OracleComp.latchHandler (fun q => PMF.pure (H₂ q)) (fun q _ => bad q)) p
          false).bind (fun vb => PMF.pure vb.2) := by
      simp only [evalBad, ProbComp.eval_bind, ProbComp.eval_pure, eval_runState]
      rw [show (fun q state => ProbComp.eval
            (OracleComp.latchHandler (fun q => (pure (H₂ q) : ProbComp R))
              (fun q _ => bad q) q state)) =
          OracleComp.latchHandler (fun q => PMF.pure (H₂ q)) (fun q _ => bad q) from
        funext fun q => funext fun state => by
          simp [OracleComp.latchHandler_apply, ProbComp.eval_pure]]
    congr 1
    rw [hlaw, PMF.toOuterMeasure_apply, PMF.bind_apply]
    exact tsum_congr fun x => by
      by_cases hx : x.2 = true
      · simp [Set.indicator, hx, PMF.pure_apply]
      · simp [Set.indicator, hx, PMF.pure_apply]
  rw [hfst H₁, hfst H₂, hiub.bad_eq p false, heval] at hdiff
  exact hdiff

/-- Hit predicate detecting queries `(a, i, r, k (i, r))` with `(i, r) in S`. -/
@[expose] public def hitOn {Salt X : Type} {L w : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (S : Finset (Fin L × Fin w)) (k : Fin L × Fin w → X) :
    WotsDom Salt X L w → Bool
  | (a', i', r', x') => decide (a' = a ∧ (i', r') ∈ S ∧ x' = k (i', r'))

private theorem avg_hitOn_query_le {Salt X : Type} {L w : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (S : Finset (Fin L × Fin w))
    (k_hi : {u : Fin L × Fin w // u ∉ S} → X) (q : WotsDom Salt X L w) :
    ∑ k_lo : {u : Fin L × Fin w // u ∈ S} → X,
      (uniformOracle {u : Fin L × Fin w // u ∈ S} X k_lo).toReal *
        (if hitOn a S (patchTable S k_hi k_lo) q then (1 : ℝ) else 0) ≤
      1 / (Fintype.card X : ℝ) := by
  rcases q with ⟨a', i', r', x'⟩
  by_cases hq : a' = a ∧ (i', r') ∈ S
  · have heq (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
        (if hitOn a S (patchTable S k_hi k_lo) (a', i', r', x') then (1 : ℝ) else 0) =
          if k_lo ⟨(i', r'), hq.2⟩ = x' then 1 else 0 := by
      simp [hitOn, hq.1, hq.2, patchTable, eq_comm]
    simp_rw [heq]
    exact (avg_uniform_coord_eq (⟨(i', r'), hq.2⟩ : {u : Fin L × Fin w // u ∈ S}) x').le
  · have hz (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
        hitOn a S (patchTable S k_hi k_lo) (a', i', r', x') = false := by
      simp only [hitOn, decide_eq_false_iff_not]
      exact fun ⟨h1, h2, _⟩ => hq ⟨h1, h2⟩
    simp only [hz, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity

/-- For any `T`-query program running against a fixed oracle `H0` independent of `k_lo`, the
probability of querying any `(a, i, r, k_lo (i, r))` with `(i, r) in S` is at most `T / |X|`. -/
public theorem avg_patch_evalBad_le {Salt X α : Type} {L w T : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (S : Finset (Fin L × Fin w))
    (k_hi : {u : Fin L × Fin w // u ∉ S} → X)
    {p : ProbOracleComp (fun _ : WotsDom Salt X L w => X) α} (hp : p.IsQueryBounded T) :
    ∑ k_lo : {u : Fin L × Fin w // u ∈ S} → X,
      (uniformOracle {u : Fin L × Fin w // u ∈ S} X k_lo).toReal *
        Pr[evalBad H₀ (hitOn a S (patchTable S k_hi k_lo)) p] ≤
      (T : ℝ) / (Fintype.card X : ℝ) := by
  let O : WotsDom Salt X L w → ProbComp X := fun q => pure (H₀ q)
  let μ := ProbComp.eval (p.runLog O)
  let bad (k_lo : {u : Fin L × Fin w // u ∈ S} → X) := hitOn a S (patchTable S k_hi k_lo)
  have hterm (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
      Pr[evalBad H₀ (bad k_lo) p] =
        ∑' z, (μ z).toReal * if z.2.any (fun e => bad k_lo e.1) then (1 : ℝ) else 0 := by
    have hlog := runWith_latchHandler_eq_eval_runLog O (fun q _ => bad k_lo q) p
    have h1 : ProbComp.eval (evalBad H₀ (bad k_lo) p) =
        (runWith (OracleComp.latchHandler (fun q => ProbComp.eval (O q))
          (fun q _ => bad k_lo q)) p false).map Prod.snd := by
      simp only [evalBad, ProbComp.eval_bind, ProbComp.eval_pure, eval_runState, PMF.map]
      congr 2
      funext q state
      simp [OracleComp.latchHandler_apply, ProbComp.eval_pure, O]
    rw [h1, hlog, PMF.map_comp,
      show μ.map (Prod.snd ∘ fun x => (x.1, x.2.any fun e => bad k_lo e.1)) =
        μ.bind fun z => PMF.pure (z.2.any fun e => bad k_lo e.1) from rfl,
      Probability.PMF.bind_apply_toReal_tsum]
    exact tsum_congr fun z => by cases z.2.any (fun e => bad k_lo e.1) <;> simp [PMF.pure_apply]
  have hsum (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
      Summable fun z => (μ z).toReal * if z.2.any (fun e => bad k_lo e.1) then (1 : ℝ) else 0 :=
    Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun _ _ => by split_ifs <;> norm_num
  have hlog_le (l : List (WotsDom Salt X L w × X)) :
      ∑ k_lo, (uniformOracle {u : Fin L × Fin w // u ∈ S} X k_lo).toReal *
        (if l.any (fun e => bad k_lo e.1) then (1 : ℝ) else 0) ≤
        (l.length : ℝ) / (Fintype.card X : ℝ) := by
    induction l with
    | nil => simp
    | cons e t ih =>
      have h1 (k_lo) : (if (e :: t).any (fun x => bad k_lo x.1) then (1 : ℝ) else 0) ≤
          (if bad k_lo e.1 then 1 else 0) + (if t.any (fun x => bad k_lo x.1) then 1 else 0) := by
        rw [List.any_cons]
        cases bad k_lo e.1 <;> cases t.any (fun x => bad k_lo x.1) <;> norm_num
      calc _ ≤ (∑ k_lo, (uniformOracle _ X k_lo).toReal * if bad k_lo e.1 then 1 else 0) +
                ∑ k_lo, (uniformOracle _ X k_lo).toReal *
                  if t.any (fun x => bad k_lo x.1) then 1 else 0 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun k_lo _ => by
                rw [← mul_add]
                exact mul_le_mul_of_nonneg_left (h1 k_lo) ENNReal.toReal_nonneg
        _ ≤ 1 / (Fintype.card X : ℝ) + (t.length : ℝ) / (Fintype.card X : ℝ) :=
              add_le_add (avg_hitOn_query_le a S k_hi e.1) ih
        _ = ((e :: t).length : ℝ) / (Fintype.card X : ℝ) := by
              rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← add_div, add_comm]
  change ∑ k_lo, (uniformOracle {u : Fin L × Fin w // u ∈ S} X k_lo).toReal *
    Pr[evalBad H₀ (bad k_lo) p] ≤ _
  simp_rw [hterm, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun k_lo _ => (hsum k_lo).mul_left _]
  simp_rw [mul_left_comm ((uniformOracle _ X _).toReal) ((μ _).toReal), ← Finset.mul_sum]
  refine Probability.PMF.tsum_toReal_mul_le_of_support μ
    (Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := (T : ℝ) / (Fintype.card X : ℝ))
      fun z hz => (abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))).trans_le
        ((hlog_le z.2).trans (by gcongr; exact_mod_cast hp.length_runLog_le O z hz)))
    fun z hz => (hlog_le z.2).trans (by gcongr; exact_mod_cast hp.length_runLog_le O z hz)

/-! ### Subset-Splitting and Bind Averaging Helpers -/

/-- Condition a uniform expectation over `S0` on the coordinates in `S0 \ S` when `S <= S0`. -/
public theorem avg_split_subset {α R : Type} [DecidableEq α]
    [Fintype R] [Nonempty R] {S S0 : Finset α} (hsub : S ⊆ S0)
    (k_hi0 : {u : α // u ∉ S0} → R)
    (g : (α → R) → ({u : α // u ∉ S} → R) → ℝ) {B : ℝ}
    (h : ∀ (k_hi : {u : α // u ∉ S} → R),
      ∑ k_lo : {u : α // u ∈ S} → R, (uniformOracle {u : α // u ∈ S} R k_lo).toReal *
        g (patchTable S k_hi k_lo) k_hi ≤ B) :
    ∑ k_lo0 : {u : α // u ∈ S0} → R, (uniformOracle {u : α // u ∈ S0} R k_lo0).toReal *
      g (patchTable S0 k_hi0 k_lo0) (fun u => patchTable S0 k_hi0 k_lo0 u.val) ≤ B := by
  let Sdiff : Finset {u : α // u ∈ S0} := Finset.univ.filter fun u => u.val ∈ S
  rw [sum_uniform_split Sdiff]
  refine (Finset.sum_le_sum fun k_mid _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ R), one_mul])
  let k_hi : {u : α // u ∉ S} → R := fun ⟨u, hu⟩ =>
    if h0 : u ∈ S0 then k_mid ⟨⟨u, h0⟩, by simp [Sdiff, hu]⟩ else k_hi0 ⟨u, h0⟩
  let eS : {u : {v : α // v ∈ S0} // u ∈ Sdiff} ≃ {u : α // u ∈ S} :=
    { toFun := fun ⟨⟨u, _⟩, hs⟩ => ⟨u, (Finset.mem_filter.mp hs).2⟩
      invFun := fun ⟨u, hs⟩ => ⟨⟨u, hsub hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eT : ({u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) ≃ ({u : α // u ∈ S} → R) :=
    Equiv.arrowCongr eS (Equiv.refl R)
  have hmatch (kl : {u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) :
      patchTable S0 k_hi0 (patchTable Sdiff k_mid kl) = patchTable S k_hi (eT kl) :=
    funext fun u => by
      by_cases h0 : u ∈ S0
      · by_cases hs : u ∈ S
        · have hsd : (⟨u, h0⟩ : {v : α // v ∈ S0}) ∈ Sdiff :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          simp only [patchTable, dite_eq_left h0, dite_eq_left hs, dite_eq_left hsd, eT, eS,
            Equiv.arrowCongr_apply, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.refl_apply]
        · simp only [patchTable, dite_eq_left h0, dite_eq_right hs,
            dite_eq_right (show (⟨u, h0⟩ : {v // v ∈ S0}) ∉ Sdiff by simp [Sdiff, hs]), k_hi]
      · simp only [patchTable, dite_eq_right h0,
          dite_eq_right (show u ∉ S from fun h' => h0 (hsub h')), k_hi]
  have hhi (kl : {u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) :
      (fun u : {u : α // u ∉ S} => patchTable S k_hi (eT kl) u.val) = k_hi :=
    funext fun u => by simp [patchTable, u.property]
  simp_rw [hmatch, hhi]
  have hcard : Fintype.card ({u : {v : α // v ∈ S0} // u ∈ Sdiff} → R) =
      Fintype.card ({u : α // u ∈ S} → R) := Fintype.card_congr eT
  have hsum :
      ∑ kl, (uniformOracle {u : {v : α // v ∈ S0} // u ∈ Sdiff} R kl).toReal *
        g (patchTable S k_hi (eT kl)) k_hi =
      ∑ kl, (uniformOracle {u : α // u ∈ S} R kl).toReal *
        g (patchTable S k_hi kl) k_hi := by
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard]
    exact Fintype.sum_equiv eT _ _ fun _ => rfl
  exact hsum.trans_le (h k_hi)

/-- Lift a uniform-table bound on the difference of two continuations across a fixed-oracle
program `p`. -/
public theorem avg_prob_bind_le {D R α β : Type} [Fintype β] [DecidableEq β]
    [Fintype R] [Nonempty R] (H : D → R) (p : ProbOracleComp (fun _ : D => R) α)
    (f₁ f₂ : (β → R) → α → ProbComp Bool) {B : ℝ}
    (hbase : ∀ v : α, ∑ k : β → R, (uniformOracle β R k).toReal *
      (Pr[f₁ k v] - Pr[f₂ k v]) ≤ B) :
    ∑ k : β → R, (uniformOracle β R k).toReal *
      (Pr[ProbOracleComp.run p (fun q => pure (H q)) >>= f₁ k] -
        Pr[ProbOracleComp.run p (fun q => pure (H q)) >>= f₂ k]) ≤ B := by
  induction p using OracleComp.induction with
  | pure v => simpa using hbase v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hrew' (k : β → R) :
          Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
              (fun q => pure (H q)) >>= f₁ k] -
            Pr[ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
              (fun q => pure (H q)) >>= f₂ k] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
            (Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₁ k] -
              Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₂ k]) := by
        rw [prob_run_bind_inl H m cont (f₁ k), prob_run_bind_inl H m cont (f₂ k),
          ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hrew', mul_left_comm _ (((m + 1 : ℕ) : ℝ)⁻¹), Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      rw [show (∑ i : β → R, (uniformOracle β R i).toReal *
            ∑ c : Fin (m + 1),
              (Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₁ i] -
                Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₂ i])) =
          ∑ c : Fin (m + 1), ∑ i : β → R, (uniformOracle β R i).toReal *
            (Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₁ i] -
              Pr[ProbOracleComp.run (cont c) (fun q => pure (H q)) >>= f₂ i]) by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr x =>
      simp_rw [prob_run_bind_inr H x cont]
      exact ih (H x)

end Cslib.Crypto.AIROM.SaltedWOTS
