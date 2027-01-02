/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Outer-Key Slice-Planting Stage for Salted Cascade / NMAC

This module introduces the intermediate hybrid experiment `saltedCascadeHybridExp`, where the
outer finalization function `st |-> H(a, Sum.inr (k2, st))` is replaced by an independent uniform
random function `fOut : K -> K`. Reusing the generic slice-planting engine in
`CslibFrontier.Crypto.Models.AIROM.SaltedSlice` via the domain equivalence
`Salt x K x (K + M) equiv Salt x ((K x M) + (K x K))`, it proves the `BF-ROM` outer-key bound
`P / (|Salt| * |K|) + ((q + 1) * T + q * L) / |K|`.
-/

namespace Cslib.Crypto.AIROM.SaltedCascade

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Hybrid Experiment with Independent Uniform Outer Function -/

/-- Intermediate hybrid experiment: sample uniform salt `a`, inner key `k1`, and independent
uniform outer function `fOut : K -> K`, then answer up to `q` adaptive block-list queries of
length at most `L` with `xs |-> fOut (cascadeState H a k1 xs)`. -/
@[expose] public noncomputable def saltedCascadeHybridExp {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq K] (L q : ℕ)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k1 ← ProbOracleComp.sample ($ᵗ K)
  let fOut ← ProbOracleComp.sample ($ᵗ (K → K))
  saltedCascadeLoop L a (fun m => cascadeStateM a k1 m.val >>= fun st => pure (fOut st)) B q none

/-! ### Reindexing into `SaltedSlice` Domain -/

private def sliceEquiv (Salt K M : Type) :
    (Salt × K × (K ⊕ M)) ≃ OracleDom Salt K M where
  toFun
    | (a, k, Sum.inl st) => (a, Sum.inr (k, st))
    | (a, k, Sum.inr x) => (a, Sum.inl (k, x))
  invFun
    | (a, Sum.inr (k, st)) => (a, k, Sum.inl st)
    | (a, Sum.inl (k, x)) => (a, k, Sum.inr x)
  left_inv := by rintro ⟨a, k, st | x⟩ <;> rfl
  right_inv := by rintro ⟨a, ⟨k, x⟩ | ⟨k, st⟩⟩ <;> rfl

private noncomputable def reindexProg {Salt K M α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt K M => K) α) :
    ProbOracleComp (fun _ : Salt × K × (K ⊕ M) => K) α :=
  ProbOracleComp.simulate (fun q => ProbOracleComp.query ((sliceEquiv Salt K M).symm q)) p

private theorem run_reindexProg {Salt K M α : Type}
    (p : ProbOracleComp (fun _ : OracleDom Salt K M => K) α) (H' : Salt × K × (K ⊕ M) → K) :
    (reindexProg p).run (fun q => pure (H' q)) =
      p.run (fun q => pure (H' ((sliceEquiv Salt K M).symm q))) := by
  simp [reindexProg, run_simulate, run_query]

private theorem isQueryBounded_reindexProg {Salt K M α : Type} {n : ℕ}
    {p : ProbOracleComp (fun _ : OracleDom Salt K M => K) α} (hp : p.IsQueryBounded n) :
    (reindexProg p).IsQueryBounded n :=
  ProbOracleComp.IsQueryBounded.simulate
    (fun q => IsQueryBounded.query ((sliceEquiv Salt K M).symm q)) hp

private theorem toPMF_single_toReal {D K : Type} [Fintype D] [DecidableEq D]
    [Fintype K] [Nonempty K] {P : ℕ}
    (Q : BitFixingOracle D K P) (H : D → K) (hH : H ∈ Q.toPMF.support) :
    (Q.toPMF H).toReal = 1 / (Fintype.card K : ℝ) ^ (Finset.univ \ Q.fixed).card := by
  classical
  have hprob := Q.toPMF_cylinder_toReal (J := Finset.univ \ Q.fixed) Finset.sdiff_disjoint H
  rw [Probability.PMF.toOuterMeasure_apply_toReal] at hprob
  rw [← hprob, Finset.sum_eq_single H]
  · simp
  · intro H' _ hne
    by_cases hm : H' ∈ {H' : D → K | ∀ x ∈ Finset.univ \ Q.fixed, H' x = H x}
    · have hns : H' ∉ Q.toPMF.support := fun hin => hne (funext fun x => by
        by_cases hx : x ∈ Q.fixed
        · rw [(Q.mem_support_toPMF_iff H').mp hin x hx, (Q.mem_support_toPMF_iff H).mp hH x hx]
        · exact hm x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))
      rw [ite_eq_left hm, (Q.toPMF.apply_eq_zero_iff H').mpr hns, ENNReal.toReal_zero]
    · rw [ite_eq_right hm]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem toPMF_reindex_eq {D Salt K M : Type}
    [Fintype D] [DecidableEq D]
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {P : ℕ} (e : D ≃ OracleDom Salt K M)
    (O : BitFixingOracle (OracleDom Salt K M) K P) (g : (OracleDom Salt K M → K) → ℝ) :
    let O' : BitFixingOracle D K P :=
      { fixed := O.fixed.image e.symm
        card_le := Finset.card_image_le.trans O.card_le
        vals := fun q => O.vals (e q) }
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H', (O'.toPMF H').toReal * g (fun q => H' (e.symm q)) := by
  intro O'
  let eqv := Equiv.arrowCongr e.symm (Equiv.refl K)
  refine Fintype.sum_equiv eqv _ _ fun H => ?_
  have hsupp : eqv H ∈ O'.toPMF.support ↔ H ∈ O.toPMF.support := by
    simp only [O'.mem_support_toPMF_iff, O.mem_support_toPMF_iff, O', eqv,
      Equiv.arrowCongr_apply, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Equiv.apply_symm_apply, Function.comp_apply,
      Equiv.refl_apply, Equiv.symm_symm]
  have heq : (O'.toPMF (eqv H)).toReal = (O.toPMF H).toReal := by
    by_cases hH : H ∈ O.toPMF.support
    · rw [toPMF_single_toReal O' (eqv H) (hsupp.mpr hH), toPMF_single_toReal O H hH]
      have hcf : O'.fixed.card = O.fixed.card := Finset.card_image_of_injective _ e.symm.injective
      have hcd := Fintype.card_congr e
      simp only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcf, hcd]
    · rw [(O'.toPMF.apply_eq_zero_iff _).mpr (mt hsupp.mp hH),
        (O.toPMF.apply_eq_zero_iff _).mpr hH]
  rw [heq, show (fun q => eqv H (e.symm q)) = H from funext fun q => by simp [eqv]]

/-! ### Reindexed Real, Blind, and Hit Loops -/

section Loops

variable {Salt K M State : Type}

private noncomputable def realOutLoop (L : ℕ) (a : Salt) (k1 k2 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ℕ → Option (State × K) → ProbOracleComp (fun _ : Salt × K × (K ⊕ M) => K) Bool
  | 0, st => reindexProg (B (a, st)) >>= Sum.elim (fun _ => pure false) pure
  | r' + 1, st => do
    match ← reindexProg (B (a, st)) with
    | Sum.inr b => return b
    | Sum.inl (xs, st') =>
      if xs.length ≤ L then
        let stL ← reindexProg (cascadeStateM a k1 xs)
        let y ← ProbOracleComp.query (a, k2, Sum.inl stL)
        realOutLoop L a k1 k2 B r' (some (st', y))
      else return false

private theorem run_realOutLoop_eq (L : ℕ) (a : Salt) (k1 k2 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool))
    (H' : Salt × K × (K ⊕ M) → K) :
    ∀ (r : ℕ) (st : Option (State × K)),
      (realOutLoop L a k1 k2 B r st).run (fun q => pure (H' q)) =
        (saltedCascadeLoop L a (fun m => nmacEvalM a k1 k2 m.val) B r st).run
          (fun q => pure (H' ((sliceEquiv Salt K M).symm q)))
  | 0, st => by
    unfold realOutLoop saltedCascadeLoop
    simp only [run_bind, run_reindexProg]
    exact congrArg (_ >>= ·) (funext fun r => by rcases r with _ | _ <;> rfl)
  | r' + 1, st => by
    unfold realOutLoop saltedCascadeLoop
    simp only [run_bind, run_reindexProg]
    refine congrArg (_ >>= ·) (funext ?_)
    rintro (⟨xs, st'⟩ | b)
    · by_cases hlen : xs.length ≤ L
      · simp only [hlen, ↓reduceDIte, ↓reduceIte, nmacEvalM, bind_assoc, run_bind,
          run_reindexProg, run_query, pure_bind, sliceEquiv]
        exact congrArg (_ >>= ·) (funext fun stL =>
          run_realOutLoop_eq L a k1 k2 B H' r' (some (st', H' (a, k2, Sum.inl stL))))
      · simp [hlen]
    · rfl

private noncomputable def blindOutLoop (L : ℕ) (H' : Salt × K × (K ⊕ M) → K) (a : Salt) (k1 : K)
    (f : K ⊕ M → K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ℕ → Option (State × K) → ProbComp Bool
  | 0, st => (reindexProg (B (a, st))).run (fun q => pure (H' q)) >>=
      Sum.elim (fun _ => pure false) pure
  | r' + 1, st => do
    match ← (reindexProg (B (a, st))).run fun q => pure (H' q) with
    | Sum.inr b => return b
    | Sum.inl (xs, st') =>
      if xs.length ≤ L then
        let stL ← (reindexProg (cascadeStateM a k1 xs)).run fun q => pure (H' q)
        blindOutLoop L H' a k1 f B r' (some (st', f (Sum.inl stL)))
      else return false

private theorem blindOutLoop_eq_hybrid (L : ℕ) (H' : Salt × K × (K ⊕ M) → K) (a : Salt) (k1 : K)
    (f : K ⊕ M → K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × K)),
      blindOutLoop L H' a k1 f B r st =
        (saltedCascadeLoop L a
          (fun m => cascadeStateM a k1 m.val >>= fun stL => pure (f (Sum.inl stL))) B r st).run
          (fun q => pure (H' ((sliceEquiv Salt K M).symm q)))
  | 0, st => by
    unfold blindOutLoop saltedCascadeLoop
    simp only [run_bind, run_reindexProg]
    exact congrArg (_ >>= ·) (funext fun r => by rcases r with _ | _ <;> rfl)
  | r' + 1, st => by
    unfold blindOutLoop saltedCascadeLoop
    simp only [run_bind, run_reindexProg]
    refine congrArg (_ >>= ·) (funext ?_)
    rintro (⟨xs, st'⟩ | b)
    · by_cases hlen : xs.length ≤ L
      · simp only [hlen, ↓reduceDIte, ↓reduceIte, bind_assoc, run_bind, pure_bind]
        exact congrArg (_ >>= ·) (funext fun stL =>
          blindOutLoop_eq_hybrid L H' a k1 f B r' (some (st', f (Sum.inl stL))))
      · simp [hlen]
    · rfl

private noncomputable def hitOutLoop [DecidableEq Salt] [DecidableEq K]
    (L : ℕ) (H' : Salt × K × (K ⊕ M) → K) (f : K ⊕ M → K) (a : Salt) (k1 k2 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ℕ → Option (State × K) → ProbComp Bool
  | 0, st => evalFlag H' a k2 false (reindexProg (B (a, st))) fun _ => pure false
  | r' + 1, st =>
    evalFlag H' a k2 false (reindexProg (B (a, st))) fun resp =>
      match resp with
      | Sum.inr _ => pure false
      | Sum.inl (xs, st') =>
        if xs.length ≤ L then
          evalFlag H' a k2 false (reindexProg (cascadeStateM a k1 xs)) fun stL =>
            hitOutLoop L H' f a k1 k2 B r' (some (st', f (Sum.inl stL)))
        else pure false

private theorem abs_realOutLoop_plant_sub_blind_le [DecidableEq Salt] [DecidableEq K]
    (L : ℕ) (H' : Salt × K × (K ⊕ M) → K) (f : K ⊕ M → K) (a : Salt) (k1 k2 : K)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × K)),
      |Pr[(realOutLoop L a k1 k2 B r st).run fun x => pure (plantOracle a k2 H' f x)] -
        Pr[blindOutLoop L H' a k1 f B r st]| ≤ Pr[hitOutLoop L H' f a k1 k2 B r st]
  | 0, st => by
    unfold realOutLoop blindOutLoop hitOutLoop
    rw [show Pr[(reindexProg (B (a, st))).run (fun q => pure (H' q)) >>=
          Sum.elim (fun _ => pure false) pure] =
        Pr[(reindexProg (B (a, st)) >>= Sum.elim (fun _ => pure false) pure).run
          fun x => pure (H' x)] by
      rw [run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun r => by
        rcases r with _ | _ <;> simp)) ]
    exact abs_plant_step_le H' f a k2 _ _ _ fun r => by rcases r with _ | _ <;> simp [run_pure]
  | r' + 1, st => by
    let c₁ : (List M × State) ⊕ Bool → ProbOracleComp (fun _ : Salt × K × (K ⊕ M) => K) Bool
      | .inr b => pure b
      | .inl (xs, st') =>
        if xs.length ≤ L then
          reindexProg (cascadeStateM a k1 xs) >>= fun stL =>
            ProbOracleComp.query (a, k2, Sum.inl stL) >>= fun y =>
              realOutLoop L a k1 k2 B r' (some (st', y))
        else pure false
    let c₂ : (List M × State) ⊕ Bool → ProbOracleComp (fun _ : Salt × K × (K ⊕ M) => K) Bool
      | .inr b => pure b
      | .inl (xs, st') =>
        if xs.length ≤ L then
          ProbOracleComp.sample ((reindexProg (cascadeStateM a k1 xs)).run fun q => pure (H' q))
            >>= fun stL => ProbOracleComp.sample (blindOutLoop L H' a k1 f B r'
              (some (st', f (Sum.inl stL))))
        else pure false
    have hblind : Pr[blindOutLoop L H' a k1 f B (r' + 1) st] =
        Pr[(reindexProg (B (a, st)) >>= c₂).run fun x => pure (H' x)] := by
      rw [blindOutLoop, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext ?_))
      rintro (⟨xs, st'⟩ | b)
      · by_cases hlen : xs.length ≤ L <;> simp [c₂, hlen, run_bind, run_sample, run_pure]
      · simp [c₂, run_pure]
    rw [realOutLoop, hitOutLoop, hblind]
    refine abs_plant_step_le H' f a k2 c₁ c₂ _ ?_
    rintro (⟨xs, st'⟩ | b)
    · by_cases hlen : xs.length ≤ L
      · simp only [c₁, c₂, hlen, ↓reduceIte]
        let d₂ : K → ProbOracleComp (fun _ : Salt × K × (K ⊕ M) => K) Bool := fun stL =>
          ProbOracleComp.sample (blindOutLoop L H' a k1 f B r' (some (st', f (Sum.inl stL))))
        rw [show Pr[(ProbOracleComp.sample
              ((reindexProg (cascadeStateM a k1 xs)).run fun q => pure (H' q)) >>= d₂).run
              fun x => pure (H' x)] =
            Pr[(reindexProg (cascadeStateM a k1 xs) >>= d₂).run fun x => pure (H' x)] by
          simp [d₂, run_bind, run_sample]]
        exact abs_plant_step_le H' f a k2 _ d₂ _ fun stL => by
          simpa [d₂, plantOracle, run_bind, run_query, run_sample] using
            abs_realOutLoop_plant_sub_blind_le L H' f a k1 k2 B r' (some (st', f (Sum.inl stL)))
      · simp [c₁, c₂, hlen, run_pure]
    · simp [c₁, c₂, run_pure]

private theorem sum_hitOutLoop_le [Fintype K] [DecidableEq Salt] [DecidableEq K]
    {L T : ℕ} (H' : Salt × K × (K ⊕ M) → K) (f : K ⊕ M → K) (a : Salt) (k1 : K)
    {B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × K)),
      ∑ k2 : K, Pr[hitOutLoop L H' f a k1 k2 B r st] ≤ (((r + 1) * T + r * L : ℕ) : ℝ)
  | 0, st => by
    simpa [hitOutLoop] using sum_evalFlag_le H' a (isQueryBounded_reindexProg (hB (a, st)))
      (fun _ _ => pure false) (C := 0) (fun _ => by simp)
  | r' + 1, st => by
    unfold hitOutLoop
    refine (sum_evalFlag_le H' a (isQueryBounded_reindexProg (hB (a, st))) _
      (C := (((r' + 1) * T + r' * L + L : ℕ) : ℝ)) fun resp => ?_).trans_eq (by
        push_cast
        ring)
    rcases resp with ⟨xs, st'⟩ | _
    · by_cases hlen : xs.length ≤ L
      · simp only [hlen, ↓reduceIte]
        exact (sum_evalFlag_le H' a
          (isQueryBounded_reindexProg (isQueryBounded_cascadeStateM a k1 xs))
          (fun k2 stL => hitOutLoop L H' f a k1 k2 B r' (some (st', f (Sum.inl stL))))
          (C := (((r' + 1) * T + r' * L : ℕ) : ℝ))
          (fun stL => sum_hitOutLoop_le H' f a k1 hB r' (some (st', f (Sum.inl stL))))).trans
          (by cast_linarith)
      · simp only [hlen, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
          Finset.sum_const_zero, ENNReal.toReal_zero]
        positivity
    · simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity

end Loops

/-! ### Main Outer-Key `BF-ROM` Bound -/

private theorem avg_mem_unit {K : Type} [Fintype K] [Nonempty K]
    (x : K → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) :
    0 ≤ (Fintype.card K : ℝ)⁻¹ * ∑ k : K, x k ∧ (Fintype.card K : ℝ)⁻¹ * ∑ k : K, x k ≤ 1 := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hx k).1),
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hx k).2)
      (by positivity)).trans_eq (by simp [hK_pos.ne'])⟩

private theorem sum_weight_mul_inv_sum {α β : Type} [Fintype α] [Fintype β]
    (c : ℝ) (w : α → ℝ) (u : β → ℝ) (g : α → β → ℝ) :
    ∑ x, w x * (c * ∑ y, u y * g x y) = c * ∑ y, u y * ∑ x, w x * g x y := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

/-- Rewrite `Pr[evalAgainstOracle O.toPMF (sample ($ᵗ Salt) >>= body)]` as the average over salts
`a` and reindexed oracles `H'` of `g a H'`. -/
public theorem prob_bfrom_salt_eq {D Salt K M : Type}
    [Fintype D] [DecidableEq D]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (e : D ≃ OracleDom Salt K M) (O : BitFixingOracle (OracleDom Salt K M) K P)
    (body : Salt → ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool)
    (g : Salt → (D → K) → ℝ)
    (hg : ∀ a H', Pr[(body a).run fun q => pure (H' (e.symm q))] = g a H') :
    let O' : BitFixingOracle D K P :=
      ⟨O.fixed.image e.symm, Finset.card_image_le.trans O.card_le, fun q => O.vals (e q)⟩
    letI : Fintype (D → K) := Pi.instFintype
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= body)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H', (O'.toPMF H').toReal * g a H' := by
  intro O'
  let : Fintype (D → K) := Pi.instFintype
  rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal, toPMF_reindex_eq e O]
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, hg]
  simpa only [one_mul] using
    sum_weight_mul_inv_sum (Fintype.card Salt : ℝ)⁻¹ (O'.toPMF · |>.toReal) (fun _ => 1)
      (fun H' a => g a H')

private theorem prob_hybrid_body_eq {Salt K M State : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] (L : ℕ) (H' : Salt × K × (K ⊕ M) → K) (a : Salt)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool)) (q : ℕ) :
    Pr[(ProbOracleComp.sample ($ᵗ K) >>= fun k1 =>
        ProbOracleComp.sample ($ᵗ (K → K)) >>= fun fOut =>
          saltedCascadeLoop L a (fun m => cascadeStateM a k1 m.val >>=
            fun st => pure (fOut st)) B q none).run
        (pure <| H' <| (sliceEquiv Salt K M).symm ·)] =
      ∑ f, (uniformOracle (K ⊕ M) K f).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ∑ k1, Pr[blindOutLoop L H' a k1 f B q none]) := by
  have hterm (k1 : K) :
      ∑ fOut : K → K, (PMF.uniformOfFintype (K → K) fOut).toReal *
        Pr[(saltedCascadeLoop L a (fun m => cascadeStateM a k1 m.val >>=
            fun st => pure (fOut st)) B q none).run
          (pure <| H' <| (sliceEquiv Salt K M).symm ·)] =
        ∑ f, (uniformOracle (K ⊕ M) K f).toReal * Pr[blindOutLoop L H' a k1 f B q none] := by
    have h := congrArg (fun μ : PMF (K → K) =>
      Pr[μ.bind fun fOut => ProbComp.eval ((saltedCascadeLoop L a (fun m => cascadeStateM a
        k1 m.val >>= fun st => pure (fOut st)) B q none).run
          (pure <| H' <| (sliceEquiv Salt K M).symm ·))])
      (Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := K)
        (Function.Embedding.inl : K ↪ K ⊕ M)).symm
    simp only [PMF.bind_map, Probability.PMF.bind_apply_toReal] at h
    simpa only [Function.comp_def, Function.Embedding.inl_apply, uniformOracle,
      blindOutLoop_eq_hybrid] using h
  simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform]
  simp_rw [hterm]
  rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  simpa only [one_mul, mul_left_comm _ (Fintype.card K : ℝ)⁻¹, ← Finset.mul_sum] using
    sum_weight_mul_inv_sum (Fintype.card K : ℝ)⁻¹ (fun _ => 1)
      (fun f => (uniformOracle (K ⊕ M) K f).toReal)
      (fun k1 f => Pr[blindOutLoop L H' a k1 f B q none])

/-- **Outer-Key Stage Bound (`BF-ROM`).** Replacing the outer finalization key `k2` in
`saltedCascadeRealExp` by an independent uniform random function `fOut : K -> K` changes the
acceptance probability against any `P`-bit-fixing oracle `O` by at most
`P / (|Salt| * |K|) + ((q + 1) * T + q * L) / |K|`. -/
public theorem bfrom_saltedCascade_outer_le {Salt K M State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M]
    {P L q T : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P)
    (B : Salt × Option (State × K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) ((List M × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCascadeRealExp L q) B)
      (bfromGame O (saltedCascadeHybridExp L q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T + q * L : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let : Fintype (Salt × K × (K ⊕ M) → K) := Pi.instFintype
  let D' := Salt × K × (K ⊕ M) → K
  let c : ℝ := (Fintype.card K : ℝ)⁻¹
  let O' : BitFixingOracle _ K P := ⟨O.fixed.image (sliceEquiv Salt K M).symm,
    Finset.card_image_le.trans O.card_le, fun q => O.vals (sliceEquiv Salt K M q)⟩
  let realRun a k2 (H' : D') := c * ∑ k1, Pr[(realOutLoop L a k1 k2 B q none).run (pure <| H' ·)]
  let blindRun a (H' : D') f := c * ∑ k1, Pr[blindOutLoop L H' a k1 f B q none]
  let hitRun a k2 (H' : D') f := c * ∑ k1, Pr[hitOutLoop L H' f a k1 k2 B q none]
  let idealRun a (H' : D') := ∑ f, (uniformOracle (K ⊕ M) K f).toReal * blindRun a H' f
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hreal_eq : Pr[bfromGame O (saltedCascadeRealExp L q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a, c * ∑ k2, ∑ H', (O'.toPMF H').toReal * realRun a k2 H' := by
    rw [bfromGame, saltedCascadeRealExp, prob_bfrom_salt_eq (sliceEquiv Salt K M) O _
      (fun a H' => c * ∑ k2, realRun a k2 H') fun a H' => by
        simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
          ← run_realOutLoop_eq, realRun]
        simp_rw [← Finset.mul_sum]
        exact congrArg (c * ·) (congrArg (c * ·) Finset.sum_comm)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by
      simpa only [one_mul] using sum_weight_mul_inv_sum c (O'.toPMF · |>.toReal) (fun _ => 1)
        (fun H' k2 => realRun a k2 H'))
  have hideal_eq : Pr[bfromGame O (saltedCascadeHybridExp L q) B] =
      (Fintype.card Salt : ℝ)⁻¹ *
        ∑ a, c * ∑ _k2 : K, ∑ H', (O'.toPMF H').toReal * idealRun a H' := by
    rw [bfromGame, saltedCascadeHybridExp, prob_bfrom_salt_eq (sliceEquiv Salt K M) O _ idealRun
      fun a H' => prob_hybrid_body_eq L H' a B q]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by simp [O', c, hK.ne'])
  have hunit := avg_mem_unit (K := K)
  have hpr (μ : Game) := (⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one μ true⟩ :
    0 ≤ (μ true).toReal ∧ (μ true).toReal ≤ 1)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal_eq, hideal_eq,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [show (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, c * ∑ k2 : K, ∑ H', _ =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k2 : K,
          ∑ H', (O'.toPMF H').toReal * (realRun a k2 H' - idealRun a H') from
      congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm))]
  simpa only [add_zero] using bfrom_slice_avg_le O' realRun blindRun hitRun idealRun
    (fun _ _ _ => hunit _ fun _ => hpr _)
    (fun _ _ => ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        (hunit _ fun _ => hpr _).1,
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (hunit _ fun _ => hpr _).2).trans_eq (Probability.PMF.sum_toReal _)⟩)
    (budget := (((q + 1) * T + q * L : ℕ) : ℝ)) (err := 0)
    (fun a k2 H' f => by
      dsimp only [realRun, blindRun, hitRun, c]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun k1 _ => abs_realOutLoop_plant_sub_blind_le L H' f a k1 k2 B q none)) (by positivity))
    (fun a H' f => by
      dsimp only [hitRun, c]
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k1 _ =>
        sum_hitOutLoop_le H' f a k1 hB q none) (by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK.ne']))
    (fun _ _ => by simp [idealRun])

end Cslib.Crypto.AIROM.SaltedCascade
