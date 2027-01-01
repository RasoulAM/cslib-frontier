/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.ChainPlant
import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Hops
import Mathlib.Tactic.Positivity

/-!
# Round-1, Round-2, and Below-Cut Forgery Bounds for Salted WOTS

Applies `evalBad`, `abs_run_diff_le_evalBad`, and `avg_patch_evalBad_le` from `Hops` to prove:

* `Cslib.Crypto.AIROM.SaltedWOTS.hop1_round1_le`: replacing `plantAll H0 a k` with blind `H0` in
  round 1 shifts any continuation probability by at most `T / |X|`.
* `Cslib.Crypto.AIROM.SaltedWOTS.hop2_round2_le`: replacing `plantAll H0 a k` with
  `plantCut H0 a k cut` in round 2 shifts acceptance probability by at most `T / |X|`.
* `Cslib.Crypto.AIROM.SaltedWOTS.eventA_hitBelowCut_le`: the below-cut forgery-hit event
  `hitBelowCut` occurs with probability at most `L * (w - 1) / |X|`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private theorem tablePk_patchTable_top {X : Type} {L w : ℕ} [Nonempty X]
    (k_hi : {u : Fin L × Fin w // u ∉ belowSet (L := L) (w := w) fun _ => w - 1} → X)
    (k_lo : {u : Fin L × Fin w // u ∈ belowSet (L := L) (w := w) fun _ => w - 1} → X) :
    tablePk (patchTable (belowSet fun _ => w - 1) k_hi k_lo) =
      fun i => if h0 : 0 < w then
        k_hi ⟨(i, ⟨w - 1, by omega⟩), by simp [belowSet]⟩
      else Classical.arbitrary X := funext fun i => by
  by_cases h0 : 0 < w
  · simp only [tablePk, dite_eq_left h0, patchTable,
      dite_eq_right (show (i, ⟨w - 1, by omega⟩) ∉ belowSet (L := L) (w := w)
        (fun _ => w - 1) by simp [belowSet])]
  · simp [tablePk, h0]

/-- Round-1 hop: replacing `plantAll H0 a k` with blind `H0` during round 1 shifts any
continuation probability by at most `T / |X|`. -/
public theorem hop1_round1_le {Salt X Msg State : Type} {L w T : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T)
    (cont : (Fin L × Fin w → X) → (Fin L → X) → WotsQuery Msg X State L → ProbComp Bool) :
    ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
      (Pr[ProbOracleComp.run (B ⟨a, tablePk k, none⟩) (fun q => pure (plantAll H₀ a k q)) >>=
          cont k (tablePk k)] -
        Pr[ProbOracleComp.run (B ⟨a, tablePk k, none⟩) (fun q => pure (H₀ q)) >>=
          cont k (tablePk k)]) ≤
      (T : ℝ) / (Fintype.card X : ℝ) := by
  let S : Finset (Fin L × Fin w) := belowSet fun _ => w - 1
  rw [sum_uniform_split S]
  refine (Finset.sum_le_sum fun k_hi _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ X), one_mul])
  simp_rw [show ∀ k_lo, tablePk (patchTable S k_hi k_lo) =
    fun i => if h0 : 0 < w then k_hi ⟨(i, ⟨w - 1, by omega⟩), by simp [S, belowSet]⟩
      else Classical.arbitrary X from tablePk_patchTable_top k_hi]
  set pk : Fin L → X := fun i =>
    if h0 : 0 < w then k_hi ⟨(i, ⟨w - 1, by omega⟩), by simp [S, belowSet]⟩
    else Classical.arbitrary X
  refine (Finset.sum_le_sum fun k_lo _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
    (avg_patch_evalBad_le H₀ a S k_hi (hB ⟨a, pk, none⟩))
  exact (le_abs_self _).trans <| abs_run_diff_le_evalBad
    (plantAll H₀ a (patchTable S k_hi k_lo)) H₀ (hitOn a S (patchTable S k_hi k_lo))
    (fun ⟨a', i', r', x'⟩ hfalse => by
      simp only [hitOn, S, belowSet, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_false_iff_not] at hfalse
      have hnot : ¬ (a' = a ∧ r'.val + 1 < w ∧ x' = patchTable S k_hi k_lo (i', r')) :=
        fun ⟨h1, h2, h3⟩ => hfalse ⟨h1, by omega, h3⟩
      simp [plantAll, hnot])
    (B ⟨a, pk, none⟩) (cont (patchTable S k_hi k_lo) pk)

/-- Below-cut forgery hit event: on forgery `(m, sig)`, some coordinate `i` with
`d* = enc m i < cut i` hits `k (i, s)` along the `H0` chain at some step `d* <= s < cut i`. -/
@[expose] public def hitBelowCut {Salt X Msg : Type} {L w : ℕ} [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (k : Fin L × Fin w → X) (cut : Fin L → ℕ) (m : Msg) (sig : Fin L → X) : Bool :=
  decide (∃ (i : Fin L) (s : Fin w),
    (enc m i).val ≤ s.val ∧ s.val < cut i ∧
    wotsChain H₀ a i (enc m i).val (s.val - (enc m i).val) (sig i) = k (i, s))

private theorem plantCut_eq_of_agree_above {Salt X : Type} {L w : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (H₀ : WotsDom Salt X L w → X) (a : Salt) (cut : Fin L → ℕ)
    (k_hi : {u : Fin L × Fin w // u ∉ belowSet cut} → X)
    (k_lo₁ k_lo₂ : {u : Fin L × Fin w // u ∈ belowSet cut} → X) :
    plantCut H₀ a (patchTable (belowSet cut) k_hi k_lo₁) cut =
      plantCut H₀ a (patchTable (belowSet cut) k_hi k_lo₂) cut := by
  funext ⟨a', i', r', x'⟩
  simp only [plantCut, patchTable]
  by_cases hge : cut i' ≤ r'.val
  · by_cases hr : r'.val + 1 < w
    · have h1 : (i', r') ∉ belowSet cut := by
        simp only [belowSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have h2 : (i', ⟨r'.val + 1, hr⟩) ∉ belowSet cut := by
        simp only [belowSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp [hge, hr, h1, h2]
    · simp [hr]
  · simp [hge]

/-- Round-2 hop: after round 1 runs against blind `H0`, replacing `plantAll H0 a k` with
`plantCut H0 a k cut` during round 2 shifts acceptance probability by at most `T / |X|`. -/
public theorem hop2_round2_le {Salt X Msg State : Type} {L w T : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (hB : ∀ c, (B c).IsQueryBounded T)
    (win : (Fin L × Fin w → X) → (Fin L → X) → Option Msg → WotsQuery Msg X State L → Bool) :
    let runR2 (useAll : Bool) (k : Fin L × Fin w → X) (pk : Fin L → X)
        (resp : WotsQuery Msg X State L) : ProbComp Bool :=
      match resp with
      | .forge _ _ => pure (win k pk none resp)
      | .sign m₀ st' =>
        let sig₀ : Fin L → X := fun i => k (i, enc m₀ i)
        let O2 := if useAll then plantAll H₀ a k else plantCut H₀ a k (fun i => (enc m₀ i).val)
        ProbOracleComp.run (B ⟨a, pk, some (st', sig₀)⟩) (fun q => pure (O2 q)) >>=
          fun resp₂ => pure (win k pk (some m₀) resp₂)
    ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
      (Pr[ProbOracleComp.run (B ⟨a, tablePk k, none⟩) (fun q => pure (H₀ q)) >>=
          runR2 true k (tablePk k)] -
        Pr[ProbOracleComp.run (B ⟨a, tablePk k, none⟩) (fun q => pure (H₀ q)) >>=
          runR2 false k (tablePk k)]) ≤
      (T : ℝ) / (Fintype.card X : ℝ) := by
  intro runR2
  let S0 : Finset (Fin L × Fin w) := belowSet fun _ => w - 1
  rw [sum_uniform_split S0]
  refine (Finset.sum_le_sum fun k_hi0 _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ X), one_mul])
  simp_rw [show ∀ kl, tablePk (patchTable S0 k_hi0 kl) =
    fun i => if h0 : 0 < w then k_hi0 ⟨(i, ⟨w - 1, by omega⟩), by simp [S0, belowSet]⟩
      else Classical.arbitrary X from tablePk_patchTable_top k_hi0]
  set pk : Fin L → X := fun i =>
    if h0 : 0 < w then k_hi0 ⟨(i, ⟨w - 1, by omega⟩), by simp [S0, belowSet]⟩
    else Classical.arbitrary X
  refine avg_prob_bind_le H₀ (B ⟨a, pk, none⟩)
    (fun kl => runR2 true (patchTable S0 k_hi0 kl) pk)
    (fun kl => runR2 false (patchTable S0 k_hi0 kl) pk) fun resp => ?_
  cases resp with
  | forge _ _ =>
    simp only [runR2, sub_self, mul_zero, Finset.sum_const_zero]
    positivity
  | sign m₀ st' =>
    let cut : Fin L → ℕ := fun i => (enc m₀ i).val
    let S : Finset (Fin L × Fin w) := belowSet cut
    have hsub : S ⊆ S0 := fun ⟨i, r⟩ hr => by
      simp only [S, S0, belowSet, Finset.mem_filter, Finset.mem_univ, true_and, cut] at hr ⊢
      have hlt := (enc m₀ i).isLt
      exact lt_of_lt_of_le hr (by omega)
    refine avg_split_subset hsub k_hi0 (fun k _ =>
      Pr[runR2 true k pk (.sign m₀ st')] - Pr[runR2 false k pk (.sign m₀ st')]) fun k_hi => ?_
    let sig₀ : Fin L → X := fun i => k_hi ⟨(i, enc m₀ i), by simp [S, belowSet, cut]⟩
    let O2 := plantCut H₀ a (patchTable S k_hi (fun _ => Classical.arbitrary X)) cut
    refine (Finset.sum_le_sum fun k_lo _ => mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans
      (avg_patch_evalBad_le O2 a S k_hi (hB ⟨a, pk, some (st', sig₀)⟩))
    have hO2 : plantCut H₀ a (patchTable S k_hi k_lo) cut = O2 :=
      plantCut_eq_of_agree_above H₀ a cut k_hi k_lo (fun _ => Classical.arbitrary X)
    have hsig : (fun i => patchTable S k_hi k_lo (i, enc m₀ i)) = sig₀ := funext fun i => by
      simp [sig₀, patchTable, show (i, enc m₀ i) ∉ S by simp [S, belowSet, cut]]
    dsimp only [runR2]
    simp only [↓reduceIte, Bool.false_eq_true, hsig]
    rw [show (fun i => (enc m₀ i).val) = cut from rfl, hO2]
    exact (le_abs_self _).trans <| abs_run_diff_le_evalBad
      (plantAll H₀ a (patchTable S k_hi k_lo)) O2 (hitOn a S (patchTable S k_hi k_lo))
      (fun ⟨a', i', r', x'⟩ hfalse => by
        rw [← hO2]
        simp only [hitOn, S, belowSet, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_false_iff_not] at hfalse
        by_cases hge : cut i' ≤ r'.val
        · simp [plantAll, plantCut, hge]
        · have hnot : ¬ (a' = a ∧ r'.val + 1 < w ∧ x' = patchTable S k_hi k_lo (i', r')) :=
            fun ⟨h1, h2, h3⟩ => hfalse ⟨h1, by omega, h3⟩
          simp [plantAll, plantCut, hge, hnot])
      (B ⟨a, pk, some (st', sig₀)⟩)
      (fun resp₂ => pure (win (patchTable S k_hi k_lo) pk (some m₀) resp₂))

private theorem avg_hitBelowCut_le {Salt X Msg : Type} {L w : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (cut : Fin L → ℕ) (hcut : ∀ i : Fin L, cut i ≤ w - 1)
    (k_hi : {u : Fin L × Fin w // u ∉ belowSet cut} → X) (m : Msg) (sig : Fin L → X) :
    ∑ k_lo : {u : Fin L × Fin w // u ∈ belowSet cut} → X,
      (uniformOracle {u : Fin L × Fin w // u ∈ belowSet cut} X k_lo).toReal *
        (if hitBelowCut enc H₀ a (patchTable (belowSet cut) k_hi k_lo) cut m sig
          then (1 : ℝ) else 0) ≤
      ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  let S := belowSet (w := w) cut
  let target : {u : Fin L × Fin w // u ∈ S} → X := fun ⟨(i, s), _⟩ =>
    wotsChain H₀ a i (enc m i).val (s.val - (enc m i).val) (sig i)
  have hle_sum (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
      (if hitBelowCut enc H₀ a (patchTable S k_hi k_lo) cut m sig then (1 : ℝ) else 0) ≤
        ∑ u : {u : Fin L × Fin w // u ∈ S}, if k_lo u = target u then (1 : ℝ) else 0 := by
    by_cases h : hitBelowCut enc H₀ a (patchTable S k_hi k_lo) cut m sig = true
    · rw [ite_eq_left h]
      obtain ⟨i, s, _, hs, heq⟩ := of_decide_eq_true h
      have hmem : (i, s) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      have hval : patchTable S k_hi k_lo (i, s) = k_lo ⟨(i, s), hmem⟩ := by simp [patchTable, hmem]
      rw [hval] at heq
      exact (ite_eq_left heq.symm).symm.trans_le
        (Finset.single_le_sum (f := fun u => if k_lo u = target u then (1 : ℝ) else 0)
          (fun _ _ => by positivity) (Finset.mem_univ (⟨(i, s), hmem⟩ :
            {u : Fin L × Fin w // u ∈ S})))
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun _ _ => by positivity
  have hcard : S.card ≤ L * (w - 1) := by
    let top : Finset (Fin L × Fin w) := Finset.univ.filter fun (_, r) => r.val < w - 1
    have hsub : S ⊆ top := fun ⟨i, _⟩ hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hr).2 (hcut i)⟩
    have hfin : Fintype.card {r : Fin w // r.val < w - 1} ≤ Fintype.card (Fin (w - 1)) :=
      Fintype.card_le_of_injective (fun ⟨⟨r, _⟩, h⟩ => (⟨r, h⟩ : Fin (w - 1)))
        (fun _ _ h => Subtype.ext (Fin.ext (Fin.mk.inj h)))
    calc S.card ≤ top.card := Finset.card_le_card hsub
      _ = Fintype.card (Fin L × {r : Fin w // r.val < w - 1}) := by
          rw [← Fintype.card_subtype]
          exact Fintype.card_congr
            { toFun := fun ⟨(i, r), h⟩ => (i, ⟨r, h⟩)
              invFun := fun (i, ⟨r, h⟩) => ⟨(i, r), h⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      _ ≤ L * (w - 1) := by
          rw [Fintype.card_prod, Fintype.card_fin]
          exact Nat.mul_le_mul_left L (hfin.trans_eq (Fintype.card_fin _))
  calc _ ≤ ∑ k_lo, (uniformOracle _ X k_lo).toReal *
            ∑ u : {u : Fin L × Fin w // u ∈ S}, if k_lo u = target u then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun k_lo _ =>
            mul_le_mul_of_nonneg_left (hle_sum k_lo) ENNReal.toReal_nonneg
    _ = ∑ u : {u : Fin L × Fin w // u ∈ S},
          ∑ k_lo, (uniformOracle _ X k_lo).toReal * (if k_lo u = target u then 1 else 0) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = (S.card : ℝ) / (Fintype.card X : ℝ) := by
          simp_rw [avg_uniform_coord_eq]
          simp [div_eq_mul_inv]
    _ ≤ ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by gcongr

private theorem avg_hitBelowCut_sign_le {Salt X Msg State : Type} {L w : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (enc : Msg → Fin L → Fin w) (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L))
    (k_hi0 : {u : Fin L × Fin w // u ∉ belowSet fun _ => w - 1} → X)
    (pk : Fin L → X) (m₀ : Msg) (st' : State) :
    let S0 : Finset (Fin L × Fin w) := belowSet fun _ => w - 1
    let cut : Fin L → ℕ := fun i => (enc m₀ i).val
    ∑ k_lo0 : {u : Fin L × Fin w // u ∈ S0} → X,
      (uniformOracle {u : Fin L × Fin w // u ∈ S0} X k_lo0).toReal *
        (Pr[ProbOracleComp.run (B ⟨a, pk, some (st', fun i => patchTable S0 k_hi0 k_lo0
              (i, enc m₀ i))⟩)
            (fun q => pure (plantCut H₀ a (patchTable S0 k_hi0 k_lo0) cut q)) >>=
            fun resp₂ => pure (match resp₂ with
              | .sign _ _ => false
              | .forge m sig => hitBelowCut enc H₀ a (patchTable S0 k_hi0 k_lo0) cut m sig)] -
          Pr[(pure false : ProbComp Bool)]) ≤
      ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  intro S0 cut
  let S : Finset (Fin L × Fin w) := belowSet cut
  have hcut : ∀ i, cut i ≤ w - 1 := fun i => by
    have hlt := (enc m₀ i).isLt
    dsimp only [cut]
    omega
  have hsub : S ⊆ S0 := fun ⟨i, _⟩ hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_lt_of_le (Finset.mem_filter.mp hr).2 (hcut i)⟩
  refine avg_split_subset hsub k_hi0 (fun k _ =>
    Pr[ProbOracleComp.run (B ⟨a, pk, some (st', fun i => k (i, enc m₀ i))⟩)
        (fun q => pure (plantCut H₀ a k cut q)) >>=
        fun resp₂ => pure (match resp₂ with
          | .sign _ _ => false
          | .forge m sig => hitBelowCut enc H₀ a k cut m sig)] -
      Pr[(pure false : ProbComp Bool)]) fun k_hi => ?_
  let sig₀ : Fin L → X := fun i => k_hi ⟨(i, enc m₀ i), by simp [S, belowSet, cut]⟩
  let O2 := plantCut H₀ a (patchTable S k_hi (fun _ => Classical.arbitrary X)) cut
  have hrew (k_lo : {u : Fin L × Fin w // u ∈ S} → X) :
      Pr[ProbOracleComp.run (B ⟨a, pk, some (st', fun i => patchTable S k_hi k_lo (i, enc m₀ i))⟩)
          (fun q => pure (plantCut H₀ a (patchTable S k_hi k_lo) cut q)) >>=
          fun resp₂ => pure (match resp₂ with
            | .sign _ _ => false
            | .forge m sig => hitBelowCut enc H₀ a (patchTable S k_hi k_lo) cut m sig)] -
        Pr[(pure false : ProbComp Bool)] =
      Pr[ProbOracleComp.run (B ⟨a, pk, some (st', sig₀)⟩) (fun q => pure (O2 q)) >>=
          fun resp₂ => pure (match resp₂ with
            | .sign _ _ => false
            | .forge m sig => hitBelowCut enc H₀ a (patchTable S k_hi k_lo) cut m sig)] -
        Pr[ProbOracleComp.run (B ⟨a, pk, some (st', sig₀)⟩) (fun q => pure (O2 q)) >>=
          fun _ => pure false] := by
    have hO2 : plantCut H₀ a (patchTable S k_hi k_lo) cut = O2 :=
      plantCut_eq_of_agree_above H₀ a cut k_hi k_lo (fun _ => Classical.arbitrary X)
    have hsig : (fun i => patchTable S k_hi k_lo (i, enc m₀ i)) = sig₀ := funext fun i => by
      simp [sig₀, patchTable, show (i, enc m₀ i) ∉ S by simp [S, belowSet, cut]]
    rw [hsig, hO2]
    simp [ProbComp.eval_pure]
  simp_rw [hrew]
  refine avg_prob_bind_le O2 (B ⟨a, pk, some (st', sig₀)⟩) _ _ fun r2 => ?_
  cases r2 with
  | sign _ _ =>
    simp only [sub_self, mul_zero, Finset.sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | forge m sig =>
    refine (Finset.sum_congr rfl fun k_lo _ => ?_).trans_le
      (avg_hitBelowCut_le enc H₀ a cut hcut k_hi m sig)
    dsimp only [S]
    by_cases h : hitBelowCut enc H₀ a (patchTable (belowSet cut) k_hi k_lo) cut m sig = true
    · simp [h, ProbComp.eval_pure, PMF.pure_apply]
    · simp [h, ProbComp.eval_pure, PMF.pure_apply]

/-- **Event A Bound.** In the hybrid execution (round 1 against blind `H0`, round 2 against
`plantCut`), `hitBelowCut` occurs with probability at most `L * (w - 1) / |X|`. -/
public theorem eventA_hitBelowCut_le {Salt X Msg State : Type} {L w : ℕ}
    [Fintype X] [Nonempty X] [DecidableEq Salt] [DecidableEq X]
    (requireSign : Bool) (enc : Msg → Fin L → Fin w)
    (H₀ : WotsDom Salt X L w → X) (a : Salt)
    (B : WotsChallenge Salt X State L →
      ProbOracleComp (fun _ : WotsDom Salt X L w => X) (WotsQuery Msg X State L)) :
    let hitR2 (k : Fin L × Fin w → X) (pk : Fin L → X)
        (resp : WotsQuery Msg X State L) : ProbComp Bool :=
      match resp with
      | .forge m sig =>
        pure (if requireSign then false else hitBelowCut enc H₀ a k (fun _ => w - 1) m sig)
      | .sign m₀ st' =>
        let sig₀ : Fin L → X := fun i => k (i, enc m₀ i)
        let cut : Fin L → ℕ := fun i => (enc m₀ i).val
        ProbOracleComp.run (B ⟨a, pk, some (st', sig₀)⟩) (fun q => pure (plantCut H₀ a k cut q)) >>=
          fun resp₂ => pure (match resp₂ with
            | .sign _ _ => false
            | .forge m sig => hitBelowCut enc H₀ a k cut m sig)
    ∑ k : Fin L × Fin w → X, (uniformOracle (Fin L × Fin w) X k).toReal *
      Pr[ProbOracleComp.run (B ⟨a, tablePk k, none⟩) (fun q => pure (H₀ q)) >>=
          hitR2 k (tablePk k)] ≤
      ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  intro hitR2
  let S0 : Finset (Fin L × Fin w) := belowSet fun _ => w - 1
  rw [sum_uniform_split S0]
  refine (Finset.sum_le_sum fun k_hi0 _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle _ X), one_mul])
  simp_rw [show ∀ kl, tablePk (patchTable S0 k_hi0 kl) =
    fun i => if h0 : 0 < w then k_hi0 ⟨(i, ⟨w - 1, by omega⟩), by simp [S0, belowSet]⟩
      else Classical.arbitrary X from tablePk_patchTable_top k_hi0]
  set pk : Fin L → X := fun i =>
    if h0 : 0 < w then k_hi0 ⟨(i, ⟨w - 1, by omega⟩), by simp [S0, belowSet]⟩
    else Classical.arbitrary X
  have h1 := avg_prob_bind_le H₀ (B ⟨a, pk, none⟩)
    (fun kl => hitR2 (patchTable S0 k_hi0 kl) pk) (fun _ _ => pure false)
    (B := ((L * (w - 1) : ℕ) : ℝ) / (Fintype.card X : ℝ)) fun resp => ?_
  · simpa [ProbComp.probability_bind, ProbComp.eval_pure] using h1
  · cases resp with
    | forge m sig =>
      cases requireSign
      · simp only [hitR2, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply]
        refine (Finset.sum_congr rfl fun k_lo0 _ => ?_).trans_le
          (avg_hitBelowCut_le enc H₀ a (fun _ => w - 1) (fun _ => le_rfl) k_hi0 m sig)
        dsimp only [S0]
        by_cases h : hitBelowCut enc H₀ a (patchTable (belowSet fun _ => w - 1) k_hi0 k_lo0)
            (fun _ => w - 1) m sig = true
        · simp [h]
        · simp [h]
      · simp only [hitR2, ↓reduceIte, sub_self, mul_zero, Finset.sum_const_zero]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    | sign m₀ st' => exact avg_hitBelowCut_sign_le enc H₀ a B k_hi0 pk m₀ st'

end Cslib.Crypto.AIROM.SaltedWOTS
