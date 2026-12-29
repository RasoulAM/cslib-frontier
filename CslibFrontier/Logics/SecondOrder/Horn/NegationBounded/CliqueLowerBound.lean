/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.Spec
import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.ApproxLFP
import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.BlockElim
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negation-bounded SO∃-Horn lower bound for k-Clique

This module proves the headline theorem of [Anderson2026, Section 3.2, Theorem 1]: no uniform pair
`(Φ_step, Φ_final)` of quantifier-free, `E`-positive existential second-order Horn sentences over
`GraphStageLang` (`≤`, `BIT`, `0`, `1`, `max`, `succ`, `adj`, `size`, `stageIdx`, `prevBit`)
decides `k`-Clique on all canonical ordered graphs `Fin v` (`2 ≤ v`) within any stratified
global-negation budget

$$b(v) \le 2\lfloor\log_2 v\rfloor - 14\lfloor\log_2\lfloor\log_2 v\rfloor\rfloor.$$

The universal constant `C = 14` is independent of the relation-variable count, arities, clause
count, body lengths, and clause variable widths of `Φ_step` and `Φ_final`.

## Proof outline

1. Given candidate sentences `Φ_step` and `Φ_final`, choose opaque power-of-2 scales `u = 2 ^ w`,
   `T = 2 ^ u`, `s = 2 ^ (7 * u)`, and a Bertrand prime `P` (`2 ^ T < P ≤ 2 ^ (T + 1)`), setting
   `v = 3 * s * P ^ 2` so that `Nat.log 2 (Nat.log 2 v) = u + 1` and `b v ≤ 4 * T`
   (`2 ^ b v ≤ P ^ 4`).
2. Apply `stage_elimination` (built on `Cslib.TwoAffineSelectors`, adapting
   [Thompson2026, Section 2.2, Lemma 6] as in [Anderson2026, Section 3.2, Theorem 1]) to collapse
   all `b v` global negation stages onto a surviving `s`-vertex block `U` with fixed background
   graph `H` and one monotone `SO∃-Horn` stage separating `K_h`-free graphs on `U` from a
   `1 / (b v + 1)` fraction of `h`-cliques inside `U`.
3. Discharge the false-positive and truncation false-negative error totals of
   `single_stage_contradiction` via exact power-of-2 exponent arithmetic at super-constant
   sunflower parameters `ℓ = 2 ^ (u - w + k₀)`, `p = 2 ^ (u + k₀ + 3)`, `h = 2 * ℓ ^ 2 + 3`.

## Main results

* `Cslib.Logic.ESO.Horn.NegationBounded.boundedTargetStmt_of_eventually_le_negBudget`:
  unconditional uniform impossibility of `k`-Clique for every negation budget eventually bounded
  by `negBudget v`.
* `Cslib.Logic.ESO.Horn.NegationBounded.boundedTargetStmt_of_le_negBudget`: unconditional uniform
  impossibility of `k`-Clique for every negation budget `b v ≤ negBudget v`.
* `Cslib.Logic.ESO.Horn.NegationBounded.boundedTargetStmt_negBudget`: headline impossibility at the
  exact budget `negBudget v = 2 * Nat.log 2 v - 14 * Nat.log 2 (Nat.log 2 v)`.

## References

* [E. C. Thompson, *Negation Bounds for CLIQUE via Edge Packing*][Thompson2026],
  Section 2.2, Lemma 6
* [C. K. Anderson, *Mechanized Negation-Limited and Symmetry-Breaking SO-Horn Lower Bounds for
  k-Clique in Lean 4*][Anderson2026], Section 3.2, Theorem 1
-/

public section

namespace Cslib.Logic.ESO.Horn.NegationBounded

open Cslib.Logic Cslib.ForMathlib.SimpleGraph Cslib.TwoAffineSelectors

private theorem linear_plus_four_le_two_pow : ∀ u : ℕ, 6 ≤ u → 7 * u + 4 ≤ 2 ^ u
  | 6, _ => by decide
  | u + 1, hu => by
    by_cases h6 : 6 ≤ u
    · have ih := linear_plus_four_le_two_pow u h6
      rw [pow_succ']
      omega
    · have hu5 : u = 5 := by omega
      subst hu5
      decide

private theorem ground_step_counts_le {v T M R_ar NV CL : ℕ}
    (Φ : ESO.Horn.Sentence GraphStageLang) [Fintype Φ.Var]
    (hv1 : 1 ≤ v) (hv_le : v ≤ 2 ^ (3 * T))
    (hm : Fintype.card Φ.Var ≤ M) (hr : maxArity Φ ≤ R_ar)
    (hnv : maxWidth Φ + 3 ≤ NV) (hcl : Φ.clauses.length ≤ CL) :
    Φ.groundAtomCount v + 1 ≤ (M + 1) * v ^ R_ar ∧
    Φ.clauses.length * v ^ maxWidth Φ ≤ CL * v ^ NV ∧
    v ^ R_ar * v ^ NV ≤ 2 ^ (3 * (R_ar + NV) * T) := by
  refine ⟨?_, Nat.mul_le_mul hcl (Nat.pow_le_pow_right hv1 (by omega)), ?_⟩
  · exact (Nat.add_le_add_right (groundAtomCount_le Φ hv1) 1).trans <|
      (Nat.add_le_add (Nat.mul_le_mul hm (Nat.pow_le_pow_right hv1 hr))
        (Nat.one_le_pow R_ar v hv1)).trans_eq (by ring)
  · exact (pow_add v R_ar NV).symm.le.trans <|
      (Nat.pow_le_pow_left hv_le _).trans_eq (by rw [← pow_mul]; congr 1; ring)

private theorem sunflowerBound_sq_le_pow2 {w u k₀ ℓ p : ℕ}
    (hu_eq : u = 2 ^ w) (hℓ_eq : ℓ = 2 ^ (u - w + k₀)) (hp_eq : p = 2 ^ (u + k₀ + 3))
    (hw_ge : k₀ + 2 ≤ w) :
    Cslib.sunflowerBound p ℓ ^ 2 ≤ 2 ^ ((4 * u + 2 * k₀ + 6) * ℓ) := by
  have hwu : w < u := hu_eq ▸ Nat.lt_two_pow_self
  have hp_le : (p - 1) ^ ℓ ≤ 2 ^ ((u + k₀ + 3) * ℓ) :=
    (Nat.pow_le_pow_left (Nat.sub_le p 1) ℓ).trans_eq (hp_eq ▸ (pow_mul 2 _ ℓ).symm)
  have hfac : ℓ.factorial ≤ 2 ^ (u * ℓ) :=
    (Nat.factorial_le_pow ℓ).trans <|
      (Nat.pow_le_pow_left (hℓ_eq ▸ Nat.pow_le_pow_right (by omega) (by omega)) ℓ).trans_eq
        (pow_mul 2 u ℓ).symm
  have hmf : Cslib.sunflowerBound p ℓ ≤ 2 ^ ((2 * u + k₀ + 3) * ℓ) :=
    (Nat.mul_le_mul hp_le hfac).trans_eq (by rw [← pow_add]; congr 1; ring)
  exact (Nat.pow_le_pow_left hmf 2).trans_eq (by rw [← pow_mul]; congr 1; ring)

private theorem two_mul_hclq_le_pow2 {w u k₀ ℓ h_clq : ℕ}
    (hu_eq : u = 2 ^ w) (hℓ_eq : ℓ = 2 ^ (u - w + k₀)) (hh_eq : h_clq = 2 * ℓ ^ 2 + 3) :
    2 * h_clq ≤ 2 ^ (2 * (u - w + k₀) + 3) := by
  have hwu : w < u := hu_eq ▸ Nat.lt_two_pow_self
  have hℓ_ge2 : 2 ≤ ℓ :=
    hℓ_eq ▸ le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  have h6 : 6 ≤ 4 * ℓ ^ 2 := by nlinarith
  have h8 : 2 * h_clq ≤ 2 ^ 3 * ℓ ^ 2 := by omega
  exact h8.trans_eq (by rw [hℓ_eq, ← pow_mul, ← pow_add]; congr 1; ring)

private theorem stage_contradiction_pow2 {v B w u T k₀ ℓ p h_clq M R_ar NV CL Q : ℕ}
    [Fact (2 ≤ v)] (Φ : ESO.Horn.Sentence GraphStageLang) [Fintype Φ.Var] (hΦ : EPosSentence Φ)
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (st : ℕ)
    (prevBits : Fin v → Bool)
    (hu_eq : u = 2 ^ w) (hT_eq : T = 2 ^ u)
    (hℓ_eq : ℓ = 2 ^ (u - w + k₀)) (hp_eq : p = 2 ^ (u + k₀ + 3))
    (hh_eq : h_clq = 2 * ℓ ^ 2 + 3) (hU_eq : U.card = 2 ^ (7 * u))
    (hw_ge : k₀ + 2 ≤ w) (hu_ge : 4 * k₀ + 12 ≤ u) (hNV_le : NV ≤ u - w + k₀)
    (hv_le : v ≤ 2 ^ (3 * T)) (hB_le : B ≤ 4 * T) (h2h_le : 2 * h_clq ≤ U.card)
    (hA_fp : 3 * (R_ar + NV) ≤ 2 ^ k₀) (hA_fn : 16 * (3 * (R_ar + NV)) ≤ 3 * 2 ^ k₀)
    (hC_fp : 2 * (M + 1) * CL * (2 ^ NV + (Q + 2)) ≤ 2 ^ (2 ^ k₀ * T))
    (hC_fn : 16 * ((M + 1) * CL * Q + (u + 4)) ≤ 2 ^ k₀ * T)
    (hm : Fintype.card Φ.Var ≤ M) (hr : maxArity Φ ≤ R_ar) (hnv : maxWidth Φ + 3 ≤ NV)
    (hcl : Φ.clauses.length ≤ CL) (hq : maxBodyLen Φ ≤ Q)
    (hrej : ∀ N : SimpleGraph (Fin v), N.support ⊆ (U : Set (Fin v)) → N.CliqueFree h_clq →
      ¬ DerivesGoal Φ (N ⊔ H) k st prevBits)
    (hacc : Nat.choose U.card h_clq ≤ (B + 1) *
      (@Finset.filter (Finset (Fin v))
        (fun S => DerivesGoal Φ (cliqueOn S ⊔ H) k st prevBits)
        (fun _ => Classical.propDecidable _) (U.powersetCard h_clq)).card) :
    False := by
  have hv1 : 1 ≤ v := by have := Fact.out (p := 2 ≤ v); omega
  have hwu : w < u := hu_eq ▸ Nat.lt_two_pow_self
  have hℓu_eq : ℓ * u = 2 ^ k₀ * T := by
    rw [hℓ_eq, hu_eq, hT_eq, ← pow_add, ← pow_add]
    congr 1
    omega
  obtain ⟨hna, hclv, hvv⟩ := ground_step_counts_le Φ hv1 hv_le hm hr hnv hcl
  have hmf2 := sunflowerBound_sq_le_pow2 hu_eq hℓ_eq hp_eq hw_ge
  have hfp : 2 * ((Φ.groundAtomCount v + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
      pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p) < 2 ^ p := by
    have hvv' : v ^ R_ar * v ^ NV ≤ 2 ^ (2 ^ k₀ * T) :=
      hvv.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right T hA_fp))
    have hmf2' : Cslib.sunflowerBound p ℓ ^ 2 ≤ 2 ^ (5 * (2 ^ k₀ * T)) :=
      hmf2.trans (Nat.pow_le_pow_right (by omega) (by rw [← hℓu_eq]; nlinarith))
    have hpw : pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p ≤
        (2 ^ NV + (Q + 2)) * 2 ^ (5 * (2 ^ k₀ * T)) := by
      unfold pairFPWeight
      exact (Nat.add_le_add
        ((Nat.pow_le_pow_right (by omega) hnv).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow (5 * (2 ^ k₀ * T)) 2 (by omega))))
        (Nat.mul_le_mul (Nat.add_le_add_right hq 2) hmf2')).trans_eq (by ring)
    have hp_eq2 : p = 8 * (2 ^ k₀ * T) := by
      rw [hp_eq, hT_eq, ← pow_add, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]
      congr 1
      ring
    have hpos_T : 0 < 2 ^ k₀ * T :=
      hT_eq ▸ Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
    calc 2 * ((Φ.groundAtomCount v + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
            pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p)
        ≤ (2 * (M + 1) * CL * (2 ^ NV + (Q + 2))) * (v ^ R_ar * v ^ NV) *
            2 ^ (5 * (2 ^ k₀ * T)) :=
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul hna hclv) hpw)).trans_eq (by ring)
      _ ≤ 2 ^ (2 ^ k₀ * T) * 2 ^ (2 ^ k₀ * T) * 2 ^ (5 * (2 ^ k₀ * T)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hC_fp hvv')
      _ = 2 ^ (7 * (2 ^ k₀ * T)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ < 2 ^ (8 * (2 ^ k₀ * T)) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = 2 ^ p := by rw [hp_eq2]
  have hfn : (B + 1) * ((Φ.groundAtomCount v + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
      (maxBodyLen Φ * Cslib.sunflowerBound p ℓ ^ 2) * (2 * h_clq) ^ (ℓ + 1)) <
      U.card ^ (ℓ + 1) := by
    rw [hU_eq]
    have hTpos : 1 ≤ T := hT_eq ▸ Nat.one_le_pow _ 2 (by omega)
    have hB1 : B + 1 ≤ 2 ^ (u + 3) :=
      (show B + 1 ≤ 2 ^ 3 * T by omega).trans_eq
        (by rw [hT_eq, ← pow_add]; congr 1; ring)
    have h2h_pow : (2 * h_clq) ^ (ℓ + 1) ≤ 2 ^ (2 * u * (ℓ + 1)) :=
      (Nat.pow_le_pow_left ((two_mul_hclq_le_pow2 hu_eq hℓ_eq hh_eq).trans
        (Nat.pow_le_pow_right (by omega) (by omega))) _).trans_eq (pow_mul 2 _ _).symm
    have hexp_lt :
        (u + 3) + (M + 1) * CL * Q + 3 * (R_ar + NV) * T +
          (4 * u + 2 * k₀ + 6) * ℓ + 2 * u * (ℓ + 1) <
        7 * u * (ℓ + 1) := by
      have h1 : 16 * (3 * (R_ar + NV) * T) ≤ 3 * (2 ^ k₀ * T) := by
        linarith [Nat.mul_le_mul_right T hA_fn]
      have h3 : 4 * ((u + 3) + (M + 1) * CL * Q + 3 * (R_ar + NV) * T) ≤ ℓ * u := by
        rw [hℓu_eq]
        omega
      have h4 : 4 * ((2 * k₀ + 6) * ℓ) ≤ 3 * (ℓ * u) := by
        linarith [Nat.mul_le_mul_right ℓ (show 4 * (2 * k₀ + 6) ≤ 3 * u by omega)]
      have hL : (4 * u + 2 * k₀ + 6) * ℓ + 2 * u * (ℓ + 1) =
          6 * (ℓ * u) + (2 * k₀ + 6) * ℓ + 2 * u := by ring
      have hR : 7 * u * (ℓ + 1) = 7 * (ℓ * u) + 7 * u := by ring
      omega
    calc (B + 1) * ((Φ.groundAtomCount v + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
            (maxBodyLen Φ * Cslib.sunflowerBound p ℓ ^ 2) * (2 * h_clq) ^ (ℓ + 1))
        ≤ 2 ^ (u + 3) * ((M + 1) * CL * Q) * (v ^ R_ar * v ^ NV) *
            2 ^ ((4 * u + 2 * k₀ + 6) * ℓ) * 2 ^ (2 * u * (ℓ + 1)) := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hB1 (Nat.mul_le_mul
            (Nat.mul_le_mul hna hclv) (Nat.mul_le_mul hq hmf2))) h2h_pow
          linarith
      _ ≤ 2 ^ (u + 3) * 2 ^ ((M + 1) * CL * Q) * 2 ^ (3 * (R_ar + NV) * T) *
            2 ^ ((4 * u + 2 * k₀ + 6) * ℓ) * 2 ^ (2 * u * (ℓ + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_of_lt Nat.lt_two_pow_self)) hvv))
      _ = 2 ^ ((u + 3) + (M + 1) * CL * Q + 3 * (R_ar + NV) * T +
            (4 * u + 2 * k₀ + 6) * ℓ + 2 * u * (ℓ + 1)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ < (2 ^ (7 * u)) ^ (ℓ + 1) :=
          (Nat.pow_lt_pow_right (by omega) hexp_lt).trans_eq (pow_mul 2 (7 * u) (ℓ + 1))
  exact single_stage_contradiction (ℓ := ℓ) (p := p) Φ hΦ U H k st prevBits
    (hp_eq ▸ le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
    (by omega) (hnv.trans (hNV_le.trans (hℓ_eq ▸ le_of_lt Nat.lt_two_pow_self)))
    h2h_le hrej hacc hfp hfn

private theorem bertrand_volume_bounds {u T s P : ℕ}
    (hs_eq : s = 2 ^ (7 * u)) (hP_gt : 2 ^ T < P) (hP_le2 : P ≤ 2 * 2 ^ T) :
    2 ^ (2 * T + 7 * u + 1) ≤ 3 * s * P ^ 2 ∧ 3 * s * P ^ 2 < 2 ^ (2 * T + 7 * u + 4) := by
  have hpos : 0 < s * 2 ^ (2 * T + 2) :=
    Nat.mul_pos (hs_eq ▸ pow_pos (by omega) _) (pow_pos (by omega) _)
  refine ⟨(by rw [hs_eq, show 2 * T + 7 * u + 1 = 1 + 7 * u + 2 * T by ring, pow_add, pow_add,
      pow_one] : 2 ^ (2 * T + 7 * u + 1) = 2 * s * 2 ^ (2 * T)).le.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right s (by omega))
        ((by rw [show 2 * T = T * 2 by ring, pow_mul] : 2 ^ (2 * T) = (2 ^ T) ^ 2) ▸
          Nat.pow_le_pow_left (le_of_lt hP_gt) 2)),
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (pow_succ' 2 T ▸ hP_le2) 2).trans_eq
      (by rw [← pow_mul, show (T + 1) * 2 = 2 * T + 2 by ring]))).trans_lt <|
      (by linarith : 3 * s * 2 ^ (2 * T + 2) < 4 * s * 2 ^ (2 * T + 2)).trans_eq <| by
        rw [hs_eq, show 4 * 2 ^ (7 * u) = 2 ^ (2 + 7 * u) by ring, ← pow_add,
          show 2 + 7 * u + (2 * T + 2) = 2 * T + 7 * u + 4 by ring]⟩

/-- **Uniform negation-bounded `SO∃-Horn` lower bound for `k`-Clique (eventual budget).**
For every negation budget `b : ℕ → ℕ` that is eventually bounded by
`2 * Nat.log 2 v - 14 * Nat.log 2 (Nat.log 2 v)`, no uniform pair of quantifier-free `E`-positive
`SO∃-Horn` sentences over `GraphStageLang` decides `k`-Clique within `b` global negation stages. -/
theorem boundedTargetStmt_of_eventually_le_negBudget (b : ℕ → ℕ)
    (hb : ∃ v₀, ∀ v ≥ v₀, b v ≤ negBudget v) :
    BoundedTargetStmt b := by
  obtain ⟨v₀, hb⟩ := hb
  intro Φ_step Φ_final ⟨hStep, hFinal, hDecV⟩
  let _ : Fintype Φ_step.Var := Fintype.ofFinite Φ_step.Var
  let _ : Fintype Φ_final.Var := Fintype.ofFinite Φ_final.Var
  let M := max (Fintype.card Φ_step.Var) (Fintype.card Φ_final.Var) + 1
  let R_ar := max (maxArity Φ_step) (maxArity Φ_final)
  let NV := max (maxWidth Φ_step) (maxWidth Φ_final) + 3
  let CL := max Φ_step.clauses.length Φ_final.clauses.length + 1
  let Q := max (maxBodyLen Φ_step) (maxBodyLen Φ_final) + 1
  let k₀ := 16 * (R_ar + NV) + 4
  let C_fp0 := 2 * (M + 1) * CL * (2 ^ NV + (Q + 2))
  let C_fn0 := 16 * ((M + 1) * CL * Q)
  obtain ⟨w, hw_k0, hw_rest, hw_6⟩ :
      ∃ w, k₀ + 4 ≤ w ∧ C_fp0 + C_fn0 + NV + v₀ + 64 ≤ w ∧ 6 ≤ w :=
    ⟨max (k₀ + 4) (max (C_fp0 + C_fn0 + NV + v₀ + 64) 6), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨u, T, s, hu_eq, hT_eq, hs_eq⟩ : ∃ u T s, u = 2 ^ w ∧ T = 2 ^ u ∧ s = 2 ^ (7 * u) :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have hu_gt_w : w < u := hu_eq ▸ Nat.lt_two_pow_self
  have hlin_w : 7 * w + 4 ≤ u := hu_eq ▸ linear_plus_four_le_two_pow w hw_6
  have h7u4 : 7 * u + 4 ≤ T := hT_eq ▸ linear_plus_four_le_two_pow u (by omega)
  obtain ⟨P, hP_prime, hP_gt, hP_le2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ T) (pow_ne_zero T (by omega))
  have : Fact P.Prime := ⟨hP_prime⟩
  have : NeZero P := ⟨hP_prime.ne_zero⟩
  have hsP : s ≤ P :=
    (hs_eq.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (le_of_lt hP_gt)
  obtain ⟨v, hv_eq⟩ : ∃ v, v = 3 * s * P ^ 2 := ⟨_, rfl⟩
  obtain ⟨hv_ge, hv_lt⟩ : 2 ^ (2 * T + 7 * u + 1) ≤ v ∧ v < 2 ^ (2 * T + 7 * u + 4) :=
    hv_eq ▸ bertrand_volume_bounds hs_eq hP_gt hP_le2
  have hv_ge2 : 2 ≤ v :=
    (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))).trans hv_ge
  have : Fact (2 ≤ v) := ⟨hv_ge2⟩
  have hlogv_ge := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hv_ge
  have hlogv_le := Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hv_lt)
  have hloglog_eq : Nat.log 2 (Nat.log 2 v) = u + 1 := by
    have h1 := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr
      (show 2 ^ (u + 1) ≤ Nat.log 2 v by
        rw [pow_succ', ← hT_eq]
        omega)
    have h2 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr
      (show Nat.log 2 v < 2 ^ (u + 2) by
        rw [pow_add, ← hT_eq, show (2 ^ 2 : ℕ) = 4 from rfl]
        omega)
    omega
  have hB_le : b v ≤ 4 * T := by
    have h1 := hb v (le_trans (by omega : v₀ ≤ 2 * T + 7 * u + 1)
      (le_trans (le_of_lt Nat.lt_two_pow_self) hv_ge))
    rw [negBudget, hloglog_eq] at h1
    omega
  have hB_card : 2 ^ b v ≤ P ^ 4 :=
    (Nat.pow_le_pow_right (by omega) hB_le).trans
      ((by rw [← pow_mul, mul_comm] : 2 ^ (4 * T) = (2 ^ T) ^ 4) ▸
        Nat.pow_le_pow_left (le_of_lt hP_gt) 4)
  obtain ⟨ℓ, p, h_clq, hℓ_eq, hp_eq, hh_eq⟩ :
      ∃ ℓ p h_clq, ℓ = 2 ^ (u - w + k₀) ∧ p = 2 ^ (u + k₀ + 3) ∧ h_clq = 2 * ℓ ^ 2 + 3 :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have h2h_le_s : 2 * h_clq ≤ s :=
    (two_mul_hclq_le_pow2 hu_eq hℓ_eq hh_eq).trans
      (hs_eq.symm ▸ Nat.pow_le_pow_right (by omega) (by omega))
  have hk_lt : h_clq + 2 * s < v + 1 := by
    have : 4 ≤ P ^ 2 := by nlinarith [hP_prime.two_le]
    have : 3 * s ≤ v := hv_eq ▸ Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨U, H, hU_card, hstage⟩ := stage_elimination hsP
    (Fintype.equivFinOfCardEq (hv_eq ▸ card_vertex s P)) b Φ_step hStep.2 Φ_final
    ⟨h_clq + 2 * s, hk_lt⟩ rfl (by omega) (hDecV v ⟨h_clq + 2 * s, hk_lt⟩) hB_card
  have hA16 : 16 * (R_ar + NV) ≤ 2 ^ k₀ :=
    (Nat.le_add_right _ 4).trans (le_of_lt Nat.lt_two_pow_self)
  have hA_fp : 3 * (R_ar + NV) ≤ 2 ^ k₀ := by linarith
  have hA_fn : 16 * (3 * (R_ar + NV)) ≤ 3 * 2 ^ k₀ := by linarith
  have hC_fp : C_fp0 ≤ 2 ^ (2 ^ k₀ * T) :=
    (le_trans (by omega : C_fp0 ≤ T) (Nat.le_mul_of_pos_left T (pow_pos (by omega) _))).trans
      (le_of_lt Nat.lt_two_pow_self)
  have hC_fn : 16 * ((M + 1) * CL * Q + (u + 4)) ≤ 2 ^ k₀ * T :=
    (show 16 * ((M + 1) * CL * Q + (u + 4)) ≤ 16 * T by
      have hC0 : C_fn0 ≤ u := by omega
      dsimp only [C_fn0] at hC0
      omega).trans (Nat.mul_le_mul_right T (le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 4 _))))
  have hv_le3T : v ≤ 2 ^ (3 * T) :=
    (le_of_lt hv_lt).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rcases hstage with ⟨j, prevBits, _, hrej, hacc⟩ | ⟨prevBits, hrej, hacc⟩
  · exact stage_contradiction_pow2 Φ_step hStep U H _ j prevBits hu_eq hT_eq hℓ_eq hp_eq hh_eq
      (hU_card.trans hs_eq) (by omega) (by omega) (by omega) hv_le3T hB_le (hU_card.symm ▸ h2h_le_s)
      hA_fp hA_fn hC_fp hC_fn (Nat.le_succ_of_le (le_max_left _ _)) (le_max_left _ _)
      (Nat.add_le_add_right (le_max_left _ _) 3) (Nat.le_succ_of_le (le_max_left _ _))
      (Nat.le_succ_of_le (le_max_left _ _)) hrej hacc
  · exact stage_contradiction_pow2 Φ_final hFinal U H _ (b v) prevBits hu_eq hT_eq hℓ_eq hp_eq
      hh_eq (hU_card.trans hs_eq) (by omega) (by omega) (by omega) hv_le3T hB_le
      (hU_card.symm ▸ h2h_le_s) hA_fp hA_fn hC_fp hC_fn (Nat.le_succ_of_le (le_max_right _ _))
      (le_max_right _ _) (Nat.add_le_add_right (le_max_right _ _) 3)
      (Nat.le_succ_of_le (le_max_right _ _)) (Nat.le_succ_of_le (le_max_right _ _)) hrej hacc

/-- **Uniform negation-bounded `SO∃-Horn` lower bound for `k`-Clique (general budget).**
For every negation budget `b : ℕ → ℕ` with
`∀ v, b v ≤ 2 * Nat.log 2 v - 14 * Nat.log 2 (Nat.log 2 v)`, no uniform pair of quantifier-free
`E`-positive `SO∃-Horn` sentences over `GraphStageLang` decides `k`-Clique within `b` global
negation stages. -/
theorem boundedTargetStmt_of_le_negBudget (b : ℕ → ℕ)
    (hb : ∀ v, b v ≤ negBudget v) :
    BoundedTargetStmt b :=
  boundedTargetStmt_of_eventually_le_negBudget b ⟨0, fun v _ => hb v⟩

/-- **Headline theorem:** no uniform pair of quantifier-free `E`-positive `SO∃-Horn` sentences
decides `k`-Clique within `2 * Nat.log 2 v - 14 * Nat.log 2 (Nat.log 2 v)` stratified global
negation stages. -/
theorem boundedTargetStmt_negBudget : BoundedTargetStmt negBudget :=
  boundedTargetStmt_of_le_negBudget negBudget (fun _ => le_rfl)

end Cslib.Logic.ESO.Horn.NegationBounded
