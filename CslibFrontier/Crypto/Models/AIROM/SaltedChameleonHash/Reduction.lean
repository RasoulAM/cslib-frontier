/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Defs
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Reductions for Salted Random-Oracle Chameleon Hash

Splits the `(P, T)`-`BF-ROM` collision-resistance bound for `chCollExp` cleanly into two terms:

1. **Unconditional RO-collision bound (`bfrom_chRoColl_le`):** reusing
   `SaltedCollision.bfrom_saltedRoCollision_le`, any `T`-query adversary produces distinct messages
   `(m, m')` with `H (a, (pk, m)) = H (a, (pk, m'))` with probability at most
   `P / |Salt| + (T + 1)^2 / q`.
2. **Exact algebraic DL-extraction step (`bfrom_chColl_le_of_dlog_le`):** every remaining collision
   has `H (a, (pk, m)) != H (a, (pk, m'))` and directly yields `(sk : ZMod q)` in the trapdoor-free
   discrete-log extraction game `chDLGame` with factor-`1` loss.

Additionally proves sharp unconditional `T = 0` bounds (`bfrom_chColl_zero_le` and
`bfrom_chDLGame_zero_le`) of `P / |Salt| + 1 / q`, plus the exact non-degeneracy check
`succProbability_chDLGame_const_one_empty` (`1 / q` on the empty bit-fixing oracle).

## Main results

* `Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chRoColl_le`: unconditional `(P, T)`-`BF-ROM`
  salted RO-collision bound `P / |Salt| + (T + 1)^2 / q`.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chColl_zero_le`: unconditional `(P, 0)`-`BF-ROM`
  full collision bound `P / |Salt| + 1 / q` (no DL term).
* `Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chDLGame_zero_le`: unconditional `(P, 0)`-`BF-ROM`
  bound `P / |Salt| + 1 / q` on `chDLGame`.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.succProbability_chDLGame_const_one_empty`: exact `1 / q`
  non-degeneracy witness for `chDLGame` on the empty oracle.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.bfrom_chColl_le_of_dlog_le`: concrete `(P, T)`-`BF-ROM`
  reduction splitting unconditional RO-collision plus conditional DL-extraction bound.
-/

namespace Cslib.Crypto.AIROM.SaltedChameleonHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

section Helpers

variable {G Salt M : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  [Fact q.Prime]
  [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [AddCommGroup G] [Module (ZMod q) G] [Nonempty Salt] in
private theorem eval_bfrom_pair_shift_eq {P : ℕ}
    (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    {u v : Salt × (G × M)} (huv : u ≠ v) (hu : u ∉ O.fixed) (hv : v ∉ O.fixed)
    (δ : ZMod q) :
    Pr[O.toPMF.bind fun H => PMF.pure (decide (H u = H v + δ))] = 1 / (q : ℝ) := by
  have hJI : Disjoint ({u, v} : Finset (Salt × (G × M))) O.fixed := by
    refine Finset.disjoint_left.mpr fun x hx hxf => ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu hxf
    · exact hv (Finset.mem_singleton.mp hx' ▸ hxf)
  have hcard : ({u, v} : Finset (Salt × (G × M))).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  have hcyl (e' : ZMod q) :
      ∑ H : Salt × (G × M) → ZMod q,
          (if H v = e' ∧ H u = e' + δ then (O.toPMF H).toReal else 0) =
        1 / ((q : ℝ) ^ 2) := by
    let z : Salt × (G × M) → ZMod q := Function.update (Function.update O.vals v e') u (e' + δ)
    have hiff (H : Salt × (G × M) → ZMod q) :
        (H v = e' ∧ H u = e' + δ) ↔ ∀ x ∈ ({u, v} : Finset (Salt × (G × M))), H x = z x := by
      constructor
      · intro ⟨hvH, huH⟩ x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simpa [z] using huH
        · have hx'' : x = v := Finset.mem_singleton.mp hx'
          subst hx''
          simpa [z, huv.symm] using hvH
      · intro hall
        exact ⟨by simpa [z, huv.symm] using hall v (by simp),
          by simpa [z] using hall u (by simp)⟩
    have hc := O.toPMF_cylinder_toReal hJI z
    rw [hcard, ZMod.card q] at hc
    rw [← hc]
    simp_rw [← hiff]
    rw [show (O.toPMF.toOuterMeasure {H | H v = e' ∧ H u = e' + δ}).toReal =
      ∑ H : Salt × (G × M) → ZMod q,
        if H v = e' ∧ H u = e' + δ then (O.toPMF H).toReal else 0 by
      rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun H _ => by
        by_cases hH : H v = e' ∧ H u = e' + δ
        · simp [hH, PMF.apply_ne_top]
        · simp [hH]]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hH : H v = e' ∧ H u = e' + δ
      · simp [hH]
      · simp [hH]]
  rw [Probability.PMF.bind_apply_toReal]
  have hsum :
      ∑ H : Salt × (G × M) → ZMod q,
          (O.toPMF H).toReal * (PMF.pure (decide (H u = H v + δ)) true).toReal =
        ∑ e' : ZMod q, ∑ H : Salt × (G × M) → ZMod q,
          if H v = e' ∧ H u = e' + δ then (O.toPMF H).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_eq_single (H v)]
    · by_cases hH : H u = H v + δ
      · simp [hH]
      · simp [hH]
    · intro e' _ hne
      simp [hne.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp_rw [hcyl]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  field_simp [hq]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem prob_bitFixing_salt_avg_le {P : ℕ}
    (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    (f : (Salt × (G × M) → ZMod q) → Salt → PMF Bool)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ a : Salt, (∀ u ∈ O.fixed, u.1 ≠ a) →
      Pr[O.toPMF.bind fun H => f H a] ≤ ε) :
    Pr[O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a => f H a] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
  rw [PMF.bind_comm O.toPMF (PMF.uniformOfFintype Salt),
    Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.uniformOfFintype_apply_toReal]
  rw [← Finset.mul_sum]
  let img : Finset Salt := O.fixed.image Prod.fst
  calc (Fintype.card Salt : ℝ)⁻¹ *
        ∑ a : Salt, Pr[O.toPMF.bind fun H => f H a]
      ≤ (Fintype.card Salt : ℝ)⁻¹ *
          ∑ a : Salt, ((if a ∈ img then (1 : ℝ) else 0) + ε) := by
        gcongr with a
        by_cases ha : a ∈ img
        · rw [ite_eq_left ha]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans (le_add_of_nonneg_right hε)
        · rw [ite_eq_right ha, zero_add]
          exact hgood a fun u hu h => ha (Finset.mem_image.mpr ⟨u, hu, h⟩)
    _ = (img.card : ℝ) / (Fintype.card Salt : ℝ) + ε := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          ← mul_assoc, inv_mul_cancel₀ hSalt.ne', one_mul, inv_mul_eq_div]
    _ ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ε := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans O.card_le

private theorem bfrom_ch_zero_core {P : ℕ}
    (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    (g : G) (B : ChOnline G Salt M q) (hB : ∀ c, (B c).IsQueryBounded 0)
    (pred : (ZMod q)ˣ → ChCollision M q → ZMod q → ZMod q → Bool)
    (hshift : ∀ (sk : (ZMod q)ˣ) (c : ChCollision M q),
      (c.m = c.m' → ∀ e, pred sk c e e = false) ∧
      (c.m ≠ c.m' → ∃ δ : ZMod q, ∀ e e', pred sk c e e' = true → e = e' + δ)) :
    Pr[O.toPMF.bind fun H =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun sk =>
          (PMF.uniformOfFintype Salt).bind fun a =>
            (ProbComp.eval ((B ⟨(sk : ZMod q) • g, a⟩).run fun x => pure (H x))).bind fun c =>
              PMF.pure (pred sk c (H (a, ((sk : ZMod q) • g, c.m)))
                (H (a, ((sk : ZMod q) • g, c.m'))))] ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) := by
  rw [PMF.bind_comm O.toPMF (PMF.uniformOfFintype (ZMod q)ˣ)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) <|
    Probability.PMF.bind_apply_le_on_support _ fun sk _ =>
      (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr ?_
  let pk : G := (sk : ZMod q) • g
  let runB (a : Salt) : PMF (ChCollision M q) :=
    ProbComp.eval ((B ⟨pk, a⟩).run fun _ => pure (0 : ZMod q))
  have hind (H : Salt × (G × M) → ZMod q) (a : Salt) :
      ProbComp.eval ((B ⟨(sk : ZMod q) • g, a⟩).run fun x => pure (H x)) = runB a :=
    ProbOracleComp.eval_run_eq_of_isQueryBounded_zero (hB ⟨pk, a⟩) H (fun _ => 0)
  simp_rw [hind]
  refine prob_bitFixing_salt_avg_le O
    (fun H a => (runB a).bind fun c =>
      PMF.pure (pred sk c (H (a, (pk, c.m))) (H (a, (pk, c.m')))))
    (by positivity) fun a hfa => ?_
  rw [PMF.bind_comm O.toPMF (runB a)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) <|
    Probability.PMF.bind_apply_le_on_support _ fun c _ =>
      (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr ?_
  by_cases hm : c.m = c.m'
  · have hf := (hshift sk c).1 hm
    have hfun : (fun H : Salt × (G × M) → ZMod q =>
        PMF.pure (pred sk c (H (a, (pk, c.m))) (H (a, (pk, c.m'))))) =
      fun _ => PMF.pure false := funext fun H => by
        rw [hm, hf]
    rw [hfun, PMF.bind_const]
    have h0 : Pr[PMF.pure false] = 0 := by simp
    rw [h0]
    positivity
  · obtain ⟨δ, hδ⟩ := (hshift sk c).2 hm
    have huv : (a, (pk, c.m)) ≠ (a, (pk, c.m')) := fun h => by
      rcases Prod.mk.inj h with ⟨_, h2⟩
      exact hm (Prod.mk.inj h2).2
    rw [← eval_bfrom_pair_shift_eq O huv (fun h => hfa _ h rfl) (fun h => hfa _ h rfl) δ]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) <|
      Probability.PMF.bind_apply_mono_on_support O.toPMF true fun H _ => ?_
    cases hp : pred sk c (H (a, (pk, c.m))) (H (a, (pk, c.m')))
    · simp
    · simp [hδ _ _ hp]

end Helpers

/-! ### Main `(P, T)`-`BF-ROM` Reductions -/

section MainBFROM

variable {G Salt M : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  [Fact q.Prime]
  [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- **Unconditional `(P, T)`-`BF-ROM` Salted RO-Collision Bound.** Reusing
`SaltedCollision.bfrom_saltedRoCollision_le`, any `T`-query adversary finds distinct `(m, m')` with
`H (a, (pk, m)) = H (a, (pk, m'))` with probability at most `P / |Salt| + (T + 1)^2 / q`. -/
public theorem bfrom_chRoColl_le {P T : ℕ} (g : G)
    (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    (B : ChOnline G Salt M q) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (chRoCollExp g) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ) := by
  have hswap : bfromGame O (chRoCollExp g) B =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun sk =>
        let pk : G := (sk : ZMod q) • g
        let B' : Salt → ProbOracleComp (fun _ : Salt × (G × M) => ZMod q) ((G × M) × (G × M)) :=
          fun a => B ⟨pk, a⟩ >>= fun c => pure ((pk, c.m), (pk, c.m'))
        bfromGame O SaltedCollision.saltedRoCollisionExp B' := by
    unfold bfromGame evalAgainstOracle chRoCollExp SaltedCollision.saltedRoCollisionExp
      SaltedCollision.collCheck
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, bind_assoc,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_comm O.toPMF (PMF.uniformOfFintype (ZMod q)ˣ)]
    refine congrArg (PMF.bind _) (funext fun sk =>
      congrArg (PMF.bind O.toPMF) (funext fun H =>
        congrArg (PMF.bind _) (funext fun a =>
          congrArg (PMF.bind _) (funext fun c => ?_))))
    have hiff :
        (c.m ≠ c.m' ∧
          H (a, ((sk : ZMod q) • g, c.m)) = H (a, ((sk : ZMod q) • g, c.m'))) ↔
        (((sk : ZMod q) • g, c.m) ≠ ((sk : ZMod q) • g, c.m') ∧
          H (a, ((sk : ZMod q) • g, c.m)) = H (a, ((sk : ZMod q) • g, c.m'))) :=
      ⟨fun ⟨hm, he⟩ => ⟨fun heq => hm (congrArg Prod.snd heq), he⟩,
        fun ⟨hpair, he⟩ => ⟨fun heq => hpair (by rw [heq]), he⟩⟩
    exact congrArg PMF.pure (decide_eq_decide.mpr hiff)
  have hε : 0 ≤ (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ) := by positivity
  rw [Game.coe_succProbability, hswap]
  refine ENNReal.toReal_le_of_le_ofReal hε <|
    Probability.PMF.bind_apply_le_on_support _ fun sk _ =>
      (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hε).mpr ?_
  let B' : Salt → ProbOracleComp (fun _ : Salt × (G × M) => ZMod q) ((G × M) × (G × M)) :=
    fun a => B ⟨(sk : ZMod q) • g, a⟩ >>= fun c => pure (((sk : ZMod q) • g, c.m),
      ((sk : ZMod q) • g, c.m'))
  have hB' : ∀ a, (B' a).IsQueryBounded T := fun a =>
    ((hB ⟨(sk : ZMod q) • g, a⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero T).le
  have hsc := SaltedCollision.bfrom_saltedRoCollision_le O B' hB'
  rw [Game.coe_succProbability, ZMod.card q] at hsc
  exact hsc

/-- **Unconditional `(P, 0)`-`BF-ROM` Full Collision Bound.** With zero online oracle queries
(`T = 0`), every adversary finds a salted chameleon-hash collision with probability at most
`P / |Salt| + 1 / q`, with no discrete-log assumption. -/
public theorem bfrom_chColl_zero_le {P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    (B : ChOnline G Salt M q) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (chCollExp g) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) := by
  rw [Game.coe_succProbability]
  refine (le_of_eq ?_).trans (bfrom_ch_zero_core O g B hB
    (fun sk c e e' => decide (c.m ≠ c.m' ∧
      chHashEval g ((sk : ZMod q) • g) c.r e = chHashEval g ((sk : ZMod q) • g) c.r' e'))
    fun sk c => ⟨fun hm _ => by simp [hm], fun _ =>
      ⟨(c.r' - c.r) * (sk : ZMod q)⁻¹, fun e e' h => by
        have heq : chHashEval g ((sk : ZMod q) • g) c.r e =
            chHashEval g ((sk : ZMod q) • g) c.r' e' := (of_decide_eq_true h).2
        rw [chHashEval_smul_eq, chHashEval_smul_eq] at heq
        have hlin : c.r + e * (sk : ZMod q) = c.r' + e' * (sk : ZMod q) := hg heq
        have hne : (sk : ZMod q) ≠ 0 := Units.ne_zero sk
        field_simp [hne]
        linear_combination hlin⟩⟩)
  unfold bfromGame evalAgainstOracle chCollExp
  simp only [run_bind, run_sample, run_query, run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- **Unconditional `(P, 0)`-`BF-ROM` Bound on `chDLGame`.** With zero online oracle queries,
every adversary wins `chDLGame` with probability at most `P / |Salt| + 1 / q`. -/
public theorem bfrom_chDLGame_zero_le {P : ℕ} (g : G)
    (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    (B : ChOnline G Salt M q) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (chDLGame g O B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) := by
  rw [Game.coe_succProbability]
  refine (le_of_eq ?_).trans (bfrom_ch_zero_core O g B hB
    (fun sk c e e' => decide (chExtract e e' c.r c.r' = (sk : ZMod q)))
    fun sk c => ⟨fun _ e => by
        simp [chExtract, (Units.ne_zero sk).symm],
      fun _ => ⟨(c.r' - c.r) * (sk : ZMod q)⁻¹, fun e e' h => by
        have heq : (c.r - c.r') * (e' - e)⁻¹ = (sk : ZMod q) := of_decide_eq_true h
        have hsub : e' - e ≠ 0 := fun h0 => by
          rw [h0, inv_zero, mul_zero] at heq
          exact Units.ne_zero sk heq.symm
        have hsk : (sk : ZMod q) ≠ 0 := Units.ne_zero sk
        have hmul : (e' - e) * (sk : ZMod q) = c.r - c.r' := by
          rw [← heq]
          field_simp [hsub]
        field_simp [hsk]
        linear_combination -hmul⟩⟩)
  unfold chDLGame bfromGame evalAgainstOracle
  simp only [run_bind, run_sample, run_query, run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Non-degeneracy witness for `chDLGame`: on the empty bit-fixing oracle, a constant adversary
outputting distinct messages `(m0, m1)` with `(r, r') = (1, 0)` wins `chDLGame` with exact
probability `1 / q` (neither identically `0` nor trivially `1`). -/
public theorem succProbability_chDLGame_const_one_empty (g : G) {m0 m1 : M} (hm : m0 ≠ m1) :
    (Game.succProbability (chDLGame g
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Salt × (G × M)) (ZMod q) 0)
      fun _ => pure ⟨m0, m1, 1, 0⟩) : ℝ) = 1 / (q : ℝ) := by
  let O0 : BitFixingOracle (Salt × (G × M)) (ZMod q) 0 :=
    { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
  rw [Game.coe_succProbability]
  unfold chDLGame bfromGame evalAgainstOracle
  simp only [run_bind, run_sample, run_pure, run_query, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_comm O0.toPMF (PMF.uniformOfFintype (ZMod q)ˣ)]
  have hinner (sk : (ZMod q)ˣ) :
      Pr[O0.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        PMF.pure (decide (chExtract (H (a, ((sk : ZMod q) • g, m0)))
          (H (a, ((sk : ZMod q) • g, m1))) 1 0 = (sk : ZMod q)))] = 1 / (q : ℝ) := by
    rw [PMF.bind_comm O0.toPMF (PMF.uniformOfFintype Salt),
      Probability.PMF.bind_apply_toReal]
    have hconst (a : Salt) :
        Pr[O0.toPMF.bind fun H =>
          PMF.pure (decide (chExtract (H (a, ((sk : ZMod q) • g, m0)))
            (H (a, ((sk : ZMod q) • g, m1))) 1 0 = (sk : ZMod q)))] = 1 / (q : ℝ) := by
      have hiff (H : Salt × (G × M) → ZMod q) :
          (chExtract (H (a, ((sk : ZMod q) • g, m0)))
            (H (a, ((sk : ZMod q) • g, m1))) 1 0 = (sk : ZMod q)) ↔
          H (a, ((sk : ZMod q) • g, m0)) =
            H (a, ((sk : ZMod q) • g, m1)) + (-(sk : ZMod q)⁻¹) := by
        have hsk : (sk : ZMod q) ≠ 0 := Units.ne_zero sk
        simp only [chExtract, sub_zero, one_mul]
        constructor
        · intro heq
          have hsub : H (a, ((sk : ZMod q) • g, m1)) - H (a, ((sk : ZMod q) • g, m0)) =
              (sk : ZMod q)⁻¹ := by
            calc H (a, ((sk : ZMod q) • g, m1)) - H (a, ((sk : ZMod q) • g, m0))
                = ((H (a, ((sk : ZMod q) • g, m1)) - H (a, ((sk : ZMod q) • g, m0)))⁻¹)⁻¹ :=
                  (inv_inv _).symm
              _ = (sk : ZMod q)⁻¹ := congrArg Inv.inv heq
          linear_combination -hsub
        · intro heq
          have hsub : H (a, ((sk : ZMod q) • g, m1)) - H (a, ((sk : ZMod q) • g, m0)) =
              (sk : ZMod q)⁻¹ := by
            linear_combination -heq
          rw [hsub, inv_inv]
      simp_rw [hiff]
      have huv : (a, ((sk : ZMod q) • g, m0)) ≠ (a, ((sk : ZMod q) • g, m1)) := fun h => by
        rcases Prod.mk.inj h with ⟨_, h2⟩
        exact hm (Prod.mk.inj h2).2
      exact eval_bfrom_pair_shift_eq O0 huv (Finset.notMem_empty _) (Finset.notMem_empty _)
        (-(sk : ZMod q)⁻¹)
    simp_rw [hconst, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Probability.PMF.bind_apply_toReal]
  simp_rw [hinner, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Concrete `(P, T)`-`BF-ROM` Salted Chameleon-Hash Collision Reduction Step.**
Intermediate reduction step (not a standalone computational DL security theorem): splits every
collision into an unconditional salted RO collision (`P / |Salt| + (T + 1)^2 / q`, via
`bfrom_chRoColl_le`) plus a non-trivial collision directly yielding `(sk : ZMod q)` in the
trapdoor-free game `chDLGame` (assuming `hDlog` directly on `chDLGame`, with no adversary
efficiency class). For `T >= 1`, `hDlog` requires `P < q - 1`. -/
public theorem bfrom_chColl_le_of_dlog_le {P T : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P)
    (B : ChOnline G Salt M q) (hB : ∀ c, (B c).IsQueryBounded T) {eps_dlog : ℝ}
    (hDlog : (Game.succProbability (chDLGame g O B) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (bfromGame O (chCollExp g) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ) + eps_dlog := by
  have hsplit : Game.succProbability (bfromGame O (chCollExp g) B) ≤
      Game.succProbability (bfromGame O (chRoCollExp g) B) +
        Game.succProbability (chDLGame g O B) := by
    unfold chDLGame bfromGame evalAgainstOracle chCollExp chRoCollExp
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine Game.succProbability_bind_le_add_on_support _ fun H _ => ?_
    refine Game.succProbability_bind_le_add_on_support _ fun sk _ => ?_
    refine Game.succProbability_bind_le_add_on_support _ fun a _ => ?_
    refine Game.succProbability_bind_le_add_on_support _ fun c _ => ?_
    by_cases hcoll : c.m ≠ c.m' ∧
        chHashEval g ((sk : ZMod q) • g) c.r (H (a, ((sk : ZMod q) • g, c.m))) =
          chHashEval g ((sk : ZMod q) • g) c.r' (H (a, ((sk : ZMod q) • g, c.m')))
    · by_cases he : H (a, ((sk : ZMod q) • g, c.m)) = H (a, ((sk : ZMod q) • g, c.m'))
      · simp only [Game.succProbability, decide_eq_true hcoll,
          decide_eq_true (And.intro hcoll.1 he), PMF.pure_apply_self, ENNReal.toNNReal_one]
        exact le_add_of_nonneg_right zero_le
      · simp only [Game.succProbability, decide_eq_true hcoll,
          decide_eq_true (chExtract_eq_of_nontrivial_coll hg hcoll.2 he),
          PMF.pure_apply_self, ENNReal.toNNReal_one]
        exact le_add_of_nonneg_left zero_le
    · simp only [Game.succProbability, decide_eq_false hcoll,
        PMF.pure_apply_of_ne _ _ Bool.false_ne_true.symm, ENNReal.toNNReal_zero, zero_le]
  have hsplitR : (Game.succProbability (bfromGame O (chCollExp g) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (chRoCollExp g) B) : ℝ) +
        (Game.succProbability (chDLGame g O B) : ℝ) := by
    exact_mod_cast hsplit
  linarith [bfrom_chRoColl_le g O B hB]

end MainBFROM

end Cslib.Crypto.AIROM.SaltedChameleonHash
