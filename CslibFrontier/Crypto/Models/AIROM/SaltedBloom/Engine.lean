/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bit-Fixing Random Oracle Bound for Salted Bloom Filters

This module proves the `(P, T)`-`BF-ROM` false-positive probability bound for a salted `k`-hash,
`m`-bit Bloom filter storing `D : Finset X`:
`P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k`.

## Main results

* `Cslib.Crypto.AIROM.SaltedBloom.toPMF_bind_plantNonMembers`: resampling all non-member coordinates
  under a salt `a` whose non-member coordinates are unfixed preserves `O.toPMF`.
* `Cslib.Crypto.AIROM.SaltedBloom.bfrom_saltedBloom_good_salt_le`: concrete `BF-ROM` false-positive
  bound conditioned on a salt `a` whose non-member coordinates are unfixed.
* `Cslib.Crypto.AIROM.SaltedBloom.bfrom_saltedBloom_le`: unconditional concrete `(P, T)`-`BF-ROM`
  false-positive upper bound.

## Implementation notes

For a good salt `a` (carrying no coordinates in `O.fixed`), all coordinates `(a, i, x)` with
`x not in D` are planted from an independent uniform table `g : Fin k x X -> Fin m`, while `H`
fixes the Bloom filter bit set `S := bloomBits H a D` and answers all other queries locally. On
the reduced oracle `g`, we track the supermartingale score
`sum_{x touched, alive} (|S| / m) ^ rem(x)`, whose expected increase per fresh query is at most
`(|S| / m) ^ k`.
-/

namespace Cslib.Crypto.AIROM.SaltedBloom

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-- Replace all coordinates `(a, i, x)` with `x not in D` in `H` by the values of `g`. -/
@[expose] public def plantNonMembers {Salt X : Type} {k m : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) :
    Salt × Fin k × X → Fin m :=
  fun (a', i, x) => if a' = a ∧ x ∉ D then g (i, x) else H (a', i, x)

/-- For any salt `a` whose non-member coordinates `(a, i, x)` (`x not in D`) are not in `O.fixed`,
resampling all such coordinates independently and uniformly preserves `O.toPMF`. -/
public theorem toPMF_bind_plantNonMembers {Salt X : Type} {k m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (O : BitFixingOracle (Salt × Fin k × X) (Fin m) P) (a : Salt) (D : Finset X)
    (hfa : ∀ i x, x ∉ D → (a, i, x) ∉ O.fixed) :
    (O.toPMF.bind fun H =>
      (uniformOracle (Fin k × X) (Fin m)).map fun g => plantNonMembers a D H g) = O.toPMF := by
  let e : Fin k × {x : X // x ∉ D} → Salt × Fin k × X := fun (i, x) => (a, i, x.val)
  let e' : Fin k × {x : X // x ∉ D} ↪ Fin k × X :=
    ⟨fun (i, x) => (i, x.val), fun _ _ h =>
      Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)⟩
  have he : Function.Injective e := fun _ _ h =>
    Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).2)
  have hxt (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) :
      Function.extend e (fun p => g (e' p)) H = plantNonMembers a D H g := by
    funext ⟨a', i, x⟩
    by_cases h : a' = a ∧ x ∉ D
    · rcases h with ⟨rfl, hx⟩
      rw [plantNonMembers, ite_eq_left ⟨rfl, hx⟩]
      exact he.extend_apply (fun p => g (e' p)) H (i, ⟨x, hx⟩)
    · have hnot : ¬ ∃ p : Fin k × {x : X // x ∉ D}, e p = (a', i, x) := by
        rintro ⟨⟨_, ⟨_, hy⟩⟩, hp⟩
        simp only [e, Prod.mk.injEq] at hp
        exact h ⟨hp.1.symm, hp.2.2 ▸ hy⟩
      simp [plantNonMembers, h, Function.extend_apply' _ _ _ hnot]
  have hstep (H : Salt × Fin k × X → Fin m) :
      ((uniformOracle (Fin k × X) (Fin m)).map fun g => plantNonMembers a D H g) =
        (uniformOracle (Fin k × {x : X // x ∉ D}) (Fin m)).bind fun f =>
          PMF.pure (Function.extend e f H) := by
    rw [uniformOracle, uniformOracle,
      ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Fin m) e']
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hxt]
  rw [show (O.toPMF.bind fun H =>
      (uniformOracle (Fin k × X) (Fin m)).map fun g => plantNonMembers a D H g) =
      O.toPMF.bind fun H => (uniformOracle (Fin k × {x : X // x ∉ D}) (Fin m)).bind fun f =>
        PMF.pure (Function.extend e f H) from congrArg (O.toPMF.bind ·) (funext hstep)]
  exact (O.toPMF_bind_bind_extend he (fun ⟨i, ⟨x, hx⟩⟩ => hfa i x hx) PMF.pure).trans
    (PMF.bind_pure _)

private def nonMemberHandler {Salt X : Type} {k m : ℕ} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m) :
    Salt × Fin k × X → ProbOracleComp (fun _ : Fin k × X => Fin m) (Fin m) :=
  fun (a', i, x) =>
    if a' = a ∧ x ∉ D then ProbOracleComp.query (i, x) else pure (H (a', i, x))

private theorem isQueryBounded_simulate_nonMember {Salt X α : Type} {k m : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m)
    {p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) α} {t : ℕ}
    (hp : p.IsQueryBounded t) :
    (ProbOracleComp.simulate (nonMemberHandler a D H) p).IsQueryBounded t :=
  hp.simulate fun ⟨a', i, x⟩ => by
    dsimp only [nonMemberHandler]
    split_ifs
    · exact IsQueryBounded.query (i, x)
    · exact .pure _ 1

private theorem run_simulate_nonMember {Salt X α : Type} {k m : ℕ}
    [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (D : Finset X) (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) α) :
    (ProbOracleComp.simulate (nonMemberHandler a D H) p).run (fun q => pure (g q)) =
      p.run (fun u => pure (plantNonMembers a D H g u)) := by
  rw [ProbOracleComp.run_simulate]
  congr 1
  funext ⟨a', i, x⟩
  simp only [nonMemberHandler, plantNonMembers]
  split_ifs <;> simp

private noncomputable def fixedBloomCheck {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (D : Finset X) (p : ProbOracleComp (fun _ : Fin k × X => Fin m) X) :
    ProbOracleComp (fun _ : Fin k × X => Fin m) Bool := do
  let x ← p
  let probes ← ((List.finRange k).map fun i => (i, x)).mapM ProbOracleComp.query
  return decide (x ∉ D ∧ ∀ b ∈ probes, b ∈ S)

private theorem fixedBloomCheck_bind {X α : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (D : Finset X) (p : ProbOracleComp (fun _ : Fin k × X => Fin m) α)
    (cont : α → ProbOracleComp (fun _ : Fin k × X => Fin m) X) :
    fixedBloomCheck S D (p >>= cont) = p >>= fun v => fixedBloomCheck S D (cont v) := by
  simp [fixedBloomCheck, bind_assoc]

/-- Planting non-member coordinates leaves `bloomBits` unchanged. -/
public theorem bloomBits_plantNonMembers {Salt X : Type} {k m : ℕ}
    [DecidableEq Salt] [DecidableEq X] (a : Salt) (D : Finset X)
    (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m) :
    bloomBits (plantNonMembers a D H g) a D = bloomBits H a D := by
  ext b
  simp only [bloomBits, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, j, rfl⟩
    exact ⟨y, hy, j, by simp [plantNonMembers, hy]⟩
  · rintro ⟨y, hy, j, rfl⟩
    exact ⟨y, hy, j, by simp [plantNonMembers, hy]⟩

private theorem run_bloomCheck_plantNonMembers {Salt X : Type} {k m : ℕ}
    [DecidableEq Salt] [DecidableEq X] (a : Salt) (D : Finset X)
    (H : Salt × Fin k × X → Fin m) (g : Fin k × X → Fin m)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) :
    (bloomCheck a D p).run (fun u => pure (plantNonMembers a D H g u)) =
      (fixedBloomCheck (bloomBits H a D) D
        (ProbOracleComp.simulate (nonMemberHandler a D H) p)).run (fun q => pure (g q)) := by
  rw [run_bloomCheck, fixedBloomCheck]
  simp only [run_bind, run_mapM_query, run_pure, pure_bind, run_simulate_nonMember]
  refine congrArg (_ >>= ·) (funext fun x => ?_)
  congr 1
  rw [decide_eq_decide]
  refine and_congr_right fun hx => ?_
  simp only [bloomAccepts, bloomBits_plantNonMembers, plantNonMembers, hx, not_false_eq_true,
    and_self, ↓reduceIte, List.map_map, Function.comp_def, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff]

private def bloomAlive {X : Type} {k m : ℕ} (S : Finset (Fin m))
    (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) (x : X) : Prop :=
  ∀ i : Fin k, (i, x) ∈ J → z (i, x) ∈ S

private instance {X : Type} {k m : ℕ} [DecidableEq X] (S : Finset (Fin m))
    (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) (x : X) :
    Decidable (bloomAlive S J z x) := by
  unfold bloomAlive
  infer_instance

private def bloomRem {X : Type} {k : ℕ} [DecidableEq X]
    (J : Finset (Fin k × X)) (x : X) : ℕ :=
  (Finset.univ.filter fun i : Fin k => (i, x) ∉ J).card

private noncomputable def bloomScore {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) : ℝ :=
  ∑ x ∈ J.image Prod.snd,
    if bloomAlive S J z x then ((S.card : ℝ) / (m : ℝ)) ^ bloomRem J x else 0

private theorem bloomScore_nonneg {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) :
    0 ≤ bloomScore S J z :=
  Finset.sum_nonneg fun _ _ => by
    split_ifs
    · positivity
    · exact le_rfl

private theorem bloomScore_empty {X : Type} {k m : ℕ} [DecidableEq X]
    (S : Finset (Fin m)) (z : Fin k × X → Fin m) :
    bloomScore S ∅ z = 0 := by
  simp [bloomScore]

private theorem bloomAlive_insert_of_ne {X : Type} {k m : ℕ} [DecidableEq X]
    {S : Finset (Fin m)} {J : Finset (Fin k × X)} {z : Fin k × X → Fin m}
    {i : Fin k} {x y : X} (hyx : y ≠ x) (r : Fin m) :
    bloomAlive S (insert (i, x) J) (Function.update z (i, x) r) y ↔ bloomAlive S J z y := by
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · have hne : (j, y) ≠ (i, x) := fun e => hyx (Prod.mk.inj e).2
    simpa [Function.update_of_ne hne] using h j (Finset.mem_insert_of_mem hj)
  · rcases Finset.mem_insert.mp hj with heq | hj'
    · exact absurd (Prod.mk.inj heq).2 hyx
    · have hne : (j, y) ≠ (i, x) := fun e => hyx (Prod.mk.inj e).2
      simpa [Function.update_of_ne hne] using h j hj'

private theorem bloomRem_insert_of_ne {X : Type} {k : ℕ} [DecidableEq X]
    {J : Finset (Fin k × X)} {i : Fin k} {x y : X} (hyx : y ≠ x) :
    bloomRem (insert (i, x) J) y = bloomRem J y := by
  unfold bloomRem
  refine congrArg Finset.card (Finset.ext fun j => ?_)
  have hne : (j, y) ≠ (i, x) := fun e => hyx (Prod.mk.inj e).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hne, false_or]

private theorem bloomAlive_insert_self_iff {X : Type} {k m : ℕ} [DecidableEq X]
    {S : Finset (Fin m)} {J : Finset (Fin k × X)} {z : Fin k × X → Fin m}
    {i : Fin k} {x : X} (hqJ : (i, x) ∉ J) (r : Fin m) :
    bloomAlive S (insert (i, x) J) (Function.update z (i, x) r) x ↔
      r ∈ S ∧ bloomAlive S J z x := by
  constructor
  · intro h
    refine ⟨by simpa using h i (Finset.mem_insert_self _ _), fun j hj => ?_⟩
    have hne : (j, x) ≠ (i, x) := fun e => hqJ (e ▸ hj)
    simpa [Function.update_of_ne hne] using h j (Finset.mem_insert_of_mem hj)
  · rintro ⟨hr, hz⟩ j hj
    rcases Finset.mem_insert.mp hj with heq | hj'
    · simpa [heq] using hr
    · have hne : (j, x) ≠ (i, x) := fun e => hqJ (e ▸ hj')
      simpa [Function.update_of_ne hne] using hz j hj'

private theorem bloomRem_eq_succ_insert_self {X : Type} {k : ℕ} [DecidableEq X]
    {J : Finset (Fin k × X)} {i : Fin k} {x : X} (hqJ : (i, x) ∉ J) :
    bloomRem J x = bloomRem (insert (i, x) J) x + 1 := by
  have hset : (Finset.univ.filter fun j : Fin k => (j, x) ∉ J) =
      insert i (Finset.univ.filter fun j : Fin k => (j, x) ∉ insert (i, x) J) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq,
      and_true]
    by_cases hj : j = i
    · subst hj
      simp [hqJ]
    · simp [hj]
  have hni : i ∉ Finset.univ.filter fun j : Fin k => (j, x) ∉ insert (i, x) J := by
    simp
  rw [bloomRem, bloomRem, hset, Finset.card_insert_of_notMem hni]

private theorem bloomRem_eq_k_of_notMem {X : Type} {k : ℕ} [DecidableEq X]
    {J : Finset (Fin k × X)} {x : X} (hx : x ∉ J.image Prod.snd) :
    bloomRem J x = k := by
  have h : (Finset.univ.filter fun j : Fin k => (j, x) ∉ J) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun hj => hx (Finset.mem_image.mpr ⟨(j, x), hj, rfl⟩)
  rw [bloomRem, h, Finset.card_univ, Fintype.card_fin]

private theorem sum_bloomScore_insert_le {X : Type} {k m : ℕ}
    [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) {J : Finset (Fin k × X)} (z : Fin k × X → Fin m)
    {i : Fin k} {x : X} (hqJ : (i, x) ∉ J) :
    ∑ r : Fin m, bloomScore S (insert (i, x) J) (Function.update z (i, x) r) ≤
      (m : ℝ) * (bloomScore S J z + ((S.card : ℝ) / (m : ℝ)) ^ k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)
  set p : ℝ := (S.card : ℝ) / (m : ℝ)
  let term (J' : Finset (Fin k × X)) (z' : Fin k × X → Fin m) (y : X) : ℝ :=
    if bloomAlive S J' z' y then p ^ bloomRem J' y else 0
  have hx_sum (v : ℝ) : (∑ r : Fin m, if r ∈ S then v else 0) = (m : ℝ) * (p * v) := by
    rw [Fintype.sum_ite_mem_const S v 0, mul_zero, add_zero]
    dsimp only [p]
    field_simp [hm_pos.ne']
  have hsplit (r : Fin m) :
      bloomScore S (insert (i, x) J) (Function.update z (i, x) r) =
        term (insert (i, x) J) (Function.update z (i, x) r) x +
          ∑ y ∈ (J.image Prod.snd).erase x, term J z y := by
    unfold bloomScore
    rw [Finset.image_insert, show insert x (J.image Prod.snd) =
        insert x ((J.image Prod.snd).erase x) by simp,
      Finset.sum_insert (Finset.notMem_erase x _)]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      simp only [term, bloomAlive_insert_of_ne hyx r, bloomRem_insert_of_ne hyx, p]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hx : x ∈ J.image Prod.snd
  · have hx_term : (∑ r : Fin m, term (insert (i, x) J) (Function.update z (i, x) r) x) =
        (m : ℝ) * term J z x := by
      simp_rw [term, bloomAlive_insert_self_iff hqJ]
      by_cases ha : bloomAlive S J z x
      · simp only [ha, and_true, ↓reduceIte, hx_sum, bloomRem_eq_succ_insert_self hqJ, pow_succ']
      · simp [ha]
    rw [hx_term, ← mul_add, show bloomScore S J z = ∑ y ∈ J.image Prod.snd, term J z y from rfl,
      ← Finset.add_sum_erase (J.image Prod.snd) (term J z) hx]
    nlinarith [show 0 ≤ p ^ k by positivity]
  · have ha : bloomAlive S J z x := fun j hj =>
      absurd (Finset.mem_image.mpr ⟨(j, x), hj, rfl⟩) hx
    have hx_term : (∑ r : Fin m, term (insert (i, x) J) (Function.update z (i, x) r) x) =
        (m : ℝ) * p ^ k := by
      simp_rw [term, bloomAlive_insert_self_iff hqJ, ha, and_true, hx_sum]
      rw [← pow_succ', ← bloomRem_eq_succ_insert_self hqJ, bloomRem_eq_k_of_notMem hx]
    rw [hx_term, Finset.erase_eq_of_notMem hx,
      show bloomScore S J z = ∑ y ∈ J.image Prod.snd, term J z y from rfl]
    linarith

private theorem uniform_inter_all_mem_le {X : Type} {k m : ℕ}
    [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m) (x : X)
    (ha : bloomAlive S J z x) :
    Pr[uniformOracle (Fin k × X) (Fin m),
        {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S}] ≤
      ((S.card : ℝ) / (m : ℝ)) ^ bloomRem J x / (m : ℝ) ^ J.card := by
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by simpa using Fintype.card_ne_zero (α := Fin m) : m ≠ 0)
  let U : Finset (Fin k × X) := (Finset.univ.filter fun i : Fin k => (i, x) ∉ J).image (·, x)
  have hU_card : U.card = bloomRem J x :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hdisj : Disjoint J U := Finset.disjoint_left.mpr fun _ hu hm =>
    let ⟨_, hi, he⟩ := Finset.mem_image.mp hm
    (Finset.mem_filter.mp hi).2 (he ▸ hu)
  let E : Fin k × X → Set (Fin m) := fun u =>
    if u ∈ J then {z u} else if u ∈ U then (S : Set (Fin m)) else Set.univ
  have hevent : {g : Fin k × X → Fin m | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S} =
      {g : Fin k × X → Fin m | ∀ u, g u ∈ E u} := by
    ext g
    refine ⟨fun ⟨hJ, hS⟩ u => ?_, fun h => ⟨fun u hu => ?_, fun i => ?_⟩⟩
    · by_cases huJ : u ∈ J
      · simp [E, huJ, hJ u huJ]
      · by_cases huU : u ∈ U
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huU
          simp [E, huJ, huU, hS i]
        · simp [E, huJ, huU]
    · simpa [E, hu] using h u
    · by_cases hix : (i, x) ∈ J
      · have hgz : g (i, x) = z (i, x) := by simpa [E, hix] using h (i, x)
        exact hgz ▸ ha i hix
      · have hU : (i, x) ∈ U := Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩, rfl⟩
        simpa [E, hix, hU] using h (i, x)
  have heq : (uniformOracle (Fin k × X) (Fin m)).toOuterMeasure
      {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S} =
      ((S.card : ℝ≥0∞) / (m : ℝ≥0∞)) ^ bloomRem J x / (m : ℝ≥0∞) ^ J.card := by
    rw [hevent, uniformOracle, ← Probability.PMF.pi_uniformOfFintype,
      Probability.PMF.toOuterMeasure_pi_forall]
    trans ∏ u : Fin k × X, if u ∈ J then (m : ℝ≥0∞)⁻¹
        else if u ∈ U then (S.card : ℝ≥0∞) / (m : ℝ≥0∞) else 1
    · refine Finset.prod_congr rfl fun u _ => ?_
      by_cases huJ : u ∈ J
      · simp [E, huJ]
      · by_cases huU : u ∈ U
        · simp only [E, huJ, huU, ↓reduceIte, Probability.PMF.toOuterMeasure_uniformOfFintype,
            Fintype.card_fin, SetLike.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter,
            div_eq_mul_inv]
        · simp only [E, huJ, huU, ↓reduceIte, Probability.PMF.toOuterMeasure_uniformOfFintype,
            Fintype.card_fin, Set.mem_univ, Finset.filter_true, Finset.card_univ,
            ENNReal.mul_inv_cancel hm_ne (ENNReal.natCast_ne_top m)]
    · rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
        show (Finset.univ.filter (· ∉ J)).filter (· ∈ U) = U from
          Finset.ext fun u => ⟨fun h => (Finset.mem_filter.mp h).2, fun hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u,
              Finset.disjoint_right.mp hdisj hu⟩, hu⟩⟩,
        hU_card, ← ENNReal.inv_pow, mul_comm, ← div_eq_mul_inv]
  exact le_of_eq <| (congrArg ENNReal.toReal heq).trans <| by simp [ENNReal.toReal_div]

private theorem cylinderAcc_fixedBloom_pure_le {X : Type} {k m : ℕ}
    [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) (D : Finset X) (J : Finset (Fin k × X)) (z : Fin k × X → Fin m)
    (x : X) (n : ℕ) :
    cylinderAcc (uniformOracle (Fin k × X) (Fin m)) J z (fixedBloomCheck S D (pure x)) ≤
      (bloomScore S J z + (n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) / (m : ℝ) ^ J.card := by
  have hzero_rhs : 0 ≤
      (bloomScore S J z + (n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) / (m : ℝ) ^ J.card :=
    div_nonneg (add_nonneg (bloomScore_nonneg S J z) (by positivity)) (by positivity)
  by_cases hxD : x ∈ D
  · refine (le_of_eq ?_).trans hzero_rhs
    exact Finset.sum_eq_zero fun g _ => by
      simp [fixedBloomCheck, hxD]
  · have hle_ev : cylinderAcc (uniformOracle (Fin k × X) (Fin m)) J z
        (fixedBloomCheck S D (pure x)) ≤
        Pr[uniformOracle (Fin k × X) (Fin m),
          {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S}] := by
      rw [Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg : ∀ u ∈ J, g u = z u
      · by_cases hS : ∀ i : Fin k, g (i, x) ∈ S
        · rw [ite_eq_left hg, ite_eq_left ⟨hg, hS⟩]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg
            (Probability.PMF.toReal_apply_le_one _ _)
        · rw [ite_eq_left hg, ite_eq_right fun h => hS h.2]
          rw [fixedBloomCheck]
          simp only [run_bind, run_mapM_query, run_pure, pure_bind, hxD, not_false_eq_true,
            true_and, ProbComp.eval_pure, PMF.pure_apply,
            List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and,
            forall_exists_index, forall_apply_eq_imp_iff, hS, decide_false,
            Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero, le_rfl]
      · rw [ite_eq_right hg, ite_eq_right fun h => hg h.1]
    by_cases ha : bloomAlive S J z x
    · refine hle_ev.trans ((uniform_inter_all_mem_le S J z x ha).trans ?_)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases hxm : x ∈ J.image Prod.snd
      · have hsingle := Finset.single_le_sum
          (f := fun y => if bloomAlive S J z y then ((S.card : ℝ) / (m : ℝ)) ^ bloomRem J y else 0)
          (fun _ _ => by
            split_ifs
            · positivity
            · exact le_rfl) hxm
        simp only [ha, ↓reduceIte] at hsingle
        unfold bloomScore
        have : 0 ≤ (n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k := by positivity
        linarith
      · rw [bloomRem_eq_k_of_notMem hxm]
        nlinarith [bloomScore_nonneg S J z,
          show 0 ≤ ((S.card : ℝ) / (m : ℝ)) ^ k by positivity, Nat.cast_nonneg (α := ℝ) n]
    · have hzero : Pr[uniformOracle (Fin k × X) (Fin m),
          {g | (∀ u ∈ J, g u = z u) ∧ ∀ i : Fin k, g (i, x) ∈ S}] = 0 := by
        rw [Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun g _ => ite_eq_right ?_
        rintro ⟨hg, hS⟩
        exact ha fun i hi => by
          rw [← hg (i, x) hi]
          exact hS i
      exact (hle_ev.trans_eq hzero).trans hzero_rhs

private theorem cylinderAcc_fixedBloomCheck_le {X : Type} {k m : ℕ}
    [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (S : Finset (Fin m)) (D : Finset X)
    {p : ProbOracleComp (fun _ : Fin k × X => Fin m) X} {t : ℕ} (hp : p.IsQueryBounded t) :
    ∀ (J : Finset (Fin k × X)) (z : Fin k × X → Fin m),
      cylinderAcc (uniformOracle (Fin k × X) (Fin m)) J z (fixedBloomCheck S D p) ≤
        (bloomScore S J z + (t + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) /
          (m : ℝ) ^ J.card := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)
  induction hp with
  | pure x n =>
    intro J z
    exact cylinderAcc_fixedBloom_pure_le S D J z x n
  | liftBind q cont n _ ih =>
    intro J z
    rw [fixedBloomCheck_bind]
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      rw [cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J z)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      rcases q with ⟨i, x⟩
      simp only [Sum.elim_inr]
      by_cases hqJ : (i, x) ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hqJ]
        refine (ih (z (i, x)) J z).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        push_cast
        have hp_nn : 0 ≤ ((S.card : ℝ) / (m : ℝ)) ^ k := by positivity
        linarith
      · rw [cylinderAcc_split_coord _ z hqJ]
        have hstep := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
          ih r (insert (i, x) J) (Function.update z (i, x) r)
        have hcard : (insert (i, x) J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
        simp_rw [hcard, ← Finset.sum_div] at hstep
        refine hstep.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hsc := sum_bloomScore_insert_le S z hqJ
        rw [pow_succ']
        have hnum : (∑ r : Fin m, bloomScore S (insert (i, x) J) (Function.update z (i, x) r)) +
            (m : ℝ) * ((n + 1 : ℝ) * ((S.card : ℝ) / (m : ℝ)) ^ k) ≤
            (m : ℝ) * (bloomScore S J z + ((n + 1 : ℕ) + 1 : ℝ) *
              ((S.card : ℝ) / (m : ℝ)) ^ k) := by
          cast_linarith
        calc _ ≤ (m : ℝ) * (bloomScore S J z + ((n + 1 : ℕ) + 1 : ℝ) *
                ((S.card : ℝ) / (m : ℝ)) ^ k) / ((m : ℝ) * (m : ℝ) ^ J.card) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = _ := by
              field_simp [hm_pos.ne']

/-- **BF-ROM Good-Salt False-Positive Bound.** For any `P`-bit-fixing oracle `O` whose fixed set
avoids all non-member coordinates `(a, i, x)` (`x not in D`) under salt `a`, every `T`-query
program `p` finds an accepted non-member under `a` with probability at most
`(T + 1) * (min 1 (D.card * k / m)) ^ k`. -/
public theorem bfrom_saltedBloom_good_salt_le {Salt X : Type} {k m P T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Nonempty (Fin m)]
    (D : Finset X) (O : BitFixingOracle (Salt × Fin k × X) (Fin m) P) {a : Salt}
    (hfa : ∀ i x, x ∉ D → (a, i, x) ∉ O.fixed)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) (hp : p.IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (bloomCheck a D p)] ≤
      (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k := by
  have hplant := congrArg (fun ν : PMF (Salt × Fin k × X → Fin m) =>
    Pr[evalAgainstOracle ν (bloomCheck a D p)]) (toPMF_bind_plantNonMembers O a D hfa).symm
  rw [hplant]
  simp only [evalAgainstOracle, pmf_norm, Function.comp_def, Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  have hinner : ∑ g : Fin k × X → Fin m, (uniformOracle (Fin k × X) (Fin m) g).toReal *
      Pr[(bloomCheck a D p).run fun u => pure (plantNonMembers a D H g u)] =
      cylinderAcc (uniformOracle (Fin k × X) (Fin m)) ∅ (fun _ => ⟨0, by
        exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)⟩)
        (fixedBloomCheck (bloomBits H a D) D
          (ProbOracleComp.simulate (nonMemberHandler a D H) p)) := by
    rw [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    exact Finset.sum_congr rfl fun g _ => by rw [run_bloomCheck_plantNonMembers]
  refine (le_of_eq hinner).trans ?_
  have hb := cylinderAcc_fixedBloomCheck_le (bloomBits H a D) D
    (isQueryBounded_simulate_nonMember a D H hp)
    ∅ (fun _ => ⟨0, by exact_mod_cast (by simpa using Fintype.card_pos (α := Fin m) : 0 < m)⟩)
  rw [bloomScore_empty, zero_add, Finset.card_empty, pow_zero, div_one] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left₀ (by positivity) (bloomBits_card_div_le_min H a D) k

/-- **BF-ROM Salted Bloom Filter False-Positive Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x Fin k x X -> Fin m`, every `T`-query adversary given a uniform salt `a` finds an accepted
non-member `x not in D` with probability at most
`P / |Salt| + (T + 1) * (min 1 (D.card * k / m)) ^ k`. -/
public theorem bfrom_saltedBloom_le {Salt X : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] {k m P T : ℕ} [Nonempty (Fin m)]
    (D : Finset X) (O : BitFixingOracle (Salt × Fin k × X) (Fin m) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X)
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedBloomExp k m D) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k := by
  have hS_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) := by exact_mod_cast Fintype.card_pos (α := Salt)
  set bound : ℝ := (T + 1 : ℝ) * (min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ))) ^ k
  have hbound_nn : 0 ≤ bound := by positivity
  have havg : (Game.succProbability (bfromGame O (saltedBloomExp k m D) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ *
        ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (bloomCheck a D (B a))] := by
    rw [Game.coe_succProbability, bfromGame, ← cylinderAcc_empty O.toPMF O.vals,
      saltedBloomExp, cylinderAcc_sample_unif_eq]
    simp_rw [cylinderAcc_empty]
  let bad : Finset Salt := O.fixed.image Prod.fst
  rw [havg]
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (bloomCheck a D (B a))]
      ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, if a ∈ bad then (1 : ℝ) else bound := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        by_cases ha : a ∈ bad
        · rw [ite_eq_left ha]
          exact Probability.PMF.toReal_apply_le_one _ _
        · rw [ite_eq_right ha]
          have hfa : ∀ i x, x ∉ D → (a, i, x) ∉ O.fixed := fun i x _ hu =>
            ha (Finset.mem_image.mpr ⟨(a, i, x), hu, rfl⟩)
          exact bfrom_saltedBloom_good_salt_le D O hfa (B a) (hB a)
    _ = (Fintype.card Salt : ℝ)⁻¹ *
          ((bad.card : ℝ) * 1 + ((Fintype.card Salt : ℝ) - (bad.card : ℝ)) * bound) := by
        rw [Fintype.sum_ite_mem_const bad (1 : ℝ) bound]
    _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ((P : ℝ) + (Fintype.card Salt : ℝ) * bound) := by
        have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans O.card_le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) bad.card]
    _ = (P : ℝ) / (Fintype.card Salt : ℝ) + bound := by
        field_simp [hS_pos.ne']

end Cslib.Crypto.AIROM.SaltedBloom
