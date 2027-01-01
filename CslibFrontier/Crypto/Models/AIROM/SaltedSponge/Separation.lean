/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Defs
public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeBasic
import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Collision
import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Preimage
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unsalted Sponge Preprocessing Attacks, Separation, and Non-Vacuity Witnesses

This module proves that salting is necessary against preprocessing adversaries for both sponge
collision resistance and sponge random-target preimage resistance:

* `unsaltedSpongeTableAdversary`: zero-query adversary for `Salt = Unit` storing colliding pairs
  for a chosen subset `K : Finset C` of initial capacities, succeeding with probability at least
  `|K| / |C|` (and probability `1` when `K = Finset.univ`).
* `unsaltedSpongePreimageAdversary`: zero-query adversary for `Salt = Unit` storing a preimage
  table `C -> R -> M` for a single-block sponge, succeeding with probability at least `1 / 2`
  (reusing `toOuterMeasure_iid_forall` and `one_sub_pow_le_half`).
* `salted_vs_unsalted_sponge_separation`: concrete separation witness on `R = C = BitString 8`,
  `M = Bool x BitString 8`, `L = 2`, `k = 0`, `S = 2304`, `T = 0` (`>= 1/2` unsalted vs `< 1/4`
  with `Salt = BitString 20`).
* Closed `private example` non-vacuity and satisfiability witnesses (including canonical `lam`-bit
  salt and capacity at `S = 0` and `S = 2 ^ lam`, edge cases `P = 0`, `T = 0`, `slack <= 0`).
-/

public section

namespace Cslib.Crypto.AIROM.SaltedSponge

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Sponge
open scoped NNReal ENNReal Probability

/-! ### Unsalted Collision Attack (`Salt = Unit`) -/

/-- Pigeonhole existence of a salted sponge collision whenever the valid message set outnumbers
the `(k + 1)`-block output space `R ^ (k + 1)`. -/
theorem exists_sponge_collision_of_card_lt {Salt R C M : Type}
    [AddGroup R] [Fintype R] [Fintype M]
    (pad : M → List R) (L k : ℕ)
    (hcard : Fintype.card R ^ (k + 1) < Fintype.card {m : M // (pad m).length ≤ L})
    (H : Salt × (R × C) → R × C) (a : Salt) (c0 : C) :
    ∃ m1 m2 : M, m1 ≠ m2 ∧ (pad m1).length ≤ L ∧ (pad m2).length ≤ L ∧
      saltedSpongeHash H a c0 pad (k + 1) m1 = saltedSpongeHash H a c0 pad (k + 1) m2 := by
  let g : {m : M // (pad m).length ≤ L} → (Fin (k + 1) → R) := fun m i =>
    (saltedSpongeHash H a c0 pad (k + 1) m.val).get
      (i.cast (length_saltedSpongeHash H a c0 pad (k + 1) m.val).symm)
  have hlt : Fintype.card (Fin (k + 1) → R) < Fintype.card {m : M // (pad m).length ≤ L} := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  obtain ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  refine ⟨m1, m2, fun h => hne (Subtype.ext h), hm1, hm2, ?_⟩
  refine List.ext_get ?_ fun i h1 h2 => ?_
  · rw [length_saltedSpongeHash, length_saltedSpongeHash]
  · have hi : i < k + 1 := by rwa [length_saltedSpongeHash] at h1
    simpa [g] using congrFun hgeq ⟨i, hi⟩

private noncomputable def collTableEmb {C M : Type} [DecidableEq C] [Fintype M]
    (K : Finset C) {S : ℕ} (hS : Fintype.card (K → M × M) ≤ 2 ^ S) :
    (K → M × M) ↪ BitString S :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

/-- Zero-query unsalted collision adversary (`Salt = Unit`) storing a colliding pair for each
initial capacity `c0` in a fixed subset `K : Finset C`. -/
noncomputable def unsaltedSpongeTableAdversary {R C M : Type}
    [AddGroup R] [DecidableEq C] [Fintype M] [Nonempty M]
    (pad : M → List R) (L k : ℕ) (K : Finset C) {S : ℕ}
    (hS : Fintype.card (K → M × M) ≤ 2 ^ S) :
    AIROMAdversary (Unit × (R × C)) (R × C) S (Unit × C) (M × M) :=
  open scoped Classical in
  let table (H : Unit × (R × C) → R × C) : K → M × M := fun c0 =>
    if h : ∃ p : M × M, p.1 ≠ p.2 ∧ (pad p.1).length ≤ L ∧ (pad p.2).length ≤ L ∧
        saltedSpongeHash H () c0.val pad (k + 1) p.1 =
          saltedSpongeHash H () c0.val pad (k + 1) p.2
    then Classical.choose h
    else (Classical.arbitrary M, Classical.arbitrary M)
  { preprocess := fun H => collTableEmb K hS (table H)
    online := fun σ c =>
      pure (if hc : c.2 ∈ K then Function.invFun (collTableEmb K hS) σ ⟨c.2, hc⟩
        else (Classical.arbitrary M, Classical.arbitrary M)) }

theorem isQueryBounded_unsaltedSpongeTableAdversary {R C M : Type}
    [AddGroup R] [DecidableEq C] [Fintype M] [Nonempty M]
    (pad : M → List R) (L k : ℕ) (K : Finset C) {S : ℕ}
    (hS : Fintype.card (K → M × M) ≤ 2 ^ S) :
    (unsaltedSpongeTableAdversary pad L k K hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Sponge Collision Break.** Without salt (`Salt = Unit`), whenever every `(H, c0)`
with `c0 in K` admits a valid collision and `|K -> M x M| <= 2 ^ S`, the zero-query
`unsaltedSpongeTableAdversary` succeeds with probability at least `|K| / |C|`. -/
theorem succProbability_unsaltedSpongeTableAdversary_ge {R C M : Type}
    [AddGroup R] [Fintype R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C]
    [Fintype M] [Nonempty M] [DecidableEq M]
    (pad : M → List R) (L k : ℕ) (K : Finset C) {S : ℕ}
    (hS : Fintype.card (K → M × M) ≤ 2 ^ S)
    (hcoll : ∀ (H : Unit × (R × C) → R × C) (c0 : C), c0 ∈ K →
      ∃ p : M × M, p.1 ≠ p.2 ∧ (pad p.1).length ≤ L ∧ (pad p.2).length ≤ L ∧
        saltedSpongeHash H () c0 pad (k + 1) p.1 = saltedSpongeHash H () c0 pad (k + 1) p.2) :
    (K.card : ℝ) / (Fintype.card C : ℝ) ≤
      (Game.succProbability (saltedSpongeCollisionGame pad L k
        (unsaltedSpongeTableAdversary pad L k K hS)) : ℝ) := by
  let A := unsaltedSpongeTableAdversary pad L k K hS
  have hinner_enn (H : Unit × (R × C) → R × C) :
      ((PMF.uniformOfFintype C).map fun c0 => decide (c0 ∈ K)) true ≤
        ProbComp.eval ((saltedSpongeCollisionExp pad L k
          (A.online (A.preprocess H))).run fun x => pure (H x)) true := by
    have hrun : ProbComp.eval ((saltedSpongeCollisionExp pad L k
          (A.online (A.preprocess H))).run fun x => pure (H x)) =
        (PMF.uniformOfFintype C).bind fun c0 =>
          ProbComp.eval ((spongeCollCheck pad L k () c0
            (A.online (A.preprocess H) ((), c0))).run fun x => pure (H x)) := by
      unfold saltedSpongeCollisionExp
      have hu : PMF.uniformOfFintype Unit = PMF.pure () := by
        ext u
        cases u
        simp [PMF.uniformOfFintype_apply]
      simp [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, hu]
    rw [hrun, PMF.map]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun c0 _ => ?_
    by_cases hc0 : c0 ∈ K
    · have hspec := Classical.choose_spec (hcoll H c0 hc0)
      have hwin : ProbComp.eval ((spongeCollCheck pad L k () c0
          (A.online (A.preprocess H) ((), c0))).run fun x => pure (H x)) = PMF.pure true := by
        dsimp only [A, unsaltedSpongeTableAdversary, spongeCollCheck]
        rw [run_bind, run_pure, pure_bind, dite_eq_left hc0,
          Function.leftInverse_invFun (collTableEmb K hS).injective]
        rw [dite_eq_left (hcoll H c0 hc0)]
        rw [ite_eq_left ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩, run_bind, run_saltedSpongeHashM,
          pure_bind, run_bind, run_saltedSpongeHashM, pure_bind, run_pure,
          decide_eq_true hspec.2.2.2, ProbComp.eval_pure]
      rw [hwin]
      simp [hc0]
    · simp [hc0]
  have hle_enn : ((PMF.uniformOfFintype C).map fun c0 => decide (c0 ∈ K)) true ≤
      saltedSpongeCollisionGame pad L k A true := by
    rw [saltedSpongeCollisionGame, airomGame,
      ← Probability.PMF.bind_apply_of_forall (uniformOracle (Unit × (R × C)) (R × C))
        (f := fun _ => (PMF.uniformOfFintype C).map fun c0 => decide (c0 ∈ K))
        (b := true) (c := ((PMF.uniformOfFintype C).map fun c0 => decide (c0 ∈ K)) true)
        (fun _ => rfl)]
    exact Probability.PMF.bind_apply_mono_on_support _ true fun H _ => hinner_enn H
  have hlhs : (((PMF.uniformOfFintype C).map fun c0 => decide (c0 ∈ K)) true).toReal =
      (K.card : ℝ) / (Fintype.card C : ℝ) := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by split_ifs <;> finiteness)]
    trans ∑ c0 : C, if c0 ∈ K then (Fintype.card C : ℝ)⁻¹ else 0
    · refine Finset.sum_congr rfl fun c0 _ => ?_
      by_cases h : c0 ∈ K <;> simp [h]
    · rw [Finset.sum_ite_const_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
        nsmul_eq_mul, div_eq_mul_inv]
  rw [Game.coe_succProbability, ← hlhs]
  ennreal_to_real using hle_enn

/-! ### Unsalted Single-Block Preimage Attack (`Salt = Unit`) -/

private noncomputable def preimageTableEmb {R C M : Type}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype M]
    {S : ℕ} (hS : Fintype.card (C → R → M) ≤ 2 ^ S) :
    (C → R → M) ↪ BitString S :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

/-- Zero-query unsalted preimage adversary (`Salt = Unit`) storing a table `C -> R -> M` mapping
each `(c0, y)` with `y` in the image of `m |-> saltedSpongeHash H () c0 pad 1 m` to a preimage. -/
noncomputable def unsaltedSpongePreimageAdversary {R C M : Type}
    [AddGroup R] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype M] [Nonempty M]
    (pad : M → List R) {S : ℕ}
    (hS : Fintype.card (C → R → M) ≤ 2 ^ S) :
    AIROMAdversary (Unit × (R × C)) (R × C) S (Unit × C × (Fin 1 → R)) M :=
  open scoped Classical in
  let table (H : Unit × (R × C) → R × C) : C → R → M := fun c0 y =>
    Function.extend (fun m : M => saltedSpongeHash H () c0 pad 1 m) id
      (fun _ => Classical.arbitrary M) [y]
  { preprocess := fun H => preimageTableEmb hS (table H)
    online := fun σ (_, c0, y) => pure (Function.invFun (preimageTableEmb hS) σ c0 (y 0)) }

theorem isQueryBounded_unsaltedSpongePreimageAdversary {R C M : Type}
    [AddGroup R] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] [Fintype M] [Nonempty M]
    (pad : M → List R) {S : ℕ} (hS : Fintype.card (C → R → M) ≤ 2 ^ S) :
    (unsaltedSpongePreimageAdversary pad hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_single_block_hit_ge_half {R C : Type}
    [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C] (c' : C) (y : R) :
    (1 / 2 : ℝ) ≤ ∑ H : Unit × (R × C) → R × C,
      (uniformOracle (Unit × (R × C)) (R × C) H).toReal *
        (if ∃ m : R, (H ((), (m, c'))).1 = y then (1 : ℝ) else 0) := by
  classical
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  let e : Fin (Fintype.card R) ↪ Unit × (R × C) :=
    ⟨fun i => ((), ((Fintype.equivFin R).symm i, c')), fun i j hij =>
      (Fintype.equivFin R).symm.injective (Prod.mk.inj (Prod.mk.inj hij).2).1⟩
  have hset : {H : Unit × (R × C) → R × C | ∀ m : R, (H ((), (m, c'))).1 ≠ y} =
      (fun H i => H (e i)) ⁻¹' {v | ∀ i, v i ∈ ({rc : R × C | rc.1 ≠ y} : Set (R × C))} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h i => h _, fun h m => by
      have hm := h (Fintype.equivFin R m)
      change (H ((), (Fintype.equivFin R).symm (Fintype.equivFin R m), c')).1 ≠ y at hm
      rwa [Equiv.symm_apply_apply] at hm⟩
  have hiid := Probability.PMF.toOuterMeasure_iid_forall
    (PMF.uniformOfFintype (R × C)) {rc : R × C | rc.1 ≠ y} (Fintype.card R)
  rw [Probability.PMF.iid_uniformOfFintype,
    ← Probability.PMF.uniformOfFintype_pi_map_comp_embedding e,
    PMF.toOuterMeasure_map_apply, ← hset] at hiid
  have hsingle : Pr[PMF.uniformOfFintype (R × C), {rc : R × C | rc.1 ≠ y}] =
      1 - 1 / (Fintype.card R : ℝ) := by
    have hfilt : (Finset.univ.filter fun rc : R × C => rc.1 ≠ y).card =
        (Fintype.card R - 1) * Fintype.card C := by
      rw [show (Finset.univ.filter fun rc : R × C => rc.1 ≠ y) =
            (Finset.univ.erase y) ×ˢ Finset.univ by
          ext ⟨r, c⟩
          simp,
        Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ y),
        Finset.card_univ, Finset.card_univ]
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_ofPred_eq, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod,
      Finset.sum_ite_const_zero, hfilt, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    field_simp [hR_pos.ne', Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := C))]
  have hsum_eq : (∑ H : Unit × (R × C) → R × C,
        (uniformOracle (Unit × (R × C)) (R × C) H).toReal *
          (if ∃ m : R, (H ((), (m, c'))).1 = y then (1 : ℝ) else 0)) =
      1 - Pr[uniformOracle (Unit × (R × C)) (R × C),
        {H | ∀ m : R, (H ((), (m, c'))).1 ≠ y}] := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    nth_rw 2 [← Probability.PMF.sum_toReal (uniformOracle (Unit × (R × C)) (R × C))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases h : ∀ m : R, (H ((), (m, c'))).1 ≠ y
    · simp [h]
    · have he := not_forall_not.mp h
      simp [h, he]
  have hhalf := one_sub_pow_le_half (𝕜 := ℝ) (p := 1 / (Fintype.card R : ℝ)) (k := Fintype.card R)
    (div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos (α := R)) hR_pos.le)
    (by rw [mul_one_div_cancel hR_pos.ne'])
  rw [hsum_eq, uniformOracle]
  ennreal_to_real at hiid
  rw [hiid, hsingle]
  linarith

private theorem spongePreimageCheck_unsalted_unit_run {R C : Type}
    [AddGroup R] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {S : ℕ} (hS : Fintype.card (C → R → R) ≤ 2 ^ S)
    (H : Unit × (R × C) → R × C) (c' : C) (y : Fin 1 → R) :
    Pr[(spongePreimageCheck (fun m : R => [m]) 1 0 () c' y
        ((unsaltedSpongePreimageAdversary (fun m : R => [m]) hS).online
          ((unsaltedSpongePreimageAdversary (fun m : R => [m]) hS).preprocess H)
          ((), c', y))).run fun x => pure (H x)] =
      if ∃ m : R, (H ((), (m, c'))).1 = y 0 then (1 : ℝ) else 0 := by
  have hhash (m : R) : saltedSpongeHash H () c' (fun r : R => [r]) 1 m =
      [(H ((), (m, c'))).1] := by
    simp [saltedSpongeHash, absorbFrom, squeeze, absorbStep]
  dsimp only [unsaltedSpongePreimageAdversary, spongePreimageCheck]
  rw [run_bind, run_pure, pure_bind, Function.leftInverse_invFun (preimageTableEmb hS).injective]
  simp only [List.length_singleton, le_refl, ↓reduceIte, run_bind, run_saltedSpongeHashM,
    pure_bind, run_pure, hhash, List.ofFn_succ, List.ofFn_zero, List.singleton_inj,
    ProbComp.eval_pure, PMF.pure_apply, Function.extend_def]
  by_cases h : ∃ m : R, (H ((), (m, c'))).1 = y 0
  · simp [h, Classical.choose_spec h]
  · simp [h, show (H ((), Classical.arbitrary R, c')).1 ≠ y 0 from fun e => h ⟨_, e⟩]

/-- **Unsalted Sponge Single-Block Preimage Break.** For the one-block padding `pad m = [m]`
(`L = 1`, `k = 0`) and `|C -> R -> R| <= 2 ^ S`, the zero-query `unsaltedSpongePreimageAdversary`
succeeds with probability at least `1 / 2` (via `toOuterMeasure_iid_forall` and
`one_sub_pow_le_half`). -/
theorem half_le_succProbability_unsaltedSpongePreimage {R C : Type}
    [AddGroup R] [Fintype R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C]
    {S : ℕ} (hS : Fintype.card (C → R → R) ≤ 2 ^ S) :
    (1 / 2 : ℝ) ≤ (Game.succProbability (saltedSpongePreimageGame (Salt := Unit)
      (fun m : R => [m]) 1 0 (unsaltedSpongePreimageAdversary (fun m : R => [m]) hS)) : ℝ) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hC_pos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  set A := unsaltedSpongePreimageAdversary (fun m : R => [m]) hS
  have hwin_eq (H : Unit × (R × C) → R × C) :
      Pr[(saltedSpongePreimageExp (fun m : R => [m]) 1 0 (A.online (A.preprocess H))).run
          fun x => pure (H x)] =
        (Fintype.card C : ℝ)⁻¹ * ∑ c' : C, (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
          if ∃ m : R, (H ((), (m, c'))).1 = r then (1 : ℝ) else 0 := by
    dsimp only [A]
    unfold saltedSpongePreimageExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      spongePreimageCheck_unsalted_unit_run hS, Fintype.card_fun, Fintype.card_fin]
    rw [show Fintype.card R ^ (0 + 1) = Fintype.card R by simp, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun c' _ => ?_)
    rw [← Finset.mul_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.funUnique (Fin 1) R)
      (fun y => if ∃ m : R, (H ((), (m, c'))).1 = y 0 then (1 : ℝ) else 0)
      (fun r => if ∃ m : R, (H ((), (m, c'))).1 = r then (1 : ℝ) else 0)
      (fun _ => rfl))
  rw [Game.coe_succProbability, saltedSpongePreimageGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [hwin_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hconst : (1 / 2 : ℝ) = (Fintype.card C : ℝ)⁻¹ * ∑ _c' : C,
      (Fintype.card R : ℝ)⁻¹ * ∑ _r : R, (1 / 2 : ℝ) := by
    simp [hC_pos.ne', hR_pos.ne']
  rw [hconst]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left
    (prob_single_block_hit_ge_half (C := C) c' r)
    (by positivity : (0 : ℝ) ≤ (Fintype.card C : ℝ)⁻¹ * (Fintype.card R : ℝ)⁻¹)

/-! ### Concrete Separation Witness -/

/-- Padding `pad (b, r) = [r, tag b]` of length `2` into `BitString 8` with nonzero final block
(satisfying `IsSpongePadding`). -/
@[expose] def sepPad (p : Bool × BitString 8) : List (BitString 8) :=
  [p.2, fun i => if p.1 then true else decide (i = 0)]

theorem isSpongePadding_sepPad : IsSpongePadding sepPad where
  ne_nil p := by simp [sepPad]
  injective := by
    rintro ⟨b1, r1⟩ ⟨b2, r2⟩ h
    simp only [sepPad, List.cons.injEq, and_true] at h
    have hb : b1 = b2 := by
      have h1 := congrFun h.2 ⟨1, by decide⟩
      cases b1 <;> cases b2 <;> simp at h1 ⊢
    exact Prod.ext hb h.1
  last_ne_zero p := by
    rcases p with ⟨b, r⟩
    intro h0
    have h := congrFun h0 ⟨0, by decide⟩
    cases b <;> simp [sepPad] at h

/-- **Salted vs. Unsalted Sponge Separation Witness.** On `R = C = BitString 8`,
`M = Bool x BitString 8`, `pad = sepPad` (`IsSpongePadding`, `L = 2`), `k = 0` (single-block
output), `S = 2304`, and `T = 0` online queries:

* Unsalted (`Salt = Unit`): there is a subset `K : Finset (BitString 8)` of size `128` and a
  zero-query adversary `unsaltedSpongeTableAdversary` achieving collision probability `>= 1 / 2`.
* Salted (`Salt = BitString 20`): every `(2304, 0)`-`AI-ROM` adversary has collision probability
  `< 1 / 4`. -/
theorem salted_vs_unsalted_sponge_separation :
    (∃ (K : Finset (BitString 8))
        (hS : Fintype.card (K → (Bool × BitString 8) × (Bool × BitString 8)) ≤ 2 ^ 2304),
      (unsaltedSpongeTableAdversary (R := BitString 8) sepPad 2 0 K hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedSpongeCollisionGame (Salt := Unit) sepPad 2 0
        (unsaltedSpongeTableAdversary sepPad 2 0 K hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 20 × (BitString 8 × BitString 8))
          (BitString 8 × BitString 8) 2304 (BitString 20 × BitString 8)
          ((Bool × BitString 8) × (Bool × BitString 8))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedSpongeCollisionGame sepPad 2 0 A) : ℝ) < 1 / 4) := by
  constructor
  · let K : Finset (BitString 8) := Finset.univ.filter fun c => c ⟨0, by decide⟩ = false
    have hKcard : K.card = 128 := by
      let e : {c : BitString 8 // c ∈ K} ≃ BitString 7 :=
        { toFun := fun c i => c.val i.succ
          invFun := fun b => ⟨Fin.cons false b, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩⟩
          left_inv := fun ⟨c, hc⟩ => Subtype.ext (funext fun i => Fin.cases
            ((Finset.mem_filter.mp hc).2).symm (fun _ => rfl) i)
          right_inv := fun _ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, BitString.card]
      norm_num
    have hS : Fintype.card (K → (Bool × BitString 8) × (Bool × BitString 8)) ≤ 2 ^ 2304 := by
      rw [Fintype.card_fun, Fintype.card_coe, hKcard, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool, BitString.card,
        show (2 * 2 ^ 8) * (2 * 2 ^ 8) = 2 ^ 18 by norm_num, ← pow_mul]
    refine ⟨K, hS, isQueryBounded_unsaltedSpongeTableAdversary sepPad 2 0 K hS, ?_⟩
    have hcoll : ∀ (H : Unit × (BitString 8 × BitString 8) → BitString 8 × BitString 8)
        (c0 : BitString 8), c0 ∈ K →
        ∃ p : (Bool × BitString 8) × (Bool × BitString 8),
          p.1 ≠ p.2 ∧ (sepPad p.1).length ≤ 2 ∧ (sepPad p.2).length ≤ 2 ∧
          saltedSpongeHash H () c0 sepPad 1 p.1 = saltedSpongeHash H () c0 sepPad 1 p.2 := by
      intro H c0 _
      have hcard : Fintype.card (BitString 8) ^ (0 + 1) <
          Fintype.card {m : Bool × BitString 8 // (sepPad m).length ≤ 2} := by
        rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun m => show (sepPad m).length ≤ 2 by
            simp [sepPad]),
          Fintype.card_prod, Fintype.card_bool, BitString.card]
        norm_num
      obtain ⟨m1, m2, hne, hl1, hl2, heq⟩ :=
        exists_sponge_collision_of_card_lt sepPad 2 0 hcard H () c0
      exact ⟨(m1, m2), hne, hl1, hl2, heq⟩
    have hge := succProbability_unsaltedSpongeTableAdversary_ge sepPad 2 0 K hS hcoll
    rw [hKcard, BitString.card] at hge
    exact le_trans (by norm_num) hge
  · intro A hA
    have h := airom_saltedSpongeCollision_le_two (L := 2) (k := 0) (P := 9236)
      isSpongePadding_sepPad.ne_nil isSpongePadding_sepPad.injective A hA 5 (by norm_num)
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
    have hRC : Fintype.card (BitString 8) = 2 ^ 8 := BitString.card
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hRC, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-Vacuity and Satisfiability Witnesses -/

/-- `BF-ROM` collision non-vacuity at `P = 0, T = 0`. -/
private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => (0, 0) } :
        BitFixingOracle (BitString 8 × (BitString 8 × BitString 8))
          (BitString 8 × BitString 8) 0)
      (saltedSpongeCollisionExp sepPad 2 0)
      fun _ => pure ((false, 0), (true, 0))) : ℝ) ≤ 1 / 16 := by
  have h := bfrom_saltedSpongeCollision_le (Salt := BitString 8) (R := BitString 8)
    (C := BitString 8) (L := 2) (P := 0) (k := 0) (pad := sepPad)
    ({ fixed := ∅, card_le := by simp, vals := fun _ => (0, 0) })
    isSpongePadding_sepPad.ne_nil isSpongePadding_sepPad.injective
    (fun _ => pure ((false, 0), (true, 0))) (fun _ => .pure _ 0)
  simp only [BitString.card] at h
  exact h.trans (by norm_num)

/-- `AI-ROM` collision non-vacuity with negative `slack` (no `0 < slack` hypothesis needed). -/
private example
    (A : AIROMAdversary (BitString 8 × (BitString 8 × BitString 8))
      (BitString 8 × BitString 8) 4 (BitString 8 × BitString 8)
      ((Bool × BitString 8) × (Bool × BitString 8)))
    (hA : A.IsQueryBounded 0) :
    (Game.succProbability (saltedSpongeCollisionGame sepPad 2 0 A) : ℝ) ≤
      2 * (((5 : ℕ) : ℝ) * (12 : ℝ) / ((Fintype.card (BitString 8) : ℝ) *
              (Fintype.card (BitString 8) : ℝ)) +
            ((12 : ℕ) : ℝ) / (2 * (Fintype.card (BitString 8) : ℝ)) +
            ((20 : ℕ) : ℝ) / (2 * (Fintype.card (BitString 8) : ℝ))) +
        (2 : ℝ) ^ (-(-1 : ℝ)) :=
  airom_saltedSpongeCollision_le_two (P := 12)
    isSpongePadding_sepPad.ne_nil isSpongePadding_sepPad.injective A hA (-1) (by norm_num)

/-- Asymptotic satisfiability witness at canonical `lam`-bit salt, rate, and capacity for
both `S lam = 0` and `S lam = 2 ^ lam`. -/
private example :
    let pad (lam : ℕ) (m : BitString lam) : List (BitString lam) := [m]
    (∀ A : ∀ lam, AIROMAdversary (BitString lam × (BitString lam × BitString lam))
        (BitString lam × BitString lam) 0 (BitString lam × BitString lam)
        (BitString lam × BitString lam),
      (∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam) →
      Negligible (fun lam =>
        Game.succProbability (saltedSpongeCollisionGame (pad lam) 1 0 (A lam)))) ∧
    (∀ A : ∀ lam, AIROMAdversary (BitString lam × (BitString lam × BitString lam))
        (BitString lam × BitString lam) (2 ^ lam) (BitString lam × BitString lam)
        (BitString lam × BitString lam),
      (∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam) →
      Negligible (fun lam =>
        Game.succProbability (saltedSpongeCollisionGame (pad lam) 1 0 (A lam)))) := by
  intro pad
  have hne : ∀ᶠ lam in Filter.atTop, ∀ m, pad lam m ≠ [] :=
    Filter.Eventually.of_forall fun _ _ => by simp [pad]
  have hinj : ∀ᶠ lam in Filter.atTop, Function.Injective (pad lam) :=
    Filter.Eventually.of_forall fun _ _ _ h => by simpa [pad] using h
  have hcard : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (BitString lam) :=
    Filter.Eventually.of_forall fun lam => by simp
  refine ⟨fun A hA => negligible_airom_saltedSpongeCollision pad hne hinj
      PolynomiallyBounded.id (PolynomiallyBounded.const 1) hcard hcard
      (Filter.Eventually.of_forall fun _ => by simp) A hA,
    fun A hA => negligible_airom_saltedSpongeCollision pad hne hinj
      PolynomiallyBounded.id (PolynomiallyBounded.const 1) hcard hcard
      (Filter.Eventually.of_forall fun lam => by simp) A hA⟩

/-- Asymptotic preimage satisfiability witness at canonical `lam`-bit salt, rate, and capacity
with `S lam = 2 ^ lam`. -/
private example :
    let pad (lam : ℕ) (m : BitString lam) : List (BitString lam) := [m]
    ∀ A : ∀ lam, AIROMAdversary (BitString lam × (BitString lam × BitString lam))
        (BitString lam × BitString lam) (2 ^ lam)
        (BitString lam × BitString lam × (Fin 1 → BitString lam)) (BitString lam),
      (∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded lam) →
      Negligible (fun lam =>
        Game.succProbability (saltedSpongePreimageGame (pad lam) 1 0 (A lam))) := by
  intro pad A hA
  have hcard : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (BitString lam) :=
    Filter.Eventually.of_forall fun lam => by simp
  exact negligible_airom_saltedSpongePreimage pad
    (Filter.Eventually.of_forall fun _ _ => by simp [pad]) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hcard
    (Filter.Eventually.of_forall fun lam => by simp) A hA

end Cslib.Crypto.AIROM.SaltedSponge
