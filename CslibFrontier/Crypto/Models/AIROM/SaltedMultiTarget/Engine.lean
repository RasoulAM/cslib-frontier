/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Foundations.Data.Finset.ScalarSum
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Internal `BF-ROM` Engine for Salted Multi-Target Preimage and OWF Inversion

Internal proof machinery privately imported by
`CslibFrontier.Crypto.Models.AIROM.SaltedMultiTarget`.

Public interface (`Cslib.Crypto.AIROM.SaltedMultiTarget.Internal`):
* `hitTargetVecProg`, `hitTargetVec_unfixed_le`: unfixed-salt target-hitting bound
  `m * (T + 1) / |R|` (proved via private cylinder target-set induction).
* `avg_over_salts_le`: salt-averaging lemma.
* `hitInputProg`, `hitInputProg_avg_le`, `hitTargetVec_splice_bound`: input-hitting monitor
  and cyclic slice-shift averaging (proved via private oracle splicing, slice-permutation
  invariance, and `ZMod (Fintype.card X)` cyclic shift averaging).
-/

namespace Cslib.Crypto.AIROM.SaltedMultiTarget.Internal

open Cslib.Crypto.AIROM Cslib.Probability Cslib.ProbOracleComp
open Cslib.ForMathlib.Finset (sum_mul_scalar_sum_comm inv_mul_sum_fin_le)
open scoped NNReal ENNReal Probability

section Helpers

open Finset Function
open PFunctor.FreeM (liftBind)

variable {K X R : Type} [Fintype K] [DecidableEq K]
variable [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]

/-- Execute a multi-target solver `p` and verify its output `(i, x)` against `H (a, x) = y i`. -/
@[expose] public noncomputable def hitTargetVecProg {m : ℕ} (a : K) (y : Fin m → R)
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let ix ← p
  let r ← ProbOracleComp.query (a, ix.2)
  return decide (r = y ix.1)

omit [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R]
  [Nonempty R] in
private theorem hitTargetVecProg_bind {m : ℕ} {α : Type} (a : K) (y : Fin m → R)
    (p : ProbOracleComp (fun _ : K × X => R) α)
    (cont : α → ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    hitTargetVecProg a y (p >>= cont) = p >>= fun v => hitTargetVecProg a y (cont v) := by
  simp [hitTargetVecProg, bind_assoc]

/-- **Cylinder Target-Set Induction.** For an unfixed salt `a`, any `k`-query algorithm hits one
of `m` targets `y` on slice `a` with cylinder acceptance mass at most
`(|image y| * (k + 1) / |R|) * (1 / |R| ^ |J|)`. -/
private theorem cylinderAcc_hitTargetVec_le {P m : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed) (y : Fin m → R)
    {p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ (J : Finset (K × X)), Disjoint J O.fixed → ∀ (z : K × X → R),
      (∀ x : X, (a, x) ∈ J → z (a, x) ∉ Finset.univ.image y) →
      cylinderAcc O.toPMF J z (hitTargetVecProg a y p) ≤
        (((Finset.univ.image y).card * (k + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  set Y := univ.image y
  let cR : ℝ := Fintype.card R
  induction hp with
  | pure ix n =>
    intro J hJI z hyJ
    have hmemY : y ix.1 ∈ Y := mem_image_of_mem y (mem_univ _)
    change cylinderAcc O.toPMF J z
      (OracleComp.query (Sum.inr (a, ix.2)) >>= fun r => pure (decide (r = y ix.1))) ≤ _
    by_cases hxJ : (a, ix.2) ∈ J
    · have hne : z (a, ix.2) ≠ y ix.1 := fun h => hyJ ix.2 hxJ (h ▸ hmemY)
      rw [cylinderAcc_query_inr_mem O.toPMF z hxJ, decide_eq_false hne, cylinderAcc_pure_false]
      positivity
    · rw [cylinderAcc_split_coord O.toPMF z hxJ, sum_eq_single (y ix.1) (fun r _ hne => by
          rw [decide_eq_false hne, cylinderAcc_pure_false]) fun h => absurd (mem_univ _) h,
        decide_eq_true rfl, cylinderAcc_pure_true,
        O.toPMF_cylinder_toReal (disjoint_insert_left.mpr ⟨ha ix.2, hJI⟩),
        card_insert_of_notMem hxJ]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.mul_pos (card_pos.mpr ⟨_, hmemY⟩) (Nat.succ_pos n)) (by positivity)
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    rw [hitTargetVecProg_bind]
    cases q with
    | inl c =>
      rw [cylinderAcc_query_inl, Sum.elim_inl, add_zero]
      exact inv_mul_sum_fin_le c _ fun i => ih i J hJI z hyJ
    | inr q =>
      simp only [Sum.elim_inr]
      have hstep : ((Y.card * (n + 1) : ℕ) : ℝ) / cR ^ (J.card + 1) ≤
          ((Y.card * (n + 1 + 1) : ℕ) : ℝ) / cR ^ (J.card + 1) := div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.mul_le_mul_left Y.card (Nat.le_succ (n + 1))) (by positivity)
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z (O.mem_support_toPMF_iff · |>.mp) hqI]
        exact (ih (O.vals q) J hJI z hyJ).trans hstep
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
          exact (ih (z q) J hJI z hyJ).trans hstep
        · have hJI' := disjoint_insert_left.mpr ⟨hqI, hJI⟩
          have hcard' := card_insert_of_notMem hqJ
          let B : ℝ := ((Y.card * (n + 1) : ℕ) : ℝ) / cR ^ (J.card + 2)
          rw [cylinderAcc_split_coord O.toPMF z hqJ fun r => hitTargetVecProg a y (cont r)]
          refine (sum_le_sum (g := fun r => (if r ∈ Y then 1 / cR ^ (J.card + 1) else 0) + B)
            fun r _ => by
              by_cases hr : r ∈ Y
              · have hle := (cylinderAcc_le_cylinder O.toPMF (insert q J) (update z q r)
                  (hitTargetVecProg a y (cont r))).trans_eq (O.toPMF_cylinder_toReal hJI' _)
                simpa [hr, cR, hcard'] using hle.trans (le_add_of_nonneg_right (by positivity))
              · simpa [hr, B, cR, hcard'] using ih r (insert q J) hJI' (update z q r) fun x hx =>
                  (mem_insert.mp hx).elim (fun h => by simpa [h] using hr) fun hxJ => by
                    simpa [show (a, x) ≠ q from fun h => hqJ (h ▸ hxJ)] using hyJ x hxJ).trans_eq ?_
          simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul,
            B, cR, pow_succ (Fintype.card R : ℝ) (J.card + 1)]
          push_cast
          field_simp
          ring

/-- Unfixed-salt target-hitting upper bound `m * (T + 1) / |R|`. -/
public theorem hitTargetVec_unfixed_le {P m T : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed) (y : Fin m → R)
    {p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)} (hp : p.IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (hitTargetVecProg a y p)] ≤
      ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _
    (by simpa [card_univ] using card_image_le (s := univ) (f := y)))) (by positivity)).trans'
    (by simpa only [cylinderAcc_empty, card_empty, zero_add, pow_one] using
      (cylinderAcc_hitTargetVec_le O ha y hp ∅ (disjoint_empty_left _) O.vals
        fun _ hx => absurd hx (notMem_empty _)))

omit [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] in
/-- Average a bounded quantity over uniform salts, charging `1` on fixed salts and `B` off them. -/
public theorem avg_over_salts_le [Nonempty K] {P : ℕ} (O : BitFixingOracle (K × X) R P)
    (f : K → ℝ) {B : ℝ} (hB : 0 ≤ B) (hf1 : ∀ a, f a ≤ 1)
    (hfB : ∀ a, (∀ x : X, (a, x) ∉ O.fixed) → f a ≤ B) :
    (Fintype.card K : ℝ)⁻¹ * ∑ a : K, f a ≤ (P : ℝ) / (Fintype.card K : ℝ) + B := by
  classical
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  let fixedSalts : Finset K := O.fixed.image Prod.fst
  calc _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ a : K, ((if a ∈ fixedSalts then (1 : ℝ) else 0) + B) := by
        gcongr with a
        by_cases ha : a ∈ fixedSalts
        · rw [ite_eq_left ha]
          exact (hf1 a).trans (le_add_of_nonneg_right hB)
        · rw [ite_eq_right ha, zero_add]
          exact hfB a fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩)
    _ = (fixedSalts.card : ℝ) / (Fintype.card K : ℝ) + B := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    _ ≤ (P : ℝ) / (Fintype.card K : ℝ) + B := by
        gcongr
        exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le

/-! ### Splicing, Slice Permutations, and Input-Hitting Bounds -/

/-- Splice two oracles: take `H1` on `{(a, x) | x in S}` and `H2` everywhere else. -/
private def spliceOracle (a : K) (S : Finset X) (H₁ H₂ : K × X → R) : K × X → R :=
  fun q => if q.1 = a ∧ q.2 ∈ S then H₁ q else H₂ q

omit [DecidableEq R] in
/-- Splicing two independent draws from `O.toPMF` along any slice subset preserves `O.toPMF`. -/
private theorem toPMF_splice_eq {P : ℕ} (O : BitFixingOracle (K × X) R P) (a : K) (S : Finset X) :
    (O.toPMF.bind fun H₁ => O.toPMF.map fun H₂ => spliceOracle a S H₁ H₂) = O.toPMF := by
  rw [O.toPMF_eq_pi]
  exact Probability.PMF.pi_splice_eq (fun q : K × X => q.1 = a ∧ q.2 ∈ S) _

/-- Permute the `X`-coordinates of slice `a` inside an oracle `K x X -> R`. -/
private def permSlice (a : K) (π : Equiv.Perm X) : (K × X → R) ≃ (K × X → R) where
  toFun H q := if q.1 = a then H (a, π q.2) else H q
  invFun H q := if q.1 = a then H (a, π.symm q.2) else H q
  left_inv H := funext fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk]
  right_inv H := funext fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk]

omit [DecidableEq R] in
private theorem toPMF_apply_permSlice {P : ℕ} (O : BitFixingOracle (K × X) R P) {a : K}
    (ha : ∀ x : X, (a, x) ∉ O.fixed) (π : Equiv.Perm X) (H : K × X → R) :
    O.toPMF (permSlice a π H) = O.toPMF H := by
  let qEquiv : (K × X) ≃ (K × X) :=
    { toFun := fun q => if q.1 = a then (a, π q.2) else q
      invFun := fun q => if q.1 = a then (a, π.symm q.2) else q
      left_inv := fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk]
      right_inv := fun ⟨k, x⟩ => by by_cases hk : k = a <;> simp [hk] }
  rw [O.toPMF_eq_pi]
  simp only [Probability.PMF.pi_apply]
  refine Fintype.prod_equiv qEquiv _ _ fun ⟨k, x⟩ => ?_
  by_cases hk : k = a
  · subst hk
    simp [qEquiv, permSlice, ha]
  · simp [qEquiv, permSlice, hk]

/-- Execute `p` while intercepting any query `(a, x)` with `x in S` by returning `onHit`, and
finishing with `onDone ix` on the final output `ix`. -/
private noncomputable def guardInputProg {m : ℕ} (a : K) (S : Finset X) (onHit : Bool)
    (onDone : Fin m × X → ProbOracleComp (fun _ : K × X => R) Bool) :
    ProbOracleComp (fun _ : K × X => R) (Fin m × X) → ProbOracleComp (fun _ : K × X => R) Bool
  | .pure ix => onDone ix
  | .liftBind (.inl c) cont => .liftBind (.inl c) fun r => guardInputProg a S onHit onDone (cont r)
  | .liftBind (.inr q) cont =>
      if q.1 = a ∧ q.2 ∈ S then pure onHit
      else .liftBind (.inr q) fun r => guardInputProg a S onHit onDone (cont r)

/-- Monitor whether a program queries `(a, x)` with `x in S` or outputs `ix.2 in S`. -/
public noncomputable def hitInputProg {m : ℕ} (a : K) (S : Finset X)
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool :=
  guardInputProg a S true (fun ix => pure (decide (ix.2 ∈ S))) p

/-- Run `hitTargetVecProg a y p` while aborting with `false` on any query or output in `S`. -/
private noncomputable def avoidInputHitTargetProg {m : ℕ} (a : K) (S : Finset X) (y : Fin m → R)
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    ProbOracleComp (fun _ : K × X => R) Bool :=
  guardInputProg a S false (fun ix =>
    if ix.2 ∈ S then pure false
    else do let r ← ProbOracleComp.query (a, ix.2); return decide (r = y ix.1)) p

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] [DecidableEq R] in
private theorem run_guardInputProg_splice {m : ℕ} (a : K) (S : Finset X) (onHit : Bool)
    (onDone : Fin m × X → ProbOracleComp (fun _ : K × X => R) Bool) (H₁ H₂ : K × X → R)
    (hDone : ∀ ix, (onDone ix).run (fun q => pure (spliceOracle a S H₁ H₂ q)) =
      (onDone ix).run (fun q => pure (H₂ q)))
    (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    (guardInputProg a S onHit onDone p).run (fun q => pure (spliceOracle a S H₁ H₂ q)) =
      (guardInputProg a S onHit onDone p).run (fun q => pure (H₂ q)) := by
  induction p with
  | pure ix => exact hDone ix
  | liftBind q cont ih =>
    cases q with
    | inl c => exact congrArg (ProbComp.unifFin c >>= ·) (funext ih)
    | inr q =>
      simp only [guardInputProg]
      split_ifs with hq
      · rfl
      · change pure (spliceOracle a S H₁ H₂ q) >>= _ = pure (H₂ q) >>= _
        simp only [spliceOracle, ite_eq_right hq, pure_bind]
        exact ih (H₂ q)

omit [Fintype K] [Fintype X] [Fintype R] [Nonempty R] in
/-- Bad-event / good-event split for `hitTargetVecProg` against an input set `S`. -/
private theorem prob_hitTargetVec_split {m : ℕ} (a : K) (S : Finset X) (y : Fin m → R)
    (H : K × X → R) (p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)) :
    Pr[(hitTargetVecProg a y p).run fun q => pure (H q)] ≤
      Pr[(hitInputProg a S p).run fun q => pure (H q)] +
        Pr[(avoidInputHitTargetProg a S y p).run fun q => pure (H q)] ∧
    Pr[(avoidInputHitTargetProg a S y p).run fun q => pure (H q)] ≤
      Pr[(hitTargetVecProg a y p).run fun q => pure (H q)] := by
  induction p with
  | pure ix =>
    simp only [hitTargetVecProg, hitInputProg, avoidInputHitTargetProg, guardInputProg]
    by_cases hx : ix.2 ∈ S
    · simp only [hx, decide_true, ite_true, run_pure, ProbComp.eval_pure, PMF.pure_apply,
        Bool.true_eq_false, ite_false, ENNReal.toReal_one, ENNReal.toReal_zero, add_zero]
      exact ⟨Probability.PMF.toReal_apply_le_one _ _, ENNReal.toReal_nonneg⟩
    · simp [hx, run_query, run_pure, ProbComp.eval_pure]
  | liftBind q cont ih =>
    cases q with
    | inl c =>
      simp only [hitInputProg, avoidInputHitTargetProg, guardInputProg]
      rw [show hitTargetVecProg a y (PFunctor.FreeM.liftBind (Sum.inl c) cont) =
          OracleComp.query (Sum.inl c) >>= fun r => hitTargetVecProg a y (cont r) from rfl,
        show PFunctor.FreeM.liftBind (Sum.inl c) (fun r => guardInputProg a S true
            (fun ix => pure (decide (ix.2 ∈ S))) (cont r)) =
          OracleComp.query (Sum.inl c) >>= fun r => guardInputProg a S true
            (fun ix => pure (decide (ix.2 ∈ S))) (cont r) from rfl,
        show PFunctor.FreeM.liftBind (Sum.inl c) (fun r => guardInputProg a S false _ (cont r)) =
          OracleComp.query (Sum.inl c) >>= fun r =>
            guardInputProg a S false _ (cont r) from rfl,
        prob_run_query_inl, prob_run_query_inl, prob_run_query_inl,
        ← mul_add, ← Finset.sum_add_distrib]
      exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (ih r).1) (by positivity),
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (ih r).2) (by positivity)⟩
    | inr q =>
      simp only [hitInputProg, avoidInputHitTargetProg, guardInputProg]
      split_ifs with hq
      · simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false,
          ENNReal.toReal_one, ENNReal.toReal_zero, add_zero]
        exact ⟨Probability.PMF.toReal_apply_le_one _ _, ENNReal.toReal_nonneg⟩
      · rw [show hitTargetVecProg a y (PFunctor.FreeM.liftBind (Sum.inr q) cont) =
            OracleComp.query (Sum.inr q) >>= fun r => hitTargetVecProg a y (cont r) from rfl,
          show PFunctor.FreeM.liftBind (Sum.inr q) (fun r => guardInputProg a S true
              (fun ix => pure (decide (ix.2 ∈ S))) (cont r)) =
            OracleComp.query (Sum.inr q) >>= fun r => guardInputProg a S true
              (fun ix => pure (decide (ix.2 ∈ S))) (cont r) from rfl,
          show PFunctor.FreeM.liftBind (Sum.inr q) (fun r => guardInputProg a S false _ (cont r)) =
            OracleComp.query (Sum.inr q) >>= fun r =>
              guardInputProg a S false _ (cont r) from rfl,
          prob_run_query_inr, prob_run_query_inr, prob_run_query_inr]
        exact ih (H q)

/-- Cyclic shift permutation on a finite nonempty type `X` via `ZMod (Fintype.card X)`. -/
private noncomputable def shiftPerm [Nonempty X] (d : ZMod (Fintype.card X)) : Equiv.Perm X :=
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  let e : X ≃ ZMod (Fintype.card X) := (Fintype.equivFin X).trans (ZMod.finEquiv _).toEquiv
  (e.trans (Equiv.addRight d)).trans e.symm

omit [Fintype K] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] in
private theorem shiftPerm_zero_symm [Nonempty X] : (shiftPerm (X := X) 0).symm = Equiv.refl X :=
  Equiv.ext fun x => by
    simp only [shiftPerm, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.addRight_zero,
      Equiv.refl_apply, show (Equiv.symm (1 : Equiv.Perm (ZMod (Fintype.card X)))) = 1 from rfl,
      Equiv.Perm.coe_one, id_eq, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe,
      Equiv.symm_apply_apply]

omit [Fintype K] [Fintype R] [Nonempty R] [DecidableEq R] in
/-- For fixed `x : X` and `S : Finset X`, `x in S.image (shiftPerm d).symm` for `|S|` shifts `d`. -/
private theorem sum_ite_mem_shiftPerm_image [Nonempty X] (S : Finset X) (x : X) :
    ∑ d : ZMod (Fintype.card X),
      (if x ∈ S.image (shiftPerm d).symm then (1 : ℝ) else 0) = (S.card : ℝ) := by
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  let e : X ≃ ZMod (Fintype.card X) := (Fintype.equivFin X).trans (ZMod.finEquiv _).toEquiv
  have hmem (d : ZMod (Fintype.card X)) :
      x ∈ S.image (shiftPerm d).symm ↔ ((Equiv.addLeft (e x)).trans e.symm) d ∈ S := by
    simp only [Finset.mem_image, Equiv.symm_apply_eq, exists_eq_right, shiftPerm, e,
      Equiv.trans_apply]
    change e.symm (e x + d) ∈ S ↔ e.symm (e x + d) ∈ S
    rfl
  simp_rw [hmem]
  rw [Fintype.sum_equiv ((Equiv.addLeft (e x)).trans e.symm) _
    (fun y => if y ∈ S then (1 : ℝ) else 0) fun _ => rfl]
  simp

omit [Fintype K] [Fintype R] [Nonempty R] [DecidableEq R] in
/-- Summing `hitInputProg` over all cyclic shifts of `X` yields at most `|S| * (k + 1)`. -/
private theorem sum_shift_hitInputProg_le [Nonempty X] {m k : ℕ} (a : K) (S : Finset X)
    (H : K × X → R) {p : ProbOracleComp (fun _ : K × X => R) (Fin m × X)}
    (hp : p.IsQueryBounded k) :
    ∑ d : ZMod (Fintype.card X),
      Pr[(hitInputProg a (S.image (shiftPerm d).symm) p).run fun q => pure (H q)] ≤
      ((S.card * (k + 1) : ℕ) : ℝ) := by
  induction hp with
  | pure ix n =>
    refine ((sum_congr rfl fun d _ => by
      change Pr[(hitInputProg a _ (PFunctor.FreeM.pure ix)).run _] = _
      by_cases h : ix.2 ∈ S.image (shiftPerm d).symm <;> simp [hitInputProg, guardInputProg, h]
      ).trans (sum_ite_mem_shiftPerm_image S ix.2)).trans_le ?_
    exact_mod_cast Nat.le_mul_of_pos_right S.card (Nat.succ_pos n)
  | liftBind q cont n _ ih =>
    cases q with
    | inl c =>
      simp only [Sum.elim_inl, add_zero]
      change ∑ d, Pr[run (OracleComp.query (Sum.inl c) >>= fun r =>
        hitInputProg a _ (cont r)) _] ≤ _
      rw [sum_congr rfl fun d _ => prob_run_query_inl c _ H, ← mul_sum, sum_comm]
      exact inv_mul_sum_fin_le c _ ih
    | inr q =>
      simp only [Sum.elim_inr]
      refine (sum_le_sum fun d _ => show
        Pr[(hitInputProg a (S.image (shiftPerm d).symm) (liftBind (Sum.inr q) cont)).run _] ≤
        (if q.2 ∈ S.image (shiftPerm d).symm then 1 else 0) +
          Pr[(hitInputProg a (S.image (shiftPerm d).symm) (cont (H q))).run _] by
        simp only [hitInputProg, guardInputProg]
        split_ifs with h1 h2
        · simp
        · exact absurd h1.2 h2
        · exact (prob_run_query_inr q _ H).trans_le (le_add_of_nonneg_left zero_le_one)
        · rw [show liftBind (Sum.inr q) (fun r => guardInputProg a (S.image (shiftPerm d).symm)
              true (fun ix => pure (decide (ix.2 ∈ S.image (shiftPerm d).symm))) (cont r)) =
            OracleComp.query (Sum.inr q) >>= fun r => guardInputProg a (S.image (shiftPerm d).symm)
              true (fun ix => pure (decide (ix.2 ∈ S.image (shiftPerm d).symm))) (cont r) from rfl,
            prob_run_query_inr, zero_add]).trans ?_
      rw [sum_add_distrib, sum_ite_mem_shiftPerm_image]
      have hih := ih (H q)
      cast_linarith

omit [DecidableEq R] in
/-- Simultaneous cyclic shift of `xs` and slice `a` preserves the joint expectation over
`(xs, H1, H2)`. -/
private theorem sum_hitInputProg_shift_eq [Nonempty X] {P m : ℕ}
    (O : BitFixingOracle (K × X) R P) {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (d : ZMod (Fintype.card X)) :
    (∑ xs : Fin m → X, ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
      ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
        Pr[(hitInputProg a (Finset.univ.image xs)
          (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)]) =
    ∑ xs : Fin m → X, ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
      ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
        Pr[(hitInputProg a ((Finset.univ.image xs).image (shiftPerm d).symm)
          (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)] := by
  classical
  let xsEquiv : (Fin m → X) ≃ (Fin m → X) := Equiv.piCongrRight fun _ => (shiftPerm d).symm
  refine (Fintype.sum_equiv xsEquiv _ _ fun xs =>
    Fintype.sum_equiv (permSlice a (shiftPerm d)) _ _ fun H₁ => ?_).symm
  have hy : (fun i => permSlice a (shiftPerm d) H₁ (a, xsEquiv xs i)) =
      (fun i => H₁ (a, xs i)) := funext fun i => by simp [permSlice, xsEquiv]
  have hImg : Finset.univ.image (xsEquiv xs) =
      (Finset.univ.image xs).image (shiftPerm d).symm := by ext x; simp [xsEquiv]
  rw [toPMF_apply_permSlice O ha (shiftPerm d) H₁, hy, hImg]

omit [DecidableEq R] in
/-- On an unfixed salt `a`, averaging over uniform `xs : Fin m -> X` and independent
`H1, H2 <- O.toPMF`, any `T`-query algorithm receiving `y i := H1 (a, xs i)` hits
`Finset.univ.image xs` on `H2` with probability at most `m * (T + 1) / |X|`. -/
public theorem hitInputProg_avg_le [Nonempty X] {P m T : ℕ}
    (O : BitFixingOracle (K × X) R P) {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card (Fin m → X) : ℝ)⁻¹ * ∑ xs : Fin m → X,
      ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
        ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
          Pr[(hitInputProg a (Finset.univ.image xs) (B (a, fun i => H₁ (a, xs i)))).run
            fun q => pure (H₂ q)] ≤
      ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  classical
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  let cX : ℝ := Fintype.card X
  let cMX : ℝ := Fintype.card (Fin m → X)
  let F (d : ZMod (Fintype.card X)) (xs : Fin m → X) (H₁ H₂ : K × X → R) :=
    Pr[(hitInputProg a ((univ.image xs).image (shiftPerm d).symm)
      (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)]
  have hF0 xs H₁ H₂ : F 0 xs H₁ H₂ = Pr[(hitInputProg a (univ.image xs)
      (B (a, fun i => H₁ (a, xs i)))).run fun q => pure (H₂ q)] := by simp [F, shiftPerm_zero_symm]
  simp_rw [← hF0]
  calc _ = cX⁻¹ * ∑ d : ZMod (Fintype.card X), cMX⁻¹ * ∑ xs, ∑ H₁, (O.toPMF H₁).toReal *
            ∑ H₂, (O.toPMF H₂).toReal * F d xs H₁ H₂ := by
          rw [sum_congr rfl fun d _ => congrArg (cMX⁻¹ * ·)
            (by simpa only [← hF0] using (sum_hitInputProg_shift_eq O ha B d).symm),
            sum_const, card_univ, nsmul_eq_mul, ZMod.card, ← mul_assoc,
            inv_mul_cancel₀ (by positivity : cX ≠ 0), one_mul]
    _ = cMX⁻¹ * ∑ xs, ∑ H₁, (O.toPMF H₁).toReal *
          ∑ H₂, (O.toPMF H₂).toReal * (cX⁻¹ * ∑ d, F d xs H₁ H₂) := by
          rw [← mul_sum, sum_comm, mul_left_comm, mul_sum]
          refine congrArg _ (sum_congr rfl fun xs _ => ?_)
          rw [← sum_mul_scalar_sum_comm]
          exact sum_congr rfl fun H₁ _ => congrArg _ (sum_mul_scalar_sum_comm ..).symm
    _ ≤ cMX⁻¹ * ∑ _xs : Fin m → X, ∑ H₁, (O.toPMF H₁).toReal *
          ∑ H₂, (O.toPMF H₂).toReal * (cX⁻¹ * ((m * (T + 1) : ℕ) : ℝ)) := by
          gcongr with xs _ H₁ _ H₂ _
          exact (sum_shift_hitInputProg_le a (univ.image xs) H₂ (hB _)).trans (by
            exact_mod_cast Nat.mul_le_mul_right _
              (by simpa [card_univ] using card_image_le (s := univ) (f := xs)))
    _ = ((m * (T + 1) : ℕ) : ℝ) / cX := by
          simp only [← sum_mul, Probability.PMF.sum_toReal, one_mul, sum_const, card_univ,
            nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div, div_self (by positivity : cMX ≠ 0), cMX]

/-- Per-tuple splicing decomposition on an unfixed salt `a`. -/
public theorem hitTargetVec_splice_bound {P m T : ℕ} (O : BitFixingOracle (K × X) R P)
    {a : K} (ha : ∀ x : X, (a, x) ∉ O.fixed) (xs : Fin m → X)
    (B : K × (Fin m → R) → ProbOracleComp (fun _ : K × X => R) (Fin m × X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ H : K × X → R, (O.toPMF H).toReal *
      Pr[(hitTargetVecProg a (fun i => H (a, xs i)) (B (a, fun i => H (a, xs i)))).run
        fun q => pure (H q)]) ≤
    (∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
      ∑ H₂ : K × X → R, (O.toPMF H₂).toReal *
        Pr[(hitInputProg a (Finset.univ.image xs) (B (a, fun i => H₁ (a, xs i)))).run
          fun q => pure (H₂ q)]) +
    ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  let S := Finset.univ.image xs
  let tgt (H : K × X → R) : Fin m → R := fun i => H (a, xs i)
  let hit (H₁ H₂ : K × X → R) : ℝ := Pr[(hitInputProg a S (B (a, tgt H₁))).run fun q => pure (H₂ q)]
  let av (H₁ H₂ : K × X → R) : ℝ :=
    Pr[(avoidInputHitTargetProg a S (tgt H₁) (B (a, tgt H₁))).run fun q => pure (H₂ q)]
  have hsp := congrArg (fun ν : PMF (K × X → R) =>
    Pr[ν.bind fun H => ProbComp.eval
      ((hitTargetVecProg a (tgt H) (B (a, tgt H))).run fun q => pure (H q))])
    (toPMF_splice_eq O a S).symm
  simp only [pmf_norm, Probability.PMF.bind_apply_toReal] at hsp
  have hsp_y (H₁ H₂ : K × X → R) : tgt (spliceOracle a S H₁ H₂) = tgt H₁ :=
    funext fun i => by
      simp only [tgt, spliceOracle, S, Finset.mem_image, Finset.mem_univ, true_and]
      exact ite_eq_left ⟨i, rfl⟩
  simp_rw [hsp_y] at hsp
  change (∑ H : K × X → R, (O.toPMF H).toReal *
    Pr[(hitTargetVecProg a (tgt H) (B (a, tgt H))).run fun q => pure (H q)]) ≤ _
  rw [hsp]
  calc _ ≤ ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
          ((∑ H₂ : K × X → R, (O.toPMF H₂).toReal * hit H₁ H₂) +
            ∑ H₂ : K × X → R, (O.toPMF H₂).toReal * av H₁ H₂) := by
        refine Finset.sum_le_sum fun H₁ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun H₂ _ => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 := run_guardInputProg_splice a S true (fun ix => pure (decide (ix.2 ∈ S)))
            H₁ H₂ (fun _ => rfl) (B (a, tgt H₁))
          have h2 := run_guardInputProg_splice a S false
            (fun ix => if ix.2 ∈ S then pure false else
              do let r ← ProbOracleComp.query (a, ix.2); return decide (r = tgt H₁ ix.1))
            H₁ H₂ (fun ix => by split_ifs with hx <;> simp [run_query, spliceOracle, hx])
            (B (a, tgt H₁))
          change _ ≤ Pr[(guardInputProg a S true _ _).run _] +
            Pr[(guardInputProg a S false _ _).run _]
          rw [← h1, ← h2]
          exact (prob_hitTargetVec_split a S (tgt H₁) (spliceOracle a S H₁ H₂) _).1
    _ ≤ _ := by
        simp_rw [mul_add (R := ℝ), Finset.sum_add_distrib]
        refine add_le_add le_rfl ?_
        calc _ ≤ ∑ H₁ : K × X → R, (O.toPMF H₁).toReal *
                (((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
              gcongr with H₁ _
              refine (Finset.sum_le_sum fun H₂ _ => mul_le_mul_of_nonneg_left
                (prob_hitTargetVec_split a S (tgt H₁) H₂ _).2 ENNReal.toReal_nonneg).trans ?_
              simpa only [evalAgainstOracle, Probability.PMF.bind_apply_toReal] using
                hitTargetVec_unfixed_le O ha (tgt H₁) (hB _)
          _ = ((m * (T + 1) : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
              rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

end Helpers

end Cslib.Crypto.AIROM.SaltedMultiTarget.Internal
