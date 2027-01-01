/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fresh-Input Chain Runner for Inner CBC Collision Bounds

Internal helper module defining `chainSafeRun` and proving its cylinder-probability bound for
`CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Collision`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section ChainSafe

variable {m : ℕ}

/-- Runs the inner CBC chain while aborting on repeated, avoided, or target-colliding inputs. -/
public def chainSafeRun (avoidIn targets extra : Finset (BitString m)) :
    Finset (BitString m) → BitString m → List (BitString m) →
      ProbOracleComp (fun _ : BitString m => BitString m)
        (Option (BitString m × Finset (BitString m)))
  | J, c, [] =>
    pure (if c ∈ extra ∨ ∃ t ∈ targets, c + t ∈ J then none else some (c, J))
  | J, c, x :: xs =>
    let u := c + x
    if u ∈ J ∨ u ∈ avoidIn then pure none
    else ProbOracleComp.query u >>= fun v =>
      chainSafeRun avoidIn targets extra (insert u J) v xs

/-- `chainSafeRun` on the empty list checks only the final `extra` and `targets` conditions. -/
public theorem chainSafeRun_nil (avoidIn targets extra J : Finset (BitString m))
    (c : BitString m) :
    chainSafeRun avoidIn targets extra J c [] =
      pure (if c ∈ extra ∨ ∃ t ∈ targets, c + t ∈ J then none else some (c, J)) := by
  rw [chainSafeRun]

/-- Deterministic execution of `chainSafeRun` always terminates with a pure outcome. -/
public theorem chainSafeRun_run_exists (f0 : BitString m → BitString m)
    (a t e : Finset (BitString m)) :
    ∀ (J : Finset (BitString m)) (c : BitString m) (s : List (BitString m)),
      ∃ o, (chainSafeRun a t e J c s).run (fun x => pure (f0 x)) = pure o
  | _, _, [] => ⟨_, rfl⟩
  | J, c, y :: ys => by
    simp only [chainSafeRun]
    split_ifs
    · exact ⟨none, rfl⟩
    · simpa [run_bind, run_query] using chainSafeRun_run_exists f0 a t e (insert (c + y) J)
        (f0 (c + y)) ys

/-- Specification of a non-aborting deterministic execution of `chainSafeRun`. -/
public theorem chainSafeRun_run_some_spec (f0 : BitString m → BitString m)
    (avoidIn targets extra : Finset (BitString m)) :
    ∀ (J : Finset (BitString m)) (c : BitString m) (s : List (BitString m))
      (c' : BitString m) (J' : Finset (BitString m)),
      Disjoint J avoidIn →
      (chainSafeRun avoidIn targets extra J c s).run (fun x => pure (f0 x)) =
        pure (some (c', J')) →
      c' = saltedCBCChain (fun x => f0 x.2) c s ∧ J ⊆ J' ∧
        J'.card = J.card + s.length ∧ Disjoint J' avoidIn ∧
        c' ∉ extra ∧ ∀ t ∈ targets, c' + t ∉ J'
  | J, c, [], c', J', hdisj, hrun => by
    simp only [chainSafeRun, run_pure] at hrun
    split_ifs at hrun with hbad
    · simp at hrun
    · have hpure : c = c' ∧ J = J' := by
        have hp := congrArg (fun p : ProbComp _ => ProbComp.eval p (some (c, J))) hrun
        simp only [ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte] at hp
        by_contra hne
        have : (some (c, J) : Option (BitString m × Finset (BitString m))) ≠ some (c', J') :=
          fun he => hne (Prod.mk.inj (Option.some.inj he))
        simp [this] at hp
      rcases hpure with ⟨rfl, rfl⟩
      push Not at hbad
      exact ⟨rfl, Finset.Subset.refl _, by simp, hdisj, hbad.1, hbad.2⟩
  | J, c, x :: xs, c', J', hdisj, hrun => by
    simp only [chainSafeRun] at hrun
    split_ifs at hrun with hbad
    · simp [run_pure] at hrun
    · push Not at hbad
      simp only [run_bind, run_query, pure_bind] at hrun
      have hdisj' : Disjoint (insert (c + x) J) avoidIn :=
        Finset.disjoint_insert_left.mpr ⟨hbad.2, hdisj⟩
      obtain ⟨hc', hsub, hcard, hdisj'', hex, htg⟩ :=
        chainSafeRun_run_some_spec f0 avoidIn targets extra (insert (c + x) J) (f0 (c + x))
          xs c' J' hdisj' hrun
      refine ⟨hc', (Finset.subset_insert _ _).trans hsub, ?_, hdisj'', hex, htg⟩
      rw [hcard, Finset.card_insert_of_notMem hbad.1, List.length_cons]
      omega

private theorem cylinderAcc_query_bad_le (J S T E : Finset (BitString m))
    (z : BitString m → BitString m) (u : BitString m) (hfresh : u ∉ J)
    (f : BitString m → ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    {B : ℝ} (hB : 0 ≤ B) {e e' : ℕ}
    (hgood : ∀ v, ¬ (v ∈ E ∨ ∃ t ∈ T, v + t ∈ S) →
      cylinderAcc (uniformOracle (BitString m) (BitString m)) (insert u J)
        (Function.update z u v) (f v) ≤ (B + e / (2 ^ m : ℝ)) / (2 ^ m : ℝ) ^ (J.card + 1))
    (hcard : T.card * S.card + E.card + e ≤ e') :
    cylinderAcc (uniformOracle (BitString m) (BitString m)) J z (OracleComp.query (.inr u) >>= f)
      ≤ (B + e' / (2 ^ m : ℝ)) / (2 ^ m : ℝ) ^ J.card := by
  classical
  have hJ' : (insert u J).card = J.card + 1 := Finset.card_insert_of_notMem hfresh
  have h2c : (Fintype.card (BitString m) : ℝ) = 2 ^ m := by simp [BitString]
  let bad (v : BitString m) := v ∈ E ∨ ∃ t ∈ T, v + t ∈ S
  have hbc : (Finset.univ.filter bad).card ≤ T.card * S.card + E.card :=
    (Finset.card_le_card (t := (T.biUnion fun t => S.image (· + t)) ∪ E) fun v hv =>
      Finset.mem_union.mpr ((Finset.mem_filter.mp hv).2.symm.imp (fun ⟨t, ht, hvS⟩ =>
        Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨v + t, hvS,
          BitString.add_cancel_right v t⟩⟩) id)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq (by simp))) _))
  rw [cylinderAcc_split_coord _ z hfresh]
  refine (Finset.sum_le_sum fun v _ => show _ ≤ ((if bad v then (1 : ℝ) else 0) +
      (B + e / 2 ^ m)) / (2 ^ m) ^ (J.card + 1) by
    by_cases hv : bad v
    · exact ((cylinderAcc_le_cylinder _ _ _ _).trans_eq (by rw [uniformOracle_cylinder_toReal,
        h2c, hJ'])).trans (div_le_div_of_nonneg_right
        (le_add_of_le_of_nonneg (ite_eq_left hv).ge (by positivity)) (by positivity))
    · simpa [hv] using hgood v hv).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    h2c, Finset.sum_boole, pow_succ]
  exact (div_le_div_of_nonneg_right (show ((Finset.univ.filter bad).card : ℝ) +
      2 ^ m * (B + e / 2 ^ m) ≤ 2 ^ m * (B + e' / 2 ^ m) by
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith [show ((Finset.univ.filter bad).card : ℝ) + e ≤ e' by exact_mod_cast (by omega)])
    (by positivity)).trans_eq (by field_simp)

/-- Cylinder-probability upper bound for `chainSafeRun` followed by a continuation. -/
public theorem cylinderAcc_chainSafeRun_bind_le (avoidIn targets extra : Finset (BitString m))
    (cont : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    {B : ℝ} (hB : 0 ≤ B) (J : Finset (BitString m)) (z : BitString m → BitString m)
    (c : BitString m) (s : List (BitString m)) (x : BitString m) (xs : List (BitString m))
    (hs : s = x :: xs) (hfreshJ : c + x ∉ J) (hfreshA : c + x ∉ avoidIn)
    (hcont : ∀ (c' : BitString m) (J' : Finset (BitString m)) (z' : BitString m → BitString m),
      J ⊆ J' → J'.card = J.card + s.length → Disjoint J' avoidIn → c' ∉ extra →
      (∀ t ∈ targets, c' + t ∉ J') →
      cylinderAcc (uniformOracle (BitString m) (BitString m)) J' z' (cont (some (c', J'))) ≤
        B / (2 ^ m : ℝ) ^ J'.card)
    (hdisj : Disjoint J avoidIn) :
    cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (chainSafeRun avoidIn targets extra J c s >>= cont) ≤
      (B + (((s.length - 1) * (J.card + s.length + avoidIn.card) * max 1 targets.card +
          targets.card * (J.card + s.length) + extra.card : ℕ) : ℝ) / (2 ^ m : ℝ)) /
        (2 ^ m : ℝ) ^ J.card := by
  subst hs
  induction xs generalizing J z c x with
  | nil =>
    have hJ' : (insert (c + x) J).card = J.card + 1 := Finset.card_insert_of_notMem hfreshJ
    rw [chainSafeRun, ite_eq_right (by simp [hfreshJ, hfreshA]), bind_assoc]
    simp only [chainSafeRun_nil, pure_bind]
    refine (cylinderAcc_query_bad_le J (insert (c + x) J) targets extra z (c + x) hfreshJ _ hB
      (e := 0) (e' := targets.card * (J.card + 1) + extra.card) (fun v hv => by
        rw [ite_eq_right hv]
        push Not at hv
        simpa [← hJ'] using hcont v _ (Function.update z (c + x) v) (Finset.subset_insert _ _)
          hJ' (Finset.disjoint_insert_left.mpr ⟨hfreshA, hdisj⟩) hv.1 hv.2)
      (hJ' ▸ (add_zero _).le)).trans_eq (by simp)
  | cons x' xs' ih =>
    have hJ' : (insert (c + x) J).card = J.card + 1 := Finset.card_insert_of_notMem hfreshJ
    rw [chainSafeRun, ite_eq_right (by simp [hfreshJ, hfreshA]), bind_assoc]
    refine (cylinderAcc_query_bad_le J (insert (c + x) J ∪ avoidIn) {x'} ∅ z (c + x) hfreshJ _ hB
      (fun v hv => by
        simp only [Finset.notMem_empty, false_or, Finset.mem_singleton, exists_eq_left,
          Finset.mem_union, not_or] at hv
        simpa only [hJ', List.length_cons, Nat.add_sub_cancel] using
          ih (insert (c + x) J) (Function.update z (c + x) v) v x' hv.1 hv.2
            (Finset.disjoint_insert_left.mpr ⟨hfreshA, hdisj⟩)
            fun c' J'' z'' hsub hcard hdisj'' hex htg => hcont c' J'' z''
              ((Finset.subset_insert _ _).trans hsub)
              (by simpa [hJ', Nat.add_assoc, Nat.add_comm 1] using hcard) hdisj'' hex htg)
      (e' := (xs'.length + 1) * (J.card + (xs'.length + 1 + 1) + avoidIn.card) *
        max 1 targets.card + targets.card * (J.card + (xs'.length + 1 + 1)) + extra.card) (by
        have hu := (Finset.card_union_le (insert (c + x) J) avoidIn).trans_eq (by rw [hJ'])
        have hm := le_max_left 1 targets.card
        simp only [Finset.card_singleton, one_mul, Finset.card_empty, add_zero]
        nlinarith)).trans_eq (by simp)

end ChainSafe

end Cslib.Crypto.AIROM
