/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.ChainSafe
import CslibFrontier.Foundations.Data.Fin.SumChooseTwo
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.NodupPairs
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pairwise Collision Bound for the Inner CBC Chain

This module proves that for a uniform random function `f0 : BitString m -> BitString m`, any two
distinct messages `M1 != M2` of length at most `L` collide under `saltedCBCChain` with probability
at most `3 * L ^ 2 / 2 ^ m`, and deduces the union bound over any duplicate-free list of messages.

## Main results

* `Cslib.Crypto.AIROM.prob_saltedCBCChain_eq_le`: pairwise inner-CBC collision probability bound.
* `Cslib.Crypto.AIROM.prob_saltedCBCChain_not_nodup_le`: union bound for a list of distinct
  messages of length at most `L`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section ChainCollision

variable {m : ℕ}

private theorem saltedCBCChain_append (f0 : BitString m → BitString m)
    (c : BitString m) (a b : List (BitString m)) :
    saltedCBCChain (fun x => f0 x.2) c (a ++ b) =
      saltedCBCChain (fun x => f0 x.2) (saltedCBCChain (fun x => f0 x.2) c a) b := by
  induction a generalizing c with
  | nil => rfl
  | cons y ys ih => exact ih (f0 (c + y))

private theorem chainSafe_prefix_bound {p : List (BitString m)}
    (targets : Finset (BitString m)) (ht : 1 ≤ targets.card)
    (cont : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    {B : ℝ} (hB : 0 ≤ B)
    (hcont : ∀ (c' : BitString m) (J' : Finset (BitString m)) (z' : BitString m → BitString m),
      J'.card = p.length → (∀ t ∈ targets, c' + t ∉ J') →
      cylinderAcc (uniformOracle (BitString m) (BitString m)) J' z' (cont (some (c', J'))) ≤
        B / (2 ^ m : ℝ) ^ J'.card) :
    Pr[evalAgainstOracle (uniformOracle (BitString m) (BitString m))
        (chainSafeRun ∅ targets ∅ ∅ 0 p >>= cont)] ≤
      B + ((p.length * p.length * targets.card : ℕ) : ℝ) / (2 ^ m : ℝ) := by
  cases p with
  | nil =>
    rw [chainSafeRun_nil, ite_eq_right (by simp), pure_bind, ← cylinderAcc_empty (z := fun _ => 0)]
    simpa using hcont 0 ∅ (fun _ => 0) rfl (by simp)
  | cons x xs =>
    have h := cylinderAcc_chainSafeRun_bind_le ∅ targets ∅ cont hB ∅ (fun _ => 0) 0
      (x :: xs) x xs rfl (by simp) (by simp)
      (fun c' J' z' _ hcard _ _ htg => hcont c' J' z' (by simpa using hcard) htg)
      (Finset.disjoint_empty_left _)
    simp only [cylinderAcc_empty, Finset.card_empty, zero_add, add_zero, pow_zero, div_one,
      max_eq_right ht] at h
    refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity)))
    exact_mod_cast (by
      simp only [List.length_cons, Nat.add_sub_cancel]
      nlinarith : ((x :: xs).length - 1) * (x :: xs).length * targets.card +
        targets.card * (x :: xs).length ≤ (x :: xs).length * (x :: xs).length * targets.card)

private def abortOnNone : Option (BitString m × Finset (BitString m)) →
    ProbOracleComp (fun _ : BitString m => BitString m) Bool
  | none => pure true
  | some _ => pure false

private theorem chainSafe_final_run_true (f0 : BitString m → BitString m)
    (J : Finset (BitString m)) (c₁ c_p b : BitString m) (s₂' : List (BitString m))
    (heq : c₁ = saltedCBCChain (fun x => f0 x.2) c_p (b :: s₂')) :
    (chainSafeRun ∅ ∅ {c₁} J c_p (b :: s₂') >>= abortOnNone).run (fun x => pure (f0 x)) =
      pure true := by
  obtain ⟨o, ho⟩ := chainSafeRun_run_exists f0 ∅ ∅ {c₁} J c_p (b :: s₂')
  rw [run_bind, ho]
  cases o with
  | none => simp [abortOnNone]
  | some p =>
    obtain ⟨hc, _, _, _, hex, _⟩ := chainSafeRun_run_some_spec f0 ∅ ∅ {c₁} J c_p
      (b :: s₂') p.1 p.2 (Finset.disjoint_empty_right _) ho
    exact absurd (by simp [hc, heq]) hex

private theorem chainSafe_final_coll_le (J : Finset (BitString m))
    (z : BitString m → BitString m) (c₁ c_p b : BitString m) (s₂' : List (BitString m))
    (hf : c_p + b ∉ J) :
    cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (chainSafeRun ∅ ∅ {c₁} J c_p (b :: s₂') >>= abortOnNone) ≤
      ((((b :: s₂').length - 1) * (J.card + (b :: s₂').length) + 1 : ℕ) : ℝ) /
        (2 ^ m : ℝ) / (2 ^ m : ℝ) ^ J.card := by
  have h := cylinderAcc_chainSafeRun_bind_le ∅ ∅ {c₁} abortOnNone (B := 0) le_rfl
    J z c_p (b :: s₂') b s₂' rfl hf (by simp)
    (fun _ _ _ _ _ _ _ _ => by simp [abortOnNone, cylinderAcc_pure_false])
    (Finset.disjoint_empty_right _)
  simpa only [zero_add, Finset.card_empty, add_zero, Finset.card_singleton,
    Nat.max_eq_left (Nat.zero_le 1), mul_one, zero_mul] using h

private theorem prob_set_le_eval_of_run_true {S : Set (BitString m → BitString m)}
    (prog : ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    (h : ∀ f0 ∈ S, prog.run (fun x => pure (f0 x)) = pure true) :
    Pr[uniformOracle (BitString m) (BitString m), S] ≤
      Pr[evalAgainstOracle (uniformOracle (BitString m) (BitString m)) prog] := by
  classical
  rw [Probability.PMF.toOuterMeasure_apply_toReal, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun f0 _ => ?_
  by_cases hf : f0 ∈ S
  · rw [ite_eq_left hf, h f0 hf, ProbComp.eval_pure]
    simp
  · rw [ite_eq_right hf]
    exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem prob_chain_prefix_eq_le {p : List (BitString m)} {b : BitString m}
    {s₂' : List (BitString m)} {L : ℕ} (hpL2 : p.length + (b :: s₂').length ≤ L) :
    Pr[uniformOracle (BitString m) (BitString m),
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 p =
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')}] ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  let cont₁ : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool
    | none => pure true
    | some (c_p, J_p) => chainSafeRun ∅ ∅ {c_p} J_p c_p (b :: s₂') >>= abortOnNone
  have hprob_le := prob_set_le_eval_of_run_true
    (S := {f0 | saltedCBCChain (fun x => f0 x.2) 0 p =
      saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')})
    (chainSafeRun ∅ {b} ∅ ∅ 0 p >>= cont₁) fun f0 heq => by
    obtain ⟨o₁, ho₁⟩ := chainSafeRun_run_exists f0 ∅ {b} ∅ ∅ 0 p
    rw [run_bind, ho₁]
    cases o₁ with
    | none => simp [cont₁]
    | some p₁ =>
      obtain ⟨hc_p, _, _, _, _, _⟩ := chainSafeRun_run_some_spec f0 ∅ {b} ∅ ∅ 0 p p₁.1 p₁.2
        (Finset.disjoint_empty_left _) ho₁
      exact (by simp [cont₁] : _ = _).trans (chainSafe_final_run_true f0 p₁.2 p₁.1 p₁.1 b s₂'
        (by simpa [hc_p, saltedCBCChain_append] using heq))
  set B₂ : ℝ := ((((b :: s₂').length - 1) * L + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)
  have h1 := chainSafe_prefix_bound (p := p) {b} (by simp) cont₁ (B := B₂) (by positivity)
    fun c_p J_p z_p hcard htg =>
      (chainSafe_final_coll_le J_p z_p c_p c_p b s₂' (htg b (by simp))).trans (by
        rw [hcard]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
          (by positivity)
        exact_mod_cast (by nlinarith : ((b :: s₂').length - 1) *
          (p.length + (b :: s₂').length) + 1 ≤ ((b :: s₂').length - 1) * L + 1))
  refine hprob_le.trans (h1.trans ?_)
  dsimp only [B₂]
  simp only [Finset.card_singleton, mul_one, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hnat : ((b :: s₂').length - 1) * L + 1 + p.length * p.length ≤ 3 * L * L := by
    have : (b :: s₂').length = ((b :: s₂').length - 1) + 1 := by simp
    nlinarith [hpL2]
  have hreal : ((((b :: s₂').length - 1) * L + 1 : ℕ) : ℝ) + ((p.length * p.length : ℕ) : ℝ) ≤
      ((3 * L * L : ℕ) : ℝ) := by exact_mod_cast hnat
  exact hreal.trans_eq (by
    push_cast
    ring)

private theorem prob_chain_branch_eq_le {p : List (BitString m)} {a b : BitString m}
    {s₁' s₂' : List (BitString m)} {L : ℕ} (hab : a ≠ b)
    (hpL1 : p.length + (a :: s₁').length ≤ L) (hpL2 : p.length + (b :: s₂').length ≤ L) :
    Pr[uniformOracle (BitString m) (BitString m),
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁') =
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')}] ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  let cont₂ c_p : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool
    | none => pure true
    | some (c₁, J₁) => chainSafeRun ∅ ∅ {c₁} J₁ c_p (b :: s₂') >>= abortOnNone
  let cont₁ : Option (BitString m × Finset (BitString m)) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool
    | none => pure true
    | some (c_p, J_p) => chainSafeRun {c_p + b} ∅ ∅ J_p c_p (a :: s₁') >>= cont₂ c_p
  have hprob_le := prob_set_le_eval_of_run_true
    (S := {f0 | saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁') =
      saltedCBCChain (fun x => f0 x.2) 0 (p ++ b :: s₂')})
    (chainSafeRun ∅ {a, b} ∅ ∅ 0 p >>= cont₁) fun f0 heq => by
    obtain ⟨o₁, ho₁⟩ := chainSafeRun_run_exists f0 ∅ {a, b} ∅ ∅ 0 p
    rw [run_bind, ho₁]
    cases o₁ with
    | none => simp [cont₁]
    | some p₁ =>
      obtain ⟨hc₁p, _, _, _, _, htg⟩ := chainSafeRun_run_some_spec f0 ∅ {a, b} ∅ ∅ 0 p p₁.1 p₁.2
        (Finset.disjoint_empty_left _) ho₁
      obtain ⟨o₂, ho₂⟩ := chainSafeRun_run_exists f0 {p₁.1 + b} ∅ ∅ p₁.2 p₁.1 (a :: s₁')
      simp only [pure_bind, cont₁, run_bind, ho₂]
      cases o₂ with
      | none => simp [cont₂]
      | some p₂ =>
        obtain ⟨hc₁, _, _, _, _, _⟩ := chainSafeRun_run_some_spec f0 {p₁.1 + b} ∅ ∅ p₁.2 p₁.1
          (a :: s₁') p₂.1 p₂.2 (Finset.disjoint_singleton_right.mpr (htg b (by simp))) ho₂
        exact chainSafe_final_run_true f0 p₂.2 p₂.1 p₁.1 b s₂'
          (by simpa [hc₁, hc₁p, saltedCBCChain_append] using heq)
  set r := p.length
  set s₁ := (a :: s₁').length
  set s₂ := (b :: s₂').length
  set B₃ : ℝ := (((s₂ - 1) * (r + s₁ + s₂) + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)
  set B₂ : ℝ := B₃ + (((s₁ - 1) * (r + s₁ + 1) : ℕ) : ℝ) / (2 ^ m : ℝ)
  have h1 := chainSafe_prefix_bound (p := p) {a, b} (by simp [Finset.card_pair hab])
    cont₁ (B := B₂) (by positivity) fun c_p J_p z_p hcard htg =>
      (cylinderAcc_chainSafeRun_bind_le {c_p + b} ∅ ∅ (cont₂ c_p) (B := B₃) (by positivity)
        J_p z_p c_p (a :: s₁') a s₁' rfl (htg a (by simp))
        (fun h => hab (add_left_cancel (Finset.mem_singleton.mp h)))
        (fun c₁ J₁ z₁ _ hcard₁ hdisj₁ _ _ =>
          (chainSafe_final_coll_le J₁ z₁ c₁ c_p b s₂'
            (Finset.disjoint_singleton_right.mp hdisj₁)).trans_eq
            (by simp [B₃, r, s₁, s₂, hcard₁, hcard]))
        (Finset.disjoint_singleton_right.mpr (htg b (by simp)))).trans_eq
        (by simp [B₂, r, s₁, hcard])
  refine hprob_le.trans (h1.trans ?_)
  rw [Finset.card_pair hab]
  simp only [B₂, B₃, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hnat : (s₂ - 1) * (r + s₁ + s₂) + 1 + (s₁ - 1) * (r + s₁ + 1) + r * r * 2 ≤
      3 * L * L := by
    have hs1 : s₁ = (s₁ - 1) + 1 := by simp [s₁]
    have hs2 : s₂ = (s₂ - 1) + 1 := by simp [s₂]
    nlinarith [hpL1, hpL2]
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact (Nat.cast_le.mpr hnat).trans_eq (by
    push_cast
    ring)

/-- **Pairwise Inner-CBC Collision Bound.** Under a uniform random function
`f0 : BitString m -> BitString m`, any two distinct messages `M1 != M2` of length at most `L`
collide under `saltedCBCChain` with probability at most `3 * L ^ 2 / 2 ^ m`. -/
public theorem prob_saltedCBCChain_eq_le {L : ℕ} {M₁ M₂ : List (BitString m)}
    (hne : M₁ ≠ M₂) (hL₁ : M₁.length ≤ L) (hL₂ : M₂.length ≤ L) :
    Pr[uniformOracle (BitString m) (BitString m),
        {f0 | saltedCBCChain (fun x => f0 x.2) 0 M₁ = saltedCBCChain (fun x => f0 x.2) 0 M₂}] ≤
      (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  have hspec := Cslib.ForMathlib.List.splitCommonPrefix_spec M₁ M₂
  rcases hsp : Cslib.ForMathlib.List.splitCommonPrefix M₁ M₂ with ⟨p, s₁, s₂⟩
  rw [hsp] at hspec
  obtain ⟨h1, h2, hdiff⟩ := hspec
  rw [← h1] at hne hL₁ ⊢
  rw [← h2] at hne hL₂ ⊢
  rw [List.length_append] at hL₁ hL₂
  cases s₁ with
  | nil =>
    cases s₂ with
    | nil => exact absurd rfl hne
    | cons b s₂' => simpa only [List.append_nil] using prob_chain_prefix_eq_le hL₂
  | cons a s₁' =>
    cases s₂ with
    | nil =>
      have hsym : {f0 : BitString m → BitString m |
          saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁') =
            saltedCBCChain (fun x => f0 x.2) 0 (p ++ [])} =
          {f0 | saltedCBCChain (fun x => f0 x.2) 0 p =
            saltedCBCChain (fun x => f0 x.2) 0 (p ++ a :: s₁')} :=
        Set.ext fun _ => by simp [eq_comm]
      rw [hsym]
      exact prob_chain_prefix_eq_le hL₁
    | cons b s₂' => exact prob_chain_branch_eq_le (hdiff a s₁' b s₂' rfl rfl) hL₁ hL₂

private theorem prob_saltedCBCChain_not_nodup_le_sum (msgs : List (List (BitString m))) :
    ∑ f0 : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) f0).toReal *
          (if (msgs.map (saltedCBCChain (fun x => f0 x.2) 0)).Nodup then (0 : ℝ) else 1) ≤
      ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
        if i < j then
          Pr[uniformOracle (BitString m) (BitString m),
            {f0 | saltedCBCChain (fun x => f0 x.2) 0 (msgs.get i) =
              saltedCBCChain (fun x => f0 x.2) 0 (msgs.get j)}]
        else 0 := by
  calc _ ≤ ∑ f0 : BitString m → BitString m,
          (uniformOracle (BitString m) (BitString m) f0).toReal *
            ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
              if i < j ∧ saltedCBCChain (fun x => f0 x.2) 0 (msgs.get i) =
                saltedCBCChain (fun x => f0 x.2) 0 (msgs.get j) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun f0 _ => mul_le_mul_of_nonneg_left
          (by
            have h := Cslib.ForMathlib.List.not_nodup_map_le_sum_pairs
              (fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms) msgs
            exact_mod_cast h)
          ENNReal.toReal_nonneg
    _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · rw [ite_eq_left hij, Probability.PMF.toOuterMeasure_apply_toReal]
          exact Finset.sum_congr rfl fun f0 _ => by simp [hij]
        · simp [hij]

/-- **Multi-Message Inner-CBC Collision Union Bound.** For any duplicate-free list of messages of
length at most `L`, the probability that any two collide under `saltedCBCChain` for a uniform
`f0 : BitString m -> BitString m` is at most `(msgs.length.choose 2) * 3 * L ^ 2 / 2 ^ m`. -/
public theorem prob_saltedCBCChain_not_nodup_le {L : ℕ} {msgs : List (List (BitString m))}
    (hnd : msgs.Nodup) (hL : ∀ ms ∈ msgs, ms.length ≤ L) :
    ∑ f0 : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) f0).toReal *
          (if (msgs.map (saltedCBCChain (fun x => f0 x.2) 0)).Nodup then (0 : ℝ) else 1) ≤
      ((msgs.length.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  refine (prob_saltedCBCChain_not_nodup_le_sum msgs).trans ?_
  calc ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
          (if i < j then
            Pr[uniformOracle (BitString m) (BitString m),
              {f0 | saltedCBCChain (fun x => f0 x.2) 0 (msgs.get i) =
                saltedCBCChain (fun x => f0 x.2) 0 (msgs.get j)}]
          else 0)
      ≤ ∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
          if i < j then (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) else 0 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs with hij
          · exact prob_saltedCBCChain_eq_le
              (fun he => hij.ne ((List.nodup_iff_injective_get.mp hnd) he))
              (hL _ (List.get_mem _ _)) (hL _ (List.get_mem _ _))
          · exact le_rfl
    _ = ((msgs.length.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
        have hcard : (∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
            if i < j then (1 : ℝ) else 0) = ((msgs.length.choose 2 : ℕ) : ℝ) := by
          exact_mod_cast Cslib.ForMathlib.Fin.sum_lt_eq_choose_two msgs.length
        have hfactor : (∑ i : Fin msgs.length, ∑ j : Fin msgs.length,
            if i < j then (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) else 0) =
            (∑ i : Fin msgs.length, ∑ j : Fin msgs.length, if i < j then (1 : ℝ) else 0) *
              ((3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hfactor, hcard]
        ring

end ChainCollision

end Cslib.Crypto.AIROM
