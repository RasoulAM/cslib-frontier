/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedPowerTime
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded-error exhaustive search

A bounded-error search amplifies each candidate verifier and gives it a prefix of the same
uniform seed. On a yes-instance the witness candidate suffices. On a no-instance the error
bound sums the false-acceptance probabilities over all candidates.

## Main results

* `Cslib.Complexity.SolvesWithErrorInPowerExpTime.of_exhaustiveSearch`: combine bounded-error
  candidate tests while keeping the exponent below one.
-/

public section

namespace Cslib.Complexity

open PromiseProblem Turing.MultiTapeTM

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {A : Set α} {B : Set β} {μA : α → ℕ} {μB : β → ℕ}

private def seededSearch (f : α × ℕ → β) (ν : α → ℕ) (width : β → ℕ)
    (verify : β × List Bool → Bool) (x : α × List Bool) : Bool :=
  ExhaustiveSearch.search (fun y : (α × List Bool) × ℕ => (f (y.1.1, y.2), y.1.2)) (ν ∘ Prod.fst)
    (fun y : β × List Bool => verify (y.1, y.2.take (width y.1))) x

private theorem seededSearch_eq_true_iff (f : α × ℕ → β) (ν : α → ℕ) (width : β → ℕ)
    (verify : β × List Bool → Bool) (a : α) (w : List Bool) :
    seededSearch f ν width verify (a, w) = true ↔
      ∃ r < 2 ^ ν a, verify (f (a, r), w.take (width (f (a, r)))) = true :=
  ExhaustiveSearch.search_eq_true_iff _ _ _ _

private theorem computableInPowerExpTime_seededSearch {f : α × ℕ → β} {ν : α → ℕ}
    {width : β → ℕ} {verify : β × List Bool → Bool} {C K : ℕ} {q b p : ℝ}
    (hf : ComputableInPolyTime f (encProd encA encNat) encB)
    (hν : ComputableInPolyTime ν encA encUnary)
    (hbranch : ∀ a, (ν a : ℝ) ≤ C * (μA a + 1 : ℝ) ^ q)
    (hsize : ∀ a r, (μB (f (a, r)) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μA a + 1 : ℝ) ^ b)
    (hp : 0 ≤ p)
    (hw : ComputableInPowerExpTime width encB encUnary μB p)
    (hV : ComputableInPowerExpTime verify (encProd encB encBits) encBool (μB ∘ Prod.fst) p) :
    ComputableInPowerExpTime (seededSearch f ν width verify) (encProd encA encBits) encBool
      (μA ∘ Prod.fst) (max q (b * p)) := by
  have hf' : ComputableInPolyTime (fun y : (α × List Bool) × ℕ => (f (y.1.1, y.2), y.1.2))
      (encProd (encProd encA encBits) encNat) (encProd encB encBits) := by polytime
  have hν' : ComputableInPolyTime (ν ∘ Prod.fst) (encProd encA encBits) encUnary := by polytime
  exact ExhaustiveSearch.computableInPowerExpTime_search hf' hν' (fun x => hbranch x.1)
    (fun x r => hsize x.1 r) hp (ComputableInPowerExpTime.seedPrefix hp hw hV)

private theorem acceptCount_seededSearch_not_le {f : α × ℕ → β} {ν : α → ℕ} {width : β → ℕ}
    {verify : β × List Bool → Bool} (a : α) (n r : ℕ) (ε : ℝ)
    (hr : r < 2 ^ ν a) (hw : width (f (a, r)) ≤ n)
    (herr : (acceptCount (fun x => !verify x) (f (a, r)) (width (f (a, r))) : ℝ) ≤
      ε * (2 : ℝ) ^ width (f (a, r))) :
    (acceptCount (fun x => !seededSearch f ν width verify x) a n : ℝ) ≤ ε * (2 : ℝ) ^ n := by
  have hcover := acceptCount_le_sum_of_take_cover ({r} : Finset ℕ)
    (fun i x => !verify (f (x.1, i), x.2)) (fun i => width (f (a, i)))
    (fun x => !seededSearch f ν width verify x) a n
    (fun i hi => Finset.mem_singleton.mp hi ▸ hw) (by
      intro w _ hreject
      refine ⟨r, Finset.mem_singleton_self r, ?_⟩
      cases h : verify (f (a, r), w.take (width (f (a, r)))) with
      | false => rfl
      | true =>
        rw [(seededSearch_eq_true_iff f ν width verify a w).mpr ⟨r, hr, h⟩] at hreject
        exact Bool.noConfusion hreject)
  rw [Finset.sum_singleton] at hcover
  have hcount : acceptCount (fun x => !verify (f (x.1, r), x.2)) a (width (f (a, r))) =
      acceptCount (fun x => !verify x) (f (a, r)) (width (f (a, r))) := rfl
  rw [hcount] at hcover
  calc
    _ ≤ (2 : ℝ) ^ (n - width (f (a, r))) *
        acceptCount (fun x => !verify x) (f (a, r)) (width (f (a, r))) := by exact_mod_cast hcover
    _ ≤ (2 : ℝ) ^ (n - width (f (a, r))) * (ε * 2 ^ width (f (a, r))) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ = _ := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hw]

private theorem acceptCount_seededSearch_le {f : α × ℕ → β} {ν : α → ℕ} {width : β → ℕ}
    {verify : β × List Bool → Bool} (a : α) (n : ℕ) (ε : ℝ)
    (hw : ∀ r < 2 ^ ν a, width (f (a, r)) ≤ n)
    (herr : ∀ r < 2 ^ ν a, (acceptCount verify (f (a, r)) (width (f (a, r))) : ℝ) ≤
      (ε / (2 : ℝ) ^ ν a) * (2 : ℝ) ^ width (f (a, r))) :
    (acceptCount (seededSearch f ν width verify) a n : ℝ) ≤ ε * (2 : ℝ) ^ n := by
  have hcover := acceptCount_le_sum_of_take_cover (Finset.range (2 ^ ν a))
    (fun i x => verify (f (x.1, i), x.2)) (fun i => width (f (a, i)))
    (seededSearch f ν width verify) a n (fun i hi => hw i (Finset.mem_range.mp hi)) (by
      intro w _ haccept
      obtain ⟨i, hi, h⟩ := (seededSearch_eq_true_iff f ν width verify a w).mp haccept
      exact ⟨i, Finset.mem_range.mpr hi, h⟩)
  calc
    _ ≤ ∑ i ∈ Finset.range (2 ^ ν a), (2 : ℝ) ^ (n - width (f (a, i))) *
        acceptCount verify (f (a, i)) (width (f (a, i))) := by exact_mod_cast hcover
    _ ≤ ∑ _ ∈ Finset.range (2 ^ ν a), (ε / (2 : ℝ) ^ ν a) * (2 : ℝ) ^ n :=
      Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left
        (herr i (Finset.mem_range.mp hi)) (by positivity)).trans_eq (by
          rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (hw i (Finset.mem_range.mp hi))])
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← mul_assoc, mul_comm ((2 : ℝ) ^ ν a) (ε / 2 ^ ν a),
        div_mul_cancel₀ _ (by positivity)]

/-- A polynomial-time family of candidates transfers a bounded-error solver through exhaustive
disjunction when both the branch power and the query power after parameter blowup are below one.
The solver charges every candidate test and the time to prepare a shared uniform seed. -/
theorem SolvesWithErrorInPowerExpTime.of_exhaustiveSearch {f : α × ℕ → β} {ν : α → ℕ}
    (hf : ComputableInPolyTime f (encProd encA encNat) encB)
    (hν : ComputableInPolyTime ν encA encUnary)
    (hμ : ComputableInPolyTime μA encA encUnary)
    (hfA : ∀ a, a ∈ A ↔ ∃ r < 2 ^ ν a, f (a, r) ∈ B) {C K : ℕ} {q b p : ℝ}
    (hbranch : ∀ a, (ν a : ℝ) ≤ C * (μA a + 1 : ℝ) ^ q)
    (hsize : ∀ a r, (μB (f (a, r)) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μA a + 1 : ℝ) ^ b)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (ht : max q (b * p) < 1)
    (h : SolvesWithErrorInPowerExpTime (ofSet B) encB ErrorModel.bounded μB p) :
    ∃ t : ℝ, max q (b * p) < t ∧ 0 < t ∧ t < 1 ∧
      SolvesWithErrorInPowerExpTime (ofSet A) encA ErrorModel.bounded μA t := by
  let B' : Set (β × ℕ) := Prod.fst ⁻¹' B
  let enc := encProd encB encUnary
  let μ := μB ∘ (Prod.fst : β × ℕ → β)
  have hlift : SolvesWithErrorInPowerExpTime (ofSet B') enc ErrorModel.bounded μ p :=
    h.of_polyTime_linear_reduction (r := Prod.fst) (by unfold enc; polytime)
      (fun _ => Iff.rfl) (K := 1) (fun x => by
        simpa only [μ, Nat.one_mul, Function.comp_apply] using Nat.le_add_right (μ x) 1) hp
  obtain ⟨width, V, hwidth, hV, hyes, hno⟩ :=
    hlift.exists_amplifiedVerifier (target := Prod.snd) (by unfold enc; polytime)
  let query (x : α × ℕ) := (f x, ν x.1)
  have hquery : ComputableInPolyTime query (encProd encA encNat) enc := by
    unfold query enc
    polytime
  have hsize' (a : α) (r : ℕ) :
      (μ (query (a, r)) + 1 : ℝ) ≤ (K + 1 : ℝ) * (μA a + 1 : ℝ) ^ b :=
    hsize a r
  have hV' := computableInPowerExpTime_seededSearch hquery hν hbranch hsize' hp hwidth hV
  obtain ⟨D, d, hlen⟩ :=
    ExhaustiveSearch.exists_queryOutput_length_bound hquery hν hsize' hb hp hwidth
  have hwidth' (a : α) (r : ℕ) (hr : r < 2 ^ ν a) : (width (query (a, r)) : ℝ) ≤
      (2 : ℝ) ^ (D * (μA a + 1 : ℝ) ^ max q (b * p)) * ((encA a).length + 1) ^ d := by
    have hL := hlen a r hr
    simp only [encUnary_apply, List.length_replicate] at hL
    refine hL.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (le_max_right q (b * p))) (Nat.cast_nonneg D)
  refine SolvesWithErrorInPowerExpTime.of_seededVerifier hμ ht hV' D d ?_ ?_
  · intro a ha n hn
    obtain ⟨r, hr, hBr⟩ := (hfA a).mp ha
    apply acceptCount_seededSearch_not_le a n r (1 / 3) hr
      (Nat.cast_le.mp ((hwidth' a r hr).trans hn))
    exact (hyes (query (a, r)) hBr).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))) (by positivity))
  · intro a ha n hn
    apply acceptCount_seededSearch_le a n (1 / 3)
      (fun r hr => Nat.cast_le.mp ((hwidth' a r hr).trans hn))
    intro r hr
    exact hno (query (a, r)) (fun hBr => ha ((hfA a).mpr ⟨r, hr, hBr⟩))

end Cslib.Complexity
