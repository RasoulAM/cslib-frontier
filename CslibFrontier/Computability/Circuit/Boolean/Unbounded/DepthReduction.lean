/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Alternating
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.RestrictionComposition
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Khrapchenko
import CslibFrontier.Computability.DecisionTree.ProductSwitching
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogbSqrt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogEstimates

/-!
# Depth reduction for alternating circuits

Apply switching to every gate in the second layer. At each later layer,
expand the shallow trees below it into normal forms whose outer gate
agrees with that layer. Flattening preserves the bound on term length.

## Main results

* `Alternating.rpProb_complexity_ge_le` proves [O'Donnell, Lemma 4.28][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.5, pp. 104–106.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Cslib.Circuits.Formula.Hastad Finset

variable {n d m k : ℕ} {a : Bool} {w ℓ p q : ℝ}

private noncomputable def deep (f : BitString n → Fin m → Bool) (r : ℕ) :
    Finset (PartialAssignment (Fin n)) :=
  univ.biUnion fun j => {ρ | r ≤ DecisionTree.complexity (fun x => f (ρ.fill x) j)}

private theorem switch_le (hw : 1 ≤ w) (r : ℕ) (f : BitString n → Fin m → Bool)
    (a : Bool) (F : Fin m → DNF (Fin n)) (hF : ∀ j, ∀ t ∈ F j, (t.length : ℝ) ≤ w)
    (he : ∀ j x, (if a then CNF.eval x (F j) else DNF.eval x (F j)) = f x j) :
    rpProb (1 / (10 * w)) (deep f r) ≤ m * (1 / 2 : ℝ) ^ r := by
  have hw' : 0 < w := by linarith
  have hp : 0 ≤ 1 / (10 * w) := by positivity
  have hp' : 1 / (10 * w) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold deep
  refine (rpProb_biUnion_le hp hp' _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin m, (1 / 2 : ℝ) ^ r) ?_ (by simp)
  refine sum_le_sum fun j _ => ?_
  have ht : ∀ t ∈ F j, t.length ≤ ⌊w⌋₊ := fun t h => Nat.le_floor (hF j t h)
  have hc : 5 * (1 / (10 * w)) * (⌊w⌋₊ : ℝ) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le hw'.le) (by positivity :
      0 ≤ 5 * (1 / (10 * w)))).trans_eq ?_
    field_simp
    ring
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc r)
  simp_rw [← he]
  cases a
  · exact DNF.rpProb_complexity_ge_le ht hp hp' r
  · exact CNF.rpProb_complexity_ge_le (F := F j) ht hp hp' r

private theorem switch_bottom (a : Bool) (src : Fin k → List (Literal (Fin n)))
    (h : ∀ j, ((src j).map Prod.fst).Nodup) (out : Fin m → List (Fin k))
    (ho : ∀ j, (out j).Nodup) (hw : 1 ≤ w)
    (hb : ((Layers.bottom a src h).width : ℝ) ≤ w) (r : ℕ) :
    rpProb (1 / (10 * w)) (deep ((Layers.bottom a src h).step out ho).eval r) ≤
      m * (1 / 2 : ℝ) ^ r := by
  apply switch_le hw r _ (!a) (fun j => (out j).map src)
  · intro j t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact le_trans (Nat.cast_le.mpr (le_sup (f := fun l => (src l).length) (mem_univ i))) hb
  · intro j x
    cases a <;> simp [Layers.eval, Layers.combine, CNF.eval, DNF.eval, List.all_map,
      List.any_map, Term.eval, Clause.eval, Function.comp_def]

private theorem switch_trees (a : Bool) (f : BitString n → Fin k → Bool)
    (out : Fin m → List (Fin k)) (hℓ : 1 ≤ ℓ)
    (hf : ∀ i, (DecisionTree.complexity (fun x => f x i) : ℝ) ≤ ℓ) (r : ℕ) :
    rpProb (1 / (10 * ℓ)) (deep (fun x j => Layers.combine a (f x) (out j)) r) ≤
      m * (1 / 2 : ℝ) ^ r := by
  choose t ht hd using fun i => exists_computes_depth_eq_complexity (fun x => f x i)
  have he (i x) : (t i).eval x = f x i := ht i x
  apply switch_le hℓ r _ a (fun j => (out j).flatMap fun i =>
    if a then (t i).toCNF else (t i).toDNF)
  · intro j u hu
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hu
    refine le_trans (Nat.cast_le.mpr (le_trans ?_ (hd i).le)) (hf i)
    cases a
    · exact length_le_depth_of_mem_toDNF (t := t i) hi
    · exact length_le_depth_of_mem_toCNF (t := t i) hi
  · intro j x
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, Layers.combine]
      rw [DNF.eval, List.any_flatMap]
      exact congrArg (List.any (out j)) (funext fun i => ((t i).eval_toDNF x).trans (he i x))
    · simp only [↓reduceIte, Layers.combine]
      rw [CNF.eval, List.all_flatMap]
      exact congrArg (List.all (out j)) (funext fun i => ((t i).eval_toCNF x).trans (he i x))

private theorem comp_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (B E : Finset (PartialAssignment (Fin n))) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ ρ ∉ B, rpProb q {θ | ρ.comp θ ∈ E} ≤ u) :
    rpProb (p * q) E ≤ rpProb p B + u := by
  rw [rpProb_comp, ← rpExpect_indicator, ← rpExpect_const (n := n) p u, ← rpExpect_add]
  apply rpExpect_mono hp hp'
  intro ρ
  split_ifs with hρ
  · exact (rpProb_le_one hq hq' _).trans (le_add_of_nonneg_right hu)
  · simpa only [zero_add] using h ρ hρ

private theorem deep_comp (a : Bool) (f : BitString n → Fin k → Bool) (out : Fin m → List (Fin k))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hℓ : 1 ≤ ℓ) (r : ℕ) :
    rpProb (p * (1 / (10 * ℓ))) (deep (fun x j => Layers.combine a (f x) (out j)) r) ≤
      rpProb p (deep f ⌈ℓ⌉₊) + m * (1 / 2 : ℝ) ^ r := by
  have hℓ' : 0 < ℓ := by linarith
  refine comp_le hp hp' (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    _ _ (by positivity) ?_
  intro ρ hρ
  have hf : ∀ i, (DecisionTree.complexity (fun x => f (ρ.fill x) i) : ℝ) < ℓ := by
    simpa [deep, Nat.ceil_le] using hρ
  refine le_trans (le_of_eq (congrArg (rpProb _) ?_))
    (switch_trees a (fun x => f (ρ.fill x)) out hℓ (fun i => (hf i).le) r)
  ext θ
  simp [deep, PartialAssignment.fill_comp]

private theorem deep_le (L : Layers n d a m) (hd : 2 ≤ d) (hw : 1 ≤ w)
    (hb : (L.width : ℝ) ≤ w) (hℓ : 1 ≤ ℓ) (r : ℕ) :
    rpProb (1 / (10 * w) * (1 / (10 * ℓ)) ^ (d - 2)) (deep L.eval r) ≤
      ((L.gates - m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ ⌈ℓ⌉₊ + m * (1 / 2 : ℝ) ^ r := by
  induction L generalizing r with
  | bottom => omega
  | @step d k m a prev out ho ih =>
    rw [Layers.gates, Nat.add_sub_cancel]
    by_cases hd' : d = 1
    · subst d
      cases prev with
      | bottom _ src h =>
        rw [show 1 + 1 - 2 = 0 by decide, pow_zero, mul_one]
        exact (switch_bottom a src h out ho hw hb r).trans (le_add_of_nonneg_left (by positivity))
      | step prev _ _ => cases prev
    have h2 : 2 ≤ d := by omega
    have hw' : 0 < w := by linarith
    have hℓ' : 0 < ℓ := by linarith
    have hp : 1 / (10 * w) * (1 / (10 * ℓ)) ^ (d - 2) ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith)))).trans
          ((div_le_one (by positivity)).mpr (by linarith))
    rw [show d + 1 - 2 = d - 2 + 1 by omega, pow_succ, ← mul_assoc]
    refine (deep_comp (!a) prev.eval out (by positivity) hp hℓ r).trans
      (add_le_add ?_ le_rfl)
    refine (ih h2 hb ⌈ℓ⌉₊).trans_eq ?_
    rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel prev.last_le_gates]

private theorem pos_of_ne (L : Layers n d a m) {x y : BitString n} (hne : L.eval x ≠ L.eval y) :
    0 < L.width ∧ d ≤ L.gates := by
  induction L with
  | bottom a src h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hsrc : src i ≠ [] := by
      intro he
      simp [Layers.eval, he, Layers.combine] at hi
    exact ⟨lt_of_lt_of_le (List.length_pos_of_ne_nil hsrc)
      (le_sup (f := fun j => (src j).length) (mem_univ i)), Fin.pos i⟩
  | step prev src h ih =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hne' : prev.eval x ≠ prev.eval y := fun he =>
      hi (by rw [Layers.eval, Layers.eval, he])
    obtain ⟨hw, hg⟩ := ih hne'
    exact ⟨hw, Nat.add_le_add hg (Fin.pos i)⟩

private theorem error_le {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    s * (1 / 2 : ℝ) ^ ⌈Real.logb 2 (2 * s / ε)⌉₊ ≤ ε / 2 := by
  have he := ForMathlib.Real.le_pow_ceil_logb one_lt_two (by positivity : 0 < 2 * s / ε)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(div_le_iff₀ hε).mp he]

/-- **Lemma 4.28** [O'Donnell][ODonnell2014]. For a depth-`d` alternating circuit
of size `s` and width `w`, leaving each bit free with probability
`1/(10w) (1/(10 log₂(2s/ε)))^(d−2)` gives decision tree complexity at least
`log₂(2/ε)` with probability at most `ε`. Constant circuits, including those
with size or width zero, have an empty bad event. -/
theorem Alternating.rpProb_complexity_ge_le (C : Alternating n d) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    let ℓ := Real.logb 2 (2 * C.size / ε)
    let δ := 1 / (10 * (C.width : ℝ)) * (1 / (10 * ℓ)) ^ (d - 2)
    rpProb δ {ρ : PartialAssignment (Fin n) |
      Real.logb 2 (2 / ε) ≤ (DecisionTree.complexity (fun x => C.eval (ρ.fill x)) : ℝ)} ≤ ε := by
  intro ℓ δ
  by_cases hc : Function.IsConst C.eval
  · have hr : 1 ≤ Real.logb 2 (2 / ε) :=
      ForMathlib.Real.one_le_logb_two ((le_div_iff₀ hε).mpr (by linarith))
    have hz (ρ : PartialAssignment (Fin n)) :
        DecisionTree.complexity (fun x => C.eval (ρ.fill x)) = 0 :=
      complexity_eq_zero_iff.mpr (hc.comp_right ρ.fill)
    simpa [hz, not_le.mpr (lt_of_lt_of_le zero_lt_one hr), rpProb] using hε.le
  obtain ⟨x, hx⟩ := not_forall.mp hc
  obtain ⟨y, hxy⟩ := not_forall.mp hx
  have hn : C.layers.eval x ≠ C.layers.eval y := fun e => hxy (congrFun e 0)
  obtain ⟨hw, hd⟩ := pos_of_ne C.layers hn
  have hw : 1 ≤ (C.width : ℝ) := by exact_mod_cast hw
  have hs : 1 ≤ (C.size : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (C.two_le.trans hd)
  have hℓ : 1 ≤ ℓ := ForMathlib.Real.one_le_logb_two ((le_div_iff₀ hε).mpr (by linarith))
  have h := deep_le C.layers C.two_le hw le_rfl hℓ ⌈Real.logb 2 (2 / ε)⌉₊
  have he : deep C.layers.eval ⌈Real.logb 2 (2 / ε)⌉₊ =
      {ρ ∈ (univ : Finset (PartialAssignment (Fin n))) |
        Real.logb 2 (2 / ε) ≤ (DecisionTree.complexity (fun x => C.eval (ρ.fill x)) : ℝ)} := by
    ext ρ
    rw [mem_filter]
    simp [deep, Alternating.eval, Nat.ceil_le]
  rw [he] at h
  refine h.trans ((add_le_add (error_le (by linarith : 0 < (C.size : ℝ)) hε) ?_).trans_eq
    (add_halves ε))
  simpa using error_le zero_lt_one hε

end Cslib.Circuits.Boolean.Unbounded
