/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BlumComplexity.Basic
import CslibFrontier.Computability.BlumComplexity.Fuel

/-!
# A Blum measure with speedup for every program

Odifreddi changes the numbering and chooses the measure after the comparison bound `g`, so
that no total computable function has a best program up to `g`
[Odifreddi1999, Exercise VII.2.17(d), printed pp. 45–46 (PDF pp. 56–57)]. His construction
increases the second coordinate of a paired index. We keep Mathlib's numbering
`Nat.Partrec.Code` fixed and choose only the measure. We strengthen the stated conclusion:
one computable transformation preserves exact partial evaluation and gives strict speedup
on all sufficiently large inputs where the costs are defined. This is not a pseudo-speedup
for a given measure.

The transformation wraps a program in a composition with the identity. To assign its cost,
strip all such outer wrappers and count them. Start from the least successful fuel of the
stripped program. On input `x`, iterate `m ↦ max(m, g x m) + 1` a total of `x - depth` times,
where `depth` is the wrapper count. The cost cannot be smaller than the starting fuel, so an
exact-cost query only needs to search fuel values at most the queried cost. Adding a wrapper
removes one iteration for inputs above the original depth; at or below it, the iteration
count is already zero.

## Main results

* `Cslib.BlumComplexity.exists_uniform_speedup_measure`: for every computable `g`, a Blum measure
  and a computable program transformation give eventual strict `g`-speedup for every program.

## References

* [P. Odifreddi, *Classical Recursion Theory, Volume II*][Odifreddi1999]
-/

public section

namespace Cslib.BlumComplexity

open Encodable Filter Nat.Partrec

private def pad (c : Code) : Code := .comp c Code.id

private theorem eval_pad (c : Code) : (pad c).eval = c.eval := by
  funext x
  change (Code.id.eval x).bind c.eval = c.eval x
  rw [Code.eval_id]
  exact Part.bind_some x (fun y => c.eval y)

private def unpadComp (c d : Code) (r : Code × ℕ) : Code × ℕ :=
  bif decide (encode d = encode Code.id) then (r.1, r.2 + 1) else (.comp c d, 0)

/-- Strip outer identity compositions and count how many were stripped. -/
private def unpad (c : Code) : Code × ℕ :=
  c.recOn (.zero, 0) (.succ, 0) (.left, 0) (.right, 0)
    (fun c d _ _ => (.pair c d, 0))
    (fun c d r _ => unpadComp c d r)
    (fun c d _ _ => (.prec c d, 0))
    (fun c _ => (.rfind' c, 0))

open Computable in
private theorem computable_unpad : Computable unpad := by
  have hargs : Computable (Prod.snd : Code × (Code × Code × (Code × ℕ) × (Code × ℕ)) → _) := snd
  have hc := fst.comp hargs
  have hd := fst.comp (snd.comp hargs)
  have hr := fst.comp (snd.comp (snd.comp hargs))
  have htest := Primrec.eq.decide.to_comp.comp (Primrec.encode.to_comp.comp hd)
    (Computable.const (encode Code.id))
  have hco : Computable₂ (fun (_ : Code) (q : Code × Code × (Code × ℕ) × (Code × ℕ)) =>
      unpadComp q.1 q.2.1 q.2.2.1) :=
    (Computable.cond htest ((fst.comp hr).pair (Computable.succ.comp (snd.comp hr)))
      ((Code.primrec₂_comp.to_comp.comp hc hd).pair (Computable.const 0))).to₂
  exact (Code.computable_recOn
    Computable.id (Computable.const (Code.zero, 0)) (Computable.const (Code.succ, 0))
    (Computable.const (Code.left, 0)) (Computable.const (Code.right, 0))
    ((Code.primrec₂_pair.to_comp.comp hc hd).pair (Computable.const 0)).to₂ hco
    ((Code.primrec₂_prec.to_comp.comp hc hd).pair (Computable.const 0)).to₂
    ((Code.primrec_rfind'.to_comp.comp (fst.comp snd)).pair (Computable.const 0)).to₂).of_eq
    (fun _ => rfl)

private theorem unpad_pad (c : Code) : unpad (pad c) = ((unpad c).1, (unpad c).2 + 1) := by
  change unpadComp c Code.id (unpad c) = _
  simp [unpadComp]

private theorem eval_unpad (c : Code) : (unpad c).1.eval = c.eval := by
  induction c with
  | comp c d ih _ =>
    by_cases h : encode d = encode Code.id
    · have hd : d = Code.id := encode_injective h
      subst d
      change (unpad (pad c)).1.eval = (pad c).eval
      rw [unpad_pad, eval_pad, ← ih]
    · change (unpadComp c d (unpad c)).1.eval = _
      simp [unpadComp, h]
  | zero | succ | left | right | pair _ _ _ _ | prec _ _ _ _ | rfind' _ _ => rfl

private def raiseCost (g : ℕ → ℕ → ℕ) (x n m : ℕ) : ℕ :=
  n.rec m fun _ k => max k (g x k) + 1

private theorem le_raiseCost (g : ℕ → ℕ → ℕ) (x n m : ℕ) : m ≤ raiseCost g x n m := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact ih.trans (Nat.le_succ_of_le (le_max_left (raiseCost g x n m) _))

private theorem computable_raiseCost {α : Type*} [Primcodable α] {g : ℕ → ℕ → ℕ}
    (hg : Computable₂ g) {x n m : α → ℕ} (hx : Computable x) (hn : Computable n)
    (hm : Computable m) : Computable fun a => raiseCost g (x a) (n a) (m a) := by
  have hk : Computable (fun q : α × (ℕ × ℕ) => q.2.2) := Computable.snd.comp Computable.snd
  exact Computable.nat_rec hn hm
    (Computable.succ.comp (Primrec.nat_max.to_comp.comp hk
      (hg.comp (hx.comp Computable.fst) hk))).to₂

private def paddingCost (g : ℕ → ℕ → ℕ) (c : Code) (x : ℕ) : Part ℕ :=
  (evalnFuel (unpad c).1 x).map (raiseCost g x (x - (unpad c).2))

private theorem computablePred_mem_paddingCost {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    ComputablePred fun (((c, x), m) : (Code × ℕ) × ℕ) => m ∈ paddingCost g c x := by
  refine (ForMathlib.ComputablePred.exists_lt
    (p := fun (q : (Code × ℕ) × ℕ) k => k ∈ evalnFuel (unpad q.1.1).1 q.1.2 ∧
      raiseCost g q.1.2 (q.1.2 - (unpad q.1.1).2) k = q.2)
    ?_ (Computable.succ.comp Computable.snd)).of_eq fun q => ?_
  · have hinput : Computable (fun q : ((Code × ℕ) × ℕ) × ℕ => q.1.1) :=
      Computable.fst.comp Computable.fst
    have hx := Computable.snd.comp hinput
    have hu := computable_unpad.comp (Computable.fst.comp hinput)
    exact ForMathlib.ComputablePred.and
      (fuelMeasure.computablePred_mem_cost_comp (Computable.fst.comp hu) hx Computable.snd)
      (ComputablePred.eq
        (computable_raiseCost hg hx (Primrec.nat_sub.to_comp.comp hx (Computable.snd.comp hu))
          Computable.snd)
        (Computable.snd.comp Computable.fst))
  · rcases q with ⟨⟨c, x⟩, m⟩
    change _ ↔ m ∈ (evalnFuel (unpad c).1 x).map (raiseCost g x (x - (unpad c).2))
    rw [Part.mem_map_iff]
    refine ⟨fun ⟨k, _, hk, hm⟩ => ⟨k, hk, hm⟩, fun ⟨k, hk, hm⟩ => ?_⟩
    exact ⟨k, Nat.lt_succ_of_le (hm ▸ le_raiseCost _ _ _ _), hk, hm⟩

private def paddingMeasure {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) : BlumMeasure where
  cost := paddingCost g
  dom_cost_iff c x := (dom_evalnFuel_iff _ _).trans (by rw [eval_unpad])
  computablePred_mem_cost := computablePred_mem_paddingCost hg

private theorem paddingCost_strict {g : ℕ → ℕ → ℕ} {c : Code} {x a b : ℕ}
    (hx : (unpad c).2 < x) (hb : b ∈ paddingCost g (pad c) x) (ha : a ∈ paddingCost g c x) :
    g x b < a := by
  obtain ⟨k, hk, rfl⟩ := (Part.mem_map_iff _).1 hb
  obtain ⟨l, hl, rfl⟩ := (Part.mem_map_iff _).1 ha
  rw [unpad_pad] at hk ⊢
  obtain rfl : k = l := Part.mem_unique hk hl
  have h : x - (unpad c).2 = x - ((unpad c).2 + 1) + 1 := by omega
  rw [h]
  exact Nat.lt_succ_of_le (le_max_right _ _)

/-- For every computable comparison `g`, there is a Blum measure on the fixed numbering
`Nat.Partrec.Code` and a computable map `p` preserving exact partial evaluation, such that
`g x b < a` for all sufficiently large `x` where the original cost is `a` and the transformed cost
is `b`. For a code computing a total function both costs are defined everywhere. This is a
uniform strengthening of [Odifreddi1999, Exercise VII.2.17(d)], which changes the numbering
and concludes that no total computable function has a best program up to `g`. -/
theorem exists_uniform_speedup_measure {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    ∃ (Φ : BlumMeasure) (p : Code → Code), Computable p ∧ (∀ c, (p c).eval = c.eval) ∧
      ∀ c, ∀ᶠ x in atTop, ∀ b ∈ Φ.cost (p c) x, ∀ a ∈ Φ.cost c x, g x b < a := by
  refine ⟨paddingMeasure hg, pad, Code.primrec₂_comp.to_comp.comp Computable.id
    (Computable.const Code.id), eval_pad, fun c => ?_⟩
  filter_upwards [eventually_gt_atTop (unpad c).2] with x hx b hb a ha
  exact paddingCost_strict hx hb ha

-- At input 1 and g(x, k) = k, padding zero once improves the cost from 3 to 2.
-- Padding again leaves it at 2, because the number of iterations has reached zero.
private example :
    3 ∈ paddingCost (fun _ k => k) Code.zero 1 ∧
      2 ∈ paddingCost (fun _ k => k) (pad Code.zero) 1 ∧
      2 ∈ paddingCost (fun _ k => k) (pad (pad Code.zero)) 1 := by
  have hf : 2 ∈ evalnFuel Code.zero 1 := mem_evalnFuel_iff.2 ⟨by simp [Code.evaln, guard], by
    intro j hj
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl <;> simp [Code.evaln, guard]⟩
  exact ⟨Part.mem_map _ hf, Part.mem_map _ hf, Part.mem_map _ hf⟩

end Cslib.BlumComplexity
