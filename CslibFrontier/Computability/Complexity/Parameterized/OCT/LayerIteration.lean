/-
Copyright (c) 2027 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ShadowOrder
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.MinorEncoding
import CslibFrontier.Computability.Complexity.Parameterized.OCT.LayerTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Iterating the OCT shadow selector on paired minors

The table lists retained vertices in increasing order and uses the supplied
port order in every row. At each degree, insert missing vertices, read the
corresponding rows, and sort the sets returned by the pivot machine before
continuing. The next scan therefore sees the prescribed order even in a tie.

## Main results

* `Cslib.Complexity.OCT.Layers.computableInPolyTime_layer` computes an ordered
  layer from the minor table, unary truncation parameter and target degree
  when the final monomial count is polynomially bounded.
-/

public section

namespace Cslib.Complexity.OCT.Layers

open Coefficients Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem layer_size {U S : Type*} [LinearOrder U] [Fintype U] [Fintype S] [DecidableEq S]
    {m n i k : ℕ} (u : Fin m ≃o U) (e : Fin n ≃ S) (d : ℕ) (a b : U → S → List ℤ)
    (hi : i ≤ k) :
    let F := layer (List.ofFn e) (List.ofFn e) d a b i
    (encFamily ((columns F).map (tag fun w => (u.symm w).val))).length ≤
      ((n + k - 1).choose k + 1) ^ 2 * (2 * (k * (2 * m + 1)) + 1) := by
  intro F
  apply length_encList_le_mul
  · rw [List.length_map, ← List.toFinset_card_of_nodup (columns_spec F).1, (columns_spec F).2]
    refine le_trans ?_ (Nat.pow_le_pow_left (length_codes_le n hi) 2)
    unfold F
    cases i with
    | zero => simp
    | succ i =>
      rw [layer_succ]
      refine (Pivot.card_run_le _ _ _ _).trans ((List.toFinset_card_le _).trans ?_)
      rw [List.length_product, codes_eq e, List.length_map, sq]
  · intro l hl
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hl
    apply length_encList_unary_le
    · rw [tag, List.length_map, Finset.length_sort]
      exact (layer_sized _ _ d a b i (mem_columns.mp hY)).le.trans hi
    · intro t ht
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ht
      exact (u.symm w).isLt.le

variable {α : Type} {enc : α ↪ List Bool} {U S : α → Type} [∀ x, LinearOrder (U x)]
  {m n : α → ℕ}

private theorem read_rows (u : ∀ x, Fin (m x) ≃o U x) (e : ∀ x, Fin (n x) ≃ S x)
    (a b : ∀ x, U x → S x → List ℤ) (ys : ∀ x, List (Finset (U x)))
    (ht : ComputableInPolyTime (fun x => List.ofFn fun i => List.ofFn fun j =>
      (a x (u x i) (e x j), b x (u x i) (e x j))) enc Weights.encMinorTable)
    (hy : ComputableInPolyTime
      (fun x => (ys x).map (tag fun w => ((u x).symm w).val)) enc encFamily) :
    ComputableInPolyTime (fun x => (ys x).map fun Y =>
      (tag (fun w => ((u x).symm w).val) Y,
        (Y.sort (· ≤ ·)).map fun w => List.ofFn fun j => (a x w (e x j), b x w (e x j))))
      enc (encList (encProd (encList encUnary) Weights.encMinorTable)) := by
  let t (x : α) := List.ofFn fun i => List.ofFn fun j =>
    (a x (u x i) (e x j), b x (u x i) (e x j))
  have read : ComputableInPolyTime (fun p : α × List ℕ =>
      (p.2, p.2.map fun i => (t p.1).getD i []))
      (encProd enc (encList encUnary)) (encProd (encList encUnary) Weights.encMinorTable) := by
    have pos := snd enc (encList encUnary)
    exact pos.prod (mapWithInput (f := fun p i => (t p.1).getD i []) pos
      (listGetDWithInput (ht.comp' ((fst _ _).comp' (fst _ _))) (snd _ _) []))
  refine (mapWithInput (f := fun x l => (l, l.map fun i => (t x).getD i [])) hy read).of_enc_eq
    fun x => ?_
  simp only [List.map_map, Function.comp_def, tag, t, List.getD_ofFn, OrderIso.apply_symm_apply]

/-- Compute the increasing position lists of the selected sets in column order.
A polynomial bound on the final monomial count suffices for every intermediate
degree, including degree zero when the alphabet is empty. The coefficient lists
need not satisfy a degree bound for the truncated computation itself. -/
theorem computableInPolyTime_layer [∀ x, Fintype (U x)] [∀ x, Fintype (S x)]
    [∀ x, DecidableEq (S x)] {d k : α → ℕ}
    (u : ∀ x, Fin (m x) ≃o U x) (e : ∀ x, Fin (n x) ≃ S x)
    (a b : ∀ x, U x → S x → List ℤ)
    (ht : ComputableInPolyTime (fun x => List.ofFn fun i => List.ofFn fun j =>
      (a x (u x i) (e x j), b x (u x i) (e x j))) enc Weights.encMinorTable)
    (hd : ComputableInPolyTime d enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hc : PolyBounded (fun x => (enc x).length) (fun x => (n x + k x - 1).choose (k x))) :
    let xs := fun x => List.ofFn (e x)
    ComputableInPolyTime (fun x =>
      (columns (layer (xs x) (xs x) (d x) (a x) (b x) (k x))).map
        (tag fun w => ((u x).symm w).val)) enc encFamily := by
  intro xs
  let F (x : α) := layer (xs x) (xs x) (d x) (a x) (b x)
  let v (x : α) (w : U x) := ((u x).symm w).val
  have hv (x : α) : StrictMono (v x) := fun _ _ h => (u x).symm.strictMono h
  have hm : ComputableInPolyTime m enc encUnary := by
    simpa only [List.length_ofFn] using length_list' ht
  refine iterate_reachable (fun x i => (columns (F x i)).map (tag (v x))) hk ?_ ?_
    (size := fun x => ((n x + k x - 1).choose (k x) + 1) ^ 2 * (2 * (k x * (2 * m x + 1)) + 1))
    (by growth_poly) (fun x _ hi => layer_size (u x) (e x) _ _ _ hi)
  · simp only [F, layer_zero]
    have start := computableInPolyTime_columns (enc := enc) v hv (fun _ => [∅]) (by
      simp only [List.map_cons, List.map_nil, tag, Finset.sort_empty]
      exact const [[]])
    simpa using start
  · intro δ src p i hp _ hi hprev
    let us := fun y => u (p y)
    have upper := computableInPolyTime_upShadow us (fun y => F (p y) (i y))
      (hm.comp' hp) hprev
    have input := read_rows us (fun y => e (p y)) (fun y => a (p y)) (fun y => b (p y))
      (fun y => columns (F (p y) (i y)).upShadow) (ht.comp' hp) upper
    obtain ⟨ys, hy, he⟩ := exists_computableInPolyTime_succ (j := i) (fun y => e (p y))
      (fun y => tag (v (p y))) (fun y => a (p y)) (fun y => b (p y)) (hd.comp' hp)
      (((hc.add (.const 1)).comp hp.polyBounded_length).mono fun y => by
        simpa only [length_codes] using length_codes_le (n (p y)) (hi y)) input
    simpa only [fun y => (he y).2] using
      computableInPolyTime_columns (fun y => v (p y)) (fun y => hv (p y)) ys hy

end Cslib.Complexity.OCT.Layers
