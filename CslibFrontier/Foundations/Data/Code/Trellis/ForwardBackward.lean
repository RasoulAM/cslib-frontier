/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TrellisEncoder
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# The forward and backward recursions on a trellis

Give each branch of a trellis a weight that may change from one time to the next, and each path the
product of the weights of its branches. The number of paths grows exponentially with their length.
The sum of the weights of all paths that carry a given tag at a given time can still be found with
one pass over the trellis in each direction, which is the core of the algorithm of Bahl, Cocke,
Jelinek and Raviv.

The source derives the recursions for probabilities from the Markov property. They hold for weights
in any semiring and for any initial and final weights of the states, which is the form proved here.
The probabilities are in `CslibFrontier.Probability.Coding.ForwardBackward`.

For weighted automata, `Cslib.Automata.Weighted.Rep.tail` and `Rep.shift_series` are the backward
recursion and the exchange of the two recursions in matrix form. The recursions here run over the
tags of an `Encoder` instead. A matrix entry adds the weights of all branches between two states,
but decoding a tag needs the branches one by one.

## Main definitions

* `Cslib.Code.Trellis.Encoder.pathWeight`: the product of the branch weights along a path.
* `Cslib.Code.Trellis.Encoder.forward`: the forward recursion, [ProakisSalehi2008], (8.8–10).
* `Cslib.Code.Trellis.Encoder.backward`: the backward recursion, [ProakisSalehi2008], (8.8–13).

## Main results

* `Cslib.Code.Trellis.Encoder.sum_pathWeight_eq_forward_backward`: the total weight of the paths
  with tag `a` at time `i` is the sum over the states of forward weight, branch weight and backward
  weight.

## References

* [J. G. Proakis and M. Salehi, *Digital Communications*][ProakisSalehi2008], §8.8, pp. 541–544
-/

@[expose] public section

namespace Cslib.Code.Trellis.Encoder

variable {σ α β R : Type*} [Semiring R] (G : Encoder σ α β)

/-- The product of the branch weights along the path with the given tags. The list holds one weight
function per time, applied to the state before the branch and to its tag. If the lists have
different lengths, the rest of the longer one is ignored. -/
def pathWeight : σ → List (σ → α → R) → List α → R
  | s, w :: ws, a :: u => w s a * pathWeight (G.tr s a) ws u
  | _, _, _ => 1

variable [Fintype α]

private def backwardRec (f : σ → R) : List (σ → α → R) → σ → R
  | [], s => f s
  | w :: ws, s => ∑ a, w s a * backwardRec f ws (G.tr s a)

/-- The backward recursion: the total weight of the ways to continue from a state to the end,
starting from the final weights `f`. Each time layer tabulates the states reachable from the start
state so shared suffixes are evaluated once. -/
def backward [DecidableEq σ] (f : σ → R) (ws : List (σ → α → R)) (s : σ) : R :=
  let res :=
    ws.foldl
      (fun (p : Finset σ × List ((σ → α → R) × Finset σ)) w =>
        (p.1.biUnion fun u => Finset.univ.image (G.tr u), (w, p.1) :: p.2))
      ({s}, [])
  let tbl :=
    res.2.foldl
      (fun (next : Multiset (σ × R)) p =>
        p.2.val.map fun u =>
          (u, ∑ a, p.1 u a * (next.map fun q => if q.1 = G.tr u a then q.2 else 0).sum))
      (res.1.val.map fun u => (u, f u))
  (tbl.map fun q => if q.1 = s then q.2 else 0).sum

private theorem sum_map_ite_eq [DecidableEq σ] (S : Finset σ) (h : σ → R) (v : σ) :
    ((S.val.map fun u => (u, h u)).map fun q => if q.1 = v then q.2 else 0).sum =
      if v ∈ S then h v else 0 := by
  rw [Multiset.map_map]
  exact Finset.sum_ite_eq' S v h

private theorem backward_foldl_eq [DecidableEq σ] (f : σ → R) :
    ∀ (ws : List (σ → α → R)) (S : Finset σ) (acc : List ((σ → α → R) × Finset σ)),
      let res :=
        ws.foldl
          (fun (p : Finset σ × List ((σ → α → R) × Finset σ)) w =>
            (p.1.biUnion fun u => Finset.univ.image (G.tr u), (w, p.1) :: p.2))
          (S, acc)
      res.2.foldl
        (fun (next : Multiset (σ × R)) p =>
          p.2.val.map fun u =>
            (u, ∑ a, p.1 u a * (next.map fun q => if q.1 = G.tr u a then q.2 else 0).sum))
        (res.1.val.map fun u => (u, f u)) =
      acc.foldl
        (fun (next : Multiset (σ × R)) p =>
          p.2.val.map fun u =>
            (u, ∑ a, p.1 u a * (next.map fun q => if q.1 = G.tr u a then q.2 else 0).sum))
        (S.val.map fun u => (u, G.backwardRec f ws u))
  | [], _, _ => rfl
  | w :: ws, S, acc => by
    simp only [List.foldl_cons]
    rw [backward_foldl_eq f ws]
    simp only [List.foldl_cons]
    refine congrArg (acc.foldl _) (Multiset.map_congr rfl fun u hu => congrArg (u, ·) ?_)
    refine Finset.sum_congr rfl fun a _ => congrArg (w u a * ·) ?_
    have hmem : G.tr u a ∈ S.biUnion fun v => Finset.univ.image (G.tr v) :=
      Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    simp only [sum_map_ite_eq, hmem, ↓reduceIte]

private theorem backward_eq_backwardRec [DecidableEq σ] (f : σ → R)
    (ws : List (σ → α → R)) (s : σ) :
    G.backward f ws s = G.backwardRec f ws s := by
  simp only [backward, backward_foldl_eq, List.foldl_nil, sum_map_ite_eq, Finset.mem_singleton,
    ↓reduceIte]

/-- Over an empty weight list, the backward recursion returns the final weight. -/
@[simp] theorem backward_nil [DecidableEq σ] (f : σ → R) (s : σ) :
    G.backward f [] s = f s := by
  simp [backward_eq_backwardRec, backwardRec]

/-- One step of the backward recursion sums branch weights times destination continuations. -/
@[simp] theorem backward_cons [DecidableEq σ] (f : σ → R) (w : σ → α → R)
    (ws : List (σ → α → R)) (s : σ) :
    G.backward f (w :: ws) s = ∑ a, w s a * G.backward f ws (G.tr s a) := by
  simp [backward_eq_backwardRec, backwardRec]

variable [Fintype σ] [DecidableEq σ]

/-- The forward recursion: the total weight of the ways to reach a state, starting from the initial
weights `g`. Each time layer is tabulated across the state space so shared prefixes are evaluated
once. -/
@[macro_inline] def forward (g : σ → R) (ws : List (σ → α → R)) : σ → R :=
  let tbl : Multiset (σ × R) :=
    ws.foldl
      (fun prev w =>
        (Finset.univ : Finset σ).val.map fun t =>
          (t, (prev.map fun p => ∑ a, if G.tr p.1 a = t then p.2 * w p.1 a else 0).sum))
      ((Finset.univ : Finset σ).val.map fun u => (u, g u))
  fun t => (tbl.map fun p => if p.1 = t then p.2 else 0).sum

private theorem forward_foldl_eq :
    ∀ (ws : List (σ → α → R)) (g : σ → R),
      ws.foldl
        (fun (prev : Multiset (σ × R)) w =>
          (Finset.univ : Finset σ).val.map fun t =>
            (t, (prev.map fun p => ∑ a, if G.tr p.1 a = t then p.2 * w p.1 a else 0).sum))
        ((Finset.univ : Finset σ).val.map fun u => (u, g u)) =
      (Finset.univ : Finset σ).val.map fun u =>
        (u, ws.foldl (fun g w t => ∑ s, ∑ a, if G.tr s a = t then g s * w s a else 0) g u)
  | [], _ => rfl
  | w :: ws, g => by
    simp only [List.foldl_cons, Multiset.map_map]
    exact forward_foldl_eq ws _

private theorem forward_eq_foldl (g : σ → R) (ws : List (σ → α → R)) :
    G.forward g ws =
      ws.foldl (fun g w t => ∑ s, ∑ a, if G.tr s a = t then g s * w s a else 0) g := by
  funext t
  simp only [forward, forward_foldl_eq, sum_map_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Over an empty weight list, the forward recursion returns the initial weights. -/
@[simp] theorem forward_nil (g : σ → R) :
    G.forward g [] = g := by
  simp [forward_eq_foldl]

/-- One step of the forward recursion updates the state weights by one layer of transitions. -/
@[simp] theorem forward_cons (g : σ → R) (w : σ → α → R) (ws : List (σ → α → R)) :
    G.forward g (w :: ws) =
      G.forward (fun t => ∑ s, ∑ a, if G.tr s a = t then g s * w s a else 0) ws := by
  simp [forward_eq_foldl]

omit [Fintype σ] in
/-- The backward recursion sums the weights of all paths. -/
theorem backward_ofFn (f : σ → R) : ∀ {n : ℕ} (w : Fin n → σ → α → R) (s : σ),
    G.backward f (List.ofFn w) s =
      ∑ u : Fin n → α, G.pathWeight s (List.ofFn w) (List.ofFn u) * f (G.mtr s (List.ofFn u))
  | 0, w, s => by simp [pathWeight]
  | n + 1, w, s => by
    rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    change _ = ∑ a, ∑ u : Fin n → α, G.pathWeight s (List.ofFn w) (List.ofFn (Fin.cons a u)) *
      f (G.mtr s (List.ofFn (Fin.cons a u : Fin (n + 1) → α)))
    simp [pathWeight, backward_ofFn, Finset.mul_sum, mul_assoc, FLTS.mtr]

/-- Moving a layer from the backward to the forward recursion does not change the total. -/
private theorem sum_mul_backward_append (f g : σ → R) (ws vs : List (σ → α → R)) :
    ∑ s, g s * G.backward f (ws ++ vs) s = ∑ s, G.forward g ws s * G.backward f vs s := by
  induction ws generalizing g with
  | nil => simp
  | cons w ws ih =>
    rw [forward_cons, ← ih]
    simp only [List.cons_append, backward_cons, Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (s : σ) _ => ?_
    rw [Finset.sum_comm]
    simp [mul_assoc]

omit [Fintype α] [Fintype σ] [DecidableEq σ] in
/-- Giving weight zero to the other tags at time `i` keeps exactly the paths with tag `a` there. -/
private theorem pathWeight_update [DecidableEq α] (a : α) : ∀ {n : ℕ} (w : Fin n → σ → α → R)
    (i : Fin n) (s : σ) (u : Fin n → α),
    G.pathWeight s (List.ofFn (Function.update w i fun s b => if b = a then w i s b else 0))
      (List.ofFn u) = if u i = a then G.pathWeight s (List.ofFn w) (List.ofFn u) else 0
  | n + 1, w, i, s, u => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pathWeight, Function.update_of_ne]
    · have h := pathWeight_update a (fun k => w k.succ) j (G.tr s (u 0)) (fun k => u k.succ)
      have hu : (fun k : Fin n => Function.update w j.succ
          (fun s b => if b = a then w j.succ s b else 0) k.succ) =
          Function.update (fun k => w k.succ) j fun s b => if b = a then w j.succ s b else 0 :=
        Function.update_comp_eq_of_injective w (Fin.succ_injective n) j _
      rw [List.ofFn_succ, List.ofFn_succ, pathWeight, hu, h]
      simp [pathWeight, Function.update_of_ne (Fin.succ_ne_zero j).symm]

/-- **Forward–backward identity**, [ProakisSalehi2008], (8.8–3) and (8.8–8). Start in state `s` with
weight `g s` and end in state `t` with weight `f t`. The total weight of the paths with tag `a` at
time `i` is found from the two recursions and the branches at that time. -/
theorem sum_pathWeight_eq_forward_backward [DecidableEq α] (g f : σ → R) {n : ℕ}
    (w : Fin n → σ → α → R) (i : Fin n) (a : α) :
    ∑ s, g s * ∑ u : Fin n → α with u i = a,
        G.pathWeight s (List.ofFn w) (List.ofFn u) * f (G.mtr s (List.ofFn u)) =
      ∑ s, G.forward g ((List.ofFn w).take i) s * w i s a *
        G.backward f ((List.ofFn w).drop (i + 1)) (G.tr s a) := by
  set v : σ → α → R := fun s b => if b = a then w i s b else 0
  have hv : List.ofFn (Function.update w i v) =
      (List.ofFn w).take i ++ v :: (List.ofFn w).drop (i + 1) := by
    rw [← List.set_eq_take_cons_drop v (by simp)]
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]
  calc _ = ∑ s, g s * G.backward f (List.ofFn (Function.update w i v)) s := by
        simp only [backward_ofFn, v, pathWeight_update, ite_mul, zero_mul, Finset.sum_filter]
    _ = _ := by
        rw [hv, sum_mul_backward_append]
        simp [v, mul_assoc]

end Cslib.Code.Trellis.Encoder
