/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RegionSearch
public import CslibFrontier.Computability.Complexity.Problems.SAT.Declared
import CslibFrontier.Computability.Complexity.Parameterized.OCT.ConflictTime
import CslibFrontier.Computability.Complexity.Parameterized.OCT.CounterTime
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ExactOne.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTimeWithInput
import CslibFrontier.Tactic.PolyTime

/-!
# Generating the ordered SAT query of a compression region

The input lists need not be duplicate-free. State variables use the first position
of each vertex, while each occurrence is charged separately by the counter.
Padding uses a unary length. The deletion budget stays in binary.

## Main results

* `Cslib.Complexity.OCT.RegionSearch.declare_region` identifies the emitted
  declared formula with the actual padded query, in clause order.
* `Cslib.Complexity.OCT.RegionSearch.computableInPolyTime_declare` constructs it
  from the two vertex lists, edge tests, budget and padding length.

## References

Adapted from SiliconRaven's [ordered query construction][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeCNF.lean
-/

public section

namespace Cslib.Complexity.OCT.RegionSearch

open Cslib.Logic

variable {W H : Type*} [DecidableEq W] (G : Instance W H)

/-- Each listed vertex uses the three slots at its first occurrence, even when
the enumeration contains later copies. -/
theorem idxOf_labels_inl {u : W} (hu : u ∈ G.w) (s : Option Bool) :
    (CNF.labels G).idxOf (.inl (u, s)) =
      3 * G.w.idxOf u + s.elim 0 (fun b => b.toNat + 1) := by
  have hs : s ∈ [none, some false, some true] := by rcases s with _ | (_ | _) <;> simp
  unfold CNF.labels
  rw [List.idxOf_append_of_mem (List.mem_map.mpr
    ⟨(u, s), List.mem_product.mpr ⟨hu, hs⟩, rfl⟩),
    Cslib.ForMathlib.List.idxOf_map_of_injective Sum.inl_injective]
  generalize G.w = l at hu ⊢
  induction l with
  | nil => contradiction
  | cons v xs ih =>
    rw [List.product_cons]
    by_cases h : v = u
    · subst v
      rcases s with _ | (_ | _) <;> simp [Option.elim]
    · rw [List.idxOf_append_of_notMem (by simp [Ne.symm h]), List.idxOf_cons_ne _ h,
        ih (List.mem_of_ne_of_mem (Ne.symm h) hu)]
      simp [Nat.mul_succ, Nat.add_assoc, Nat.add_comm]

private theorem aux_pos (j : Fin (20 * G.w.length)) :
    (CNF.labels G).idxOf (.inr j) = 3 * G.w.length + j.val := by
  unfold CNF.labels
  rw [List.idxOf_append_of_notMem (by simp),
    Cslib.ForMathlib.List.idxOf_map_of_injective Sum.inr_injective]
  simp [List.length_product, Nat.mul_comm]

variable [DecidableEq H] [DecidableRel G.inside] [DecidableRel G.cross]
  [DecidableRel G.outside]

private theorem budgeted_eq (allW : ∀ u, u ∈ G.w) (k : ℕ) :
    (CNF.budgeted G k).relabel (CNF.labels G).idxOf =
      (CNF.formula G).relabel (fun x => 3 * G.w.idxOf x.1 + x.2.elim 0 (fun b => b.toNat + 1)) ++
      Counter.emit (G.w.map (fun u => 3 * G.w.idxOf u)) k (3 * G.w.length) := by
  rw [CNF.budgeted, Counter.emit_formula]
  change List.map _ (_ ++ _) = _
  rw [List.map_append]
  apply congrArg₂ (· ++ ·)
  · refine (PL.CNF.relabel_comp _ _ _).trans ?_
    apply congrArg (fun a => PL.CNF.relabel a (CNF.formula G))
    exact funext fun x => idxOf_labels_inl G (allW x.1) x.2
  · refine (PL.CNF.relabel_comp _ _ _).trans ?_
    apply congrArg (fun a => PL.CNF.relabel a (Counter.formula G.w k))
    funext x
    cases x with
    | inl u => exact idxOf_labels_inl G (allW u) none
    | inr j => exact aux_pos G j

private theorem pad_eq {m : ℕ} (F : SatSearch.Formula m) :
    (SatSearch.pad F).relabel Fin.val =
      F.relabel Fin.val ++ (List.range m).map (fun i => [(i, true), (i, false)]) := by
  simp only [SatSearch.pad, PL.CNF.relabel, List.map_append, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- Compute a declared SAT instance using the positions in the two lists.
The state labels precede the auxiliary pool, with extra padding at the end. -/
@[expose] def declare (k extra : ℕ) : DeclaredCNF :=
  let n := 23 * G.w.length + extra
  ⟨n, (CNF.formula G).relabel (fun x => 3 * G.w.idxOf x.1 + x.2.elim 0 (fun b => b.toNat + 1)) ++
    Counter.emit (G.w.map (fun u => 3 * G.w.idxOf u)) k (3 * G.w.length) ++
    (List.range n).map (fun i => [(i, true), (i, false)])⟩

/-- The declared formula is exactly the one sent to the clocked SAT scan,
including the order of clauses and the occurrence padding. -/
theorem declare_region (hw : ∀ u, u ∈ G.w) (hh : ∀ v, v ∈ G.h) (k : ℕ)
    (J : Finset H) (extra : ℕ) :
    let R := CNF.region G J
    declare R k extra = ⟨(CNF.labels R).length + extra,
      (query G hw hh k J extra).relabel Fin.val⟩ := by
  intro R
  unfold declare query
  dsimp only
  rw [pad_eq, PL.CNF.relabel_comp]
  congr 1
  · rw [CNF.labels_length]
  refine congrArg₂ (· ++ ·) ?_ (by rw [CNF.labels_length])
  symm
  convert budgeted_eq R (CNF.region_all G J hw hh).1 k using 1
  simp only [SatSearch.index, List.idxOf, Lean.Grind.beq_eq_decide_eq, Fin.castAdd_mk,
    Function.Embedding.coeFn_mk, Function.comp_def]
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

section

variable {α W H : Type} [DecidableEq W] [DecidableEq H] {enc : α ↪ List Bool}
    {ew : W ↪ List Bool} {eh : H ↪ List Bool} {A : α → Instance W H}
    [∀ a, DecidableRel (A a).inside] [∀ a, DecidableRel (A a).cross]
    [∀ a, DecidableRel (A a).outside]

/-- Produce the declared formula in polynomial time from the vertex lists
and the three edge predicates. Neither a component oracle nor the given
interior coloring needs to be computed by the caller. -/
theorem computableInPolyTime_declare {k extra : α → ℕ}
    (hw : ComputableInPolyTime (fun a => (A a).w) enc (encList ew))
    (hh : ComputableInPolyTime (fun a => (A a).h) enc (encList eh))
    (hin : ComputableInPolyTime (fun p : α × W × W => decide ((A p.1).inside p.2.1 p.2.2))
      (encProd enc (encProd ew ew)) encBool)
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((A p.1).cross p.2.1 p.2.2))
      (encProd enc (encProd ew eh)) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((A p.1).outside p.2.1 p.2.2))
      (encProd enc (encProd eh eh)) encBool)
    (hk : ComputableInPolyTime k enc encNat) (he : ComputableInPolyTime extra enc encUnary) :
    ComputableInPolyTime (fun a => declare (A a) (k a) (extra a)) enc encDeclaredCNF := by
  have hbad := CNF.computableInPolyTime_bad hh hin hcross hout
  let ev := encProd ew (encSilentOption encBool)
  have hform : ComputableInPolyTime (fun a => CNF.formula (A a)) enc (PL.encCNFOver ev) := by
    unfold CNF.formula
    simp only [SProd.sprod, List.product]
    polytime
  have hrel : ComputableInPolyTime (fun p : α × CNF.Var W =>
      3 * (A p.1).w.idxOf p.2.1 + p.2.2.elim 0 (fun b => b.toNat + 1))
      (encProd enc ev) encNat := by
    polytime
  have hc := PL.CNF.computableInPolyTime_relabelWithInput hform
    (f := fun a x => 3 * (A a).w.idxOf x.1 + x.2.elim 0 (fun b => b.toNat + 1)) hrel
  unfold declare
  polytime

end

end Cslib.Complexity.OCT.RegionSearch
