/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ClockedRecovery
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.QueryTime
import CslibFrontier.Computability.Complexity.Parameterized.OCT.Promotion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Building the SAT scan input from a list of regions

A tag can store a region as a bit mask. Keep the tags in input order, promote
their vertices and generate the padded declared formulas. The number of tags
contributes to input size. Producing the family of candidate regions is separate.

## Main results

* `Cslib.Complexity.OCT.RegionSearch.computableInPolyTime_jobs` implements promotion and
  query generation from list and edge access, region membership and the two budgets.
* `Cslib.Complexity.OCT.Fuel.run_eq_jobs` identifies the scan after decoding the
  winning tag and witness with the fuel evaluator for the original graph.

## References

Adapted from SiliconRaven's [region list construction][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeRegionList.lean
-/

public section

namespace Cslib.Complexity.OCT

open Cslib.Logic Turing.MultiTapeTM
open CNF (promote)

namespace RegionSearch

variable {W H β : Type*} [DecidableEq W] [DecidableEq H]
    (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]

/-- Build one tagged job per region with target arity `n`. If this target is too
small the original variables are all retained. Tags need not be distinct. -/
@[expose] def jobs (k n : ℕ) (region : β → Finset H) (tags : List β) :
    List (β × DeclaredCNF) :=
  tags.map fun b =>
    let R := promote G (region b)
    (b, declare R k (n - 23 * R.w.length))

section

variable {α W H β : Type} [DecidableEq W] [DecidableEq H] {enc : α ↪ List Bool}
  {ew : W ↪ List Bool} {eh : H ↪ List Bool} {eb : β ↪ List Bool}
  {A : α → Instance W H} [∀ a, DecidableRel (A a).inside]
  [∀ a, DecidableRel (A a).cross] [∀ a, DecidableRel (A a).outside]

/-- Compute the ordered inputs of the SAT scan. The graph, tag list and region
membership tests share the same input. The arity target is unary, while the
deletion budget is binary. -/
theorem computableInPolyTime_jobs {k n : α → ℕ} {region : α → β → Finset H}
    {tags : α → List β}
    (hw : ComputableInPolyTime (fun a => (A a).w) enc (encList ew))
    (hh : ComputableInPolyTime (fun a => (A a).h) enc (encList eh))
    (hin : ComputableInPolyTime (fun p : α × W × W => decide ((A p.1).inside p.2.1 p.2.2))
      (encProd enc (encProd ew ew)) encBool)
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((A p.1).cross p.2.1 p.2.2))
      (encProd enc (encProd ew eh)) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((A p.1).outside p.2.1 p.2.2))
      (encProd enc (encProd eh eh)) encBool)
    (hk : ComputableInPolyTime k enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime tags enc (encList eb))
    (hm : ComputableInPolyTime (fun p : α × β × H => decide (p.2.2 ∈ region p.1 p.2.1))
      (encProd enc (encProd eb eh)) encBool) :
    ComputableInPolyTime (fun a => jobs (A a) (k a) (n a) (region a) (tags a))
      enc (encList (encProd eb encDeclaredCNF)) := by
  let R (p : α × β) := promote (A p.1) (region p.1 p.2)
  let et := encSum ew eh
  let ep := encProd enc eb
  have hw' : ComputableInPolyTime (fun p => (R p).w) ep (encList et) := by
    polytime [R, promote]
  have hh' : ComputableInPolyTime (fun p => (R p).h) ep (encList eh) := by
    polytime [R, promote]
  have hi : ComputableInPolyTime (fun p : (α × β) × (W ⊕ H) × (W ⊕ H) =>
      decide ((R p.1).inside p.2.1 p.2.2)) (encProd ep (encProd et et)) encBool := by
    have h : ComputableInPolyTime (fun p : (α × β) × (W ⊕ H) × (W ⊕ H) =>
        p.2.1.elim
          (fun u => p.2.2.elim (fun v => decide ((A p.1.1).inside u v))
            (fun z => decide ((A p.1.1).cross u z)))
          (fun v => p.2.2.elim (fun u => decide ((A p.1.1).cross u v))
            (fun z => decide ((A p.1.1).outside v z))))
        (encProd ep (encProd et et)) encBool := by polytime
    apply h.of_enc_eq
    rintro ⟨a, (_ | _), (_ | _)⟩ <;> rfl
  have hc : ComputableInPolyTime (fun p : (α × β) × (W ⊕ H) × H =>
      decide ((R p.1).cross p.2.1 p.2.2)) (encProd ep (encProd et eh)) encBool := by
    have h : ComputableInPolyTime (fun p : (α × β) × (W ⊕ H) × H =>
        p.2.1.elim (fun u => decide ((A p.1.1).cross u p.2.2))
          (fun v => decide ((A p.1.1).outside v p.2.2 ∨ (A p.1.1).outside p.2.2 v)))
        (encProd ep (encProd et eh)) encBool := by polytime
    apply h.of_enc_eq
    rintro ⟨a, (_ | _), z⟩ <;> rfl
  have ho : ComputableInPolyTime (fun p : (α × β) × H × H =>
      decide ((R p.1).outside p.2.1 p.2.2)) (encProd ep (encProd eh eh)) encBool :=
    hout.comp' (g := fun p : (α × β) × H × H => (p.1.1, p.2)) (by polytime)
  have hd := computableInPolyTime_declare (A := R) hw' hh' hi hc ho
    (k := fun p => k p.1) (extra := fun p => n p.1 - 23 * (R p).w.length)
    (by polytime) (by polytime)
  polytime [jobs]

end
end RegionSearch

open SatSearch RegionSearch

/-- Decode the winning tag and its assignment bits, preserving timeout, negative
answers and a successful empty witness. Multiple tags may denote the same region. -/
theorem Fuel.run_eq_jobs {W H β : Type*} [DecidableEq W] [DecidableEq H]
    (G : Instance W H) (hw : ∀ u, u ∈ G.w) (hh : ∀ v, v ∈ G.h)
    [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
    (check : PL.CNF ℕ × ℕ → Option Bool) (t k n : ℕ)
    (region : β → Finset H) (tags : List β) :
    let decode := fun p : β × List Bool =>
      let J := region p.1
      let idx := index _ (CNF.labels_all _ (CNF.region_all G J hw hh).1)
        (n - (CNF.labels (CNF.region G J)).length)
      CNF.recover G J (fun x => p.2[(idx x).val]?.getD false)
    Fuel.run (fun u _ F => check (F.relabel Fin.val, u)) t G hw hh k n (tags.map region) =
      (scan check t (jobs G k n region tags)).map (Option.map decode) := by
  intro decode
  have width (J : Finset H) : (promote G J).w.length = (CNF.region G J).w.length := by
    simp [promote, CNF.region]
  rw [Fuel.run_eq_scan]
  let pair (J : Finset H) :=
    let extra := n - (CNF.labels (CNF.region G J)).length
    (J, DeclaredCNF.mk ((CNF.labels (CNF.region G J)).length + extra)
      ((query G hw hh k J extra).relabel Fin.val))
  have map_jobs : (tags.map region).map pair =
      (jobs G k n region tags).map (Prod.map region id) := by
    simp only [jobs, List.map_map, Function.comp_def, Prod.map, id_eq, pair, width,
      declare_promote, declare_region G hw hh, ← CNF.labels_length]
  change (scan check t ((tags.map region).map pair)).map _ = _
  rw [map_jobs, scan_map]
  simp only [Option.map_map, Function.comp_def]
  rfl

end Cslib.Complexity.OCT
