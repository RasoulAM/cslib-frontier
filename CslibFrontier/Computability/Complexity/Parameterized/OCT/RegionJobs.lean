/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.ClockedRecovery
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Promotion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Parameterized.OCT.ConflictTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Tactic.PolyTime

/-!
# Building SAT queries and decoding the selected region witness

A tag can store a region as a bit mask. Keep the tags in input order, promote
their vertices and generate the padded declared formulas. The number of tags
contributes to input size. Producing the family of candidate regions is separate.

## Main results

* `Cslib.Complexity.OCT.RegionSearch.computableInPolyTime_jobs` implements promotion and
  query generation from list and edge access, region membership and the two budgets.
* `Cslib.Complexity.OCT.Fuel.run_eq_jobs` identifies the scan after decoding the
  winning tag and witness with the fuel evaluator for the original graph.
* `Cslib.Complexity.OCT.RegionSearch.computableInPolyTime_readWitness` computes
  the four certificate rows from the selected tag and assignment bits.
* `Cslib.Complexity.OCT.RegionSearch.exists_clocked_scanRows` composes query generation,
  the clocked scan and witness decoding without requiring complete lists.
* `Cslib.Complexity.OCT.RegionSearch.scanRows_map` proves that renaming both vertex lists
  preserves every row, including the colors obtained by component extension.
* `Cslib.Complexity.OCT.Fuel.run_rows` identifies that result on complete lists.

## References

Adapted from SiliconRaven's [region list construction][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeRegionList.lean
-/

public section

namespace Cslib.Complexity.OCT

open Cslib.Logic Turing.MultiTapeTM
open CNF (promote)

/-- The four bit strings of a compression certificate in the original list order. -/
structure AssignmentRows where
  /-- Boundary deletions. -/
  deleteBoundary : List Bool
  /-- Boundary colors. -/
  colorBoundary : List Bool
  /-- Interior deletions. -/
  deleteInterior : List Bool
  /-- Interior colors. -/
  colorInterior : List Bool

/-- Boundary deletions, boundary colors, interior deletions and interior colors.
The first three words are framed and the last occupies the remaining bits. -/
enc_structure encAssignmentRows : AssignmentRows where
  deleteBoundary : encBits,
  colorBoundary : encBits,
  deleteInterior : encBits,
  colorInterior : encBits

/-- Ordered deletion and color words for the boundary, then for the interior.
A repeated vertex contributes the same bits at each of its occurrences. -/
@[expose] def Iterative.Assignment.rows {W H : Type*} (G : Instance W H)
    (a : Iterative.Assignment W H) : AssignmentRows :=
  ⟨G.w.map a.deleteBoundary, G.w.map a.colorBoundary,
    G.h.map a.deleteInterior, G.h.map a.colorInterior⟩

namespace RegionSearch

variable {W H β : Type*} [DecidableEq W] [DecidableEq H]
    (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]

/-- A graph input followed by two vertex names, or by a region tag and a vertex.
The input and first argument are framed. The second argument fills the remaining bits. -/
abbrev encProbe {α U V : Type} (enc : α ↪ List Bool) (eu : U ↪ List Bool)
    (ev : V ↪ List Bool) : α × U × V ↪ List Bool :=
  encProd enc (encProd eu ev)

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

omit [DecidableEq W] [∀ a, DecidableRel (A a).inside] in
private theorem promote_access {region : α → β → Finset H}
    (hw : ComputableInPolyTime (fun a => (A a).w) enc (encList ew))
    (hh : ComputableInPolyTime (fun a => (A a).h) enc (encList eh))
    (hm : ComputableInPolyTime (fun p : α × β × H => decide (p.2.2 ∈ region p.1 p.2.1))
      (encProbe enc eb eh) encBool)
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((A p.1).cross p.2.1 p.2.2))
      (encProbe enc ew eh) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((A p.1).outside p.2.1 p.2.2))
      (encProbe enc eh eh) encBool) :
    let R (p : α × β) := promote (A p.1) (region p.1 p.2)
    let et := encSum ew eh
    let ep := encProd enc eb
    ComputableInPolyTime (fun p => (R p).w) ep (encList et) ∧
    ComputableInPolyTime (fun p => (R p).h) ep (encList eh) ∧
    ComputableInPolyTime (fun p : (α × β) × (W ⊕ H) × H =>
      decide ((R p.1).cross p.2.1 p.2.2)) (encProd ep (encProd et eh)) encBool ∧
    ComputableInPolyTime (fun p : (α × β) × H × H =>
      decide ((R p.1).outside p.2.1 p.2.2)) (encProd ep (encProd eh eh)) encBool := by
  intro R et ep
  refine ⟨?_, ?_, ?_, hout.comp' (g := fun p : (α × β) × H × H => (p.1.1, p.2)) (by polytime)⟩
  · polytime [R, promote]
  · polytime [R, promote]
  have h : ComputableInPolyTime (fun p : (α × β) × (W ⊕ H) × H =>
      p.2.1.elim (fun u => decide ((A p.1.1).cross u p.2.2))
        (fun v => decide ((A p.1.1).outside v p.2.2 ∨ (A p.1.1).outside p.2.2 v)))
      (encProd (encProd enc eb) (encProd (encSum ew eh) eh)) encBool := by polytime
  apply h.of_enc_eq
  rintro ⟨a, (_ | _), z⟩ <;> rfl

omit [∀ a, DecidableRel (A a).inside] in
/-- Compute all four words from a tagged assignment, with no completeness
assumptions on the vertex lists. This also works with arbitrary numerical names.
Only the crossing and interior edges are needed for decoding. -/
theorem computableInPolyTime_readWitness {region : α → β → Finset H}
    (hw : ComputableInPolyTime (fun a => (A a).w) enc (encList ew))
    (hh : ComputableInPolyTime (fun a => (A a).h) enc (encList eh))
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((A p.1).cross p.2.1 p.2.2))
      (encProbe enc ew eh) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((A p.1).outside p.2.1 p.2.2))
      (encProbe enc eh eh) encBool)
    (hb : ComputableInPolyTime (fun p : α × H => (A p.1).base p.2) (encProd enc eh) encBool)
    (hm : ComputableInPolyTime (fun p : α × β × H => decide (p.2.2 ∈ region p.1 p.2.1))
      (encProbe enc eb eh) encBool) :
    ComputableInPolyTime (fun p : α × β × List Bool =>
      (readWitness (A p.1) (region p.1 p.2.1) p.2.2).rows (A p.1))
      (encProd enc (encProd eb encBits))
      encAssignmentRows := by
  let R (p : α × β) := promote (A p.1) (region p.1 p.2)
  let et := encSum ew eh
  let ep := encProd enc eb
  obtain ⟨hw', hh', hc, ho⟩ := promote_access hw hh hm hcross hout
  have hm' := CNF.computableInPolyTime_mem_component hh' ho
  have hb' : ComputableInPolyTime (fun p : (α × β) × H =>
      (R p.1).base p.2) (encProd ep eh) encBool :=
    hb.comp' (g := fun p : (α × β) × H => (p.1.1, p.2)) (by polytime)
  let del (x : α × β) (bs : List Bool) (v : W ⊕ H) :=
    bs.getD (3 * (R x).w.idxOf v) false
  let col (x : α × β) (bs : List Bool) (v : W ⊕ H) :=
    bs.getD (3 * (R x).w.idxOf v + 2) false
  have bits := ComputableInPolyTime.snd ep (encProd encBits et)
  have pos := ComputableInPolyTime.idxOfWithInput
    (hw'.comp' (ComputableInPolyTime.fst ep (encProd encBits et))) bits.snd'
  have offset := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) pos
  have hd : ComputableInPolyTime (fun p : (α × β) × List Bool × (W ⊕ H) =>
      del p.1 p.2.1 p.2.2) (encProd ep (encProd encBits et)) encBool := by
    simpa only [del, List.idxOf, Lean.Grind.beq_eq_decide_eq] using
      ComputableInPolyTime.bitsGetDWithInput bits.fst' offset false
  have hl : ComputableInPolyTime (fun p : (α × β) × List Bool × (W ⊕ H) =>
      col p.1 p.2.1 p.2.2) (encProd ep (encProd encBits et)) encBool := by
    simpa only [col, List.idxOf, Lean.Grind.beq_eq_decide_eq] using
      ComputableInPolyTime.bitsGetDWithInput bits.fst'
        (offset.unary_add' (ComputableInPolyTime.const 2)) false
  let ext (x : α × β) (bs : List Bool) := CNF.extension (R x) (del x bs) (col x bs)
  have he : ComputableInPolyTime (fun p : (α × β) × List Bool × H =>
      ext p.1 p.2.1 p.2.2)
      (encProd ep (encProd encBits eh)) encBool := by
    polytime [ext, CNF.extension]
  change ComputableInPolyTime (fun p : α × β × List Bool =>
      let x := (p.1, p.2.1)
      let b := p.2.2
      AssignmentRows.mk
        ((A p.1).w.map fun v => del x b (.inl v))
        ((A p.1).w.map fun v => col x b (.inl v))
        ((A p.1).h.map fun v => if v ∈ region p.1 p.2.1 then del x b (.inr v) else false)
        ((A p.1).h.map fun v => if v ∈ region p.1 p.2.1 then col x b (.inr v) else ext x b v))
      _ _
  dsimp only
  apply encAssignmentRows_mk_polyTime
  all_goals apply (bits_encList_polyTime encBool).2.comp'
  all_goals polytime

/-- Compute the ordered inputs of the SAT scan. The graph, tag list and region
membership tests share the same input. The arity target is unary, while the
deletion budget is binary. -/
theorem computableInPolyTime_jobs {k n : α → ℕ} {region : α → β → Finset H}
    {tags : α → List β}
    (hw : ComputableInPolyTime (fun a => (A a).w) enc (encList ew))
    (hh : ComputableInPolyTime (fun a => (A a).h) enc (encList eh))
    (hin : ComputableInPolyTime (fun p : α × W × W => decide ((A p.1).inside p.2.1 p.2.2))
      (encProbe enc ew ew) encBool)
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((A p.1).cross p.2.1 p.2.2))
      (encProbe enc ew eh) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((A p.1).outside p.2.1 p.2.2))
      (encProbe enc eh eh) encBool)
    (hk : ComputableInPolyTime k enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime tags enc (encList eb))
    (hm : ComputableInPolyTime (fun p : α × β × H => decide (p.2.2 ∈ region p.1 p.2.1))
      (encProbe enc eb eh) encBool) :
    ComputableInPolyTime (fun a => jobs (A a) (k a) (n a) (region a) (tags a))
      enc (encList (encProd eb encDeclaredCNF)) := by
  let R (p : α × β) := promote (A p.1) (region p.1 p.2)
  let et := encSum ew eh
  let ep := encProd enc eb
  obtain ⟨hw', hh', hc, ho⟩ := promote_access hw hh hm hcross hout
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

open SubexponentialSAT

/-- Generate the queries, scan them with a common clock and decode the selected
witness on fixed names. This also runs on partial lists from infinite name types. -/
@[expose] def RegionSearch.scanRows {W H β : Type*} [DecidableEq W] [DecidableEq H]
    (G : Instance W H) [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
    (check : PL.CNF ℕ × ℕ → Option Bool) (t k n : ℕ) (region : β → Finset H) (tags : List β) :
    Option (Option AssignmentRows) :=
  (scan check t (jobs G k n region tags)).map
    (Option.map fun p => (readWitness G (region p.1) p.2).rows G)

namespace RegionSearch

section Reindex
variable {W H W' H' β : Type*} {G : Instance W H} {F : Instance W' H'}
  [DecidableEq H] [DecidableEq H'] (r : G.Renaming F)

private def promoteRenaming (J : Finset H) (J' : Finset H') (agree : ∀ v, r.g v ∈ J' ↔ v ∈ J) :
    (promote G J).Renaming (promote F J') where
  f := r.f.sumMap r.g
  g := r.g
  hw := by
    simp only [promote, r.hw, r.hh, List.filter_map, List.map_append, List.map_map,
      Function.comp_def, agree, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr]
  hh := by simp only [promote, r.hh, List.filter_map, Function.comp_def, agree]
  hi := by
    rintro (u | v) (w | z)
    · exact r.hi u w
    · exact r.hc u z
    · exact r.hc w v
    · exact r.ho v z
  hc := by
    rintro (u | v) z
    · exact r.hc u z
    · exact or_congr (r.ho v z) (r.ho z v)
  ho := r.ho
  hb := r.hb

variable [DecidableEq W] [DecidableEq W'] [DecidableRel G.cross] [DecidableRel F.cross]
  [DecidableRel G.outside] [DecidableRel F.outside]

private theorem rows_map (J : Finset H) (J' : Finset H') (agree : ∀ v, r.g v ∈ J' ↔ v ∈ J)
    (bits : List Bool) :
    (readWitness F J' bits).rows F = (readWitness G J bits).rows G := by
  let p := promoteRenaming r J J' agree
  have ix (u) : (promote F J').w.idxOf (p.f u) = (promote G J).w.idxOf u := by
    rw [p.hw, Cslib.ForMathlib.List.idxOf_map_of_injective p.f.injective]
  have il (u) : (promote F J').w.idxOf (.inl (r.f u)) = (promote G J).w.idxOf (.inl u) :=
    ix (.inl u)
  have ir (v) : (promote F J').w.idxOf (.inr (r.g v)) = (promote G J).w.idxOf (.inr v) :=
    ix (.inr v)
  have ext (v : H) := extension_map _ _ p.f p.g p.hw p.hh p.hc p.ho p.hb
    (fun u => bits.getD (3 * (promote F J').w.idxOf u) false)
    (fun u => bits.getD (3 * (promote F J').w.idxOf u + 2) false) v
  simp only [Function.comp_def, ix] at ext
  simp only [Iterative.Assignment.rows, readWitness, r.hw, r.hh, List.map_map, Function.comp_def,
    agree, il, ir]
  exact congrArg _ (List.map_congr_left fun v _ => if_congr Iff.rfl rfl (ext v))

variable [DecidableRel G.inside] [DecidableRel F.inside]

/-- Renaming the lists preserves the ordered SAT scan and all four certificate
rows. Tags need only agree on the original vertices. -/
theorem scanRows_map (check : PL.CNF ℕ × ℕ → Option Bool) (t k n : ℕ)
    (region : β → Finset H) (region' : β → Finset H')
    (agree : ∀ b v, r.g v ∈ region' b ↔ v ∈ region b) (tags : List β) :
    scanRows F check t k n region' tags = scanRows G check t k n region tags := by
  have eq : jobs F k n region' tags = jobs G k n region tags := by
    apply List.map_congr_left
    intro b _
    let p := promoteRenaming r _ _ (agree b)
    simp only [declare_map _ _ p, p.hw, List.length_map]
  rw [scanRows, scanRows, eq]
  congr 2
  funext z
  exact rows_map r _ _ (agree z.1) z.2

end Reindex
end RegionSearch

/-- On complete lists the machine result is the fuel evaluator's answer in row order.
The outer option records timeout and the inner one distinguishes a negative answer. -/
theorem Fuel.run_rows {W H β : Type*} [DecidableEq W] [DecidableEq H]
    (G : Instance W H) (hw : ∀ u, u ∈ G.w) (hh : ∀ v, v ∈ G.h)
    [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
    (check : PL.CNF ℕ × ℕ → Option Bool) (t k n : ℕ)
    (region : β → Finset H) (tags : List β) :
    (Fuel.run (fun u _ F => check (F.relabel Fin.val, u)) t G hw hh k n
      (tags.map region)).map (Option.map (Iterative.Assignment.rows G)) =
        scanRows G check t k n region tags := by
  rw [Fuel.run_eq_jobs]
  simp only [scanRows, Option.map_map, Function.comp_def]
  congr 2
  funext o
  congr 1
  funext p
  apply congrArg (Iterative.Assignment.rows G)
  exact (readWitness_eq _ _ (CNF.region_all G (region p.1) hw hh).1
    (n - (CNF.labels (CNF.region G (region p.1))).length) p.2).symm

section

variable {α W H β : Type} [DecidableEq W] [DecidableEq H]
    {enc : α ↪ List Bool} {ew : W ↪ List Bool} {eh : H ↪ List Bool} {eb : β ↪ List Bool}
    {A : α → Instance W H} [∀ a, DecidableRel (A a).inside]
    [∀ a, DecidableRel (A a).cross] [∀ a, DecidableRel (A a).outside]
    {k n t : α → ℕ} {region : α → β → Finset H} {tags : α → List β}
    (hb : ComputableInPolyTime (fun p : α × H => (A p.1).base p.2) (encProd enc eh) encBool)
    (hf : ComputableInPolyTime t enc encUnary)
    (hw : ComputableInPolyTime (fun a => (A a).w) enc (encList ew))
    (hh : ComputableInPolyTime (fun a => (A a).h) enc (encList eh))
    (hin : ComputableInPolyTime (fun p : α × W × W => decide ((A p.1).inside p.2.1 p.2.2))
      (encProbe enc ew ew) encBool)
    (hcross : ComputableInPolyTime (fun p : α × W × H => decide ((A p.1).cross p.2.1 p.2.2))
      (encProbe enc ew eh) encBool)
    (hout : ComputableInPolyTime (fun p : α × H × H => decide ((A p.1).outside p.2.1 p.2.2))
      (encProbe enc eh eh) encBool)
    (hk : ComputableInPolyTime k enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime tags enc (encList eb))
    (hm : ComputableInPolyTime (fun p : α × β × H => decide (p.2.2 ∈ region p.1 p.2.1))
      (encProbe enc eb eh) encBool)

include hb hf hw hh hin hcross hout hk hn ht hm

/-- Compose fixed-name query generation and row decoding with a supplied clocked
scan. The same checker can be reused across different input types and encodings. -/
theorem RegionSearch.computableInPolyTime_scanRows {check : PL.CNF ℕ × ℕ → Option Bool}
    (hscan : ComputableInPolyTime (fun p : List (β × DeclaredCNF) × ℕ => scan check p.2 p.1)
      (encProd (encList (encProd eb encDeclaredCNF)) encUnary)
      (encSilentOption (encSilentOption (encProd eb encBits)))) :
    ComputableInPolyTime (fun a => scanRows (A a) check (t a) (k a) (n a) (region a) (tags a))
      enc (encSilentOption (encSilentOption encAssignmentRows)) := by
  have hj := computableInPolyTime_jobs hw hh hin hcross hout hk hn ht hm
  have hs := hscan.comp' (hj.prod hf)
  have hd := computableInPolyTime_readWitness hw hh hcross hout hb hm
  polytime [scanRows]

/-- One clocked SAT procedure works at all arities. Given polynomial-time access
to a compression instance and a supplied family of regions, compute the selected
witness as four ordered bit strings on success. The name types need not be finite.

The computation is polynomial in the encoded input, including the cost of producing
the unary fuel. The separate bound is on each simulated SAT query. -/
theorem RegionSearch.exists_clocked_scanRows :
    ∃ (check : PL.CNF ℕ × ℕ → Option Bool) (dec : SatSearch.SAT) (e : ℕ) (B : ℝ),
      Spec dec ∧ 0 ≤ B ∧
      (∀ n (F : Formula n), Counter.Width3 F →
        ∃ u ≤ (n + F.length + 2) ^ e * ⌈Real.exp (B * interpolationScale n)⌉₊,
          ∀ t, check (F.relabel Fin.val, t) = if u ≤ t then some (dec n F) else none) ∧
      ComputableInPolyTime (fun a => scanRows (A a) check (t a) (k a) (n a) (region a) (tags a))
        enc (encSilentOption (encSilentOption encAssignmentRows)) := by
  obtain ⟨check, dec, e, B, scanTime, spec, pos, bound⟩ := exists_clocked_scan
  refine ⟨check, dec, e, B, spec, pos, bound, ?_⟩
  exact RegionSearch.computableInPolyTime_scanRows hb hf hw hh hin hcross hout hk hn ht hm
    (scanTime eb)

end

end Cslib.Complexity.OCT
