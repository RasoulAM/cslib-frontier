/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Coherent.WL2PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.DesignLemma

import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Classical Design Lemma Extraction

Native `Turing.MultiTapeTM` `ComputableInPolyTime` implementation of the classical Design Lemma
extraction step on `2`-WL stabilized `PairColoring`s for Babai's quasipolynomial Graph Isomorphism
algorithm ([Babai2017GraphIsomorphism]; tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`), bridged directly to
`CslibFrontier.Foundations.Combinatorics.CoherentConfig.DesignLemma` and
`CslibFrontier.Algorithms.GraphIsomorphism.Babai.Coherent.WL2PolyTime`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.DesignQuery`, `encDesignQuery`,
  `DesignStepResult`, `encDesignStepResult`: framed input query and 6-field output record for the
  concrete classical Design Lemma extraction step.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.colorCompList`, `designStepOnStable`,
  `wl2DesignStep`: BFS color-component extraction and concrete Design Lemma classification into a
  `1`-skeleton colored `t`-partition (`kind = 0`), an imprimitive color-component colored
  `t`-partition (`kind = 1`), a uniprimitive dominant fiber (`kind = 2`), or a large twin clique
  (`kind = 3`).

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.computableInPolyTime_colorCompList`,
  `computableInPolyTime_designStepOnStable`, `computableInPolyTime_wl2DesignStep`: compositional
  native `Turing.MultiTapeTM.ComputableInPolyTime` certificates via `iterateWith_spec`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.mem_colorCompList_iff`, `colorCompList_nodup`:
  exact membership and duplicate-freeness specifications for `colorCompList`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Coherent.designStepOnStable_spec`,
  `wl2DesignStep_spec`, `wl2DesignStep_kind_ne_three_of_no_large_twins`: full soundness and
  completeness specifying all 6 fields of `DesignStepResult` (`kind`, `stable`, `indiv`,
  `vertexColors`, `dominantClass`, `splitColor`) across all 4 cases, matching
  `CoherentConfig.DesignGood`, `CoherentConfig.IsColoredPartition`, and
  `CoherentConfig.IsUniprimitive`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [DesignArray.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/DesignArray.lean)
  and
  [Coherent.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Solver/Coherent.lean).
  Modified per Apache-2.0 Section 4(b): replaced the `Array`-based PHOAS cost-language programs
  with native `cslib-frontier` `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over
  `enc_structure`-encoded records (`DesignQuery`, `DesignStepResult`), added compositional polytime
  color-component extraction classifying imprimitive vs. uniprimitive dominant fibers, proved full
  6-field output specifications, and added concrete small-graph witnesses (`Fin 0`, `Fin 1`,
  `K_3`, `C_4`, `C_5`, `P_3`) reusing Mathlib's `SimpleGraph.cycleGraph` and
  `SimpleGraph.pathGraph`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 6.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Coherent

open Finset Turing.MultiTapeTM ComputableInPolyTime Cslib.Combinatorics.CoherentConfig

/-! ### 1. Framed query/result contracts and concrete Design Lemma extraction -/

/-- Input query for the concrete `2`-WL and classical Design Lemma extraction step. -/
@[ext] structure DesignQuery where
  /-- Concrete binary coloring on `Fin coloring.numVerts`. -/
  coloring : PairColoring
  /-- Size threshold `t` for dominant vertex classes. -/
  threshold : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `DesignQuery`. -/
enc_structure encDesignQuery : DesignQuery where
  coloring : encPairColoring,
  threshold : encUnary

attribute [fun_prop] encDesignQuery_coloring_polyTime encDesignQuery_threshold_polyTime
  encDesignQuery_mk_polyTime

/-- Output record of the concrete classical Design Lemma extraction step.
* `kind = 0`: `indiv` (`[]` or `[z]`) produces vertex coloring `vertexColors` with every class
  of size `≤ threshold` (admissible colored `t`-partition directly from `skel1`).
* `kind = 1`: `indiv = []`, `dominantClass` (`> threshold` points) is non-clique and imprimitive
  with disconnected off-diagonal color `splitColor`, yielding a colored `t`-partition via
  `colorComp`.
* `kind = 2`: `indiv = []`, `dominantClass` (`> threshold` points) is a uniprimitive classical
  coherent configuration (`IsUniprimitive`).
* `kind = 3`: `indiv = []`, `dominantClass` (`> threshold` points) is a clique twin class of
  size `> threshold`. -/
@[ext] structure DesignStepResult where
  /-- Outcome tag (`0` = partition, `1` = imprimitive split, `2` = uniprimitive,
  `3` = large twin class). -/
  kind : ℕ
  /-- Stabilized `2`-WL coloring analyzed by the extraction step. -/
  stable : PairColoring
  /-- Individualized vertex list (`[]` or `[z]`, length `< 2`). -/
  indiv : List ℕ
  /-- Individualized vertex coloring (`List ℕ` of length `stable.numVerts`). -/
  vertexColors : List ℕ
  /-- Dominant vertex class (empty when `kind = 0`; of size `> threshold` otherwise). -/
  dominantClass : List ℕ
  /-- Disconnected off-diagonal color on `dominantClass` when `kind = 1`. -/
  splitColor : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `DesignStepResult`. -/
enc_structure encDesignStepResult : DesignStepResult where
  kind : encUnary,
  stable : encPairColoring,
  indiv : (encList encUnary),
  vertexColors : (encList encUnary),
  dominantClass : (encList encUnary),
  splitColor : encUnary

attribute [fun_prop] encDesignStepResult_kind_polyTime encDesignStepResult_stable_polyTime
  encDesignStepResult_indiv_polyTime encDesignStepResult_vertexColors_polyTime
  encDesignStepResult_dominantClass_polyTime encDesignStepResult_splitColor_polyTime
  encDesignStepResult_mk_polyTime

private def diagColors (C : PairColoring) : List ℕ :=
  (List.range C.numVerts).map fun u => C.getColor u u

private def rowColors (C : PairColoring) (z : ℕ) : List ℕ :=
  (List.range C.numVerts).map fun u => C.getColor z u

private def colorClass (cols : List ℕ) (u : ℕ) : List ℕ :=
  (List.range cols.length).filter fun w => decide (cols.getD w 0 = cols.getD u 0)

private def findDominant (cols : List ℕ) (t : ℕ) : Option ℕ :=
  (List.range cols.length).find? fun u => decide (t < (colorClass cols u).length)

private def pairColorsOn (C : PairColoring) (D : List ℕ) : List ℕ :=
  D.flatMap fun u => (D.filter fun v => decide (u ≠ v)).map fun v => C.getColor u v

private def isCliqueOn (C : PairColoring) (D : List ℕ) : Bool :=
  let ps := pairColorsOn C D
  ps.all fun c => decide (c = ps.headD 0)

private def compStepList (C : PairColoring) (D : List ℕ) (r : ℕ) (acc : List ℕ) : List ℕ :=
  D.filter fun y =>
    decide (y ∈ acc) || acc.any fun z => decide (C.getColor z y = r || C.getColor y z = r)

/-- Concrete BFS connected component of `x` in color `r` within vertex list `D`. -/
def colorCompList (C : PairColoring) (D : List ℕ) (r x : ℕ) : List ℕ :=
  (compStepList C D r)^[D.length] (if decide (x ∈ D) then [x] else [])

private def findSplitColor (C : PairColoring) (D : List ℕ) : Option ℕ :=
  (pairColorsOn C D).find? fun r =>
    D.any fun x => decide ((colorCompList C D r x).length < D.length)

private def designStepSome (q : DesignQuery) (u₀ : ℕ) : DesignStepResult :=
  let C := q.coloring
  let dcols := diagColors C
  let dom := colorClass dcols u₀
  if !isCliqueOn C dom then
    (findSplitColor C dom).elim ⟨2, C, [], dcols, dom, 0⟩ fun r => ⟨1, C, [], dcols, dom, r⟩
  else
    ((List.range C.numVerts).find? fun z =>
        (findDominant (rowColors C z) q.threshold).isNone).elim
      ⟨3, C, [], dcols, dom, 0⟩ fun z => ⟨0, C, [z], rowColors C z, [], 0⟩

/-- Concrete classical Design Lemma extraction on an already-stabilized `PairColoring`. -/
def designStepOnStable (q : DesignQuery) : DesignStepResult :=
  (findDominant (diagColors q.coloring) q.threshold).elim
    ⟨0, q.coloring, [], diagColors q.coloring, [], 0⟩
    (designStepSome q)

/-- End-to-end concrete `2`-WL stabilization followed by classical Design Lemma extraction. -/
def wl2DesignStep (q : DesignQuery) : DesignStepResult :=
  designStepOnStable ⟨wl2Stabilize q.coloring, q.threshold⟩

/-- Unfolding equation for `wl2DesignStep`. -/
theorem wl2DesignStep_eq (q : DesignQuery) :
    wl2DesignStep q = designStepOnStable ⟨wl2Stabilize q.coloring, q.threshold⟩ := by rfl

/-! ### 2. `ComputableInPolyTime` certificates -/

/-- `colorCompList` is computable in polynomial time via `iterateWith_spec` because every iterate
remains a sublist of `D`. -/
@[fun_prop]
theorem computableInPolyTime_colorCompList {γ : Type} {encIn : γ ↪ List Bool}
    {C : γ → PairColoring} {D : γ → List ℕ} {r x : γ → ℕ}
    (hC : ComputableInPolyTime C encIn encPairColoring)
    (hD : ComputableInPolyTime D encIn (encList encUnary))
    (hr : ComputableInPolyTime r encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => colorCompList (C a) (D a) (r a) (x a))
      encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : γ × List ℕ => compStepList (C q.1) (D q.1) (r q.1) q.2)
      (encProd encIn (encList encUnary)) (encList encUnary) := by
    polytime [compStepList]
  exact (iterateWith_spec (par := id) (count := fun a => (D a).length)
    (init := fun a => if decide (x a ∈ D a) then [x a] else [])
    (step := fun a acc => compStepList (C a) (D a) (r a) acc)
    (by fun_prop) (by polytime) (by polytime) hstep
    (fun a _ acc => acc.Sublist (D a))
    (fun a => by
      split_ifs with ha
      · exact List.singleton_sublist.mpr (of_decide_eq_true ha)
      · exact List.nil_sublist _)
    (fun _ _ _ _ _ => List.filter_sublist)
    (size := fun a => (encList encUnary (D a)).length) hD.polyBounded_length
    (fun _ _ _ _ hsub => length_encList_sublist encUnary hsub)).1

private theorem computableInPolyTime_findSplitColor :
    ComputableInPolyTime (fun p : PairColoring × List ℕ => findSplitColor p.1 p.2)
      (encProd encPairColoring (encList encUnary)) (encSilentOption encUnary) := by
  polytime [findSplitColor, pairColorsOn]

private theorem computableInPolyTime_designStepSome :
    ComputableInPolyTime (fun p : DesignQuery × ℕ => designStepSome p.1 p.2)
      (encProd encDesignQuery encUnary) encDesignStepResult := by
  have hcol : ComputableInPolyTime (fun p : DesignQuery × ℕ => p.1.coloring)
      (encProd encDesignQuery encUnary) encPairColoring := by fun_prop
  have hdcols : ComputableInPolyTime (fun p : DesignQuery × ℕ => diagColors p.1.coloring)
      (encProd encDesignQuery encUnary) (encList encUnary) := by polytime [diagColors]
  have hdom : ComputableInPolyTime
      (fun p : DesignQuery × ℕ => colorClass (diagColors p.1.coloring) p.2)
      (encProd encDesignQuery encUnary) (encList encUnary) := by polytime [colorClass, diagColors]
  have hguard : ComputableInPolyTime
      (fun p : DesignQuery × ℕ =>
        !isCliqueOn p.1.coloring (colorClass (diagColors p.1.coloring) p.2))
      (encProd encDesignQuery encUnary) encBool := by
    polytime [isCliqueOn, pairColorsOn, colorClass, diagColors]
  have hthen : ComputableInPolyTime
      (fun p : DesignQuery × ℕ =>
        (findSplitColor p.1.coloring (colorClass (diagColors p.1.coloring) p.2)).elim
          ⟨2, p.1.coloring, [], diagColors p.1.coloring,
            colorClass (diagColors p.1.coloring) p.2, 0⟩
          fun r => ⟨1, p.1.coloring, [], diagColors p.1.coloring,
            colorClass (diagColors p.1.coloring) p.2, r⟩)
      (encProd encDesignQuery encUnary) encDesignStepResult :=
    optionElimWithInput (computableInPolyTime_findSplitColor.comp (hcol.prod hdom))
      (encDesignStepResult_mk_polyTime (const 2) hcol (const []) hdcols hdom (const 0))
      (encDesignStepResult_mk_polyTime (const 1) (hcol.comp (fst _ _)) (const [])
        (hdcols.comp (fst _ _)) (hdom.comp (fst _ _)) (snd _ _))
  have hfindDom : ComputableInPolyTime (fun p : List ℕ × ℕ => findDominant p.1 p.2)
      (encProd (encList encUnary) encUnary) (encSilentOption encUnary) := by
    polytime [findDominant, colorClass]
  have hrowC : ComputableInPolyTime (fun p : DesignQuery × ℕ => rowColors p.1.coloring p.2)
      (encProd encDesignQuery encUnary) (encList encUnary) := by polytime [rowColors]
  have hrowDom : ComputableInPolyTime
      (fun q : DesignQuery =>
        (List.range q.coloring.numVerts).find? fun z =>
          (findDominant (rowColors q.coloring z) q.threshold).isNone)
      encDesignQuery (encSilentOption encUnary) :=
    findWithInput (by polytime) (optionIsNone (hfindDom.comp (hrowC.prod (by fun_prop))))
  have helse : ComputableInPolyTime
      (fun p : DesignQuery × ℕ =>
        ((List.range p.1.coloring.numVerts).find? fun z =>
            (findDominant (rowColors p.1.coloring z) p.1.threshold).isNone).elim
          ⟨3, p.1.coloring, [], diagColors p.1.coloring,
            colorClass (diagColors p.1.coloring) p.2, 0⟩
          fun z => ⟨0, p.1.coloring, [z], rowColors p.1.coloring z, [], 0⟩)
      (encProd encDesignQuery encUnary) encDesignStepResult :=
    optionElimWithInput (hrowDom.comp (fst _ _))
      (encDesignStepResult_mk_polyTime (const 3) hcol (const []) hdcols hdom (const 0))
      (encDesignStepResult_mk_polyTime (const 0) (hcol.comp (fst _ _))
        (cons' (snd _ _) (const [])) (by polytime [rowColors]) (const []) (const 0))
  exact hguard.ite' hthen helse

/-- `designStepOnStable` is computable in polynomial time on `encDesignQuery`. -/
@[fun_prop]
theorem computableInPolyTime_designStepOnStable :
    ComputableInPolyTime designStepOnStable encDesignQuery encDesignStepResult := by
  have hcol : ComputableInPolyTime DesignQuery.coloring encDesignQuery encPairColoring := by
    fun_prop
  have hdcols : ComputableInPolyTime (fun q : DesignQuery => diagColors q.coloring)
      encDesignQuery (encList encUnary) := by polytime [diagColors]
  have hdom : ComputableInPolyTime (fun p : List ℕ × ℕ => findDominant p.1 p.2)
      (encProd (encList encUnary) encUnary) (encSilentOption encUnary) := by
    polytime [findDominant, colorClass]
  exact optionElimWithInput (hdom.comp (hdcols.prod (by fun_prop)))
    (encDesignStepResult_mk_polyTime (const 0) hcol (const []) hdcols (const []) (const 0))
    computableInPolyTime_designStepSome

/-- `wl2DesignStep` is computable in polynomial time on `encDesignQuery`. -/
@[fun_prop]
theorem computableInPolyTime_wl2DesignStep :
    ComputableInPolyTime wl2DesignStep encDesignQuery encDesignStepResult := by
  polytime [wl2DesignStep]

/-! ### 3. Full 6-field correctness of concrete Design Lemma extraction -/

private theorem diagColors_eq_map_finRange (C : PairColoring) :
    diagColors C = (List.finRange C.numVerts).map fun w => C.toFun w w := by
  rw [diagColors, ← List.map_coe_finRange_eq_range, List.map_map]; rfl

private theorem rowColors_eq_map_finRange (C : PairColoring) (z : Fin C.numVerts) :
    rowColors C z.val = (List.finRange C.numVerts).map (skel1 (toTuple2 C.toFun) [z]) := by
  rw [rowColors, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun w _ => by simp [PairColoring.toFun]

private theorem mem_colorClass_map_range {n : ℕ} (g : ℕ → ℕ) {u : Fin n} {w : ℕ} :
    w ∈ colorClass ((List.range n).map g) u.val ↔ ∃ _ : w < n, g w = g u.val := by
  simp only [colorClass, List.mem_filter, List.mem_range, List.length_map, List.length_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hw, heq⟩; refine ⟨hw, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hw]), List.getD_eq_getElem _ _ (by simp [u.isLt])] at heq
    simpa [List.getElem_range] using heq
  · rintro ⟨hw, heq⟩; refine ⟨hw, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hw]), List.getD_eq_getElem _ _ (by simp [u.isLt])]
    simpa [List.getElem_range] using heq

private theorem length_colorClass_map_range {n : ℕ} (g : ℕ → ℕ) (u : Fin n) :
    (colorClass ((List.range n).map g) u.val).length =
      (univ.filter fun w : Fin n => g w.val = g u.val).card := by
  dsimp only [colorClass]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine card_bij
    (fun a ha => ⟨a, ((mem_colorClass_map_range g).mp (List.mem_toFinset.mp ha)).1⟩)
    (fun a ha => mem_filter.mpr ⟨mem_univ _,
      ((mem_colorClass_map_range g).mp (List.mem_toFinset.mp ha)).2⟩)
    (fun _ _ _ _ e => congrArg Fin.val e)
    (fun w hw => ⟨w.val, List.mem_toFinset.mpr
      ((mem_colorClass_map_range g).mpr ⟨w.isLt, (mem_filter.mp hw).2⟩), rfl⟩)

private theorem findDominant_eq_none_iff {n : ℕ} (g : ℕ → ℕ) (t : ℕ) :
    findDominant ((List.range n).map g) t = none ↔
      ∀ u : Fin n, (univ.filter fun w : Fin n => g w.val = g u.val).card ≤ t := by
  simp only [findDominant, List.find?_eq_none, List.mem_range, List.length_map, List.length_range,
    decide_eq_true_eq, not_lt]
  exact ⟨fun h u => (length_colorClass_map_range g u) ▸ h u.val u.isLt,
    fun h u hu => (length_colorClass_map_range g ⟨u, hu⟩).symm ▸ h ⟨u, hu⟩⟩

private theorem mem_pairColorsOn_iff (C : PairColoring) {D : List ℕ}
    (hD : ∀ a ∈ D, a < C.numVerts) (c : ℕ) :
    c ∈ pairColorsOn C D ↔
      c ∈ offCols (univ.filter fun w : Fin C.numVerts => w.val ∈ D) C.toFun := by
  simp only [pairColorsOn, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    mem_offCols, mem_filter, mem_univ, true_and, PairColoring.toFun]
  exact ⟨fun ⟨a, ha, b, ⟨hb, hne⟩, hcol⟩ =>
      ⟨⟨a, hD a ha⟩, ha, ⟨b, hD b hb⟩, hb, fun e => hne (congrArg Fin.val e), hcol⟩,
    fun ⟨u, hu, v, hv, hne, hcol⟩ =>
      ⟨u.val, hu, v.val, ⟨hv, fun e => hne (Fin.ext e)⟩, hcol⟩⟩

private theorem isCliqueOn_eq_true_iff (C : PairColoring) {D : List ℕ}
    (hD : ∀ a ∈ D, a < C.numVerts) :
    isCliqueOn C D = true ↔
      IsClique C.toFun (univ.filter fun w : Fin C.numVerts => w.val ∈ D) := by
  rw [isCliqueOn, List.all_eq_true, isClique_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro hall u hu v hv u' hu' v' hv' huv hu'v'
    have h1 := (mem_pairColorsOn_iff C hD _).mpr (mem_offCols.mpr ⟨u, hu, v, hv, huv, rfl⟩)
    have h2 := (mem_pairColorsOn_iff C hD _).mpr (mem_offCols.mpr ⟨u', hu', v', hv', hu'v', rfl⟩)
    exact (hall _ h1).trans (hall _ h2).symm
  · intro hcl c hc
    rcases hPe : pairColorsOn C D with _ | ⟨b, Ps⟩
    · rw [hPe] at hc; cases hc
    · have hb : b ∈ pairColorsOn C D := hPe ▸ List.mem_cons_self
      obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_offCols.mp ((mem_pairColorsOn_iff C hD c).mp hc)
      obtain ⟨u', hu', v', hv', hu'v', rfl⟩ := mem_offCols.mp ((mem_pairColorsOn_iff C hD b).mp hb)
      simp only [List.headD_cons]
      exact hcl u hu v hv u' hu' v' hv' huv hu'v'

private theorem compStepList_congr (C : PairColoring) (D : List ℕ) (r : ℕ)
    {acc₁ acc₂ : List ℕ} (h : ∀ a, a ∈ acc₁ ↔ a ∈ acc₂) :
    compStepList C D r acc₁ = compStepList C D r acc₂ :=
  List.filter_congr fun y _ => Bool.eq_iff_iff.mpr <| by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact or_congr (h y)
      ⟨fun ⟨z, hz, hc⟩ => ⟨z, (h z).mp hz, hc⟩, fun ⟨z, hz, hc⟩ => ⟨z, (h z).mpr hz, hc⟩⟩

private theorem compStepList_iterate_nil (C : PairColoring) (D : List ℕ) (r : ℕ) :
    ∀ k, (compStepList C D r)^[k] [] = []
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', compStepList_iterate_nil C D r k]
      simp [compStepList]

/-- `colorCompList` preserves duplicate-freeness of `D`. -/
theorem colorCompList_nodup {C : PairColoring} {D : List ℕ} (hD : D.Nodup) (r x : ℕ) :
    (colorCompList C D r x).Nodup := by
  rw [colorCompList]
  cases hlen : D.length with
  | zero => split_ifs <;> simp
  | succ _ => rw [Function.iterate_succ_apply']; exact hD.filter _

/-- Exact membership specification of `colorCompList`: for any vertex list `D`,
`colorCompList C D r x` computes the exact color-`r` connected component `colorComp` of `x`
in `D.toFinset`. -/
theorem mem_colorCompList_iff (C : PairColoring) (D : List ℕ) (r x y : ℕ) :
    y ∈ colorCompList C D r x ↔ y ∈ colorComp D.toFinset C.getColor r x := by
  by_cases hx : x ∈ D
  · set S := D.toFinset
    let f := compStepList C D r
    have hsub : ∀ k, (f^[k] [x]).toFinset ⊆ S
      | 0 => fun a ha => by simpa [S] using (List.mem_singleton.mp (List.mem_toFinset.mp ha) ▸ hx)
      | k + 1 => fun a ha => List.mem_toFinset.mpr
          (List.mem_filter.mp (Function.iterate_succ_apply' f k [x] ▸ List.mem_toFinset.mp ha)).1
    have hstep (acc : List ℕ) (hacc : acc.toFinset ⊆ S) (w : ℕ) :
        w ∈ f acc ↔ w ∈ acc ∨ (w ∈ S ∧ ∃ z ∈ acc, C.getColor z w = r ∨ C.getColor w z = r) := by
      simp only [f, compStepList, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, S, List.mem_toFinset]
      exact ⟨fun ⟨hw, h⟩ => h.elim Or.inl fun ⟨z, hz, hc⟩ => Or.inr ⟨hw, z, hz, hc⟩,
        fun h => h.elim (fun hw => ⟨List.mem_toFinset.mp (hacc (List.mem_toFinset.mpr hw)),
          Or.inl hw⟩) fun ⟨hw, h2⟩ => ⟨hw, Or.inr h2⟩⟩
    have hmono (k : ℕ) : (f^[k] [x]).toFinset ⊆ (f^[k + 1] [x]).toFinset := fun a ha =>
      List.mem_toFinset.mpr <| (Function.iterate_succ_apply' f k [x]).symm ▸
        (hstep _ (hsub k) a).mpr (Or.inl (List.mem_toFinset.mp ha))
    have hfix : ∀ a, a ∈ f (f^[D.length] [x]) ↔ a ∈ f^[D.length] [x] := by
      have hex : ∃ m < D.length, (f^[m + 1] [x]).toFinset = (f^[m] [x]).toFinset := by
        by_contra! hne
        have hgrow : ∀ k ≤ D.length, 1 + k ≤ (f^[k] [x]).toFinset.card :=
          Nat.rec (fun _ => by simp) fun k ih hk => (ih (by omega)).trans_lt
            (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, (hne k (by omega)).symm⟩))
        have h1 := hgrow D.length le_rfl
        have h2 := hsub D.length
        have h3 : S.card ≤ D.length := D.toFinset_card_le
        finset_card
      obtain ⟨m, hm, hmfix⟩ := hex
      have hprop : ∀ k ≥ m, ∀ a, a ∈ f^[k] [x] ↔ a ∈ f^[m] [x] := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => exact fun _ => Iff.rfl
        | succ k _ ih =>
          intro a
          rw [Function.iterate_succ_apply', show f (f^[k] [x]) = f (f^[m] [x]) from
            compStepList_congr C D r ih, ← Function.iterate_succ_apply' f m [x],
            ← List.mem_toFinset, hmfix, List.mem_toFinset]
      exact fun a => (Function.iterate_succ_apply' f D.length [x]).symm ▸
        (hprop (D.length + 1) (by omega) a).trans (hprop D.length hm.le a).symm
    have hreach : ∀ k a, a ∈ f^[k] [x] → Relation.ReflTransGen (ColorAdj S C.getColor r) x a :=
      Nat.rec (fun _ ha => (List.mem_singleton.mp ha) ▸ .refl) fun k ih a ha =>
        ((hstep _ (hsub k) a).mp (Function.iterate_succ_apply' f k [x] ▸ ha)).elim (ih a)
          fun ⟨haS, z, hz, hc⟩ => (ih z hz).tail
            (colorAdj_iff.mpr ⟨hsub k (List.mem_toFinset.mpr hz), haS, hc⟩)
    rw [show colorCompList C D r x = f^[D.length] [x] by simp [colorCompList, f, hx], mem_colorComp]
    refine ⟨fun hy => ⟨List.mem_toFinset.mpr hx, hreach D.length y hy⟩, ?_⟩
    rintro ⟨_, hr⟩
    induction hr with
    | refl =>
      exact Nat.rec List.mem_cons_self
        (fun k ih => List.mem_toFinset.mp (hmono k (List.mem_toFinset.mpr ih))) D.length
    | tail _ hab ih =>
      exact (hfix _).mp ((hstep _ (hsub D.length) _).mpr
        (Or.inr ⟨(colorAdj_iff.mp hab).2.1, _, ih, (colorAdj_iff.mp hab).2.2⟩))
  · rw [colorCompList, ite_eq_right (by simpa using hx), compStepList_iterate_nil, mem_colorComp]
    simp [hx]

private theorem colorCompList_length_lt_iff {C : PairColoring} {D : List ℕ} (hD : D.Nodup)
    (hDlt : ∀ a ∈ D, a < C.numVerts) (r : ℕ) (x : Fin C.numVerts) :
    (colorCompList C D r x.val).length < D.length ↔
      colorComp (univ.filter fun w : Fin C.numVerts => w.val ∈ D) C.toFun r x ≠
        univ.filter fun w : Fin C.numVerts => w.val ∈ D := by
  set SFin : Finset (Fin C.numVerts) := univ.filter fun w => w.val ∈ D
  have hmap : (colorComp SFin C.toFun r x).map Fin.valEmbedding =
      colorComp D.toFinset C.getColor r x.val := Finset.ext fun a => by
    simp only [SFin, mem_map, mem_colorComp, mem_filter, mem_univ, true_and, List.mem_toFinset,
      Fin.valEmbedding_apply]
    refine ⟨fun ⟨y, ⟨hx, hr⟩, hya⟩ => hya ▸ ⟨hx, hr.lift Fin.val fun u v huv => by
        obtain ⟨hu, hv, hc⟩ := colorAdj_iff.mp huv
        exact colorAdj_iff.mpr ⟨List.mem_toFinset.mpr (mem_filter.mp hu).2,
          List.mem_toFinset.mpr (mem_filter.mp hv).2, hc⟩⟩, fun ⟨hx, hr⟩ => ?_⟩
    have hlift : ∀ z, Relation.ReflTransGen (ColorAdj D.toFinset C.getColor r) x.val z →
        ∃ hz : z < C.numVerts, Relation.ReflTransGen (ColorAdj SFin C.toFun r) x ⟨z, hz⟩ :=
      fun _ hz => hz.rec ⟨x.isLt, .refl⟩ fun _ huv ih =>
        let ⟨hu, hv, hc⟩ := colorAdj_iff.mp huv
        ⟨hDlt _ (List.mem_toFinset.mp hv), ih.2.tail (colorAdj_iff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mp hu⟩,
            mem_filter.mpr ⟨mem_univ _, List.mem_toFinset.mp hv⟩, hc⟩)⟩
    exact let ⟨ha, hfin⟩ := hlift a hr; ⟨⟨a, ha⟩, ⟨hx, hfin⟩, rfl⟩
  rw [(colorCompList_nodup hD r x.val).length_eq_card_of_mem_iff
      (mem_colorCompList_iff C D r x.val), ← hmap, card_map,
    hD.length_eq_card_of_mem_iff (s := SFin.map Fin.valEmbedding) fun a => by
      simp only [SFin, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      exact ⟨fun ha => ⟨⟨a, hDlt a ha⟩, ha, rfl⟩, fun ⟨w, hw, hwa⟩ => hwa ▸ hw⟩, card_map]
  exact ⟨fun hlt heq => lt_irrefl _ (heq ▸ hlt), fun hne =>
    lt_of_le_of_ne (card_colorComp_le SFin C.toFun r x)
      fun heq => hne (eq_of_subset_of_card_le (colorComp_subset SFin C.toFun r x) heq.ge)⟩

private theorem designGood_and_part_of_findDominant_none (C : PairColoring) (t : ℕ)
    (x : List (Fin C.numVerts)) (g : ℕ → ℕ)
    (hnone : findDominant ((List.range C.numVerts).map g) t = none)
    (hg : ∀ w : Fin C.numVerts, skel1 (toTuple2 C.toFun) x w = g w.val) :
    DesignGood (toTuple2 C.toFun) t x ∧
      IsColoredPartition univ t
        (ColoredPartition.ofColoring univ (skel1 (toTuple2 C.toFun) x)) :=
  have hcard (u : Fin C.numVerts) := by
    simpa only [← hg] using (findDominant_eq_none_iff g t).mp hnone u
  ⟨designGood_iff.mpr (Or.inl fun u => by
      simpa only [show cls1 (toTuple2 C.toFun) x u =
          univ.filter fun w => skel1 (toTuple2 C.toFun) x w = skel1 (toTuple2 C.toFun) x u from
        Finset.ext fun w => by simp [mem_cls1]] using hcard u),
    isColoredPartition_ofColoring fun u _ => hcard u⟩

private theorem colorClass_diagColors_spec (C : PairColoring) (u : Fin C.numVerts) :
    let D := colorClass (diagColors C) u.val
    D.Nodup ∧ (∀ a ∈ D, a < C.numVerts) ∧
      (univ.filter fun w : Fin C.numVerts => w.val ∈ D) = fiber C.toFun (C.toFun u u) ∧
      D.length = (fiber C.toFun (C.toFun u u)).card := by
  refine ⟨List.nodup_range.filter _,
    fun a ha => by simpa [diagColors] using (List.mem_filter.mp ha).1,
    Finset.ext fun w => ?_, ?_⟩
  · rw [mem_filter]
    simp only [mem_univ, true_and, mem_fiber, diagColors, PairColoring.toFun]
    exact ⟨fun h => ((mem_colorClass_map_range (fun a => C.getColor a a) (u := u)).mp h).2,
      fun h => (mem_colorClass_map_range (fun a => C.getColor a a) (u := u)).mpr ⟨w.isLt, h⟩⟩
  · rw [diagColors, length_colorClass_map_range]
    exact congrArg card <| Finset.ext fun w => by simp [mem_fiber, PairColoring.toFun]

/-- Complete 6-field specification of `designStepOnStable` on any coherent `PairColoring` with
`C.numVerts ≤ 2 * t + 1`. -/
theorem designStepOnStable_spec (C : PairColoring) (hc : IsCoherent2 C.toFun) (t : ℕ)
    (ht : C.numVerts ≤ 2 * t + 1) :
    let res := designStepOnStable ⟨C, t⟩
    res.stable = C ∧
    ((res.kind = 0 ∧ res.dominantClass = [] ∧ ∃ x : List (Fin C.numVerts),
        res.indiv = x.map Fin.val ∧ x.length < 2 ∧
        res.vertexColors = (List.finRange C.numVerts).map (skel1 (toTuple2 C.toFun) x) ∧
        DesignGood (toTuple2 C.toFun) t x ∧
        IsColoredPartition univ t
          (ColoredPartition.ofColoring univ (skel1 (toTuple2 C.toFun) x))) ∨
      (res.kind = 1 ∧ res.indiv = [] ∧
        res.vertexColors = (List.finRange C.numVerts).map (fun w => C.toFun w w) ∧
        res.dominantClass.Nodup ∧ (∀ a ∈ res.dominantClass, a < C.numVerts) ∧
        ∃ u : Fin C.numVerts,
          (univ.filter fun w : Fin C.numVerts => w.val ∈ res.dominantClass) =
            fiber C.toFun (C.toFun u u) ∧
          res.dominantClass.length = (fiber C.toFun (C.toFun u u)).card ∧
          t < (fiber C.toFun (C.toFun u u)).card ∧
          res.splitColor ∈ offCols (fiber C.toFun (C.toFun u u)) C.toFun ∧
          DesignGood (toTuple2 C.toFun) t [] ∧
          IsColoredPartition univ t
            (ColoredPartition.ofColorComp univ (fiber C.toFun (C.toFun u u))
              C.toFun res.splitColor (fun w => C.toFun w w))) ∨
      (res.kind = 2 ∧ res.indiv = [] ∧
        res.vertexColors = (List.finRange C.numVerts).map (fun w => C.toFun w w) ∧
        res.dominantClass.Nodup ∧ (∀ a ∈ res.dominantClass, a < C.numVerts) ∧
        ∃ u : Fin C.numVerts,
          (univ.filter fun w : Fin C.numVerts => w.val ∈ res.dominantClass) =
            fiber C.toFun (C.toFun u u) ∧
          res.dominantClass.length = (fiber C.toFun (C.toFun u u)).card ∧
          t < (fiber C.toFun (C.toFun u u)).card ∧
          DesignGood (toTuple2 C.toFun) t [] ∧
          IsCoh2On (fiber C.toFun (C.toFun u u)) C.toFun ∧
          IsUniprimitive (fiber C.toFun (C.toFun u u)) C.toFun) ∨
      (res.kind = 3 ∧ res.indiv = [] ∧
        res.vertexColors = (List.finRange C.numVerts).map (fun w => C.toFun w w) ∧
        res.dominantClass.Nodup ∧ (∀ a ∈ res.dominantClass, a < C.numVerts) ∧
        ∃ T : Finset (Fin C.numVerts),
          (univ.filter fun w : Fin C.numVerts => w.val ∈ res.dominantClass) = T ∧
          res.dominantClass.length = T.card ∧
          t < T.card ∧ ∀ u ∈ T, ∀ v ∈ T, IsTwin2 C.toFun u v)) := by
  generalize hres : designStepOnStable ⟨C, t⟩ = res
  rcases hdom : findDominant (diagColors C) t with _ | u₀
  · simp only [designStepOnStable, hdom, Option.elim_none] at hres
    subst hres
    have hgp := designGood_and_part_of_findDominant_none C t [] (fun a => C.getColor a a) hdom
      (skel1_toTuple2_nil C.toFun)
    exact ⟨rfl, Or.inl ⟨rfl, rfl, [], rfl, by simp,
      (diagColors_eq_map_finRange C).trans (List.map_congr_left fun _ _ => by simp), hgp.1, hgp.2⟩⟩
  · simp only [designStepOnStable, hdom, Option.elim_some, designStepSome] at hres
    let u : Fin C.numVerts := ⟨u₀, by simpa [diagColors] using List.mem_of_find?_eq_some hdom⟩
    set D := colorClass (diagColors C) u₀
    set F := fiber C.toFun (C.toFun u u)
    obtain ⟨hD_nd, hD_lt, hD_fib, hD_len⟩ := colorClass_diagColors_spec C u
    have hfib_big : t < F.card :=
      hD_len ▸ (by simpa only [decide_eq_true_eq] using List.find?_some hdom)
    rcases hclq : isCliqueOn C D with _ | _
    · simp only [hclq, Bool.not_false, ↓reduceIte] at hres
      have hnc : ¬ IsClique C.toFun F := fun h => Bool.false_ne_true <|
        hclq.symm.trans ((isCliqueOn_eq_true_iff C hD_lt).mpr (hD_fib.symm ▸ h))
      have hgood : DesignGood (toTuple2 C.toFun) t [] := designGood_iff.mpr <|
        Or.inr ⟨le_rfl, u, by simpa [F] using hfib_big, by
          rwa [cls1_toTuple2_nil, show skel2 (toTuple2 C.toFun) [] = C.toFun from
            funext fun a => funext (skel2_toTuple2_nil C.toFun a)]⟩
      rcases hsp : findSplitColor C D with _ | r
      · cases (congrArg (Option.elim · _ _) hsp).symm.trans hres
        refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, diagColors_eq_map_finRange C, hD_nd, hD_lt,
          u, hD_fib, hD_len, hfib_big, hgood, hc.isCoh2On_fiber _,
          ⟨isPrimitive_iff_offCols.mpr ⟨isHomog_fiber _ _, fun r hr a ha b hb => ?_⟩, hnc⟩⟩))⟩
        have hfull : colorComp F C.toFun r a = F := by_contra fun hne =>
          List.find?_eq_none.mp hsp r ((mem_pairColorsOn_iff C hD_lt r).mpr (hD_fib.symm ▸ hr))
            (List.any_eq_true.mpr ⟨a.val, (mem_filter.mp (show a ∈ _ from hD_fib.symm ▸ ha)).2,
              decide_eq_true <|
                (colorCompList_length_lt_iff hD_nd hD_lt r a).mpr (hD_fib.symm ▸ hne)⟩)
        exact (mem_colorComp.mp (hfull.symm ▸ hb)).2
      · cases (congrArg (Option.elim · _ _) hsp).symm.trans hres
        have hr_off := hD_fib ▸ (mem_pairColorsOn_iff C hD_lt r).mp (List.mem_of_find?_eq_some hsp)
        have hsp' := List.find?_some (show (pairColorsOn C D).find? _ = some r from hsp)
        obtain ⟨x, hxD, hxlt⟩ := List.any_eq_true.mp hsp'
        exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, diagColors_eq_map_finRange C, hD_nd, hD_lt, u,
          hD_fib, hD_len, hfib_big, hr_off, hgood,
          isColoredPartition_ofColorComp (subset_univ _) (by simpa using ht) hfib_big
            ⟨C.toFun u u, fun _ _ => mem_fiber⟩ (hc.isCoh2On_fiber _) (isHomog_fiber _ _) hr_off
            ⟨⟨x, hD_lt x hxD⟩, hD_fib ▸ mem_filter.mpr ⟨mem_univ _, hxD⟩, hD_fib ▸
              (colorCompList_length_lt_iff hD_nd hD_lt r ⟨x, hD_lt x hxD⟩).mp
                (of_decide_eq_true hxlt)⟩⟩)⟩
    · simp only [hclq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      rcases hrow : (List.range C.numVerts).find?
          (fun z => (findDominant (rowColors C z) t).isNone) with _ | z
      · cases (congrArg (Option.elim · _ _) hrow).symm.trans hres
        exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, diagColors_eq_map_finRange C, hD_nd, hD_lt,
          F, hD_fib, hD_len, hfib_big, fun a ha b hb =>
            isTwin2_of_large_clique hc ((Fintype.card_fin _).trans_lt (by omega : _ < 2 * F.card))
              (hD_fib ▸ (isCliqueOn_eq_true_iff C hD_lt).mp hclq)
              (mem_fiber.mp ha) (mem_fiber.mp hb)⟩))⟩
      · cases (congrArg (Option.elim · _ _) hrow).symm.trans hres
        have hz_lt : z < C.numVerts := List.mem_range.mp (List.mem_of_find?_eq_some hrow)
        have hgp := designGood_and_part_of_findDominant_none C t [⟨z, hz_lt⟩] (C.getColor z)
          (by simpa [rowColors] using List.find?_some hrow) (skel1_toTuple2_singleton _ _)
        exact ⟨rfl, Or.inl ⟨rfl, rfl, [⟨z, hz_lt⟩], rfl, by simp,
          rowColors_eq_map_finRange C ⟨z, hz_lt⟩, hgp.1, hgp.2⟩⟩

/-- **Complete 6-field specification of `wl2DesignStep`**: for any `DesignQuery` with
`q.coloring.numVerts ≤ 2 * q.threshold + 1`, `res := wl2DesignStep q` returns a valid coherent
stabilization `res.stable` with `res.kind ∈ {0, 1, 2, 3}`, specifying `res.indiv`,
`res.vertexColors`, `res.dominantClass`, and `res.splitColor` across all four outcomes:
* `kind = 0`: an admissible colored `t`-partition from `skel1` at `indiv` (`indiv.length < 2`)
  satisfying `DesignGood`, with `vertexColors` recording `skel1` and `dominantClass = []`;
* `kind = 1`: an admissible colored `t`-partition obtained by splitting the dominant non-clique
  fiber `dominantClass` along the disconnected color `res.splitColor`, with `DesignGood` at `[]`;
* `kind = 2`: a uniprimitive classical coherent configuration (`IsUniprimitive`) on the dominant
  fiber `dominantClass` (`> t` points), with `DesignGood` at `[]`;
* `kind = 3`: a clique twin class `dominantClass` of `> t` pairwise `IsTwin2` twins of the input
  coloring. -/
theorem wl2DesignStep_spec (q : DesignQuery) (ht : q.coloring.numVerts ≤ 2 * q.threshold + 1) :
    let res := wl2DesignStep q
    res.stable = wl2Stabilize q.coloring ∧
    res.stable.Valid ∧
    IsCoherent2 res.stable.toFun ∧
    ((res.kind = 0 ∧ res.dominantClass = [] ∧ ∃ x : List (Fin res.stable.numVerts),
        res.indiv = x.map Fin.val ∧ x.length < 2 ∧
        res.vertexColors = (List.finRange res.stable.numVerts).map
          (skel1 (toTuple2 res.stable.toFun) x) ∧
        DesignGood (toTuple2 res.stable.toFun) q.threshold x ∧
        IsColoredPartition univ q.threshold
          (ColoredPartition.ofColoring univ (skel1 (toTuple2 res.stable.toFun) x))) ∨
      (res.kind = 1 ∧ res.indiv = [] ∧
        res.vertexColors = (List.finRange res.stable.numVerts).map (fun w => res.stable.toFun w w) ∧
        res.dominantClass.Nodup ∧ (∀ a ∈ res.dominantClass, a < res.stable.numVerts) ∧
        ∃ u : Fin res.stable.numVerts,
          (univ.filter fun w : Fin res.stable.numVerts => w.val ∈ res.dominantClass) =
            fiber res.stable.toFun (res.stable.toFun u u) ∧
          res.dominantClass.length = (fiber res.stable.toFun (res.stable.toFun u u)).card ∧
          q.threshold < (fiber res.stable.toFun (res.stable.toFun u u)).card ∧
          res.splitColor ∈ offCols (fiber res.stable.toFun (res.stable.toFun u u))
            res.stable.toFun ∧
          DesignGood (toTuple2 res.stable.toFun) q.threshold [] ∧
          IsColoredPartition univ q.threshold
            (ColoredPartition.ofColorComp univ
              (fiber res.stable.toFun (res.stable.toFun u u))
              res.stable.toFun res.splitColor
              fun w => res.stable.toFun w w)) ∨
      (res.kind = 2 ∧ res.indiv = [] ∧
        res.vertexColors = (List.finRange res.stable.numVerts).map (fun w => res.stable.toFun w w) ∧
        res.dominantClass.Nodup ∧ (∀ a ∈ res.dominantClass, a < res.stable.numVerts) ∧
        ∃ u : Fin res.stable.numVerts,
          (univ.filter fun w : Fin res.stable.numVerts => w.val ∈ res.dominantClass) =
            fiber res.stable.toFun (res.stable.toFun u u) ∧
          res.dominantClass.length = (fiber res.stable.toFun (res.stable.toFun u u)).card ∧
          q.threshold < (fiber res.stable.toFun (res.stable.toFun u u)).card ∧
          DesignGood (toTuple2 res.stable.toFun) q.threshold [] ∧
          IsCoh2On (fiber res.stable.toFun (res.stable.toFun u u)) res.stable.toFun ∧
          IsUniprimitive (fiber res.stable.toFun (res.stable.toFun u u)) res.stable.toFun) ∨
      (res.kind = 3 ∧ res.indiv = [] ∧
        res.vertexColors = (List.finRange res.stable.numVerts).map (fun w => res.stable.toFun w w) ∧
        res.dominantClass.Nodup ∧ (∀ a ∈ res.dominantClass, a < q.coloring.numVerts) ∧
        ∃ T : Finset (Fin q.coloring.numVerts),
          (univ.filter fun w : Fin q.coloring.numVerts => w.val ∈ res.dominantClass) = T ∧
          res.dominantClass.length = T.card ∧
          q.threshold < T.card ∧ ∀ u ∈ T, ∀ v ∈ T, IsTwin2 q.coloring.toFun u v)) := by
  have hst := designStepOnStable_spec (wl2Stabilize q.coloring)
    (isCoherent2_wl2Stabilize q.coloring) q.threshold (by rwa [wl2Stabilize_numVerts])
  rw [wl2DesignStep_eq]
  rcases hres : designStepOnStable ⟨wl2Stabilize q.coloring, q.threshold⟩ with
    ⟨kind, stable, indiv, vcols, dom, sp⟩
  simp only [hres] at hst
  obtain ⟨rfl, hcases⟩ := hst
  refine ⟨rfl, wl2Stabilize_valid q.coloring, isCoherent2_wl2Stabilize q.coloring, ?_⟩
  rcases hcases with h0 | h1 | h2 |
      ⟨hk3, hind, hvcols, hdom_nd, hdom_lt, T, hdom_T, hdom_len, hTcard, hTtw⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · right; right; right
    let e : Fin (wl2Stabilize q.coloring).numVerts ≃ Fin q.coloring.numVerts :=
      finCongr (wl2Stabilize_numVerts q.coloring)
    refine ⟨hk3, hind, hvcols, hdom_nd, fun a ha => wl2Stabilize_numVerts q.coloring ▸ hdom_lt a ha,
      T.map e.toEmbedding, ?_, by rwa [card_map], by rwa [card_map], fun u hu v hv => ?_⟩
    · refine Finset.ext fun w => ?_
      simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
      rw [← hdom_T]
      exact ⟨fun hw => ⟨e.symm w, mem_filter.mpr ⟨mem_univ _, hw⟩, e.apply_symm_apply w⟩,
        fun ⟨a, ha, haw⟩ => by
          simpa only [← haw, e, finCongr_apply, Fin.val_cast] using (mem_filter.mp ha).2⟩
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
      refine (isTwin2_wl2Stabilize_iff q.coloring (e a) (e b)).mp (isTwin2_iff.mpr fun x y => ?_)
      have hsw (z : Fin q.coloring.numVerts) :
          (Equiv.swap (e a) (e b) z).val = (Equiv.swap a b (e.symm z)).val := by
        have h : Equiv.swap (e a) (e b) z = e (Equiv.swap a b (e.symm z)) := by
          by_cases h1 : z = e a
          · subst h1; simp
          · by_cases h2 : z = e b
            · subst h2; simp
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [← h, e.apply_symm_apply]))
                  (fun h => h2 (by rw [← h, e.apply_symm_apply])), e.apply_symm_apply]
        rw [h]; rfl
      rw [hsw x, hsw y]
      exact isTwin2_iff.mp (hTtw a ha b hb) (e.symm x) (e.symm y)

/-- When the input coloring has no set of more than `q.threshold` pairwise twins (and
`q.coloring.numVerts ≤ 2 * q.threshold + 1`), `wl2DesignStep q` never returns `kind = 3`. -/
theorem wl2DesignStep_kind_ne_three_of_no_large_twins (q : DesignQuery)
    (ht : q.coloring.numVerts ≤ 2 * q.threshold + 1)
    (htw : ∀ T : Finset (Fin q.coloring.numVerts),
      (∀ u ∈ T, ∀ v ∈ T, IsTwin2 q.coloring.toFun u v) → T.card ≤ q.threshold) :
    (wl2DesignStep q).kind ≠ 3 := by
  have hspec := (wl2DesignStep_spec q ht).2.2.2
  intro h3
  rcases hspec with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, _, _, T, _, _, hTcard, hTtw⟩
  · omega
  · omega
  · omega
  · exact absurd (htw T hTtw) (not_le.mpr hTcard)

/-! ### 4. Concrete small-graph boundary witnesses (`Fin 0`, `Fin 1`, `K_3`, `C_4`, `C_5`, `P_3`) -/

section Witnesses

private theorem wl2Stabilize_ofGraph_aut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Equiv.Perm (Fin n)) (hπ : ∀ u v : Fin n, G.Adj (π.symm u) (π.symm v) ↔ G.Adj u v)
    (u v : Fin n) :
    (wl2Stabilize (PairColoring.ofGraph G)).getColor (π u).val (π v).val =
      (wl2Stabilize (PairColoring.ofGraph G)).getColor u.val v.val := by
  have hrel : (PairColoring.ofGraph G).relabel π = PairColoring.ofGraph G := by
    refine congrArg (PairColoring.ofFn (n := n))
      (funext fun a : Fin n => funext fun b : Fin n => ?_)
    refine (PairColoring.ofGraph_toFun G (π.symm a) (π.symm b)).trans ?_
    simp only [π.symm.injective.eq_iff, hπ a b]
  have h := wl2Stabilize_relabel (PairColoring.ofGraph G) π u v
  rwa [hrel] at h

private theorem kind_one_or_two_of_homog_nonclique (C : PairColoring) (t : ℕ)
    (ht : t < C.numVerts)
    (hhom : ∀ u v : Fin C.numVerts,
      (wl2Stabilize C).getColor u.val u.val = (wl2Stabilize C).getColor v.val v.val)
    (hnc : ∃ a b c d : Fin C.numVerts, a ≠ b ∧ c ≠ d ∧
      (wl2Stabilize C).getColor a.val b.val ≠ (wl2Stabilize C).getColor c.val d.val) :
    (wl2DesignStep ⟨C, t⟩).kind = 1 ∨ (wl2DesignStep ⟨C, t⟩).kind = 2 := by
  set S := wl2Stabilize C
  have hSn : S.numVerts = C.numVerts := wl2Stabilize_numVerts C
  let e : Fin C.numVerts ≃ Fin S.numVerts := finCongr hSn.symm
  have hdom_ne : findDominant (diagColors S) t ≠ none := by
    intro hnone
    have hall := (findDominant_eq_none_iff (fun u => S.getColor u u) t).mp hnone ⟨0, by omega⟩
    have huniv : (univ.filter fun w : Fin S.numVerts =>
        S.getColor w.val w.val = S.getColor 0 0) = univ :=
      Finset.ext fun w => by
        simp only [mem_filter, mem_univ, true_and, iff_true]
        exact hhom (e.symm w) ⟨0, by omega⟩
    rw [huniv, card_univ, Fintype.card_fin, hSn] at hall; omega
  obtain ⟨u₀, hdom⟩ := Option.ne_none_iff_exists'.mp hdom_ne
  let u : Fin S.numVerts := ⟨u₀, by simpa [diagColors] using List.mem_of_find?_eq_some hdom⟩
  set D := colorClass (diagColors S) u₀
  obtain ⟨_, hD_lt, hD_fib, _⟩ := colorClass_diagColors_spec S u
  have hclq_f : isCliqueOn S D = false := by
    refine Bool.eq_false_iff.mpr fun hclq => ?_
    obtain ⟨a, b, c, d, hab, hcd, hne⟩ := hnc
    have hcl := isClique_iff.mp (hD_fib ▸ (isCliqueOn_eq_true_iff S hD_lt).mp hclq)
    have hmem (x : Fin C.numVerts) : e x ∈ fiber S.toFun (S.toFun u u) :=
      mem_fiber.mpr (hhom x (e.symm u))
    exact hne (hcl (e a) (hmem a) (e b) (hmem b) (e c) (hmem c) (e d) (hmem d)
      (fun h => hab (e.injective h)) (fun h => hcd (e.injective h)))
  rw [wl2DesignStep_eq, designStepOnStable, hdom]
  dsimp only [Option.elim_some, designStepSome]
  rw [hclq_f, Bool.not_false, ite_eq_left rfl]
  cases findSplitColor S D <;> simp

private example :
    (wl2DesignStep ⟨PairColoring.ofGraph (⊥ : SimpleGraph (Fin 0)), 0⟩).kind = 0 := by
  have hspec := wl2DesignStep_spec ⟨PairColoring.ofGraph (⊥ : SimpleGraph (Fin 0)), 0⟩
    (show 0 ≤ 1 by decide)
  generalize hres : wl2DesignStep ⟨PairColoring.ofGraph (⊥ : SimpleGraph (Fin 0)), 0⟩ = res
    at hspec ⊢
  obtain ⟨hstab, _, _, hcases⟩ := hspec
  have hnum : res.stable.numVerts = 0 := by rw [hstab, wl2Stabilize_numVerts]; rfl
  rcases hcases with ⟨h0, _⟩ | ⟨_, _, _, _, _, u, _⟩ | ⟨_, _, _, _, _, u, _⟩ |
      ⟨_, _, _, _, _, T, _, _, hlt, _⟩
  · exact h0
  · have := u.isLt; omega
  · have := u.isLt; omega
  · have hle := card_le_univ T; rw [Fintype.card_fin] at hle
    exact absurd hlt (by change ¬ (0 < T.card); change T.card ≤ 0 at hle; omega)

private example :
    (wl2DesignStep ⟨PairColoring.ofGraph (⊥ : SimpleGraph (Fin 1)), 1⟩).kind = 0 := by
  have hspec := wl2DesignStep_spec ⟨PairColoring.ofGraph (⊥ : SimpleGraph (Fin 1)), 1⟩
    (show 1 ≤ 3 by decide)
  generalize hres : wl2DesignStep ⟨PairColoring.ofGraph (⊥ : SimpleGraph (Fin 1)), 1⟩ = res
    at hspec ⊢
  obtain ⟨hstab, _, _, hcases⟩ := hspec
  have hnum : res.stable.numVerts = 1 := by rw [hstab, wl2Stabilize_numVerts]; rfl
  rcases hcases with ⟨h0, _⟩ | ⟨_, _, _, _, _, u, _, _, hlt, _⟩ |
      ⟨_, _, _, _, _, u, _, _, hlt, _⟩ | ⟨_, _, _, _, _, T, _, _, hlt, _⟩
  · exact h0
  · have hle := card_le_univ (fiber res.stable.toFun (res.stable.toFun u u))
    rw [Fintype.card_fin] at hle; exact absurd hlt (by change ¬ (1 < _); omega)
  · have hle := card_le_univ (fiber res.stable.toFun (res.stable.toFun u u))
    rw [Fintype.card_fin] at hle; exact absurd hlt (by change ¬ (1 < _); omega)
  · have hle := card_le_univ T; rw [Fintype.card_fin] at hle
    exact absurd hlt (by change ¬ (1 < T.card); change T.card ≤ 1 at hle; omega)

private example :
    (wl2DesignStep ⟨PairColoring.ofGraph (⊤ : SimpleGraph (Fin 3)), 1⟩).kind = 3 := by
  let C := PairColoring.ofGraph (⊤ : SimpleGraph (Fin 3))
  have hsym (π : Equiv.Perm (Fin 3)) (u v : Fin 3) :
      (wl2Stabilize C).getColor (π u).val (π v).val = (wl2Stabilize C).getColor u.val v.val :=
    wl2Stabilize_ofGraph_aut (⊤ : SimpleGraph (Fin 3)) π
      (fun _ _ => by simp [π.symm.injective.eq_iff]) u v
  have hdiag (u v : Fin 3) :
      (wl2Stabilize C).getColor u.val u.val = (wl2Stabilize C).getColor v.val v.val := by
    simpa only [Equiv.swap_apply_right] using hsym (Equiv.swap u v) v v
  have hoff (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
      (wl2Stabilize C).getColor a.val b.val = (wl2Stabilize C).getColor c.val d.val := by
    let π₁ := Equiv.swap c a
    have hbd : π₁ d ≠ a := fun h => hcd (π₁.injective ((Equiv.swap_apply_left c a).trans h.symm))
    simpa only [Equiv.trans_apply, π₁, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hbd.symm hab] using hsym (π₁.trans (Equiv.swap (π₁ d) b)) c d
  have hspec := wl2DesignStep_spec ⟨C, 1⟩ (show 3 ≤ 3 by decide)
  generalize hres : wl2DesignStep ⟨C, 1⟩ = res at hspec ⊢
  obtain ⟨hstab, _, _, hcases⟩ := hspec
  dsimp only at hcases
  have hnum : res.stable.numVerts = 3 := by rw [hstab, wl2Stabilize_numVerts]; rfl
  let e : Fin res.stable.numVerts ≃ Fin 3 := finCongr hnum
  have hclq_all (S : Finset (Fin res.stable.numVerts)) : IsClique res.stable.toFun S :=
    isClique_iff.mpr fun a _ b _ c _ d _ hab hcd => by
      simpa only [PairColoring.toFun, hstab, e, finCongr_apply, Fin.val_cast] using
        hoff (e a) (e b) (e c) (e d) (fun h => hab (e.injective h)) (fun h => hcd (e.injective h))
  have huniv_nil : (univ.filter fun w : Fin res.stable.numVerts =>
      res.stable.toFun w w = res.stable.toFun (e.symm 0) (e.symm 0)) = univ :=
    Finset.ext fun w => by
      simp only [mem_filter, mem_univ, true_and, iff_true, PairColoring.toFun, hstab]
      exact hdiag (e w) 0
  rcases hcases with ⟨_, _, x, _, hxlen, _, _, hpart⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hgd, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnc⟩ | ⟨h3, _⟩
  · rcases x with _ | ⟨z, _ | ⟨_, _⟩⟩
    · have h1 := hpart.card_le (e.symm 0) (mem_univ _)
      simp [ColoredPartition.ofColoring_blk, huniv_nil, hnum] at h1
    · have hne1 : ∀ u : Fin 3, u + 1 ≠ u := by decide
      have hsub : univ.erase z ⊆ (ColoredPartition.ofColoring univ
          (skel1 (toTuple2 res.stable.toFun) [z])).blk (e.symm (e z + 1)) := fun w hw => by
        rw [ColoredPartition.ofColoring_blk]
        simp only [mem_filter, mem_univ, true_and, skel1_toTuple2_singleton, PairColoring.toFun,
          hstab]
        exact hoff (e z) (e w) (e z) (e z + 1)
          (fun h => (mem_erase.mp hw).1 (e.injective h).symm) (hne1 (e z)).symm
      have hc := (card_le_card hsub).trans (hpart.card_le (e.symm (e z + 1)) (mem_univ _))
      simp [card_erase_of_mem (mem_univ z), hnum] at hc
    · simp at hxlen
  · rcases designGood_iff.mp hgd with hle | ⟨_, _, _, hnc⟩
    · have h1 := (show cls1 (toTuple2 res.stable.toFun) [] (e.symm 0) = univ from
        (Finset.ext fun w => by simp [mem_fiber]).trans huniv_nil) ▸ hle (e.symm 0)
      simp [hnum] at h1
    · exact (hnc ((show skel2 (toTuple2 res.stable.toFun) [] = res.stable.toFun from
        funext fun a => funext fun b => skel2_toTuple2_nil res.stable.toFun a b).symm ▸
        hclq_all _)).elim
  · exact (hnc (hclq_all _)).elim
  · exact h3

private theorem wl2Stabilize_cycleGraph_shift {n : ℕ} (k : ℕ) (u v : Fin (n + 2)) :
    (wl2Stabilize (PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2)))).getColor
        (u + Fin.ofNat (n + 2) k).val (v + Fin.ofNat (n + 2) k).val =
      (wl2Stabilize (PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2)))).getColor
        u.val v.val :=
  wl2Stabilize_ofGraph_aut (SimpleGraph.cycleGraph (n + 2))
    (Equiv.addRight (Fin.ofNat (n + 2) k))
    (fun a b => by simp [SimpleGraph.cycleGraph_adj, Equiv.addRight_symm]) u v

private theorem cycleGraph_homog_nonclique {n : ℕ} (t : ℕ) (ht : t < n + 2) (h0 : 0 < n)
    (h01 : (PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2))).getColor 0 1 ≠
      (PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2))).getColor 0 2) :
    (∀ u v : Fin (n + 2),
      (wl2Stabilize (PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2)))).getColor u.val u.val =
        (wl2Stabilize (PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2)))).getColor
          v.val v.val) ∧
    ((wl2DesignStep ⟨PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2)), t⟩).kind = 1 ∨
      (wl2DesignStep ⟨PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2)), t⟩).kind = 2) := by
  let C := PairColoring.ofGraph (SimpleGraph.cycleGraph (n + 2))
  have hhom (u v : Fin (n + 2)) :
      (wl2Stabilize C).getColor u.val u.val = (wl2Stabilize C).getColor v.val v.val := by
    have h1 := wl2Stabilize_cycleGraph_shift (n := n) (u - v).val v v
    rw [show Fin.ofNat (n + 2) (u - v).val = u - v from
      Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (u - v).isLt]), add_sub_cancel] at h1
    exact h1
  refine ⟨hhom, kind_one_or_two_of_homog_nonclique C t ht hhom
    ⟨⟨0, by change 0 < n + 2; omega⟩, ⟨1, by change 1 < n + 2; omega⟩,
      ⟨0, by change 0 < n + 2; omega⟩, ⟨2, by change 2 < n + 2; omega⟩,
      by simp [Fin.ext_iff], by simp [Fin.ext_iff], fun h => h01 (wl2Stabilize_refines C h)⟩⟩

private example :
    (wl2DesignStep ⟨PairColoring.ofGraph (SimpleGraph.cycleGraph 4), 2⟩).kind = 1 := by
  let C := PairColoring.ofGraph (SimpleGraph.cycleGraph 4)
  obtain ⟨hhom, h12⟩ := cycleGraph_homog_nonclique (n := 2) 2 (by decide) (by decide) (by decide)
  have hspec := wl2DesignStep_spec ⟨C, 2⟩ (show 4 ≤ 5 by decide)
  generalize hres : wl2DesignStep ⟨C, 2⟩ = res at h12 hspec ⊢
  rcases h12 with h1 | h2
  · exact h1
  · exfalso
    obtain ⟨hstab, _, _, hcases⟩ := hspec
    rcases res with ⟨kind, stable, indiv, vcols, dom, sp⟩
    dsimp only at h2 hstab hcases ⊢
    rcases hcases with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, _, u, _, _, _, _, _, hprim, _⟩ | ⟨h3, _⟩
    · omega
    · omega
    · have hnum : stable.numVerts = 4 := by rw [hstab, wl2Stabilize_numVerts]; rfl
      let e : Fin stable.numVerts ≃ Fin 4 := finCongr hnum
      have hfib : fiber stable.toFun (stable.toFun u u) = univ :=
        Finset.ext fun w => by
          simp only [mem_fiber, mem_univ, iff_true, PairColoring.toFun, hstab]
          exact hhom (e w) (e u)
      rw [hfib] at hprim
      set r := stable.toFun (e.symm 0) (e.symm 2)
      have hr : r ∈ offCols univ stable.toFun :=
        mem_offCols.mpr ⟨e.symm 0, mem_univ _, e.symm 2, mem_univ _,
          fun h => absurd (e.symm.injective h) (by decide), rfl⟩
      have hreach := (isPrimitive_iff_offCols.mp hprim).2 r hr (e.symm 0) (mem_univ _)
        (e.symm 1) (mem_univ _)
      have hstep : ∀ x y : Fin 4, C.getColor x.val y.val = 2 ∨ C.getColor y.val x.val = 2 →
          x.val % 2 = 0 → y.val % 2 = 0 := by decide
      have hpar : ∀ y, Relation.ReflTransGen (ColorAdj univ stable.toFun r) (e.symm 0) y →
          (e y).val % 2 = 0 := by
        intro y hy
        induction hy with
        | refl => simp only [e.apply_symm_apply]; decide
        | @tail a b _ hab ih =>
          obtain ⟨_, _, hc⟩ := colorAdj_iff.mp hab
          have h02 : C.getColor 0 2 = 2 := by decide
          have hval (z : Fin stable.numVerts) : z.val = (e z).val := rfl
          have h0v : (e.symm 0).val = 0 := rfl
          have h2v : (e.symm 2).val = 2 := rfl
          have hgc (i j : ℕ) : stable.getColor i j = (wl2Stabilize C).getColor i j :=
            congrArg (fun M => M.getColor i j) hstab
          have href : C.getColor (e a).val (e b).val = 2 ∨ C.getColor (e b).val (e a).val = 2 :=
            hc.imp
              (fun h => (wl2Stabilize_refines C (u := e a) (v := e b) (u' := ⟨0, by decide⟩)
                (v' := ⟨2, by decide⟩) (by
                  change stable.getColor a.val b.val = stable.getColor (e.symm 0).val (e.symm 2).val
                    at h
                  rwa [hval a, hval b, h0v, h2v, hgc, hgc] at h)).trans h02)
              (fun h => (wl2Stabilize_refines C (u := e b) (v := e a) (u' := ⟨0, by decide⟩)
                (v' := ⟨2, by decide⟩) (by
                  change stable.getColor b.val a.val = stable.getColor (e.symm 0).val (e.symm 2).val
                    at h
                  rwa [hval a, hval b, h0v, h2v, hgc, hgc] at h)).trans h02)
          exact hstep (e a) (e b) href ih
      have h10 := hpar (e.symm 1) hreach
      rw [e.apply_symm_apply] at h10; exact absurd h10 (by decide)
    · omega

private example :
    (wl2DesignStep ⟨PairColoring.ofGraph (SimpleGraph.cycleGraph 5), 2⟩).kind = 2 := by
  let C := PairColoring.ofGraph (SimpleGraph.cycleGraph 5)
  obtain ⟨hhom, h12⟩ := cycleGraph_homog_nonclique (n := 3) 2 (by decide) (by decide) (by decide)
  have hspec := wl2DesignStep_spec ⟨C, 2⟩ (show 5 ≤ 5 by decide)
  generalize hres : wl2DesignStep ⟨C, 2⟩ = res at h12 hspec ⊢
  rcases h12 with h1 | h2
  · exfalso
    obtain ⟨hstab, _, _, hcases⟩ := hspec
    rcases res with ⟨kind, stable, indiv, vcols, dom, sp⟩
    dsimp only at h1 hstab hcases ⊢
    rcases hcases with ⟨h0, _⟩ | ⟨_, _, _, _, _, u, _, _, _, hr_off, _, hpart⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · omega
    · have hnum : stable.numVerts = 5 := by rw [hstab, wl2Stabilize_numVerts]; rfl
      let e : Fin stable.numVerts ≃ Fin 5 := finCongr hnum
      have hfib : fiber stable.toFun (stable.toFun u u) = univ :=
        Finset.ext fun w => by
          simp only [mem_fiber, mem_univ, iff_true, PairColoring.toFun, hstab]
          exact hhom (e w) (e u)
      obtain ⟨a, _, b, _, hab, hrab⟩ := mem_offCols.mp hr_off
      set d : Fin 5 := e b - e a
      have hd0 : d ≠ 0 := sub_ne_zero.mpr fun h => hab (e.injective h.symm)
      have hedge (x : Fin 5) : stable.toFun (e.symm x) (e.symm (x + d)) = sp := by
        have hsh := wl2Stabilize_cycleGraph_shift (n := 3) (x - e a).val (e a) (e b)
        rw [show Fin.ofNat 5 (x - e a).val = x - e a from
          Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (x - e a).isLt])] at hsh
        have hxa : e a + (x - e a) = x := add_sub_cancel _ _
        have hxb : e b + (x - e a) = x + d := by simp only [d]; abel
        rw [hxa, hxb] at hsh
        have hval (z : Fin stable.numVerts) : z.val = (e z).val := rfl
        have hsymv (z : Fin 5) : (e.symm z).val = z.val := rfl
        have hgc (i j : ℕ) : stable.getColor i j = (wl2Stabilize C).getColor i j :=
          congrArg (fun M => M.getColor i j) hstab
        refine (show stable.toFun (e.symm x) (e.symm (x + d)) = stable.toFun a b by
          change stable.getColor (e.symm x).val (e.symm (x + d)).val = stable.getColor a.val b.val
          rw [hsymv, hsymv, hval a, hval b, hgc, hgc]; exact hsh).trans hrab
      have hstep_r : ∀ k : ℕ, Relation.ReflTransGen (ColorAdj univ stable.toFun sp)
          (e.symm 0) (e.symm (k • d)) := fun k => by
        induction k with
        | zero => simp only [zero_nsmul]; exact .refl
        | succ k ih =>
          refine ih.tail (colorAdj_iff.mpr ⟨mem_univ _, mem_univ _, Or.inl ?_⟩)
          simpa only [succ_nsmul] using hedge (k • d)
      have hex : ∀ x y : Fin 5, y ≠ 0 → ∃ k : Fin 5, k.val • y = x := by decide
      have hall : colorComp univ stable.toFun sp (e.symm 0) = univ :=
        Finset.ext fun w => by
          simp only [mem_colorComp, mem_univ, true_and, iff_true]
          obtain ⟨k, hk⟩ := hex (e w) d hd0
          simpa only [hk, e.symm_apply_apply] using hstep_r k.val
      have hle2 := hpart.card_le (e.symm 0) (mem_univ _)
      rw [ColoredPartition.ofColorComp_blk, hfib, ite_eq_left (mem_univ _), hall, card_univ,
        Fintype.card_fin, hnum] at hle2
      omega
    · omega
    · omega
  · exact h2

private example :
    (wl2DesignStep ⟨PairColoring.ofGraph (SimpleGraph.pathGraph 3), 2⟩).kind = 0 := by
  let C := PairColoring.ofGraph (SimpleGraph.pathGraph 3)
  have hspec := wl2DesignStep_spec ⟨C, 2⟩ (show 3 ≤ 5 by decide)
  generalize hres : wl2DesignStep ⟨C, 2⟩ = res at hspec ⊢
  obtain ⟨hstab, _, _, hcases⟩ := hspec
  rcases res with ⟨kind, stable, indiv, vcols, dom, sp⟩
  dsimp only at hstab hcases ⊢
  have hnum : stable.numVerts = 3 := by rw [hstab, wl2Stabilize_numVerts]; rfl
  let e : Fin stable.numVerts ≃ Fin 3 := finCongr hnum
  have hne01 : (wl2Stabilize C).getColor 0 0 ≠ (wl2Stabilize C).getColor 1 1 := fun h => by
    have hdeg := stableWL2_degree_eq (SimpleGraph.pathGraph 3)
      ((wl2Stabilize_ofGraph_eq_iff (SimpleGraph.pathGraph 3) 0 0 1 1).mp h)
    exact absurd hdeg (by decide)
  have hnot_fib (u : Fin stable.numVerts)
      (hlt : 2 < (fiber stable.toFun (stable.toFun u u)).card) : False := by
    have huniv : fiber stable.toFun (stable.toFun u u) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; omega)
    have h01 := (mem_fiber.mp (huniv.symm ▸ mem_univ (e.symm 0))).trans
      (mem_fiber.mp (huniv.symm ▸ mem_univ (e.symm 1))).symm
    change stable.getColor (e.symm 0).val (e.symm 0).val =
      stable.getColor (e.symm 1).val (e.symm 1).val at h01
    rw [show (e.symm 0).val = 0 from rfl, show (e.symm 1).val = 1 from rfl, hstab] at h01
    exact hne01 h01
  rcases hcases with ⟨h0, _⟩ | ⟨_, _, _, _, _, u, _, _, hlt, _⟩ |
      ⟨_, _, _, _, _, u, _, _, hlt, _⟩ | ⟨_, _, _, _, _, T, _, _, hlt, htw⟩
  · exact h0
  · exact (hnot_fib u hlt).elim
  · exact (hnot_fib u hlt).elim
  · have huniv : T = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ, Fintype.card_fin]; change 2 < T.card at hlt; change 3 ≤ T.card; omega)
    have h01 := isTwin2_iff.mp
      (htw ⟨0, by decide⟩ (huniv ▸ mem_univ _) ⟨1, by decide⟩ (huniv ▸ mem_univ _))
      ⟨0, by decide⟩ ⟨2, by decide⟩
    exact absurd h01 (by decide)

end Witnesses

end Cslib.Algorithms.GraphIsomorphism.Babai.Coherent
