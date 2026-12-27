/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RecordOps
public import CslibFrontier.DataStructure.AdjacencyList.Memory
import CslibFrontier.Algorithms.WordRAM.CountingSort
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Adjacency arrays from a list of edges

`adjacencyArraysProg` turns `m` edges, three words each (source, target, weight), into the
adjacency arrays of `CslibFrontier.DataStructure.AdjacencyList.Memory`, in `O(m + n)` steps. The
sort is stable, so the edges out of a vertex keep their order.

## Main definitions

* `Cslib.Algorithms.WordRAM.edgeAdjacency`: the graph with the given edges.
* `Cslib.Algorithms.WordRAM.adjacencyArraysProg`: the program.

## Main results

* `Cslib.Algorithms.WordRAM.adjacencyArraysProg_spec`: it writes the arrays of `edgeAdjacency` into
  fresh memory, with at most `19 m + 6 n + 7` memory units.
* `Cslib.Algorithms.WordRAM.realizes_adjacencyArraysProg`: its machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- The edges out of each vertex, in the order of the list. -/
@[expose] def edgeAdjacency {n : ℕ} (es : List (Fin n × Fin n × ℕ)) : AdjacencyList.State n :=
  fun u => (es.filter fun e => decide (e.1 = u)).map (·.2)

/-- The three words of an edge. -/
@[expose] def edgeRecord {n : ℕ} : Fin n × Fin n × ℕ → Fin 3 → ℕ
  | (u, v, c) => ![u, v, c]

private def edgeCopyBody (p : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((src, dst), i) := p
  let t ← Memory.read (src + 3 * i + 1)
  Memory.write (dst + 2 * i) t
  let c ← Memory.read (src + 3 * i + 2)
  Memory.write (dst + 2 * i + 1) c

private theorem realizes_edgeCopyLoop :
    Realizes .exact (fun (env, n) => forRangeProg edgeCopyBody env n)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by
      unfold edgeCopyBody
      realize with hv
      all_goals
        rcases d with ⟨⟨_, _⟩, _⟩
        rcases hv with ⟨h1, ⟨h2, _⟩, h3, ⟨h4, _⟩, _⟩
        change _ < s.frontier at h1 h2 h3 h4
        have := hmem.frontier_fits
        dsimp only at h1 h2 h3 h4 ⊢
        fits)
    (fun ⟨⟨_, _⟩, _⟩ _ => by
      rw [edgeCopyBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ _ _ _ _ => trivial

/-- The number of vertices, the number of edges and their address. -/
structure EdgeListArgs where
  /-- Number of vertices. -/
  vertices : ℕ
  /-- Number of edges. -/
  count : ℕ
  /-- Address of the first edge. -/
  base : ℕ

/-- The three words of `EdgeListArgs`. -/
word_enc_structure edgeListArgsWords : EdgeListArgs where
  vertices : wordWords,
  count : wordWords,
  base : wordWords

/-- Count the edges out of each vertex, add up the counts, sort the edges by source, and drop the
sources. The answer is the block of offsets and the block of edges. -/
def adjacencyArraysProg (a : EdgeListArgs) : Memory.Prog (Block × Block) := do
  let off ← Memory.allocBlock (a.vertices + 1)
  forRangeProg csortCountBody (a.base, 3, 0, off.base) a.count
  let _ ← prefixSumProg off.base (a.vertices + 1)
  let sorted ← countingSortProg ⟨a.vertices, a.count, 3, 0, a.base⟩
  let edges ← Memory.allocBlockDirty (2 * a.count)
  forRangeProg edgeCopyBody (sorted.base, edges.base) a.count
  pure (off, edges)

private def arc (r : Fin 3 → ℕ) : Fin 2 → ℕ := ![r 1, r 2]

private theorem edgeCopy_spec {w src dst : ℕ} {rows : List (Fin 3 → ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hrows : HoldsRecords 3 src rows s.mem)
    (hsrc : src + 3 * rows.length ≤ dst) (hdst : dst + 2 * rows.length ≤ s.frontier) :
    Memory.FramedTriple w s (forRangeProg edgeCopyBody (src, dst) rows.length)
      (4 * rows.length) (Set.Ico dst (dst + 2 * rows.length)) fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
          HoldsRecords 2 dst (rows.map arc) s'.mem := by
  refine forRangeProg_framed_triple (fun k t => t.frontier = s.frontier ∧
      Memory.WellFormed w t ∧ HoldsRecords 2 dst ((rows.take k).map arc) t.mem)
    ⟨rfl, hwf, by simpa using HoldsRecords.nil _ _ _⟩ (fun k hk t ⟨hfr, hwt, hh⟩ hmod => ?_)
    fun t ⟨hfr, hwt, hh⟩ _ => ⟨hfr, hwt, by simpa using hh⟩
  have hread (j : Fin 3) : t.mem (src + 3 * k + j) = rows[k] j :=
    (hmod.mem_eq_of_not_mem (by omega) (by region_omega)).trans (hrows k hk j)
  have h₁ : t.mem (src + 3 * k + 1) = rows[k] 1 := hread 1
  have h₂ : t.mem (src + 3 * k + 2) = rows[k] 2 := hread 2
  dsimp only [edgeCopyBody]
  have h₃ : Function.update t.mem (dst + 2 * k) (t.mem (src + 3 * k + 1)) (src + 3 * k + 2) =
      t.mem (src + 3 * k + 2) := Function.update_of_ne (by omega) _ _
  framed_triple
  · exact hwt.mem_fits _
  · dsimp only
    rw [h₃]
    exact hwt.mem_fits _
  dsimp only
  rw [h₃]
  refine ⟨hfr, (hwt.step (o := .write (dst + 2 * k) (t.mem (src + 3 * k + 1)))
    ⟨by omega, hwt.mem_fits _⟩).step (o := .write (dst + 2 * k + 1) (t.mem (src + 3 * k + 2)))
    ⟨show dst + 2 * k + 1 < t.frontier by omega, hwt.mem_fits _⟩, ?_⟩
  have hl : ((rows.take k).map arc).length = k := by simp [hk.le]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.map_singleton, HoldsRecords.append_iff, hl]
  refine ⟨hh.congr fun x _ hx => ?_, HoldsRecords.singleton (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by simp)]
    exact (Function.update_self ..).trans h₁
  · exact (Function.update_self ..).trans h₂

/-- The records of the edges out of `v`. -/
private def bucket {n : ℕ} (es : List (Fin n × Fin n × ℕ)) (v : ℕ) : List (Fin 3 → ℕ) :=
  (es.map edgeRecord).filter fun r => decide (r ⟨0, by omega⟩ = v)

private theorem bucket_map_arc {n : ℕ} (es : List (Fin n × Fin n × ℕ)) (u : Fin n) :
    (bucket es u).map arc = (edgeAdjacency es u).map fun e => ![(e.1 : ℕ), e.2] := by
  simp only [bucket, edgeAdjacency, List.filter_map, List.map_map]
  congr 1

private theorem holds_of_records {n : ℕ} {es : List (Fin n × Fin n × ℕ)} {off ed : Block}
    {mem : ℕ → ℕ} (hoff : ∀ j ≤ n, mem (off.base + j) = ∑ i ∈ Finset.range j, (bucket es i).length)
    (hed : HoldsRecords 2 ed.base ((List.range n).flatMap fun v => (bucket es v).map arc) mem)
    (hl : ed.length = 2 * es.length) :
    AdjacencyList.Memory.Holds ⟨off, ed⟩ (edgeAdjacency es) mem := by
  have hlen (u : Fin n) : (bucket es u).length = (edgeAdjacency es u).length := by
    simpa using congrArg List.length (bucket_map_arc es u)
  have hrec (u : Fin n) (i : ℕ) (hi : i < (edgeAdjacency es u).length) (j : Fin 2) :
      mem (ed.base + 2 * (mem (off.base + u) + i) + j) =
        (![((edgeAdjacency es u)[i].1 : ℕ), (edgeAdjacency es u)[i].2] : Fin 2 → ℕ) j := by
    have h := (holdsRecords_flatMap_range_iff _ n).mp hed u u.isLt
    simp only [List.length_map, bucket_map_arc] at h
    have := h i (by simpa using hi) j
    simp only [List.getElem_map] at this
    rw [← this, hoff u u.isLt.le]
    congr 1
    ring
  refine ⟨fun u => ?_, fun u => ?_, fun u i hi => hrec u i hi 0, fun u i hi => hrec u i hi 1⟩
  · rw [hoff _ u.isLt, hoff _ u.isLt.le, Finset.sum_range_succ, hlen]
  · rw [hoff _ u.isLt, hl]
    refine Nat.mul_le_mul_left 2 ((Finset.sum_le_sum_of_subset
      (Finset.range_mono (show u.val + 1 ≤ n from u.isLt))).trans ?_)
    have := ForMathlib.List.sum_filter_eq_length (fun r : Fin 3 → ℕ => r ⟨0, by omega⟩) (.range n)
      (es.map edgeRecord) (by simp [edgeRecord])
    exact (this.trans (List.length_map _)).le

private theorem adjacencyArrays_pipeline {w n base : ℕ} {es : List (Fin n × Fin n × ℕ)}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hes : HoldsRecords 3 base (es.map edgeRecord) s.mem)
    (hbase : base + 3 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (2 * n + 5 * es.length + 1))) :
    let s₀ : Memory.State := ⟨clear s.mem s.frontier (n + 1), s.frontier + (n + 1)⟩
    let s₁ := (Memory.spec 0).clientState s₀
      (forRangeProg csortCountBody (base, 3, 0, s.frontier) es.length)
    let s₂ := (Memory.spec 0).clientState s₁ (prefixSumProg s.frontier (n + 1))
    s.frontier + (n + 1) ≤ s₁.frontier ∧
    Fits w (∑ i ∈ Finset.range (n + 1), s₁.mem (s.frontier + i)) ∧
    base + 3 * es.length ≤ s₂.frontier ∧ Fits w (s₂.frontier + n + 3 * es.length) ∧
    (∀ i < es.length, s₂.mem (base + 3 * i + 0) < n) ∧
    Memory.FramedTriple w s (adjacencyArraysProg ⟨n, es.length, base⟩)
      (19 * es.length + 6 * n + 7) ∅ fun a s' =>
        a.1.length = n + 1 ∧ a.2.length = 2 * es.length ∧
        s.frontier ≤ a.1.base ∧ s.frontier ≤ a.2.base ∧
        s'.frontier = s.frontier + (2 * n + 5 * es.length + 1) ∧ Memory.WellFormed w s' ∧
        AdjacencyList.Memory.Inv ⟨a.1, a.2⟩ (edgeAdjacency es) s' := by
  let key : (Fin 3 → ℕ) → ℕ := fun r => r ⟨0, by omega⟩
  have hkey : ∀ r ∈ es.map edgeRecord, key r < n := by simp [key, edgeRecord]
  have hlen : (es.map edgeRecord).length = es.length := List.length_map _
  let f := s.frontier
  let s₀ : Memory.State := ⟨clear s.mem f (n + 1), f + (n + 1)⟩
  have hwf₀ : Memory.WellFormed w s₀ :=
    hwf.step (o := .alloc (n + 1)) (show Fits w (s.frontier + (n + 1)) by fits)
  have hes₀ : HoldsRecords 3 base (es.map edgeRecord) s₀.mem := hes.congr fun x _ hx =>
    clear_of_not_owns fun h => by simp only [Block.Owns, f] at h; omega
  obtain ⟨_, t₁, -, ht₁, hft₁, hmod₁, hfr₁, hwf₁, hcnt₁⟩ := (csortCount_spec (cntBase := f) hwf₀
    (by rw [hlen]; dsimp only [s₀, f]; omega) le_rfl (by rw [hlen]; exact hbase) hes₀
    (fun v hv => clear_of_owns (Block.owns_add (b := ⟨f, n + 1⟩) hv)) (by omega)
    (fun r hr => (hkey r hr).trans (Nat.lt_succ_self n)) (by rw [hlen]; fits)).exists_eq
  have hsum : ∑ v ∈ Finset.range (n + 1), t₁.mem (f + v) = es.length := by
    rw [Finset.sum_congr rfl fun v hv => hcnt₁ v (Finset.mem_range.mp hv), ← hlen]
    exact ForMathlib.List.sum_filter_eq_length key (.range (n + 1)) _ fun r hr =>
      Finset.mem_range.mpr ((hkey r hr).trans (Nat.lt_succ_self n))
  obtain ⟨_, t₂, -, ht₂, hft₂, hmod₂, -, hfr₂, hwf₂, hoff₂⟩ :=
    (prefixSumProg_spec hwf₁ (by fits) hfr₁.ge (hsum ▸ (by fits : Fits w es.length))).exists_eq
  have hfr₂' : t₂.frontier = f + (n + 1) := hfr₂.trans hfr₁
  have hes₂ : HoldsRecords 3 base (es.map edgeRecord) t₂.mem := hes₀.congr fun x _ hx =>
    (hmod₂.mem_eq_of_not_mem (by rw [hfr₁]; dsimp only [s₀, f]; omega) (by region_omega)).trans
      (hmod₁.mem_eq_of_not_mem (by dsimp only [s₀, f]; omega) (by region_omega))
  obtain ⟨_, t₃, -, -, hft₃, hmod₃, rfl, -, hfr₃, hwf₃, hsorted⟩ := (countingSortProg_spec
    (keyOff := 0) hwf₂ hes₂ (by rw [hlen, hfr₂']; dsimp only [f]; omega) (by omega) hkey
    (by rw [hlen, hfr₂']; fits)).exists_eq
  rw [hlen] at hfr₃ hft₃
  let t₄ : Memory.State := ⟨t₃.mem, t₃.frontier + 2 * es.length⟩
  have hfit₄ : Fits w (t₃.frontier + 2 * es.length) := by rw [hfr₃, hfr₂']; fits
  have hwf₄ : Memory.WellFormed w t₄ := hwf₃.step (o := .allocDirty (2 * es.length)) hfit₄
  have hslen : (countingSortPure n key (es.map edgeRecord)).length = es.length :=
    (countingSortPure_perm n key _ hkey).length_eq.trans hlen
  obtain ⟨_, t₅, -, -, hft₅, hmod₅, hfr₅, hwf₅, hedges⟩ := (edgeCopy_spec (dst := t₃.frontier)
    hwf₄ hsorted (by rw [hslen, hfr₃]) (by rw [hslen])).exists_eq
  rw [hslen] at hft₅ hmod₅
  rw [hlen] at hft₁
  rw [hlen] at ht₁
  intro s₀' s₁ s₂
  have e₁ : s₁ = t₁ := ht₁
  have e₂ : s₂ = t₂ := by rw [← ht₂, ← e₁]
  rw [e₂, e₁]
  refine ⟨hfr₁.ge, hsum ▸ (by fits : Fits w es.length), by rw [hfr₂']; dsimp only [f]; omega,
    by rw [hfr₂']; fits, fun i hi => ?_, ?_⟩
  · rw [hes₂ i (by omega) ⟨0, by omega⟩]
    exact hkey _ (List.getElem_mem _)
  apply Memory.FramedTriple.drop_fresh
  unfold adjacencyArraysProg
  framed_triple [hfit₄]
  refine ⟨rfl, rfl, le_rfl, by dsimp only [f] at *; omega,
    by rw [hfr₅]; dsimp only [t₄, f] at *; omega, hwf₅, ?_, ?_, ?_⟩
  · change f + (n + 1) ≤ t₅.frontier
    rw [hfr₅]
    dsimp only [t₄]
    omega
  · change t₃.frontier + 2 * es.length ≤ t₅.frontier
    exact hfr₅.ge
  refine holds_of_records (fun j hj => ?_) ?_ rfl
  · change t₅.mem (f + j) = _
    rw [hmod₅.mem_eq_of_not_mem (by dsimp only [t₄]; omega) (by region_omega),
      show t₄.mem = t₃.mem from rfl, hmod₃.mem_eq_of_not_mem (by omega) (by simp),
      hoff₂ j (by omega)]
    exact Finset.sum_congr rfl fun i hi => hcnt₁ i (by have := Finset.mem_range.mp hi; omega)
  · rw [← List.map_flatMap]
    exact hedges

/-- **Adjacency arrays in linear time.** The arrays lie in fresh memory, and the memory below the
old frontier does not change. -/
theorem adjacencyArraysProg_spec {w n base : ℕ} {es : List (Fin n × Fin n × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hes : HoldsRecords 3 base (es.map edgeRecord) s.mem)
    (hbase : base + 3 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (2 * n + 5 * es.length + 1))) :
    Memory.FramedTriple w s (adjacencyArraysProg ⟨n, es.length, base⟩)
      (19 * es.length + 6 * n + 7) ∅ fun a s' =>
        a.1.length = n + 1 ∧ a.2.length = 2 * es.length ∧
        s.frontier ≤ a.1.base ∧ s.frontier ≤ a.2.base ∧
        s'.frontier = s.frontier + (2 * n + 5 * es.length + 1) ∧ Memory.WellFormed w s' ∧
        AdjacencyList.Memory.Inv ⟨a.1, a.2⟩ (edgeAdjacency es) s' :=
  (adjacencyArrays_pipeline hwf hes hbase hfit).2.2.2.2.2

/-- Uniform `Realizes .exact` certificate for `adjacencyArraysProg`. -/
theorem realizes_adjacencyArraysProg :
    Realizes .exact adjacencyArraysProg edgeListArgsWords WordEncoding.encode
      (fun w a s => Fits w 3 ∧ a.base + 3 * a.count ≤ s.frontier ∧
        Fits w (s.frontier + (2 * a.vertices + 5 * a.count + 1)) ∧
        ∀ i < a.count, s.mem (a.base + 3 * i) < a.vertices ∧
          s.mem (a.base + 3 * i + 1) < a.vertices)
      (fun _ _ => 0) := by
  unfold adjacencyArraysProg
  realize [realizes_allocBlock, realizes_allocBlockDirty, realizes_csortCountLoop,
    realizes_prefixSumProg, realizes_countingSortProg, realizes_edgeCopyLoop]
  all_goals obtain ⟨h3, hbase, hfit, hlt⟩ := h
  all_goals try first | exact Nat.zero_lt_succ 2 | exact h3 | fits
  all_goals
    let es : List (Fin d.vertices × Fin d.vertices × ℕ) := List.ofFn fun i : Fin d.count =>
      (⟨_, (hlt i i.isLt).1⟩, ⟨_, (hlt i i.isLt).2⟩, s.mem (d.base + 3 * i + 2))
    have hlen : es.length = d.count := List.length_ofFn
    have hes : HoldsRecords 3 d.base (es.map edgeRecord) s.mem := fun i hi => by
      simp [Fin.forall_fin_succ, es, edgeRecord]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := adjacencyArrays_pipeline hmem hes (by rwa [hlen])
      (by rwa [hlen])
    rw [hlen] at h₁ h₂ h₃ h₄ h₅
    first | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅

end Cslib.Algorithms.WordRAM
