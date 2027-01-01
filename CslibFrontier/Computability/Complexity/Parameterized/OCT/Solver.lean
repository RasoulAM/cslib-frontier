/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Iterative
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Preprocess
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RegionQueries
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Rates
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.TapeGuard
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Layers
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Weights

/-!
# Fixed-schedule and fuel-limited compression for Odd Cycle Transversal

Two procedures are inputs to this reduction. One supplies a cut cover for a
numbered digraph. The other decides the promised width-three formulas. The
compression step constructs the torso, both transfer tables, the selected
layers and the list of regions. For any fixed dyadic schedule it then runs the
same search used to recover the deletion mask and coloring.

The guarded trial checks the available fuel before doing any preprocessing.
It uses the same setup and can return a timeout, a definite negative answer
or a witness. The sufficient deadline is used only in the proof.

## Main results

* `Cslib.Complexity.OCT.Solver.search_spec` certifies the answer and bounds
  the actual SAT queries, including those made during witness recovery.
* `Cslib.Complexity.OCT.Solver.compress_correct` supplies the oracle contract
  required by iterative compression. Neither result bounds machine time.
* `Cslib.Complexity.OCT.Adaptive.attempt_iff` characterizes completion by the reference trace.
* `Cslib.Complexity.OCT.Adaptive.attempt_spec` certifies completed answers and supplies
  a sufficient deadline under a bound on the SAT backend.

## References

Adapted from SiliconRaven's [OCT/Solver.lean][original] and [OCT/Adaptive.lean][adaptive].

[adaptive]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Adaptive.lean

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Solver.lean
-/

public section

namespace Cslib.Complexity.OCT.Solver

open Network Weights Cslib.ForMathlib.Digraph

variable {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] (hg : Enumerates G)

@[instance_reducible] private def orderH : LinearOrder H :=
  let e := onList G.h hg.hnodup hg.htotal
  LinearOrder.lift' e.symm e.symm.injective

/-- Use the supplied vertex order to number retained vertices and to break ties.
Deduplicate the lifted regions before listing them. -/
@[nospecialize] def regions (Z : Finset H) (m b : ℕ) : List (Finset H) :=
  letI := orderH G hg
  let A : Input W ↥Z :=
    ⟨(Fintype.orderIsoFinOfCardEq ↥Z rfl).toEquiv, onList G.w hg.wnodup hg.wtotal⟩
  let t := torsoTable G hg Z
  letI := torsoDec G hg Z t rfl
  let r := A.rows (torso (portGraph G.outside G.cross G.base) (portEmbedding Z))
  let ports := List.ofFn (portEnum A.base)
  Layers.columns (Reduction.lift Z m b
    (Layers.layer ports ports (grid W ↥Z) r.copies r.originals))

/-- Evaluating the region list with the supplied numbering uses the retained
vertices in their induced order and the two port labels for every boundary vertex. -/
theorem regions_eq (Z : Finset H) (m b : ℕ) :
    let e := onList G.h hg.hnodup hg.htotal
    let _ := LinearOrder.lift' e.symm e.symm.injective
    let A : Input W ↥Z :=
      ⟨(Fintype.orderIsoFinOfCardEq ↥Z rfl).toEquiv, onList G.w hg.wnodup hg.wtotal⟩
    let _ := torsoDec G hg Z (torsoTable G hg Z) rfl
    let r := A.rows (torso (portGraph G.outside G.cross G.base) (portEmbedding Z))
    let ports := List.ofFn (portEnum A.base)
    regions G hg Z m b = Layers.columns (Reduction.lift Z m b
      (Layers.layer ports ports (grid W ↥Z) r.copies r.originals)) := by
  rfl

/-- Every feasible compression is feasible in some listed region. The region size
and count bounds hold even when the cut cover is the entire interior. -/
theorem regions_valid {k b : ℕ} (hm : Fintype.card W ≤ k + 1) (hb : 0 < b) (hbm : b ≤ k + 1)
    {Z : Finset H} (hc : CutCover (portGraph G.outside G.cross G.base) Z) :
    let rs := regions G hg Z (k + 1) b
    rs.Nodup ∧ Reduction.Valid G k b rs.toFinset := by
  let _ := orderH G hg
  let A : Input W ↥Z :=
    ⟨(Fintype.orderIsoFinOfCardEq ↥Z rfl).toEquiv, onList G.w hg.wnodup hg.wtotal⟩
  let t := torsoTable G hg Z
  let _ := torsoDec G hg Z t rfl
  let E := torso (portGraph G.outside G.cross G.base) (portEmbedding Z)
  let r := A.rows E
  let ports := List.ofFn (portEnum A.base)
  have all (p) : p ∈ ports := List.mem_ofFn.mpr ((portEnum A.base).surjective p)
  have ha (u p) : (Polynomial.ofCoeffList (r.copies u p)).natDegree ≤ grid W ↥Z := by
    obtain ⟨e, _, _, _, h, _⟩ := A.rows_spec E u p
    exact e.symm ▸ h.1
  have hb' (u p) : (Polynomial.ofCoeffList (r.originals u p)).natDegree ≤ grid W ↥Z := by
    obtain ⟨_, e, _, _, _, h⟩ := A.rows_spec E u p
    exact e.symm ▸ h.1
  let L := Layers.layer ports ports (grid W ↥Z) r.copies r.originals
  obtain ⟨nd, eq⟩ := Layers.columns_spec (Reduction.lift Z (k + 1) b L)
  refine ⟨nd, ?_⟩
  change Reduction.Valid G k b (Layers.columns (Reduction.lift Z (k + 1) b L)).toFinset
  convert (show Reduction.Valid G k b (Reduction.lift Z (k + 1) b L) from ?_) using 1
  · ext J
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp eq J
  unfold L
  rw [funext (Layers.layer_eq ports ports all all ha hb')]
  exact Reduction.of_tests G hg hm hb hbm hc _ _ _ fun _ _ _ can =>
    A.separates E ((portShape_portGraph _ _ _).torso Z) can

-- Fix the region order, enumeration proofs and query arity before choosing an evaluator.
private def withSetup {α : Type*} (p : Preprocess.Procedure) (k i : ℕ)
    (eval : (∀ u, u ∈ G.w) → (∀ v, v ∈ G.h) → ℕ → List (Finset H) → α) : α :=
  let Z := Preprocess.wrap p G hg
  let rs := regions G hg Z (k + 1) (Rates.block (k + 1) i)
  eval (fun u => List.mem_toFinset.mp (hg.wtotal.symm ▸ Finset.mem_univ u))
    (fun v => List.mem_toFinset.mp (hg.htotal.symm ▸ Finset.mem_univ v))
    (Rates.padded Reduction.paddingFactor (k + 1) i) rs

variable [DecidableRel G.inside]

/-- On one enumerated compression instance, run the search at schedule index `i`.
The trace records only the SAT queries actually submitted. -/
def search (p : Preprocess.Procedure) (dec : SatSearch.SAT) (k i : ℕ) :=
  withSetup G hg p k i fun hw hh n rs => RegionSearch.run dec G hw hh k n rs

/-- Success and the returned witness agree with compression feasibility. The query
count bound and common arity depend only on the budget and the schedule index. -/
theorem search_spec {p : Preprocess.Procedure} (hp : Preprocess.Spec p)
    {dec : SatSearch.SAT} (ok : SatSearch.Spec dec) {k : ℕ}
    (hm : Fintype.card W ≤ k + 1) (i : ℕ) :
    let n := Rates.padded Reduction.paddingFactor (k + 1) i
    let t := search G hg p dec k i
    (t.answer.isSome = true ↔ Solves G k) ∧
      (∀ a, t.answer = some a → Iterative.Good G k a) ∧
      t.queries.length ≤ maxRegions (k + 1) (Rates.block (k + 1) i) * (n + 1) ∧
      ∀ q ∈ t.queries, q.arity = n ∧ Counter.Width3 q.formula ∧ SatSearch.Covers q.formula ∧
        q.formula.length ≤ RegionSearch.clauseCap n ∧ n + q.formula.length + 2 ≤ (n + 2) ^ 9 := by
  obtain ⟨hb, hbm, _⟩ := Rates.block_bounds (m := k + 1) (i := i) (Nat.succ_pos _)
  obtain ⟨nd, h⟩ := regions_valid G hg hm hb hbm (Preprocess.covers hp G hg)
  have hw : G.w.length ≤ k + 1 := by
    rwa [← List.toFinset_card_of_nodup hg.wnodup, hg.wtotal, Finset.card_univ]
  unfold search withSetup
  exact RegionSearch.run_valid G _ _ k (2 ^ i) (Nat.pow_pos (by decide)) hw _ nd
    (fun _ _ => hg.hnodup.filter _) h dec ok

private instance : Decidable (Enumerates G) := decidable_of_iff
  (G.w.Nodup ∧ G.h.Nodup ∧ G.w.toFinset = Finset.univ ∧ G.h.toFinset = Finset.univ)
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.wnodup, h.hnodup, h.wtotal, h.htotal⟩⟩

/-- Return the assignment from the successful search, rejecting malformed enumerations. -/
def compress (p : Preprocess.Procedure) (dec : SatSearch.SAT) (i : ℕ) : Iterative.Oracle :=
  fun _ _ _ _ _ _ G _ _ _ k =>
    if h : Enumerates G then (search G h p dec k i).answer else none

/-- With a cut cover and a correct SAT decision procedure, each schedule index gives a
correct compression oracle. No size or speed hypothesis on either procedure is used. -/
theorem compress_correct {p : Preprocess.Procedure} (hp : Preprocess.Spec p)
    {dec : SatSearch.SAT} (ok : SatSearch.Spec dec) (i : ℕ) :
    Iterative.Correct (compress p dec i) := by
  intro W H _ _ _ _ G _ _ _ k hg hm
  simp only [compress, dite_eq_left hg]
  obtain ⟨hit, good, _⟩ := search_spec G hg hp ok hm.le i
  refine ⟨good, fun fail yes => ?_⟩
  have := hit.mpr yes
  simp [fail] at this

-- Instantiate the public solver with no additional hypothesis on the graph.
private example {V : Type} [Fintype V] [LinearOrder V] (g : SimpleGraph V)
    [DecidableRel g.Adj] (k i : ℕ) {p : Preprocess.Procedure} (hp : Preprocess.Spec p)
    {dec : SatSearch.SAT} (ok : SatSearch.Spec dec) :
    (Iterative.solve (compress p dec i) (compress_correct hp ok i) g k).found.isSome = true ↔
      ∃ D : Finset V, D.card ≤ k ∧ (g.induce {u | u ∉ D}).IsBipartite :=
  Iterative.solve_iff _ _ _ _

end Cslib.Complexity.OCT.Solver

namespace Cslib.Complexity.OCT.Adaptive

open SatSearch (SAT Covers)
open Counter (Width3)

variable {W H : Type*} [Fintype W] [Fintype H] [DecidableEq W] [DecidableEq H]
  (G : Instance W H) [DecidableRel G.outside] [DecidableRel G.cross] [DecidableRel G.inside]
  (hg : Network.Enumerates G) (p : Preprocess.Procedure) (lim : Fuel.Limited) (x : RestartInput)

/-- Try a single compression with a common fuel allowance for its SAT queries.
The input length can be the size of the whole graph even on a proper prefix. -/
def attempt : Option (Option (Iterative.Assignment W H)) :=
  if Resources.base x.k x.inputLength (Isolation.budget x.c x.k) x.index ≤ x.fuel then
    Solver.withSetup G hg p x.k x.index fun hw hh n rs =>
      Fuel.run lim x.fuel G hw hh x.k n rs
  else none

/-- The branch taken by a compression attempt. The exact region order and padded
arity agree with the arguments supplied to the fuel-limited evaluator. -/
theorem attempt_eq :
    let hw := fun u => List.mem_toFinset.mp (hg.wtotal.symm ▸ Finset.mem_univ u)
    let hh := fun v => List.mem_toFinset.mp (hg.htotal.symm ▸ Finset.mem_univ v)
    attempt G hg p lim x =
      if Resources.base x.k x.inputLength (Isolation.budget x.c x.k) x.index ≤ x.fuel then
        Fuel.run lim x.fuel G hw hh x.k (Rates.padded Reduction.paddingFactor (x.k + 1) x.index)
          (Solver.regions G hg (Preprocess.wrap p G hg) (x.k + 1) (Rates.block (x.k + 1) x.index))
      else none := by
  rfl

/-- Agreement on definite answers suffices, without any assumption on the speed of the
backend, the quality of the cut cover or the boundary size. -/
theorem attempt_iff (dec : SAT)
    (sound : ∀ n F, Width3 F → Covers F → ∀ b, lim x.fuel n F = some b → b = dec n F)
    (s : Option (Iterative.Assignment W H)) :
    let r := Solver.search G hg p dec x.k x.index
    attempt G hg p lim x = some s ↔
      Resources.base x.k x.inputLength (Isolation.budget x.c x.k) x.index ≤ x.fuel ∧
      s = r.answer ∧ ∀ q ∈ r.queries, (lim x.fuel q.arity q.formula).isSome = true := by
  dsimp only [attempt]
  split
  · rename_i h
    rw [and_iff_right h]
    unfold Solver.search Solver.withSetup
    exact Fuel.run_iff _ _ G _ _ _ _ _ dec sound s
  · rename_i h
    simp [h]

variable {p lim x}

/-- Any completed trial decides feasibility and returns a valid assignment on success.
The deadline guarantees completion if the backend answers promised queries within
its allowance, measured using their actual arities and clause counts. -/
theorem attempt_spec (hp : Preprocess.Spec p) {dec : SAT} (ok : SatSearch.Spec dec)
    (hm : Fintype.card W ≤ x.k + 1)
    (sound : ∀ n F, Width3 F → Covers F → ∀ b, lim x.fuel n F = some b → b = dec n F) :
    let a := attempt G hg p lim x
    (∀ s, a = some s → (s.isSome = true ↔ Solves G x.k) ∧
      ∀ w, s = some w → Iterative.Good G x.k w) ∧
    ∀ (e : ℕ) (f : ℕ → ℝ),
      (∀ n F, Width3 F → Covers F →
        (n + F.length + 2) ^ e * ⌈Real.exp (f n)⌉₊ ≤ x.fuel → (lim x.fuel n F).isSome = true) →
      Premises.deadline x.k x.inputLength (Isolation.budget x.c x.k)
        Reduction.paddingFactor e f x.index ≤ x.fuel → a.isSome = true := by
  obtain ⟨hit, valid, _, bounds⟩ := Solver.search_spec G hg hp ok hm x.index
  have complete := attempt_iff G hg p lim x dec sound
  constructor
  · intro s hs
    rw [((complete s).mp hs).2.1]
    exact ⟨hit, valid⟩
  intro e f timely ht
  simp only [Premises.deadline, max_le_iff] at ht
  refine Option.isSome_iff_exists.mpr ⟨_, (complete _).mpr ⟨ht.2.1, rfl, ?_⟩⟩
  intro q hq
  obtain ⟨hn, hw, hc, _, hsize⟩ := bounds q hq
  apply timely q.arity q.formula hw hc
  generalize q.formula.length = len at hsize ⊢
  rw [hn]
  refine le_trans ?_ ht.2.2
  rw [pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize _)

end Cslib.Complexity.OCT.Adaptive
