/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BaseChange
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.SparseInstance
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.InstantaneousReaction
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseInitial
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.CheckerRounds
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.InitialPotential
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Layout
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Allocation
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases

/-!
# Checking dynamic controllability in `O(M N + K² N + K N log N)`

This file proves the running time of the algorithm of Cairo, Hunsberger and Rizzi. A fixed program
for the word RAM decides whether a network with uncertain durations is dynamically controllable
with instantaneous reaction. For `n` time-points, `m` links and `M` requirements it takes at most
`C (M n + m² n + m n (log n + 1) + n + 1)` instructions, for a constant `C`. The last two terms
matter only for a network without links and requirements.

## Main results

* `exists_sparse_checker`: the program and its running time, for real and for integer times.
* `SparseInstance.inputAdmissible_encode`: every network has a word width at which the program runs
  on it.

## Relation to the source

* The bounds of the network are integers, one word each, and every instruction costs one. The source
  has real bounds and no machine model. Times and durations may be real numbers.
* The word width must fit `SparseInstance.wordBound`, which is polynomial in `n`, `m` and `M` and
  linear in the largest absolute value of a bound.
* As in the source, least durations are positive and at most the greatest ones, links end at
  different time-points, and activations are executable: no link starts where a link ends.
* The input lists the requirements. It may have several for one pair of time-points, of which the
  least counts.
* The searches use a Fibonacci heap.
* The program follows `STNU.reductionCheck`. The file with that program lists where it corrects the
  source's pseudocode.

## References

* [M. Cairo, L. Hunsberger, R. Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Section 3 for the algorithm and the number
  of rounds, Section 2.2 and Section 4 for the running time.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure.PriorityQueue
open Cslib.Algorithms.Lean.Dijkstra.Native Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci
open Cslib.Algorithms.ShortestPaths
open Cslib.Algorithms.TemporalNetworks

/-- The number of cells that the program allocates. -/
private def cells (n m M : ℕ) : ℕ :=
  (placesAt 0 n m M).out + 3 * (n + 2 + 2 * numRecords n m M + m)

private def heapAt (base n : ℕ) : HeapLayout := ⟨n + 1, base⟩

private def tableAt (base n : ℕ) : Block := ⟨base + 9 * n + 14, n + 1⟩

private def allocProg : ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (n, m, M) => Memory.allocDirty (cells n m M)

private theorem realizes_allocProg :
    Realizes .exact allocProg WordEncoding.encode WordEncoding.encode
      (fun w (n, m, M) s => Fits w (s.frontier + cells n m M)) (fun _ _ => 0) := by
  unfold allocProg cells placesAt numRecords
  realize
  all_goals
    rcases d with ⟨n, m, M⟩
    dsimp only at *
    exact h.of_le (by omega)

private def potArgs : LayoutArgs → PotentialArgs × ℕ
  | ⟨base, n, m, M⟩ =>
    (⟨(placesAt base n m M).recs, M, (placesAt base n m M).lowers, m, (placesAt base n m M).pot⟩, n)

/-- The first potential, for the places at `base`. -/
private def firstProg (x : LayoutArgs) : Memory.Prog ℕ := potentialProg (potArgs x)

private def firstSafe (w : ℕ) (x : LayoutArgs) (s : Memory.State) : Prop :=
  let ⟨base, n, m, M⟩ := x
  Fits w (base + cells n m M) ∧ potentialSafe w (potArgs x) s

private theorem realizes_firstProg :
    Realizes .exact firstProg WordEncoding.encode WordEncoding.encode firstSafe
      (fun _ _ => 0) := by
  unfold firstProg potArgs placesAt numRecords
  realize [realizes_potentialProg]
  all_goals
    rcases d with ⟨base, n, m, M⟩
    obtain ⟨h₀, h₁⟩ := h
    unfold cells placesAt numRecords at h₀
    dsimp only at *
    first | exact h₁ | exact h₀.of_le (by omega)

private def runArgs : LayoutArgs → StepArgs × ℕ
  | ⟨base, n, m, M⟩ =>
    ((placesAt base n m M).args n m (numRecords n m M) (heapAt base n) (tableAt base n), 2 * m)

/-- The rounds, for the places at `base`. -/
private def runProg (x : LayoutArgs) : Memory.Prog ℕ := roundsProg (runArgs x)

private def runSafe (w : ℕ) (x : LayoutArgs) (s : Memory.State) : Prop :=
  let ⟨base, n, m, M⟩ := x
  Fits w (base + cells n m M) ∧ roundsSafe w (runArgs x) s

private theorem realizes_runProg :
    Realizes .exact runProg WordEncoding.encode WordEncoding.encode runSafe (fun _ _ => 0) := by
  -- The addresses are computed one after the other.
  have h : Realizes .exact (fun (⟨base, n, m, M⟩ : LayoutArgs) => do
      let R ← (pure (M + 2 * (m * n)) : Memory.Prog ℕ)
      let recs ← pure (base + 10 * n + 15)
      let lowers ← pure (recs + 3 * R)
      let pot ← pure (lowers + 3 * m)
      let todo ← pure (pot + 3 * n)
      let stack ← pure (todo + m)
      let links ← pure (stack + 2 * m + 1)
      roundsProg (⟨⟨⟨n + 1, base⟩, ⟨base + 9 * n + 14, n + 1⟩⟩, ⟨recs, R, lowers, m⟩,
        pot, pot + n, pot + 2 * n, n, links + 7 * m, todo, links, stack⟩, 2 * m))
      WordEncoding.encode WordEncoding.encode runSafe (fun _ _ => 0) := by
    realize [realizes_roundsProg]
    all_goals
      rcases d with ⟨base, n, m, M⟩
      obtain ⟨h₀, h₁⟩ := h
      unfold cells placesAt numRecords at h₀
      dsimp only at *
      first | exact h₁ | exact h₀.of_le (by omega)
  exact h.congr fun _ => rfl

/-- Allocate and write the arrays, find the first potential, and run the rounds. The numbers are
those of the time-points, links and requirements. -/
private def checkProg : ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (n, m, M) => do
    let base ← allocProg (n, m, M)
    layoutProg ⟨base, n, m, M⟩
    let b ← firstProg ⟨base, n, m, M⟩
    if b = 0 then pure 0 else runProg ⟨base, n, m, M⟩

private def checkSafe (w : ℕ) : ℕ × ℕ × ℕ → Memory.State → Prop
  | (n, m, M), s =>
    let x : LayoutArgs := ⟨(Memory.spec 0).clientResult s (allocProg (n, m, M)), n, m, M⟩
    let s₀ := (Memory.spec 0).clientState s (allocProg (n, m, M))
    let s₁ := (Memory.spec 0).clientState s₀ (layoutProg x)
    let s₂ := (Memory.spec 0).clientState s₁ (firstProg x)
    Fits w (s.frontier + cells n m M) ∧ layoutSafe w x s₀ ∧ firstSafe w x s₁ ∧
      ((Memory.spec 0).clientResult s₁ (firstProg x) ≠ 0 → runSafe w x s₂)

private theorem realizes_checkProg :
    Realizes .exact checkProg WordEncoding.encode WordEncoding.encode checkSafe
      (fun _ _ => 0) := by
  unfold checkProg
  realize [realizes_allocProg, realizes_layoutProg, realizes_firstProg, realizes_runProg]
  all_goals
    rcases d with ⟨n, m, M⟩
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    first | exact h₀ | exact h₁ | exact h₂ | exact h₃ ‹_›

/-! ### Correctness and time -/

private theorem SparseInstance.sizes (I : SparseInstance) :
    let base := 3 * I.reqs.length + 4 * I.m + 4
    let R := numRecords I.n I.m I.reqs.length
    base + cells I.n I.m I.reqs.length + stepGrowth I.n I.m R * (2 * I.m) ≤ I.wordBound ∧
      4 * I.reqs.length + 20 + (base + cells I.n I.m I.reqs.length) ≤ I.wordBound ∧
      32 * ((2 * I.n + 2 * I.m + 1) * I.maxAbs) + 16 ≤ I.wordBound ∧
      2 * (I.n * (I.reqs.length + I.m) * I.maxAbs) + 2 * I.maxAbs + 4 ≤ I.wordBound := by
  intro base R
  set M := I.reqs.length with hM
  set S := M + I.m * I.n + I.m + I.n + 1 with hS
  have hB : I.wordBound = 100 * ((I.n + I.m + 1) * S * (I.maxAbs + 1)) := by
    unfold SparseInstance.wordBound; ring
  have h₁ : S + I.m * S ≤ (I.n + I.m + 1) * S * (I.maxAbs + 1) := by
    calc S + I.m * S = (I.m + 1) * S := by ring
      _ ≤ (I.n + I.m + 1) * S := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h₂ : (I.n + I.m + 1) * I.maxAbs + I.maxAbs + 1 ≤
      2 * ((I.n + I.m + 1) * S * (I.maxAbs + 1)) := by
    have : (I.n + I.m + 1) * (I.maxAbs + 1) ≤ (I.n + I.m + 1) * S * (I.maxAbs + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    nlinarith [Nat.zero_le ((I.n + I.m) * I.maxAbs)]
  have h₃ : I.n * (M + I.m) * I.maxAbs ≤ (I.n + I.m + 1) * S * (I.maxAbs + 1) := by
    gcongr <;> omega
  have hR : R = M + 2 * (I.m * I.n) := rfl
  have hc : cells I.n I.m M = 10 * I.n + 15 + 3 * R + 3 * I.m + 3 * I.n + I.m + 2 * I.m + 1 +
      7 * I.m + 3 * (I.n + 2 + 2 * R + I.m) := by
    simp only [cells, placesAt, show numRecords I.n I.m M = R from rfl]; omega
  have hg : stepGrowth I.n I.m R * (2 * I.m) ≤ 60 * (I.m * S) := by
    calc stepGrowth I.n I.m R * (2 * I.m) ≤ 30 * S * (2 * I.m) :=
          Nat.mul_le_mul_right _ (by unfold stepGrowth; omega)
      _ = 60 * (I.m * S) := by ring
  have h₄ : (2 * I.n + 2 * I.m + 1) * I.maxAbs ≤ 2 * ((I.n + I.m + 1) * I.maxAbs) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h₅ : 1 ≤ (I.n + I.m + 1) * S * (I.maxAbs + 1) := by omega
  refine ⟨by omega, by omega, ?_, by omega⟩
  have : (I.n + I.m + 1) * I.maxAbs ≤ (I.n + I.m + 1) * S * (I.maxAbs + 1) := by
    gcongr
    · exact Nat.le_mul_of_pos_right _ (by omega)
    · omega
  omega

/-- The number of memory operations. -/
private def checkTime (n m M : ℕ) : ℕ :=
  1 + (6 * M + 6 * (m * n) + 22 * m) + ((1 + 6 * M + 6 * m) * n + (5 * M + 5 * m)) +
    stepTime n m (numRecords n m M) * (2 * m)

/-- The tables and the potential `h` have what the rounds keep. -/
private theorem SparseInstance.tracks_start (I : SparseInstance) (hW : I.net.Within I.maxAbs)
    {h : Fin I.n → ℤ} (hh : I.net.IsLowerPotential I.net.req h) :
    I.net.Tracks I.maxAbs h 0 I.tables (I.start (Vector.ofFn h)) := by
  have hpot : ((I.start (Vector.ofFn h)).pot[·]) = h := by
    funext p; simp [SparseInstance.start]
  have hedge : (I.start (Vector.ofFn h)).edge = I.net.req := by
    funext p q; simp [SparseInstance.start, STNU.Rounds.edge]
  have hrep : I.tables.Represents I.net I.net.req :=
    STNU.Tables.represents_init leastReq_le mem_of_leastReq_eq
  refine ⟨by rwa [hedge], by rwa [hedge, hpot], ?_, fun p q => by rw [hedge], fun hc => ?_⟩
  · rw [hedge, hpot]
    exact STNU.small_init fun hv => by have := hW.req hv; omega
  · obtain hc | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ := STNU.Tables.mem_records.mp hc
    · have := I.natAbs_req_le hc
      rw [Nat.cast_zero, zero_add, one_mul]
      omega
    · exact absurd hc WithTop.top_ne_coe
    · exact absurd hc WithTop.top_ne_coe

private theorem SparseInstance.length_records (I : SparseInstance) :
    (I.tables.records I.net).length = I.reqs.length + 2 * (I.m * I.n) := by
  simp [STNU.Tables.records, SparseInstance.tables, STNU.Tables.init, List.length_flatMap]
  omega

/-- The arrays stay right when only the potential changes, from `0` to `h`. -/
private theorem SparseInstance.holdsRound_start (I : SparseInstance) {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin I.n → ℤ} (hs : HoldsRound (placesAt base I.n I.m I.reqs.length) I.net I.tables
      (I.start (Vector.replicate I.n 0)) mem)
    (hmem : ∀ a < (placesAt base I.n I.m I.reqs.length).out,
      a < (placesAt base I.n I.m I.reqs.length).pot ∨
        (placesAt base I.n I.m I.reqs.length).single ≤ a → mem' a = mem a)
    (hh : ∀ p : Fin I.n, mem' ((placesAt base I.n I.m I.reqs.length).pot + p) =
      Signed.encode (h p)) :
    HoldsRound (placesAt base I.n I.m I.reqs.length) I.net I.tables (I.start (Vector.ofFn h))
      mem' := by
  have hl : I.net.lowerRecords.length = I.m := by simp [STNU.lowerRecords]
  set P := placesAt base I.n I.m I.reqs.length
  obtain ⟨-, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := places_eq (P := P) rfl
  refine ⟨hs.recs.congr fun a _ ha => ?_, hs.lowers.congr fun a _ ha => ?_, fun p => ?_,
    fun q => ?_, fun q => ?_, fun k i => ?_, hs.queue.congr (fun j => ?_) fun i hi => ?_⟩
  · rw [List.length_map, I.length_records] at ha
    exact hmem a (by omega) (by omega)
  · rw [List.length_map, hl] at ha
    exact hmem a (by omega) (by omega)
  · rw [hh p]; simp [SparseInstance.start]
  · have := q.isLt
    rw [hmem _ (by omega) (by omega)]; exact hs.single q
  · have := q.isLt
    rw [hmem _ (by omega) (by omega)]; exact hs.ends q
  · have := k.isLt
    have := i.isLt
    rw [hmem _ (by omega) (by omega)]; exact hs.links k i
  · have := j.isLt
    exact hmem (P.todo + j) (by omega) (by omega)
  · simp [SparseInstance.start] at hi

private theorem SparseInstance.within (I : SparseInstance) : I.net.Within I.maxAbs := by
  have hN : I.net.WellFormed := I.wellFormed
  refine ⟨fun h => I.natAbs_req_le (mem_of_leastReq_eq h), fun k => (hN.lower_pos k).le,
    hN.lower_le_upper, fun k => ?_⟩
  have : (I.net.upper k).natAbs ≤ I.maxAbs := I.natAbs_upper_le k
  omega

/-- The address of the first array: that of the first word after the input. -/
private def SparseInstance.base (I : SparseInstance) : ℕ := 3 * I.reqs.length + 4 * I.m + 4

/-- The potentials and lengths in a run are at most this. -/
private def SparseInstance.sizeBound (I : SparseInstance) : ℕ := (2 * I.n + 2 * I.m + 1) * I.maxAbs

private def SparseInstance.places (I : SparseInstance) : Places :=
  placesAt I.base I.n I.m I.reqs.length

private def SparseInstance.args (I : SparseInstance) : LayoutArgs :=
  ⟨I.base, I.n, I.m, I.reqs.length⟩

private theorem base_add_cells (base n m M : ℕ) : base + cells n m M =
    (placesAt base n m M).out + 3 * (n + 2 + 2 * numRecords n m M + m) := by
  simp only [cells, placesAt]
  omega

private theorem SparseInstance.validHeap (I : SparseInstance) {w : ℕ} (hw : Fits w I.wordBound) :
    ValidHeap w (I.n + 1) (6 * (2 * I.sizeBound) + 1) (heapAt I.base I.n) := by
  obtain ⟨z₁, z₂, z₃, z₄⟩ := I.sizes
  have h := base_add_cells I.base I.n I.m I.reqs.length
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ :=
    places_eq (base := I.base) (n := I.n) (m := I.m) (M := I.reqs.length) rfl
  change I.base + _ + _ ≤ _ at z₁
  change 32 * I.sizeBound + 16 ≤ _ at z₃
  exact ⟨rfl, hw.of_le (by omega), hw.of_le (by omega),
    hw.of_le (by dsimp only [heapAt]; omega)⟩

/-- **The first potential.** After the layout, the passes find a potential if there is one. -/
private theorem firstProg_spec (I : SparseInstance) {w : ℕ} (hw : Fits w I.wordBound)
    {s : Memory.State} (hf : s.frontier = I.base + cells I.n I.m I.reqs.length)
    (hs : HoldsRound I.places I.net I.tables (I.start (Vector.replicate I.n 0)) s.mem) :
    let A := I.reqs ++ I.net.lowerArcs
    let h := (InPlace.relaxPass A)^[I.n] 0
    firstSafe w I.args s ∧ Memory.FramedTriple w s (firstProg I.args)
      ((1 + 6 * I.reqs.length + 6 * I.m) * I.n + (5 * I.reqs.length + 5 * I.m))
      (Set.Ico I.places.pot (I.places.pot + I.n)) fun b t =>
        b = (open Classical in if InPlace.IsPotential A h then 1 else 0) ∧ t.frontier = s.frontier ∧
          ∀ p : Fin I.n, t.mem (I.places.pot + p) = Signed.encode (h p) := by
  intro A h
  obtain ⟨z₁, z₂, z₃, z₄⟩ := I.sizes
  have hc := base_add_cells I.base I.n I.m I.reqs.length
  change _ = I.places.out + _ at hc
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ := places_eq (P := I.places) rfl
  have hlen : I.net.lowerArcs.length = I.m := by simp [STNU.lowerArcs]
  have hreqs : HoldsRecords 3 I.places.recs (I.reqs.map arcWords) s.mem := by
    have := hs.recs
    unfold STNU.Tables.records at this
    rw [List.append_assoc, List.map_append, HoldsRecords.append_iff, List.map_map] at this
    exact this.1
  have hlow : HoldsRecords 3 I.places.lowers (I.net.lowerArcs.map arcWords) s.mem := by
    have := hs.lowers
    unfold STNU.lowerRecords at this
    rw [List.map_map] at this
    unfold STNU.lowerArcs
    rw [List.map_map]
    exact this
  have hA {p q : Fin I.n} {c : ℤ} (ha : (p, q, c) ∈ A) : c.natAbs ≤ I.maxAbs := by
    rcases List.mem_append.mp ha with ha | ha
    · exact I.natAbs_req_le ha
    · obtain ⟨k, -, hk⟩ := List.mem_map.mp ha
      simp only [Prod.mk.injEq] at hk
      rw [← hk.2.2]
      exact I.natAbs_lower_le k
  obtain ⟨hsafe, hrun⟩ := potentialProg_spec (pot := I.places.pot) (W := I.maxAbs) hreqs hlow
    (fun p => (hs.pot p).trans (by
      simpa [SparseInstance.start] using Signed.encode_natCast_eq_add_self 0))
    (by omega) (by omega) (by omega) hA (hw.of_le (by rw [hlen]; exact z₄))
  rw [hlen] at hsafe hrun
  exact ⟨⟨hw.of_le (show I.base + cells I.n I.m I.reqs.length ≤ _ by
    change I.base + _ + _ ≤ _ at z₁; omega), hsafe⟩, hrun⟩

open Classical in
/-- **The rounds**, from a potential `h`, decide controllability. -/
private theorem runProg_spec (I : SparseInstance) {w : ℕ} (hw : Fits w I.wordBound)
    {s : Memory.State} {h : Fin I.n → ℤ} (hwf : Memory.WellFormed w s)
    (hf : s.frontier = I.base + cells I.n I.m I.reqs.length)
    (hs : HoldsRound I.places I.net I.tables (I.start (Vector.ofFn h)) s.mem)
    (hh : I.net.IsLowerPotential I.net.req h) (hH : ∀ p, (h p).natAbs ≤ I.n * I.maxAbs)
    (hheap : EmptyHeap (I.validHeap hw) s)
    (hzero : heapPotential (I.n + 1) (heapAt I.base I.n) s = 0) :
    runSafe w I.args s ∧ Memory.FramedTriple w s (runProg I.args)
      (stepTime I.n I.m (numRecords I.n I.m I.reqs.length) * (2 * I.m)) Set.univ fun b _ =>
        b = if I.net.IsDynamicallyControllable .instantaneous then 1 else 0 := by
  obtain ⟨z₁, z₂, z₃, z₄⟩ := I.sizes
  change I.base + _ + _ ≤ _ at z₁
  change 32 * I.sizeBound + 16 ≤ _ at z₃
  have hc := base_add_cells I.base I.n I.m I.reqs.length
  change _ = I.places.out + _ at hc
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ := places_eq (P := I.places) rfl
  set R := numRecords I.n I.m I.reqs.length with hR
  have hRM : R = I.reqs.length + 2 * (I.m * I.n) := rfl
  have hN : I.net.WellFormed := I.wellFormed
  have hA (k : Fin I.m) : ¬ I.net.IsContingent (I.net.act k) := fun ⟨j, hj⟩ => I.act_ne_tgt j k hj
  have hlen : (I.tables.records I.net).length = R := I.length_records
  have hD : Dictionary.Memory.Valid (tableAt I.base I.n) w (I.n + 1) (6 * (2 * I.sizeBound) + 2) :=
    ⟨rfl, hw.of_le (by omega)⟩
  have hlay : StepLayout I.n I.m (I.tables.records I.net).length (2 * I.m) (heapAt I.base I.n)
      (tableAt I.base I.n) I.places := by
    rw [hlen]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [heapAt]
      omega
    · dsimp only [tableAt]
      omega
    · refine Finset.disjoint_left.mpr fun a ha ha' => ?_
      simp only [FibonacciHeap.footprint, Finset.mem_Ico, heapAt] at ha
      simp only [Block.mem_footprint, Block.Owns, tableAt] at ha'
      omega
    all_goals omega
  have hgoal := roundsProg_spec (H := I.n * I.maxAbs) (B := I.sizeBound) (I.validHeap hw) hD hlay
    hA hN.tgt_injective I.within hH (le_of_eq (by unfold SparseInstance.sizeBound; ring))
    (I.tracks_start I.within hh) rfl hwf hs (by rw [hlen]; omega)
    (by rw [hlen]; exact hw.of_le (by omega)) (hw.of_le z₃) hheap
  dsimp only at hgoal
  rw [hlen, hzero, Nat.zero_add] at hgoal
  obtain ⟨hsafe, hrun⟩ := hgoal
  refine ⟨⟨hw.of_le (show I.base + cells I.n I.m I.reqs.length ≤ _ by omega), hsafe⟩,
    hrun.mono le_rfl fun b _ ⟨hb, _⟩ => hb.trans ?_⟩
  have hiff := STNU.rounds_init_iff hN hA (h := Vector.ofFn h) (by
    rw [show ((Vector.ofFn h)[·]) = h by funext p; simp]
    exact hh)
  exact if_congr hiff rfl rfl

open Classical in
private theorem checkProg_spec (I : SparseInstance) {w : ℕ} (hw : Fits w I.wordBound) :
    let x := (I.n, I.m, I.reqs.length)
    let s := Memory.State.init I.encode
    checkSafe w x s ∧
      Memory.FramedTriple w s (checkProg x) (checkTime I.n I.m I.reqs.length) Set.univ fun b _ =>
        b = if I.net.IsDynamicallyControllable .instantaneous then 1 else 0 := by
  intro x s
  obtain ⟨z₁, z₂, z₃, z₄⟩ := I.sizes
  change I.base + _ + _ ≤ _ at z₁
  change _ + (I.base + _) ≤ _ at z₂
  change 32 * I.sizeBound + 16 ≤ _ at z₃
  set M := I.reqs.length with hM
  have hc := base_add_cells I.base I.n I.m M
  change _ = I.places.out + _ at hc
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ := places_eq (P := I.places) rfl
  have hbase : I.base = 3 * M + 4 * I.m + 4 := rfl
  have hsf : s.frontier = I.base := by
    change I.encode.length + 1 = _
    rw [I.length_encode, hbase]
  let s₀ : Memory.State := ⟨s.mem, s.frontier + cells I.n I.m M⟩
  have f₀ : s₀.frontier = I.base + cells I.n I.m M := congrArg (· + _) hsf
  have wf : Memory.WellFormed w s := Memory.wellFormed_init (I.inputFits_encode hw)
    (show Fits w s.frontier from hw.of_le (by omega))
  have wf₀ : Memory.WellFormed w s₀ := ⟨hw.of_le (by omega), wf.mem_fits⟩
  have zero {a : ℕ} (ha : I.base ≤ a) : s₀.mem a = 0 :=
    Data.init_mem_of_length_lt (r := 0) (by rw [I.length_encode]; omega)
  have hfoot {a : ℕ} (ha : a ∈ FibonacciHeap.footprint (I.n + 1) (heapAt I.base I.n).base) :
      I.base ≤ a ∧ a < I.places.recs := by
    simp only [FibonacciHeap.footprint, Finset.mem_Ico, heapAt] at ha
    omega
  have hE₀ : EmptyHeap (I.validHeap hw) s₀ := .of_zeroAbove (s := s)
    (Memory.zeroAbove_init I.encode) hsf.symm rfl (by dsimp only [s₀]; omega) wf₀.frontier_fits
  have hE₀' : heapPotential (I.n + 1) (heapAt I.base I.n) s₀ = 0 :=
    heapPotential_eq_zero fun a ha => zero (hfoot ha).1
  -- The arrays.
  obtain ⟨safe₁, T₁⟩ := layoutProg_spec I (base := I.base) (s := s₀) rfl rfl wf₀
    (show I.places.out ≤ _ by omega) (hw.of_le (show I.places.out + 4 * M + 20 ≤ _ by omega))
    (hw.of_le (by
      have : I.maxAbs ≤ I.sizeBound := Nat.le_mul_of_pos_left _ (by omega)
      omega))
  obtain ⟨_, s₁, -, e₁, T₁, m₁, ⟨f₁, h₁⟩, wf₁⟩ := (T₁.wellFormed wf₀).exists_eq
  obtain ⟨hE₁, hE₁'⟩ := hE₀.congr (fun a ha => m₁.2 a (by have := hfoot ha; omega)
    (show ¬ I.places.recs ≤ a by have := hfoot ha; omega)) f₁.ge wf₁.frontier_fits
  -- The first potential.
  obtain ⟨safe₂, T₂⟩ := firstProg_spec I hw (f₁.trans f₀) h₁
  set A := I.reqs ++ I.net.lowerArcs
  set h := (InPlace.relaxPass A)^[I.n] 0
  obtain ⟨b, s₂, r₂, e₂, T₂, m₂, ⟨hb, f₂, h₂⟩, wf₂⟩ := (T₂.wellFormed wf₁).exists_eq
  have k₂ (a : ℕ) (ha : a < s₁.frontier) (h : a < I.places.pot ∨ I.places.single ≤ a) :
      s₂.mem a = s₁.mem a := m₂.2 a ha (by rw [Set.mem_Ico]; omega)
  obtain ⟨hE₂, hE₂'⟩ := hE₁.congr (fun a ha => k₂ a (by have := hfoot ha; omega)
    (.inl (by have := hfoot ha; omega))) f₂.ge wf₂.frontier_fits
  have hpot : InPlace.IsPotential A h ↔ I.net.IsLowerPotential I.net.req h :=
    STNU.isPotential_iff leastReq_le mem_of_leastReq_eq
  -- The rounds.
  have hrun (hA : InPlace.IsPotential A h) := runProg_spec I hw wf₂ (f₂.trans (f₁.trans f₀))
    (I.holdsRound_start h₁ (fun a ha => k₂ a (by change a < I.places.out at ha; omega)) h₂)
    (hpot.mp hA) (STNU.relaxPass_iterate_spec I.within leastReq_le mem_of_leastReq_eq
      (hpot.mp hA)).2 hE₂ (hE₂'.trans (hE₁'.trans hE₀'))
  have hno (hA : ¬ InPlace.IsPotential A h) :
      ¬ I.net.IsDynamicallyControllable .instantaneous := by
    intro hdc
    obtain ⟨t, ht⟩ := hdc.exists_isLowerPotential I.wellFormed .requirement
    exact hA (hpot.mpr (STNU.relaxPass_iterate_spec I.within leastReq_le mem_of_leastReq_eq ht).1)
  have hfits : Fits w (s.frontier + cells I.n I.m M) := hw.of_le (by omega)
  refine ⟨?_, ?_⟩
  · dsimp only [checkSafe, x]
    rw [show (Memory.spec 0).clientResult s (allocProg (I.n, I.m, M)) = I.base from hsf,
      show (Memory.spec 0).clientState s (allocProg (I.n, I.m, M)) = s₀ from rfl,
      show (Memory.spec 0).clientState s₀ (layoutProg ⟨I.base, I.n, I.m, M⟩) = s₁ from e₁,
      show (Memory.spec 0).clientResult s₁ (firstProg ⟨I.base, I.n, I.m, M⟩) = b from r₂,
      show (Memory.spec 0).clientState s₁ (firstProg ⟨I.base, I.n, I.m, M⟩) = s₂ from e₂]
    refine ⟨hfits, safe₁, safe₂, fun hb0 => (hrun ?_).1⟩
    by_contra hA
    exact hb0 (hb.trans (ite_eq_right hA))
  unfold checkProg
  refine Memory.FramedTriple.mono (c := (6 * M + 6 * (I.m * I.n) + 22 * I.m) +
    (((1 + 6 * M + 6 * I.m) * I.n + (5 * M + 5 * I.m)) +
      stepTime I.n I.m (numRecords I.n I.m M) * (2 * I.m)) + 1)
    (.allocDirty_bind hfits ?_) (by unfold checkTime; omega) fun _ _ => id
  suffices h : ∀ a, a = I.base → Memory.FramedTriple w s₀ (do
      layoutProg ⟨a, I.n, I.m, M⟩
      let b ← firstProg ⟨a, I.n, I.m, M⟩
      if b = 0 then pure 0 else runProg ⟨a, I.n, I.m, M⟩) _ _ _ from h _ hsf
  intro a ha
  rw [ha]
  refine .bind_same ((T₁.frame_mono (Set.subset_univ _)).mono le_rfl fun _ t ⟨_, ht⟩ => ?_)
  rw [ht]
  refine .bind_same ((T₂.frame_mono (Set.subset_univ _)).mono le_rfl fun b' t ⟨hb', ht⟩ => ?_)
  rw [hb', ht, hb]
  by_cases hA : InPlace.IsPotential A h
  · rw [ite_eq_left hA, ite_eq_right one_ne_zero]
    exact (hrun hA).2
  · rw [ite_eq_right hA, ite_eq_left rfl]
    exact .pure (ite_eq_right (hno hA)).symm

private theorem SparseInstance.checkTime_le (I : SparseInstance) :
    checkTime I.n I.m I.reqs.length + 1 ≤ 3300 * (I.reqs.length * I.n + I.m ^ 2 * I.n +
      I.m * I.n * (Nat.log 2 I.n + 1) + I.n + 1) := by
  have hm := I.m_le_n
  rcases Nat.eq_zero_or_pos I.n with hn | hn
  · have hM : I.reqs.length = 0 := by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      rintro ⟨p, -, -⟩ -
      exact absurd p.isLt (by omega)
    simp [checkTime, hn, hM, show I.m = 0 by omega]
  set M := I.reqs.length
  set L := Nat.log 2 I.n + 1 with hL
  have hlog : Nat.log 2 (I.n + 1) ≤ L := by
    rw [hL, ← Nat.log_mul_base one_lt_two hn.ne']
    exact Nat.log_mono_right (by omega)
  have h₁ : M ≤ M * I.n := Nat.le_mul_of_pos_right _ hn
  have h₂ : I.m * M ≤ M * I.n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hm
  have h₃ : I.m ^ 2 ≤ I.m ^ 2 * I.n := Nat.le_mul_of_pos_right _ hn
  have h₄ : I.m * I.n ≤ I.m * I.n * L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h₅ : I.m * ((I.n + 1) * (Nat.log 2 (I.n + 1) + 1)) ≤ 4 * (I.m * I.n * L) := by
    calc I.m * ((I.n + 1) * (Nat.log 2 (I.n + 1) + 1)) ≤ I.m * ((2 * I.n) * (2 * L)) := by
          gcongr <;> omega
      _ = 4 * (I.m * I.n * L) := by ring
  have h₆ : checkTime I.n I.m M = 1 + 11 * M + 12 * (I.m * I.n) + 27 * I.m + I.n +
      6 * (M * I.n) + 1036 * (I.m * M) + 2072 * (I.m ^ 2 * I.n) + 688 * I.m ^ 2 +
      676 * (I.m * I.n) + 1020 * I.m +
      644 * (I.m * ((I.n + 1) * (Nat.log 2 (I.n + 1) + 1))) := by
    unfold checkTime stepTime numRecords; ring
  omega

/-- Every network fits some word width. -/
theorem SparseInstance.inputAdmissible_encode :
    InputAdmissible (fun _ (I : SparseInstance) => I.encode) fun I w => Fits w I.wordBound :=
  .of_width SparseInstance.wordBound (fun _ => Nat.lt_two_pow_self)
    fun I => I.inputFits_encode Nat.lt_two_pow_self

/-- **Checking controllability in `O(M N + K² N + K N log N)`**
([CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018], Sections 2.2 and 4), for networks with
integer bounds, positive least durations and executable activations. There is a fixed word-RAM
program, with a constant `C`, that decides whether the network is dynamically controllable with
instantaneous reaction, where times and durations are real numbers. The same program decides it for
integer times and durations. Here `N = I.n` counts the time-points, `K = I.m` the links and
`M = I.reqs.length` the requirements. -/
theorem exists_sparse_checker :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬ prog.ReadsWidth ∧
      let time (I : SparseInstance) (_ : ℕ) := C * (I.reqs.length * I.n + I.m ^ 2 * I.n +
        I.m * I.n * (Nat.log 2 I.n + 1) + I.n + 1)
      prog.DecidesInTime (fun _ (I : SparseInstance) => I.encode)
        {I | (I.net.map (Int.castAddHom ℝ)).IsDynamicallyControllable .instantaneous} time
        (fun I w => Fits w I.wordBound) ∧
      prog.DecidesInTime (fun _ (I : SparseInstance) => I.encode)
        {I | I.net.IsDynamicallyControllable .instantaneous} time
        fun I w => Fits w I.wordBound := by
  classical
  obtain ⟨r, C, pc, prog, hnw, _, _, run⟩ :=
    realizes_checkProg.exists_standard_basis_init_program_state_from_words 0
  suffices h : prog.DecidesInTime (fun _ (I : SparseInstance) => I.encode)
      {I | I.net.IsDynamicallyControllable .instantaneous} (fun I _ => (3300 * C + 1) *
        (I.reqs.length * I.n + I.m ^ 2 * I.n + I.m * I.n * (Nat.log 2 I.n + 1) + I.n + 1))
      fun I w => Fits w I.wordBound from
    ⟨r, 3300 * C + 1, prog, hnw, fun I w hw hin =>
      (h I w hw hin).congr (STNU.isDynamicallyControllable_instantaneous_map_iff
        (f := Int.castAddHom ℝ) Int.cast_strictMono I.wellFormed).symm, h⟩
  intro I w hw hin
  obtain ⟨hsafe, hspec⟩ := checkProg_spec I hw
  have hlen := I.length_encode
  have hB := I.le_wordBound
  have hlayout (j : Fin 3) : I.encode.getD j.val 0 =
      WordEncoding.encode (I.n, I.m, I.reqs.length) j := by
    fin_cases j <;> rfl
  obtain ⟨y, t, hr, hhalt, -, -, hcost⟩ := run w (I.n, I.m, I.reqs.length) I.encode hlayout
    (show 3 ≤ I.encode.length by omega) (hw.of_le (by omega)) hin hsafe hspec.validHistory
  obtain ⟨-, hc, -, hq⟩ := framedTriple_iff_realization.mp hspec
  have hres : (Memory.spec w).clientResult (Memory.State.init I.encode)
      (checkProg (I.n, I.m, I.reqs.length)) =
        if I.net.IsDynamicallyControllable .instantaneous then 1 else 0 := by
    rw [clientResult_width w]; exact hq
  rw [hres] at hhalt
  refine ⟨_, t + 1, ⟨⟨pc, y⟩, t, hr, hhalt, rfl⟩, ?_, ?_, ?_⟩
  · have hT := I.checkTime_le
    have hmul := Nat.mul_le_mul_left C ((Nat.add_le_add_right hc 1).trans hT)
    dsimp only at hcost ⊢
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.add_zero] at hcost
    refine hcost.trans (Nat.add_le_add (hmul.trans (le_of_eq (by ring))) (by omega))
  · change (if _ then 1 else 0 : ℕ) ≤ 1
    split_ifs <;> omega
  · change (if _ then 1 else 0 : ℕ) = 1 ↔ _
    split_ifs with h <;> simp [h]

end Cslib.Algorithms.WordRAM.TemporalNetworks
