/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.WeightedCut.Contraction
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.MAOrdering
import CslibFrontier.Foundations.Data.Fin.Decode

/-!
# The Stoer–Wagner minimum cut algorithm

The Stoer–Wagner algorithm [StoerWagner1997] computes a global minimum cut of a weighted
multigraph `W : Fin n → Fin n → ℕ` (`Cslib.WeightedCut.IsMultigraph`) deterministically. Each
*phase* computes a maximum adjacency ordering of the current supervertices by maximum adjacency
search (`Cslib.WeightedCut.maSearch`), records the *cut of the phase*, the cut `{t}` of its last
vertex `t`, and merges `t` into the second to last vertex `s`. After `n - 1` phases one supervertex
is left, and the lightest cut of the phase is a global minimum cut.

Correctness has two parts. By the MA-ordering lemma
(`Cslib.WeightedCut.cutWeight_singleton_le_of_isMAOrdering`), the cut of the phase weighs at most
every cut separating `s` and `t`. A cut not separating `s` and `t` survives merging them with the
same weight (`Cslib.WeightedCut.cutWeight_contractCut`), so the minimum cut weight is the smaller of
the weight of the cut of the phase and the minimum cut weight after the merge
(`minCut_eq_min_contractMatrix`, the phase recursion of [StoerWagner1997]). Contraction is that of
`CslibFrontier.Foundations.Combinatorics.WeightedCut.Contraction` (`contractMatrix`,
`contractPart`),
which keeps the supervertices as `Fin m` and moves the last one into the freed slot; it is shared
with Karger's algorithm and needs no probability.

A machine-checked `O(n³)` running-time certificate for the dense array implementation lives in
`CslibFrontier.Algorithms.WordRAM.StoerWagner`.

## Main definitions

* `Cslib.Algorithms.Lean.StoerWagner.maOrder`: a maximum adjacency ordering of `Fin k`.
* `Cslib.Algorithms.Lean.StoerWagner.CutResult`: one side of a cut and its weight.
* `Cslib.Algorithms.Lean.StoerWagner.run`: the phases on the supervertices of a contraction.
* `Cslib.Algorithms.Lean.StoerWagner.stoerWagner`: the algorithm, answering one side of a minimum
  cut and its weight.
* `Cslib.Algorithms.Lean.StoerWagner.stoerWagnerImpl`: flat-array compiled implementation of
  `stoerWagner`.

## Main results

* `Cslib.Algorithms.Lean.StoerWagner.perm_maOrder`,
  `Cslib.Algorithms.Lean.StoerWagner.isMAOrdering_maOrder`: `maOrder` lists every vertex once in
  maximum adjacency order.
* `Cslib.Algorithms.Lean.StoerWagner.minCut_eq_min_contractMatrix`,
  `Cslib.Algorithms.Lean.StoerWagner.minCut_eq_min_minCutBetween`: the phase recursion.
* `Cslib.Algorithms.Lean.StoerWagner.minCut_eq_min_of_isMAOrdering`: one phase.
* `Cslib.Algorithms.Lean.StoerWagner.run_spec`,
  `Cslib.Algorithms.Lean.StoerWagner.stoerWagner_spec`: the algorithm answers a non-trivial cut of
  minimum weight, and its weight.
* `Cslib.Algorithms.Lean.StoerWagner.stoerWagner_eq_stoerWagnerImpl`: unconditional `@[csimp]`
  equality between `stoerWagner` and `stoerWagnerImpl`.

## Limitations

Weights are natural numbers, as in `Cslib.WeightedCut`; rational weights can be scaled to natural
numbers, real weights are not covered. The algorithm answers one minimum cut, not all of them. The
`O(n m + n² log n)` Fibonacci-heap variant of [StoerWagner1997] is not formalized here.

## References

* [M. Stoer and F. Wagner, *A Simple Min-Cut Algorithm*][StoerWagner1997]
* [H. Nagamochi and T. Ibaraki, *Computing Edge-Connectivity in Multigraphs and Capacitated
  Graphs*][NagamochiIbaraki1992]
-/

public section

namespace Cslib.Algorithms.Lean.StoerWagner

open Cslib.WeightedCut

/-! ### The algorithm -/

/-- A maximum adjacency ordering of `Fin k`, by maximum adjacency search starting from vertex `0`
(ties broken towards smaller vertices). -/
@[expose] def maOrder {k : ℕ} (W : Fin k → Fin k → ℕ) : List (Fin k) :=
  maSearch W k (fun _ => 0) (List.finRange k)

private theorem maOrder_spec {k : ℕ} (W : Fin k → Fin k → ℕ) :
    (maOrder W).Perm (List.finRange k) ∧ IsMAOrderingFrom W ∅ (maOrder W) :=
  maSearch_spec W k (fun _ => 0) ∅ (List.finRange k)
    (List.nodup_finRange k) (by simp) (fun y => by simp) (by simp)

/-- `maOrder W` lists every vertex once. -/
theorem perm_maOrder {k : ℕ} (W : Fin k → Fin k → ℕ) : (maOrder W).Perm (List.finRange k) :=
  (maOrder_spec W).1

/-- `maOrder W` is a maximum adjacency ordering. -/
theorem isMAOrdering_maOrder {k : ℕ} (W : Fin k → Fin k → ℕ) : IsMAOrdering W (maOrder W) :=
  ⟨(perm_maOrder W).nodup_iff.mpr (List.nodup_finRange k),
    fun v => (perm_maOrder W).mem_iff.mpr (List.mem_finRange v), (maOrder_spec W).2⟩

/-- The last two entries `(s, t)` of a list, and `(d, d)` for shorter lists. -/
private def lastTwo {α : Type*} (d : α) (l : List α) : α × α :=
  match l.reverse with
  | t :: s :: _ => (s, t)
  | _ => (d, d)

/-- A list of length at least two ends with the two entries of `lastTwo`. -/
private theorem exists_eq_append_lastTwo {α : Type*} (d : α) {l : List α} (hl : 2 ≤ l.length) :
    ∃ p, l = p ++ [(lastTwo d l).1, (lastTwo d l).2] := by
  unfold lastTwo
  rcases h : l.reverse with _ | ⟨t, _ | ⟨s, r⟩⟩
  · simp [List.reverse_eq_nil_iff.mp h] at hl
  · have := congrArg List.length h
    simp only [List.length_reverse, List.length_singleton] at this
    omega
  · refine ⟨r.reverse, ?_⟩
    rw [← List.reverse_reverse l, h]
    simp

/-- The answer of the algorithm: one side of a cut, and the weight of the cut. -/
structure CutResult (n : ℕ) where
  /-- One side of the cut. -/
  side : Finset (Fin n)
  /-- The weight of the cut. -/
  weight : ℕ
  deriving DecidableEq

/-- The phases of the algorithm on the supervertices `Fin (k + 2)` of the contraction
`part : Fin n → Fin (k + 2)` of the input. A phase computes a maximum adjacency ordering, ending
with `s, t`, and merges `t` into `s`; the answer is the cut of the phase, the original vertices
mapped to `t`, unless the phases after the merge find a cut at most as heavy. With two
supervertices left the cut of the single phase is that of supervertex `1`. -/
def run {n : ℕ} : (k : ℕ) → (Fin (k + 2) → Fin (k + 2) → ℕ) → (Fin n → Fin (k + 2)) →
    CutResult n
  | 0, W, part => ⟨pullbackCut part {1}, rowDeg W 1⟩
  | k + 1, W, part =>
    let st := lastTwo 0 (maOrder W)
    let phase : CutResult n := ⟨pullbackCut part {st.2}, rowDeg W st.2⟩
    if hst : st.1 = st.2 then phase else
      let rest := run k (contractMatrix W st.1 st.2) (contractPart part st.1 st.2 hst)
      if rest.weight ≤ phase.weight then rest else phase

/-- On two supervertices, `run` returns the cut of supervertex `1`. -/
theorem run_zero {n : ℕ} (W : Fin 2 → Fin 2 → ℕ) (part : Fin n → Fin 2) :
    run 0 W part = ⟨pullbackCut part {1}, rowDeg W 1⟩ := by rfl

/-- Step equation for `run` when `maOrder W` ends with distinct vertices `s, t`. -/
theorem run_succ {n k : ℕ} (W : Fin (k + 3) → Fin (k + 3) → ℕ) (part : Fin n → Fin (k + 3))
    {p : List (Fin (k + 3))} {s t : Fin (k + 3)} (hp : maOrder W = p ++ [s, t]) (hst : s ≠ t) :
    run (k + 1) W part =
      let phase : CutResult n := ⟨pullbackCut part {t}, rowDeg W t⟩
      let rest := run k (contractMatrix W s t) (contractPart part s t hst)
      if rest.weight ≤ phase.weight then rest else phase := by
  have hlast : lastTwo 0 (maOrder W) = (s, t) := by
    simp [lastTwo, hp]
  rw [run]
  dsimp only
  rw [hlast]
  simp only [hst, ↓reduceDIte]

/-- **The Stoer–Wagner algorithm** [StoerWagner1997]: one side of a minimum cut of the multigraph
`W` on `Fin n`, and its weight. With fewer than two vertices there is no non-trivial cut, and the
answer is `(∅, 0)`. -/
@[expose] def stoerWagner : {n : ℕ} → (Fin n → Fin n → ℕ) → CutResult n
  | 0, _ => ⟨∅, 0⟩
  | 1, _ => ⟨∅, 0⟩
  | n + 2, W => run n W id

/-! ### Correctness -/

/-- **The phase recursion** of [StoerWagner1997]: if `X` is a minimum cut separating `s` and `t`,
the global minimum cut weight is the smaller of the weight of `X` and the global minimum cut weight
after merging `t` into `s`. -/
theorem minCut_eq_min_contractMatrix {k : ℕ} {W : Fin (k + 3) → Fin (k + 3) → ℕ}
    (hW : IsMultigraph W) {s t : Fin (k + 3)} (hst : s ≠ t) {X : Finset (Fin (k + 3))}
    (hX : s ∈ X ↔ t ∉ X) (hmin : ∀ Y, (s ∈ Y ↔ t ∉ Y) → cutWeight W X ≤ cutWeight W Y) :
    minCut W = min ↑(cutWeight W X) (minCut (contractMatrix W s t)) := by
  have hc := isContractionOf_contract (isContractionOf_id hW) hst
  have hXnt : IsNonTrivialCut X := by
    by_cases hs : s ∈ X
    · exact ⟨⟨s, hs⟩, fun h => hX.mp hs (h ▸ Finset.mem_univ t)⟩
    · exact ⟨⟨t, by tauto⟩, fun h => hs (h ▸ Finset.mem_univ s)⟩
  refine le_antisymm (le_min (minCut_le_cutWeight W hXnt) (minCut_le_of_isContractionOf hc)) ?_
  obtain ⟨C, hCnt, hCw⟩ := exists_minCut_achiever (by simp) W
  rw [← hCw]
  by_cases hsep : s ∈ C ↔ t ∉ C
  · exact (min_le_left _ _).trans (ENat.natCast_le_natCast.mpr (hmin C hsep))
  · have hsame : s ∈ C ↔ t ∈ C := by tauto
    have hBnt : IsNonTrivialCut (contractCut t C) := isNonTrivialCut_of_pullbackCut
      (contractPart id s t hst) (by rwa [pullbackCut_contractCut id hst hsame, pullbackCut_id])
    exact (min_le_right _ _).trans
      ((minCut_le_cutWeight _ hBnt).trans_eq
        (congrArg Nat.cast (cutWeight_contractCut hW hst hsame)))

/-- **The phase recursion** in terms of the minimum `s`–`t` cut weight `λ(s, t)`
(`Cslib.WeightedCut.minCutBetween`): for distinct `s` and `t`, the global minimum cut weight is
`min (λ(s, t)) (minCut (contractMatrix W s t))`. -/
theorem minCut_eq_min_minCutBetween {k : ℕ} {W : Fin (k + 3) → Fin (k + 3) → ℕ}
    (hW : IsMultigraph W) {s t : Fin (k + 3)} (hst : s ≠ t) :
    minCut W = min (minCutBetween W s t) (minCut (contractMatrix W s t)) := by
  obtain ⟨X, hs, ht, hX⟩ := exists_cutWeight_eq_minCutBetween W hst
  rw [← hX]
  refine minCut_eq_min_contractMatrix hW hst (by tauto) fun Y hY => ?_
  rw [← ENat.natCast_le_natCast, hX]
  by_cases hsY : s ∈ Y
  · exact minCutBetween_le_cutWeight W hsY (hY.mp hsY)
  · rw [minCutBetween_comm hW]
    exact minCutBetween_le_cutWeight W (by tauto) hsY

/-- **One phase**: for the last two vertices `s, t` of a maximum adjacency ordering, the global
minimum cut weight is the smaller of the weight of the cut of the phase `{t}` and the global
minimum cut weight after merging `t` into `s`. -/
theorem minCut_eq_min_of_isMAOrdering {k : ℕ} {W : Fin (k + 3) → Fin (k + 3) → ℕ}
    (hW : IsMultigraph W) {p : List (Fin (k + 3))} {s t : Fin (k + 3)}
    (hl : IsMAOrdering W (p ++ [s, t])) :
    minCut W = min ↑(cutWeight W {t}) (minCut (contractMatrix W s t)) := by
  have hst : s ≠ t := by simpa using (List.nodup_append.mp hl.nodup).2.1
  exact minCut_eq_min_contractMatrix hW hst (by simp [hst])
    fun Y hY => cutWeight_singleton_le_of_isMAOrdering hW hl hY

/-- The phases on a contraction of `W₀` answer a non-trivial cut of `W₀` with its weight, and that
weight is the global minimum cut weight of the contraction. -/
theorem run_spec {n : ℕ} {W₀ : Fin n → Fin n → ℕ} :
    ∀ (k : ℕ) {W : Fin (k + 2) → Fin (k + 2) → ℕ} {part : Fin n → Fin (k + 2)},
      IsContractionOf W₀ part W →
      IsNonTrivialCut (run k W part).side ∧ cutWeight W₀ (run k W part).side =
        (run k W part).weight ∧ ↑(run k W part).weight = minCut W
  | 0, W, part, hC => by
    have hW := hC.multigraph
    refine ⟨isNonTrivialCut_pullbackCut hC.surj (isNonTrivialCut_singleton (by simp) 1), ?_, ?_⟩
    · simp only [run]
      rw [cutWeight_pullbackCut hC, cutWeight_singleton hW]
    · simp only [run]
      refine le_antisymm ?_ (minCut_le_rowDeg (by simp) hW 1)
      rw [le_minCut_iff]
      intro B hB
      rw [cutWeight_fin_two hW hB, ← cutWeight_singleton hW,
        ← cutWeight_fin_two hW (isNonTrivialCut_singleton (by simp) 1)]
  | k + 1, W, part, hC => by
    have hW := hC.multigraph
    have hl := isMAOrdering_maOrder W
    have hlen : 2 ≤ (maOrder W).length := by
      rw [(perm_maOrder W).length_eq]
      simp
    obtain ⟨p, hp⟩ := exists_eq_append_lastTwo 0 hlen
    rw [hp] at hl
    have hst : (lastTwo 0 (maOrder W)).1 ≠ (lastTwo 0 (maOrder W)).2 := by
      simpa using (List.nodup_append.mp hl.nodup).2.1
    have hphase := minCut_eq_min_of_isMAOrdering hW hl
    rw [cutWeight_singleton hW] at hphase
    obtain ⟨ih1, ih2, ih3⟩ := run_spec k (isContractionOf_contract hC hst)
    have hpt : cutWeight W₀ (pullbackCut part {(lastTwo 0 (maOrder W)).2}) =
        rowDeg W (lastTwo 0 (maOrder W)).2 := by
      rw [cutWeight_pullbackCut hC, cutWeight_singleton hW]
    have hpnt : IsNonTrivialCut (pullbackCut part {(lastTwo 0 (maOrder W)).2}) :=
      isNonTrivialCut_pullbackCut hC.surj (isNonTrivialCut_singleton (by simp) _)
    simp only [run, dite_eq_right hst]
    split_ifs with hle
    · refine ⟨ih1, ih2, ?_⟩
      rw [hphase, ← ih3, min_eq_right (ENat.natCast_le_natCast.mpr hle)]
    · refine ⟨hpnt, hpt, ?_⟩
      dsimp only at hle ⊢
      rw [hphase, ← ih3, min_eq_left (ENat.natCast_le_natCast.mpr (by omega))]

/-- **Correctness of the Stoer–Wagner algorithm** [StoerWagner1997]: on a multigraph with at least
two vertices it answers a non-trivial cut of minimum weight, and the weight of that cut. -/
theorem stoerWagner_spec {n : ℕ} (hn : 2 ≤ n) {W : Fin n → Fin n → ℕ} (hW : IsMultigraph W) :
    IsNonTrivialCut (stoerWagner W).side ∧ ↑(cutWeight W (stoerWagner W).side) = minCut W ∧
      ↑(stoerWagner W).weight = minCut W := by
  obtain _ | _ | n := n <;> try omega
  obtain ⟨h1, h2, h3⟩ := run_spec n (isContractionOf_id hW)
  exact ⟨h1, (congrArg Nat.cast h2).trans h3, h3⟩

/-! ### Compiled implementation -/

/-- The last two vertices `(s, t)` selected by a maximum adjacency search phase. -/
private structure MAPair where
  /-- Second-to-last selected vertex `s`. -/
  s : ℕ
  /-- Last selected vertex `t`. -/
  t : ℕ

/-- Snapshot of a candidate phase cut: the supervertex assignment array, the singleton supervertex
index forming one side of the cut, and the cut weight. -/
private structure BestCut (n : ℕ) where
  /-- Supervertex assignment at the phase achieving `weight`. -/
  part : Vector ℕ n
  /-- Supervertex index forming one side of the cut. -/
  target : ℕ
  /-- Weight of the cut. -/
  weight : ℕ

private def BestCut.toCutResult {n : ℕ} (b : BestCut n) : CutResult n :=
  ⟨Finset.univ.filter fun v : Fin n => b.part[v.val] = b.target, b.weight⟩

private def updateBest {n : ℕ} (best : Option (BestCut n)) (cand : BestCut n) : BestCut n :=
  match best with
  | none => cand
  | some b => if cand.weight ≤ b.weight then cand else b

private def initMat {n : ℕ} (hn : 0 < n) (W : Fin n → Fin n → ℕ) : Vector ℕ (n * n) :=
  (Vector.finRange (n * n)).map fun idx =>
    W ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩ ⟨idx.val % n, Nat.mod_lt _ hn⟩

private def maPickGo {m : ℕ} (used : Vector Bool m) (key : Vector ℕ m)
    (i bestIdx bestKey : ℕ) : ℕ :=
  if hi : i < m then
    if used[i] then
      maPickGo used key (i + 1) bestIdx bestKey
    else if bestIdx == m || bestKey < key[i] then
      maPickGo used key (i + 1) i key[i]
    else
      maPickGo used key (i + 1) bestIdx bestKey
  else
    bestIdx
termination_by m - i

private def maUpdate {m : ℕ} (w : Vector ℕ (m * m)) (v : ℕ) (hv : v < m)
    (key : Vector ℕ m) : Vector ℕ m :=
  let rowOff := m * v
  Nat.fold m (fun y hy k => k.set y (k[y] + w[rowOff + y]'(Nat.mul_add_lt_mul_of_lt_of_lt hv hy)))
    key

private def maPhaseGo {m : ℕ} (w : Vector ℕ (m * m))
    (used : Vector Bool m) (key : Vector ℕ m) (prev curr : ℕ) : ℕ → MAPair
  | 0 => ⟨prev, curr⟩
  | fuel + 1 =>
    let v := maPickGo used key 0 m 0
    if hv : v < m then
      maPhaseGo w (used.set v true) (maUpdate w v hv key) curr v fuel
    else
      ⟨prev, curr⟩

private def rowSum {m : ℕ} (w : Vector ℕ (m * m)) (t : ℕ) (ht : t < m) : ℕ :=
  let rowOff := m * t
  Fin.foldl m (fun acc j => acc + w[rowOff + j.val]'(Nat.mul_add_lt_mul_of_lt_of_lt ht j.isLt)) 0

private def contractMat {m : ℕ} (hm : 0 < m) (w : Vector ℕ ((m + 1) * (m + 1))) (s t : ℕ)
    (hs : s < m + 1) (ht : t < m + 1) : Vector ℕ (m * m) :=
  let m1 := m + 1
  let sOff := m1 * s
  let tOff := m1 * t
  (Vector.finRange (m * m)).map fun idx =>
    let i := idx.val / m
    let j := idx.val % m
    have hi : i < m := Nat.div_lt_of_lt_mul idx.isLt
    have hj : j < m := Nat.mod_lt _ hm
    let ei := if i = t then m else i
    let ej := if j = t then m else j
    have hei : ei < m1 := by grind
    have hej : ej < m1 := by grind
    if ei = ej then 0
    else if ei = s then
      w[sOff + ej]'(Nat.mul_add_lt_mul_of_lt_of_lt hs hej) +
        w[tOff + ej]'(Nat.mul_add_lt_mul_of_lt_of_lt ht hej)
    else if ej = s then
      w[m1 * ei + s]'(Nat.mul_add_lt_mul_of_lt_of_lt hei hs) +
        w[m1 * ei + t]'(Nat.mul_add_lt_mul_of_lt_of_lt hei ht)
    else
      w[m1 * ei + ej]'(Nat.mul_add_lt_mul_of_lt_of_lt hei hej)

private def runLoop {n : ℕ} : (k : ℕ) → Vector ℕ ((k + 2) * (k + 2)) → Vector ℕ n →
    Option (BestCut n) → BestCut n
  | 0, w, part, best =>
    updateBest best ⟨part, 1, rowSum w 1 (by omega)⟩
  | k + 1, w, part, best =>
    let st := maPhaseGo w (Vector.replicate (k + 3) false) (Vector.replicate (k + 3) 0) 0 0 (k + 3)
    if hst : st.s < k + 3 ∧ st.t < k + 3 then
      let best' := some (updateBest best ⟨part, st.t, rowSum w st.t hst.2⟩)
      let w' := contractMat (by omega) w st.s st.t hst.1 hst.2
      let part' := part.map fun px =>
        let px' := if px == st.t then st.s else px
        if px' == k + 2 then st.t else px'
      runLoop k w' part' best'
    else
      updateBest best ⟨part, 0, 0⟩

/-- Compiled flat-array implementation of `stoerWagner` performing `O(n³)` integer additions and
array operations (separate from arbitrary-precision `Nat` bit-length growth). -/
def stoerWagnerImpl : {n : ℕ} → (Fin n → Fin n → ℕ) → CutResult n
  | 0, _ => ⟨∅, 0⟩
  | 1, _ => ⟨∅, 0⟩
  | n + 2, W =>
    (runLoop n (initMat (by omega) W) (Vector.range (n + 2)) none).toCutResult

private theorem maPickGo_eq {m : ℕ} (used : Vector Bool m) (key : Vector ℕ m) (keyFn : Fin m → ℕ)
    (hkey : ∀ (y : ℕ) (hy : y < m), key[y] = keyFn ⟨y, hy⟩)
    (i bestIdx bestKey : ℕ) (hb : bestIdx = m ∨ ∃ h : bestIdx < m, bestKey = key[bestIdx]) :
    Fin.ofNat? m (maPickGo used key i bestIdx bestKey) =
      (((List.finRange m).drop i).filter fun x => !used[x.val]).foldl
        (List.argAux fun b c => keyFn c < keyFn b) (Fin.ofNat? m bestIdx) := by
  unfold maPickGo
  by_cases hi : i < m
  · rw [dite_eq_left hi, List.drop_eq_getElem_cons (by simp [hi]), List.getElem_finRange,
      Fin.cast_mk]
    by_cases hu : used[i] = true
    · simpa [hu] using maPickGo_eq used key keyFn hkey (i + 1) bestIdx bestKey hb
    · rw [ite_eq_right hu, List.filter_cons_of_pos (by simp [hu]), List.foldl_cons]
      rcases hb with rfl | ⟨hbm, rfl⟩
      · simpa [List.argAux, hi] using
          maPickGo_eq used key keyFn hkey (i + 1) i key[i] (Or.inr ⟨hi, rfl⟩)
      · by_cases hlt : keyFn ⟨bestIdx, hbm⟩ < keyFn ⟨i, hi⟩
        · simpa [List.argAux, hi, hbm, Nat.ne_of_lt hbm, hkey, hlt] using
            maPickGo_eq used key keyFn hkey (i + 1) i key[i] (Or.inr ⟨hi, rfl⟩)
        · simpa [List.argAux, hi, hbm, Nat.ne_of_lt hbm, hkey, hlt] using
            maPickGo_eq used key keyFn hkey (i + 1) bestIdx key[bestIdx] (Or.inr ⟨hbm, rfl⟩)
  · simp [hi, List.drop_eq_nil_of_le (List.length_finRange.le.trans (Nat.le_of_not_lt hi))]
termination_by m - i

private theorem getElem_maUpdate_aux {m : ℕ} (w : Vector ℕ (m * m)) (v : ℕ) (hv : v < m)
    (key : Vector ℕ m) :
    ∀ (d : ℕ) (hd : d ≤ m) (z : ℕ) (hz : z < m),
      (Nat.fold d (fun y hy k =>
        k.set y (k[y]'(by omega) +
          w[m * v + y]'(Nat.mul_add_lt_mul_of_lt_of_lt hv (by omega)))) key)[z] =
        if z < d then key[z] + w[m * v + z]'(Nat.mul_add_lt_mul_of_lt_of_lt hv hz) else key[z]
  | 0, _, _, _ => by simp
  | d + 1, hd, z, hz => by
    rw [Nat.fold_succ, Vector.getElem_set]
    have ih := getElem_maUpdate_aux w v hv key d (by omega)
    split_ifs <;> simp_all <;> omega

private theorem maPhaseGo_eq {m : ℕ} {w : Vector ℕ (m * m)} {W : Fin m → Fin m → ℕ}
    (hw : ∀ (i j : ℕ) (hi : i < m) (hj : j < m),
      w[m * i + j]'(Nat.mul_add_lt_mul_of_lt_of_lt hi hj) = W ⟨i, hi⟩ ⟨j, hj⟩) :
    ∀ (fuel : ℕ) (used : Vector Bool m) (key : Vector ℕ m) (keyFn : Fin m → ℕ)
      (prev curr : ℕ), (∀ (y : ℕ) (hy : y < m), key[y] = keyFn ⟨y, hy⟩) →
      maPhaseGo w used key prev curr fuel =
        let p := lastTwo 0 (prev :: curr ::
          (maSearch W fuel keyFn ((List.finRange m).filter fun x => !used[x.val])).map Fin.val)
        ⟨p.1, p.2⟩
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, used, key, keyFn, prev, curr, hkey => by
    dsimp only [maPhaseGo]
    set v := maPickGo used key 0 m 0
    have harg : Fin.ofNat? m v = ((List.finRange m).filter fun x => !used[x.val]).argmax keyFn := by
      simpa [List.argmax] using maPickGo_eq used key keyFn hkey 0 m 0 (Or.inl rfl)
    rw [maSearch, ← harg, Fin.ofNat?]
    split_ifs with hv
    · have herase : ((List.finRange m).filter fun x => !used[x.val]).erase ⟨v, hv⟩ =
          (List.finRange m).filter fun x => !(used.set v true)[x.val] := by
        rw [((List.nodup_finRange m).filter _).erase_eq_filter, List.filter_filter]
        exact List.filter_congr fun x _ => by grind [Fin.ext_iff]
      have hcons (l : List ℕ) : lastTwo 0 (prev :: curr :: v :: l) = lastTwo 0 (curr :: v :: l) :=
        by rcases h : l.reverse with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp [lastTwo, h]
      simpa only [List.map_cons, herase, hcons] using
        maPhaseGo_eq hw fuel (used.set v true) (maUpdate w v hv key)
          (fun y => keyFn y + W ⟨v, hv⟩ y) curr v fun y hy => by
            simpa [maUpdate, hy, hkey y hy, hw v y hv hy] using
              getElem_maUpdate_aux w v hv key m le_rfl y hy
    · rfl

private theorem rowSum_eq {m : ℕ} {w : Vector ℕ (m * m)} {W : Fin m → Fin m → ℕ}
    (hw : ∀ (i j : ℕ) (hi : i < m) (hj : j < m),
      w[m * i + j]'(Nat.mul_add_lt_mul_of_lt_of_lt hi hj) = W ⟨i, hi⟩ ⟨j, hj⟩)
    (t : ℕ) (ht : t < m) : rowSum w t ht = rowDeg W ⟨t, ht⟩ := by
  rw [rowSum, Fin.foldl_eq_finRange_foldl]
  simpa [rowDeg, Finset.sum_eq_multiset_sum, Fin.univ_def, List.foldl_map, List.sum_eq_foldl] using
    congrArg (List.foldl (· + ·) 0) (List.map_congr_left fun j _ => hw t j.val ht j.isLt)

private theorem toCutResult_updateBest {n : ℕ} :
    ∀ (best : Option (BestCut n)) (cand : BestCut n),
      (updateBest best cand).toCutResult =
        match best with
        | none => cand.toCutResult
        | some b => if cand.weight ≤ b.weight then cand.toCutResult else b.toCutResult
  | none, _ => rfl
  | some _, _ => apply_ite BestCut.toCutResult _ _ _

private theorem runLoop_eq {n : ℕ} :
    ∀ (k : ℕ) (w : Vector ℕ ((k + 2) * (k + 2))) (arrPart : Vector ℕ n)
      (best : Option (BestCut n))
      (W : Fin (k + 2) → Fin (k + 2) → ℕ) (part : Fin n → Fin (k + 2)),
      (∀ (i j : ℕ) (hi : i < k + 2) (hj : j < k + 2),
        w[(k + 2) * i + j]'(Nat.mul_add_lt_mul_of_lt_of_lt hi hj) = W ⟨i, hi⟩ ⟨j, hj⟩) →
      (∀ v : Fin n, arrPart[v.val] = (part v).val) →
      (runLoop k w arrPart best).toCutResult =
        match best with
        | none => run k W part
        | some b => if (run k W part).weight ≤ b.weight then run k W part else b.toCutResult
  | 0, w, arrPart, best, W, part, hw, hpart => by
    rw [runLoop, toCutResult_updateBest, rowSum_eq hw 1 (by omega)]
    cases best <;> simp [run_zero, BestCut.toCutResult, pullbackCut, hpart, Fin.ext_iff]
  | k + 1, w, arrPart, best, W, part, hw, hpart => by
    obtain ⟨p, hp⟩ := exists_eq_append_lastTwo 0 (l := maOrder W)
      (by simp [(perm_maOrder W).length_eq])
    set s := (lastTwo 0 (maOrder W)).1
    set t := (lastTwo 0 (maOrder W)).2
    have hst_ne : s ≠ t := List.ne_of_not_mem_cons
      (List.nodup_cons.mp (List.nodup_append.mp (hp ▸ (isMAOrdering_maOrder W).nodup)).2.1).1
    have hp' : maSearch W (k + 3) (fun _ => 0) (List.finRange (k + 1 + 2)) = p ++ [s, t] := hp
    have hst_eq : maPhaseGo w (Vector.replicate (k + 3) false) (Vector.replicate (k + 3) 0) 0 0
        (k + 3) = ⟨s.val, t.val⟩ := by
      simpa [hp', lastTwo] using maPhaseGo_eq hw (k + 3) (Vector.replicate (k + 3) false)
        (Vector.replicate (k + 3) 0) (fun _ => 0) 0 0 (fun _ _ => by simp)
    have hih := runLoop_eq k (contractMat (by omega) w s.val t.val s.isLt t.isLt)
      (arrPart.map fun px => let px' := if px == t.val then s.val else px
        if px' == k + 2 then t.val else px')
      (some (updateBest best ⟨arrPart, t.val, rowDeg W t⟩))
      (contractMatrix W s t) (contractPart part s t hst_ne)
      (fun i j hi hj => by
        simp only [contractMat, Vector.getElem_map, Vector.getElem_finRange,
          Nat.mul_add_div (by omega : 0 < k + 2), Nat.mul_add_mod, Nat.div_eq_of_lt hj,
          Nat.mod_eq_of_lt hj, Nat.add_zero, contractMatrix, mergePair, embedCompact]
        split_ifs <;> grind [Fin.ext_iff, Fin.val_castSucc])
      (fun v => by
        simp only [Vector.getElem_map, hpart, contractPart, compactIdx]
        split_ifs <;> grind [Fin.ext_iff])
    have hphase : (BestCut.mk arrPart t.val (rowDeg W t)).toCutResult =
        ⟨pullbackCut part {t}, rowDeg W t⟩ := by
      simp [BestCut.toCutResult, pullbackCut, hpart, Fin.ext_iff]
    simp only [runLoop, hst_eq, s.isLt, t.isLt, and_self, ↓reduceDIte, rowSum_eq hw t.val t.isLt,
      hih, toCutResult_updateBest, hphase]
    cases best with
    | none => exact (run_succ W part hp hst_ne).symm
    | some b =>
      simp only [updateBest, run_succ W part hp hst_ne]
      split_ifs <;> grind

/-- Unconditional `@[csimp]` equality replacing `stoerWagner` with the flat-array implementation
`stoerWagnerImpl` in compiled code. -/
@[csimp]
theorem stoerWagner_eq_stoerWagnerImpl : @stoerWagner = @stoerWagnerImpl := by
  funext n W
  rcases n with _ | _ | n <;> try rfl
  exact (runLoop_eq n (initMat (by omega) W) (Vector.range (n + 2)) none W id
    (fun i j hi hj => by simp [initMat, Nat.mul_add_div (by omega : 0 < n + 2),
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]) fun _ => by simp).symm

end Cslib.Algorithms.Lean.StoerWagner
