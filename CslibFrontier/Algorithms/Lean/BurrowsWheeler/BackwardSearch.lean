/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import Cslib.Algorithms.Lean.Query.Bounds
public import Mathlib.Order.WithBot
import CslibFrontier.Foundations.Data.List.Lex

/-!
# FM-Index Backward Search and Suffix-Array Correspondence

The FM-index ([FerraginaManzini2000], [FerraginaManzini2005],
[FerraginaGonzalezNavarroVenturini2008]) answers pattern-counting queries on a text `w` directly
from the last column `L` of the Burrows-Wheeler matrix of the sentinel-terminated text `w$`,
without consulting `w` at query time. Appending a unique least sentinel `⊥ : WithBot α` ensures
that cyclic rotations of `terminate w` are ordered identically to its suffixes, so the rows of
`bwtMatrix (terminate w)` are indexed by the suffix array `sa` of `terminate w`, and no pattern
over the original alphabet `α` can match across the end-of-text wraparound boundary.

Given the cumulative strictly-smaller counts `C(c) = |{i | L[i] < c}|` and prefix occurrence
counts `Occ(c, i) = |{j < i | L[j] = c}|`, each backward-search step maps a zero-based half-open
rank interval `[lo, hi)` for `p` to `[C(c) + Occ(c, lo), C(c) + Occ(c, hi))` for `c :: p`.
Processing `p` from right to left from `[0, |w| + 1)` yields the exact rank interval of suffixes
starting with `p`, agreeing with `Cslib.Algorithms.Lean.SuffixArray.search` on `terminate w` and
giving the exact occurrence count `hi - lo`.

To keep query-time oracle calls separate from offline preprocessing (`bwtLast (terminate w)`, `C`,
and any compressed rank structure implementing `Occ`), `Cslib.Query.backwardSearchQuery` models
backward search in `FreeM (SumQuery (OccQuery β) (CQuery β))` and proves exact query counts of
`2 * |p|` `Occ` queries and `|p|` `C` queries.

## Source Conventions

* **Sentinel termination:** `terminate w = w.map (↑·) ++ [⊥]` over `WithBot α` preserves both
  `Cslib.Algorithms.Lean.BurrowsWheeler` (sentinel-free) and
  `Cslib.Algorithms.Lean.SuffixArray` (sentinel-free, nonempty suffixes `0 .. |w| - 1`) untouched.
* **Intervals:** zero-based half-open `[lo, hi)`, matching `SuffixArray.search`, in place of the
  1-based closed `[sp, ep]` of [FerraginaGonzalezNavarroVenturini2008], Section 3.1, Figure 1
  (p. 1.12:10 in ACM JEA Vol. 13, Art. 1.12; the authors' / Navarro manuscript copy uses
  unprefixed pagination, with Figure 1 on p. 9) and Section 3.2 (p. 1.12:11). Because
  `terminate w` appends a unique least sentinel `⊥`, `fmBackwardSearch` agrees with
  `SuffixArray.search` on both endpoints unconditionally for all patterns (including absent and
  overlong patterns).
* **No early exit and `C`-lookup sharing:** Figure 1 (`Algorithm FM-count`) of
  [FerraginaGonzalezNavarroVenturini2008] stops early as soon as `sp > ep`. Section 3.2 states
  the `<= 2 * |p|` `Occ` (rank) call bound; Figure 1 literally writes two `C[c]` references per
  iteration, so inferring at most `|p|` `C`-table reads assumes one shared read of `C[c]` per
  executed iteration. By contrast, `backwardSearchWith` is a pure no-early-exit fold over all
  `|p|` characters (whose pure step `backwardStepWith` writes `C c` in both endpoints) so that
  absent and overlong patterns still return the exact `(lo, lo)` insertion point matching
  `SuffixArray.search`. The explicit `FreeM` query program `backwardSearchQuery` (linked to
  `backwardSearchWith` via `eval_backwardSearchQuery`) likewise runs all `|p|` steps without early
  exit, binding one `C(c)` result per step (`backwardStepQuery`) and reusing it for both endpoints,
  thereby issuing exactly `2 * |p|` `Occ` queries and `|p|` `C` queries across all `|p|` steps.
* **Empty pattern:** `p = []` returns `(0, |w| + 1)` on `terminate w`, matching all `|w| + 1`
  suffix positions `0 .. |w|` (including the terminal sentinel suffix at position `|w|`). For
  nonempty patterns `p ≠ []`, rank `0` never matches and the remaining ranks shift by `1` to match
  `SuffixArray.search w sa p` on the unterminated text `w`.
* **Rank oracle abstraction:** `backwardStepWith` and `backwardSearchWith` are parameterized by
  arbitrary `(C, Occ)` functions so direct prefix counting (`occ`) and compressed rank structures
  (such as wavelet trees) share the same interval-update specification.
* **Proof structure:** `backwardStepWith_spec` (the one-character prefix-membership invariant for
  arbitrary words `t` under `lo < hi → |p| < |t|`) and the internal two-sided window induction
  `fmBackwardSearch_window_spec` (which tracks `<` and `≤` cutpoints on `terminate w` to pin down
  empty `(lo, lo)` insertion points for `fmBackwardSearch_eq_search`) are proved independently.

## Main definitions

* `Cslib.Algorithms.Lean.BurrowsWheeler.terminate`: append the fresh least sentinel `⊥ : WithBot α`.
* `Cslib.Algorithms.Lean.BurrowsWheeler.countLt`: cumulative count `C(c)` of symbols in `L`
  strictly smaller than `c`.
* `Cslib.Algorithms.Lean.BurrowsWheeler.occ`: prefix occurrence count `Occ(c, i)` in `L.take i`
  for arbitrary symbols `c` and boundaries `i`.
* `Cslib.Algorithms.Lean.BurrowsWheeler.backwardStepWith`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.backwardSearchWith`: oracle-parameterized backward search.
* `Cslib.Algorithms.Lean.BurrowsWheeler.backwardSearch`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.fmBackwardSearch`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.fmCount`: direct backward search and exact occurrence count.
* `Cslib.Query.OccQuery`, `Cslib.Query.CQuery`, `Cslib.Query.backwardStepQuery`,
  `Cslib.Query.backwardSearchQuery`: `FreeM` query-model formulation separating `Occ` and `C`
  oracle calls from offline index preprocessing.

## Main results

* `Cslib.Algorithms.Lean.BurrowsWheeler.isSuffixArray_terminate`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.suffixArray_terminate`: prepending `|w|` extends the suffix
  array of `w` to that of `terminate w`.
* `Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_terminate_eq_map_rotate`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.getElem_bwtLast_terminate`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.getElem_sa_lfMap_terminate`: the BWT matrix, last column,
  and LF-mapping of `terminate w` correspond directly to its suffix array.
* `Cslib.Algorithms.Lean.BurrowsWheeler.backwardStepWith_spec`: one-character interval update for
  arbitrary `(C, Occ)` prefix counters.
* `Cslib.Algorithms.Lean.BurrowsWheeler.backwardSearchWith_terminate_spec`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.fmBackwardSearch_spec_suffixArray`: full backward-search
  specification on sentinel-terminated words.
* `Cslib.Algorithms.Lean.BurrowsWheeler.fmBackwardSearch_eq_search`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.fmBackwardSearch_mem_succ_iff_search`: unconditional
  endpoint agreement with `SuffixArray.search` on `terminate w` and shift-by-1 correspondence on
  unterminated `w`.
* `Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_length_occurrences_terminate`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_countP_terminate`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_length_occurrences_of_ne_nil`,
  `Cslib.Algorithms.Lean.BurrowsWheeler.fmCount_eq_countP_of_ne_nil`: exact occurrence counts from
  backward-search interval length.
* `Cslib.Query.eval_backwardSearchQuery`, `Cslib.Query.countInl_backwardSearchQuery`,
  `Cslib.Query.countInr_backwardSearchQuery`, `Cslib.Query.countQueries_backwardSearchQuery`,
  `Cslib.Query.backwardSearchQuery_upperBound`: query-model faithfulness and exact `2 * |p|` `Occ`
  and `|p|` `C` query bounds.

## References

* [FerraginaManzini2000]
* [FerraginaManzini2005]
* [FerraginaGonzalezNavarroVenturini2008]
* [BurrowsWheeler1994]
* [ManberMyers1993]
-/

public section

namespace Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Sentinel termination and suffix-array bridge -/

section Terminate

variable {α : Type*}

/-- Append a fresh least sentinel `⊥ : WithBot α` to `w`. -/
@[expose] def terminate (w : List α) : List (WithBot α) :=
  w.map ((↑) : α → WithBot α) ++ [⊥]

@[simp, scoped grind =]
theorem length_terminate (w : List α) : (terminate w).length = w.length + 1 := by
  simp [terminate]

@[simp]
theorem terminate_ne_nil (w : List α) : terminate w ≠ [] := by
  simp [terminate]

scoped grind_pattern terminate_ne_nil => terminate w

@[simp, scoped grind =]
theorem getElem_terminate_of_lt {w : List α} {i : ℕ} (hi : i < w.length) :
    (terminate w)[i]'(by rw [length_terminate]; omega) = (w[i] : WithBot α) := by
  simp [terminate, List.getElem_append_left, hi]

@[simp, scoped grind =]
theorem getElem_terminate_length (w : List α) :
    (terminate w)[w.length]'(by simp) = ⊥ := by
  simp [terminate]

/-- Dropping `i ≤ w.length` symbols from `terminate w` commutes with `terminate`. -/
@[scoped grind =]
theorem drop_terminate {w : List α} {i : ℕ} (hi : i ≤ w.length) :
    (terminate w).drop i = terminate (w.drop i) := by
  unfold terminate
  rw [List.drop_append_of_le_length (by simpa using hi), List.map_drop]

/-- The sentinel `⊥` occurs in `terminate w` exclusively at its final index `w.length`. -/
@[scoped grind =]
theorem getElem_terminate_eq_bot_iff {w : List α} {i : ℕ} (hi : i < (terminate w).length) :
    (terminate w)[i] = ⊥ ↔ i = w.length := by
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (length_terminate w ▸ hi)) with hlt | rfl
  · simp [getElem_terminate_of_lt hlt, hlt.ne]
  · simp

private theorem not_prefix_drop_terminate_of_ne {w : List α} {i j : ℕ}
    (hi : i ≤ w.length) (hj : j ≤ w.length) (hij : i ≠ j) :
    ¬ (terminate w).drop i <+: (terminate w).drop j := by
  rw [drop_terminate hi, drop_terminate hj]
  rintro ⟨t, ht⟩
  have hlt : (w.drop i).length < (terminate (w.drop j)).length := by
    have hlen := congrArg List.length ht
    simp only [List.length_append, length_terminate] at hlen
    rw [length_terminate]
    omega
  have hbot : (terminate (w.drop j))[(w.drop i).length]'hlt = ⊥ := by
    have hidx : (w.drop i).length < (terminate (w.drop i)).length := by simp
    calc (terminate (w.drop j))[(w.drop i).length]'hlt
        = (terminate (w.drop i) ++ t)[(w.drop i).length]'(ht ▸ hlt) := by simp [ht]
      _ = (terminate (w.drop i))[(w.drop i).length]'hidx := List.getElem_append_left hidx
      _ = ⊥ := getElem_terminate_length (w.drop i)
  have heq := (getElem_terminate_eq_bot_iff hlt).mp hbot
  simp only [List.length_drop] at heq
  omega

/-- A sentinel-free pattern prefixes `terminate u ++ tail` iff it prefixes `u`; in particular, the
sentinel blocks any match that would wrap around into `tail`. -/
theorem map_coe_prefix_terminate_append_iff {p u : List α} {tail : List (WithBot α)} :
    p.map ((↑) : α → WithBot α) <+: terminate u ++ tail ↔ p <+: u := by
  induction p generalizing u with
  | nil => simp
  | cons a p ih =>
    cases u with
    | nil => simp [terminate]
    | cons b u =>
      simp only [List.map_cons, terminate, List.cons_append, List.cons_prefix_cons,
        WithBot.coe_inj]
      exact and_congr_right fun _ => ih

/-- A sentinel-free pattern prefixes suffix `i` of `terminate w` iff it prefixes `w.drop i`. -/
theorem map_coe_prefix_drop_terminate_iff {w p : List α} {i : ℕ} :
    p.map ((↑) : α → WithBot α) <+: (terminate w).drop i ↔ p <+: w.drop i := by
  rcases le_or_gt i w.length with hi | hi
  · rw [drop_terminate hi]
    simpa using map_coe_prefix_terminate_append_iff (p := p) (u := w.drop i) (tail := [])
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le hi.le]
    simp

/-- A sentinel-free pattern prefixes rotation `i` of `terminate w` iff it prefixes `w.drop i`. -/
theorem map_coe_prefix_rotate_terminate_iff {w p : List α} {i : ℕ} (hi : i ≤ w.length) :
    p.map ((↑) : α → WithBot α) <+: (terminate w).rotate i ↔ p <+: w.drop i := by
  rw [List.rotate_eq_drop_append_take (by simp; omega), drop_terminate hi,
    map_coe_prefix_terminate_append_iff]

/-- Distinct valid rotations of a sentinel-terminated word are distinct. -/
theorem rotate_terminate_injective {w : List α} {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length)
    (h : (terminate w).rotate i = (terminate w).rotate j) : i = j := by
  have hlt : w.length - i < (terminate w).length := by simp; omega
  have hbot1 : ((terminate w).rotate i)[w.length - i]'(by simpa using hlt) = ⊥ := by
    have hmod : (w.length - i + i) % (w.length + 1) = w.length := by
      rw [Nat.sub_add_cancel hi, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    simp [List.getElem_rotate, hmod]
  have hbot2 : ((terminate w).rotate j)[w.length - i]'(by simpa using hlt) = ⊥ := by
    simpa [h] using hbot1
  rw [List.getElem_rotate] at hbot2
  have heq := (getElem_terminate_eq_bot_iff
    (Nat.mod_lt _ (by simp))).mp hbot2
  rw [length_terminate] at heq
  rcases le_or_gt j i with hji | hij
  · rw [Nat.mod_eq_of_lt (by omega)] at heq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    omega

end Terminate

section OrderBridge

variable {α : Type*} [LinearOrder α]

private theorem append_lt_append_iff_of_not_prefix {β : Type*} [LinearOrder β]
    {u v u' v' : List β} (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    u ++ u' < v ++ v' ↔ u < v := by
  let k := min u.length v.length
  have hlen : (u.take k).length = (v.take k).length := by simp [k]
  have hne : u.take k ≠ v.take k := fun h => by
    rcases le_total u.length v.length with hle | hle
    · have hv := List.take_prefix k v
      rw [← h, List.take_of_length_le (Nat.le_min.mpr ⟨le_rfl, hle⟩)] at hv
      exact huv hv
    · have hu := List.take_prefix k u
      rw [h, List.take_of_length_le (Nat.le_min.mpr ⟨hle, le_rfl⟩)] at hu
      exact hvu hu
  have aux {x y x' y' : List β} (h : x.take k < y.take k)
      (hl : (x.take k).length = (y.take k).length) : x ++ x' < y ++ y' := by
    simpa [← List.append_assoc] using
      Cslib.ForMathlib.List.append_lt_append_of_lt_of_length_eq h hl
        (x.drop k ++ x') (y.drop k ++ y')
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact iff_of_true (aux hlt hlen) (by simpa using aux hlt hlen (x' := []) (y' := []))
  · exact iff_of_false (not_lt_of_gt (aux hgt hlen.symm))
      (not_lt_of_gt (by simpa using aux hgt hlen.symm (x' := []) (y' := [])))

/-- Appending the least sentinel preserves lexicographic order on words. -/
theorem terminate_lt_terminate_iff {u v : List α} :
    terminate u < terminate v ↔ u < v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b v =>
      exact iff_of_true (List.Lex.rel (WithBot.bot_lt_coe b)) List.Lex.nil
  | cons a u ih =>
    cases v with
    | nil =>
      exact iff_of_false (not_lt_of_gt (List.Lex.rel (WithBot.bot_lt_coe a)))
        (not_lt_of_gt List.Lex.nil)
    | cons b v =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact iff_of_true (List.Lex.rel (WithBot.coe_lt_coe.mpr hab)) (List.Lex.rel hab)
      · simp only [terminate, List.map_cons, List.cons_append]
        exact ⟨fun h => List.lex_cons_iff.mpr (ih.mp (List.lex_cons_iff.mp h)),
          fun h => List.lex_cons_iff.mpr (ih.mpr (List.lex_cons_iff.mp h))⟩
      · exact iff_of_false (not_lt_of_gt (List.Lex.rel (WithBot.coe_lt_coe.mpr hba)))
          (not_lt_of_gt (List.Lex.rel hba))

/-- On a sentinel-terminated word, rotations are ordered identically to suffixes. -/
theorem rotate_terminate_lt_iff {w : List α} {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    (terminate w).rotate i < (terminate w).rotate j ↔
      (terminate w).drop i < (terminate w).drop j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [List.rotate_eq_drop_append_take (by simp; omega),
      List.rotate_eq_drop_append_take (by simp; omega)]
    exact append_lt_append_iff_of_not_prefix
      (not_prefix_drop_terminate_of_ne hi hj hij)
      (not_prefix_drop_terminate_of_ne hj hi hij.symm)

/-- Prepending `w.length` turns a suffix array of `w` into the suffix array of `terminate w`. -/
theorem isSuffixArray_terminate {w : List α} {sa : List ℕ} (hsa : SuffixArray.IsSuffixArray w sa) :
    SuffixArray.IsSuffixArray (terminate w) (w.length :: sa) := by
  refine ⟨?_, ?_⟩
  · rw [length_terminate, List.range_succ]
    exact (hsa.perm.cons w.length).trans
      (List.perm_append_singleton w.length (List.range w.length)).symm
  · rw [List.pairwise_cons]
    refine ⟨fun j hj => ?_, ?_⟩
    · have hjlt : j < w.length := hsa.mem_iff.mp hj
      rw [drop_terminate le_rfl, drop_terminate hjlt.le, terminate_lt_terminate_iff,
        List.drop_length, List.drop_eq_getElem_cons hjlt]
      exact List.Lex.nil
    · refine hsa.sorted.imp_of_mem fun {i j} hi hj hij => ?_
      rw [drop_terminate (hsa.mem_iff.mp hi).le, drop_terminate (hsa.mem_iff.mp hj).le,
        terminate_lt_terminate_iff]
      exact hij

/-- The suffix array of `terminate w` is `w.length :: suffixArray w`. -/
theorem suffixArray_terminate (w : List α) :
    SuffixArray.suffixArray (terminate w) = w.length :: SuffixArray.suffixArray w :=
  (SuffixArray.isSuffixArray_suffixArray (terminate w)).unique
    (isSuffixArray_terminate (SuffixArray.isSuffixArray_suffixArray w))

private theorem cyclicPermutations_eq_map_rotate {β : Type*} {t : List β} (ht : t ≠ []) :
    t.cyclicPermutations = (List.range t.length).map fun i => t.rotate i := by
  refine List.ext_getElem
    (by simp [List.length_cyclicPermutations_of_ne_nil t ht]) fun i h1 h2 => ?_
  simp only [List.getElem_cyclicPermutations, List.getElem_map, List.getElem_range]

/-- The Burrows-Wheeler matrix of `terminate w` is the list of rotations ordered by its suffix
array. -/
theorem bwtMatrix_terminate_eq_map_rotate {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray (terminate w) sa) :
    bwtMatrix (terminate w) = sa.map fun i => (terminate w).rotate i := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_bwtMatrix (terminate w))
  · refine List.pairwise_map.mpr (hsa.sorted.imp_of_mem fun {i j} hi hj hij => ?_)
    have hi' : i ≤ w.length := by
      have h := hsa.mem_iff.mp hi
      rw [length_terminate] at h
      omega
    have hj' : j ≤ w.length := by
      have h := hsa.mem_iff.mp hj
      rw [length_terminate] at h
      omega
    exact ((rotate_terminate_lt_iff hi' hj').mpr hij).le
  · refine (bwtMatrix_perm (terminate w)).trans ?_
    rw [cyclicPermutations_eq_map_rotate (terminate_ne_nil w)]
    exact hsa.perm.symm.map _

/-- Row `r` of `bwtMatrix (terminate w)` is the rotation starting at `sa[r]`. -/
theorem getElem_bwtMatrix_terminate {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray (terminate w) sa) {r : ℕ} (hr : r < sa.length) :
    (bwtMatrix (terminate w))[r]'(by
        rw [length_bwtMatrix (terminate_ne_nil w), ← hsa.length_eq]; exact hr) =
      (terminate w).rotate sa[r] := by
  simp [bwtMatrix_terminate_eq_map_rotate hsa]

/-- Entry `r` of `bwtLast (terminate w)` is the symbol immediately preceding suffix `sa[r]`
cyclically in `terminate w`. -/
theorem getElem_bwtLast_terminate {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray (terminate w) sa) {r : ℕ} (hr : r < sa.length) :
    (bwtLast (terminate w))[r]'(by rw [length_bwtLast, ← hsa.length_eq]; exact hr) =
      (terminate w)[(sa[r] + w.length) % (w.length + 1)]'(by
        rw [length_terminate]; exact Nat.mod_lt _ (Nat.succ_pos _)) := by
  have hrM : r < (bwtMatrix (terminate w)).length := by
    rw [length_bwtMatrix (terminate_ne_nil w), ← hsa.length_eq]
    exact hr
  have hL := getElem?_bwtLast (terminate w) r
  have hlastIdx : (terminate w).length - 1 = w.length := by simp
  have hmod : (w.length + sa[r]) % (terminate w).length = (sa[r] + w.length) % (w.length + 1) := by
    rw [length_terminate, Nat.add_comm]
  rw [List.getElem?_eq_getElem (length_bwtLast (terminate w) ▸ hsa.length_eq ▸ hr),
    List.getElem?_eq_getElem hrM, Option.bind_some, getElem_bwtMatrix_terminate hsa hr,
    List.getLast?_eq_getElem?, List.length_rotate, hlastIdx, List.getElem?_rotate (by simp),
    hmod, List.getElem?_eq_getElem (by simp [Nat.mod_lt])] at hL
  exact Option.some.inj hL

/-- On a sentinel-terminated word, the LF-mapping steps suffix-array positions backward by one
position modulo `w.length + 1`. -/
theorem getElem_sa_lfMap_terminate {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray (terminate w) sa) {r : ℕ} (hr : r < sa.length) :
    sa[lfMap (bwtLast (terminate w)) r]'(by
        rw [hsa.length_eq, ← length_bwtMatrix (terminate_ne_nil w)]
        exact lfMap_bwtLast_lt _ (by
          rw [length_bwtMatrix (terminate_ne_nil w), ← hsa.length_eq]; exact hr)) =
      (sa[r] + w.length) % (w.length + 1) := by
  have hrM : r < (bwtMatrix (terminate w)).length := by
    rw [length_bwtMatrix (terminate_ne_nil w), ← hsa.length_eq]
    exact hr
  have hlf : lfMap (bwtLast (terminate w)) r < sa.length := by
    rw [hsa.length_eq, ← length_bwtMatrix (terminate_ne_nil w)]
    exact lfMap_bwtLast_lt _ hrM
  have hrot := rotate_one_getElem_bwtMatrix_lfMap (terminate w) hrM
  rw [getElem_bwtMatrix_terminate hsa hlf, getElem_bwtMatrix_terminate hsa hr] at hrot
  have hsar : sa[r] < w.length + 1 := length_terminate w ▸ hsa.getElem_lt hr
  have hstep : (((terminate w).rotate ((sa[r] + w.length) % (w.length + 1))).rotate 1) =
      (terminate w).rotate sa[r] := by
    rw [List.rotate_rotate, ← List.rotate_mod (terminate w), length_terminate,
      Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt hsar]
  have hsame := List.rotate_injective 1 (hrot.trans hstep.symm)
  have hlfLe : sa[lfMap (bwtLast (terminate w)) r]'hlf ≤ w.length := by
    have h := hsa.getElem_lt hlf
    rw [length_terminate] at h
    omega
  exact rotate_terminate_injective hlfLe
    (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
    hsame

end OrderBridge

/-! ## Arbitrary-symbol prefix counters and backward search -/

section Counters

/-- Cumulative count `C(c)`: number of symbols in `L` strictly smaller than `c`. -/
@[expose] def countLt {β : Type*} [LinearOrder β] (L : List β) (c : β) : ℕ :=
  L.countP (· < c)

/-- Prefix occurrence count `Occ(c, i)`: number of occurrences of `c` in `L.take i`. Defined for
arbitrary symbols `c` and boundaries `i` (saturating at `L.count c` for `i ≥ L.length`). -/
@[expose] def occ {β : Type*} [DecidableEq β] (L : List β) (c : β) (i : ℕ) : ℕ :=
  (L.take i).count c

@[simp, scoped grind =]
theorem occ_zero {β : Type*} [DecidableEq β] (L : List β) (c : β) : occ L c 0 = 0 := by
  simp [occ]

@[simp, scoped grind =]
theorem occ_length {β : Type*} [DecidableEq β] (L : List β) (c : β) :
    occ L c L.length = L.count c := by
  simp [occ]

/-- One-step recurrence for `occ` at a valid index `i < L.length`. -/
@[scoped grind =]
theorem occ_succ {β : Type*} [DecidableEq β] (L : List β) (c : β) {i : ℕ} (hi : i < L.length) :
    occ L c (i + 1) = occ L c i + if L[i] = c then 1 else 0 := by
  unfold occ
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append,
    List.count_singleton]
  simp [beq_iff_eq]

/-- Prefix occurrence counts are monotone in the prefix boundary. -/
theorem occ_mono {β : Type*} [DecidableEq β] (L : List β) (c : β) {i j : ℕ} (hij : i ≤ j) :
    occ L c i ≤ occ L c j :=
  ((List.take_prefix_take_left (l := L) hij).sublist).count_le c

scoped grind_pattern occ_mono => occ L c i, occ L c j

/-- Every prefix occurrence count `occ L c i` is bounded above by the total count `L.count c`. -/
theorem occ_le_count {β : Type*} [DecidableEq β] (L : List β) (c : β) (i : ℕ) :
    occ L c i ≤ L.count c :=
  (List.take_sublist i L).count_le c

scoped grind_pattern occ_le_count => occ L c i

/-- The symbols strictly smaller than `c` and those equal to `c` are disjoint, so their counts sum
to at most `L.length`. -/
theorem countLt_add_count_le_length {β : Type*} [LinearOrder β] (L : List β) (c : β) :
    countLt L c + L.count c ≤ L.length := by
  induction L with
  | nil => simp [countLt]
  | cons a L ih =>
    unfold countLt at ih ⊢
    rcases lt_trichotomy a c with hlt | rfl | hgt
    · rw [List.countP_cons_of_pos (by simpa using hlt), List.count_cons_of_ne hlt.ne]
      simp only [List.length_cons]
      omega
    · rw [List.countP_cons_of_neg (by simp), List.count_cons_self]
      simp only [List.length_cons]
      omega
    · rw [List.countP_cons_of_neg (by simpa using not_lt.mpr hgt.le),
        List.count_cons_of_ne hgt.ne']
      simp only [List.length_cons]
      omega

scoped grind_pattern countLt_add_count_le_length => countLt L c

/-- If `a < c`, every symbol in `L` at most `a` is strictly smaller than `c`. -/
theorem countLt_add_count_le_countLt {β : Type*} [LinearOrder β] (L : List β) {a c : β}
    (h : a < c) : countLt L a + L.count a ≤ countLt L c := by
  induction L with
  | nil => simp [countLt]
  | cons x L ih =>
    unfold countLt at ih ⊢
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [List.countP_cons_of_pos (by simpa using hlt), List.count_cons_of_ne hlt.ne,
        List.countP_cons_of_pos (by simpa using hlt.trans h)]
      omega
    · rw [List.countP_cons_of_neg (by simp), List.count_cons_self,
        List.countP_cons_of_pos (by simpa using h)]
      omega
    · rw [List.countP_cons_of_neg (by simpa using not_lt.mpr hgt.le),
        List.count_cons_of_ne hgt.ne']
      by_cases hxc : x < c
      · rw [List.countP_cons_of_pos (by simpa using hxc)]
        omega
      · rw [List.countP_cons_of_neg (by simpa using hxc)]
        omega

/-- Every backward-search endpoint `countLt L c + occ L c i` is bounded above by `L.length`. -/
theorem countLt_add_occ_le_length {β : Type*} [LinearOrder β] (L : List β) (c : β) (i : ℕ) :
    countLt L c + occ L c i ≤ L.length :=
  (Nat.add_le_add_left (occ_le_count L c i) _).trans (countLt_add_count_le_length L c)

scoped grind_pattern countLt_add_occ_le_length => countLt L c, occ L c i

/-- At an in-range position `r` with `L[r]? = some c`, `lfMap L r` equals
`countLt L c + occ L c r`. -/
theorem lfMap_eq_countLt_add_occ {β : Type*} [LinearOrder β] {L : List β} {r : ℕ} {c : β}
    (hc : L[r]? = some c) : lfMap L r = countLt L c + occ L c r := by
  simp [lfMap, hc, countLt, occ]

/-- At a position `r < L.length` holding `c`, `r` lies in `[lo, hi)` iff `occ L c r` lies in
`[occ L c lo, occ L c hi)`. -/
theorem occ_mem_Ico_iff {β : Type*} [DecidableEq β] {L : List β} {c : β} {lo hi r : ℕ}
    (hr : r < L.length) (hLr : L[r] = c) :
    (occ L c lo ≤ occ L c r ∧ occ L c r < occ L c hi) ↔ (lo ≤ r ∧ r < hi) := by
  have hsucc : occ L c (r + 1) = occ L c r + 1 := by simp [occ_succ _ _ hr, hLr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have := occ_mono L c (show r + 1 ≤ lo by omega)
      omega
    · by_contra hge
      have := occ_mono L c (show hi ≤ r by omega)
      omega
  · rintro ⟨h1, h2⟩
    have := occ_mono L c (show r + 1 ≤ hi by omega)
    exact ⟨occ_mono L c h1, by omega⟩

/-- For a position `r < L.length` holding `a`, its LF-image `countLt L a + occ L a r` lies below
`countLt L c + occ L c k` iff `a < c`, or `a = c` and `r < k`. -/
theorem countLt_add_occ_lt_iff {β : Type*} [LinearOrder β] {L : List β} {a c : β} {r k : ℕ}
    (hr : r < L.length) (hLr : L[r] = a) :
    countLt L a + occ L a r < countLt L c + occ L c k ↔ a < c ∨ (a = c ∧ r < k) := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · have hsucc : occ L a (r + 1) = occ L a r + 1 := by simp [occ_succ _ _ hr, hLr]
    have hle := occ_le_count L a (r + 1)
    have h2 := countLt_add_count_le_countLt L hlt
    exact iff_of_true (by omega) (Or.inl hlt)
  · have hocc := occ_mem_Ico_iff (lo := 0) (hi := k) hr hLr
    simp only [occ_zero, Nat.zero_le, true_and] at hocc
    simp only [lt_self_iff_false, true_and, false_or, Nat.add_lt_add_iff_left, hocc]
  · have h1 := occ_le_count L c k
    have h2 := countLt_add_count_le_countLt L hgt
    exact iff_of_false (by omega)
      fun h => h.elim (not_lt_of_gt hgt) fun ⟨heq, _⟩ => hgt.ne' heq

end Counters

section BackwardSearch

/-- One backward-search step updating a zero-based half-open rank interval `[lo, hi)` for symbol
`c`: `i ↦ C c + Occ c i` (zero-based half-open form of [FerraginaGonzalezNavarroVenturini2008],
Section 3.1, Figure 1). -/
@[expose] def backwardStepWith {β : Type*} (C : β → ℕ) (Occ : β → ℕ → ℕ)
    (c : β) (range : ℕ × ℕ) : ℕ × ℕ :=
  (C c + Occ c range.1, C c + Occ c range.2)

/-- Backward search processing pattern `p` right to left from `[0, n)` using oracles `C` and
`Occ`. Parameterizing by `(C, Occ)` lets direct prefix counting and compressed rank structures
(such as wavelet trees) share one correctness proof. -/
@[expose] def backwardSearchWith {β : Type*} (C : β → ℕ) (Occ : β → ℕ → ℕ)
    (n : ℕ) (p : List β) : ℕ × ℕ :=
  p.foldr (backwardStepWith C Occ) (0, n)

/-- Direct backward search from a last column `L` using `countLt L` and `occ L`. -/
@[expose] def backwardSearch {β : Type*} [LinearOrder β] (L p : List β) : ℕ × ℕ :=
  backwardSearchWith (countLt L) (occ L) L.length p

/-- FM-index backward search for a sentinel-free pattern `p : List α` against the last column
`L : List (WithBot α)` of a sentinel-terminated text, without consulting the text. -/
@[expose] def fmBackwardSearch {α : Type*} [LinearOrder α]
    (L : List (WithBot α)) (p : List α) : ℕ × ℕ :=
  backwardSearch L (p.map ((↑) : α → WithBot α))

/-- Exact occurrence count from FM-index backward-search interval length. -/
@[expose] def fmCount {α : Type*} [LinearOrder α] (L : List (WithBot α)) (p : List α) : ℕ :=
  let r := fmBackwardSearch L p
  r.2 - r.1

@[simp, scoped grind =]
theorem backwardSearchWith_nil {β : Type*} (C : β → ℕ) (Occ : β → ℕ → ℕ) (n : ℕ) :
    backwardSearchWith C Occ n [] = (0, n) := rfl

@[simp, scoped grind =]
theorem backwardSearchWith_cons {β : Type*} (C : β → ℕ) (Occ : β → ℕ → ℕ) (n : ℕ)
    (c : β) (p : List β) :
    backwardSearchWith C Occ n (c :: p) =
      backwardStepWith C Occ c (backwardSearchWith C Occ n p) := rfl

@[simp, scoped grind =]
theorem backwardSearch_nil {β : Type*} [LinearOrder β] (L : List β) :
    backwardSearch L [] = (0, L.length) := rfl

@[simp, scoped grind =]
theorem fmBackwardSearch_nil {α : Type*} [LinearOrder α] (L : List (WithBot α)) :
    fmBackwardSearch L [] = (0, L.length) := rfl

@[simp, scoped grind =]
theorem fmCount_nil {α : Type*} [LinearOrder α] (L : List (WithBot α)) :
    fmCount L [] = L.length := by
  simp [fmCount]

/-- Direct backward search always returns a valid half-open rank interval `[lo, hi)` inside
`[0, L.length]`. -/
theorem backwardSearch_bounds {β : Type*} [LinearOrder β] (L p : List β) :
    (backwardSearch L p).1 ≤ (backwardSearch L p).2 ∧ (backwardSearch L p).2 ≤ L.length := by
  induction p with
  | nil => simp
  | cons c p ih =>
    simp only [backwardSearch, backwardSearchWith_cons, backwardStepWith] at ih ⊢
    exact ⟨Nat.add_le_add_left (occ_mono L c ih.1) _, countLt_add_occ_le_length L c _⟩

/-- Any `(C, Occ)` oracles agreeing with `countLt L` and `occ L` on the characters of `p` and
boundaries `≤ L.length` produce the same interval as `backwardSearch L p`. -/
theorem backwardSearchWith_eq_backwardSearch {β : Type*} [LinearOrder β] {L p : List β}
    {C : β → ℕ} {Occ : β → ℕ → ℕ}
    (hC : ∀ c ∈ p, C c = countLt L c)
    (hOcc : ∀ c ∈ p, ∀ i ≤ L.length, Occ c i = occ L c i) :
    backwardSearchWith C Occ L.length p = backwardSearch L p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have hrec := ih (fun x hx => hC x (List.mem_cons_of_mem c hx))
      (fun x hx => hOcc x (List.mem_cons_of_mem c hx))
    obtain ⟨hlo, hhi⟩ := backwardSearch_bounds L p
    simp only [backwardSearch, backwardSearchWith_cons, backwardStepWith] at hrec hlo hhi ⊢
    rw [hrec, hC c List.mem_cons_self, hOcc c List.mem_cons_self _ (hlo.trans hhi),
      hOcc c List.mem_cons_self _ hhi]

private theorem exists_lfMap_preimage {β : Type*} [LinearOrder β] {t : List β} (ht : t ≠ [])
    {r' : ℕ} (hr' : r' < (bwtMatrix t).length) :
    ∃ (r : ℕ) (hr : r < (bwtMatrix t).length) (hrL : r < (bwtLast t).length) (a : β) (u : List β),
      (bwtMatrix t)[r'] = a :: u ∧
      (bwtMatrix t)[r] = u ++ [a] ∧
      (bwtLast t)[r]'hrL = a ∧
      r' = countLt (bwtLast t) a + occ (bwtLast t) a r := by
  have hLen : (bwtLast t).length = (bwtMatrix t).length := by
    rw [length_bwtLast, length_bwtMatrix ht]
  have hmem : r' ∈ (List.range (bwtMatrix t).length).map (lfMap (bwtLast t)) :=
    (map_lfMap_range_perm t).mem_iff.mpr (List.mem_range.mpr hr')
  obtain ⟨r, hrMem, hrf⟩ := List.mem_map.mp hmem
  have hr : r < (bwtMatrix t).length := List.mem_range.mp hrMem
  have hrot : ((bwtMatrix t)[r']).rotate 1 = (bwtMatrix t)[r] := by
    simpa only [hrf] using rotate_one_getElem_bwtMatrix_lfMap t hr
  obtain ⟨a, u, hrow'⟩ := List.exists_cons_of_ne_nil (by
    rw [← List.length_pos_iff, length_of_mem_bwtMatrix (List.getElem_mem hr'), List.length_pos_iff]
    exact ht)
  have hF : (bwtFirst t)[r']? = some a := by
    rw [getElem?_bwtFirst, List.getElem?_eq_getElem hr', Option.bind_some, hrow']
    rfl
  have hLr : (bwtLast t)[r]? = some a := (getElem?_bwtFirst_lfMap t r).symm.trans (hrf ▸ hF)
  have hrL : r < (bwtLast t).length := hLen ▸ hr
  exact ⟨r, hr, hrL, a, u, hrow', by simpa [hrow'] using hrot.symm,
    Option.some.inj ((List.getElem?_eq_getElem hrL).symm.trans hLr),
    hrf.symm.trans (lfMap_eq_countLt_add_occ hLr)⟩

/-- **One-character backward-search interval update** (zero-based half-open form of
[FerraginaGonzalezNavarroVenturini2008], Section 3.1, Figure 1): for arbitrary `(C, Occ)` matching
`countLt (bwtLast t)` and `occ (bwtLast t)` at `(c, lo)` and `(c, hi)`, if `[lo, hi)` is the rank
interval of BWT rows starting with `p` (and `|p| < |t|` whenever `[lo, hi)` is nonempty), then
`backwardStepWith C Occ c (lo, hi)` is the rank interval of BWT rows starting with `c :: p`. -/
theorem backwardStepWith_spec {β : Type*} [LinearOrder β] {t : List β}
    {C : β → ℕ} {Occ : β → ℕ → ℕ} {c : β} {p : List β} {lo hi : ℕ}
    (hC : C c = countLt (bwtLast t) c)
    (hOccLo : Occ c lo = occ (bwtLast t) c lo)
    (hOccHi : Occ c hi = occ (bwtLast t) c hi)
    (hlo : lo ≤ hi)
    (hspec : ∀ (r : ℕ) (hr : r < (bwtMatrix t).length),
      p <+: (bwtMatrix t)[r] ↔ lo ≤ r ∧ r < hi)
    (hlen : lo < hi → p.length < t.length) :
    (backwardStepWith C Occ c (lo, hi)).1 ≤ (backwardStepWith C Occ c (lo, hi)).2 ∧
      (backwardStepWith C Occ c (lo, hi)).2 ≤ (bwtMatrix t).length ∧
      ∀ (r' : ℕ) (hr' : r' < (bwtMatrix t).length),
        c :: p <+: (bwtMatrix t)[r'] ↔
          (backwardStepWith C Occ c (lo, hi)).1 ≤ r' ∧
            r' < (backwardStepWith C Occ c (lo, hi)).2 := by
  simp only [backwardStepWith, hC, hOccLo, hOccHi]
  rcases eq_or_ne t [] with rfl | ht
  · have hEq : lo = hi := by
      by_contra h
      have := hlen (Nat.lt_of_le_of_ne hlo h)
      simp at this
    subst hEq
    simp [countLt, occ]
  have hLen : (bwtLast t).length = (bwtMatrix t).length := by
    rw [length_bwtLast, length_bwtMatrix ht]
  refine ⟨Nat.add_le_add_left (occ_mono _ _ hlo) _,
    hLen ▸ countLt_add_occ_le_length _ _ _, fun r' hr' => ?_⟩
  obtain ⟨r, hr, hrL, a, u, hrow', hrow, hLval, hr'eq⟩ := exists_lfMap_preimage ht hr'
  have hltLo := countLt_add_occ_lt_iff (c := c) (k := lo) hrL hLval
  have hltHi := countLt_add_occ_lt_iff (c := c) (k := hi) hrL hLval
  rw [hrow', List.cons_prefix_cons, hr'eq]
  constructor
  · rintro ⟨rfl, hpu⟩
    have ⟨hlo_r, hr_hi⟩ := (hspec r hr).mp (hrow ▸ hpu.trans (List.prefix_append u [c]))
    refine ⟨not_lt.mp fun h => ?_, hltHi.mpr (Or.inr ⟨rfl, hr_hi⟩)⟩
    rcases hltLo.mp h with hlt | ⟨_, hlt⟩
    · exact lt_irrefl _ hlt
    · omega
  · rintro ⟨h1, h2⟩
    have hn1 : ¬ (a < c ∨ a = c ∧ r < lo) := fun h => absurd (hltLo.mpr h) (not_lt_of_ge h1)
    rcases hltHi.mp h2 with hlt | ⟨rfl, hr_hi⟩
    · exact absurd (Or.inl hlt) hn1
    · have hlo_r : lo ≤ r := Nat.not_lt.mp fun h => hn1 (Or.inr ⟨rfl, h⟩)
      have hpr : p <+: u ++ [a] := hrow ▸ (hspec r hr).mpr ⟨hlo_r, hr_hi⟩
      have hulen : u.length + 1 = t.length := by
        simpa [hrow'] using length_of_mem_bwtMatrix (List.getElem_mem hr')
      have hplen : p.length ≤ u.length := by
        have := hlen (by omega)
        omega
      refine ⟨rfl, List.prefix_iff_eq_take.mpr ?_⟩
      rwa [List.prefix_iff_eq_take, List.take_append_of_le_length hplen] at hpr

section Agreement

variable {α : Type*} [LinearOrder α]

/-- Bounds on FM-index backward search against `bwtLast (terminate w)`. -/
theorem fmBackwardSearch_bounds (w p : List α) :
    (fmBackwardSearch (bwtLast (terminate w)) p).1 ≤
        (fmBackwardSearch (bwtLast (terminate w)) p).2 ∧
      (fmBackwardSearch (bwtLast (terminate w)) p).2 ≤ w.length + 1 := by
  simpa only [fmBackwardSearch, length_bwtLast, length_terminate] using
    backwardSearch_bounds (bwtLast (terminate w)) (p.map ((↑) : α → WithBot α))

private theorem take_append_cmp_map_coe_iff {u tail : List (WithBot α)}
    (hbot : (⊥ : WithBot α) ∈ u) (p : List α) :
    ((u ++ tail).take p.length < p.map ((↑) : α → WithBot α) ↔
        u.take p.length < p.map ((↑) : α → WithBot α)) ∧
      ((u ++ tail).take p.length ≤ p.map ((↑) : α → WithBot α) ↔
        u.take p.length ≤ p.map ((↑) : α → WithBot α)) := by
  induction p generalizing u with
  | nil => simp
  | cons b p ih =>
    cases u with
    | nil => simp at hbot
    | cons x u =>
      simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.map_cons]
      rcases lt_trichotomy x (b : WithBot α) with hlt | rfl | hgt
      · have h1 : x :: (u ++ tail).take p.length < (b : WithBot α) :: p.map ((↑) : α → WithBot α) :=
          List.Lex.rel hlt
        have h2 : x :: u.take p.length < (b : WithBot α) :: p.map ((↑) : α → WithBot α) :=
          List.Lex.rel hlt
        exact ⟨iff_of_true h1 h2, iff_of_true h1.le h2.le⟩
      · have hbot' : (⊥ : WithBot α) ∈ u := by simpa using hbot
        obtain ⟨ihLt, ihLe⟩ := ih hbot'
        have hconsLt : ∀ {l₁ l₂ : List (WithBot α)},
            (b : WithBot α) :: l₁ < (b : WithBot α) :: l₂ ↔ l₁ < l₂ := List.lex_cons_iff
        have hconsLe : ∀ {l₁ l₂ : List (WithBot α)},
            (b : WithBot α) :: l₁ ≤ (b : WithBot α) :: l₂ ↔ l₁ ≤ l₂ := by
          intro l₁ l₂
          simp only [le_iff_lt_or_eq, hconsLt, List.cons.injEq, true_and]
        exact ⟨hconsLt.trans (ihLt.trans hconsLt.symm), hconsLe.trans (ihLe.trans hconsLe.symm)⟩
      · have h1 : (b : WithBot α) :: p.map ((↑) : α → WithBot α) < x :: (u ++ tail).take p.length :=
          List.Lex.rel hgt
        have h2 : (b : WithBot α) :: p.map ((↑) : α → WithBot α) < x :: u.take p.length :=
          List.Lex.rel hgt
        exact ⟨iff_of_false (not_lt_of_gt h1) (not_lt_of_gt h2),
          iff_of_false (not_le_of_gt h1) (not_le_of_gt h2)⟩

private theorem fmBackwardSearch_window_spec (w p : List α) :
    (∀ (r : ℕ) (hr : r < (bwtMatrix (terminate w)).length),
        (bwtMatrix (terminate w))[r].take p.length < p.map ((↑) : α → WithBot α) ↔
          r < (fmBackwardSearch (bwtLast (terminate w)) p).1) ∧
      (∀ (r : ℕ) (hr : r < (bwtMatrix (terminate w)).length),
        (bwtMatrix (terminate w))[r].take p.length ≤ p.map ((↑) : α → WithBot α) ↔
          r < (fmBackwardSearch (bwtLast (terminate w)) p).2) := by
  induction p with
  | nil =>
    have hMlen : (bwtMatrix (terminate w)).length = w.length + 1 := by
      rw [length_bwtMatrix (terminate_ne_nil w), length_terminate]
    simp only [List.length_nil, List.take_zero, List.map_nil, fmBackwardSearch_nil,
      length_bwtLast, length_terminate, lt_self_iff_false, Nat.not_lt_zero, le_refl, true_iff]
    exact ⟨fun _ _ => trivial, fun r hr => hMlen ▸ hr⟩
  | cons c p ih =>
    obtain ⟨ihLt, ihLe⟩ := ih
    have step : ∀ (r' : ℕ) (hr' : r' < (bwtMatrix (terminate w)).length),
        ((bwtMatrix (terminate w))[r'].take (c :: p).length < (c :: p).map ((↑) : α → WithBot α) ↔
            r' < (fmBackwardSearch (bwtLast (terminate w)) (c :: p)).1) ∧
          ((bwtMatrix (terminate w))[r'].take (c :: p).length ≤ (c :: p).map ((↑) : α → WithBot α) ↔
            r' < (fmBackwardSearch (bwtLast (terminate w)) (c :: p)).2) := by
      intro r' hr'
      obtain ⟨r, hr, hrL, a, u, hrow', hrow, hLval, hr'eq⟩ :=
        exists_lfMap_preimage (terminate_ne_nil w) hr'
      have hbotRow : (⊥ : WithBot α) ∈ a :: u := by
        have hmem : (bwtMatrix (terminate w))[r'] ∈ (terminate w).cyclicPermutations :=
          (bwtMatrix_perm (terminate w)).subset (List.getElem_mem hr')
        rw [cyclicPermutations_eq_map_rotate (terminate_ne_nil w), List.mem_map] at hmem
        obtain ⟨k, _, hk⟩ := hmem
        rw [← hrow', ← hk, (List.rotate_perm _ k).mem_iff]
        simp [terminate]
      rw [hrow', List.length_cons, List.take_succ_cons, List.map_cons]
      simp only [fmBackwardSearch, backwardSearch, List.map_cons, backwardSearchWith_cons,
        backwardStepWith, hr'eq]
      rw [countLt_add_occ_lt_iff hrL hLval, countLt_add_occ_lt_iff hrL hLval]
      rcases lt_trichotomy a (c : WithBot α) with hlt | rfl | hgt
      · have h1 : a :: u.take p.length < (c : WithBot α) :: p.map ((↑) : α → WithBot α) :=
          List.Lex.rel hlt
        exact ⟨iff_of_true h1 (Or.inl hlt), iff_of_true h1.le (Or.inl hlt)⟩
      · have hbotU : (⊥ : WithBot α) ∈ u := by simpa using hbotRow
        obtain ⟨hcmpLt, hcmpLe⟩ := take_append_cmp_map_coe_iff (tail := [(c : WithBot α)]) hbotU p
        have hltU : u.take p.length < p.map ((↑) : α → WithBot α) ↔
            r < (fmBackwardSearch (bwtLast (terminate w)) p).1 := by
          rw [← hcmpLt, ← hrow]
          exact ihLt r hr
        have hleU : u.take p.length ≤ p.map ((↑) : α → WithBot α) ↔
            r < (fmBackwardSearch (bwtLast (terminate w)) p).2 := by
          rw [← hcmpLe, ← hrow]
          exact ihLe r hr
        have hconsLt : ((c : WithBot α) :: u.take p.length <
            (c : WithBot α) :: p.map ((↑) : α → WithBot α)) ↔
            u.take p.length < p.map ((↑) : α → WithBot α) := List.lex_cons_iff
        have hconsLe : ((c : WithBot α) :: u.take p.length ≤
            (c : WithBot α) :: p.map ((↑) : α → WithBot α)) ↔
            u.take p.length ≤ p.map ((↑) : α → WithBot α) := by
          simp only [le_iff_lt_or_eq, hconsLt, List.cons.injEq, true_and]
        simp only [lt_self_iff_false, true_and, false_or, hconsLt, hconsLe]
        exact ⟨hltU, hleU⟩
      · have h1 : (c : WithBot α) :: p.map ((↑) : α → WithBot α) < a :: u.take p.length :=
          List.Lex.rel hgt
        have hno : ∀ k, ¬ (a < (c : WithBot α) ∨ a = (c : WithBot α) ∧ r < k) := fun k h =>
          h.elim (not_lt_of_gt hgt) fun ⟨heq, _⟩ => hgt.ne' heq
        exact ⟨iff_of_false (not_lt_of_gt h1) (hno _), iff_of_false (not_le_of_gt h1) (hno _)⟩
    exact ⟨fun r' hr' => (step r' hr').1, fun r' hr' => (step r' hr').2⟩

private theorem fmBackwardSearch_spec_bwtMatrix (w p : List α) :
    (fmBackwardSearch (bwtLast (terminate w)) p).1 ≤
        (fmBackwardSearch (bwtLast (terminate w)) p).2 ∧
      (fmBackwardSearch (bwtLast (terminate w)) p).2 ≤ w.length + 1 ∧
      ∀ (r : ℕ) (hr : r < (bwtMatrix (terminate w)).length),
        p.map ((↑) : α → WithBot α) <+: (bwtMatrix (terminate w))[r] ↔
          (fmBackwardSearch (bwtLast (terminate w)) p).1 ≤ r ∧
            r < (fmBackwardSearch (bwtLast (terminate w)) p).2 := by
  obtain ⟨hlo, hhi⟩ := fmBackwardSearch_bounds w p
  obtain ⟨hLt, hLe⟩ := fmBackwardSearch_window_spec w p
  refine ⟨hlo, hhi, fun r hr => ?_⟩
  rw [List.prefix_iff_eq_take, List.length_map, eq_comm, le_antisymm_iff, and_comm, ← not_lt,
    hLt r hr, hLe r hr, not_lt]

/-- **Oracle-parameterized backward search on `terminate w`:** any `(C, Occ)` matching
`countLt (bwtLast (terminate w))` and `occ (bwtLast (terminate w))` on symbols of `p` and
boundaries `≤ w.length + 1` computes the exact BWT rank interval of `p`. -/
theorem backwardSearchWith_terminate_spec {w p : List α}
    {C : WithBot α → ℕ} {Occ : WithBot α → ℕ → ℕ}
    (hC : ∀ c ∈ p, C ↑c = countLt (bwtLast (terminate w)) ↑c)
    (hOcc : ∀ c ∈ p, ∀ i ≤ w.length + 1, Occ ↑c i = occ (bwtLast (terminate w)) ↑c i) :
    (backwardSearchWith C Occ (w.length + 1) (p.map ((↑) : α → WithBot α))).1 ≤
        (backwardSearchWith C Occ (w.length + 1) (p.map ((↑) : α → WithBot α))).2 ∧
      (backwardSearchWith C Occ (w.length + 1) (p.map ((↑) : α → WithBot α))).2 ≤ w.length + 1 ∧
      ∀ (r : ℕ) (hr : r < (bwtMatrix (terminate w)).length),
        p.map ((↑) : α → WithBot α) <+: (bwtMatrix (terminate w))[r] ↔
          (backwardSearchWith C Occ (w.length + 1) (p.map ((↑) : α → WithBot α))).1 ≤ r ∧
            r < (backwardSearchWith C Occ (w.length + 1) (p.map ((↑) : α → WithBot α))).2 := by
  have heq : backwardSearchWith C Occ (w.length + 1) (p.map ((↑) : α → WithBot α)) =
      fmBackwardSearch (bwtLast (terminate w)) p := by
    have hLlen : (bwtLast (terminate w)).length = w.length + 1 := by simp
    rw [← hLlen]
    refine backwardSearchWith_eq_backwardSearch (fun x hx => ?_) (fun x hx i hi => ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hC c hc
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hOcc c hc i (hLlen ▸ hi)
  rw [heq]
  exact fmBackwardSearch_spec_bwtMatrix w p

/-- **FM-index backward search specification on a suffix array of `terminate w`.** -/
theorem fmBackwardSearch_spec_suffixArray {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray (terminate w) sa) (p : List α) :
    (fmBackwardSearch (bwtLast (terminate w)) p).1 ≤
        (fmBackwardSearch (bwtLast (terminate w)) p).2 ∧
      (fmBackwardSearch (bwtLast (terminate w)) p).2 ≤ sa.length ∧
      ∀ (r : ℕ) (hr : r < sa.length),
        p.map ((↑) : α → WithBot α) <+: (terminate w).drop sa[r] ↔
          (fmBackwardSearch (bwtLast (terminate w)) p).1 ≤ r ∧
            r < (fmBackwardSearch (bwtLast (terminate w)) p).2 := by
  obtain ⟨hlo, hhi, hspec⟩ := fmBackwardSearch_spec_bwtMatrix w p
  have hsaLen : sa.length = w.length + 1 := by rw [hsa.length_eq, length_terminate]
  refine ⟨hlo, hsaLen ▸ hhi, fun r hr => ?_⟩
  have hrM : r < (bwtMatrix (terminate w)).length := by
    rw [length_bwtMatrix (terminate_ne_nil w), ← hsa.length_eq]
    exact hr
  have hsar : sa[r] ≤ w.length := by
    have h := hsa.getElem_lt hr
    rw [length_terminate] at h
    omega
  rw [map_coe_prefix_drop_terminate_iff, ← map_coe_prefix_rotate_terminate_iff hsar,
    ← getElem_bwtMatrix_terminate hsa hr]
  exact hspec r hrM

/-- **Unconditional endpoint agreement with `SuffixArray.search`:** on `terminate w`,
`fmBackwardSearch` and `SuffixArray.search` return the exact same `(lo, hi)` pair for every
pattern `p` (including absent and overlong patterns). -/
theorem fmBackwardSearch_eq_search {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray (terminate w) sa) (p : List α) :
    fmBackwardSearch (bwtLast (terminate w)) p =
      SuffixArray.search (terminate w) sa (p.map ((↑) : α → WithBot α)) := by
  obtain ⟨hlo, hhi⟩ := fmBackwardSearch_bounds w p
  obtain ⟨hLt, hLe⟩ := fmBackwardSearch_window_spec w p
  have hsaLen : sa.length = w.length + 1 := by rw [hsa.length_eq, length_terminate]
  have eq_lowerBound : ∀ (f : ℕ → Bool) (k : ℕ), k ≤ sa.length →
      (∀ r (hr : r < sa.length), f r = true ↔ r < k) →
      k = lowerBound f 0 sa.length := by
    intro f k hk hf
    obtain ⟨_, hle, hlt, hge⟩ := lowerBound_spec f fun m m' _ hmm' hm' hm't =>
      (hf m (by omega)).mpr (lt_of_le_of_lt hmm' ((hf m' hm').mp hm't))
    rw [max_eq_right (Nat.zero_le _)] at hle
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have := (hf k (by omega)).mp (hlt k (Nat.zero_le _) h1)
      omega
    · have hfalse := hge (lowerBound f 0 sa.length) le_rfl (by omega)
      have htrue := (hf _ (by omega)).mpr h2
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
  have hrotCmp : ∀ (r : ℕ) (hr : r < sa.length),
      (((terminate w).drop sa[r]).take p.length < p.map ((↑) : α → WithBot α) ↔
          r < (fmBackwardSearch (bwtLast (terminate w)) p).1) ∧
        (((terminate w).drop sa[r]).take p.length ≤ p.map ((↑) : α → WithBot α) ↔
          r < (fmBackwardSearch (bwtLast (terminate w)) p).2) := by
    intro r hr
    have hrM : r < (bwtMatrix (terminate w)).length := by
      rw [length_bwtMatrix (terminate_ne_nil w), ← hsa.length_eq]
      exact hr
    have hsar : sa[r] ≤ w.length := by
      have h := hsa.getElem_lt hr
      rw [length_terminate] at h
      omega
    have hbot : (⊥ : WithBot α) ∈ (terminate w).drop sa[r] := by
      rw [drop_terminate hsar]
      simp [terminate]
    obtain ⟨hcLt, hcLe⟩ := take_append_cmp_map_coe_iff (tail := (terminate w).take sa[r]) hbot p
    rw [← List.rotate_eq_drop_append_take (by simp; omega),
      ← getElem_bwtMatrix_terminate hsa hr] at hcLt hcLe
    exact ⟨hcLt.symm.trans (hLt r hrM), hcLe.symm.trans (hLe r hrM)⟩
  simp only [SuffixArray.search, SuffixArray.searchArray, List.size_toArray]
  refine Prod.ext
    (eq_lowerBound _ _ (by omega) fun r hr => ?_)
    (eq_lowerBound _ _ (by omega) fun r hr => ?_)
  · rw [SuffixArray.probeBelow_eq_true_iff (terminate w).toArray sa.toArray
      (p.map ((↑) : α → WithBot α)) (r := r) (by simpa using hr)]
    simpa only [List.length_map, List.toList_toArray, List.getElem_toArray] using (hrotCmp r hr).1
  · rw [SuffixArray.probeAtMost_eq_true_iff (terminate w).toArray sa.toArray
      (p.map ((↑) : α → WithBot α)) (r := r) (by simpa using hr)]
    simpa only [List.length_map, List.toList_toArray, List.getElem_toArray] using (hrotCmp r hr).2

/-- Rank `0` (the sentinel-only suffix at position `w.length`) never matches a nonempty pattern. -/
theorem not_fmBackwardSearch_zero_of_ne_nil {w p : List α} (hp : p ≠ []) :
    ¬ ((fmBackwardSearch (bwtLast (terminate w)) p).1 ≤ 0 ∧
      0 < (fmBackwardSearch (bwtLast (terminate w)) p).2) := by
  have hsa := isSuffixArray_terminate (SuffixArray.isSuffixArray_suffixArray w)
  obtain ⟨_, _, hspec⟩ := fmBackwardSearch_spec_suffixArray hsa p
  intro h0
  have hpref := (hspec 0 (by simp)).mpr h0
  simp only [List.getElem_cons_zero] at hpref
  rw [map_coe_prefix_drop_terminate_iff, List.drop_length, List.prefix_nil] at hpref
  exact hp hpref

/-- **Shift-by-1 correspondence with unterminated `SuffixArray.search`:** rank `r + 1` lies in the
FM-index backward-search interval on `terminate w` iff rank `r` lies in `SuffixArray.search w sa p`
on the unterminated text `w`. -/
theorem fmBackwardSearch_mem_succ_iff_search {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray w sa) (p : List α) (r : ℕ) :
    ((fmBackwardSearch (bwtLast (terminate w)) p).1 ≤ r + 1 ∧
        r + 1 < (fmBackwardSearch (bwtLast (terminate w)) p).2) ↔
      ((SuffixArray.search w sa p).1 ≤ r ∧ r < (SuffixArray.search w sa p).2) := by
  have hsaT := isSuffixArray_terminate hsa
  obtain ⟨_, hfmHi, hfm⟩ := fmBackwardSearch_spec_suffixArray hsaT p
  obtain ⟨_, hsaHi, hsaSearch⟩ := SuffixArray.search_spec hsa p
  by_cases hr : r < sa.length
  · have h1 := hfm (r + 1) (by simpa using Nat.succ_lt_succ hr)
    simp only [List.getElem_cons_succ, map_coe_prefix_drop_terminate_iff] at h1
    exact h1.symm.trans (hsaSearch r hr)
  · simp only [List.length_cons] at hfmHi
    exact iff_of_false (by omega) (by omega)

/-! ## Exact occurrence counts -/

/-- `fmCount` equals the number of matching positions reported by `SuffixArray.occurrences` on
`terminate w`. -/
theorem fmCount_eq_length_occurrences_terminate {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray (terminate w) sa) (p : List α) :
    fmCount (bwtLast (terminate w)) p =
      (SuffixArray.occurrences (terminate w) sa (p.map ((↑) : α → WithBot α))).length := by
  obtain ⟨_, hhi, _⟩ := SuffixArray.search_spec hsa (p.map ((↑) : α → WithBot α))
  rw [fmCount, fmBackwardSearch_eq_search hsa p, SuffixArray.occurrences, List.length_drop,
    List.length_take, Nat.min_eq_left hhi]

/-- `fmCount` equals the number of suffix positions `0 ≤ i ≤ w.length` where `p <+: w.drop i`. -/
theorem fmCount_eq_countP_terminate (w p : List α) :
    fmCount (bwtLast (terminate w)) p =
      (List.range (w.length + 1)).countP fun i => decide (p <+: w.drop i) := by
  set sa := SuffixArray.suffixArray (terminate w)
  have hsa := SuffixArray.isSuffixArray_suffixArray (terminate w)
  rw [fmCount_eq_length_occurrences_terminate hsa p, List.countP_eq_length_filter]
  have hnodup1 : (SuffixArray.occurrences (terminate w) sa (p.map ((↑) : α → WithBot α))).Nodup :=
    hsa.nodup.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _))
  have hnodup2 : ((List.range (w.length + 1)).filter fun i => decide (p <+: w.drop i)).Nodup :=
    List.nodup_range.filter _
  refine (List.perm_ext_iff_of_nodup hnodup1 hnodup2 |>.mpr fun i => ?_).length_eq
  rw [SuffixArray.mem_occurrences hsa, length_terminate, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  exact and_congr_right fun _ => map_coe_prefix_drop_terminate_iff

/-- For nonempty patterns, `fmCount` equals `(SuffixArray.occurrences w sa p).length` on the
unterminated text `w`. -/
theorem fmCount_eq_length_occurrences_of_ne_nil {w : List α} {sa : List ℕ}
    (hsa : SuffixArray.IsSuffixArray w sa) {p : List α} (hp : p ≠ []) :
    fmCount (bwtLast (terminate w)) p = (SuffixArray.occurrences w sa p).length := by
  have hsaT := isSuffixArray_terminate hsa
  rw [fmCount_eq_length_occurrences_terminate hsaT p]
  have hnodup1 :
      (SuffixArray.occurrences (terminate w) (w.length :: sa)
        (p.map ((↑) : α → WithBot α))).Nodup :=
    hsaT.nodup.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _))
  have hnodup2 : (SuffixArray.occurrences w sa p).Nodup :=
    hsa.nodup.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _))
  refine (List.perm_ext_iff_of_nodup hnodup1 hnodup2 |>.mpr fun i => ?_).length_eq
  rw [SuffixArray.mem_occurrences hsaT, SuffixArray.mem_occurrences hsa, length_terminate]
  constructor
  · rintro ⟨hi, hpref⟩
    have hiLe : i ≤ w.length := Nat.lt_succ_iff.mp hi
    rw [map_coe_prefix_drop_terminate_iff] at hpref
    refine ⟨lt_of_le_of_ne hiLe fun heq => ?_, hpref⟩
    rw [heq, List.drop_length, List.prefix_nil] at hpref
    exact hp hpref
  · rintro ⟨hi, hpref⟩
    exact ⟨Nat.lt_succ_of_lt hi, map_coe_prefix_drop_terminate_iff.mpr hpref⟩

/-- For nonempty patterns, `fmCount` equals the number of positions `i < w.length` where
`p <+: w.drop i`. -/
theorem fmCount_eq_countP_of_ne_nil (w : List α) {p : List α} (hp : p ≠ []) :
    fmCount (bwtLast (terminate w)) p =
      (List.range w.length).countP fun i => decide (p <+: w.drop i) := by
  rw [fmCount_eq_countP_terminate]
  simp [List.range_succ, List.countP_append, List.drop_length, hp]

end Agreement

end BackwardSearch

end Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## `FreeM` query-complexity accounting -/

namespace Cslib.Query

open Cslib.Algorithms.Lean.BurrowsWheeler

/-- Prefix-occurrence query signature: `OccQuery.occ c i` asks for `Occ(c, i)`. -/
inductive OccQuery (β : Type) : Type → Type where
  /-- Ask for the prefix occurrence count `Occ(c, i)`. -/
  | occ (c : β) (i : ℕ) : OccQuery β ℕ

/-- Cumulative-count query signature: `CQuery.countLt c` asks for `C(c)`. -/
inductive CQuery (β : Type) : Type → Type where
  /-- Ask for the cumulative strictly-smaller symbol count `C(c)`. -/
  | countLt (c : β) : CQuery β ℕ

/-- Build an `OccQuery` oracle from a prefix-count function `Occ : β → ℕ → ℕ`. -/
@[expose] def OccQuery.oracleOf {β : Type} (Occ : β → ℕ → ℕ) :
    {ι : Type} → OccQuery β ι → ι
  | _, .occ c i => Occ c i

/-- Build a `CQuery` oracle from a cumulative-count function `C : β → ℕ`. -/
@[expose] def CQuery.oracleOf {β : Type} (C : β → ℕ) :
    {ι : Type} → CQuery β ι → ι
  | _, .countLt c => C c

/-- One backward-search step as a `FreeM (SumQuery (OccQuery β) (CQuery β))` query program:
makes 1 `C` query (`.inr`) and 2 `Occ` queries (`.inl`). -/
@[expose] def backwardStepQuery {β : Type} (c : β) (range : ℕ × ℕ) :
    FreeM (SumQuery (OccQuery β) (CQuery β)) (ℕ × ℕ) := do
  let base ← SumQuery.liftInr (.countLt c)
  let oLo ← SumQuery.liftInl (.occ c range.1)
  let oHi ← SumQuery.liftInl (.occ c range.2)
  pure (base + oLo, base + oHi)

/-- Backward search as a `FreeM` query program over `SumQuery (OccQuery β) (CQuery β)`,
processing `p` right to left from `[0, n)` without consulting the source text. Offline
preprocessing (`bwtLast (terminate w)`, `C`, and any rank structure for `Occ`) is outside this
query model. -/
@[expose] def backwardSearchQuery {β : Type} (n : ℕ) :
    List β → FreeM (SumQuery (OccQuery β) (CQuery β)) (ℕ × ℕ)
  | [] => pure (0, n)
  | c :: p => do
    let range ← backwardSearchQuery n p
    backwardStepQuery c range

@[simp, scoped grind =]
theorem eval_backwardStepQuery {β : Type} (C : β → ℕ) (Occ : β → ℕ → ℕ)
    (c : β) (range : ℕ × ℕ) :
    (backwardStepQuery c range).eval
        (SumQuery.combine (OccQuery.oracleOf Occ) (CQuery.oracleOf C)) =
      backwardStepWith C Occ c range :=
  rfl

/-- Evaluating `backwardSearchQuery` against `(Occ, C)` oracles computes `backwardSearchWith`. -/
@[simp, scoped grind =]
theorem eval_backwardSearchQuery {β : Type} (C : β → ℕ) (Occ : β → ℕ → ℕ)
    (n : ℕ) (p : List β) :
    (backwardSearchQuery n p).eval
        (SumQuery.combine (OccQuery.oracleOf Occ) (CQuery.oracleOf C)) =
      backwardSearchWith C Occ n p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp [backwardSearchQuery, ih]

@[simp, scoped grind =]
theorem countInl_backwardStepQuery {β : Type}
    (oracle : {ι : Type} → SumQuery (OccQuery β) (CQuery β) ι → ι)
    (c : β) (range : ℕ × ℕ) :
    SumQuery.countInl oracle (backwardStepQuery c range) = 2 := by
  simp [backwardStepQuery]

@[simp, scoped grind =]
theorem countInr_backwardStepQuery {β : Type}
    (oracle : {ι : Type} → SumQuery (OccQuery β) (CQuery β) ι → ι)
    (c : β) (range : ℕ × ℕ) :
    SumQuery.countInr oracle (backwardStepQuery c range) = 1 := by
  simp [backwardStepQuery]

/-- Backward search makes exactly `2 * p.length` (hence at most two per pattern character) `Occ`
oracle queries, regardless of the oracle's answers. -/
@[simp, scoped grind =]
theorem countInl_backwardSearchQuery {β : Type}
    (oracle : {ι : Type} → SumQuery (OccQuery β) (CQuery β) ι → ι)
    (n : ℕ) (p : List β) :
    SumQuery.countInl oracle (backwardSearchQuery n p) = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [backwardSearchQuery, SumQuery.countInl_bind, ih, countInl_backwardStepQuery,
      List.length_cons]
    omega

/-- Backward search makes exactly `p.length` (one per pattern character) `C` oracle queries,
accounted separately from `Occ` queries. -/
@[simp, scoped grind =]
theorem countInr_backwardSearchQuery {β : Type}
    (oracle : {ι : Type} → SumQuery (OccQuery β) (CQuery β) ι → ι)
    (n : ℕ) (p : List β) :
    SumQuery.countInr oracle (backwardSearchQuery n p) = p.length := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [backwardSearchQuery, SumQuery.countInr_bind, ih, countInr_backwardStepQuery,
      List.length_cons]

/-- Combined oracle-query count (`2 * p.length` `Occ` queries plus `p.length` `C` queries). -/
@[simp, scoped grind =]
theorem countQueries_backwardSearchQuery {β : Type}
    (oracle : {ι : Type} → SumQuery (OccQuery β) (CQuery β) ι → ι)
    (n : ℕ) (p : List β) :
    (backwardSearchQuery n p).countQueries oracle = 3 * p.length := by
  rw [← SumQuery.countInl_add_countInr, countInl_backwardSearchQuery,
    countInr_backwardSearchQuery]
  omega

/-- Combined query-complexity upper bound `3 * |p|` in `Cslib.Query.UpperBound` form. -/
theorem backwardSearchQuery_upperBound {β : Type} (n : ℕ) :
    UpperBound (backwardSearchQuery (β := β) n) List.length (3 * ·) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.mul_le_mul_left 3 h) fun oracle p => by
    simp

end Cslib.Query
