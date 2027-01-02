/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Stored
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Entries
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling
import CslibFrontier.Foundations.GroupTheory.Perm.CyclePeriod
import CslibFrontier.Foundations.GroupTheory.Perm.CycleWindow
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle

/-!
# A phase of a Chong–Han–Lam thread as tables

Three tables indexed by edge entries store the lists of a thread of [ChongHanLam2001].
`pres` flags stored entries, `succ` gives the successor in a circular list, and `thr`
encodes the threshold at each stored endpoint (`Encodes`). The paper uses circular linked
lists with one threshold per list (§4). Here `Encodes.step` proves that a fixed sequence of
table operations implements one phase on the stored entries and their thresholds.

Each table uses a fixed number of earlier cells or a fold by `R` rounds of pointer doubling.
The folds see a window of `2 ^ R` entries. The test `short` detects when that window covers
the merged list. Longer lists are dropped. On a short list, `lead` is the least entry
number. Comparing the leaders of two stored mates detects whether they share a list once
the list of the first mate is short. The test `red` gets this guarantee from `kept`.

The folds `light`, `rank` and `up` each use a function parameterized by the entry.
In particular, `rank` counts strictly lighter cleaned entries by stopping the walk on its
return to the starting entry. This file proves the recurrences without assigning a
machine or running time.

## Main definitions

* `Cslib.PRAM.ComponentLabeling.ListPhase.Input`: the tables of a thread and the
  parameters of a phase.
* `Cslib.PRAM.ComponentLabeling.ListPhase.Encodes`: tables hold the lists of a thread.
* `Cslib.PRAM.ComponentLabeling.ListPhase.decode`: the threshold a number stands for.

## Main results

* `Cslib.PRAM.ComponentLabeling.ListPhase.Encodes.step`: the tables `pres'`, `succ'` and
  `nthr` hold the lists after the phase.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §4, §5.4 and the proof of Lemma 6.1.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase

open Multigraph Equiv Equiv.Perm Function Finset Cslib.Algorithms.ChongHanLam
open Cslib.ForMathlib.Equiv.Perm
open Cslib.ForMathlib.Nat (pairSwap pairSwapFin pairSwap_pairSwap pairSwap_div_two)
open Cslib.FunctionalGraph
open Cslib.ForMathlib.Equiv.Perm.CycleOrder
  (IsCyclicSucc sentinel_min isLeast_Iio_of_fin succOfMinima succOfMinima_lt)

/-- The tables of a thread and the parameters of a phase. `wt` and `inI` are indexed by
edges, and `pres`, `succ` and `thr` by entries: the entries of edge `j` are `2 * j` and
`2 * j + 1`. A nonzero value sets a flag. Stored weights must be below `top`.
A threshold of `top` or more stands for no threshold. -/
structure Input where
  /-- The rounds of pointer doubling: lists with more than `2 ^ R` entries are dropped. -/
  R : ℕ
  /-- The strict upper bound on the rank of a retained entry. Tied weights can share a rank. -/
  cap : ℕ
  /-- A sentinel above the weights of stored entries. -/
  top : ℕ
  /-- The weight of an edge. -/
  wt : ℕ → ℕ
  /-- The flag of the stored entries. -/
  pres : ℕ → ℕ
  /-- The successor of an entry in its list. -/
  succ : ℕ → ℕ
  /-- The encoded threshold at the endpoint of a stored entry. -/
  thr : ℕ → ℕ
  /-- The flag of the new forest edges. -/
  inI : ℕ → ℕ

namespace Input

variable (a : Input)

/-- The entries of new forest edges stored at both ends. -/
@[expose] def full (d : ℕ) : ℕ :=
  if a.pres d ≠ 0 ∧ a.pres (pairSwap d) ≠ 0 ∧ a.inI (d / 2) ≠ 0 then 1 else 0

/-- The successor in the merged list: across a full edge the successors are exchanged. -/
@[expose] def ptr (d : ℕ) : ℕ :=
  if a.full d ≠ 0 then a.succ (pairSwap d) else a.succ d

/-- The least of the next `2 ^ R` entries of the merged list. -/
@[expose] def lead (d : ℕ) : ℕ :=
  Doubling.window min a.ptr a.ptr a.R d

/-- The merged list has at most `2 ^ R` entries. -/
@[expose] def short (d : ℕ) : ℕ :=
  if a.lead (a.lead d) = a.lead d then 1 else 0

/-- The window of `2 ^ R` entries starting at `d` contains no flagged edge with a missing
mate. -/
@[expose] def whole (d : ℕ) : ℕ :=
  Doubling.window min a.ptr
    (fun x => if a.inI (x / 2) ≠ 0 ∧ a.pres (pairSwap x) = 0 then 0 else 1) a.R d

/-- The merged list is kept. -/
@[expose] def kept (d : ℕ) : ℕ :=
  if a.short d ≠ 0 ∧ a.whole d ≠ 0 then 1 else 0

/-- The least encoded threshold in the window of `2 ^ R` entries starting at `d`. -/
@[expose] def mthr (d : ℕ) : ℕ :=
  Doubling.window min a.ptr a.thr a.R d

/-- The weight at `x` if its mate is stored and has the same computed leader as the mate
of `d`, or `top` otherwise. -/
@[expose] def lightV (d x : ℕ) : ℕ :=
  if a.pres (pairSwap x) ≠ 0 ∧ a.lead (pairSwap x) = a.lead (pairSwap d) then a.wt (x / 2)
  else a.top

/-- The least `lightV d` in the window starting at `d`. When `d` and its mate are stored on
short lists, this finds the lightest edge stored at both ends between the two lists. -/
@[expose] def light (d : ℕ) : ℕ :=
  Doubling.window min a.ptr (a.lightV d) a.R d

/-- For a stored entry on a short list, remove it if its mate is stored in a kept list
which is its own or shares a lighter edge with its list. -/
@[expose] def red (d : ℕ) : ℕ :=
  if a.pres (pairSwap d) ≠ 0 ∧ a.kept (pairSwap d) ≠ 0 ∧
    (a.lead d = a.lead (pairSwap d) ∨ a.light d < a.wt (d / 2)) then 1 else 0

/-- The least weight left in the window starting at `d`, or `top` if none remain. -/
@[expose] def least (d : ℕ) : ℕ :=
  Doubling.window min a.ptr (fun x => if a.red x = 0 then a.wt (x / 2) else a.top) a.R d

/-- The list of `d` is kept and has an entry left below its threshold. -/
@[expose] def surv (d : ℕ) : ℕ :=
  if a.kept d ≠ 0 ∧ a.least d < a.top ∧ a.least d < a.mthr d then 1 else 0

/-- One for an entry `y` other than `d` that is left and lighter than `d`. -/
@[expose] def cntV (d y : ℕ) : ℕ :=
  if y = d then 0 else if a.red y = 0 ∧ a.wt (y / 2) < a.wt (d / 2) then 1 else 0

/-- For a stored entry on a short list, count strictly lighter entries left after cleaning. -/
@[expose] def rank (d : ℕ) : ℕ :=
  Doubling.window (· + ·) (FunctionalGraph.absorb a.ptr (· = d)) (a.cntV d) a.R (a.ptr d)

/-- For a stored entry on a short list, test whether it survives cleaning and has rank
strictly below `cap`. -/
@[expose] def trunc (d : ℕ) : ℕ :=
  if a.red d = 0 ∧ a.rank d < a.cap then 1 else 0

/-- The least weight cut off in the window starting at `d`, or `top` if none is cut off. -/
@[expose] def cut (d : ℕ) : ℕ :=
  Doubling.window min a.ptr
    (fun x => if a.red x = 0 ∧ a.trunc x = 0 then a.wt (x / 2) else a.top) a.R d

/-- The encoded threshold after the phase for a stored entry on a short merged list. -/
@[expose] def nthr (d : ℕ) : ℕ :=
  min (a.mthr d) (a.cut d)

/-- The stored entries after the phase. -/
@[expose] def pres' (d : ℕ) : ℕ :=
  if a.pres d ≠ 0 ∧ a.surv d ≠ 0 ∧ a.trunc d ≠ 0 ∧ a.wt (d / 2) < a.nthr d then 1 else 0

/-- The least entry of the list of `d` stored after the phase, or `2 * m`. -/
@[expose] def wrap (m d : ℕ) : ℕ :=
  Doubling.window min a.ptr (fun x => if a.pres' x ≠ 0 then x else 2 * m) a.R d

/-- The entry `x` if it is above `d` and stored after the phase, else `2 * m`. -/
@[expose] def upV (m d x : ℕ) : ℕ :=
  if d < x ∧ a.pres' x ≠ 0 then x else 2 * m

/-- The least entry above `d` of the list of `d` stored after the phase, or `2 * m`. -/
@[expose] def up (m d : ℕ) : ℕ :=
  Doubling.window min a.ptr (a.upV m d) a.R d

/-- The successor after the phase: the cyclic successor among the entries of the merged
list that are still stored. -/
@[expose] def succ' (m d : ℕ) : ℕ :=
  succOfMinima (2 * m) (fun x => a.pres' x ≠ 0) (a.up m) (a.wrap m) d

/-- The table `wt` as the weights of a graph with `m` edges. -/
@[expose] def weight (m : ℕ) (e : Fin m) : ℕ :=
  a.wt e

end Input

/-- The threshold a number stands for. -/
@[expose] def decode (top t : ℕ) : WithTop ℕ :=
  if t < top then (t : WithTop ℕ) else ⊤

/-- A larger number stands for a larger threshold. -/
theorem decode_mono (top : ℕ) : Monotone (decode top) := by
  intro s t hst
  unfold decode
  split_ifs with hs ht
  · exact WithTop.coe_le_coe.2 hst
  · exact le_top
  · exact absurd (hst.trans_lt ‹t < top›) hs
  · exact le_rfl

/-- A number below `top` stands for itself. -/
theorem decode_of_lt {top t : ℕ} (h : t < top) : decode top t = (t : WithTop ℕ) :=
  ite_eq_left h

/-- A number from `top` on stands for no threshold. -/
theorem decode_of_le {top t : ℕ} (h : top ≤ t) : decode top t = ⊤ :=
  ite_eq_right (not_lt.2 h)

/-- A weight is below a threshold exactly when it is below the number that stands for it. -/
theorem coe_lt_decode {top s t : ℕ} (hs : s < top) : (s : WithTop ℕ) < decode top t ↔ s < t := by
  rcases lt_or_ge t top with h | h
  · rw [decode_of_lt h]
    exact WithTop.coe_lt_coe
  · rw [decode_of_le h]
    exact iff_of_true (WithTop.coe_lt_top _) (hs.trans_le h)

variable {n m : ℕ} {a : Input} {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
  {σ : State (Fin n) (Fin m) ℕ} {I : Set (Fin m)}

/-- The leader test detects exactly the cycles covered by the doubling window. -/
theorem Input.short_iff {P : Perm (Fin (2 * m))} (ptr : ∀ y, (P y).val = a.ptr y)
    (d : Fin (2 * m)) : a.short d ≠ 0 ↔ minimalPeriod P d ≤ 2 ^ a.R := by
  rw [← CycleWindow.ahead_ahead_eq_iff (P.injective.mem_periodicPts d), Fin.ext_iff,
    CycleWindow.val_ahead P ptr, CycleWindow.val_ahead P ptr]
  exact Nat.one_ne_zero.ite_ne_right_iff

/-- All entries of a short cycle compute the same leader. -/
theorem Input.lead_eq_of_sameCycle {P : Perm (Fin (2 * m))} (ptr : ∀ y, (P y).val = a.ptr y)
    {x y : Fin (2 * m)} (hper : minimalPeriod P x ≤ 2 ^ a.R) (hc : P.SameCycle x y) :
    a.lead y = a.lead x := by
  unfold Input.lead
  rw [← CycleWindow.val_ahead P ptr, ← CycleWindow.val_ahead P ptr,
    CycleWindow.ahead_eq_of_sameCycle (P.injective.mem_periodicPts x) hper hc]

/-- A fold along a list of at most `2 ^ R` entries gives the minimum over the list. -/
theorem Input.isLeast_fold {P : Perm (Fin (2 * m))} (ptr : ∀ y, (P y).val = a.ptr y)
    (v : ℕ → ℕ) {x : Fin (2 * m)}
    (hper : minimalPeriod P x ≤ 2 ^ a.R) :
    IsLeast ((fun y : Fin (2 * m) => v y) '' {y | P.SameCycle x y})
      (Doubling.window min a.ptr v a.R x) := by
  have hmin := CycleWindow.isLeast_window_cycle P (fun y : Fin (2 * m) => v y)
    (P.injective.mem_periodicPts x) hper
  rwa [show Doubling.window min (⇑P) (fun y : Fin (2 * m) => v y) a.R x =
    Doubling.window min a.ptr v a.R x from
      Doubling.window_map (op := min) (op' := min) (φ := Fin.val) (ψ := id) (g := P)
        (g' := a.ptr) (v := fun y : Fin (2 * m) => v y) (v' := v) ptr
        (fun _ => rfl) (fun _ _ => rfl) a.R x] at hmin

/-- The rank fold counts lighter, nonredundant entries in the represented
cycle. Starting at the successor lets the window omit the slot itself,
which never has strictly smaller weight. -/
theorem Input.rank_eq_ncard {P : Perm (Fin (2 * m))} {d : Fin (2 * m)}
    (ptr : ∀ y, (P y).val = a.ptr y) (hper : minimalPeriod P d ≤ 2 ^ a.R + 1) :
    a.rank d =
      {y | P.SameCycle d y ∧ a.red y = 0 ∧ a.wt (y / 2) < a.wt (d / 2)}.ncard := by
  have hsemi : Function.Semiconj Fin.val (FunctionalGraph.absorb P (· = d))
      (FunctionalGraph.absorb a.ptr (· = d.val)) := by
    intro y
    unfold FunctionalGraph.absorb
    by_cases hy : y = d
    · rw [ite_eq_left hy, ite_eq_left (congrArg Fin.val hy)]
    · rw [ite_eq_right hy, ite_eq_right (fun hv => hy (Fin.ext hv)), ptr]
  have hcount := CycleWindow.ncard_sameCycle_and_eq_window P (P.injective.mem_periodicPts d)
    (fun y : Fin (2 * m) => a.red y = 0 ∧ a.wt (y / 2) < a.wt (d / 2))
    hper
  rw [ite_eq_right (fun hp => lt_irrefl _ hp.2), Nat.zero_add] at hcount
  rw [hcount]
  unfold Input.rank
  rw [← ptr d]
  exact (Doubling.window_map (op := (· + ·)) (op' := (· + ·)) (φ := Fin.val) (ψ := id)
    (g := FunctionalGraph.absorb P (· = d)) (v' := a.cntV d) hsemi
    (fun _ => if_congr Fin.ext_iff rfl rfl) (fun _ _ => rfl) a.R (P d)).symm

/-- The entries of an edge list are entries of its edges. -/
theorem isEntries_edgeOf (hends : ∀ j, ends j = s(lv j, rv j)) :
    IsEntries ends edgeOf (ptOf lv rv) (pairSwapFin (m := m)) where
  edge_mate d := Fin.ext (pairSwap_div_two d)
  ends_edge d := ends_edgeOf hends d
  eq_or_eq_mate hedge := eq_or_eq_mate hedge

/-- The tables `pres`, `succ` and `thr` hold the lists `σ`: the stored entries, their
circular lists, and the threshold at every stored entry. The live vertices of `σ` and the
threshold at a vertex with no stored entry are not described. -/
structure Encodes (top : ℕ) (pres succ thr : ℕ → ℕ) (ends : Fin m → Sym2 (Fin n))
    (lv rv : Fin m → Fin n) (σ : State (Fin n) (Fin m) ℕ) : Prop where
  /-- The stored entries with their successors store the lists. -/
  stores : ∃ next : Perm (Fin (2 * m)), (∀ d, (next d).val = succ d) ∧
    Stores ends σ edgeOf (ptOf lv rv) {d | pres d ≠ 0} next
  /-- A stored entry holds the threshold at its endpoint. -/
  threshold (d : Fin (2 * m)) : pres d ≠ 0 → σ.threshold (ptOf lv rv d) = decode top (thr d)
  /-- A stored edge is not a loop. -/
  loopless (d : Fin (2 * m)) : pres d ≠ 0 → ptOf lv rv (pairSwapFin d) ≠ ptOf lv rv d

/-- The setting of a phase: the lists `σ` stored with successor `f`, and the merged lists
with successor `P`. -/
private structure Setting (a : Input) (ends : Fin m → Sym2 (Fin n)) (lv rv : Fin m → Fin n)
    (σ : State (Fin n) (Fin m) ℕ) (I : Set (Fin m)) (f P : Perm (Fin (2 * m))) : Prop where
  inI (d : Fin (2 * m)) : a.pres d ≠ 0 → (a.inI (edgeOf d) ≠ 0 ↔ edgeOf d ∈ I)
  wt_lt (d : Fin (2 * m)) : a.pres d ≠ 0 → a.wt (edgeOf d) < a.top
  entries : IsEntries ends edgeOf (ptOf lv rv) (pairSwapFin (m := m))
  stores : Stores ends σ edgeOf (ptOf lv rv) {d | a.pres d ≠ 0} f
  loopless (d : Fin (2 * m)) : a.pres d ≠ 0 → ptOf lv rv (pairSwapFin d) ≠ ptOf lv rv d
  threshold (d : Fin (2 * m)) : a.pres d ≠ 0 →
    σ.threshold (ptOf lv rv d) = decode a.top (a.thr d)
  merged : IsListing ends (merged ends σ I) (ptOf lv rv) {d | a.pres d ≠ 0} P
  ptr (d : Fin (2 * m)) : (P d).val = a.ptr d

namespace Setting

variable {f P : Perm (Fin (2 * m))}

private theorem pres_of_sameCycle (h : Setting a ends lv rv σ I f P) {x y : Fin (2 * m)}
    (hc : P.SameCycle x y) : a.pres x ≠ 0 ↔ a.pres y ≠ 0 :=
  Cslib.ForMathlib.Equiv.Perm.SameCycle.iff_of_forall_apply_iff h.merged.apply_mem_iff hc

private theorem loopless_cycle (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)}
    (hd : a.pres d ≠ 0) (y : Fin (2 * m)) (hc : P.SameCycle d y) :
    ptOf lv rv (pairSwapFin y) ≠ ptOf lv rv y :=
  h.loopless y ((h.pres_of_sameCycle hc).1 hd)

private theorem sameCycle_of_lead_eq (h : Setting a ends lv rv σ I f P) {x y : Fin (2 * m)}
    (hxy : a.lead x = a.lead y) : P.SameCycle x y := by
  have heq : CycleWindow.ahead P a.R x = CycleWindow.ahead P a.R y :=
    Fin.ext ((CycleWindow.val_ahead P h.ptr _ _).trans
      (hxy.trans (CycleWindow.val_ahead P h.ptr _ _).symm))
  have hx := CycleWindow.sameCycle_ahead P a.R x
  rw [heq] at hx
  exact hx.trans (CycleWindow.sameCycle_ahead P a.R y).symm

-- The least weight of the entries with `p` of a list with at most `2 ^ R` entries, where
-- `top` stands for the other entries: the fold `k` is below `top` exactly when some entry
-- has `p`, and is then the weight of one of them.
private theorem sentinel_fold (h : Setting a ends lv rv σ I f P) (p : ℕ → Prop) [DecidablePred p]
    {d : Fin (2 * m)} (hd : a.pres d ≠ 0) (hper : minimalPeriod P d ≤ 2 ^ a.R) {k : ℕ}
    (hk : k = Doubling.window min a.ptr (fun x => if p x then a.wt (x / 2) else a.top) a.R d) :
    ((∃ y ∈ {y | P.SameCycle d y}, p y) →
        k < a.top ∧ (∃ y ∈ {y | P.SameCycle d y}, p y ∧ k = a.wt (y / 2)) ∧
          ∀ y ∈ {y | P.SameCycle d y}, p y → k ≤ a.wt (y / 2)) ∧
      ((¬∃ y ∈ {y | P.SameCycle d y}, p y) → k = a.top) := by
  subst hk
  exact sentinel_min (p := fun y : Fin (2 * m) => p y) (g := fun y : Fin (2 * m) => a.wt (y / 2))
    (Input.isLeast_fold h.ptr (fun x => if p x then a.wt (x / 2) else a.top) hper)
    fun y hc _ => h.wt_lt y ((h.pres_of_sameCycle hc).1 hd)

private theorem period_le (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)} (hd : a.pres d ≠ 0)
    (hk : Kept ends σ I (2 ^ a.R) (ptOf lv rv d)) : minimalPeriod P d ≤ 2 ^ a.R :=
  ((h.stores.kept_pt_iff h.merged h.entries (h.loopless_cycle hd) hd).1 hk).1

private theorem kept_iff (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)} (hd : a.pres d ≠ 0) :
    a.kept d ≠ 0 ↔ Kept ends σ I (2 ^ a.R) (ptOf lv rv d) := by
  rw [h.stores.kept_pt_iff h.merged h.entries (h.loopless_cycle hd) hd, ← Input.short_iff h.ptr]
  refine Nat.one_ne_zero.ite_ne_right_iff.trans (and_congr_right fun hsh => ?_)
  have hmin : IsLeast ((fun y : Fin (2 * m) =>
      if a.inI (y / 2) ≠ 0 ∧ a.pres (pairSwap y) = 0 then 0 else 1) '' {y | P.SameCycle d y})
      (a.whole d) :=
    Input.isLeast_fold h.ptr (fun y => if a.inI (y / 2) ≠ 0 ∧ a.pres (pairSwap y) = 0 then 0 else 1)
      ((Input.short_iff h.ptr d).1 hsh)
  constructor
  · intro hw y hc hI
    by_contra hmy
    have hle := hmin.2 ⟨y, hc, rfl⟩
    dsimp only at hle
    have hy := (h.pres_of_sameCycle hc).1 hd
    rw [ite_eq_left ⟨(h.inI y hy).2 hI, not_not.1 hmy⟩] at hle
    exact hw (Nat.le_zero.1 hle)
  · intro hall hw
    obtain ⟨y, hc, hy⟩ := hmin.1
    dsimp only at hy
    by_cases hcond : a.inI (y / 2) ≠ 0 ∧ a.pres (pairSwap y) = 0
    · exact hall y hc ((h.inI y ((h.pres_of_sameCycle hc).1 hd)).1 hcond.1) hcond.2
    · rw [ite_eq_right hcond, hw] at hy
      exact one_ne_zero hy

private theorem red_iff (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)} (hd : a.pres d ≠ 0)
    (hper : minimalPeriod P d ≤ 2 ^ a.R) :
    a.red d = 0 ↔ ¬Redundant ends (a.weight m) σ I (2 ^ a.R) (edgeOf d, ptOf lv rv d) := by
  refine Iff.not_right ?_
  rw [h.stores.redundant_iff h.merged h.entries hd]
  refine Nat.one_ne_zero.ite_ne_right_iff.trans (and_congr_right fun hmd => ?_)
  rw [← h.kept_iff (d := pairSwapFin d) hmd]
  refine and_congr_right fun hk => ?_
  have hperm : minimalPeriod P (pairSwapFin d) ≤ 2 ^ a.R :=
    h.period_le hmd ((h.kept_iff (d := pairSwapFin d) hmd).1 hk)
  have hsent := h.sentinel_fold
    (fun y => a.pres (pairSwap y) ≠ 0 ∧ a.lead (pairSwap y) = a.lead (pairSwap d)) hd hper
    (k := a.light d) rfl
  refine or_congr ⟨fun hl => h.sameCycle_of_lead_eq hl,
    fun hc => (Input.lead_eq_of_sameCycle h.ptr hper hc).symm⟩ ⟨fun hlt => ?_, ?_⟩
  · -- The mate of `d` is stored, so `d` itself contributes to the minimum.
    obtain ⟨-, ⟨y, hc, ⟨hmy, hl⟩, hval⟩, -⟩ := hsent.1 ⟨d, SameCycle.refl _ _, hmd, rfl⟩
    exact ⟨y, hc, hmy, (h.sameCycle_of_lead_eq (x := pairSwapFin y) (y := pairSwapFin d) hl).symm,
      lt_of_eq_of_lt hval.symm hlt⟩
  · rintro ⟨y, hc, hmy, hc', hlt⟩
    have hl : a.lead (pairSwap y) = a.lead (pairSwap d) :=
      Input.lead_eq_of_sameCycle h.ptr (x := pairSwapFin d) (y := pairSwapFin y) hperm hc'
    exact ((hsent.1 ⟨y, hc, hmy, hl⟩).2.2 y hc ⟨hmy, hl⟩).trans_lt hlt

private theorem mergedThreshold_eq (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)}
    (hd : a.pres d ≠ 0) (hper : minimalPeriod P d ≤ 2 ^ a.R) :
    mergedThreshold ends σ I (ptOf lv rv d) = decode a.top (a.mthr d) := by
  have hmin : IsLeast ((fun y : Fin (2 * m) => a.thr y) '' {y | P.SameCycle d y}) (a.mthr d) :=
    Input.isLeast_fold h.ptr a.thr hper
  refine le_antisymm ?_ (Finset.le_inf fun i hi => ?_)
  · obtain ⟨y, hc, hy⟩ := hmin.1
    refine (Finset.inf_le
      ((h.stores.mem_mergedList_pt h.merged hd).2 ⟨y, hc, rfl, rfl⟩)).trans_eq ?_
    change σ.threshold (ptOf lv rv y) = decode a.top (a.mthr d)
    rw [h.threshold y ((h.pres_of_sameCycle hc).1 hd)]
    exact congrArg _ hy
  · obtain ⟨e, x⟩ := i
    obtain ⟨y, hc, rfl, rfl⟩ := (h.stores.mem_mergedList_pt h.merged hd).1 hi
    change decode a.top (a.mthr d) ≤ σ.threshold (ptOf lv rv y)
    rw [h.threshold y ((h.pres_of_sameCycle hc).1 hd)]
    exact decode_mono _ (hmin.2 ⟨y, hc, rfl⟩)

private theorem surv_iff (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)} (hd : a.pres d ≠ 0) :
    a.surv d ≠ 0 ↔ Survives ends (a.weight m) σ I (2 ^ a.R) (ptOf lv rv d) := by
  refine Nat.one_ne_zero.ite_ne_right_iff.trans ?_
  rw [h.kept_iff hd]
  refine and_congr_right fun hk => ?_
  have hper := h.period_le hd hk
  have hsent := h.sentinel_fold (fun y => a.red y = 0) hd hper (k := a.least d) rfl
  rw [h.mergedThreshold_eq hd hper]
  constructor
  · rintro ⟨hlt, hlm⟩
    by_cases hex : ∃ y ∈ {y | P.SameCycle d y}, a.red y = 0
    · obtain ⟨-, ⟨y, hc, hr, hval⟩, -⟩ := hsent.1 hex
      have hy : a.pres y ≠ 0 := (h.pres_of_sameCycle hc).1 hd
      exact ⟨(edgeOf y, ptOf lv rv y), (h.stores.mem_cleanedList_pt h.merged hd).2
          ⟨y, hc, (h.red_iff hy ((SameCycle.minimalPeriod_eq hc).ge.trans hper)).1 hr, rfl, rfl⟩,
        (coe_lt_decode (h.wt_lt y hy)).2 (lt_of_eq_of_lt hval.symm hlm)⟩
    · rw [hsent.2 hex] at hlt
      exact absurd hlt (lt_irrefl _)
  · rintro ⟨⟨e, x⟩, hmem, hlt⟩
    obtain ⟨y, hc, hr, rfl, rfl⟩ := (h.stores.mem_cleanedList_pt h.merged hd).1 hmem
    have hy : a.pres y ≠ 0 := (h.pres_of_sameCycle hc).1 hd
    have hr0 := (h.red_iff hy ((SameCycle.minimalPeriod_eq hc).ge.trans hper)).2 hr
    have hlt' : a.wt (y / 2) < a.mthr d := (coe_lt_decode (h.wt_lt y hy)).1 hlt
    obtain ⟨hltN, -, hle⟩ := hsent.1 ⟨y, hc, hr0⟩
    exact ⟨hltN, (hle y hc hr0).trans_lt hlt'⟩

private theorem mem_cleaned_iff (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)}
    (hd : a.pres d ≠ 0) (hper : minimalPeriod P d ≤ 2 ^ a.R) :
    (edgeOf d, ptOf lv rv d) ∈ cleanedList ends (a.weight m) σ I (2 ^ a.R) (ptOf lv rv d) ↔
      a.red d = 0 := by
  rw [mem_cleanedList, h.red_iff hd hper]
  exact and_iff_right ((h.stores.mem_mergedList_pt h.merged hd).2 ⟨d, SameCycle.refl _ _, rfl, rfl⟩)

open scoped Classical in
private theorem rank_eq (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)} (hd : a.pres d ≠ 0)
    (hper : minimalPeriod P d ≤ 2 ^ a.R) :
    a.rank d = #{b ∈ cleanedList ends (a.weight m) σ I (2 ^ a.R) (ptOf lv rv d) |
      a.weight m b.1 < a.weight m (edgeOf d)} := by
  have hset : {y | P.SameCycle d y ∧
      (¬Redundant ends (a.weight m) σ I (2 ^ a.R) (edgeOf y, ptOf lv rv y) ∧
        a.weight m (edgeOf y) < a.weight m (edgeOf d))} =
      {y | P.SameCycle d y ∧ (a.red y = 0 ∧ a.wt (y / 2) < a.wt (d / 2))} := by
    ext y
    exact and_congr_right fun hc => and_congr_left' (h.red_iff ((h.pres_of_sameCycle hc).1 hd)
      ((SameCycle.minimalPeriod_eq hc).ge.trans hper)).symm
  rw [h.stores.card_filter_cleanedList_pt h.merged h.entries (h.loopless_cycle hd) hd,
    hset, Input.rank_eq_ncard h.ptr (hper.trans (Nat.le_succ _))]

private theorem trunc_iff (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)} (hd : a.pres d ≠ 0)
    (hper : minimalPeriod P d ≤ 2 ^ a.R) :
    (edgeOf d, ptOf lv rv d) ∈
        truncatedList ends (a.weight m) σ I (2 ^ a.R) a.cap (ptOf lv rv d) ↔ a.trunc d ≠ 0 := by
  rw [mem_truncatedList, h.mem_cleaned_iff hd hper, ← h.rank_eq hd hper]
  exact Nat.one_ne_zero.ite_ne_right_iff.symm

private theorem newThreshold_eq (h : Setting a ends lv rv σ I f P) {d : Fin (2 * m)}
    (hd : a.pres d ≠ 0) (hper : minimalPeriod P d ≤ 2 ^ a.R) :
    newThreshold ends (a.weight m) σ I (2 ^ a.R) a.cap (ptOf lv rv d) =
      decode a.top (a.nthr d) := by
  have hsent := h.sentinel_fold (fun y => a.red y = 0 ∧ a.trunc y = 0) hd hper (k := a.cut d) rfl
  have hmem (y : Fin (2 * m)) (hc : P.SameCycle d y) :
      (edgeOf y, ptOf lv rv y) ∈ cleanedList ends (a.weight m) σ I (2 ^ a.R) (ptOf lv rv d) ∧
        (edgeOf y, ptOf lv rv y) ∉
          truncatedList ends (a.weight m) σ I (2 ^ a.R) a.cap (ptOf lv rv d) ↔
        a.red y = 0 ∧ a.trunc y = 0 := by
    have hy : a.pres y ≠ 0 := (h.pres_of_sameCycle hc).1 hd
    have hj := (h.merged.sameCycle_iff hd hy).1 hc
    have hpy := (SameCycle.minimalPeriod_eq hc).ge.trans hper
    rw [cleanedList_congr hj, truncatedList_congr hj, h.mem_cleaned_iff hy hpy,
      h.trunc_iff hy hpy, not_not]
  -- Infer the equality instance in the difference from the generic definition of `newThreshold`.
  unfold newThreshold Input.nthr
  rw [(decode_mono a.top).map_min, h.mergedThreshold_eq hd hper]
  congr 1
  refine le_antisymm ?_ (Finset.le_inf fun b hb => ?_)
  · by_cases hex : ∃ y ∈ {y | P.SameCycle d y}, a.red y = 0 ∧ a.trunc y = 0
    · obtain ⟨-, ⟨y, hc, hp, hval⟩, -⟩ := hsent.1 hex
      refine (Finset.inf_le (b := (edgeOf y, ptOf lv rv y))
        ((@Finset.mem_sdiff _ (_)).2 ((hmem y hc).2 hp))).trans_eq ?_
      rw [hval]
      exact (decode_of_lt (h.wt_lt y ((h.pres_of_sameCycle hc).1 hd))).symm
    · rw [hsent.2 hex, decode_of_le le_rfl]
      exact le_top
  · obtain ⟨e, x⟩ := b
    have hcut := (@Finset.mem_sdiff _ (_)).1 hb
    obtain ⟨y, hc, -, rfl, rfl⟩ := (h.stores.mem_cleanedList_pt h.merged hd).1 hcut.1
    have hp := (hmem y hc).1 hcut
    exact (decode_mono _ ((hsent.1 ⟨y, hc, hp⟩).2.2 y hc hp)).trans
      (decode_of_lt (h.wt_lt y ((h.pres_of_sameCycle hc).1 hd))).le

private theorem pres'_iff (h : Setting a ends lv rv σ I f P) (d : Fin (2 * m)) :
    a.pres' d ≠ 0 ↔ a.pres d ≠ 0 ∧
      Survives ends (a.weight m) σ I (2 ^ a.R) (ptOf lv rv d) ∧
      (edgeOf d, ptOf lv rv d) ∈
        truncatedList ends (a.weight m) σ I (2 ^ a.R) a.cap (ptOf lv rv d) ∧
      (a.weight m (edgeOf d) : WithTop ℕ) <
        newThreshold ends (a.weight m) σ I (2 ^ a.R) a.cap (ptOf lv rv d) := by
  refine Nat.one_ne_zero.ite_ne_right_iff.trans (and_congr_right fun hd => ?_)
  rw [h.surv_iff hd]
  refine and_congr_right fun hs => ?_
  have hper := h.period_le hd hs.1
  rw [h.trunc_iff hd hper, h.newThreshold_eq hd hper]
  exact and_congr_right fun _ => (coe_lt_decode (h.wt_lt d hd)).symm

/-- Entries `x` and `y` are in one merged list, and `y` is stored after the phase. -/
private def Linked (a : Input) (P : Perm (Fin (2 * m))) (x y : ℕ) : Prop :=
  ∃ (hx : x < 2 * m) (hy : y < 2 * m), a.pres' y ≠ 0 ∧ P.SameCycle ⟨x, hx⟩ ⟨y, hy⟩

open scoped Classical in
private theorem isCyclicSucc_succ' (h : Setting a ends lv rv σ I f P) :
    ∃ hlt : ∀ d : Fin (2 * m), a.succ' m d < 2 * m,
      IsCyclicSucc (fun d d' : Fin (2 * m) => d = d' ∨ d ∈ {d : Fin (2 * m) | a.pres' d ≠ 0} ∧
        d' ∈ {d : Fin (2 * m) | a.pres' d ≠ 0} ∧ P.SameCycle d d')
        (fun d => (⟨a.succ' m d, hlt d⟩ : Fin (2 * m))) := by
  have hper (d : Fin (2 * m)) (hd' : a.pres' d ≠ 0) : minimalPeriod P d ≤ 2 ^ a.R := by
    obtain ⟨hd, hs, -⟩ := (h.pres'_iff d).1 hd'
    exact h.period_le hd hs.1
  have hup (d : ℕ) (hd : d < 2 * m) (hd' : a.pres' d ≠ 0) :
      IsLeast ((fun x => if d < x ∧ Linked a P d x then x else 2 * m) '' Set.Iio (2 * m))
        (a.up m d) :=
    isLeast_Iio_of_fin (p := fun x => d < x ∧ a.pres' x ≠ 0)
      (Input.isLeast_fold h.ptr (fun x => if d < x ∧ a.pres' x ≠ 0 then x else 2 * m)
        (hper ⟨d, hd⟩ hd'))
      fun x => ⟨fun ⟨hlt, _, _, hpx, hc⟩ => ⟨hc, hlt, hpx⟩,
        fun ⟨hc, hlt, hpx⟩ => ⟨hlt, hd, x.isLt, hpx, hc⟩⟩
  have hwrap (d : ℕ) (hd : d < 2 * m) (hd' : a.pres' d ≠ 0) :
      IsLeast ((fun x => if Linked a P d x then x else 2 * m) '' Set.Iio (2 * m))
        (a.wrap m d) :=
    isLeast_Iio_of_fin (p := fun x => a.pres' x ≠ 0)
      (Input.isLeast_fold h.ptr (fun x => if a.pres' x ≠ 0 then x else 2 * m) (hper ⟨d, hd⟩ hd'))
      fun x => ⟨fun ⟨_, _, hpx, hc⟩ => ⟨hc, hpx⟩, fun ⟨hc, hpx⟩ => ⟨hd, x.isLt, hpx, hc⟩⟩
  have hlt (d : Fin (2 * m)) : a.succ' m d < 2 * m :=
    succOfMinima_lt d.isLt (hwrap d d.isLt) fun hd' =>
      ⟨d, d.isLt, d.isLt, d.isLt, hd', SameCycle.refl _ _⟩
  refine ⟨hlt, ?_⟩
  have hcyc := IsCyclicSucc.of_minima (stored := fun d => a.pres' d ≠ 0) (q := Linked a P)
    (nxt := fun d : Fin (2 * m) => ⟨a.succ' m d, hlt d⟩) hup hwrap fun _ => rfl
  have hS : (fun d d' : Fin (2 * m) => d = d' ∨ a.pres' d ≠ 0 ∧ Linked a P d d') =
      fun d d' => d = d' ∨ d ∈ {d : Fin (2 * m) | a.pres' d ≠ 0} ∧
        d' ∈ {d : Fin (2 * m) | a.pres' d ≠ 0} ∧ P.SameCycle d d' := by
    funext d d'
    exact propext (or_congr_right (and_congr_right fun _ =>
      ⟨fun ⟨_, _, hp, hc⟩ => ⟨hp, hc⟩, fun ⟨hp, hc⟩ => ⟨d.isLt, d'.isLt, hp, hc⟩⟩))
  rwa [hS] at hcyc

end Setting

-- The two entries of an edge are full together.
private theorem full_pairSwap (a : Input) (d : ℕ) : a.full (pairSwap d) ≠ 0 ↔ a.full d ≠ 0 := by
  refine Nat.one_ne_zero.ite_ne_right_iff.trans (Iff.trans ?_ Nat.one_ne_zero.ite_ne_right_iff.symm)
  rw [pairSwap_pairSwap, pairSwap_div_two]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩

private theorem ptr_apply {f : Perm (Fin (2 * m))} (hf : ∀ d, (f d).val = a.succ d)
    (d : Fin (2 * m)) :
    ((f * cross a.full (full_pairSwap a) : Perm (Fin (2 * m))) d).val = a.ptr d := by
  rw [Perm.mul_apply, hf]
  unfold Input.ptr
  by_cases hd : a.full d ≠ 0
  · rw [cross_of_ne hd, ite_eq_left hd]
    rfl
  · rw [cross_of_eq (not_not.1 hd), ite_eq_right hd]

/-- Crossing a pair of stored entries preserves the set of stored entries.
This permutation property holds for every input flag table. -/
theorem Encodes.ptr_perm (h : Encodes a.top a.pres a.succ a.thr ends lv rv σ) :
    ∃ P : Perm (Fin (2 * m)), (∀ d, (P d).val = a.ptr d) ∧
      ∀ d, a.pres (P d) ≠ 0 ↔ a.pres d ≠ 0 := by
  obtain ⟨f, hf, hs⟩ := h.stores
  refine ⟨_, ptr_apply hf, fun d => ?_⟩
  rw [Perm.mul_apply]
  refine (hs.listing.apply_mem_iff _).trans ?_
  by_cases hd : a.full d ≠ 0
  · rw [cross_of_ne hd]
    have hfull := Nat.one_ne_zero.ite_ne_right_iff.1 hd
    exact iff_of_true hfull.2.1 hfull.1
  rw [cross_of_eq (not_not.1 hd)]
  rfl

/-- **A phase on tables.** At stored entries suppose the weight is below `top` and `inI`
correctly flags the incoming edges. Suppose no incoming edge stored at both ends closes a
circuit with the old groups and the other such edges. Then `pres'`, `succ'` and `nthr` encode
the result of the abstract phase. Merged lists longer than `2 ^ R` are dropped.
A surviving list keeps the cleaned entries below its new threshold with fewer than
`cap` strictly lighter cleaned entries. This bounds the size by `cap` when the cleaned
entries have distinct weights. -/
theorem Encodes.step (h : Encodes a.top a.pres a.succ a.thr ends lv rv σ)
    (hends : ∀ j, ends j = s(lv j, rv j))
    (hI : ∀ d : Fin (2 * m), a.pres d ≠ 0 → (a.inI (edgeOf d) ≠ 0 ↔ edgeOf d ∈ I))
    (hwt : ∀ d : Fin (2 * m), a.pres d ≠ 0 → a.wt (edgeOf d) < a.top)
    (forest : ∀ e ∈ full ends σ I, ∀ x y, ends e = s(x, y) →
      ¬Joins ends (σ.group ∪ full ends σ I \ {e}) x y) :
    Encodes a.top a.pres' (a.succ' m) a.nthr ends lv rv
      (Cslib.Algorithms.ChongHanLam.step ends (a.weight m) σ I (2 ^ a.R)
        a.cap) := by
  obtain ⟨f, hf, hs⟩ := h.stores
  have he := isEntries_edgeOf hends
  have hθ : IsCross I edgeOf pairSwapFin {d : Fin (2 * m) | a.pres d ≠ 0}
      (cross a.full (full_pairSwap a)) :=
    ⟨fun {d} hd hmd hId =>
        cross_of_ne (Nat.one_ne_zero.ite_ne_right_iff.2 ⟨hd, hmd, (hI d hd).2 hId⟩),
      fun {d} hn => cross_of_eq (not_not.1 fun hfull : a.full d ≠ 0 =>
        have hf := Nat.one_ne_zero.ite_ne_right_iff.1 hfull
        hn ⟨hf.1, hf.2.1, (hI d hf.1).1 hf.2.2⟩)⟩
  have hset : Setting a ends lv rv σ I f (f * cross a.full (full_pairSwap a)) :=
    ⟨hI, hwt, he, hs, h.loopless, h.threshold, hs.isListing_merged he hθ forest, ptr_apply hf⟩
  obtain ⟨hlt, hcyc⟩ := hset.isCyclicSucc_succ'
  obtain ⟨next', hnext, hs'⟩ := hs.step (w := a.weight m) (hs.finite he) hset.merged
    (D' := {d : Fin (2 * m) | a.pres' d ≠ 0})
    (fun d => (hset.pres'_iff d).trans
      ((and_congr_left' (hs.mem_darts d).symm).trans mem_darts_step.symm)) hcyc
  refine ⟨⟨next', fun d => congrArg Fin.val (congrFun hnext d), hs'⟩, fun d hd' => ?_,
    fun d hd' => h.loopless d ((hset.pres'_iff d).1 hd').1⟩
  obtain ⟨hd, hsv, -⟩ := (hset.pres'_iff d).1 hd'
  exact hset.newThreshold_eq hd (hset.period_le hd hsv.1)

end Cslib.PRAM.ComponentLabeling.ListPhase
