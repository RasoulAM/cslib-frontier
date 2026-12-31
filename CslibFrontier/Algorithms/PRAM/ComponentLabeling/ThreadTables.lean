/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.ChongHanLam.Threads
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ForestLabels
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.PhaseTables
import CslibFrontier.Algorithms.Lean.ChongHanLam.InitialPhase

/-!
# A Chong–Han–Lam thread as tables

Thread `i` of [ChongHanLam2001] initializes its lists in Phase 0 and then runs
`Nat.log 2 i` further phases. Here `run` gives the input tables for each phase. Given the
flags for earlier reports, `encodes_run` proves that the outputs hold the lists of the
thread. `Encodes.mem_output` reads the output of any encoded state. At the last phase,
`Cslib.Algorithms.ChongHanLam.report_eq` identifies this output with the thread's report.
Computing the earlier reports in time for each phase is a separate scheduling problem.

We implement Phase 0 by running the phase code for `R0` rounds of doubling on the full
lists with no incoming edges (`encodes_initial`, `Cslib.Algorithms.ChongHanLam.step_initial`).
For subsequent phases we use `lengthTest c = (c + 1) ^ 2` in place of the paper's `c ^ 2`.
When `c = 2 ^ k - 1` this is `2 ^ (2 * k)`. The change can affect which edges are reported,
but the test still meets the lower bound for Borůvka stages. We use `min (2 * k) R0` rounds.
Clipping at `R0` preserves the length decision because every list has at most `2 * m ≤ 2 ^ R0`
entries.

## Main definitions

* `Cslib.PRAM.ComponentLabeling.ListPhase.run`: the inputs of the phases of a thread.
* `Cslib.PRAM.ComponentLabeling.ListPhase.lengthTest`: the length test of a phase.

## Main results

* `Cslib.PRAM.ComponentLabeling.ListPhase.encodes_initial`: tables for the lists that
  store every edge.
* `Cslib.PRAM.ComponentLabeling.ListPhase.encodes_run`: the tables after phase `j` of
  thread `i` hold its lists.
* `Cslib.PRAM.ComponentLabeling.ListPhase.Encodes.mem_output`: membership in the output of
  an encoded state, read from the two entries of an edge.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §3, §5 and the proof of Lemma 6.1.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase

open Multigraph Equiv Finset Cslib.Algorithms.ChongHanLam

variable {n m : ℕ} {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n} {top : ℕ}
  {pres succ thr : ℕ → ℕ} {σ σ' : State (Fin n) (Fin m) ℕ}

-- Only stored endpoints need to agree on thresholds.
private theorem Encodes.congr (h : Encodes top pres succ thr ends lv rv σ)
    (hd : σ'.darts = σ.darts) (hg : σ'.group = σ.group)
    (ht : ∀ d : Fin (2 * m), pres d ≠ 0 →
      σ'.threshold (ptOf lv rv d) = σ.threshold (ptOf lv rv d)) :
    Encodes top pres succ thr ends lv rv σ' := by
  obtain ⟨next, hnext, hst⟩ := h.stores
  refine ⟨⟨next, hnext, ⟨?_, fun d => ?_, fun hx => ?_⟩⟩, fun d hd' => ?_, h.loopless⟩
  · rw [hg]
    exact hst.listing
  · rw [hd]
    exact hst.mem_darts d
  · rw [hd] at hx
    exact hst.exists_entry hx
  · rw [ht d hd']
    exact h.threshold d hd'

-- A merged list has at most `2 * m` entries.
private theorem Encodes.card_mergedList_le (h : Encodes top pres succ thr ends lv rv σ)
    (I : Set (Fin m)) (u : Fin n) : #(mergedList ends σ I u) ≤ 2 * m := by
  obtain ⟨next, -, hst⟩ := h.stores
  have hsub : mergedList ends σ I u ⊆
      Finset.univ.image fun d : Fin (2 * m) => (edgeOf d, ptOf lv rv d) := fun a ha => by
    obtain ⟨d, hd1, hd2⟩ := hst.exists_entry (e := a.1) (x := a.2) (mem_mergedList.1 ha).1
    exact Finset.mem_image.2 ⟨d, Finset.mem_univ d, Prod.ext hd1 hd2⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq ((Finset.card_univ).trans (Fintype.card_fin _)))

/-- Once a window covers the physical table, increasing its exponent cannot
change the decision on any merged list. -/
theorem Encodes.step_min (h : Encodes top pres succ thr ends lv rv σ)
    {R R₀ c : ℕ} {w : Fin m → ℕ} {I : Set (Fin m)} (size : 2 * m ≤ 2 ^ R₀) :
    Algorithms.ChongHanLam.step ends w σ I (2 ^ min R R₀) c =
      Algorithms.ChongHanLam.step ends w σ I (2 ^ R) c := by
  apply step_congr_test
  intro u
  rcases Nat.le_total R R₀ with le | le
  · rw [Nat.min_eq_left le]
  rw [Nat.min_eq_right le]
  have fits := (h.card_mergedList_le I u).trans size
  exact iff_of_true fits (fits.trans (Nat.pow_le_pow_right (by decide) le))

/-- **Reading the output of a state.** An edge belongs to `output` exactly when one of
its entries is stored with a threshold above its weight. We need the weight bound only
if the edge has a stored entry. -/
theorem Encodes.mem_output {wt : ℕ → ℕ} (h : Encodes top pres succ thr ends lv rv σ)
    {e : Fin m} (hwt : ∀ x, (e, x) ∈ σ.darts → wt e < top) :
    e ∈ output (fun j : Fin m => wt j) σ ↔
      (pres (2 * e) ≠ 0 ∧ wt e < thr (2 * e)) ∨
        (pres (2 * e + 1) ≠ 0 ∧ wt e < thr (2 * e + 1)) := by
  obtain ⟨next, -, hst⟩ := h.stores
  rw [← exists_edgeOf_eq_iff (p := fun d => pres d ≠ 0 ∧ wt e < thr d)]
  constructor
  · rintro ⟨x, hx, hlt⟩
    obtain ⟨d, rfl, rfl⟩ := hst.exists_entry hx
    have hp : pres d ≠ 0 := (hst.mem_darts d).1 hx
    rw [h.threshold d hp] at hlt
    exact ⟨d, rfl, hp, (coe_lt_decode (hwt _ hx)).1 hlt⟩
  · rintro ⟨d, rfl, hp, hlt⟩
    refine ⟨_, (hst.mem_darts d).2 hp, ?_⟩
    rw [h.threshold d hp]
    exact (coe_lt_decode (hwt _ ((hst.mem_darts d).2 hp))).2 hlt

variable {S : Finset (Fin m)} {w : Fin m → ℕ}

-- With `m` edges, `m + 1` cuts nothing from the initial lists.
private theorem card_lighterAt_lt (ends : Fin m → Sym2 (Fin n)) (w : Fin m → ℕ)
    (S : Finset (Fin m)) (x : Fin n) (e : Fin m) : #(lighterAt ends w S x e) < m + 1 :=
  Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))

/-- **The lists storing every edge.** Every entry of an edge of `S` is stored, its
successor is the next entry at its vertex, and no list has a threshold. -/
theorem encodes_initial_of_lt {k : ℕ}
    (hK : ∀ x e, e ∈ S → x ∈ ends e → #(lighterAt ends w S x e) < k)
    {inS left right : ℕ → ℕ} {R : ℕ} (hR : 2 * m ≤ 2 ^ R)
    (hends : ∀ j, ends j = s(lv j, rv j)) (hleft : ∀ j : Fin m, left j = lv j)
    (hright : ∀ j : Fin m, right j = rv j) (hS : ∀ j : Fin m, inS j ≠ 0 ↔ j ∈ S)
    (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) :
    Encodes top (fun d => inS (d / 2)) (ForestLabels.nxt m R left right inS) (fun _ => top)
      ends lv rv (initial ends w S k) := by
  obtain ⟨p, hp, hlist⟩ :=
    ForestLabels.exists_listing_nxt (ends := ends) (mark := inS) hR hleft hright
  have hent := isEntries_edgeOf hends
  refine ⟨⟨p, hp, ⟨?_, fun d => ?_, fun {e x} hx => ?_⟩⟩, fun d _ => ?_, fun d hd heq => ?_⟩
  · rw [group_initial]
    exact hlist
  · rw [mem_darts_initial_of_lt (hK _ _),
      and_iff_left (hent.ends_edge d ▸ Sym2.mem_mk_left _ _)]
    exact (hS ⟨d.val / 2, (edgeOf d).isLt⟩).symm
  · have hxe := (mem_darts_initial.1 hx).2.1
    rw [hends, Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    exacts [(exists_entry lv rv e).1, (exists_entry lv rv e).2]
  · rw [threshold_initial_eq_top (hK _), decode_of_le le_rfl]
  · refine hloop (edgeOf d) ((hS ⟨d.val / 2, (edgeOf d).isLt⟩).1 hd) ?_
    rw [hent.ends_edge d]
    exact Sym2.mk_isDiag_iff.2 heq.symm

/-- A cutoff of `m + 1` suffices to store every edge of `S`. -/
theorem encodes_initial {inS left right : ℕ → ℕ} {R : ℕ} (hR : 2 * m ≤ 2 ^ R)
    (hends : ∀ j, ends j = s(lv j, rv j)) (hleft : ∀ j : Fin m, left j = lv j)
    (hright : ∀ j : Fin m, right j = rv j) (hS : ∀ j : Fin m, inS j ≠ 0 ↔ j ∈ S)
    (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) :
    Encodes top (fun d => inS (d / 2)) (ForestLabels.nxt m R left right inS) (fun _ => top)
      ends lv rv (initial ends w S (m + 1)) :=
  encodes_initial_of_lt (fun x e _ _ => card_lighterAt_lt ends w S x e)
    hR hends hleft hright hS hloop

/-- The inputs to the phases of thread `i`. For Phase 0, run the phase code from `pres0`
and `succ0` with no thresholds or incoming edges, using `R0` rounds. Phase `j + 1` takes the
output of phase `j` and the incoming flags `inI j`. It uses `min (2 * (i / 2 ^ j)) R0` rounds
of doubling to test the length bound. -/
@[expose] def run (m top : ℕ) (wt pres0 succ0 : ℕ → ℕ) (R0 : ℕ) (inI : ℕ → ℕ → ℕ) (i : ℕ) :
    ℕ → Input
  | 0 => ⟨R0, cap i 0, top, wt, pres0, succ0, fun _ => top, fun _ => 0⟩
  | j + 1 => ⟨min (2 * (i / 2 ^ j)) R0, cap i (j + 1), top, wt,
      (run m top wt pres0 succ0 R0 inI i j).pres', (run m top wt pres0 succ0 R0 inI i j).succ' m,
      (run m top wt pres0 succ0 R0 inI i j).nthr, inI j⟩

/-- The length test of a phase, for the length bound `c` of the lists before it: lists
with more than `(c + 1) ^ 2` entries are dropped. The paper has `c ^ 2`. -/
@[expose] def lengthTest (c : ℕ) : ℕ :=
  (c + 1) ^ 2

/-- The length test is at least the test `c ^ 2` of the paper. -/
theorem sq_le_lengthTest (c : ℕ) : c ^ 2 ≤ lengthTest c :=
  Nat.pow_le_pow_left (Nat.le_succ c) 2

/-- **The tables of a thread hold its lists.** Assume distinct weights on the edge
slots and weights below `top` on the input edges `S`. The input has no parallel edges and
the encoding of the full lists rules out loops in `S`. At phase `k + 1`, the flags on `S`
must describe the reports numbered strictly after `reach i k` through `reach i (k + 1)`.
Then the output tables after phase `j` encode the lists of thread `i`. -/
theorem encodes_run {wt pres0 succ0 : ℕ → ℕ} {R0 : ℕ} {inI : ℕ → ℕ → ℕ}
    (hends : ∀ j, ends j = s(lv j, rv j))
    (hw : Function.Injective fun j : Fin m => wt j) (hwt : ∀ e ∈ S, wt e < top)
    (hpar : Set.InjOn ends S) (hR0 : 2 * m ≤ 2 ^ R0)
    (h0 : Encodes top pres0 succ0 (fun _ => top) ends lv rv
      (initial ends (fun j : Fin m => wt j) S (m + 1)))
    {i j : ℕ}
    (hI : ∀ k < j, ∀ e ∈ S, inI k e ≠ 0 ↔
      e ∈ between (report ends (fun j : Fin m => wt j) S lengthTest) (reach i k)
        (reach i (k + 1))) :
    Encodes top (run m top wt pres0 succ0 R0 inI i j).pres'
      ((run m top wt pres0 succ0 R0 inI i j).succ' m) (run m top wt pres0 succ0 R0 inI i j).nthr
      ends lv rv
      (lists ends (fun j : Fin m => wt j) S lengthTest
        (report ends (fun j : Fin m => wt j) S lengthTest) i j) := by
  have hK := card_lighterAt_lt ends (fun j : Fin m => wt j) S
  obtain ⟨_, -, hst⟩ := h0.stores
  -- The lists at the start store every edge, and stored edges are no loops.
  have hloop : ∀ e ∈ S, ¬(ends e).IsDiag := fun e he hdiag => by
    obtain ⟨d, rfl, hpt⟩ := (exists_entry lv rv e).1
    rw [ends_edgeOf hends d, Sym2.mk_isDiag_iff] at hdiag
    refine h0.loopless d
      ((hst.mem_darts d).1 ((mem_darts_initial_of_lt (fun _ _ => hK _ _)).2 ⟨he, ?_⟩))
      hdiag.symm
    rw [hpt, hends]
    exact Sym2.mem_mk_left _ _
  induction j with
  | zero =>
    have hstep := Encodes.step (a := run m top wt pres0 succ0 R0 inI i 0) (I := ∅) h0 hends
      (fun _ _ => iff_of_false (fun h => h rfl) (Set.notMem_empty _))
      (fun d hd => hwt _ (mem_darts_initial.1 ((hst.mem_darts d).2 hd)).1)
      (fun e he => absurd he.1 (Set.notMem_empty e))
    obtain ⟨hd, hg, ht⟩ := step_initial (w := fun j : Fin m => wt j) (k := cap i 0)
      (m := 2 ^ R0) hloop
      (fun _ he _ hf h => congrArg (fun j : Fin m => wt j)
        (hpar (Finset.mem_coe.2 he) (Finset.mem_coe.2 hf) h))
      (fun x e _ _ => hK x e)
      (fun u => (h0.card_mergedList_le ∅ u).trans hR0)
    rw [lists_zero]
    exact hstep.congr hd.symm ((group_initial _).trans hg.symm)
      (fun _ _ => congrFun ht.symm _)
  | succ j ih =>
    have ih := ih fun k hk => hI k (hk.trans j.lt_succ_self)
    have hsq : lengthTest (cap i j) = 2 ^ (2 * (i / 2 ^ j)) := by
      rw [lengthTest, cap_add_one, ← pow_mul, Nat.mul_comm]
    obtain ⟨_, -, hs⟩ := ih.stores
    have hreq := requirements_report hw hloop hpar sq_le_lengthTest i j
    have hmem (d : Fin (2 * m)) (hd : (run m top wt pres0 succ0 R0 inI i j).pres' d ≠ 0) :
        edgeOf d ∈ S := (hreq.external ((hs.mem_darts d).2 hd)).1
    have hf := (isAcyclic_msf _ hw).mono
      (isStaged_report hw hloop hpar sq_le_lengthTest (reach i (j + 1))).subset_msf
    have hstep := Encodes.step (a := run m top wt pres0 succ0 R0 inI i (j + 1)) ih hends
      (fun d hd => hI j j.lt_succ_self _ (hmem d hd)) (fun d hd => hwt _ (hmem d hd))
      fun _ he _ _ hxy => not_joins_of_mem_full_lists hf he hxy
    rw [lists_succ, hsq, ← ih.step_min hR0]
    exact hstep

end Cslib.PRAM.ComponentLabeling.ListPhase
