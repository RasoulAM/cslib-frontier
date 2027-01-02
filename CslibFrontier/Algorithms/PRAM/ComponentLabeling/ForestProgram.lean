/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ForestLinks
public import CslibFrontier.Computability.PRAM.TableAssignment
public import CslibFrontier.Computability.PRAM.TablePacking

/-!
# A CREW program for the lists and labels of a forest

First sort vertex and entry slots by vertex and scatter links in input order. This part
works for arbitrary marks and also builds the original adjacency lists used by the
Chong–Han–Lam threads. The labels can use any subforest of these edges. Cross just its
edges, double pointers on the tours and read a label at each vertex. The links and all
other tables have linear size.

## Main results

* `adjacency_spec` builds the circular lists on a bounded-word CREW PRAM.
* `finish_spec` reuses these lists to label any subforest.
* `program_spec` computes flat labels of the trees, including isolated vertices.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ForestLabels

open Function Multigraph Cslib.FunctionalGraph
open WordRAM (Fits)
open Cslib.ForMathlib.Nat (pairSwap pairSwap_lt_two_mul)

/-- Tables for the adjacency and labelling passes. -/
inductive Name where
  /-- Left endpoints of the input edges. -/
  | left
  /-- Right endpoints of the input edges. -/
  | right
  /-- A nonzero input flag marks an edge. -/
  | mark
  /-- The vertex of each entry. -/
  | vert
  /-- Workspace for the stable sort. -/
  | scratch
  /-- Links on the vertex and entry slots. -/
  | links
  /-- Cyclic successors at each vertex. -/
  | nxt
  /-- Tour pointers, doubled in place. -/
  | ptr
  /-- Tour minima, updated in place. -/
  | lead
  /-- The output label of each vertex. -/
  | label
  deriving DecidableEq

/-- Number of words in each table, including all sorting scratch. -/
@[expose] def size (n m : ℕ) : Name → ℕ
  | .left | .right | .mark => m
  | .vert | .nxt | .ptr | .lead => 2 * m
  | .scratch => Cole.permutationWords (n + 2 * m)
  | .links => n + 2 * m
  | .label => n

variable {n m M w P R : ℕ} {T : Tables (size n m) M} {memory : Memory M w}
  {ρ : Name → ℕ → ℕ}

private def vertexCode (d : ℕ) : TableTerm Name :=
  .get (if d % 2 = 0 then .left else .right) (.lit (d / 2))

private def keyCode (n i : ℕ) : TableTerm Name :=
  if i < n then .lit i
  else .ite (.get .mark (.lit ((i - n) / 2))) (.get .vert (.lit (i - n))) (.lit n)

private def linkCode (n : ℕ) (i : TableTerm Name) : TableTerm Name :=
  .bin .sub (.get .links i) (.lit n)

private def nextCode (n m d : ℕ) : TableTerm Name :=
  let up := linkCode n (.lit (n + d))
  .ite (.get .mark (.lit (d / 2)))
    (.ite (.lt up (.lit (2 * m))) up (linkCode n (.get .vert (.lit d)))) (.lit d)

private def tourCode (d : ℕ) : TableTerm Name :=
  .ite (.get .mark (.lit (d / 2))) (.get .nxt (.lit (pairSwap d))) (.get .nxt (.lit d))

private def labelCode (n m v : ℕ) : TableTerm Name :=
  let first := linkCode n (.lit v)
  .ite (.lt first (.lit (2 * m))) (.get .vert (.get .lead first)) (.lit v)

private def link (T : Tables (size n m) M) : Program P :=
  Cole.linkProgram (n := n + 2 * m) (T.block .scratch) (T.block .links)
    (fun i => (keyCode n i).compile fun a => (T.block a).base) n

/-- Compute the vertex of every entry and its cyclic successor among the marked entries.
The program is independent of the input edges and marks. -/
def adjacency (T : Tables (size n m) M) : Program P :=
  (T.assign .vert vertexCode).seq ((link T).seq (T.assign .nxt (nextCode n m)))

/-- Cost of the adjacency pass including its initial and final writes. -/
@[expose] def adjacencyLimit (n m M : ℕ) : Usage :=
  (Tables.assignLimit (2 * m) M 2 2).thenDo
    ((Cole.linkLimit (n + 2 * m) M 5 2).thenDo (Tables.assignLimit (2 * m) M 17 2))

/-- The tables written by the adjacency pass. -/
@[expose] def adjacencyCells (T : Tables (size n m) M) : Set (Fin M) :=
  Set.range (T.block .vert).cell ∪
    ((Set.range (T.block .scratch).cell ∪ Set.range (T.block .links).cell) ∪
      Set.range (T.block .nxt).cell)

private theorem vertex_spec (fit : Fits w (n + 2 * m)) (d : ℕ) (hd : d < 2 * m) :
    (vertexCode d).Safe (size n m) w ρ ∧
    (vertexCode d).den ρ = vert (ρ .left) (ρ .right) d ∧
    (vertexCode d).steps ≤ 2 ∧ (vertexCode d).registers ≤ 2 := by
  have h : d / 2 < m := by omega
  have hi := fit.of_le (show d / 2 ≤ n + 2 * m by omega)
  unfold vertexCode vert
  split <;> exact ⟨⟨hi, h⟩, rfl, le_rfl, le_rfl⟩

private theorem key_spec (h : T.Holds ρ memory) (width : M ≤ 2 ^ w)
    (fit : Fits w (n + 2 * m)) (hv : ρ .vert = vert (ρ .left) (ρ .right))
    (i : Fin (n + 2 * m)) :
    Evaluates memory ((keyCode n i).compile fun a => (T.block a).base)
      (slotKey n (ρ .left) (ρ .right) (ρ .mark) i) 5 2 := by
  have hi := i.isLt
  have safe : (keyCode n i).Safe (size n m) w ρ := by
    unfold keyCode
    split
    · exact fit.of_le hi.le
    refine ⟨⟨fit.of_le (by omega : (i.val - n) / 2 ≤ n + 2 * m), ?_⟩, ?_⟩
    · change (i.val - n) / 2 < m
      omega
    · split
      · exact fit.of_le (Nat.le_add_right _ _)
      · exact ⟨fit.of_le (by omega : i.val - n ≤ n + 2 * m),
          show i.val - n < 2 * m by omega⟩
  have eq : (keyCode n i).den ρ = slotKey n (ρ .left) (ρ .right) (ρ .mark) i := by
    unfold keyCode slotKey
    split
    · rfl
    · simp only [TableTerm.den, hv, ne_eq, ite_not]
  rw [← eq]
  apply (h.evaluates width safe).mono <;> unfold keyCode <;> split <;>
    simp only [TableTerm.steps, TableTerm.registers] <;> decide

private theorem link_safe (h : T.Holds ρ memory) (fit : Fits w (n + 2 * m))
    {j : TableTerm Name} (safe : j.Safe (size n m) w ρ) (lt : j.den ρ < n + 2 * m) :
    (linkCode n j).Safe (size n m) w ρ := by
  have bound : Fits w (ρ .links (j.den ρ)) := by
    rw [← show _ = ρ .links (j.den ρ) from h .links ⟨_, lt⟩]
    exact Subtype.property _
  exact ⟨⟨safe, lt⟩, fit.of_le (Nat.le_add_right _ _), bound.of_le (Nat.sub_le _ _)⟩

private theorem next_spec (h : T.Holds ρ memory) (fit : Fits w (n + 2 * m))
    (hv : ρ .vert = vert (ρ .left) (ρ .right))
    (bound : ∀ d < 2 * m, vert (ρ .left) (ρ .right) d < n)
    (hl : Links n m (ρ .left) (ρ .right) (ρ .mark) (ρ .links))
    (hr : 2 * m ≤ 2 ^ R) (d : ℕ) (hd : d < 2 * m) :
    (nextCode n m d).Safe (size n m) w ρ ∧
    (nextCode n m d).den ρ = nxt m R (ρ .left) (ρ .right) (ρ .mark) d ∧
    (nextCode n m d).steps ≤ 17 ∧ (nextCode n m d).registers ≤ 2 := by
  have hfd := fit.of_le (by omega : d ≤ n + 2 * m)
  have hup := link_safe (j := .lit (n + d)) h fit
    (fit.of_le (by omega : n + d ≤ n + 2 * m)) (Nat.add_lt_add_left hd n)
  have hw := link_safe (j := .get .vert (.lit d)) h fit ⟨hfd, hd⟩
    (show ρ .vert d < n + 2 * m by rw [hv]; exact (bound d hd).trans_le (Nat.le_add_right _ _))
  refine ⟨⟨⟨fit.of_le (by omega : d / 2 ≤ n + 2 * m), show d / 2 < m by omega⟩, ?_⟩, ?_,
    le_rfl, le_rfl⟩
  · split
    · exact hfd
    refine ⟨⟨hup, fit.of_le (Nat.le_add_left _ _)⟩, ?_⟩
    split
    exacts [hw, hup]
  · rw [nxt_eq_of_links hl hr hd (fun _ => bound d hd)]
    simp only [nextCode, linkCode, TableTerm.den, WordRAM.BinOp.eval, hv, ne_eq, ite_not]
    by_cases hup' : ρ .links (n + d) - n < 2 * m <;> simp [hup']

private theorem link_spec (h : T.Holds ρ memory) (fit : Fits w (n + 2 * m))
    (workers : 7 * Cole.bankSize (Nat.clog 2 (n + 2 * m)) ≤ P) (width : M ≤ 2 ^ w)
    (pack : n * Cole.padded (n + 2 * m) + Cole.padded (n + 2 * m) ≤ 2 ^ w)
    (hv : ρ .vert = vert (ρ .left) (ρ .right))
    (bound : ∀ d < 2 * m, vert (ρ .left) (ρ .right) d < n) :
    (link T : Program P).FramedSpec .crew memory
      (Set.range (T.block .scratch).cell ∪ Set.range (T.block .links).cell)
      (Cole.linkLimit (n + 2 * m) M 5 2)
      (fun after => ∃ s l, T.Holds (update (update ρ .scratch s) .links l) after ∧
        Links n m (ρ .left) (ρ .right) (ρ .mark) l) := by
  have hb (j : Fin (n + 2 * m)) : slotKey n (ρ .left) (ρ .right) (ρ .mark) j ≤ n := by
    unfold slotKey
    split_ifs <;> first | omega | exact (bound _ (by omega)).le
  refine (Cole.linkProgram_spec _ _ _ workers width pack hb 5 2
    (key_spec h width fit hv)).withFrame.map ?_
  rintro out ⟨frame, post⟩
  have ha := T.holds_read out
  refine ⟨_, _, h.update₂ (a := .scratch) (b := .links)
    (f := T.read out .scratch) (g := T.read out .links) frame (ha _) (ha _),
    fun i => ?_⟩
  exact (ha .links i).symm.trans (post i)

private theorem lanes_le (workers : 7 * Cole.bankSize (Nat.clog 2 (n + 2 * m)) ≤ P) :
    n ≤ P ∧ 2 * m ≤ P ∧ 2 * m + 2 * m ≤ P := by
  have := Cole.fieldLanes (n := n + 2 * m) (f := 2) workers (by decide)
  omega

/-- Sort and link any marked edge set. In particular no acyclicity assumption is made here.
Both inputs and the array of entry vertices remain available. -/
theorem adjacency_spec (h : T.Holds ρ memory)
    (workers : 7 * Cole.bankSize (Nat.clog 2 (n + 2 * m)) ≤ P) (width : M ≤ 2 ^ w)
    (pack : n * Cole.padded (n + 2 * m) + Cole.padded (n + 2 * m) ≤ 2 ^ w)
    (hr : 2 * m ≤ 2 ^ R) (bound : ∀ d < 2 * m, vert (ρ .left) (ρ .right) d < n) :
    (adjacency T : Program P).FramedSpec .crew memory (adjacencyCells T)
      (adjacencyLimit n m M)
      (fun after => ∃ σ, T.Holds σ after ∧
        σ .left = ρ .left ∧ σ .right = ρ .right ∧ σ .mark = ρ .mark ∧
        σ .vert = vert (ρ .left) (ρ .right) ∧
        Links n m (ρ .left) (ρ .right) (ρ .mark) (σ .links) ∧
        σ .nxt = nxt m R (ρ .left) (ρ .right) (ρ .mark)) := by
  have fit := (Cole.padded_fits (n := n + 2 * m) (T.block .scratch) width).of_le
    (Nat.le_pow_clog Nat.one_lt_two _)
  have lanes := (lanes_le workers).2.1
  refine (Tables.assign_spec (a := Name.vert) h lanes width
    (vertex_spec (ρ := ρ) fit) .crew).seq ?_
  intro mid hv
  refine (link_spec hv fit workers width pack rfl bound).seq ?_
  rintro mem ⟨s, l, hs, hlinks⟩
  refine (Tables.assign_spec (a := Name.nxt) hs lanes width
    (next_spec hs fit rfl bound hlinks hr) .crew).map ?_
  exact fun _ done => ⟨_, done, rfl, rfl, rfl, rfl, hlinks, rfl⟩

private theorem tour_spec {stored : ℕ → ℕ} (fit : Fits w (n + 2 * m))
    (hr : 2 * m ≤ 2 ^ R)
    (hn : ρ .nxt = nxt m R (ρ .left) (ρ .right) stored) (d : ℕ) (hd : d < 2 * m) :
    (tourCode d).Safe (size n m) w ρ ∧
    (tourCode d).den ρ = ptr m R (ρ .left) (ρ .right) stored (ρ .mark) d ∧
    (tourCode d).steps ≤ 5 ∧ (tourCode d).registers ≤ 2 := by
  have hm := pairSwap_lt_two_mul hd
  refine ⟨⟨⟨fit.of_le (by omega : d / 2 ≤ n + 2 * m), show d / 2 < m by omega⟩, ?_⟩, ?_,
    le_rfl, le_rfl⟩
  · split
    · exact ⟨fit.of_le (by omega : d ≤ n + 2 * m), hd⟩
    · exact ⟨fit.of_le (by omega : pairSwap d ≤ n + 2 * m), hm⟩
  · by_cases hx : ρ .mark (d / 2) = 0 <;>
      simp [tourCode, TableTerm.den, hn, ptr, nxt_lt hr hm, nxt_lt hr hd, hx]

private theorem lead_lt {left right mark chosen : ℕ → ℕ} {d : ℕ} (hd : d < 2 * m) :
    lead m R left right mark chosen d < 2 * m := by
  let p := ptr m R left right mark chosen
  have h : lead m R left right mark chosen d ≤ p d :=
    (Doubling.isLeast_window_min p p R d).2 ⟨0, Nat.two_pow_pos _, rfl⟩
  exact h.trans_lt (ptr_lt hd)

private theorem readout_spec (h : T.Holds ρ memory) (fit : Fits w (n + 2 * m))
    (hlead : ∀ d < 2 * m, ρ .lead d < 2 * m) (v : ℕ) (hv : v < n) :
    (labelCode n m v).Safe (size n m) w ρ ∧
    (labelCode n m v).den ρ =
      (if ρ .links v - n < 2 * m then ρ .vert (ρ .lead (ρ .links v - n)) else v) ∧
    (labelCode n m v).steps ≤ 17 ∧ (labelCode n m v).registers ≤ 2 := by
  have hfv := fit.of_le (by omega : v ≤ n + 2 * m)
  have first := link_safe (j := .lit v) h fit hfv (show v < n + 2 * m by omega)
  refine ⟨⟨⟨first, fit.of_le (Nat.le_add_left _ _)⟩, ?_⟩, ?_, le_rfl, le_rfl⟩
  · simp only [linkCode, TableTerm.den, WordRAM.BinOp.eval]
    split
    · rename_i lt
      rw [ite_eq_right one_ne_zero]
      exact ⟨⟨first, lt⟩, hlead _ lt⟩
    · exact hfv
  · by_cases lt : ρ .links v - n < 2 * m <;>
      simp [labelCode, linkCode, TableTerm.den, lt]

/-- From existing adjacency lists, tour a marked subforest and read its labels. -/
def finish (T : Tables (size n m) M) (R : ℕ) : Program P :=
  (T.assign .ptr tourCode).seq
    ((T.assign .lead (fun d => .get .ptr (.lit d))).seq
      ((T.minima .lead .ptr R).seq (T.assign .label (labelCode n m))))

/-- Only the tour pointers, leaders and labels change during the final pass. -/
@[expose] def finishCells (T : Tables (size n m) M) : Set (Fin M) :=
  (Set.range (T.block .lead).cell ∪ Set.range (T.block .ptr).cell) ∪
    Set.range (T.block .label).cell

/-- Costs of pointer initialization, doubling and output. -/
@[expose] def finishLimit (n m M R : ℕ) : Usage :=
  (Tables.assignLimit (2 * m) M 5 2).thenDo
    ((Tables.assignLimit (2 * m) M 2 2).thenDo
      ((Tables.minLimit (2 * m) M R).thenDo (Tables.assignLimit n M 17 2)))

/-- Reuse the links and cyclic successors of `stored`. The current marks need only
select a forest contained in those lists. -/
theorem finish_spec (h : T.Holds ρ memory)
    (ln : n ≤ P) (ld : 2 * m + 2 * m ≤ P) (width : M ≤ 2 ^ w)
    (hr : 2 * m ≤ 2 ^ R) {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
    {F : Set (Fin m)} (hends : ∀ j, ends j = s(lv j, rv j))
    (hl : ∀ j : Fin m, ρ .left j = lv j) (hr' : ∀ j : Fin m, ρ .right j = rv j)
    (hm : ∀ j : Fin m, ρ .mark j ≠ 0 ↔ j ∈ F) (forest : IsAcyclic ends F)
    {stored : ℕ → ℕ} (sub : ∀ j ∈ F, stored j ≠ 0) (hv : ρ .vert = vert (ρ .left) (ρ .right))
    (hlinks : Links n m (ρ .left) (ρ .right) stored (ρ .links))
    (hn : ρ .nxt = nxt m R (ρ .left) (ρ .right) stored) :
    (finish T R : Program P).FramedSpec .crew memory (finishCells T) (finishLimit n m M R)
      (fun out => ∃ lab : Fin n → Fin n, (∀ v, (out ((T.block .label).cell v)).val = lab v) ∧
        (∀ v, lab (lab v) = lab v) ∧ ∀ v v', lab v = lab v' ↔ Joins ends F v v') := by
  have fit := (Cole.padded_fits (n := n + 2 * m) (T.block .scratch) width).of_le
    (Nat.le_pow_clog Nat.one_lt_two _)
  have lm : 2 * m ≤ P := (Nat.le_add_right _ _).trans ld
  refine (Tables.assign_spec (a := Name.ptr) h lm width (tour_spec fit hr hn) .crew).seqWithin
    (Set.subset_union_right.trans Set.subset_union_left) ?_
  intro s hp
  let p := ptr m R (ρ .left) (ρ .right) stored (ρ .mark)
  have copy (d : ℕ) (hd : d < 2 * m) :
      let t := TableTerm.get Name.ptr (.lit d)
      let τ := update ρ Name.ptr p
      t.Safe (size n m) w τ ∧ t.den τ = p d ∧ t.steps ≤ 2 ∧ t.registers ≤ 2 :=
    ⟨⟨fit.of_le (by omega), hd⟩, rfl, le_rfl, le_rfl⟩
  refine (Tables.assign_spec (a := Name.lead) hp lm width copy .crew).seqWithin
    (Set.subset_union_left.trans Set.subset_union_left) ?_
  intro s' init
  have closed (d : ℕ) (hd : d < 2 * m) : p d < 2 * m := ptr_lt hd
  refine (Tables.min_spec (a := Name.lead) (b := Name.ptr) init (by decide)
    rfl rfl ld width closed R .crew).seq ?_
  · intro s'' jumped
    refine (Tables.assign_spec (a := Name.label) jumped ln width
      (readout_spec jumped fit (fun _ hd => lead_lt hd)) .crew).map ?_
    obtain ⟨lab, heq, flat, same⟩ := label_spec hr hends hl hr' hm sub forest
    intro out done
    refine ⟨lab, fun v => (done .label v).trans ?_, flat, same⟩
    have eq := label_eq_of_links (chosen := ρ .mark) hlinks hr v
    conv_rhs at eq => rw [← hv]
    exact eq.symm.trans (heq v)

/-- Build the adjacency lists of the marked forest and label its trees. -/
def program (T : Tables (size n m) M) (R : ℕ) : Program P :=
  (adjacency T).seq (finish T R)

/-- All writes of the labelling program. The input cells lie outside the frame. -/
@[expose] def cells (T : Tables (size n m) M) : Set (Fin M) :=
  adjacencyCells T ∪ finishCells T

/-- Total cost including the sort. -/
@[expose] def limit (n m M R : ℕ) : Usage :=
  (adjacencyLimit n m M).thenDo (finishLimit n m M R)

/-- **CREW labelling of a forest.** In one run from arbitrary scratch contents, compute
idempotent representatives that agree exactly for vertices connected by marked edges. -/
theorem program_spec (h : T.Holds ρ memory)
    (workers : 7 * Cole.bankSize (Nat.clog 2 (n + 2 * m)) ≤ P) (width : M ≤ 2 ^ w)
    (pack : n * Cole.padded (n + 2 * m) + Cole.padded (n + 2 * m) ≤ 2 ^ w)
    (hr : 2 * m ≤ 2 ^ R) {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
    {F : Set (Fin m)} (hends : ∀ j, ends j = s(lv j, rv j))
    (hl : ∀ j : Fin m, ρ .left j = lv j) (hr' : ∀ j : Fin m, ρ .right j = rv j)
    (hm : ∀ j : Fin m, ρ .mark j ≠ 0 ↔ j ∈ F) (forest : IsAcyclic ends F) :
    (program T R : Program P).FramedSpec .crew memory (cells T) (limit n m M R)
      (fun out => ∃ lab : Fin n → Fin n, (∀ v, (out ((T.block .label).cell v)).val = lab v) ∧
        (∀ v, lab (lab v) = lab v) ∧ ∀ v v', lab v = lab v' ↔ Joins ends F v v') := by
  have bound (d : ℕ) (hd : d < 2 * m) : vert (ρ .left) (ρ .right) d < n :=
    (vert_eq hl hr' ⟨d, hd⟩).trans_lt (Fin.isLt _)
  refine (adjacency_spec h workers width pack hr bound).seq ?_
  rintro mem ⟨σ, hs, hleft, hright, hmark, hv, hlinks, hn⟩
  rw [← hleft, ← hright, ← hmark] at hn hlinks
  rw [← hleft, ← hright] at hv
  rw [← hleft] at hl
  rw [← hright] at hr'
  rw [← hmark] at hm
  obtain ⟨ln, _, ld⟩ := lanes_le workers
  exact finish_spec hs ln ld width hr hends hl hr' hm forest (fun j hj => (hm j).2 hj) hv hlinks hn

/-- Exact time budget. Choosing `R = Nat.clog 2 (n + 2 * m)` gives logarithmic time. -/
theorem limit_time (n m M R : ℕ) :
    (limit n m M R).time = 104 + 13014 * Nat.clog 2 (n + 2 * m) + 17 * R := by
  simp only [limit, adjacencyLimit, finishLimit, Tables.assignLimit, Tables.minLimit,
    Cole.linkLimit, Usage.thenDo, Cole.permutationLimit_time]
  omega

/-- Linear auxiliary storage over the shared memory, including the register peak of the sort. -/
theorem limit_space (n m M R : ℕ) :
    (limit n m M R).liveWords ≤ M + 112 * Cole.padded (n + 2 * m) := by
  have hp : n + 2 * m ≤ Cole.padded (n + 2 * m) := Nat.le_pow_clog Nat.one_lt_two _
  have hl := Cole.permutationLimit_space (n + 2 * m) M 5 2
    (extra := 112 * Cole.padded (n + 2 * m)) (by omega) (by
      rw [Cole.bankSize, Nat.pow_succ]
      change 56 * (Cole.padded _ * 2) ≤ _
      omega)
  simp only [limit, adjacencyLimit, finishLimit, Tables.assignLimit, Tables.minLimit,
    Cole.linkLimit, Usage.thenDo, max_le_iff]
  omega

/-- Input columns, followed by the labels and the scratch tables. -/
@[expose] def names : List Name :=
  [.left, .right, .mark, .label, .vert, .scratch, .links, .nxt, .ptr, .lead]

/-- The list specifies all table locations. -/
theorem mem_names (a : Name) : a ∈ names := by
  cases a <;> decide

/-- Total shared storage, including endpoints, marks and output labels. -/
theorem sum_size (n m : ℕ) : (names.map (size n m)).sum =
    2 * n + 13 * m + 16 * Cole.padded (n + 2 * m) := by
  simp only [names, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size,
    Cole.permutationWords_eq]
  omega

/-- A packed layout using at most 23 padded arrays, with the input at the start. -/
@[expose] def packed (n m : ℕ) : Tables (size n m) (23 * Cole.padded (n + 2 * m)) :=
  Tables.packed _ mem_names ⟨0, by
    have hp : n + 2 * m ≤ Cole.padded (n + 2 * m) := Nat.le_pow_clog Nat.one_lt_two _
    rw [sum_size]
    omega⟩

/-- For every size, 14 processors per padded slot and logarithmic word width suffice.
The bound includes all input and output, and permits even an empty graph. -/
theorem packed_spec (n m : ℕ) (memory : Memory (23 * Cole.padded (n + 2 * m))
    (5 + 2 * Nat.clog 2 (n + 2 * m))) {ends : Fin m → Sym2 (Fin n)}
    {lv rv : Fin m → Fin n} {F : Set (Fin m)} (hends : ∀ j, ends j = s(lv j, rv j))
    (hl : ∀ j : Fin m, (memory (((packed n m).block .left).cell j)).val = lv j)
    (hr : ∀ j : Fin m, (memory (((packed n m).block .right).cell j)).val = rv j)
    (hm : ∀ j : Fin m, (memory (((packed n m).block .mark).cell j)).val ≠ 0 ↔ j ∈ F)
    (forest : IsAcyclic ends F) :
    let q := Cole.padded (n + 2 * m)
    let r := Nat.clog 2 (n + 2 * m)
    ∃ out, (program (packed n m) r : Program (14 * q)).run .crew memory = some out ∧
      out.usage.time ≤ 104 + 13031 * r ∧ out.usage.work ≤ 14 * q * out.usage.time ∧
      out.usage.liveWords ≤ 135 * q ∧
      ∃ lab : Fin n → Fin n, (∀ v, (out.memory (((packed n m).block .label).cell v)).val = lab v) ∧
        (∀ v, lab (lab v) = lab v) ∧ ∀ v v', lab v = lab v' ↔ Joins ends F v v' := by
  intro q r
  have fit : n + 2 * m ≤ q := Nat.le_pow_clog Nat.one_lt_two _
  have pos : 0 < q := Nat.two_pow_pos _
  have scale : 2 ^ (5 + 2 * r) = 32 * (q * q) := by
    rw [Nat.pow_add, Nat.mul_comm 2 r, Nat.pow_mul, sq]
  have wide := Nat.mul_le_mul_left q (show 1 ≤ q from pos)
  rw [Nat.mul_one] at wide
  have cap := Nat.mul_le_mul_right q (show n ≤ q by omega)
  have lanes : 7 * Cole.bankSize r ≤ 14 * q := by
    rw [Cole.bankSize, Nat.pow_succ]
    change 7 * (q * 2) ≤ _
    omega
  have h := (packed n m).holds_read memory
  obtain ⟨out, ran, -, cost, lab⟩ := program_spec h lanes (by rw [scale]; omega)
    (by rw [scale]; change n * q + q ≤ _; omega)
    (show 2 * m ≤ 2 ^ r from (Nat.le_add_left _ _).trans fit)
    hends (fun j => (h .left j).symm.trans (hl j)) (fun j => (h .right j).symm.trans (hr j))
    (F := F) (fun j => by rw [← show _ = _ from h .mark j]; exact hm j) forest
  have ht := cost.1.trans_eq (limit_time _ _ _ _)
  have hs := cost.2.2.trans (limit_space _ _ _ _)
  have hw := (Program.work_bounds ran).2
  rw [max_eq_right (by omega : 1 ≤ 14 * q)] at hw
  exact ⟨out, ran, by omega, hw, by omega, lab⟩

end Cslib.PRAM.ComponentLabeling.ForestLabels
