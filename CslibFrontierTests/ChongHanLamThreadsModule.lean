/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ChongHanLam.Packed
import CslibFrontier.Algorithms.PRAM.MinimumSpanningForest
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ThreadTables
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle

/-! Clients of the Chong–Han–Lam threads, of the merging of circular lists, of the lists
of a thread stored as circular lists, of the cyclic successor, of a phase on tables, and
of the tables of a thread, under module encapsulation. The last two examples exercise
the packed multigraph and incremental labeling machines. -/

set_option linter.privateModule false

open Cslib.Algorithms.ChongHanLam Cslib.Multigraph Equiv

-- The schedule evaluates: thread 4 has received two reports after its first phase, and
-- the lists of thread 2 have at most one entry then.
example : reach 4 1 = 2 := by decide

example : cap 2 1 = 1 := by decide

-- A single report suffices when preprocessing leaves at most one usable edge,
-- whether there are many parallel records or many isolated vertices.
example : Dyadic.height 2 1000 = 0 ∧ Dyadic.height 1000 1 = 0 := by decide

-- At four vertices the root can hold all three neighbors. At five it needs
-- a larger capacity if four edges are present.
example : Dyadic.height 4 4 = 1 ∧ Dyadic.height 5 4 = 2 := by decide

-- A phase of a thread unfolds to one step on the lists before it.
example {V E W : Type*} [LinearOrder W] (ends : E → Sym2 V) (w : E → W) (S : Finset E)
    (bound : ℕ → ℕ) (B : ℕ → Set E) (i : ℕ) :
    lists ends w S bound B i 1 =
      step ends w (initial ends w S (cap i 0)) (between B (reach i 0) (reach i 1))
        (bound (cap i 0)) (cap i 1) := by
  rw [lists_succ, lists_zero]

-- The paper's length test, `c ^ 2`, is an instance of the forest theorem.
example {V E W : Type*} [LinearOrder W] [Finite V] (ends : E → Sym2 V) (w : E → W)
    (S : Finset E) (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) {n : ℕ} (hn : Nat.card V < 2 ^ (n + 1)) :
    upTo (report ends w S (· ^ 2)) n = msf ends w S :=
  upTo_report_eq_msf hw hloop hpar (fun _ => le_rfl) hn

/-- Two vertices with one edge between them. -/
private abbrev twoEnds : Unit → Sym2 Bool := fun _ => s(false, true)

-- One entry at each vertex: for no edges, each entry is a list of its own.
private theorem listing₀ : IsListing twoEnds ∅ (id : Bool → Bool) Set.univ 1 :=
  ⟨fun _ => Iff.rfl, fun _ _ => by rw [Perm.sameCycle_one, joins_empty_iff]; rfl⟩

-- Exchanging the successors of the two entries gives the single list for the edge.
example : IsListing twoEnds {()} (id : Bool → Bool) Set.univ (swap false true) := by
  simpa using listing₀.mul_swap (a := false) (b := true)
    ((1 : Perm Bool).injective.mem_periodicPts _) (Set.mem_univ _) (Set.mem_univ _)
    (e := ()) rfl (by simp)

-- The hypotheses of the forest theorem can be met: the same merge for the forest `{()}`.
example : IsListing twoEnds (∅ ∪ {()}) (id : Bool → Bool) Set.univ (1 * swap false true) :=
  listing₀.mul (θ := swap false true) (edge := fun _ => ()) (T := {()}) Set.finite_univ
    (fun d _ => ⟨Set.mem_univ d, rfl, by cases d <;> simp [twoEnds, Sym2.eq_swap]⟩)
    (fun d d' _ _ _ => by cases d <;> cases d' <;> simp)
    (fun _ _ => ⟨false, by simp, rfl⟩)
    (fun _ _ x y hxy => by
      have hne : x ≠ y := by rintro rfl; simp [twoEnds] at hxy
      simpa using hne)

/-- A path `0 – 1 – 2`: the edge `false` joins `0` and `1`, the edge `true` joins `1` and `2`. -/
private abbrev pathEnds : Bool → Sym2 (Fin 3) := fun e => if e then s(1, 2) else s(0, 1)

/-- The entry `(e, side)` is the end of the edge `e` at its first or its second vertex. -/
private abbrev pathPt : Bool × Bool → Fin 3 := fun d =>
  if d.1 then (if d.2 then 2 else 1) else (if d.2 then 1 else 0)

/-- The middle vertex has two entries, which are each other's successors. -/
private abbrev pathNext : Perm (Bool × Bool) := swap (false, true) (true, false)

/-- Every entry is sent to the other end of its edge. -/
private abbrev pathMate : Perm (Bool × Bool) :=
  swap (false, false) (false, true) * swap (true, false) (true, true)

-- The lists of the three vertices, before any merge.
private theorem pathListing : IsListing pathEnds ∅ pathPt Set.univ pathNext := by
  refine ⟨fun _ => Iff.rfl, fun {d d'} hd hd' => ?_⟩
  clear hd hd'
  rw [joins_empty_iff]
  refine ⟨Cslib.ForMathlib.Equiv.Perm.apply_eq_of_sameCycle (f := pathPt) (by decide), ?_⟩
  revert d d'
  have hstep (d : Bool × Bool) : pathNext.SameCycle d (pathNext d) :=
    Perm.sameCycle_apply_right.2 .rfl
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;>
    first | exact .rfl | exact hstep _ | exact absurd h (by decide)

/-- The lists of the path as a state of a thread: every edge is stored at both ends. -/
private abbrev pathState : State (Fin 3) Bool ℕ where
  darts := Finset.univ.image fun d : Bool × Bool => (d.1, pathPt d)
  group := ∅
  live := Set.univ
  threshold := fun _ => ⊤

private theorem pathEntries : IsEntries pathEnds Prod.fst pathPt pathMate :=
  ⟨by decide, by decide, by decide⟩

private theorem pathStores : Stores pathEnds pathState Prod.fst pathPt Set.univ pathNext :=
  ⟨pathListing, fun d => iff_of_true (Finset.mem_image_of_mem _ (Finset.mem_univ d)) trivial,
    fun h => by
      obtain ⟨d, -, hd⟩ := Finset.mem_image.1 h
      exact ⟨d, congrArg Prod.fst hd, congrArg Prod.snd hd⟩⟩

private theorem pathCross : IsCross Set.univ Prod.fst pathMate Set.univ pathMate :=
  ⟨fun _ _ _ => rfl, fun h => absurd ⟨trivial, trivial, trivial⟩ h⟩

-- The hypotheses of `Stores.isListing_merged` can be met. Two exchanges at once give the
-- lists of the merged groups; both edges of the path are merged, and the second exchange
-- joins a list that the first has already merged.
example : IsListing pathEnds (merged pathEnds pathState Set.univ) pathPt Set.univ
    (pathNext * pathMate) := by
  have hfull : full pathEnds pathState Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun e =>
      (mem_full_iff (p := pathPt (e, false)) (q := pathPt (e, true)) (by cases e <;> rfl)).2
        ⟨trivial, Finset.mem_image_of_mem _ (Finset.mem_univ (e, false)),
          Finset.mem_image_of_mem _ (Finset.mem_univ (e, true))⟩
  refine pathStores.isListing_merged pathEntries pathCross fun e he x y hxy => ?_
  have hset : (pathState.group ∪ full pathEnds pathState Set.univ \ {e} : Set Bool) =
      insert (!e) ∅ := by
    rw [hfull]
    ext b
    cases b <;> cases e <;> simp
  rw [hset, joins_insert_iff]
  simp only [joins_empty_iff]
  clear hset he hfull
  revert e x y
  decide

-- The cyclic successor within the classes of equal parity on `Fin 4` is `x ↦ x + 2`; it is
-- a permutation whose cycles are the two classes.
example : ∃ σ : Perm (Fin 4), ⇑σ = (· + 2) ∧
    ∀ x y, σ.SameCycle x y ↔ x.val % 2 = y.val % 2 :=
  Cslib.ForMathlib.Equiv.Perm.CycleOrder.IsCyclicSucc.exists_perm
    (S := fun x y : Fin 4 => x.val % 2 = y.val % 2) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (fun _ => Set.toFinite _)
    ⟨by simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq]; decide,
      by simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq]; decide⟩

-- Without `pt (mate x) ≠ pt x`, `IsEntries.dart_inj` fails: the two entries of a loop have
-- the same edge and the same vertex.
example : IsEntries (fun _ : Unit => s((), ())) (fun _ : Bool => ()) (fun _ : Bool => ()) not :=
  ⟨fun _ => rfl, fun _ => rfl, fun {d d'} _ => by cases d <;> cases d' <;> simp⟩

section PhaseTables

open Cslib.PRAM.ComponentLabeling Cslib.PRAM.ComponentLabeling.ListPhase

-- With only slot zero enabled, the sentinel need only exceed that slot's weight.
-- The disabled parallel edge can have weight equal to the sentinel.
example : DyadicTables.Graph (fun _ : Fin 2 => s((0 : Fin 2), 1))
    (fun _ => 0) (fun _ => 1) {0} 1 id where
  endpoints _ := rfl
  injective := Fin.val_injective
  below := by decide
  loopless := by decide
  simple := by
    rw [Finset.coe_singleton]
    exact Set.injOn_singleton ..

/-- One edge between the vertices `0` and `1`. -/
private abbrev oneEnds : Fin 1 → Sym2 (Fin 2) := fun _ => s(0, 1)

/-- The edge is stored at both ends, in two lists of one entry, with no threshold. -/
private abbrev oneState : State (Fin 2) (Fin 1) ℕ where
  darts := Finset.univ.image fun d : Fin (2 * 1) => (edgeOf d, ptOf (fun _ => 0) (fun _ => 1) d)
  group := ∅
  live := Set.univ
  threshold := fun _ => ⊤

/-- The tables of `oneState`: both entries stored, each its own successor, and the edge
flagged as a new forest edge of weight `0`. -/
private abbrev oneInput : Input where
  R := 1
  cap := 1
  top := 1
  wt := fun _ => 0
  pres := fun _ => 1
  succ := id
  thr := fun _ => 1
  inI := fun _ => 1

private theorem oneEncodes :
    Encodes 1 (fun _ => 1) id (fun _ => 1) oneEnds (fun _ => 0) (fun _ => 1) oneState where
  stores := ⟨1, fun _ => rfl,
    ⟨fun _ => Iff.rfl, fun {d d'} _ _ => by
      rw [Perm.sameCycle_one, joins_empty_iff]
      revert d d'
      decide⟩,
    fun d => iff_of_true (Finset.mem_image_of_mem _ (Finset.mem_univ d)) one_ne_zero,
    fun h => by
      obtain ⟨d, -, hd⟩ := Finset.mem_image.1 h
      exact ⟨d, congrArg Prod.fst hd, congrArg Prod.snd hd⟩⟩
  threshold _ _ := (decode_of_le le_rfl).symm
  loopless := by decide

-- The hypotheses of `Encodes.step` can be met. The edge is stored at both ends and is a new
-- forest edge, so the phase merges the two lists into one.
example : Encodes 1 oneInput.pres' (oneInput.succ' 1) oneInput.nthr oneEnds (fun _ => 0)
    (fun _ => 1) (step oneEnds (oneInput.weight 1) oneState Set.univ (2 ^ 1) 1) :=
  oneEncodes.step (a := oneInput) (I := Set.univ) (fun _ => rfl)
    (fun _ _ => iff_of_true one_ne_zero trivial) (fun _ _ => Nat.one_pos) fun e _ x y hxy => by
      have hset : (oneState.group ∪ full oneEnds oneState Set.univ \ {e} : Set (Fin 1)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun b hb =>
          hb.elim id fun hb => hb.2 (Subsingleton.elim b e)
      rw [hset, joins_empty_iff]
      rintro rfl
      rcases Sym2.eq_iff.1 hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        exact absurd (h0.trans h1.symm) (by decide)

-- Cleanup drops both entries of the internal edge. Relinking fixes an unstored entry
-- even when both minima return the sentinel.
example : oneInput.pres' 1 = 0 ∧ oneInput.up 1 1 = 2 ∧ oneInput.wrap 1 1 = 2 ∧
    oneInput.succ' 1 1 = 1 := by decide

-- Two equally light edges at a common vertex both pass the cutoff at rank one.
private def tied : Input :=
  { oneInput with
    top := 2
    wt := fun _ => 1
    thr := fun _ => 2
    inI := fun _ => 0
    succ := fun x => if x = 0 then 2 else if x = 2 then 0 else x }

example : tied.rank 0 = 0 ∧ tied.rank 2 = 0 ∧ tied.pres' 0 = 1 ∧ tied.pres' 2 = 1 ∧
    tied.succ' 2 0 = 2 ∧ tied.succ' 2 2 = 0 := by decide

-- The mates 1 and 3 share a long list. Their two-entry windows have different leaders.
-- The cheaper parallel edge is missed by `light`, but the mate's list fails `kept`.
private def longMate : Input :=
  { tied with
    top := 3
    thr := fun _ => 3
    wt := fun e => if e = 0 then 1 else if e = 1 then 0 else 2
    succ := fun x => match x with | 1 => 3 | 3 => 4 | 4 => 1 | _ => tied.succ x }

example : longMate.short 0 = 1 ∧ longMate.short 1 = 0 ∧ longMate.lead 1 ≠ longMate.lead 3 ∧
    longMate.light 0 = 1 ∧ longMate.kept 1 = 0 ∧ longMate.red 0 = 0 := by decide

-- The tables of a thread, from the edge list to its report: `encodes_initial` gives the
-- start of `encodes_run`, and `Encodes.mem_output` reads the reported edges from the tables.
example {n m top R0 i : ℕ} {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
    {S : Finset (Fin m)} {wt inS left right : ℕ → ℕ} {inI : ℕ → ℕ → ℕ}
    (hends : ∀ j, ends j = s(lv j, rv j)) (hleft : ∀ j : Fin m, left j = lv j)
    (hright : ∀ j : Fin m, right j = rv j) (hS : ∀ j : Fin m, inS j ≠ 0 ↔ j ∈ S)
    (hw : Function.Injective fun j : Fin m => wt j) (hwt : ∀ e ∈ S, wt e < top)
    (hloop : ∀ e ∈ S, ¬(ends e).IsDiag) (hpar : Set.InjOn ends S) (hR0 : 2 * m ≤ 2 ^ R0)
    (hI : ∀ k < Nat.log 2 i, ∀ e ∈ S, inI k e ≠ 0 ↔
      e ∈ between (report ends (fun j : Fin m => wt j) S lengthTest) (reach i k)
        (reach i (k + 1)))
    (e : Fin m) :
    let a := run m top wt (fun d => inS (d / 2))
      (ForestLabels.nxt m R0 left right inS) R0 inI i (Nat.log 2 i)
    e ∈ report ends (fun j : Fin m => wt j) S lengthTest i ↔
      (a.pres' (2 * e) ≠ 0 ∧ wt e < a.nthr (2 * e)) ∨
        (a.pres' (2 * e + 1) ≠ 0 ∧ wt e < a.nthr (2 * e + 1)) := by
  rw [report_eq]
  have hreq := requirements_report hw hloop hpar sq_le_lengthTest i (Nat.log 2 i)
  exact (encodes_run hends hw hwt hpar hR0
    (encodes_initial hR0 hends hleft hright hS hloop) hI).mem_output
      fun _ hx => hwt e (hreq.external hx).1

-- Store 0–1, its reverse, a loop at 1 and 1–2. Cross only the reverse edge.
-- The first two entries at vertex 0 stay on one tour. The unchosen edge
-- to 2 must not join that vertex, and 3 has no entries at all.
example :
    let left := fun i : ℕ => if i = 0 then 0 else 1
    let right := fun i : ℕ => match i with | 1 => 0 | 3 => 2 | _ => 1
    let chosen := fun i : ℕ => if i = 1 then 1 else 0
    let p := ForestLabels.ptr 4 3 left right (fun _ => 1) chosen
    let l := ForestLabels.label 4 3 left right (fun _ => 1) chosen
    p 0 = 3 ∧ p 2 = 0 ∧ p 4 = 5 ∧ l 0 = 0 ∧ l 1 = 0 ∧ l 2 = 2 ∧ l 3 = 3 := by
  decide

end PhaseTables

namespace CslibFrontierTests.CHL

open Cslib.PRAM Cslib.PRAM.ComponentLabeling
open MinimumSpanningForest

-- A height-two schedule with a triangle, a reversed parallel edge, a loop
-- and an isolated vertex. The heaviest possible word labels a bridge
-- whose endpoints both have a lighter incident edge.
private def src (i : Fin 7) : Fin 6 :=
  if i = 6 then 3 else if i = 0 ∨ i = 2 ∨ i = 4 then 1 else 0

private def dst (i : Fin 7) : Fin 6 :=
  if i = 6 then 4 else if i = 0 then 3 else if i = 3 then 1 else if i ≥ 4 then 2 else 0

private def wt (i : Fin 7) : Word (Ranked.bits 6 7) :=
  ⟨if i = 0 then 2 ^ Ranked.bits 6 7 - 1 else if i = 1 then 0 else
    if i = 2 then 17 else if i = 3 then 16 else if i = 4 then 32 else if i = 5 then 48 else 1, by
    split_ifs <;> decide⟩

private def graph (i : Fin 7) := s(src i, dst i)

private theorem chosen :
    msf graph (fun i => (wt i).val) Finset.univ = {0, 3, 4, 6} := by
  let value := fun i => (wt i).val
  have yes (e : Fin 7) (h : e = 0 ∨ e = 3 ∨ e = 4 ∨ e = 6) :
      e ∈ msf graph value Finset.univ := by
    let side (j : Fin 7) (v : Fin 6) := if j = 0 then 3 ≤ v else v = dst j
    have crosses : ∀ j, j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 6 →
        side j (dst j) ∧ ¬side j (src j) := by unfold side; decide
    have light : ∀ j i, j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 6 →
        value i < value j → (side j (src i) ↔ side j (dst i)) := by
      unfold side value
      decide
    refine mem_msf_of_mem_edgeCut value (P := {v | side e v}) (Finset.mem_univ e)
      (Graph.mem_edgeCut_iff.2 ⟨dst e, src e, Sym2.eq_swap, crosses e h⟩) ?_
    intro i _ hi
    obtain ⟨x, y, ends, hx, hy⟩ := Graph.mem_edgeCut_iff.1 hi
    by_contra! lt
    rcases Sym2.eq_iff.1 (show s(src i, dst i) = s(x, y) from ends) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy ((light e i h lt).mp hx)
    · exact hy ((light e i h lt).mpr hx)
  have loop : (1 : Fin 7) ∉ msf graph value Finset.univ :=
    notMem_msf_of_isDiag value (by decide)
  have par : (2 : Fin 7) ∉ msf graph value Finset.univ := by
    intro bad
    have no := ((mem_msf_iff value (show graph 2 = s(1, 0) from rfl)).mp bad).2
    apply no
    apply Joins.symm
    exact Joins.of_mem (e := 3) ⟨Finset.mem_univ _, by unfold value; decide⟩ rfl
  have chord : (5 : Fin 7) ∉ msf graph value Finset.univ := by
    intro bad
    apply ((mem_msf_iff value (show graph 5 = s(0, 2) from rfl)).mp bad).2
    refine (Joins.of_mem (e := 3) ?_ (show graph 3 = s(0, 1) from rfl)).trans
      (Joins.of_mem (e := 4) ?_ rfl) <;> exact ⟨Finset.mem_univ _, by unfold value; decide⟩
  change msf graph value Finset.univ = _
  ext i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by
    have : i ≠ 1 := fun e => loop (e ▸ h)
    have : i ≠ 2 := fun e => par (e ▸ h)
    have : i ≠ 5 := fun e => chord (e ▸ h)
    omega, yes i⟩

example (other : Store 6 7) :
    ∃ out, (program 6 7).run .crew (encode src dst wt other) = some out ∧
      Costs 6 7 out.usage ∧
      ((layout 6 7).block .mark).Has out.memory
        (fun i : Fin 7 => if i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 6 then 1 else 0) ∧
      ∃ label : Fin 6 → Fin 6,
        ((layout 6 7).block .label).Has out.memory (fun i => (label i).val) ∧
        label 0 = label 3 ∧ label 5 = 5 := by
  have inj : Function.Injective wt := by unfold Function.Injective; decide
  obtain ⟨out, run, cost, _, ⟨marks, label, read, flat, eq⟩, _⟩ :=
    program_spec (ends := graph) (fun _ => rfl) (encode_input src dst wt inj other)
  refine ⟨out, run, cost, ?_, label, read, (eq 0 3).mpr ?_, ?_⟩
  · simpa only [chosen, Finset.mem_insert, Finset.mem_singleton] using marks
  · refine (Joins.of_mem (e := 3) ?_ (show graph 3 = s(0, 1) from rfl)).trans
      (Joins.of_mem (e := 0) ?_ rfl) <;> exact Finset.mem_univ _
  · by_contra ne
    obtain ⟨i, _, incident⟩ := ((eq 5 (label 5)).mp (flat 5).symm).exists_mem_of_ne (Ne.symm ne)
    exact (show ∀ e, (5 : Fin 6) ∉ graph e by decide) i incident

open ChongHanLam Relation

-- The enabled edges (0,2) and (2,4) become parallel after projection onto
-- the old representatives. Only the disabled edge (2,3) touches vertex 3.
private def initial (i : Fin 5) : Fin 5 := if i = 0 ∨ i = 4 then 1 else i

private def records : Memory (shared 5 3) (Ranked.bits 5 3) :=
  let data := #[1, 1, 2, 3, 1, 0, 2, 2, 2, 4, 3, 1, 1, 0]
  fun i => ⟨(data[i.val]?.getD 3) % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem separate_three {x y : Fin 5}
    (h : EqvGen (fun i j => initial i = j ∨ (packed 5 3).EnabledEdge records i j) x y) :
    x = 3 ↔ y = 3 := by
  induction h with
  | rel a b step =>
    have safe : ∀ i j, initial i = j ∨ (packed 5 3).EnabledEdge records i j →
        (i = 3 ↔ j = 3) := by unfold Layout.EnabledEdge; decide
    exact safe a b step
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

example : ∃ out, (machine 5 3).code.run .crew records = some out ∧
    ∃ label, (packed 5 3).ReadsFlatLabels out.memory label ∧
      label 1 = label 2 ∧ label 2 ≠ label 3 := by
  have flat : (packed 5 3).ReadsFlatLabels records initial := ⟨by decide, by decide⟩
  have valid : (packed 5 3).ValidEdges records := by unfold Layout.ValidEdges; decide
  obtain ⟨out, run, _, _, _, _, _, _, label, read, eq⟩ := machine_spec flat valid
  have same (i j) : label i = label j ↔
      EqvGen (fun a b => initial a = b ∨ (packed 5 3).EnabledEdge records a b) i j :=
    Setoid.ext_iff.mp eq i j
  refine ⟨out, run, label, read, (same 1 2).mpr ?_, fun e => ?_⟩
  · exact .trans _ 0 _ (.symm _ _ (.rel _ _ (.inl rfl))) (.rel _ _ (.inr ⟨0, rfl, rfl, rfl⟩))
  · exact (by decide : (2 : Fin 5) ≠ 3) ((separate_three ((same 2 3).mp e)).mpr rfl)

end CslibFrontierTests.CHL
