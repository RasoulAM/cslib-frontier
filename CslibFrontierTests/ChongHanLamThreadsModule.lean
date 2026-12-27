/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.ChongHanLam.Stored
import CslibFrontier.Algorithms.Lean.ChongHanLam.Threads
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle

/-! Clients of the Chong–Han–Lam threads, of the merging of circular lists, of the lists
of a thread stored as circular lists, and of the cyclic successor, under module
encapsulation. -/

set_option linter.privateModule false

open Cslib.Algorithms.ChongHanLam Cslib.Multigraph Equiv

-- The schedule evaluates: thread 4 has received two reports after its first phase, and
-- the lists of thread 2 have at most one entry then.
example : reach 4 1 = 2 := by decide

example : cap 2 1 = 1 := by decide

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
