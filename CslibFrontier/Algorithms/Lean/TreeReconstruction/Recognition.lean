/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TreeReconstruction.Reconstruct
import CslibFrontier.Algorithms.Lean.TreeReconstruction.Necessity
import Mathlib.Data.List.ProdSigma

/-!
# Recognizing rational tree distances

An executable application of [MaclaganSturmfels2014], Lemma 4.3.6 (p. 173).
We test arbitrary rational tables on a nonempty list of distinct labels.
Different leaves may have distance zero. Repeated endpoints in ordered
quartets make a separate triangle test redundant. The scan keeps a list of
pairs and stops at the first violation.

## Main results

`recognize_spec` proves that acceptance guarantees reconstruction and that
a failed test rules out every realization. The scan performs at most `n^4`
quartet tests, with equality on acceptance. This count excludes reconstruction
and makes no machine runtime or bit complexity claim.
-/

public section

namespace Cslib.Algorithms.Lean.TreeReconstruction

variable {α : Type*} {s : List α} {d : α → α → ℚ}

/-- An ordered comparison of the pairing `ab|ce` with its two alternatives. -/
structure Quartet (α : Type*) where
  /-- First endpoint of the first pair. -/
  a : α
  /-- Second endpoint of the first pair. -/
  b : α
  /-- First endpoint of the second pair. -/
  c : α
  /-- Second endpoint of the second pair. -/
  e : α

/-- Local conditions required of every ordered quartet. -/
@[expose] def Quartet.Passes (q : Quartet α) (d : α → α → ℚ) : Prop :=
  d q.a q.a = 0 ∧ d q.a q.b = d q.b q.a ∧
    d q.a q.b + d q.c q.e ≤ max (d q.a q.c + d q.b q.e) (d q.a q.e + d q.b q.c)

instance (q : Quartet α) : Decidable (q.Passes d) := by
  unfold Quartet.Passes
  infer_instance

/-- A failed local test on input labels, or acceptance after exhausting the scan. -/
structure Recognition (α : Type*) where
  /-- Number of ordered quartets tested, including the first failure if any. -/
  checks : ℕ
  /-- The first failure in input order. -/
  failure : Option (Quartet α)

private def scan (d : α → α → ℚ) (pairs : List (α × α)) (p : α × α)
    (rows cols : List (α × α)) (n : ℕ) : Recognition α :=
  match cols with
  | [] =>
    match rows with
    | [] => ⟨n, none⟩
    | r :: rs => scan d pairs r rs pairs n
  | v :: vs =>
    let q : Quartet α := ⟨p.1, p.2, v.1, v.2⟩
    if q.Passes d then scan d pairs p rows vs (n + 1) else ⟨n + 1, some q⟩
termination_by (rows.length, cols.length)

/-- Recognize a distance table by checking ordered quartets row by row. -/
def recognize (d : α → α → ℚ) (s : List α) : Recognition α :=
  match s with
  | [] => ⟨0, none⟩
  | a :: _ =>
    let pairs := s ×ˢ s
    scan d pairs (a, a) pairs [] 0

private theorem scan_spec (pairs : List (α × α)) (p : α × α)
    (rows cols : List (α × α)) (n : ℕ) :
    let out := scan d pairs p rows cols n
    let total := n + cols.length + rows.length * pairs.length
    let pending := fun q : Quartet α =>
      ((q.a, q.b) = p ∧ (q.c, q.e) ∈ cols) ∨
      ((q.a, q.b) ∈ rows ∧ (q.c, q.e) ∈ pairs)
    match out.failure with
    | none => out.checks = total ∧ ∀ q, pending q → q.Passes d
    | some q => out.checks ≤ total ∧ pending q ∧ ¬ q.Passes d := by
  fun_induction scan d pairs p rows cols n with
  | case1 => simp
  | case2 p n r rs ih =>
    simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, or_and_right] using ih
  | case3 p rows n v vs q h ih =>
    simp only [List.length_cons, List.mem_cons, ← Nat.add_assoc, Nat.add_right_comm n vs.length]
    dsimp only at ih
    split at ih
    · refine ⟨ih.1, ?_⟩
      rintro ⟨a, b, c, e⟩ (⟨hp, hv | hv⟩ | hr)
      · subst p v
        exact h
      · exact ih.2 _ (.inl ⟨hp, hv⟩)
      · exact ih.2 _ (.inr hr)
    · exact ⟨ih.1, ih.2.1.imp_left (fun k => ⟨k.1, .inr k.2⟩), ih.2.2⟩
  | case4 p rows n v vs q h =>
    exact ⟨by simp only [List.length_cons]; omega, .inl ⟨by simp [q], by simp [q]⟩, h⟩

private theorem checked (hs : s ≠ []) :
    match (recognize d s).failure with
    | none => (recognize d s).checks = s.length ^ 4 ∧
        ∀ q : Quartet α, (q.a ∈ s ∧ q.b ∈ s) ∧ q.c ∈ s ∧ q.e ∈ s → q.Passes d
    | some q => (recognize d s).checks ≤ s.length ^ 4 ∧
        ((q.a ∈ s ∧ q.b ∈ s) ∧ q.c ∈ s ∧ q.e ∈ s) ∧ ¬ q.Passes d := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hs
  have pow : ∀ n : ℕ, n ^ 4 = n * n * (n * n) := by
    intro n
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq, sq]
  let ps := (a :: l) ×ˢ (a :: l)
  simpa only [recognize, ps, List.length_nil, zero_add, List.length_product, pow,
    List.not_mem_nil, and_false, false_or, List.mem_product] using
    scan_spec (d := d) ps (a, a) ps [] 0

variable [DecidableEq α]

/-- A successful scan uses exactly `n^4` tests and reconstruction succeeds.
A failed scan exhibits an active violation within that budget and rules out
every realization on the given labels. -/
theorem recognize_spec (hs : s ≠ []) (hn : s.Nodup) :
    match (recognize d s).failure with
    | none => (recognize d s).checks = s.length ^ 4 ∧
        ∃ t, reconstruct d s = some t ∧ t.leaves.Perm s ∧
          ∀ a ∈ s, ∀ b ∈ s, t.pathLength a b = d a b
    | some q => (recognize d s).checks ≤ s.length ^ 4 ∧
        q.a ∈ s ∧ q.b ∈ s ∧ q.c ∈ s ∧ q.e ∈ s ∧ ¬ q.Passes d ∧
        ¬ ∃ t : WeightedTree α, t.leaves.Perm s ∧
          ∀ a ∈ s, ∀ b ∈ s, t.pathLength a b = d a b := by
  have h := checked (d := d) hs
  split at h <;> rename_i heq <;> rw [heq]
  · have pass (a) (ha : a ∈ s) (b) (hb : b ∈ s) (c) (hc : c ∈ s) (e) (he : e ∈ s) :=
      h.2 ⟨a, b, c, e⟩ ⟨⟨ha, hb⟩, hc, he⟩
    have hz (a) (ha : a ∈ s) : d a a = 0 := (pass a ha a ha a ha a ha).1
    have sym (a) (ha : a ∈ s) (b) (hb : b ∈ s) : d a b = d b a :=
      (pass a ha b hb a ha b hb).2.1
    refine ⟨h.1, reconstruct_spec hs hn ⟨sym, ?_, ?_⟩ hz⟩
    · intro a ha b hb c hc
      have k := (pass a ha c hc b hb b hb).2.2
      simpa [hz b hb, sym c hc b hb] using k
    · intro a ha b hb c hc e he
      exact (pass a ha b hb c hc e he).2.2
  · rename_i q
    obtain ⟨bound, ⟨⟨ha, hb⟩, hc, he⟩, bad⟩ := h
    refine ⟨bound, ha, hb, hc, he, bad, ?_⟩
    rintro ⟨t, hp, dist⟩
    apply bad
    unfold Quartet.Passes
    rw [← dist _ ha _ ha, ← dist _ ha _ hb, ← dist _ hb _ ha, ← dist _ hc _ he,
      ← dist _ ha _ hc, ← dist _ hb _ he, ← dist _ ha _ he, ← dist _ hb _ hc]
    exact ⟨t.pathLength_self _, t.pathLength_comm _ _,
      WeightedTree.pathLength_fourPoint (hp.nodup_iff.mpr hn) _ _ _ _⟩

end Cslib.Algorithms.Lean.TreeReconstruction
