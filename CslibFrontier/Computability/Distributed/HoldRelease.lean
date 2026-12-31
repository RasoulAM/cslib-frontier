/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Semantics.FLTS.Deduplicate

/-!
# Duplicate delivery of a prioritized hold release

This original model isolates the trusted, normalized hold lines of `review_record_check` in
`scripts/queue_pr.py` at `637c1250fe7b5819cce61f0e645ec941871cc9a4` (lines 849–862,
1093–1108 and 1119–1135). An ordinary release with a reason clears shared CI holds only
when no exact owner matches. Redelivery can therefore change which rule fires.

Input order is the helper's scan order. Expiration times include the CI cap and owner aliases
are normalized. Keep expired but unreleased holds in the scan, since even those can match
an owner. The final time comparison determines which survivors block. Parsing, writer trust,
clock accuracy and GitHub delivery behavior are outside this model.

The proposed receiver keys each normalized line occurrence, not each owner, payload or post.
It assumes a stable line table and persistent storage for seen keys. Distinct posts with the same
body are distinct events. Rerunning the helper on an unchanged unique log from scratch differs
from processing two copies within one scan.

## Main results

* `release_twice_iff` characterizes when a second copy preserves the outstanding list.
* `retry_preserves_blockers` proves that recording immutable line identities prevents even
  delayed duplicates from changing the blockers after any subsequent events.
* `eventual_expiry` bounds blocking after the last new placement, even with repeated deliveries.
-/

public section

namespace Cslib.Distributed.HoldRelease

/-- A normalized owner. Only CI waits participate in shared release. -/
inductive Owner (A : Type*) where
  /-- Ordinary hold. -/
  | named (id : A)
  /-- Either spelling of the maintainer identity. -/
  | maintainer
  /-- A CI wait, possibly without an individual label. -/
  | ciWait (id : Option A)
  deriving @[expose] DecidableEq

/-- One observed hold with an effective deadline. -/
structure Hold (A : Type*) where
  /-- Owner named in the hold line. -/
  owner : Owner A
  /-- First time at which this hold stops blocking. -/
  expires : ℕ
  deriving @[expose] DecidableEq

/-- Classification of a release reason after normalization. -/
inductive Reason where
  /-- Empty reason, eligible only for exact matching. -/
  | empty
  /-- Reason starting with the expiry marker, at this post time. -/
  | expired (posted : ℕ)
  /-- Other nonempty reason. -/
  | ordinary

/-- Release by a trusted writer. A maintainer label alone confers no authority. -/
structure Release (A : Type*) where
  /-- Label supplied on the release line. -/
  actor : Owner A
  /-- Whether the posting account is the maintainer. -/
  authenticatedMaintainer : Bool
  /-- Determines whether expiry or shared release can apply. -/
  reason : Reason

variable {A K : Type*} [DecidableEq A]

/-- Exact authorized matches, plus lapsed holds for expiry notices. -/
@[expose] def primary (d : Release A) (h : Hold A) : Bool :=
  (decide (d.actor = h.owner) && (decide (h.owner ≠ .maintainer) || d.authenticatedMaintainer)) ||
    match d.reason with
    | .expired t => decide (h.expires ≤ t)
    | _ => false

/-- Only an ordinary nonempty release can fall back to shared CI waits. -/
@[expose] def shared (d : Release A) (h : Hold A) : Bool :=
  match d.reason, h.owner with
  | .ordinary, .ciWait _ => true
  | _, _ => false

/-- Drop primary matches if there are any, otherwise drop the shared matches. For expiry
notices the shared predicate is empty, so including expiry in the first test is immaterial. -/
@[expose] def release (d : Release A) (hs : List (Hold A)) : List (Hold A) :=
  hs.filter fun h => !(primary d h || (!hs.any (primary d) && shared d h))

/-- A retry changes the outstanding list exactly when there was a primary match and a
shared candidate not covered by it. This concerns two copies within one scan. -/
theorem release_twice_iff (d : Release A) (hs : List (Hold A)) :
    release d (release d hs) = release d hs ↔
      (hs.any (primary d) = true → ∀ h ∈ hs, shared d h = true → primary d h = true) := by
  have clear : (release d hs).any (primary d) = false := by
    refine List.any_eq_false.mpr fun h hh => ?_
    have hf := (List.mem_filter.mp hh).2
    exact fun hp => by simp [hp] at hf
  unfold release at clear ⊢
  rw [clear, List.filter_eq_self]
  simp only [List.mem_filter, Bool.not_false, Bool.true_and]
  grind

/-- One immutable line in the normalized input stream. -/
inductive Line (A : Type*) where
  /-- Open a hold. -/
  | place (h : Hold A)
  /-- Resolve against the unreleased holds at this position. -/
  | lift (d : Release A)

/-- Read each identifier from a fixed table. The state lists unreleased holds newest first. -/
@[expose] def scan (line : K → Line A) : FLTS (List (Hold A)) K where
  tr hs k :=
    match line k with
    | .place h => h :: hs
    | .lift d => release d hs

/-- Only strictly future deadlines still block at decision time. -/
@[expose] def blockers (now : ℕ) (hs : List (Hold A)) : List (Hold A) :=
  hs.filter fun h => decide (now < h.expires)

/-- The online receiver gives the same blockers as a fresh scan of first deliveries, even
if the retry comes after intervening changes and further holds follow it. -/
theorem retry_preserves_blockers [DecidableEq K] (line : K → Line A) (now : ℕ)
    (before after : List K) {k : K} (hk : k ∈ before) :
    blockers now ((scan line).deduplicate.mtr ⟨[], ∅⟩ (before ++ k :: after)).value =
      blockers now ((scan line).mtr [] (before ++ after).reverse.dedup.reverse) := by
  rw [FLTS.deduplicate_retry _ _ _ _ hk, FLTS.deduplicate_mtr]

/-- After the last fresh placement there is a uniform deadline past which no hold blocks,
regardless of the number and order of releases and redeliveries. A clock tending to infinity
eventually passes this bound. This requires neither release of abandoned holds nor silence. -/
theorem eventual_expiry [DecidableEq K] (line : K → Line A)
    (s : FLTS.Receiver (List (Hold A)) K) :
    ∃ deadline : ℕ, ∀ ks : List K, (∀ k ∈ ks, ∀ h, line k = .place h → k ∈ s.seen) →
      ∀ now ≥ deadline, blockers now ((scan line).deduplicate.mtr s ks).value = [] := by
  let times := 0 :: s.value.map Hold.expires
  refine ⟨times.max (by simp [times]), fun ks old now hn => ?_⟩
  have inv : ∀ t : FLTS.Receiver (List (Hold A)) K, s.seen ⊆ t.seen → t.value ⊆ s.value →
      ∀ k ∈ ks, let u := (scan line).deduplicate.tr t k
        s.seen ⊆ u.seen ∧ u.value ⊆ s.value := by
    intro t hseen hsub k hk
    by_cases h : k ∈ t.seen
    · simpa [FLTS.deduplicate, h] using And.intro hseen hsub
    simp only [FLTS.deduplicate, h, ↓reduceIte]
    refine ⟨hseen.trans (Finset.subset_insert _ _), ?_⟩
    cases he : line k with
    | place a => exact (h (hseen (old k hk a he))).elim
    | lift d =>
      simp only [scan, he]
      exact fun _ ha => hsub (List.mem_filter.mp ha).1
  have sub : ((scan line).deduplicate.mtr s ks).value ⊆ s.value := by
    exact (List.foldlRecOn ks (scan line).deduplicate.tr (b := s)
      (motive := fun t => s.seen ⊆ t.seen ∧ t.value ⊆ s.value)
      ⟨fun _ h => h, fun _ h => h⟩
      (fun t ih => inv t ih.1 ih.2)).2
  apply List.filter_eq_nil_iff.mpr
  intro h hh
  have hm : h.expires ∈ times :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (sub hh))
  exact fun hp => (Nat.not_lt_of_ge ((List.le_max_of_mem hm).trans hn)) (of_decide_eq_true hp)

-- Two open holds and one ordinary release. A second delivery of key 2 changes the
-- unguarded scan, but a second intentional release with fresh key 3 still takes effect.
private example :
    let a : Hold ℕ := ⟨.named 1, 20⟩
    let b : Hold ℕ := ⟨.ciWait (some 2), 20⟩
    let line : ℕ → Line ℕ := fun k =>
      if k = 0 then .place a else if k = 1 then .place b else .lift ⟨.named 1, false, .ordinary⟩
    let m := scan line
    blockers 5 (m.mtr [] [0, 1, 2]) = [b] ∧
    blockers 5 (m.mtr [] [0, 1, 2, 2]) = [] ∧
    blockers 5 (m.deduplicate.mtr ⟨[], ∅⟩ [0, 1, 2, 2]).value = [b] ∧
    blockers 5 (m.deduplicate.mtr ⟨[], ∅⟩ [0, 1, 2, 3]).value = [] ∧
    blockers 20 (m.deduplicate.mtr ⟨[], ∅⟩ [0, 1, 2, 2]).value = [] := by decide

-- A claimed maintainer label is insufficient. Expiry notices compare the effective deadline
-- with the posting time, and an empty reason does not trigger shared release.
private example :
    let h : Hold ℕ := ⟨.maintainer, 20⟩
    let b : Hold ℕ := ⟨.ciWait none, 18⟩
    release ⟨.maintainer, false, .empty⟩ [h, b] = [h, b] ∧
    release ⟨.maintainer, true, .ordinary⟩ [h, b] = [b] ∧
    release ⟨.named 1, false, .expired 18⟩ [h, b] = [h] ∧
    release ⟨.named 1, false, .expired 17⟩ [h, b] = [h, b] := by decide

-- A delayed retry of the original release cannot cancel a later hold by the same owner.
-- This new placement illustrates why the deadline bound excludes fresh placements.
private example :
    let a : Hold ℕ := ⟨.named 1, 10⟩
    let b : Hold ℕ := ⟨.named 1, 30⟩
    let line : ℕ → Line ℕ := fun k =>
      if k = 0 then .place a else if k = 1 then .lift ⟨.named 1, false, .ordinary⟩ else .place b
    let m := scan line
    blockers 10 (m.mtr [] [0, 1, 2, 1]) = [] ∧
    blockers 10 (m.deduplicate.mtr ⟨[], ∅⟩ [0, 1, 2, 1]).value = [b] := by decide

end Cslib.Distributed.HoldRelease
