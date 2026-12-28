/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PortTorso

/-!
# Blocking the rows of a closest OCT separator

A matrix pattern has an arc from each allowed column to its row. In the forward
pattern, start at the active source ports. Each interior vertex has an original
row and a copy that receives the same incoming arcs but cannot lead to another row.
In the reverse pattern, start at the active sink ports and reverse the interior arcs.
Both patterns allow every diagonal entry. The original port graph may have direct
source-to-sink arcs.

## Main definitions

* `Cslib.Complexity.OCT.Blocked` means that deleting a set of columns separates
  the active ports from the target rows. Both ports and targets may be deleted.
* `Cslib.Complexity.OCT.copyPattern` adds sink-only copies for arbitrary interior and
  port arcs.
* `Cslib.Complexity.OCT.forward` and `Cslib.Complexity.OCT.reverse` give the two patterns.

## Main results

* `Cslib.Complexity.OCT.Canonical.reverse` bounds the cost of blocking the separator
  rows from the active sink ports.
* `Cslib.Complexity.OCT.Canonical.forward_extra` shows that also blocking the copy of
  a separator vertex costs another deletion.
* `Cslib.Complexity.OCT.forward_blocked` shows that the extra cost vanishes for an
  unreachable vertex outside the separator.

## References

Adapted from SiliconRaven's
[Closest.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/Closest.lean)
and [Network.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Network.lean).
-/

public section

namespace Cslib.Complexity.OCT

open Cslib.ForMathlib.Digraph

variable {U P W H : Type*}

/-- In a pattern with rows in `U` and additional columns in `P`, deleting `Y` separates
the ports in `Q` from the rows in `X`. The first index of the pattern is the destination. -/
@[expose] def Blocked (E : U → U ⊕ P → Prop) (X : Finset U) (Q : Finset P)
    (Y : Finset (U ⊕ P)) : Prop :=
  (⟨fun u => Sum.elim (fun v => E v u) (fun _ => False)⟩ : Digraph (U ⊕ P)).IsSeparator
    (Sum.inr '' (Q : Set P)) (Sum.inl '' (X : Set U)) Y

/-- A closed side containing the surviving ports and avoiding the targets certifies blocking. -/
theorem blocked_iff {E : U → U ⊕ P → Prop} {X : Finset U} {Q : Finset P}
    {Y : Finset (U ⊕ P)} :
    Blocked E X Q Y ↔ ∃ R : U ⊕ P → Prop,
      (∀ p ∈ Q, Sum.inr p ∉ Y → R (.inr p)) ∧
      (∀ u v, E v u → R u → Sum.inl v ∉ Y → R (.inl v)) ∧
      (∀ x ∈ X, ¬ R (.inl x)) := by
  constructor
  · intro h
    refine ⟨ReachAvoiding _ _ _, ?_, ?_, fun x hx r =>
      isSeparator_iff_not_reachAvoiding.mp h _ r ⟨x, hx, rfl⟩⟩
    · exact fun p hp hy => .start ⟨p, hp, rfl⟩ hy
    · exact fun _ _ e r hy => .step r e hy
  · rintro ⟨R, hp, he, hx⟩
    refine Digraph.isSeparator_of_forall_adj R ?_ ?_ ?_
    · rintro u (v | p) e
      · exact he u v e
      · exact e.elim
    · rintro _ ⟨p, h, rfl⟩
      exact hp p h
    · rintro _ ⟨x, h, rfl⟩ _
      exact hx x h

/-- The active port columns, using the chosen labels for sources and their complements
for sinks. -/
@[expose] def portLabels (K : Finset W) (c : W → Bool) : Finset (W × Bool) :=
  K.map ⟨fun w => (w, c w), fun _ _ h => congrArg Prod.fst h⟩

/-- Make sink-only copies of the interior vertices. The original and copy of a
vertex receive the same interior and port arcs, plus their respective diagonals. -/
@[expose] def copyPattern (adj : H → H → Prop) (enter : P → H → Prop)
    (v : H ⊕ H) (u : (H ⊕ H) ⊕ P) : Prop :=
  u = .inl v ∨
  match u with
  | .inl (.inl a) => adj a (Sum.elim id id v)
  | .inl (.inr _) => False
  | .inr p => enter p (Sum.elim id id v)

/-- On copy columns only the matching diagonal remains. Port columns have no diagonal. -/
@[simp] theorem copyPattern_iff (adj : H → H → Prop) (enter : P → H → Prop) (v : H ⊕ H)
    (u : (H ⊕ H) ⊕ P) :
    copyPattern adj enter v u ↔
      match u with
      | .inl (.inl a) => .inl a = v ∨ adj a (Sum.elim id id v)
      | .inl (.inr a) => .inr a = v
      | .inr p => enter p (Sum.elim id id v) := by
  rcases u with (a | a) | p
  · simp [copyPattern]
  · simp [copyPattern]
  · simp [copyPattern]

/-- In the forward port graph, sources enter the interior along the original arcs. -/
@[expose] def forward (G : Digraph (PortVertex W H))
    (v : H ⊕ H) (u : (H ⊕ H) ⊕ (W × Bool)) : Prop :=
  copyPattern (fun a b => G.Adj (.inl a) (.inl b))
    (fun p b => G.Adj (.inr (.inl p)) (.inl b)) v u

/-- Retain the free diagonal and reverse the arcs within the interior and into sink ports. -/
@[expose] def reverse (G : Digraph (PortVertex W H)) (v : H) (u : H ⊕ (W × Bool)) : Prop :=
  u = .inl v ∨
  match u with
  | .inl a => G.Adj (.inl v) (.inl a)
  | .inr p => G.Adj (.inl v) (.inr (.inr p))

variable {G : Digraph (PortVertex W H)} {K : Finset W} {c : W → Bool} {D : Finset H}

open scoped Classical in
/-- Interior vertices reachable from active sources after deleting the interior set. -/
noncomputable def reachable [Finite H] (G : Digraph (PortVertex W H)) (K : Finset W)
    (c : W → Bool) (D : Finset H) : Finset H :=
  letI := Fintype.ofFinite H
  Finset.univ.filter fun u => ReachAvoiding G (sourcePorts K c) (Sum.inl '' (D : Set H)) (.inl u)

@[simp] theorem mem_reachable [Finite H] {u : H} : u ∈ reachable G K c D ↔
    ReachAvoiding G (sourcePorts K c) (Sum.inl '' (D : Set H)) (.inl u) := by
  simp [reachable]

theorem reachable_step [Finite H] {u v : H} (hu : u ∈ reachable G K c D)
    (e : G.Adj (.inl u) (.inl v)) (hv : v ∉ D) : v ∈ reachable G K c D :=
  mem_reachable.mpr (.step (mem_reachable.mp hu) e (by simpa using hv))

/-- No arc from a reachable vertex enters an active sink after a successful separation. -/
theorem no_sink [Finite H]
    (cut : G.IsSeparator (sourcePorts K c) (sinkPorts K c) (Sum.inl '' (D : Set H)))
    {u : H} (hu : u ∈ reachable G K c D) {q} (hq : q ∈ portLabels K (fun w => !c w)) :
    ¬ G.Adj (.inl u) (.inr (.inr q)) := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hq
  exact fun e => isSeparator_iff_not_reachAvoiding.mp cut _
    (.step (mem_reachable.mp hu) e (by simp)) ⟨w, hw, rfl⟩

-- Project a blocker back to the original port graph. Deleted copies are charged
-- separately, since none of them can contribute to blocking an original row.
private theorem project_forward (s : PortShape G) {x : H} {Y}
    (b : Blocked (forward G) (D.disjSum {x}) (portLabels K c) Y) :
    ∃ Z : Finset (PortVertex W H), Z.card + Y.toLeft.toRight.card = Y.card ∧
      G.IsSeparator (sourcePorts K c) (Sum.inl '' (D : Set H)) Z ∧
      ((∃ u, ReachAvoiding G (sourcePorts K c) Z u ∧ G.Adj u (.inl x)) →
        x ∈ Y.toLeft.toRight) := by
  obtain ⟨R, hp, he, ht⟩ := blocked_iff.mp b
  let Z := Y.toLeft.toLeft.disjSum (Y.toRight.disjSum (∅ : Finset (W × Bool)))
  let side : PortVertex W H → Prop
    | .inl u => R (.inl (.inl u))
    | .inr (.inl p) => R (.inr p)
    | .inr (.inr _) => True
  have step (u) (v : H ⊕ H) (e : G.Adj u (.inl (Sum.elim id id v)))
      (r : side u) (hd : Sum.inl v ∉ Y) : R (.inl v) := by
    rcases u with u | (p | q)
    · exact he (.inl (.inl u)) v (Or.inr e) r hd
    · exact he (.inr p) v (Or.inr e) r hd
    · exact (s.sink q _ e).elim
  have reach : ∀ v, ReachAvoiding G (sourcePorts K c) Z v → side v := by
    intro v path
    induction path with
    | start hv hd =>
      obtain ⟨w, hw, rfl⟩ := hv
      exact hp (w, c w) (Finset.mem_map_of_mem _ hw) (by simpa [Z] using hd)
    | @step u v _ e hd ih =>
      rcases v with v | (p | q)
      · exact step u (.inl v) e ih (by simpa [Z] using hd)
      · exact (s.source u p e).elim
      · trivial
  refine ⟨Z, ?_, isSeparator_iff_not_reachAvoiding.mpr ?_, ?_⟩
  · have := Y.card_toLeft_add_card_toRight
    have := Y.toLeft.card_toLeft_add_card_toRight
    simp only [Z, Finset.card_disjSum, Finset.card_empty, Nat.add_zero]
    omega
  · rintro _ path ⟨u, hu, rfl⟩
    exact ht (.inl u) (Finset.inl_mem_disjSum.mpr hu) (reach _ path)
  · rintro ⟨u, path, e⟩
    by_contra hd
    exact ht (.inr x) (by simp)
      (step u (.inr x) e (reach _ path) (by simpa using hd))

/-- Blocking the separator rows and one extra copy from the sources costs at least
the size of the separator plus one. -/
theorem Canonical.forward_extra (h : Canonical G K c D) (s : PortShape G)
    {x : H} (hx : x ∈ D) :
    ∀ Y, Blocked (OCT.forward G) (D.disjSum {x}) (portLabels K c) Y →
      (D.disjSum {x}).card ≤ Y.card := by
  classical
  intro Y b
  obtain ⟨Z, size, blocks, copy⟩ := project_forward s b
  have cut : G.IsSeparator (sourcePorts K c) (sinkPorts K c) Z :=
    isSeparator_iff_not_reachAvoiding.mpr fun v r =>
      isSeparator_iff_not_reachAvoiding.mp h.cut v (r.of_isSeparator blocks)
  have low := h.minimum Z cut
  simp only [Finset.card_disjSum, Finset.card_singleton]
  by_contra! bad
  -- At the old cost the projected blocker cannot shrink the reachable side.
  have back := h.closest Z (by omega) cut (fun _ r => r.of_isSeparator blocks)
  have need : ¬ G.IsSeparator (sourcePorts K c) (sinkPorts K c)
      ((Sum.inl '' (D : Set H)) \ {.inl x}) := by
    intro sep
    let S : Finset (PortVertex W H) := D.map .inl
    have lt := Finset.card_erase_lt_of_mem (show Sum.inl x ∈ S from Finset.mem_map_of_mem _ hx)
    rw [show S.card = D.card from Finset.card_map _] at lt
    apply lt.not_ge (h.minimum _ ?_)
    rw [Finset.coe_erase, Finset.coe_map]
    exact sep
  obtain ⟨u, r, e⟩ := exists_reachable_predecessor h.cut (v := .inl x)
    (by simp [sourcePorts]) need
  have pos := Finset.card_pos.mpr ⟨x, copy ⟨u, back u r, e⟩⟩
  omega

/-- If the surviving originals on a closed source side exclude an undeleted
vertex, deleting just the original separator rows also blocks that vertex's copy. -/
theorem blocked_copyPattern {adj : H → H → Prop} {enter : P → H → Prop}
    {Q : Finset P} {x : H} (R : H → Prop) (hx : x ∉ D) (hv : ¬ R x)
    (step : ∀ a b, R a → adj a b → b ∉ D → R b)
    (start : ∀ p ∈ Q, ∀ b, enter p b → b ∉ D → R b) :
    Blocked (copyPattern adj enter) (D.disjSum {x}) Q ((D.disjSum ∅).disjSum ∅) := by
  let side : (H ⊕ H) ⊕ P → Prop
    | .inl (.inl a) => R a ∧ a ∉ D
    | .inl (.inr a) => a ≠ x
    | .inr p => p ∈ Q
  refine blocked_iff.mpr ⟨side, fun _ hp _ => hp, ?_, ?_⟩
  · intro u v e r hd
    rcases e with eq | e
    · exact eq ▸ r
    have go (live : Sum.elim id id v ∉ D) : R (Sum.elim id id v) := by
      rcases u with (u | u) | p
      · exact step u _ r.1 e live
      · exact e.elim
      · exact start p r _ e live
    rcases v with v | v
    · have hd' : v ∉ D := by simpa using hd
      exact ⟨go hd', hd'⟩
    · intro eq
      subst v
      exact hv (go hx)
  · rintro (v | v) hm r
    · exact r.2 (Finset.inl_mem_disjSum.mp hm)
    · exact r (by simpa using hm)

/-- An unreachable vertex outside the separator has a copy blocked by the original
deletion alone. This direction does not require minimality. -/
theorem forward_blocked [Finite H] {x : H} (hx : x ∉ D)
    (hv : x ∉ reachable G K c D) :
    ∃ Y, Blocked (forward G) (D.disjSum {x}) (portLabels K c) Y ∧
      Y.card < (D.disjSum {x}).card := by
  refine ⟨(D.disjSum ∅).disjSum ∅, ?_, by simp⟩
  refine blocked_copyPattern (fun v => v ∈ reachable G K c D) hx hv
    (fun _ _ r e live => reachable_step r e live) ?_
  intro p hp b e live
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hp
  exact mem_reachable.mpr (.step (.start (v := .inr (.inl (w, c w))) ⟨w, hw, rfl⟩
    (by simp)) e (by simpa using live))

/-- Blocking the separator rows from the sink ports in the reverse pattern costs
at least their count. -/
theorem Canonical.reverse (h : Canonical G K c D) (s : PortShape G) :
    ∀ Y, Blocked (OCT.reverse G) D (portLabels K (fun w => !c w)) Y → D.card ≤ Y.card := by
  intro Y b
  obtain ⟨R, hq, he, ht⟩ := blocked_iff.mp b
  let Z : Finset (PortVertex W H) := Y.toLeft.disjSum (Finset.disjSum ∅ Y.toRight)
  let side : PortVertex W H → Prop
    | .inl u => R (.inl u)
    | .inr (.inl _) => True
    | .inr (.inr q) => R (.inr q)
  have free : ∀ v, side v → v ∉ Sum.inl '' (D : Set H) := by
    rintro _ r ⟨u, hu, rfl⟩
    exact ht u hu r
  have back : ∀ u v, G.Adj u v → u ∉ Z → side v → side u := by
    rintro (u | (p | q)) v e hu rv
    · have nd : Sum.inl u ∉ Y := by simpa [Z] using hu
      rcases v with v | (p | q)
      · exact he (.inl v) u (.inr e) rv nd
      · exact (s.source _ p e).elim
      · exact he (.inr q) u (.inr e) rv nd
    · trivial
    · exact (s.sink q _ e).elim
  have transfer : ∀ v, ReachAvoiding G (sourcePorts K c) Z v → side v →
      ReachAvoiding G (sourcePorts K c) (Sum.inl '' (D : Set H)) v := by
    intro v path
    induction path with
    | start hv _ => exact fun rv => .start hv (free _ rv)
    | step prev e _ ih =>
      exact fun rv => .step (ih (back _ _ e prev.notMem rv)) e (free _ rv)
  have sep : G.IsSeparator (sourcePorts K c) (sinkPorts K c) Z := by
    apply isSeparator_iff_not_reachAvoiding.mpr
    rintro _ path ⟨w, hw, rfl⟩
    have live : Sum.inr (w, !c w) ∉ Y := by simpa [Z] using path.notMem
    have r := hq (w, !c w) (Finset.mem_map_of_mem _ hw) live
    exact isSeparator_iff_not_reachAvoiding.mp h.cut _ (transfer _ path r) ⟨w, hw, rfl⟩
  simpa only [Z, Finset.card_disjSum, Finset.card_empty, Nat.zero_add,
    Finset.card_toLeft_add_card_toRight] using h.minimum Z sep

-- A direct source arc reaches the copy even if its original is deleted. Deleting
-- the source instead blocks the copy.
private example :
    let G := portGraph (fun (_ _ : Unit) => False) (fun (_ _ : Unit) => True) (fun _ => false)
    let X : Finset (Unit ⊕ Unit) := {.inr ()}
    let Q : Finset (Unit × Bool) := {((), false)}
    Blocked (forward G) X Q {.inr ((), false)} ∧
      ¬ Blocked (forward G) X Q {.inl (.inl ())} := by
  dsimp only
  refine ⟨blocked_iff.mpr ⟨fun _ => False, ?_, fun _ _ _ r _ => r, fun _ _ => id⟩, ?_⟩
  · intro p hp hd
    exact hd (by simpa using hp)
  · intro b
    obtain ⟨R, hp, he, ht⟩ := blocked_iff.mp b
    exact ht (.inr ()) (by simp) (he (.inr ((), false)) (.inr ()) (Or.inr ⟨trivial, rfl⟩)
      (hp _ (by simp) (by simp)) (by simp))

end Cslib.Complexity.OCT
