/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Basic
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.DeadCell
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Padding
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Tactic.PolyTime

/-!
# Variants of the avoider-enforcer problem

Two restrictions on the sizes of the avoider sets, and two winner-preserving transformations of
instances.

* `Cslib.Complexity.AvoiderEnforcerAtMost k`: the instances whose avoider sets are lists of at most
  `k` entries.
* `Cslib.Complexity.AvoiderEnforcerUniform k`: the `k`-uniform instances, whose avoider sets are
  lists of `k` distinct cells.
* `Cslib.Complexity.AvoiderEnforcerInstance.flipFirst` adds a dead cell, one in no avoider set, and
  passes the first move to the other player. The winner does not change
  (`Cslib.GameTheory.Positional.avoiderWinsAt_insert_dead_iff`), and neither do the avoider sets.
  So a restriction on the avoider sets that is hard for one first player is hard for the other.
* `Cslib.Complexity.AvoiderEnforcerInstance.uniformize k` makes an instance with avoider sets of at
  most `k` entries `k`-uniform. It removes repeated entries and entries that are not cells from
  every avoider set, and then pads `k` times: each round adds two new cells `a₁` and `a₂`, and
  replaces every avoider set `S` of fewer than `k` cells by `S ∪ {a₁}` and `S ∪ {a₂}`, and every
  other one by two copies of itself. Padding does not change the winner
  (`Cslib.GameTheory.Positional.avoiderWinsAt_pad_iff`). This is a variant of the construction
  of [Gledel and Oijid, Lemma 15 and Corollary 16][GledelOijid2023], which pads only the sets of
  the least size in each round.

## Main definitions

* `Cslib.Complexity.AvoiderEnforcerAtMost`, `Cslib.Complexity.AvoiderEnforcerUniform`: the
  restricted problems.
* `Cslib.Complexity.AvoiderEnforcerInstance.flipFirst`: a dead cell, and the other player first.
* `Cslib.Complexity.AvoiderEnforcerInstance.uniformize`: padding to a `k`-uniform instance.

## Main results

* `Cslib.Complexity.AvoiderEnforcerInstance.flipFirst_mem_iff`: `flipFirst` keeps the winner.
* `Cslib.Complexity.AvoiderEnforcerInstance.uniformize_mem_iff`,
  `Cslib.Complexity.AvoiderEnforcerInstance.uniformize_uniform`: `uniformize k` keeps the winner,
  and its result is `k`-uniform when the avoider sets have at most `k` entries.
* `Cslib.Complexity.AvoiderEnforcerInstance.computableInPolyTime_flipFirst`,
  `Cslib.Complexity.AvoiderEnforcerInstance.computableInPolyTime_uniformize`: both are
  polynomial-time.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.Complexity

open GameTheory.Positional

/-- **Avoider-enforcer with avoider sets of at most `k` entries**: the instances of
`Cslib.Complexity.AvoiderEnforcer` whose avoider sets are lists of at most `k` entries. -/
@[expose] def AvoiderEnforcerAtMost (k : ℕ) : Set AvoiderEnforcerInstance :=
  {x | x ∈ AvoiderEnforcer ∧ ∀ s ∈ x.sets, s.length ≤ k}

/-- **`k`-uniform avoider-enforcer**: the instances of `Cslib.Complexity.AvoiderEnforcer` whose
avoider sets are lists of `k` distinct cells. -/
@[expose] def AvoiderEnforcerUniform (k : ℕ) : Set AvoiderEnforcerInstance :=
  {x | x ∈ AvoiderEnforcer ∧ ∀ s ∈ x.sets, s.length = k ∧ s.Nodup ∧ ∀ c ∈ s, c ∈ x.cells}

namespace AvoiderEnforcerInstance

variable (x : AvoiderEnforcerInstance)

/-- A number above every cell and every entry of an avoider set. -/
private def fresh : ℕ := (x.cells ++ x.sets.flatten).foldl max 0 + 1

variable {x}

private theorem lt_fresh_of_mem_cells {c : ℕ} (hc : c ∈ x.cells) : c < x.fresh :=
  Nat.lt_succ_of_le (List.mem_le_foldl_max (List.mem_append_left _ hc))

private theorem lt_fresh_of_mem_sets {s : List ℕ} (hs : s ∈ x.sets) {c : ℕ} (hc : c ∈ s) :
    c < x.fresh :=
  Nat.lt_succ_of_le
    (List.mem_le_foldl_max (List.mem_append_right _ (List.mem_flatten.2 ⟨s, hs, hc⟩)))

variable (x)

/-- **A dead cell, and the other player first**: the instance with a new cell, above every cell
and every entry of an avoider set, so in no avoider set, and with the first move passed to the
other player. -/
def flipFirst : AvoiderEnforcerInstance :=
  ⟨x.fresh :: x.cells, x.sets, !x.avoiderFirst⟩

variable {x}

theorem sets_flipFirst : x.flipFirst.sets = x.sets := by
  simp [flipFirst]

theorem avoiderFirst_flipFirst : x.flipFirst.avoiderFirst = !x.avoiderFirst := by
  simp [flipFirst]

theorem mem_cells_flipFirst {c : ℕ} (hc : c ∈ x.cells) : c ∈ x.flipFirst.cells := by
  simp [flipFirst, hc]

/-- **`flipFirst` keeps the winner.** -/
theorem flipFirst_mem_iff : x.flipFirst ∈ AvoiderEnforcer ↔ x ∈ AvoiderEnforcer := by
  have hz (s : List ℕ) (hs : s ∈ x.sets) : x.fresh ∉ s := fun h =>
    (lt_fresh_of_mem_sets hs h).false
  have hzF : x.fresh ∉ x.board := fun h =>
    (lt_fresh_of_mem_cells (List.mem_toFinset.1 h)).false
  have hboard : x.flipFirst.board = insert x.fresh x.board := by
    simp [board, flipFirst]
  have hsets : x.flipFirst.avoiderSets = x.avoiderSets := by
    funext j
    ext c
    simp only [avoiderSets, hboard, Finset.mem_inter, List.mem_toFinset, Finset.mem_insert]
    refine and_congr_right fun hc => or_iff_right fun h => hz _ (List.getElem_mem j.isLt) ?_
    exact h ▸ hc
  have hfirst : x.flipFirst.first = x.first.other := by
    cases h : x.avoiderFirst <;> simp [first, flipFirst, h, Role.other]
  rw [mem_AvoiderEnforcer, mem_AvoiderEnforcer, avoiderWins_iff_avoiderWinsAt,
    avoiderWins_iff_avoiderWinsAt, hboard, hsets, hfirst]
  refine (avoiderWinsAt_insert_dead_iff (fun j h => ?_) hzF (Finset.disjoint_empty_right _)).trans
    (by cases x.first <;> rfl)
  simp only [avoiderSets, Finset.mem_inter, List.mem_toFinset] at h
  exact hz _ (List.getElem_mem j.isLt) h.1

/-- Membership passes to an instance with the same board and first player, each of whose avoider
sets contains one of the instance. -/
private theorem mem_AvoiderEnforcer_of_sets {y : AvoiderEnforcerInstance} (hb : y.board = x.board)
    (hf : y.first = x.first) (h : ∀ j, ∃ i, x.avoiderSets i ⊆ y.avoiderSets j)
    (hx : x ∈ AvoiderEnforcer) : y ∈ AvoiderEnforcer := by
  rw [mem_AvoiderEnforcer, avoiderWins_iff_avoiderWinsAt] at hx ⊢
  rw [hb, hf]
  exact hx.of_sets fun M hM j hj => (h j).elim fun i hi => hM i (hi.trans hj)

variable (x) (k : ℕ)

/-- Keeps the entries of each avoider set that are cells, once each. -/
private def normalizeSets : AvoiderEnforcerInstance :=
  ⟨x.cells, x.sets.map fun s => (s.filter fun c => c ∈ x.cells).dedup, x.avoiderFirst⟩

variable {x}

private theorem avoiderSets_normalizeSets (j : ℕ) (h₁ : j < x.sets.length)
    (h₂ : j < x.normalizeSets.sets.length) :
    x.normalizeSets.avoiderSets ⟨j, h₂⟩ = x.avoiderSets ⟨j, h₁⟩ := by
  ext c
  simp [avoiderSets, board, normalizeSets]

private theorem normalizeSets_mem_iff :
    x.normalizeSets ∈ AvoiderEnforcer ↔ x ∈ AvoiderEnforcer := by
  have hl : x.normalizeSets.sets.length = x.sets.length := List.length_map ..
  constructor
  · exact mem_AvoiderEnforcer_of_sets rfl rfl fun ⟨j, hj⟩ =>
      ⟨⟨j, hl ▸ hj⟩, (avoiderSets_normalizeSets (x := x) j hj _).le⟩
  · exact mem_AvoiderEnforcer_of_sets rfl rfl fun ⟨j, hj⟩ =>
      ⟨⟨j, hl.symm ▸ hj⟩, (avoiderSets_normalizeSets (x := x) j _ hj).ge⟩

variable (x)

/-- An avoider set `s` of fewer than `k` entries, padded by the entry `a`. -/
private def padSet (a : ℕ) (s : List ℕ) : List ℕ := if s.length < k then a :: s else s

/-- **One round of padding**: two new cells `a₁ = x.fresh` and `a₂ = x.fresh + 1`, and each
avoider set `S` of fewer than `k` entries replaced by `S ∪ {a₁}` and `S ∪ {a₂}`, every other one
by two copies of itself. -/
private def padStep : AvoiderEnforcerInstance :=
  ⟨x.cells ++ [x.fresh, x.fresh + 1],
    x.sets.map (padSet k x.fresh) ++ x.sets.map (padSet k (x.fresh + 1)), x.avoiderFirst⟩

variable {x} {k}

/-- The padded sets of the strategy layer, for `padStep`. -/
private abbrev padSetsOf (x : AvoiderEnforcerInstance) (k : ℕ) :=
  padSets x.avoiderSets (fun j => decide (x.sets[j].length < k)) x.fresh (x.fresh + 1)

private theorem padStep_sets_length :
    (x.padStep k).sets.length = x.sets.length + x.sets.length := by
  simp [padStep]

/-- The avoider sets of `padStep` are the padded sets of the strategy layer: the first half pads
by `x.fresh`, the second by `x.fresh + 1`. -/
private theorem avoiderSets_padStep (j : Fin x.sets.length) :
    (x.padStep k).avoiderSets ⟨j, by rw [padStep_sets_length]; omega⟩ = padSetsOf x k (.inl j) ∧
      (x.padStep k).avoiderSets ⟨x.sets.length + j, by rw [padStep_sets_length]; omega⟩ =
        padSetsOf x k (.inr j) := by
  have hz {a : ℕ} (ha : x.fresh ≤ a) {s : List ℕ} (hs : s ∈ x.sets) : a ∉ s := fun h =>
    (lt_fresh_of_mem_sets hs h).not_ge ha
  have hb : (x.padStep k).board = insert x.fresh (insert (x.fresh + 1) x.board) := by
    ext c
    simp [board, padStep]
  have key {a : ℕ} (ha : x.fresh ≤ a) (ha' : a ≤ x.fresh + 1) (j : Fin x.sets.length) :
      (padSet k a x.sets[j]).toFinset ∩ (x.padStep k).board =
        if decide (x.sets[j].length < k) then insert a (x.avoiderSets j) else x.avoiderSets j := by
    have h₁ := hz (a := x.fresh) le_rfl (List.getElem_mem j.isLt)
    have h₂ := hz (a := x.fresh + 1) (Nat.le_succ _) (List.getElem_mem j.isLt)
    have ha₂ : a = x.fresh ∨ a = x.fresh + 1 := by omega
    rw [hb]
    ext c
    by_cases hc : c ∈ x.sets[(j : ℕ)]
    · have hc₁ : c ≠ x.fresh := fun h => h₁ (h ▸ hc)
      have hc₂ : c ≠ x.fresh + 1 := fun h => h₂ (h ▸ hc)
      have hca : c ≠ a := by rcases ha₂ with rfl | rfl <;> assumption
      simp only [padSet, avoiderSets, board, decide_eq_true_eq]
      split_ifs <;> simp [hc, hc₁, hc₂, hca]
    · simp only [padSet, avoiderSets, board, decide_eq_true_eq]
      split_ifs
      · rcases ha₂ with rfl | rfl
        · simp [hc]
          tauto
        · simp [hc]
      · simp [hc]
  constructor
  · rw [padSetsOf, padSets, ← key le_rfl (Nat.le_succ _) j, avoiderSets]
    congr 2
    simp only [padStep, Fin.getElem_fin]
    rw [List.getElem_append_left (by simp), List.getElem_map]
  · rw [padSetsOf, padSets, ← key (Nat.le_succ _) le_rfl j, avoiderSets]
    congr 2
    simp only [padStep, Fin.getElem_fin]
    rw [List.getElem_append_right (by simp)]
    simp

/-- **One round of padding keeps the winner.** -/
private theorem padStep_mem_iff : x.padStep k ∈ AvoiderEnforcer ↔ x ∈ AvoiderEnforcer := by
  have hz {a : ℕ} (ha : x.fresh ≤ a) (j : Fin x.sets.length) : a ∉ x.avoiderSets j := fun h =>
    (lt_fresh_of_mem_sets (List.getElem_mem j.isLt)
      (List.mem_toFinset.1 (Finset.mem_inter.1 h).1)).not_ge ha
  have hF {a : ℕ} (ha : x.fresh ≤ a) : a ∉ x.board := fun h =>
    (lt_fresh_of_mem_cells (List.mem_toFinset.1 h)).not_ge ha
  have hb : (x.padStep k).board = insert x.fresh (insert (x.fresh + 1) x.board) := by
    ext c
    simp [board, padStep]
  have hl := padStep_sets_length (x := x) (k := k)
  have hsplit (j : Fin (x.padStep k).sets.length) : ∃ σ, (x.padStep k).avoiderSets j =
      padSetsOf x k σ := by
    by_cases hj : (j : ℕ) < x.sets.length
    · exact ⟨.inl ⟨j, hj⟩, (avoiderSets_padStep ⟨j, hj⟩).1⟩
    · have hj' : (j : ℕ) - x.sets.length < x.sets.length := by omega
      refine ⟨.inr ⟨_, hj'⟩, ?_⟩
      rw [← (avoiderSets_padStep ⟨_, hj'⟩).2]
      congr 1
      ext
      simp only
      omega
  have hlost (M : Finset ℕ) : (∀ j, ¬ (x.padStep k).avoiderSets j ⊆ M) ↔
      ∀ σ, ¬ padSetsOf x k σ ⊆ M := by
    refine ⟨fun h σ => ?_, fun h j => (hsplit j).elim fun σ hσ => hσ ▸ h σ⟩
    cases σ with
    | inl j => exact (avoiderSets_padStep j).1 ▸ h _
    | inr j => exact (avoiderSets_padStep j).2 ▸ h _
  rw [mem_AvoiderEnforcer, mem_AvoiderEnforcer, avoiderWins_iff_avoiderWinsAt,
    avoiderWins_iff_avoiderWinsAt, hb, ← avoiderWinsAt_pad_iff (pad := fun j =>
      decide (x.sets[j].length < k)) (Nat.succ_ne_self _).symm (hz le_rfl) (hz (Nat.le_succ _))
      (hF le_rfl) (hF (Nat.le_succ _))]
  have hfirst : (x.padStep k).first = x.first := rfl
  rw [hfirst]
  exact ⟨.of_sets fun M hM => (hlost M).1 hM, .of_sets fun M hM => (hlost M).2 hM⟩

/-- The avoider sets of `x` are lists of distinct cells, of at most `k` and at least `min k r`
entries: the invariant of `r` rounds of padding. -/
private def Padded (k r : ℕ) (x : AvoiderEnforcerInstance) : Prop :=
  ∀ s ∈ x.sets, s.Nodup ∧ (∀ c ∈ s, c ∈ x.cells) ∧ min k r ≤ s.length ∧ s.length ≤ k

private theorem Padded.step {r : ℕ} (h : Padded k r x) : Padded k (r + 1) (x.padStep k) := by
  have hmem {a : ℕ} {s : List ℕ} (hs : s ∈ x.sets.map (padSet k a)) (ha : x.fresh ≤ a)
      (ha' : a ≤ x.fresh + 1) : s.Nodup ∧ (∀ c ∈ s, c ∈ (x.padStep k).cells) ∧
        min k (r + 1) ≤ s.length ∧ s.length ≤ k := by
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
    obtain ⟨hn, hc, h₁, h₂⟩ := h s hs'
    have hcells {c : ℕ} (hc' : c ∈ x.cells) : c ∈ (x.padStep k).cells :=
      List.mem_append_left _ hc'
    have ha₁ : a ∈ (x.padStep k).cells := List.mem_append_right _ (by simp; omega)
    unfold padSet
    split_ifs with hk
    · refine ⟨List.nodup_cons.2 ⟨fun ha₂ => (lt_fresh_of_mem_sets hs' ha₂).not_ge ha, hn⟩,
        fun c hc' => ?_, by simp; omega, by simp; omega⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact ha₁
      · exact hcells (hc c hc')
    · exact ⟨hn, fun c hc' => hcells (hc c hc'), by omega, h₂⟩
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact hmem hs le_rfl (Nat.le_succ _)
  · exact hmem hs (Nat.le_succ _) le_rfl

variable (x k)

/-- **Padding to a `k`-uniform instance**: the entries of each avoider set that are cells, once
each, then `k` rounds of padding, each with two new cells, of every avoider set of fewer than `k`
entries. -/
def uniformize : AvoiderEnforcerInstance := (padStep · k)^[k] x.normalizeSets

variable {x k}

private theorem iterate_padStep_mem_iff (r : ℕ) (y : AvoiderEnforcerInstance) :
    (padStep · k)^[r] y ∈ AvoiderEnforcer ↔ y ∈ AvoiderEnforcer := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', padStep_mem_iff, ih]

private theorem Padded.iterate {r : ℕ} {y : AvoiderEnforcerInstance} (h : Padded k 0 y) :
    Padded k r ((padStep · k)^[r] y) := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.step

/-- **`uniformize k` keeps the winner.** -/
theorem uniformize_mem_iff : x.uniformize k ∈ AvoiderEnforcer ↔ x ∈ AvoiderEnforcer :=
  (iterate_padStep_mem_iff k _).trans normalizeSets_mem_iff

/-- `uniformize k` keeps the first player. -/
theorem avoiderFirst_uniformize : (x.uniformize k).avoiderFirst = x.avoiderFirst := by
  suffices ∀ r (y : AvoiderEnforcerInstance), ((padStep · k)^[r] y).avoiderFirst = y.avoiderFirst
    from this k _
  intro r
  induction r with
  | zero => exact fun _ => rfl
  | succ r ih => exact fun y => (ih _).trans rfl

/-- **`uniformize k` is `k`-uniform** on instances whose avoider sets have at most `k` entries. -/
theorem uniformize_uniform (h : ∀ s ∈ x.sets, s.length ≤ k) :
    ∀ s ∈ (x.uniformize k).sets, s.length = k ∧ s.Nodup ∧ ∀ c ∈ s, c ∈ (x.uniformize k).cells := by
  have h0 : Padded k 0 x.normalizeSets := by
    intro s hs
    obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
    exact ⟨List.nodup_dedup _,
      fun c hc => of_decide_eq_true (List.mem_filter.1 (List.mem_dedup.1 hc)).2,
      by simp, ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)).trans (h s hs')⟩
  intro s hs
  obtain ⟨hn, hc, h₁, h₂⟩ := Padded.iterate (r := k) h0 s hs
  exact ⟨le_antisymm h₂ (by simpa using h₁), hn, hc⟩

/-! ### Polynomial time -/

open Turing.MultiTapeTM

private theorem computableInPolyTime_fresh :
    ComputableInPolyTime fresh encAvoiderEnforcer encNat :=
  .binary_add' (.binary_foldl_max 0 (by polytime)) (by polytime)

/-- `flipFirst` is computable in polynomial time. -/
theorem computableInPolyTime_flipFirst :
    ComputableInPolyTime flipFirst encAvoiderEnforcer encAvoiderEnforcer := by
  have := computableInPolyTime_fresh
  unfold flipFirst
  polytime

/-- `uniformize k` is computable in polynomial time. -/
theorem computableInPolyTime_uniformize (k : ℕ) :
    ComputableInPolyTime (uniformize · k) encAvoiderEnforcer encAvoiderEnforcer := by
  have := computableInPolyTime_fresh
  have hp : ComputableInPolyTime (padStep · k) encAvoiderEnforcer encAvoiderEnforcer := by
    unfold padStep padSet
    polytime
  have hn : ComputableInPolyTime normalizeSets encAvoiderEnforcer encAvoiderEnforcer := by
    unfold normalizeSets
    polytime
  have hi (r : ℕ) : ComputableInPolyTime (padStep · k)^[r] encAvoiderEnforcer
      encAvoiderEnforcer := by
    induction r with
    | zero => exact .id'
    | succ r ih => rw [Function.iterate_succ']; exact hp.comp ih
  exact (hi k).comp hn

end AvoiderEnforcerInstance

end Cslib.Complexity
