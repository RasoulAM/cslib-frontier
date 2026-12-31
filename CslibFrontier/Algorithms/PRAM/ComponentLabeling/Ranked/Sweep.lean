/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ForestProgram
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Banks
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Calendar
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.DyadicTables
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Schedule
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ThreadTables
import CslibFrontier.Computability.PRAM.BatchEmbedding

/-!
# From circular adjacency to binary forest marks

The phase schedule uses the initial circular successors computed by the
adjacency program. Copy the three root columns and zero the report numbers
in one barrier. After the schedule, replace the enable flags with binary
forest marks. Both passes work on any initial scratch contents.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Ranked

open Multigraph Algorithms.ChongHanLam DyadicTables
open Segmented (mergeSteps mergeRegs)

variable {n m H w R M : ℕ} {ends : Fin m → Sym2 (Fin n)} {lv rv : Fin m → Fin n}
  {S : Finset (Fin m)}

/-- Storage shared by the adjacency, phase and labeling passes. -/
abbrev Name (m H : ℕ) := ForestLabels.Name ⊕ Overlap.Bank m H

/-- Length of each array. -/
@[expose] def size (n m H : ℕ) : Name m H → ℕ :=
  Sum.elim (ForestLabels.size n m) (Segmented.rows (2 * m))

/-- A complete table snapshot. -/
abbrev View (m H : ℕ) := Name m H → ℕ → ℕ

/-- Ranked input graph with one enable flag per slot. -/
@[expose] def Input (lv rv : Fin m → Fin n) (S : Finset (Fin m)) (ρ : View m H) : Prop :=
  (∀ e : Fin m, ρ (.inl .left) e = lv e) ∧ (∀ e : Fin m, ρ (.inl .right) e = rv e) ∧
    ∀ e : Fin m, ρ (.inl .mark) e ≠ 0 ↔ e ∈ S

/-- Binary marks in increasing weight order. -/
@[expose] def Marks (F : Finset (Fin m)) (ρ : View m H) : Prop :=
  ∀ e : Fin m, ρ (.inl .mark) e = if e ∈ F then 1 else 0

/-- Initial adjacency lists and the sentinel above all ranks. -/
private def seed (m : ℕ) (ρ : View m H) : Rows :=
  ⟨fun i => ρ (.inl .mark) (i / 2), ρ (.inl .nxt), fun _ => m⟩

/-- Columns to initialize. -/
private def roots (m H : ℕ) : List (Name m H) :=
  [.inr (.root .pres), .inr (.root .succ), .inr (.root .thr), .inr .journal]

/-- Input expressions, with unused journal entries initialized to zero. -/
private def beginTerm (m : ℕ) (a : Name m H) (i : ℕ) : TableTerm (Name m H) :=
  match a with
  | .inr (.root .pres) => .get (.inl .mark) (.lit (i / 2))
  | .inr (.root .succ) => .get (.inl .nxt) (.lit i)
  | .inr (.root .thr) => .lit m
  | _ => .lit 0

/-- Turn positive report numbers into ones. -/
private def markTerm (e : ℕ) : TableTerm (Name m H) :=
  .lt (.lit 0) (.get (.inr .journal) (.lit e))

/-- The complete marking pass. -/
def sweep (m H : ℕ) : List (List (Batch (Name m H))) :=
  [Batch.many (2 * m) (roots m H) (beginTerm m)] ++
    Batch.embed Sum.inr (Overlap.schedule m H) ++ [[Batch.fill (.inl .mark) m markTerm]]

theorem sweep_length (m H : ℕ) : (sweep m H).length ≤ 2 + Overlap.duration H := by
  simp only [sweep, List.length_append, List.length_singleton, Batch.length_embed]
  have := Overlap.schedule_length m H
  omega

variable {ρ : View m H}

/-- Preserve the forest tables and choose the root values. -/
private def initialized (m : ℕ) (ρ : View m H) : View m H
  | .inr (.root f) => Overlap.column (seed m ρ) f
  | .inr .journal => fun _ => 0
  | a => ρ a

private theorem seed_spec (m : ℕ) (ρ : View m H) :
    Overlap.Initial m (seed m ρ) (initialized m ρ ∘ Sum.inr) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

open Finset in
private theorem lighterAt_lt (g : Graph ends lv rv S m id) (x : Fin n) (e : Fin m)
    (he : e ∈ S) (hx : x ∈ ends e) :
    #(lighterAt ends (fun j : Fin m => j.val) S x e) < min (n - 1) S.card := by
  let I := S.filter fun f => x ∈ ends f
  have strict : lighterAt ends (fun j : Fin m => j.val) S x e ⊂ I := by
    refine ⟨fun f hf => ?_, fun sub => ?_⟩
    · obtain ⟨h, h', _⟩ := mem_lighterAt.mp hf
      exact mem_filter.mpr ⟨h, h'⟩
    · exact lt_irrefl _ (mem_lighterAt.mp (sub (mem_filter.mpr ⟨he, hx⟩))).2.2
  refine (card_lt_card strict).trans_le (le_min ?_ (card_le_card (filter_subset _ _)))
  have sub : I.image ends ⊆ (univ.erase x).image (fun y => s(x, y)) := by
    intro _ hit
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hit
    obtain ⟨hs, hxf⟩ := mem_filter.mp hf
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hxf
    have ne : y ≠ x := by
      rintro rfl
      exact g.loopless f hs (hy ▸ Sym2.mk_isDiag_iff.mpr rfl)
    exact mem_image.mpr ⟨y, mem_erase.mpr ⟨ne, mem_univ _⟩, hy.symm⟩
  have hinj : Set.InjOn ends I := g.simple.mono (filter_subset _ _)
  rw [← card_image_of_injOn hinj]
  simpa using (card_le_card sub).trans card_image_le

/-- Every component lies in the support together with a possible isolated vertex. -/
private theorem component_lt
    (hc : min (n - 1) S.card ≤ Dyadic.cap (2 ^ H) 0) (v : Fin n) :
    (joined ends S v).ncard < 2 ^ (2 ^ H + 1) := by
  have bound := (Set.ncard_le_ncard (joined_subset_insert_support ends S v)).trans
    (Set.ncard_insert_le ..)
  rw [Set.ncard_coe_finset] at bound
  have := card_support_le ends S
  have := (Set.ncard_le_card (joined ends S v)).trans_eq (Nat.card_fin n)
  rw [Dyadic.root_cap] at hc
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (2 ^ H)
  omega

variable (W : Overlap.Width m H w)
include W

private theorem begin_spec (ρ : View m H) (n : ℕ) :
    Batch.Step (size n m H) w (Overlap.lanes m H) mergeSteps mergeRegs ρ
      (Batch.many (2 * m) (roots m H) (beginTerm m)) (initialized m ρ) := by
  refine Batch.many_spec (by simp [roots]) ?_ W.slots (le_max_left _ _)
    ?_ ?_
  · intro a ha
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rfl
  · rintro (a | (f | _ | ⟨j, a⟩)) ha
    · rfl
    · cases f <;> simp [roots] at ha
    · simp [roots] at ha
    · rfl
  · intro a ha i hi
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      refine ⟨?_, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    · exact .get (.lit (W.index (by omega))) (show i / 2 < m by omega)
    · exact .get (.lit (W.index hi)) hi
    · exact .lit (W.index (by omega))
    · exact .lit (WordRAM.fits_zero w)

private theorem mark_spec (n : ℕ) {F : Finset (Fin m)}
    (h : ∀ e : Fin m, ρ (.inr .journal) e ≠ 0 ↔ e ∈ F) :
    ∃ σ, Batch.Step (size n m H) w (Overlap.lanes m H) mergeSteps mergeRegs ρ
      [Batch.fill (.inl .mark) m markTerm] σ ∧ Marks F σ ∧
      ∀ a, a ≠ .mark → σ (.inl a) = ρ (.inl a) := by
  let flag := fun e => if 0 < ρ (.inr .journal) e then 1 else 0
  have fill : Batch.Effect (size n m H) w mergeSteps mergeRegs ρ
      (Batch.fill (.inl .mark) m markTerm) flag := by
    refine Batch.effect_fill rfl (Nat.le_trans (by omega) W.slots) ?_
    intro e he
    have le : e < 2 * m := by omega
    have idx : TableTerm.Computes (size n m H) w ρ (.lit e) e := .lit (W.index le)
    exact ⟨TableTerm.Computes.lt (.lit (WordRAM.fits_zero w)) (idx.get le),
      Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  refine ⟨_, fill.step ((show m ≤ 4 * (2 * m) by omega).trans (le_max_left _ _)), ?_, ?_⟩
  · intro e
    change Function.update ρ (.inl .mark) flag (.inl .mark) e = _
    rw [Function.update_self]
    simp only [flag, Nat.pos_iff_ne_zero, h]
  · exact fun _ ne => Function.update_of_ne (mt Sum.inl.inj ne) _ _

/-- The marked set is the greedy forest of the enabled ranked edges. -/
theorem sweep_spec (g : Graph ends lv rv S m id) (input : Input lv rv S ρ)
    (hr : 2 * m ≤ 2 ^ R) (cap : min (n - 1) S.card ≤ Dyadic.cap (2 ^ H) 0)
    (next : ρ (.inl .nxt) = ForestLabels.nxt m R (ρ (.inl .left)) (ρ (.inl .right))
      (ρ (.inl .mark))) :
    let F := msf ends (fun j : Fin m => j.val) S
    ∃ σ, Batch.Run (size n m H) w (Overlap.lanes m H) mergeSteps mergeRegs ρ (sweep m H) σ ∧
      Marks F σ ∧ ∀ a, a ≠ .mark → σ (.inl a) = ρ (.inl a) := by
  intro F
  have root : ListPhase.Encodes m (seed m ρ).pres (seed m ρ).succ (seed m ρ).thr ends lv rv
      (initial ends (fun e : Fin m => e.val) S (Dyadic.cap (2 ^ H) 0)) := by
    simp only [seed, next]
    exact ListPhase.encodes_initial_of_lt (fun x e he hx => (lighterAt_lt g x e he hx).trans_le cap)
      hr g.endpoints input.1 input.2.1 input.2.2 g.loopless
  obtain ⟨τ, run, done⟩ := Overlap.forest_spec W g root (component_lt cap)
    (seed_spec m ρ)
  let μ : View m H := Sum.elim (ρ ∘ Sum.inl) τ
  have phase : Batch.Run (size n m H) w (Overlap.lanes m H) mergeSteps mergeRegs (initialized m ρ)
      (Batch.embed Sum.inr (Overlap.schedule m H)) μ := by
    refine Batch.Run.embed (len := size n m H) (fun _ _ h => Sum.inr.inj h) run rfl rfl ?_
    rintro (b | b) hb
    · rfl
    · exact (hb ⟨b, rfl⟩).elim
  obtain ⟨σ, mark, flags, keep⟩ := mark_spec W (ρ := μ) n (F := F) done
  exact ⟨σ, (((begin_spec W ρ n).run.append phase).append mark.run), flags, keep⟩

end Cslib.PRAM.ComponentLabeling.Ranked
