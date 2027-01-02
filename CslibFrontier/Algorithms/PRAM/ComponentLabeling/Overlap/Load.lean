/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Snapshots

/-!
# Loading a phase in one barrier

The workspace copies its parent and compares the journal with the parent's
report prefix. At the first barrier after the copy the whole phase remains.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open Algorithms.ChongHanLam.Dyadic (received)
open ListPhase
open Segmented (mergeSteps mergeRegs rows)

variable {H m w i t q : ℕ} {j : Fin H} {A : History m H} {ρ : View m H}

/-- An expression over the common snapshot. -/
abbrev Term (m H : ℕ) := TableTerm (Bank m H)

/-- Read the field at a node or the root. -/
@[expose] def read (j : ℕ) (f : Field) (i : ℕ) : Term m H :=
  .get (source H j f) (.lit i)

/-- Evaluation over the shared tables. -/
abbrev Eval (m w : ℕ) (ρ : View m H) (e : Term m H) (x : ℕ) :=
  e.Computes (rows (2 * m)) w ρ x

/-- A group's obligations for one barrier. -/
@[expose] def Advances (A : History m H) (w t : ℕ) (ρ : View m H) (g : Group H)
    (bs : List (Batch (Bank m H))) : Prop :=
  ∃ σ, Batch.Step (rows (2 * m)) w (charge m g) mergeSteps mergeRegs ρ bs σ ∧
    (∀ b ∈ bs, owner b.table = g) ∧ Local A w (t + 1) σ g

/-- Phase input columns at a given width. -/
private def inputs (j : Fin H) : List (Bank m H) :=
  [.pool j (.inl .pres), .pool j (.inl .succ), .pool j (.inl .thr), .pool j (.inl .inI)]

/-- Copy three lists and compute the incoming flag at an edge. -/
private def loadTerm (j q : ℕ) (a : Bank m H) (i : ℕ) : Term m H :=
  match a with
  | .pool _ (.inl .pres) => read (j + 1) .pres i
  | .pool _ (.inl .succ) => read (j + 1) .succ i
  | .pool _ (.inl .thr) => read (j + 1) .thr i
  | .pool _ (.inl .inI) => .lt (.lit (received (2 ^ (j + 1)) (q / 2))) (.get .journal (.lit i))
  | _ => .lit 0

/-- Start one phase. -/
def load (m : ℕ) (j : Fin H) (q : ℕ) : List (Batch (Bank m H)) :=
  Batch.many (2 * m) (inputs j) (loadTerm j q)

private def loaded (j : Fin H) (a : ListPhase.Input) (ρ : View m H) : View m H :=
  fun b => if b = .pool j (.inl .pres) then a.pres
    else if b = .pool j (.inl .succ) then a.succ
    else if b = .pool j (.inl .thr) then a.thr
    else if b = .pool j (.inl .inI) then a.inI else ρ b

private theorem loaded_good (A : History m H) (j : Fin H) (q : ℕ) (ρ : View m H) :
    Machine.Inputs m (A.args j q) (loaded j (A.args j q) ρ ∘ Bank.pool (m := m) j) := by
  constructor <;> intros <;> simp [loaded]

variable (W : Width m H w)
include W

theorem eval_read {r : DyadicTables.Rows} {k : ℕ}
    (h : Holds m (ρ ∘ source H k) r) (f : Field) (hi : i < 2 * m) :
    Eval m w ρ (read k f i) (column r f i) := by
  have idx : Eval m w ρ (.lit i) i := .lit (W.index hi)
  exact (idx.get (a := source H k f) hi).congr (h f i hi)

private theorem incoming (h : Snapshot A w (launch H j q) ρ) (hq : q < 2 ^ (H - j.val))
    (hi : i < 2 * m) :
    Eval m w ρ (loadTerm j q (.pool j (.inl .inI)) i) ((A.args j q).inI i) := by
  have bound := (W.last (by omega)).of_le (received_le j.isLt (parent_index j.isLt hq))
  have idx : Eval m w ρ (.lit i) i := .lit (W.index hi)
  have num := (idx.get (a := .journal) hi).congr
    (h.journal (current_launch j.isLt.le hq) i hi)
  rw [loadTerm, Nat.pow_succ']
  rw [Nat.pow_succ'] at bound
  exact TableTerm.Computes.lt (.lit bound) num

private theorem load_step (h : Snapshot A w (launch H j q) ρ) (hq : q < 2 ^ (H - j.val)) :
    Batch.Step (rows (2 * m)) w (charge m (some j)) mergeSteps mergeRegs ρ (load m j q)
      (loaded j (A.args j q) ρ) := by
  refine Batch.many_spec (by simp [inputs]) (fun _ _ => rfl) W.slots
    (charge_load m j) ?_ ?_
  · intro a ha
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [loaded, ite_eq_right ha.1, ite_eq_right ha.2.1, ite_eq_right ha.2.2.1,
      ite_eq_right ha.2.2.2]
  · intro a ha i hi
    have parent : Holds m (ρ ∘ source H (j + 1)) (A.lists (j + 1) (q / 2)) := fun f =>
      h.read j.isLt (parent_ready j.isLt hq) f (Or.inr (Or.inl (Nat.succ_ne_zero _)))
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      refine ⟨?_, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    · simpa [Eval, loaded, loadTerm, column, History.args, DyadicTables.input] using
        eval_read W parent .pres hi
    · simpa [Eval, loaded, loadTerm, column, History.args, DyadicTables.input] using
        eval_read W parent .succ hi
    · simpa [Eval, loaded, loadTerm, column, History.args, DyadicTables.input] using
        eval_read W parent .thr hi
    · simpa [Eval, loaded] using incoming W h hq hi

/-- A loaded leaf needs only the scalar columns. Internal nodes use all
levels of the sorter for their clipped window. -/
private theorem start (V : A.Valid) (hq : q < 2 ^ (H - j.val)) :
    ∀ v : Machine.View (levels m j), Machine.Inputs m (A.args j q) v →
      ∃ σ, Batch.Run (rows (2 * m)) w (charge m (some j)) mergeSteps mergeRegs v (task m j q) σ ∧
        Saved m H j (σ ∘ result (levels m j)) (A.lists j q) := by
  obtain ⟨P, ordered⟩ := V.ordered _ _ j.isLt hq
  rw [A.lists_step j.isLt, task, charge, levels]
  by_cases leaf : j.val = 0
  · rw [ite_eq_left leaf, ite_eq_left leaf]
    intro v good
    have hc : (A.args j q).cap = 1 := by
      change Algorithms.ChongHanLam.Dyadic.cap (2 ^ j.val) q = 1
      simp [leaf, Algorithms.ChongHanLam.Dyadic.cap, Algorithms.ChongHanLam.Dyadic.target, received]
    obtain ⟨σ, run, done⟩ :=
      Machine.leaf_outputs (W.leaf (Nat.zero_lt_of_lt j.isLt)) ordered hc good
    refine ⟨σ, run.mono (by omega) le_rfl le_rfl, fun f hf i hi => ?_⟩
    have he : f = .pres := hf.resolve_right (by have := j.isLt; omega)
    subst f
    exact done i hi
  · rw [ite_eq_right leaf, ite_eq_right leaf]
    intro v good
    obtain ⟨σ, run, done⟩ := Machine.phase_outputs (W.phase j leaf) ordered good
    refine ⟨σ, run, fun f _ i hi => ?_⟩
    cases f with
    | pres => exact (done i hi).1
    | succ => exact (done i hi).2.1
    | thr => exact (done i hi).2.2

theorem load_spec (V : A.Valid) (h : Snapshot A w (launch H j q) ρ)
    (active' : active H j (launch H j q) = some q) :
    Advances A w (launch H j q) ρ (some j) (load m j q) := by
  have hq := (pending_of_active active').1
  refine ⟨_, load_step W h hq, ?_, ?_⟩
  · intro b hb
    have ha := Batch.many_table hb
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with e | e | e | e <;> rw [e] <;> rfl
  · intro u hu
    have eq : u = q := Option.some.inj ((hu.active_eq j.isLt.le).symm.trans active')
    subst u
    rw [elapsed, Nat.sub_self, List.drop_zero]
    exact start W V hq _ (loaded_good A j q ρ)

end Cslib.PRAM.ComponentLabeling.Overlap
