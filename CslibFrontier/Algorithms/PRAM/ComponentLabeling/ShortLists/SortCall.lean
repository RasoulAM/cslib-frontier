/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Workspace
public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Pipeline
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Tests
import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Sort
import CslibFrontier.Computability.PRAM.BatchEmbedding

/-!
# Invoking the segmented sorter in a phase

The first call constructs the block geometry. The second changes keys at
all heights in a single barrier and reuses the same geometry. Neither call
changes the scalar phase columns.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

open Algorithms.Cole.Segmented
open PRAM.Segmented (mergeSteps mergeRegs col rows Column Part view state working samples
  cuts image)

variable {m R w k i : ℕ} {a : Input} {P : Equiv.Perm (Fin (2 * m))}
  {ρ : View (a.R + 1)} {c : Cell}

/-- The three sorter inputs. -/
private def inputs (R : ℕ) : List (Name (R + 1)) :=
  [.inr (col .key 0), .inr (col (.work .rank) 0), .inr (col (.work .link) 0)]

/-- Pack the payload and physical tie breaker. -/
private def encode (m R : ℕ) (c : Cell) (i : ℕ) : Term (R + 1) :=
  .bin .add (.bin .mul (.bin .add (.lit (2 ^ R)) (read c i)) (.lit (2 * m))) (.lit i)

/-- Assign the three inputs in a common barrier. -/
private def load (m R : ℕ) (c : Cell) (b : Name (R + 1)) (i : ℕ) : Term (R + 1) :=
  match b with
  | .inr (.key, _) => encode m R c i
  | .inr (.work .rank, _) => read .pos i
  | _ => read .ptr i

/-- Load the payload column and sort. -/
def order (m R : ℕ) (c : Cell) : Code (R + 1) :=
  Batch.many (2 * m) (inputs R) (load m R c) ::
    Batch.embed Sum.inr (PRAM.Segmented.sort (2 * m) R)

theorem order_length (m R : ℕ) (c : Cell) : (order m R c).length = 7 + 16 * R := by
  rw [order, List.length_cons, Batch.length_embed, PRAM.Segmented.sort_length]
  omega

/-- Change just the packed key at each height. -/
private def rekey (m R : ℕ) (c : Cell) : List (Batch (Name (R + 1))) :=
  (List.finRange (R + 1)).map fun h =>
    Batch.fill (.inr (.key, h)) (2 * m) (encode m R c)

/-- The second sort has no geometry pass. -/
def reorder (m R : ℕ) (c : Cell) : Code (R + 1) :=
  rekey m R c :: Batch.embed Sum.inr (PRAM.Segmented.pipeline (2 * m) R)

theorem reorder_length (m R : ℕ) (c : Cell) : (reorder m R c).length = 5 + 15 * R := by
  rw [reorder, List.length_cons, Batch.length_embed, PRAM.Segmented.pipeline_length]
  omega

/-- Read a word of the sorted list at the root. -/
@[expose] def output (p : Part) (i : ℕ) : Term (R + 1) :=
  .get (.inr (col (.work p) R)) (.lit i)

/-- What a phase needs from the sort. -/
@[expose] def Result (m : ℕ) (a : Input) (c : Cell) (ρ : View (a.R + 1)) : Prop :=
  ∀ p i, i < 2 * m → ρ (.inr (col (.work p) a.R)) i =
    PRAM.Segmented.part p (Segments.keys (2 * m) a.R a.group (value m a c) i)
      (Segments.code (2 * m) a.R (value m a c) i)

variable (W : Width m a.R w) (G : Good m a k ρ) (H : Ordered a P)
  (hk : 7 ≤ k) (ready : c.level ≤ k) (full : c.used m = 2 * m)
  (bound : ∀ i < 2 * m, value m a c i ≤ 2 * m)

include W G ready full bound in
private theorem encode_eval (hi : i < 2 * m) :
    Row m w ρ (encode m a.R c i) (Segments.code (2 * m) a.R (value m a c) i) := by
  have fit := W.key hi (bound i hi)
  have lit : Eval m w ρ (.lit (2 ^ a.R)) (2 ^ a.R) := .lit W.pow
  have sum := lit.bin (op := .add) (G.read_eval W.localSize c (by rwa [full]) ready)
    (fit.of_le ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hi)).trans (Nat.le_add_right _ i)))
  have prod := sum.bin (op := .mul) (.lit W.localSize.size)
    (fit.of_le (Nat.le_add_right _ i))
  exact ⟨prod.bin (op := .add) (.lit (W.localSize.index hi)) fit,
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- Only the input columns are overwritten. -/
private def loaded (m : ℕ) (a : Input) (c : Cell) (ρ : View (a.R + 1)) : View (a.R + 1) :=
  fun b =>
    if b = .inr (col .key 0) then Segments.code (2 * m) a.R (value m a c)
    else if b = .inr (col (.work .rank) 0) then Segments.position a.R a.ptr a.group
    else if b = .inr (col (.work .link) 0) then a.ptr else ρ b

include W G hk ready full bound in
private theorem load_spec :
    Batch.Step (rows (2 * m)) w (PRAM.Segmented.lanes (2 * m) a.R) mergeSteps mergeRegs ρ
      (Batch.many (2 * m) (inputs a.R) (load m a.R c)) (loaded m a c ρ) := by
  refine Batch.many_spec (by simp [inputs, col]) (fun _ _ => rfl) W.localSize.size.le ?_ ?_ ?_
  · simpa [inputs, Nat.succ_mul] using capacity (2 * m) a.R
  · intro b hb
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    rw [loaded, ite_eq_right hb.1, ite_eq_right hb.2.1, ite_eq_right hb.2.2]
  · intro b hb i hi
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · simpa only [Row, Eval, loaded, ↓reduceIte, load, col] using
        encode_eval W G ready full bound hi
    · simpa [Row, Eval, loaded, col, load, value] using
        G.read_row W.localSize .pos hi (show Cell.pos.level ≤ k from hk)
    · simpa [Row, Eval, loaded, col, load, value] using
        G.read_row W.localSize .ptr hi (show Cell.ptr.level ≤ k from (show 1 ≤ k by omega))

/-- Exact sorter state allows reuse with a different payload column. -/
@[expose] def SortedBy (H : Ordered a P) (c : Cell) (ρ : View (a.R + 1)) : Prop :=
  ρ ∘ Sum.inr = view (state (H.segments.layout (value m a c)) (3 * a.R))

theorem SortedBy.result (sorted : SortedBy H c ρ) : Result m a c ρ := by
  intro p i hi
  have eq := PRAM.Segmented.sorted_state (H.segments.layout (value m a c)) p i hi
  rw [← sorted, H.segments.keys_eq (value m a c) hi] at eq
  exact eq

include W G H hk ready full bound in
theorem order_spec :
    ∃ σ, Runs m w ρ (order m a.R c) σ ∧ Good m a k σ ∧ SortedBy H c σ := by
  let A := H.segments.layout (value m a c)
  let B := loaded m a c ρ
  have input : PRAM.Segmented.Input (B ∘ Sum.inr) A := by
    refine ⟨?_, ?_, ?_⟩
    · intro i _
      simp [B, loaded, A, Segments.layout, Segments.code, col]
    · intro i _
      simp [B, loaded, A, Segments.layout, col]
    · simpa [B, loaded, col] using H.segments.layout_backward (value m a c)
  have run := PRAM.Segmented.sort_spec W.localSize W.pow input
  let σ : View (a.R + 1) := Sum.elim (ρ ∘ Sum.inl) (view (state A (3 * a.R)))
  refine ⟨σ, .cons (load_spec W G hk ready full bound) ?_, fun b hb => G b hb, rfl⟩
  refine Batch.Run.embed (len := rows (2 * m)) (f := Sum.inr)
    (fun _ _ eq => Sum.inr.inj eq) run rfl rfl ?_
  rintro (b | b) hb
  · simp [σ, loaded]
  · exact (hb ⟨b, rfl⟩).elim

include W G H ready full bound in
theorem reorder_spec {d : Cell} (before : SortedBy H d ρ) :
    ∃ σ, Runs m w ρ (reorder m a.R c) σ ∧ Good m a k σ ∧ Result m a c σ := by
  let A := H.segments.layout (value m a d)
  let B := H.segments.layout (value m a c)
  let s := 3 * a.R
  let next := image B (working A s) (samples A s) (cuts A s) 0
  let mid : View (a.R + 1) := Sum.elim (ρ ∘ Sum.inl) (view next)
  let σ : View (a.R + 1) := Sum.elim (ρ ∘ Sum.inl) (view (state B s))
  refine ⟨σ, .cons (σ := mid) ?_ ?_, fun b hb => G b hb,
    SortedBy.result (H := H) (c := c) (ρ := σ) rfl⟩
  · unfold rekey
    refine Batch.Step.family (n := 2 * m) ?_ ?_ (fun _ _ => le_rfl) ?_ ?_
    · exact List.Nodup.map (f := fun h => (.inr (.key, h) : Name (a.R + 1)))
        (fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2) (List.nodup_finRange _)
    · rw [List.length_finRange, PRAM.Segmented.lanes]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact fun _ _ => Batch.effect_fill rfl W.localSize.size.le
        (fun _ hi => encode_eval W G ready full bound hi)
    · rintro (b | ⟨f, h⟩) miss
      · rfl
      · refine Eq.trans ?_ (congrFun before (.mk f h)).symm
        cases f <;> first | rfl | exact (miss h (List.mem_finRange _) rfl).elim
  · have run := PRAM.Segmented.pipeline_spec W.localSize B (working A s) (samples A s) (cuts A s) 0
    refine Batch.Run.embed (len := rows (2 * m)) (f := Sum.inr)
      (fun _ _ eq => Sum.inr.inj eq) run rfl rfl ?_
    rintro (b | b) hb
    · rfl
    · exact (hb ⟨b, rfl⟩).elim

theorem Result.read {p : Part} {e : Term (a.R + 1)} (S : Result m a c ρ)
    (idx : Eval m w ρ e i) (hi : i < 2 * m) :
    Eval m w ρ (.get (.inr (col (.work p) a.R)) e)
      (PRAM.Segmented.part p (Segments.keys (2 * m) a.R a.group (value m a c) i)
        (Segments.code (2 * m) a.R (value m a c) i)) :=
  (idx.get (a := Sum.inr (col (.work p) a.R)) hi).congr (S p i hi)

theorem Result.direct (S : Result m a c ρ) (p : Part) (hi : i < 2 * m) (lit : WordRAM.Fits w i) :
    Eval m w ρ (output p i)
      (PRAM.Segmented.part p (Segments.keys (2 * m) a.R a.group (value m a c) i)
        (Segments.code (2 * m) a.R (value m a c) i)) :=
  S.read (.lit lit) hi

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
