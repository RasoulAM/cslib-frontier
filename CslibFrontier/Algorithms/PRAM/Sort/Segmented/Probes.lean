/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.LinkSample
public import CslibFrontier.Computability.PRAM.TableBatch

/-!
# Linked searches as bounded-word expressions

A positive link carries its physical slot modulo `D`. A link at zero is read
from a separate head. Once a search has left the head, zero terminates it.
Only links at members of the specified list need to be initialized.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole Algorithms.Cole.Links
open WordRAM (Fits)

variable {ι : Type*} {D w : ℕ}

/-- All columns of one merge level have the same physical length. -/
@[expose] def rows (D : ℕ) (_ : ι) : ℕ := D

/-- A width sufficient for local addresses, counts and strides. -/
structure Width (D w : ℕ) : Prop where
  /-- Length and null slot. -/
  size : Fits w D
  /-- Maximum stride. -/
  four : Fits w 4

-- Seven local slots and the null slot fit in three bits. With eight
-- slots the local indices still fit but the null slot no longer does.
example : Width 7 3 ∧ ¬ Width 8 3 :=
  ⟨⟨by decide, by decide⟩, fun h => Nat.lt_irrefl 8 h.size⟩

theorem Width.one (W : Width D w) : Fits w 1 := W.four.of_le (by decide)

theorem Width.index (W : Width D w) {i : ℕ} (hi : i < D) : Fits w i := W.size.of_le hi.le

/-- The entries of a column at members of a represented set. -/
@[expose] def Reads (D : ℕ) (ρ : ι → ℕ → ℕ) (a : ι) (B : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x ∈ B, ρ a (x % D) = f x

namespace Probe

variable {ρ : ι → ℕ → ℕ} {a c : ι} {p v z : TableTerm ι} {x y k d : ℕ}
  {B : Finset ℕ} {f : ℕ → ℕ}

/-- Read a column using the slot carried by a key. -/
@[expose] def read (D : ℕ) (a : ι) (p : TableTerm ι) : TableTerm ι :=
  .get a (.bin .mod p (.lit D))

/-- The first step uses the head when starting from the virtual pivot. -/
@[expose] def start (D : ℕ) (a : ι) (p head : TableTerm ι) : TableTerm ι :=
  .ite p (read D a p) head

/-- `k` more successors from the first candidate. -/
@[expose] def skip (D : ℕ) (a : ι) : ℕ → TableTerm ι → TableTerm ι
  | 0, p => p
  | k + 1, p => .ite p (skip D a k (read D a p)) (.lit 0)

/-- Advance at most `k` times. `p` is the current cut and `z` its successor. -/
@[expose] def advance (D : ℕ) (a : ι) (v : TableTerm ι) :
    ℕ → TableTerm ι → TableTerm ι → TableTerm ι
  | 0, p, _ => p
  | k + 1, p, z => .ite z (.ite (.lt v z) p (advance D a v k z (read D a z))) p

/-- Scan for a sampled key, using column `a` for links and `c` for counts. -/
@[expose] def scan (D : ℕ) (a c : ι) (d : ℕ) : ℕ → TableTerm ι → TableTerm ι
  | 0, _ => .lit 0
  | k + 1, p => .ite p
      (.ite (.bin .mod (read D c p) (.lit d)) (scan D a c d k (read D a p)) p)
      (.lit 0)

variable (W : Width D w) (pos : 0 < D)

include W pos

theorem read_eval (links : Reads D ρ a B f)
    (hp : p.Computes (rows D) w ρ x) (hx : x ∈ B) :
    (read D a p).Computes (rows D) w ρ (f x) :=
  ((hp.bin (op := .mod) (.lit W.size) (W.index (Nat.mod_lt _ pos))).get
    (a := a) (Nat.mod_lt _ pos)).congr (links x hx)

theorem start_eval (links : Reads D ρ a B f) (hp : p.Computes (rows D) w ρ x)
    (hx : x ≠ 0 → x ∈ B) (head : z.Computes (rows D) w ρ (f 0)) :
    (start D a p z).Computes (rows D) w ρ (f x) := by
  by_cases he : x = 0
  · subst x
    exact hp.no rfl head
  exact hp.yes he (read_eval W pos links hp (hx he))

theorem skip_eval (links : Reads D ρ a B (next B))
    (hp : p.Computes (rows D) w ρ (next B x)) (k : ℕ) :
    (skip D a k p).Computes (rows D) w ρ (seek (next B) k x) := by
  induction k generalizing x p with
  | zero => exact hp
  | succ k ih =>
    rw [skip, seek]
    split
    · rename_i he
      exact hp.no he (.lit (WordRAM.fits_zero w))
    · rename_i he
      exact hp.yes he (ih (read_eval W pos links hp (next_mem he).1))

theorem advance_eval (links : Reads D ρ a B (next B))
    (hv : v.Computes (rows D) w ρ y) (hp : p.Computes (rows D) w ρ x)
    (hz : z.Computes (rows D) w ρ (next B x)) (k : ℕ) :
    (advance D a v k p z).Computes (rows D) w ρ (walk (next B) y k x) := by
  induction k generalizing x p z with
  | zero => exact hp
  | succ k ih =>
    rw [advance, walk]
    dsimp only
    by_cases he : next B x = 0
    · rw [ite_eq_left (Or.inl he)]
      exact hz.no he hp
    refine hz.yes he ?_
    by_cases lt : y < next B x
    · rw [ite_eq_left (Or.inr lt)]
      exact (hv.lt hz).yes (by simp [lt]) hp
    rw [ite_eq_right (not_or.2 ⟨he, lt⟩)]
    exact (hv.lt hz).no (ite_eq_right lt)
      (ih hz (read_eval W pos links hz (next_mem he).1))

theorem scan_eval (links : Reads D ρ a B f) (counts : Reads D ρ c B (remaining B))
    (closed : ∀ x ∈ B, f x ≠ 0 → f x ∈ B) (hd0 : 0 < d) (hd : d ≤ 4)
    (hp : p.Computes (rows D) w ρ x) (hx : x ≠ 0 → x ∈ B) (k : ℕ) :
    (scan D a c d k p).Computes (rows D) w ρ (Links.find f (remaining B) d k x) := by
  induction k generalizing x p with
  | zero => exact .lit (WordRAM.fits_zero w)
  | succ k ih =>
    rw [scan, Links.find]
    split
    · rename_i he
      exact hp.no he (.lit (WordRAM.fits_zero w))
    rename_i he
    have mem := hx he
    have hrem := read_eval W pos counts hp mem
    have fit : Fits w d := W.four.of_le hd
    have hm : Fits w (remaining B x % d) := fit.of_le (Nat.mod_lt _ hd0).le
    have test := hrem.bin (op := .mod) (.lit fit) hm
    apply hp.yes he
    split
    · rename_i hz
      exact test.no hz hp
    · rename_i hn
      exact test.yes hn (ih (read_eval W pos links hp mem) (closed x mem))

end Probe

end Cslib.PRAM.Segmented
