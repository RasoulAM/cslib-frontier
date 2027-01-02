/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ForwardWork
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes

/-!
# Running tape cursors for a fixed number of steps

The cell sets in the transition specifications also bound every prefix of a deterministic run,
including times past the first halt.

## Main results

* `Turing.MultiTapeTM.runFrom_forwardWork` and `Turing.MultiTapeTM.runFrom_rewindWork_none`
  give the exact endpoint of a scan and of its non-erasing rewind.
* `Turing.MultiTapeTM.runFrom_rewindInput` gives the endpoint of the input rewinder.
-/

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol}

private theorem runFrom_cells {k : ℕ} {State : Type*} {tm : MultiTapeTM k Symbol State}
    {d d' : Tapes k Symbol input} {t : ℕ} {cells : Fin k → Finset ℤ}
    (h : tm.TransformsWithinCells d d' t cells) :
    tm.runFrom (d.cfg (some tm.q₀)) t = d'.cfg none ∧
      ∀ m i, (tm.runFrom (d.cfg (some tm.q₀)) m).workTapePos i ∈ cells i := by
  obtain ⟨(p : tm.RunPath input), hh, hl, ht, hc⟩ := SetRel.reachesWithin_iff.mp h
  have hr : tm.runFrom (d.cfg (some tm.q₀)) p.length = d'.cfg none := by
    rw [← hh, ← runPath_last_eq_runFrom, hl]
  have hstable (m : ℕ) (hm : p.length ≤ m) : tm.runFrom (d.cfg (some tm.q₀)) m = d'.cfg none :=
    (runFrom_eq_of_halt tm _ hm (by rw [hr]; rfl)).trans hr
  refine ⟨hstable _ ht, fun m i => ?_⟩
  rcases Nat.lt_or_ge m p.length with hm | hm
  · have he := runPath_apply_eq_runFrom p ⟨m, by omega⟩
    rw [hh] at he
    change p _ = tm.runFrom (d.cfg (some tm.q₀)) m at he
    rw [← he]
    exact hc _ ⟨_, rfl⟩ i
  · rw [hstable m hm, ← hl]
    exact hc _ ⟨.last _, rfl⟩ i

/-- **The run of the machine that moves to the end of the word.** Started with the tape holding a
word `w` and the head at a cell `p` with `p + n = w.length`, after `n + 1` steps the machine has
halted with the head on the frontier `w.length` and nothing else changed. -/
public theorem runFrom_forwardWork (inpos : Fin (input.length + 2)) (w : List Symbol)
    (out : List Symbol) {p n : ℕ} (hpn : p + n = w.length) :
    (forwardWork Symbol).runFrom
        ⟨some (forwardWork Symbol).q₀, inpos, fun _ => tapeOfList w, fun _ => (p : ℤ), out⟩
        (n + 1) =
      ⟨none, inpos, fun _ => tapeOfList w, fun _ => (w.length : ℤ), out⟩ := by
  have hp : p ≤ w.length := by omega
  rw [show n = w.length - p by omega]
  exact (runFrom_cells (transformsWithinCells_forwardWork inpos w out hp)).1

/-- At every step, the head is within `[p, w.length]`. -/
public theorem workTapePos_runFrom_forwardWork (inpos : Fin (input.length + 2))
    (w : List Symbol) (out : List Symbol) {p : ℕ} (hp : p ≤ w.length) (m : ℕ) :
    ((forwardWork Symbol).runFrom
        ⟨some (forwardWork Symbol).q₀, inpos, fun _ => tapeOfList w, fun _ => (p : ℤ), out⟩
        m).workTapePos 0 ∈ Set.Icc (p : ℤ) w.length := by
  exact Finset.mem_Icc.mp ((runFrom_cells
    (transformsWithinCells_forwardWork inpos w out hp)).2 m 0)

/-- **Rewinding without writing** changes nothing but the position of the head. -/
public theorem runFrom_rewindWork_none (ip : Fin (input.length + 2)) (t : ℤ → Option Symbol)
    (out : List Symbol) {w : List Symbol} (hw : t = tapeOfList w) {p : ℕ} (hp : p ≤ w.length) :
    (rewindWork Symbol).runFrom
        ⟨some (rewindWork Symbol).q₀, ip, fun _ => t, fun _ => (p : ℤ), out⟩ (p + 2) =
      ⟨none, ip, fun _ => t, fun _ => 0, out⟩ := by
  subst t
  exact (runFrom_cells (transformsWithinCells_rewindWork none ip out hp
    (t' := tapeOfList w) (fun _ => by simp))).1

/-- At every step, the head is within `[-1, p]`: it walks from its start `p ≤ w.length` down to
`-1` and back to `0`, where it stays. -/
public theorem workTapePos_runFrom_rewindWork (write : Option (Option Symbol))
    (ip : Fin (input.length + 2)) (t : ℤ → Option Symbol) (out : List Symbol) {w : List Symbol}
    (hw : t = tapeOfList w) {p : ℕ} (hp : p ≤ w.length) (m : ℕ) :
    ((rewindWork Symbol write).runFrom
        ⟨some (rewindWork Symbol write).q₀, ip, fun _ => t, fun _ => (p : ℤ), out⟩
        m).workTapePos 0 ∈ Set.Icc (-1) (p : ℤ) := by
  subst t
  exact Finset.mem_Icc.mp ((runFrom_cells (transformsWithinCells_rewindWork write ip out hp
    (t' := fun z => if 0 ≤ z ∧ z < p then write.getD (tapeOfList w z) else tapeOfList w z)
    (fun _ => rfl))).2 m 0)

/-- From its initial state at input position `p` the machine halts after `p - 1 + 2` steps, with
the input head at position `1` and everything else unchanged. -/
public theorem runFrom_rewindInput (p : Fin (input.length + 2))
    (tapes : Fin 0 → ℤ → Option Symbol) (heads : Fin 0 → ℤ) (out : List Symbol) :
    (rewindInput Symbol).runFrom ⟨some (rewindInput Symbol).q₀, p, tapes, heads, out⟩
      (p.val - 1 + 2) = ⟨none, 1, tapes, heads, out⟩ := by
  let c : Cfg 0 Symbol RewindState input :=
    ⟨some (rewindInput Symbol).q₀, p, tapes, heads, out⟩
  have hc : noTapesCfg c = c :=
    Cfg.ext rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl
  have hr := (runFrom_cells (transformsWithinCells_rewindInput
    (input := input) (k := 0) ⟨p, tapes, heads, out⟩ (cells := Fin.elim0) nofun)).1
  change ((rewindInput Symbol).extendTapes (noTapes 0)).runFrom c (p.val - 1 + 2) =
    ⟨none, 1, tapes, heads, out⟩ at hr
  rw [runFrom_noTapes, hc] at hr
  refine Eq.trans ?_ hr
  exact Cfg.ext rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl

end Turing.MultiTapeTM
