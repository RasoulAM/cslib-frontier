/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Synchronous.Random
public import Mathlib.Probability.Independence.InfinitePi
import CslibFrontier.Computability.PRAM.Synchronous.Or
import Mathlib.Tactic.DeriveCountable

/-!
# Independent local choices on synchronous CREW PRAMs

In [Dietzfelbinger, Kutyłowski and Reischuk][DietzfelbingerKutylowskiReischuk1994],
Section 6, each processor draws a new state after reading a word. Following the
proof of Lemma 6.2, sample all possible draws before the computation. Index
them by the clock as well, so revisiting a state never reuses a draw.

The product construction gives a law for the whole tape. `LocalCoins.run`
packages a trace under this law as a `RandomExecution`. The caller supplies
measurable output and almost-sure legality. We do not prove equivalence with
an arbitrary online stochastic process.

## Main results

`LocalCoins.fresh` gives the law of a fixed update and proves independence
from all other entries, including earlier rounds and the simultaneous draws
of other processors.
-/

public section

namespace Cslib.PRAM.Synchronous

open MeasureTheory ProbabilityTheory

/-- Index of a single experiment in the product of local transition laws. -/
structure LocalCoins.Key (I Q W : Type) where
  /-- The number of steps completed before reading. -/
  step : ℕ
  /-- Processor making this draw. -/
  processor : I
  /-- Previous private data. -/
  state : Q
  /-- Symbol just read. -/
  word : W
  deriving Countable

/-- The local transition samples private data. A deterministic clock advances
on every step. As in `Machine`, writes see only the new state. -/
structure LocalCoins (I Q W : Type) [MeasurableSpace Q] where
  /-- Initial data at time zero. -/
  init : I → Q
  /-- Address chosen before the draw. -/
  read : I → Clocked Q → ℕ
  /-- Distribution of the new private data given the local observations. -/
  law : LocalCoins.Key I Q W → Measure Q
  /-- Every transition has total mass one. -/
  prob : ∀ k, IsProbabilityMeasure (law k)
  /-- Destination chosen from the updated state. -/
  target : I → Clocked Q → Option ℕ
  /-- Word to publish when there is a destination. -/
  emit : I → Clocked Q → W
  /-- Symbol representing an input bit. -/
  input : Bool → W
  /-- Initial symbol elsewhere. -/
  blank : W
  /-- Decode the first word. -/
  out : W → Bool

namespace LocalCoins

attribute [instance] prob

variable {I Q W : Type} [MeasurableSpace Q] (p : LocalCoins I Q W)

/-- A table of new states, including draws for transitions that are never taken. -/
abbrev Tape (I Q W : Type) := Key I Q W → Q

/-- Sample each entry independently, even with infinitely many processors or states. -/
@[expose] noncomputable def tapes : Measure (Tape I Q W) := Measure.infinitePi p.law

instance : IsProbabilityMeasure p.tapes := by unfold tapes; infer_instance

/-- Fixing the tape gives a deterministic program on exactly the same clock. -/
@[expose] def fixed (ω : Tape I Q W) : Machine I (Clocked Q) W where
  init i := ⟨0, p.init i⟩
  read := p.read
  update i s w := ⟨s.time + 1, ω ⟨s.time, i, s.value, w⟩⟩
  target := p.target
  emit := p.emit
  input := p.input
  blank := p.blank
  out := p.out

/-- A fixed query has the prescribed law independently of any collection
of other entries. For all earlier rounds, take `S = {j | j.step < k.step}`. -/
theorem fresh (k : Key I Q W) :
    let draw := fun ω => ((p.fixed ω).update k.processor ⟨k.step, k.state⟩ k.word).value
    HasLaw draw (p.law k) p.tapes ∧ ∀ S : Set (Key I Q W), k ∉ S →
      IndepFun (fun ω : Tape I Q W => fun j : S => ω j.val) draw p.tapes := by
  refine ⟨(measurePreserving_eval_infinitePi p.law k).hasLaw, fun S hk => ?_⟩
  have independent : iIndepFun (fun j (ω : Tape I Q W) => ω j) p.tapes :=
    iIndepFun_infinitePi (P := p.law) (X := fun _ => id) (fun _ => measurable_id)
  have split := independent.indepFun_set S {k} (Set.disjoint_singleton_right.mpr hk)
    (fun j => measurable_pi_apply j)
  exact split.comp measurable_id (measurable_pi_apply (⟨k, rfl⟩ : ({k} : Set _)))

/-- A legal run under the product law inherits the random-tape lower bounds. -/
@[expose] noncomputable def run {n T : ℕ} (trace : Tape I Q W → Trace I (Clocked Q) W n)
    (legal : ∀ x, ∀ᵐ ω ∂p.tapes, (trace ω).Legal (p.fixed ω) T x)
    (output : ∀ x, Measurable fun ω => p.out ((trace ω).cell T 0 x)) :
    RandomExecution p.tapes I (Clocked Q) W n T :=
  ⟨p.fixed, trace, legal, output⟩

-- Use point masses to run the deterministic interval algorithm. The same
-- history is allowed on other tapes, where it need not be legal.
private def choice {n : ℕ} : Tape (Fin n) Bool (Option Bool) :=
  fun k => k.state || k.word.getD false

private noncomputable def intervals (n : ℕ) : LocalCoins (Fin n) Bool (Option Bool) where
  init _ := false
  read := (Or.machine n).read
  law k := Measure.dirac (choice k)
  prob _ := inferInstance
  target := (Or.machine n).target
  emit := (Or.machine n).emit
  input := some
  blank := none
  out w := w.getD false

private noncomputable def witness (n T : ℕ) :=
  (intervals n).run (T := T) (fun _ => (Or.run n T).toTrace)
    (fun x => by
      rw [show (intervals n).tapes = Measure.dirac choice from Measure.infinitePi_dirac _,
        ae_dirac_eq]
      exact (Or.run n T).legal x) (fun _ => measurable_const)

private theorem witness_error {n T : ℕ} (h : n ≤ Nat.fib (2 * T + 1)) :
    (witness n T).ErrorAtMost (threshold n 1) (1 / 3) := by
  intro x
  have eq (ω) : (witness n T).table ω x = threshold n 1 x := congrFun (Or.correct h) x
  simp [eq]

private example : 5 ≤ 4 * Nat.fib (2 * 2 + 1) ^ 2 :=
  (witness 5 2).or_lower (witness_error (by decide))

-- On the null tape returning false, the prescribed history misreports the first read.
private example :
    ¬((witness 1 1).trace fun _ => false).Legal
      ((witness 1 1).machine fun _ => false) 1 (fun _ => true) := by
  intro h
  have step := h.read 0 (by decide) 0
  have legal := (Or.run 1 1).legal fun _ => true
  have actual := legal.read 0 (by decide) 0
  rw [legal.start, legal.load] at actual
  exact Bool.false_ne_true (congrArg Clocked.value (step.symm.trans actual))

end LocalCoins

end Cslib.PRAM.Synchronous
