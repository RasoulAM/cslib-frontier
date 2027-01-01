/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BlumComplexity.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.TM2.Computable

/-!
# A native first-halt Blum measure

Compile the paired evaluator for `Nat.Partrec.Code` once through the TM2 partial-output bridge.
The machine takes the binary encoding of `Encodable.encode (c, n)` and returns the encoded value
of `c.eval n` if defined. The cost is the first halting step of that same machine. Its exact graph
is computable: the bounded run succeeds at the claimed step and fails at its predecessor.

This is a fixed-numbering construction using the first-halt cost of
[Blum, Example 1][Blum1967]. It charges the interpreter on a paired input, not the individual
machine in that example's machine numbering. It gives no bound comparing the interpreter's time
with another execution model.

## Main results

* `Cslib.BlumComplexity.exists_nativeFirstHaltMeasure`: a Blum measure and one fixed native
  interpreter, with exact output, first-halt graph, and halting domain on the same machine.

## References

* [M. Blum, *A Machine-Independent Theory of the Complexity of Recursive Functions*][Blum1967]
-/

public section

namespace Cslib.BlumComplexity

open Encodable Nat.Partrec Turing Turing.MultiTapeTM

private theorem runFor_success_iff_halted {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {word : List Bool} {t : ℕ} :
    (tm.runFor word t).isSome ↔ (tm.runFrom (tm.initCfg word) t).Halted := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_, h⟩ => (tm.mem_runFor_iff.mp h).1,
    fun h => ⟨_, tm.mem_runFor_iff.mpr ⟨h, rfl⟩⟩⟩

private theorem haltsAt_iff_runFor_prev {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {word : List Bool} {t : ℕ} :
    tm.HaltsAt (tm.initCfg word) t ↔
      (tm.runFor word t).isSome ∧ ¬(tm.runFor word (t - 1)).isSome := by
  simp only [runFor_success_iff_halted]
  constructor
  · intro h
    exact ⟨h.halted, h.not_halted (Nat.sub_lt (haltsAt_pos h) Nat.one_pos)⟩
  · rintro ⟨ht, hprev⟩
    refine ⟨ht, fun s hs h => hprev ?_⟩
    rwa [tm.runFrom_eq_of_halt _ (show s ≤ t - 1 by omega) h]

private theorem computablePred_runFor_success {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {α : Type} [Primcodable α]
    {word : α → List Bool} {time : α → ℕ} (hword : Computable word) (htime : Computable time) :
    ComputablePred fun a => (tm.runFor (word a) (time a)).isSome := by
  refine ComputablePred.computable_iff.2 ⟨_, ?_, rfl⟩
  exact Primrec.option_isSome.to_comp.comp (tm.primrec_runFor.to_comp.comp hword htime)

/-- One finite-control binary interpreter realizes every `Code.eval` on the binary encoding
of a program-input pair. Its own first halt is a Blum cost, defined exactly when that same
interpreter halts. -/
theorem exists_nativeFirstHaltMeasure :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (Φ : BlumMeasure),
      ∀ (c : Code) (n : ℕ),
        let word := encNat (encode (c, n))
        (∀ w, tm.Computes word w ↔ w ∈ (c.eval n).map encNat) ∧
          (∀ t, t ∈ Φ.cost c n ↔ tm.HaltsAt (tm.initCfg word) t) ∧
          ((Φ.cost c n).Dom ↔ tm.Halts word) := by
  let decodePair := Denumerable.ofNat (Code × ℕ)
  let evaluate : ℕ →. ℕ := fun i => (decodePair i).1.eval (decodePair i).2
  have hdecode : Computable decodePair := Computable.ofNat _
  have hevaluate : Partrec evaluate :=
    Code.eval_part.comp (Computable.fst.comp hdecode) (Computable.snd.comp hdecode)
  obtain ⟨k, State, hState, tm, htm⟩ := exists_computes_iff_mem_map_encNat_of_partrec hevaluate
  let _ : Finite State := hState
  let word : Code × ℕ → List Bool := fun p => encNat (encode p)
  have hout (c : Code) (n : ℕ) (w : List Bool) :
      tm.Computes (word (c, n)) w ↔ w ∈ (c.eval n).map encNat := by
    simpa only [word, evaluate, decodePair, Denumerable.ofNat_encode] using htm (encode (c, n)) w
  let cost (c : Code) (n : ℕ) : Part ℕ :=
    Nat.rfind fun t => Part.some (tm.runFor (word (c, n)) t).isSome
  have hmem (c : Code) (n t : ℕ) :
      t ∈ cost c n ↔ tm.HaltsAt (tm.initCfg (word (c, n))) t := by
    refine Nat.mem_rfind.trans ?_
    simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false),
      Bool.eq_false_iff, runFor_success_iff_halted, HaltsAt]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h s hs hh
      exact h hs ((runFor_success_iff_halted tm).2 hh)
    · intro h s hs hh
      exact h s hs ((runFor_success_iff_halted tm).1 hh)
  have hdom (c : Code) (n : ℕ) : (cost c n).Dom ↔ tm.Halts (word (c, n)) := by
    rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, ((hmem c n t).mp ht).halted⟩
    · rintro ⟨t, ht⟩
      obtain ⟨s, -, hs⟩ := exists_haltsAt ht
      exact ⟨s, (hmem c n s).mpr hs⟩
  have hcode (c : Code) (n : ℕ) : tm.Halts (word (c, n)) ↔ (c.eval n).Dom := by
    have heval : tm.eval (word (c, n)) = (c.eval n).map encNat :=
      Part.ext fun w => (tm.mem_eval_iff_computes).trans (hout c n w)
    simpa only [heval, Part.map_Dom] using (tm.dom_eval_iff_halts (x := word (c, n))).symm
  have hgraph : ComputablePred fun (((c, n), t) : (Code × ℕ) × ℕ) => t ∈ cost c n := by
    have hword : Computable fun p : (Code × ℕ) × ℕ => word p.1 :=
      ((PartrecToTM2.primrec_bits.comp Primrec.encode).to_comp.comp Computable.fst).of_eq
        fun p => (encNat_apply (encode p.1)).symm
    have hprev : Computable fun p : (Code × ℕ) × ℕ => p.2 - 1 :=
      Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)
    refine (ForMathlib.ComputablePred.and (computablePred_runFor_success tm hword Computable.snd)
      (computablePred_runFor_success tm hword hprev).not).of_eq ?_
    rintro ⟨⟨c, n⟩, t⟩
    exact ((hmem c n t).trans (haltsAt_iff_runFor_prev tm)).symm
  let Φ : BlumMeasure :=
    { cost := cost
      dom_cost_iff := fun c n => (hdom c n).trans (hcode c n)
      computablePred_mem_cost := hgraph }
  exact ⟨k, State, hState, tm, Φ, fun c n => ⟨hout c n, hmem c n, hdom c n⟩⟩

end Cslib.BlumComplexity
