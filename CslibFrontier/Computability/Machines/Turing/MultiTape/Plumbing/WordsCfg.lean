/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Plumbing/WordsCfg.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import Cslib.Foundations.Data.Fin.Tuple
public import Mathlib.Data.Fin.VecNotation

/-!
# Work-tape words in `wordsCfg`

Supplementary word-tape lemmas for `Turing.wordsCfg` and `Turing.tapeOfList`: recovering words
from their encoded tapes, appending the next symbol onto a prefix tape, and expanding `wordsCfg`
in the virtual-input wrapper layout where the trailing work tapes hold an input word `w` and a
blank flag tape `[]`.

## Main results

* `Turing.tapeOfList_injective`: `tapeOfList` is injective on words.
* `Turing.update_tapeOfList_take`: writing `w[i]` at cell `i` extends `tapeOfList (w.take i)` to
  `tapeOfList (w.take (i + 1))`.
* `Turing.wordsCfg_append_words`: expands `Turing.wordsCfg` when the work-tape words end with an
  input word `w` and a blank flag tape `[]`.
-/

public section

namespace Turing

variable {k : ℕ} {State Symbol : Type*}

/-- The configuration whose work tape `i` holds exactly the word `ws i` with its head at the
start, whose input head is at the start of the input, in state `q` with output `out`. -/
@[expose, simps]
def wordsCfg (input : List Symbol) (q : Option State)
    (ws : Fin k → List Symbol) (out : List Symbol) : Cfg k Symbol State input :=
  ⟨q, 1, fun i => tapeOfList (ws i), fun _ => 0, out⟩

/-- Remapping the state of a `wordsCfg` remaps its state and leaves the words alone. -/
@[simp]
lemma mapState_wordsCfg {State' : Type*} (φ : Option State → Option State')
    (input : List Symbol) (q : Option State) (ws : Fin k → List Symbol) (out : List Symbol) :
    (wordsCfg input q ws out).mapState φ = wordsCfg input (φ q) ws out := rfl

/-- Changing the state of a `wordsCfg` leaves the words alone. -/
@[simp]
lemma withState_wordsCfg {State' : Type*} (input : List Symbol) (q : Option State)
    (ws : Fin k → List Symbol) (out : List Symbol) (q' : Option State') :
    (wordsCfg input q ws out).withState q' = wordsCfg input q' ws out := rfl

/-- Prepending a word to the output of a `wordsCfg` prepends it to the output word. -/
@[simp]
lemma prependOutput_wordsCfg (input : List Symbol) (q : Option State)
    (ws : Fin k → List Symbol) (out pre : List Symbol) :
    (wordsCfg input q ws out).prependOutput pre = wordsCfg input q ws (pre ++ out) := rfl

/-- The initial configuration is the word configuration with blank tapes and no output. -/
lemma Cfg.init_eq_wordsCfg (q₀ : State) (input : List Symbol) :
    Cfg.init (k := k) q₀ input = wordsCfg input (some q₀) (fun _ => []) [] := by
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i
  simp [Cfg.init, wordsCfg]

/-- `tapeOfList` is injective on words. -/
theorem tapeOfList_injective : Function.Injective (@tapeOfList Symbol) := by
  intro u v h
  exact List.ext_getElem? fun n => congrFun h n

/-- Writing the next symbol of `w` after its first `i` symbols lengthens that prefix by one. -/
lemma update_tapeOfList_take (w : List Symbol) {i : ℕ} (hi : i < w.length) :
    Function.update (tapeOfList (w.take i)) (i : ℤ) (some w[i]) = tapeOfList (w.take (i + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    tapeOfList_append_single, List.length_take, min_eq_left hi.le]

/-- A `wordsCfg` configuration whose last two words are `w` and the empty word, written out. -/
lemma wordsCfg_append_words {outer : List Symbol} (q : Option State)
    (ws : Fin k → List Symbol) (w out : List Symbol) :
    wordsCfg outer q (Fin.append ws ![w, []]) out =
      ⟨q, 1, Fin.append (fun j => tapeOfList (ws j)) ![tapeOfList w, fun _ => none],
        fun _ => 0, out⟩ := by
  refine Cfg.ext rfl rfl
    ((Fin.comp_append tapeOfList ws ![w, []]).trans (congrArg _ (funext fun i => ?_))) rfl rfl
  match i with
  | 0 | 1 => simp

end Turing
