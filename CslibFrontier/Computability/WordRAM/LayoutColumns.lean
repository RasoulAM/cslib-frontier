/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutGrowth

/-!
# Register banks over a class of layout words

A register bank of a fixed program assigns to each input `x` the contents `f x i` of its
registers `i`. A layout calculation shows that every register is built from known words by
addition, multiplication and fixed vector assembly. The statements on literals and products
hold for a class `A` of words that contains one and is closed under products with the words of a
subsemiring `R`, a `WordModule R A`. Every subsemiring, like `scalars` and `polynomial` in
`CslibFrontier.Computability.WordRAM.LayoutGrowth`, is one over itself, and the words linear in a
volume are one over the polynomial words. Fixed vector assembly needs no arithmetic,
so its statements hold for any class of words, such as a class closed only under addition. At
`scalars env` they say that fixed native expressions compute the bank.

## Main definitions

* `Word`: a layout word belongs to the chosen class of words.
* `Columns`: every register of a bank belongs to the chosen class of words.
* `WordModule R A`: the words of `A` contain one and are closed under products with words of `R`.

## Main results

* `Word.mul_left`, `Word.mul_right`, `Word.literal`, `Dimension.const_add` and
  `Columns.constant`: products with words of `R`, constants and fixed extra index bits stay in
  the class.
* `Columns.cons`, `Columns.snoc`, `Columns.append` and `Columns.update`: fixed vector assembly
  keeps every register in the class.

The `Bank` lemmas restate these at `scalars env` with `Scalar` and `Bank` heads, so that callers
with `Bank` goals need not write `(A := scalars env)`.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

variable {α ι σ : Type*} [SetLike σ (α → ℕ)]

/-- A layout word belongs to the chosen class of words. Bank statements use this name for
membership. -/
abbrev Word (A : σ) (f : α → ℕ) : Prop := f ∈ A

/-- Every register of the bank belongs to the same class of words. -/
@[expose] def Columns (A : σ) (f : α → ι → ℕ) : Prop :=
  ∀ i, Word A (fun x => f x i)

/-- The pointwise sum of two words is a word of any class closed under addition. -/
theorem Word.add [AddMemClass σ (α → ℕ)] {A : σ} {f g : α → ℕ} (hf : Word A f)
    (hg : Word A g) : Word A (fun x => f x + g x) := add_mem hf hg

/-- The words of `A` contain the constant one and are closed under products with the words of
`R`. A subsemiring is such a class over itself; the words linear in a volume form one over the
words polynomial in the scale (`CslibFrontier.Computability.WordRAM.LayoutVolume`). The class `A`
determines `R`. -/
class WordModule (R : outParam (Subsemiring (α → ℕ))) (A : σ) : Prop where
  /-- The constant word one. -/
  one_mem : Word A fun _ => 1
  /-- The product of a word of `R` with a word of `A`. -/
  mul_mem {f g : α → ℕ} : Word R f → Word A g → Word A fun x => f x * g x

/-- A subsemiring is closed under products with its own words. -/
instance (A : Subsemiring (α → ℕ)) : WordModule A A :=
  ⟨one_mem A, fun hf hg => mul_mem hf hg⟩

section Module

variable {R : Subsemiring (α → ℕ)} {A : σ}

namespace Word

/-- The product of a word of `R` with a word of `A` is a word of `A`. -/
theorem mul_left [WordModule R A] {f g : α → ℕ} (hf : Word R f) (hg : Word A g) :
    Word A (fun x => f x * g x) := WordModule.mul_mem hf hg

/-- The product of a word of `A` with a word of `R` is a word of `A`. -/
theorem mul_right [WordModule R A] {f g : α → ℕ} (hf : Word A f) (hg : Word R g) :
    Word A (fun x => f x * g x) := by
  simpa only [Nat.mul_comm] using mul_left hg hf

/-- A constant word belongs to every `WordModule`. -/
theorem literal [WordModule R A] (v : ℕ) : Word A (fun _ => v) := by
  simpa only [Pi.natCast_apply, Nat.cast_id, Nat.mul_one] using
    mul_left (natCast_mem R v) (WordModule.one_mem (A := A))

end Word

/-- Adding a fixed number `v` of index bits keeps a dimension (the span grows by the factor
`2 ^ v`). -/
theorem Dimension.const_add [WordModule R A] (v : ℕ) {f : α → ℕ} (hf : Dimension R A f) :
    Dimension R A (fun x => v + f x) := by
  refine ⟨add_mem (Word.literal v) hf.value, ?_⟩
  simpa only [pow_add] using Word.mul_left (Word.literal (2 ^ v)) hf.span

namespace Columns

/-- A bank that does not depend on the input has its registers in every `WordModule`. -/
theorem constant [WordModule R A] (f : ι → ℕ) : Columns A (fun _ => f) :=
  fun i => Word.literal (f i)

end Columns

end Module

section Subsemiring

variable {A : Subsemiring (α → ℕ)}

/-- The pointwise product of two words is a word. -/
theorem Word.mul {f g : α → ℕ} (hf : Word A f) (hg : Word A g) :
    Word A (fun x => f x * g x) := A.mul_mem hf hg

/-- A constant number of index bits is a dimension of every arithmetic. -/
theorem Dimension.literal (v : ℕ) : Dimension A A (fun _ => v) :=
  ⟨Word.literal _, Word.literal _⟩

end Subsemiring

namespace Columns

variable {A : σ}

/-- Prepending a word to a bank keeps its registers in the class. -/
theorem cons {r : ℕ} {f : α → ℕ} {g : α → Fin r → ℕ} (hf : Word A f) (hg : Columns A g) :
    Columns A (fun x => Matrix.vecCons (f x) (g x)) :=
  Fin.cases hf (fun i => hg i)

/-- Appending a word to a bank keeps its registers in the class. -/
theorem snoc {r : ℕ} {f : α → Fin r → ℕ} {g : α → ℕ} (hf : Columns A f) (hg : Word A g) :
    Columns A (fun x => Fin.snoc (f x) (g x)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hf j

/-- Concatenating two banks keeps their registers in the class. -/
theorem append {a b : ℕ} {f : α → Fin a → ℕ} {g : α → Fin b → ℕ}
    (hf : Columns A f) (hg : Columns A g) : Columns A (fun x => Fin.append (f x) (g x)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hf j
  · simpa only [Fin.append_right] using hg j

/-- Overwriting one fixed register by a word keeps the bank in the class. -/
theorem update [DecidableEq ι] {f : α → ι → ℕ} {g : α → ℕ} (i : ι)
    (hf : Columns A f) (hg : Word A g) :
    Columns A (fun x => Function.update (f x) i (g x)) := by
  intro j
  by_cases same : j = i
  · subst j
    simpa only [Function.update_self] using hg
  · simpa only [Function.update_of_ne same] using hf j

end Columns

namespace Bank

variable {n : ℕ} {env : α → Fin n → ℕ}

/-- A bank that does not depend on the input is represented by literals. -/
theorem constant (f : ι → ℕ) : Bank env (fun _ => f) :=
  Columns.constant (A := scalars env) f

/-- Prepending a represented scalar to a represented bank. -/
theorem cons {r : ℕ} {f : α → ℕ} {g : α → Fin r → ℕ} (hf : Scalar env f) (hg : Bank env g) :
    Bank env (fun x => Matrix.vecCons (f x) (g x)) :=
  Columns.cons (A := scalars env) hf hg

/-- Appending a represented scalar to a represented bank. -/
theorem snoc {r : ℕ} {f : α → Fin r → ℕ} {g : α → ℕ} (hf : Bank env f) (hg : Scalar env g) :
    Bank env (fun x => Fin.snoc (f x) (g x)) :=
  Columns.snoc (A := scalars env) hf hg

/-- Concatenating two represented banks. -/
theorem append {a b : ℕ} {f : α → Fin a → ℕ} {g : α → Fin b → ℕ}
    (hf : Bank env f) (hg : Bank env g) : Bank env (fun x => Fin.append (f x) (g x)) :=
  Columns.append (A := scalars env) hf hg

/-- Overwriting one fixed register of a represented bank by a represented scalar. -/
theorem update [DecidableEq ι] {f : α → ι → ℕ} {g : α → ℕ} (i : ι)
    (hf : Bank env f) (hg : Scalar env g) :
    Bank env (fun x => Function.update (f x) i (g x)) :=
  Columns.update (A := scalars env) i hf hg

end Bank

end Cslib.WordRAM.LayoutExpression
