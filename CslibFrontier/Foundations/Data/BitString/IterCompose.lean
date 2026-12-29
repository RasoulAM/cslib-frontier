/-
Copyright (c) 2026 Michael Amir, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Prod

/-!
# Disjoint composition and iterated composition of Boolean functions

This lightweight module defines full disjoint composition `composeAll g h` on `ι × κ` and
`(k + 1)`-fold iterated disjoint composition `iterCompose g k` on `IterCoord ι k`, together with
structural preservation lemmas (monotonicity, constant inputs, and self-duality under negation).

Separating these combinatorial definitions from Fourier-entropy analysis allows
`Foundations.BooleanAnalysis.FourierEntropy` and other Boolean-analysis modules to share one
canonical iterated-composition construction without pulling analytic dependencies.

## Main definitions

* `Cslib.BitString.composeAll`: full disjoint composition on `ι × κ`.
* `Cslib.BitString.IterCoord`: nested product coordinate type for `(k + 1)`-fold composition.
* `Cslib.BitString.iterCompose`: `(k + 1)`-fold disjoint iterated composition `g^{(k+1)}`.

## Main results

* `Cslib.BitString.card_iterCoord`: `|IterCoord ι k| = |ι| ^ (k + 1)`.
* `Cslib.BitString.composeAll_monotone`, `Cslib.BitString.iterCompose_monotone`: monotonicity
  preservation.
* `Cslib.BitString.composeAll_const`, `Cslib.BitString.iterCompose_const`: unanimity preservation.
* `Cslib.BitString.composeAll_not`, `Cslib.BitString.iterCompose_not`: oddness / self-duality
  preservation.
-/

public section

namespace Cslib.BitString

section ComposeAll

variable {ι κ : Type*}

/-- Full disjoint composition `(g ∘ h)(x) = g(i ↦ h(j ↦ x(i, j)))` on `ι × κ`. -/
@[expose] def composeAll (g : (ι → Bool) → Bool) (h : (κ → Bool) → Bool)
    (x : ι × κ → Bool) : Bool :=
  g fun i => h fun j => x (i, j)

/-- Monotonicity of full disjoint composition. -/
theorem composeAll_monotone {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool}
    (hg : Monotone g) (hh : Monotone h) : Monotone (composeAll g h) :=
  fun _ _ hxy => hg fun i => hh fun j => hxy (i, j)

/-- Constant preservation under full disjoint composition. -/
theorem composeAll_const {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool} {b : Bool}
    (hg : g (fun _ => b) = b) (hh : h (fun _ => b) = b) :
    composeAll g h (fun _ => b) = b := by
  simp only [composeAll, hh, hg]

/-- Self-duality (oddness) preservation under full disjoint composition. -/
theorem composeAll_not {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool}
    (hg : ∀ x, g (fun i => !x i) = !g x) (hh : ∀ y, h (fun j => !y j) = !h y)
    (x : ι × κ → Bool) :
    composeAll g h (fun p => !x p) = !composeAll g h x := by
  simp only [composeAll, hh, hg]

end ComposeAll

section IterCompose

variable {ι : Type*}

/-- Coordinate index type for the `(k + 1)`-fold disjoint iterated composition of a function on
`ι`: `IterCoord ι 0 = ι`, `IterCoord ι (k + 1) = ι × IterCoord ι k`. -/
@[expose] def IterCoord (ι : Type*) : ℕ → Type _
  | 0 => ι
  | k + 1 => ι × IterCoord ι k

instance instFintypeIterCoord [Fintype ι] (k : ℕ) : Fintype (IterCoord ι k) :=
  match k with
  | 0 => inferInstanceAs (Fintype ι)
  | k + 1 => let _ := instFintypeIterCoord k; inferInstanceAs (Fintype (ι × IterCoord ι k))

instance instDecidableEqIterCoord [DecidableEq ι] (k : ℕ) : DecidableEq (IterCoord ι k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq ι)
  | k + 1 => let _ := instDecidableEqIterCoord k; inferInstanceAs (DecidableEq (ι × IterCoord ι k))

/-- Cardinality of `IterCoord ι k` is `|ι| ^ (k + 1)`. -/
theorem card_iterCoord [Fintype ι] (k : ℕ) :
    Fintype.card (IterCoord ι k) = Fintype.card ι ^ (k + 1) := by
  induction k with
  | zero => simp only [IterCoord, zero_add, pow_one]; rfl
  | succ k ih =>
    change Fintype.card (ι × IterCoord ι k) = _
    rw [Fintype.card_prod, ih, ← pow_succ']

/-- The `(k + 1)`-fold disjoint iterated composition `g^{(k+1)}` on `IterCoord ι k`. -/
@[expose] def iterCompose (g : (ι → Bool) → Bool) : (k : ℕ) → (IterCoord ι k → Bool) → Bool
  | 0 => g
  | k + 1 => composeAll g (iterCompose g k)

/-- `iterCompose g k` is monotone whenever `g` is monotone. -/
theorem iterCompose_monotone {g : (ι → Bool) → Bool} (hg : Monotone g) :
    ∀ k : ℕ, Monotone (iterCompose g k)
  | 0 => hg
  | k + 1 => composeAll_monotone hg (iterCompose_monotone hg k)

/-- `iterCompose g k` preserves the constant input `b` whenever `g` does. -/
theorem iterCompose_const {g : (ι → Bool) → Bool} {b : Bool} (hg : g (fun _ => b) = b) :
    ∀ k : ℕ, iterCompose g k (fun _ => b) = b
  | 0 => hg
  | k + 1 => composeAll_const hg (iterCompose_const hg k)

/-- `iterCompose g k` is odd (self-dual under bit negation) whenever `g` is. -/
theorem iterCompose_not {g : (ι → Bool) → Bool} (hg : ∀ x, g (fun i => !x i) = !g x) :
    ∀ (k : ℕ) (x : IterCoord ι k → Bool),
      iterCompose g k (fun p => !x p) = !iterCompose g k x
  | 0, x => hg x
  | k + 1, x => composeAll_not hg (iterCompose_not hg k) x

end IterCompose

end Cslib.BitString
