/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.TrackedRun

/-!
# Extending polynomial-time functions to all bit words

A function computable in polynomial time on an explicit encoding extends to raw bit words, with its
outputs read as words (`Turing.MultiTapeTM.ComputableInPolyTime.exists_bits_extension`). In
particular, a Boolean function computable in polynomial time on an explicit encoding
`enc : α ↪ List Bool` extends to a Boolean function computable in polynomial time on raw bit words
`encBits` that agrees with it on every codeword `enc a`
(`Turing.MultiTapeTM.ComputableInPolyTime.exists_bool_extension`), with no decoder hypothesis on
`enc`. The extension runs the underlying machine for its polynomial
step bound via `Turing.MultiTapeTM.trackedRun` and returns the tracked output; the Boolean version
accepts when that output is `[true]`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.iterate_reachable` computes the last
  state using a step certificate required only on reachable input-index pairs.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_bits_extension`: extend a polynomial-time
  function from `enc` to `encBits`, with outputs read as words.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_bool_extension`: extend a polynomial-time Boolean
  function from `enc` to `encBits`.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_pair_bool_extension`: extend a polynomial-time
  pair verifier from `encProd enc encBits` to `encProd encBits encBits`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib

variable {α : Type} {enc : α ↪ List Bool}

/-- **Extension of a polynomial-time function to all words.** A function computable in polynomial
time from `enc` to `encB` extends to a function on words computable in polynomial time on `encBits`
whose value at every codeword `enc a` is the encoding of the value at `a`. -/
theorem exists_bits_extension {β : Type} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f enc encB) :
    ∃ g : List Bool → List Bool, ComputableInPolyTime g encBits encBits ∧
      ∀ a, g (enc a) = encB (f a) := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨c, d, ht⟩ := polynomiallyBounded_iff_le.mp ht
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hp (w : List Bool) : t w.length ≤ p.eval w.length := by
    simpa [p] using ht w.length
  refine ⟨fun w => (trackedRun tm (w, p.eval w.length)).1.output, ?_, fun a => ?_⟩
  · have hsteps : ComputableInPolyTime (fun w : List Bool => p.eval w.length) encBits encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encBits)
    have hrun := (computableInPolyTime_trackedRun tm).comp (ComputableInPolyTime.id'.prod hsteps)
    exact ComputableInPolyTime.finiteCfg_output.comp (.fst' hrun)
  · dsimp only
    rw [(trackedAgrees_trackedRun tm (enc a) (p.eval (enc a).length)).output,
      ((htm a).runFrom_of_le (hp (enc a))).2]

/-- **Extension of a polynomial-time Boolean function to all words.** A Boolean function computable
in polynomial time on `enc` extends to a Boolean function computable in polynomial time on `encBits`
that agrees with it on every codeword `enc a`. -/
theorem exists_bool_extension {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ∃ g : List Bool → Bool, ComputableInPolyTime g encBits encBool ∧ ∀ a, g (enc a) = f a := by
  obtain ⟨g, hg, hagree⟩ := hf.exists_bits_extension
  refine ⟨fun w => decide (g w = [true]), ComputableInPolyTime.decide_eq' hg (.const [true]),
    fun a => ?_⟩
  dsimp only
  rw [hagree]
  cases f a <;> rfl

/-- **Extension of a pair verifier to raw bit words.** A Boolean function computable in polynomial
time on `encProd enc encBits` extends to one computable in polynomial time on
`encProd encBits encBits` that agrees with it on `(enc a, w)`. -/
theorem exists_pair_bool_extension {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ W : List Bool × List Bool → Bool,
      ComputableInPolyTime W (encProd encBits encBits) encBool ∧
        ∀ a w, W (enc a, w) = V (a, w) := by
  obtain ⟨g, hg, hagree⟩ := hV.exists_bool_extension
  exact ⟨fun x => g (encProd encBits encBits x),
    hg.comp (ComputableInPolyTime.of_eq fun _ => rfl), fun a w => hagree (a, w)⟩

/-- Compute a prescribed sequence up to a unary stopping index. It suffices to
compute the next value from the input, index and current value at indices
strictly below that limit, uniformly under reindexing. The encoded values
must stay polynomially bounded through the last index. No decoder or behavior
on inconsistent states is required. -/
theorem iterate_reachable {β : Type} {code : β ↪ List Bool}
    (value : α → ℕ → β) {count size : α → ℕ}
    (hc : ComputableInPolyTime count enc encUnary)
    (hzero : ComputableInPolyTime (fun x => value x 0) enc code)
    (hnext : ∀ {δ : Type} {src : δ ↪ List Bool} (p : δ → α) (i : δ → ℕ),
      ComputableInPolyTime p src enc → ComputableInPolyTime i src encUnary →
      (∀ y, i y < count (p y)) → ComputableInPolyTime (fun y => value (p y) (i y)) src code →
      ComputableInPolyTime (fun y => value (p y) (i y + 1)) src code)
    (hs : PolyBounded (fun x => (enc x).length) size)
    (hb : ∀ x i, i ≤ count x → (code (value x i)).length ≤ size x) :
    ComputableInPolyTime (fun x => value x (count x)) enc code := by
  let frame := encProd (encProd enc encUnary) code
  let state (x : α) (i : ℕ) := ((x, i), value x i)
  let J := {p : α × ℕ // p.2 < count p.1}
  let input : J ↪ List Bool := ⟨fun p => frame (state p.val.1 p.val.2),
    fun _ _ h => Subtype.ext (congrArg Prod.fst (frame.injective h))⟩
  have read : ComputableInPolyTime (fun p : J => state p.val.1 p.val.2) input frame :=
    of_eq fun _ => rfl
  have hx := read.fst'.fst'
  have hi := read.fst'.snd'
  have hv := hnext _ _ hx hi (fun y => y.property) read.snd'
  have next := (hx.prod (unary_succ.comp' hi)).prod hv
  obtain ⟨step, hstep, agree⟩ := next.exists_bits_extension
  have start : ComputableInPolyTime (fun x => frame (state x 0)) enc encBits :=
    ((id'.prod (const 0)).prod hzero).of_enc_eq fun _ => rfl
  have bound := (((PolyBounded.const 2).mul (id'.prod hc).polyBounded_length).add
    (.const 1)).add hs
  obtain ⟨run, eq⟩ := iterate_spec hc start hstep
    (fun x i w => w = frame (state x i)) (fun _ => rfl)
    (fun x i w h hw => hw ▸ agree ⟨(x, i), h⟩) bound (by
      rintro x i _ hi rfl
      change (frame (state x i)).length ≤ _
      simp only [frame, state, Encoding.length_encProd, encUnary_apply, List.length_replicate]
      have := hb x i hi
      omega)
  have result : ComputableInPolyTime (fun x => state x (count x)) enc frame :=
    run.of_enc_eq fun x => (eq x).symm
  exact result.snd'

end Turing.MultiTapeTM.ComputableInPolyTime
