/-
Copyright (c) 2026 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.BlockReplay
import CslibFrontier.Computability.Complexity.Classes.Alternation.BlockReplay
import CslibFrontier.Computability.Complexity.Classes.Alternation.GuessVerify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The polynomial hierarchy by bounded alternation

At level `r + 1`, the machine characterization requires a finite multitape alternating decider
with polynomial time and at most `r` changes between existential and universal states on each
branch. The first state determines whether the characterization is for `SigmaP` or `PiP`.
Both bounds apply on rejecting branches as well.

Replay uses `r + 1` words of the same width, a natural polynomial dominating the clock.
Conversely, the certificate compiler plays the verifier's blocks at their prescribed widths.
This is a native formulation of the characterization in [Arora and Barak, Claim 5.11][AroraBarak07],
without identifying the tape conventions or preserving a particular time exponent.

## Main results

* `Cslib.Complexity.mem_SigmaP_succ_iff_exists_boundedATM`: existential initial state.
* `Cslib.Complexity.mem_PiP_succ_iff_exists_boundedATM`: universal initial state.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, January 2007
  draft][AroraBarak07]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α} {r : ℕ}

private theorem alternatingVerifier_iff_exists_boundedATM (first : Bool) :
    (∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool), ps.length = r + 1 ∧
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
        IsAlternatingVerifier enc (!first) ps V A) ↔
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State),
        atm.universal atm.toPTM.initial = first ∧
          atm.DecidesInTime enc A (fun a => T (enc a).length) ∧
          ∀ a (coins : List Bool), atm.switchCount (atm.universal atm.toPTM.initial) coins
            (atm.toPTM.toNTM.initCfg (enc a)) ≤ r := by
  constructor
  · rintro ⟨ps, V, hps, hV, hA⟩
    obtain ⟨T, hT, k, State, hfin, atm, hfirst, hspec⟩ :=
      exists_certificateBlockATM (enc := enc) first ps hV
    refine ⟨T, hT, k, State, hfin, atm, hfirst, ?_, ?_⟩
    · intro a
      obtain ⟨ht, hacc, _⟩ := hspec a
      exact ⟨ht, (hA a).trans hacc.symm⟩
    · intro a coins
      obtain ⟨_, _, hs⟩ := hspec a
      simpa only [hps, Nat.add_sub_cancel] using hs coins
  · rintro ⟨T, hT, k, State, hfin, atm, hfirst, hdec, hswitch⟩
    let : Finite State := hfin
    -- Extract the pointwise upper bound `C c * (X + 1)^d`, including at input length zero.
    obtain ⟨p, hp⟩ := (PolyBounded.of_polynomiallyBounded id hT).exists_polynomial
    let width (a : α) := p.eval (enc a).length
    have hwidth : ComputableInPolyTime width enc encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
    refine ⟨List.replicate (r + 1) p, atm.blockGameVerifier enc (r + 1) width,
      List.length_replicate .., atm.computableInPolyTime_blockGameVerifier enc (r + 1) hwidth, ?_⟩
    intro a
    have hreplay := atm.accepts_iff_alternation_blockGameVerifier enc a (r := r) width
      ((hdec a).1.mono (hp (enc a).length)) (hswitch a)
    simpa only [hfirst, List.map_replicate] using (hdec a).2.trans hreplay

/-- `SigmaP (r + 1)` consists exactly of the languages decided in polynomial time by a finite
native alternating machine with an existential initial state and at most `r` switches on
every branch. -/
theorem mem_SigmaP_succ_iff_exists_boundedATM : A ∈ SigmaP (r + 1) enc ↔
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State),
        atm.universal atm.toPTM.initial = false ∧
          atm.DecidesInTime enc A (fun a => T (enc a).length) ∧
          ∀ a (coins : List Bool), atm.switchCount (atm.universal atm.toPTM.initial) coins
            (atm.toPTM.toNTM.initCfg (enc a)) ≤ r :=
  mem_SigmaP.trans (alternatingVerifier_iff_exists_boundedATM (r := r) false)

/-- `PiP (r + 1)` consists exactly of the languages decided in polynomial time by a finite
native alternating machine with a universal initial state and at most `r` switches on
every branch. -/
theorem mem_PiP_succ_iff_exists_boundedATM : A ∈ PiP (r + 1) enc ↔
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State),
        atm.universal atm.toPTM.initial = true ∧
          atm.DecidesInTime enc A (fun a => T (enc a).length) ∧
          ∀ a (coins : List Bool), atm.switchCount (atm.universal atm.toPTM.initial) coins
            (atm.toPTM.toNTM.initCfg (enc a)) ≤ r :=
  mem_PiP.trans (alternatingVerifier_iff_exists_boundedATM (r := r) true)

-- With one certificate bit selecting an input bit, the zero-switch machines decide OR and AND.
open ComputableInPolyTime in
private example (first : Bool) :
    let enc := encProd encBool encBool
    let A : Set (Bool × Bool) := {a | (if first then a.1 && a.2 else a.1 || a.2) = true}
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State),
        atm.universal atm.toPTM.initial = first ∧
          atm.DecidesInTime enc A (fun a => T (enc a).length) ∧
          ∀ a (coins : List Bool), atm.switchCount (atm.universal atm.toPTM.initial) coins
            (atm.toPTM.toNTM.initCfg (enc a)) ≤ 0 := by
  dsimp only
  let enc := encProd encBool encBool
  let V (z : (Bool × Bool) × List Bool) : Bool := if z.2.headD false then z.1.1 else z.1.2
  have hinput := fst enc encBits
  have hchoice := (headD (encA := encBool) (encL := encBits) false).comp (snd enc encBits)
  have hV : ComputableInPolyTime V (encProd enc encBits) encBool :=
    hchoice.ite' ((fst encBool encBool).comp hinput) ((snd encBool encBool).comp hinput)
  cases first with
  | false =>
    refine (mem_SigmaP_succ_iff_exists_boundedATM (r := 0)).mp
      (mem_SigmaP.mpr ⟨[1], V, rfl, hV, ?_⟩)
    rintro ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, List.map_cons, List.map_nil, Polynomial.eval_one,
      alternation_true_one_cons, alternation_nil, Bool.exists_bool]
    cases a <;> cases b <;> decide
  | true =>
    refine (mem_PiP_succ_iff_exists_boundedATM (r := 0)).mp
      (mem_PiP.mpr ⟨[1], V, rfl, hV, ?_⟩)
    rintro ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, List.map_cons, List.map_nil, Polynomial.eval_one,
      alternation_false_one_cons, alternation_nil, Bool.forall_bool]
    cases a <;> cases b <;> decide

end Cslib.Complexity
