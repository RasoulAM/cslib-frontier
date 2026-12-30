/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Encoding.Delimit
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.BitString
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.TMToCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PRHL

/-!
# Sub-exponential De Morgan circuit indistinguishability

Defines concrete `(sizeBound, err)` indistinguishability (`CircuitIndistinguishableAt`) and
asymptotic sub-exponential indistinguishability (`SubExpCircuitIndistinguishableWithExp`,
`SubExpCircuitIndistinguishable`) for word ensembles `ℕ → PMF (List Bool)` against single-output
De Morgan circuits, following the integer-root convention `m ^ d ≤ κ` of
`Cslib.Crypto.PRG.IsSubexponentiallySecure` [RazborovRudich1997].

To handle variable-length word ensembles (such as encoded matrices, group tuples, or obfuscated
programs of length at most `width κ`) without zero-padding collisions (`[false]` vs
`[false, false]`), `toFixedBitString w bs` frames `bs` via `Cslib.Encoding.delimit` into
`BitString (2 * w + 1)`. Every word `bs` with `bs.length ≤ w` is uniquely recovered by
`Cslib.Encoding.undelimit`, hard-wiring a fixed prefix `u ++ ·` is a pure wire/constant
substitution costing at most two gates, and fixed-width ensembles embed into and project from
`PRG.IsCircuitTest` with zero / two-gate overhead.

## Main definitions

* `Cslib.Crypto.toFixedBitString`: length-preserving framed embedding of `List Bool` (up to
  length `w`) into `BitString (2 * w + 1)`.
* `Cslib.Crypto.delimitExactSub`: wire/constant substitution framing an exact-width `BitString w`
  into `BitString (2 * w + 1)`.
* `Cslib.Crypto.circuitDistinguishingAdvantage`: `Game.advantage` of a De Morgan circuit
  distinguisher between two word distributions.
* `Cslib.Crypto.CircuitIndistinguishableAt`: concrete `(sizeBound, err)` circuit
  indistinguishability at max word length `w`.
* `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp`: sub-exponential circuit
  indistinguishability at reciprocal exponent `d > 0` (`m ^ d ≤ κ`, size `2 ^ m`, error `2 ^ -m`).
* `Cslib.Crypto.SubExpCircuitIndistinguishable`: existential-exponent sub-exponential circuit
  indistinguishability.

## Main results

* `Cslib.Crypto.undelimit_ofFn_toFixedBitString`, `Cslib.Crypto.toFixedBitString_injective_on`,
  `Cslib.Crypto.toFixedBitString_ofFn_eq_substitute`:
  framed words of length at most `w` round-trip through `Cslib.Encoding.undelimit`, and framing an
  exact-width `BitString w` equals `substitute (delimitExactSub w)`.
* `Cslib.Crypto.CircuitIndistinguishableAt.refl`,
  `Cslib.Crypto.CircuitIndistinguishableAt.symm`,
  `Cslib.Crypto.CircuitIndistinguishableAt.trans`,
  `Cslib.Crypto.CircuitIndistinguishableAt.mono`,
  `Cslib.Crypto.CircuitIndistinguishableAt.of_width_le`,
  `Cslib.Crypto.CircuitIndistinguishableAt.of_width_ge`,
  `Cslib.Crypto.CircuitIndistinguishableAt.switch_width`,
  `Cslib.Crypto.CircuitIndistinguishableAt.map_circuit`,
  `Cslib.Crypto.CircuitIndistinguishableAt.bind_of_support`,
  `Cslib.Crypto.CircuitIndistinguishableAt.bind_map_append`:
  structural, width-monotonicity, circuit-wrapper composition, mixture-averaging, and prefix
  hard-wiring properties.
* `Cslib.Crypto.exists_hardwired_prefix_gt`: averaging / hard-wiring extraction of a worst-case
  auxiliary prefix with `+ 2` gate overhead.
* `Cslib.Crypto.CircuitIndistinguishableAt.advantage_le_of_computableInTime`,
  `Cslib.Crypto.CircuitIndistinguishableAt.advantage_le_of_computableInPolyTime`: concrete bridges
  from circuit indistinguishability to time-bounded and polynomial-time deterministic advised tests.
* `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp.of_width_le`,
  `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp.eventually_const_error`,
  `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp.nonuniformlyIndistinguishable`,
  `Cslib.Crypto.SubExpCircuitIndistinguishable.nonuniformlyIndistinguishable`,
  `Cslib.Crypto.SubExpCircuitIndistinguishable.computationallyIndistinguishable`: sub-exponential
  circuit indistinguishability (at polynomially bounded width) implies nonuniform and uniform
  computational indistinguishability.
* `Cslib.Crypto.CircuitIndistinguishableAt.prg_secure`,
  `Cslib.Crypto.CircuitIndistinguishableAt.of_prg_secure`,
  `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp.isSubexponentiallySecure`,
  `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp.of_isSubexponentiallySecure`,
  `Cslib.Crypto.SubExpCircuitIndistinguishable.of_isSubexponentiallySecure`: concrete and
  sub-exponential bridges with `Cslib.Crypto.PRG.IsCircuitTest` and
  `Cslib.Crypto.PRG.IsSubexponentiallySecure`.

## References

* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Sections 2.2 and 3.2.
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 6.1.
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding
open Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal

/-! ### Framed fixed-width word representation -/

/-- Encode a bit list `bs` (intended for `bs.length ≤ w`) into a fixed-width `(2 * w + 1)`-bit
string by framing it with `Cslib.Encoding.delimit` and padding trailing positions with `false`.
Framing preserves the exact length of every word of length at most `w`
(`undelimit_ofFn_toFixedBitString`), preventing zero-padding collisions between words of distinct
lengths such as `[false]` and `[false, false]`. -/
@[expose] def toFixedBitString (w : ℕ) (bs : List Bool) : BitString (2 * w + 1) :=
  BitString.ofList (2 * w + 1) (delimit bs)

/-- Even positions of `toFixedBitString w bs` hold the framing markers `decide (i < bs.length)`. -/
@[simp, scoped grind =]
theorem toFixedBitString_even {w i : ℕ} (bs : List Bool) (hi : 2 * i < 2 * w + 1) :
    toFixedBitString w bs ⟨2 * i, hi⟩ = decide (i < bs.length) :=
  Turing.MultiTapeTM.getD_delimit_two_mul bs i

/-- Odd positions of `toFixedBitString w bs` hold the payload bits `bs.getD i false`. -/
@[simp, scoped grind =]
theorem toFixedBitString_odd {w i : ℕ} (bs : List Bool) (hi : 2 * i + 1 < 2 * w + 1) :
    toFixedBitString w bs ⟨2 * i + 1, hi⟩ = bs.getD i false :=
  Turing.MultiTapeTM.getD_delimit_two_mul_add_one bs i

/-- Reading `toFixedBitString w bs` back as a list appends `2 * (w - bs.length)` trailing `false`
bits to `delimit bs` whenever `bs.length ≤ w`. -/
theorem ofFn_toFixedBitString {w : ℕ} {bs : List Bool} (h : bs.length ≤ w) :
    List.ofFn (toFixedBitString w bs) =
      delimit bs ++ List.replicate (2 * (w - bs.length)) false := by
  rw [toFixedBitString, BitString.ofFn_ofList_eq_take, List.take_append]
  have hlen : (delimit bs).length = 2 * bs.length + 1 := length_delimit bs
  have hle : (delimit bs).length ≤ 2 * w + 1 := by omega
  rw [List.take_of_length_le hle, List.take_replicate,
    Nat.min_eq_left (by omega : 2 * w + 1 - (delimit bs).length ≤ 2 * w + 1)]
  congr 2
  omega

/-- Framing and padding to width `2 * w + 1` round-trips through `Cslib.Encoding.undelimit` for
every word of length at most `w`. -/
@[scoped grind =]
theorem undelimit_ofFn_toFixedBitString {w : ℕ} {bs : List Bool} (h : bs.length ≤ w) :
    undelimit (List.ofFn (toFixedBitString w bs)) = bs := by
  rw [ofFn_toFixedBitString h, undelimit_delimit_append]

/-- `toFixedBitString w` is injective on all words of length at most `w`. -/
theorem toFixedBitString_injective_on {w : ℕ} {bs₁ bs₂ : List Bool}
    (h₁ : bs₁.length ≤ w) (h₂ : bs₂.length ≤ w)
    (heq : toFixedBitString w bs₁ = toFixedBitString w bs₂) : bs₁ = bs₂ := by
  rw [← undelimit_ofFn_toFixedBitString h₁, ← undelimit_ofFn_toFixedBitString h₂, heq]

private theorem delimit_append_eq_flatMap (u x : List Bool) :
    delimit (u ++ x) = (u.flatMap fun b => [true, b]) ++ delimit x := by
  simp only [delimit, List.flatMap_append, List.append_assoc]

private def prefixFixedSub (u : List Bool) (wX wTotal : ℕ)
    (j : Fin (2 * wTotal + 1)) : Fin (2 * wX + 1) ⊕ Bool :=
  if j.val < 2 * u.length then
    .inr ((u.flatMap fun b => [true, b]).getD j.val false)
  else if h₂ : j.val - 2 * u.length < 2 * wX + 1 then
    .inl ⟨j.val - 2 * u.length, h₂⟩
  else
    .inr false

private theorem toFixedBitString_append_eq_substitute {wX wTotal : ℕ} (u : List Bool)
    {x : List Bool} (hx : x.length ≤ wX) :
    toFixedBitString wTotal (u ++ x) =
      substitute (prefixFixedSub u wX wTotal) (toFixedBitString wX x) := by
  funext j
  simp only [toFixedBitString, BitString.ofList, substitute, prefixFixedSub,
    delimit_append_eq_flatMap]
  set p := u.flatMap fun b => [true, b]
  have hp : p.length = 2 * u.length := Turing.MultiTapeTM.length_flatMap_pair u
  by_cases h₁ : j.val < 2 * u.length
  · simp only [h₁, ↓reduceIte, Sum.elim_inr, id_eq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  · by_cases h₂ : j.val - 2 * u.length < 2 * wX + 1
    · simp only [h₁, h₂, ↓reduceIte, ↓reduceDIte, Sum.elim_inl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hp,
        ← List.getD_eq_getElem?_getD]
      rfl
    · simp only [h₁, h₂, ↓reduceIte, ↓reduceDIte, Sum.elim_inr, id_eq]
      have hlen : (p ++ delimit x).length ≤ j.val := by
        simp only [List.length_append, hp, length_delimit]
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
      rfl

private theorem toFixedBitString_pad_eq_substitute {w₁ w₂ : ℕ} {bs : List Bool}
    (hbs : bs.length ≤ w₁) :
    toFixedBitString w₂ bs =
      substitute (padInputs (2 * w₁ + 1) (2 * w₂ + 1)) (toFixedBitString w₁ bs) := by
  funext j
  simp only [toFixedBitString, BitString.ofList, substitute, padInputs]
  by_cases h : j.val < 2 * w₁ + 1
  · simp only [h, ↓reduceDIte, Sum.elim_inl]
    rfl
  · simp only [h, ↓reduceDIte, Sum.elim_inr, id_eq]
    have hlen : (delimit bs).length ≤ j.val := by
      rw [length_delimit]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
    rfl

/-- Wire/constant substitution framing an exact-width `w`-bit string `y` into
`toFixedBitString w (List.ofFn y)` (`true` at even positions `< 2 * w`, `y (j / 2)` at odd
positions `< 2 * w`, and terminating `false` at position `2 * w`). -/
@[expose] def delimitExactSub (w : ℕ) (j : Fin (2 * w + 1)) : Fin w ⊕ Bool :=
  if h : j.val < 2 * w then
    if j.val % 2 = 0 then .inr true else .inl ⟨j.val / 2, by omega⟩
  else .inr false

/-- Framing an exact-width `BitString w` via `toFixedBitString w ∘ List.ofFn` is realized by the
wire/constant substitution `delimitExactSub w`. -/
theorem toFixedBitString_ofFn_eq_substitute {w : ℕ} (y : BitString w) :
    toFixedBitString w (List.ofFn y) = substitute (delimitExactSub w) y := by
  funext j
  simp only [toFixedBitString, BitString.ofList, substitute, delimitExactSub]
  have hjlt : j.val < (delimit (List.ofFn y)).length := by
    rw [length_delimit, List.length_ofFn]
    exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some,
    getElem_delimit (List.ofFn y) j.val hjlt]
  simp only [List.length_ofFn]
  by_cases h : j.val < 2 * w
  · simp only [h, ↓reduceDIte]
    split_ifs <;> simp
  · simp only [h, ↓reduceDIte, Sum.elim_inr, id_eq]

/-! ### Concrete circuit distinguishing advantage and indistinguishability -/

/-- Concrete distinguishing advantage of a single-output De Morgan circuit `D` of framed width
`2 * w + 1` between two word distributions `X, Y : PMF (List Bool)`. Defined directly via
`Game.advantage` so all game-hopping and mixture lemmas apply without conversion overhead. -/
-- game-spelling: exempt[bespoke-advantage-def] (thin wrapper around canonical Game.advantage)
@[expose] noncomputable def circuitDistinguishingAdvantage {w : ℕ}
    (D : Circuit signature (2 * w + 1) 1) (X Y : PMF (List Bool)) : ℝ≥0 :=
  Game.advantage
    (X.map fun bs => D.eval interpretation (toFixedBitString w bs) 0)
    (Y.map fun bs => D.eval interpretation (toFixedBitString w bs) 0)

/-- Any circuit has zero distinguishing advantage between identical distributions. -/
@[simp, scoped grind =]
theorem circuitDistinguishingAdvantage_self {w : ℕ} (D : Circuit signature (2 * w + 1) 1)
    (X : PMF (List Bool)) : circuitDistinguishingAdvantage D X X = 0 :=
  Game.advantage_self _

/-- Distinguishing advantage is symmetric in the two word distributions. -/
theorem circuitDistinguishingAdvantage_comm {w : ℕ} (D : Circuit signature (2 * w + 1) 1)
    (X Y : PMF (List Bool)) :
    circuitDistinguishingAdvantage D X Y = circuitDistinguishingAdvantage D Y X :=
  Game.advantage_comm _ _

/-- Triangle inequality for circuit distinguishing advantage. -/
theorem circuitDistinguishingAdvantage_triangle {w : ℕ} (D : Circuit signature (2 * w + 1) 1)
    (X Y Z : PMF (List Bool)) :
    circuitDistinguishingAdvantage D X Z ≤
      circuitDistinguishingAdvantage D X Y + circuitDistinguishingAdvantage D Y Z :=
  Game.advantage_triangle _ _ _

/-- Circuit distinguishing advantage is at most one. -/
theorem circuitDistinguishingAdvantage_le_one {w : ℕ} (D : Circuit signature (2 * w + 1) 1)
    (X Y : PMF (List Bool)) : circuitDistinguishingAdvantage D X Y ≤ 1 :=
  Game.advantage_le_one _ _

/-- Real-valued formula for `circuitDistinguishingAdvantage`. -/
theorem coe_circuitDistinguishingAdvantage {w : ℕ} (D : Circuit signature (2 * w + 1) 1)
    (X Y : PMF (List Bool)) :
    (circuitDistinguishingAdvantage D X Y : ℝ) =
      |((X.map fun bs => D.eval interpretation (toFixedBitString w bs) 0) true).toReal -
        ((Y.map fun bs => D.eval interpretation (toFixedBitString w bs) 0) true).toReal| :=
  Game.coe_advantage _ _

/-- Mapping both distributions through a function `f` realized on framed words by a circuit `F`
equals evaluating the composed circuit `D.comp F` on the original distributions. -/
theorem circuitDistinguishingAdvantage_map_eq_comp {w₁ w₂ : ℕ}
    (D : Circuit signature (2 * w₂ + 1) 1) (F : Circuit signature (2 * w₁ + 1) (2 * w₂ + 1))
    (f : List Bool → List Bool) {X Y : PMF (List Bool)}
    (hX : ∀ bs ∈ X.support,
      F.eval interpretation (toFixedBitString w₁ bs) = toFixedBitString w₂ (f bs))
    (hY : ∀ bs ∈ Y.support,
      F.eval interpretation (toFixedBitString w₁ bs) = toFixedBitString w₂ (f bs)) :
    circuitDistinguishingAdvantage D (X.map f) (Y.map f) =
      circuitDistinguishingAdvantage (D.comp F) X Y := by
  have hcongr (P : PMF (List Bool))
      (hP : ∀ bs ∈ P.support,
        F.eval interpretation (toFixedBitString w₁ bs) = toFixedBitString w₂ (f bs)) :
      (P.map f).map (fun bs => D.eval interpretation (toFixedBitString w₂ bs) 0) =
        P.map (fun bs => (D.comp F).eval interpretation (toFixedBitString w₁ bs) 0) := by
    rw [PMF.map_comp]
    refine PMF.bind_congr_on_support P _ _ fun bs hbs => ?_
    simp only [Function.comp_apply, Circuit.eval_comp, hP bs hbs]
  simp only [circuitDistinguishingAdvantage, hcongr X hX, hcongr Y hY]

/-- Concrete `(sizeBound, err)` circuit indistinguishability for word distributions supported on
words of length at most `w` (framed via `toFixedBitString w` into `2 * w + 1` input wires).
Both `X` and `Y` must be supported on words of length at most `w`, and every De Morgan circuit of
size at most `sizeBound` has distinguishing advantage at most `err`.
(`assumptions.md` status: **vocabulary**.) -/
@[expose] def CircuitIndistinguishableAt (w sizeBound : ℕ) (err : ℝ≥0)
    (X Y : PMF (List Bool)) : Prop :=
  (∀ bs ∈ X.support, bs.length ≤ w) ∧
  (∀ bs ∈ Y.support, bs.length ≤ w) ∧
  ∀ D : Circuit signature (2 * w + 1) 1, D.size ≤ sizeBound →
    circuitDistinguishingAdvantage D X Y ≤ err

namespace CircuitIndistinguishableAt

/-- Reflexivity: every distribution supported on words of length at most `w` is
`(sizeBound, err)`-indistinguishable from itself. -/
theorem refl {w sizeBound : ℕ} {err : ℝ≥0} {X : PMF (List Bool)}
    (hX : ∀ bs ∈ X.support, bs.length ≤ w) :
    CircuitIndistinguishableAt w sizeBound err X X :=
  ⟨hX, hX, fun D _ => by simp⟩

/-- Symmetry: swapping the two distributions preserves concrete circuit indistinguishability. -/
theorem symm {w sizeBound : ℕ} {err : ℝ≥0} {X Y : PMF (List Bool)}
    (h : CircuitIndistinguishableAt w sizeBound err X Y) :
    CircuitIndistinguishableAt w sizeBound err Y X := by
  obtain ⟨hX, hY, hsec⟩ := h
  refine ⟨hY, hX, fun D hD => ?_⟩
  rw [circuitDistinguishingAdvantage_comm]
  exact hsec D hD

/-- Triangle inequality: concrete circuit indistinguishability adds error bounds across a hop. -/
theorem trans {w sizeBound : ℕ} {err₁ err₂ : ℝ≥0} {X Y Z : PMF (List Bool)}
    (hXY : CircuitIndistinguishableAt w sizeBound err₁ X Y)
    (hYZ : CircuitIndistinguishableAt w sizeBound err₂ Y Z) :
    CircuitIndistinguishableAt w sizeBound (err₁ + err₂) X Z := by
  obtain ⟨hX, -, hsecXY⟩ := hXY
  obtain ⟨-, hZ, hsecYZ⟩ := hYZ
  exact ⟨hX, hZ, fun D hD =>
    (circuitDistinguishingAdvantage_triangle D X Y Z).trans
      (add_le_add (hsecXY D hD) (hsecYZ D hD))⟩

/-- Monotonicity in size bound (antitone) and error bound (monotone). -/
theorem mono {w sizeBound₁ sizeBound₂ : ℕ} {err₁ err₂ : ℝ≥0} {X Y : PMF (List Bool)}
    (h : CircuitIndistinguishableAt w sizeBound₂ err₁ X Y)
    (hsize : sizeBound₁ ≤ sizeBound₂) (herr : err₁ ≤ err₂) :
    CircuitIndistinguishableAt w sizeBound₁ err₂ X Y := by
  obtain ⟨hX, hY, hsec⟩ := h
  exact ⟨hX, hY, fun D hD => (hsec D (hD.trans hsize)).trans herr⟩

/-- Widening the declared width bound from `w₁` to `w₂ ≥ w₁` costs at most two gates (to supply
the trailing `false` constants). -/
theorem of_width_le {w₁ w₂ sizeBound : ℕ} {err : ℝ≥0} {X Y : PMF (List Bool)}
    (hw : w₁ ≤ w₂) (h : CircuitIndistinguishableAt w₁ (sizeBound + 2) err X Y) :
    CircuitIndistinguishableAt w₂ sizeBound err X Y := by
  obtain ⟨hX, hY, hsec⟩ := h
  refine ⟨fun bs hbs => (hX bs hbs).trans hw, fun bs hbs => (hY bs hbs).trans hw, fun D hD => ?_⟩
  let F : Circuit signature (2 * w₁ + 1) (2 * w₂ + 1) :=
    substituteCircuit (padInputs (2 * w₁ + 1) (2 * w₂ + 1))
  have hAdv :
      circuitDistinguishingAdvantage D X Y = circuitDistinguishingAdvantage (D.comp F) X Y := by
    simpa only [PMF.map_id] using
      circuitDistinguishingAdvantage_map_eq_comp D F id
        (fun bs hbs => (eval_substituteCircuit _ _).trans
          (toFixedBitString_pad_eq_substitute (hX bs hbs)).symm)
        (fun bs hbs => (eval_substituteCircuit _ _).trans
          (toFixedBitString_pad_eq_substitute (hY bs hbs)).symm)
  rw [hAdv]
  exact hsec (D.comp F) (by simp only [Circuit.size_comp, F, size_substituteCircuit]; omega)

/-- Narrowing the declared width bound from `w₂` to `w₁ ≤ w₂` on distributions already supported on
words of length at most `w₁` costs zero gates: reading only the first `2 * w₁ + 1` input wires is
pure wiring. -/
theorem of_width_ge {w₁ w₂ sizeBound : ℕ} {err : ℝ≥0} {X Y : PMF (List Bool)}
    (hw : w₁ ≤ w₂)
    (hX : ∀ bs ∈ X.support, bs.length ≤ w₁) (hY : ∀ bs ∈ Y.support, bs.length ≤ w₁)
    (h : CircuitIndistinguishableAt w₂ sizeBound err X Y) :
    CircuitIndistinguishableAt w₁ sizeBound err X Y := by
  obtain ⟨-, -, hsec⟩ := h
  refine ⟨hX, hY, fun D hD => ?_⟩
  let F : Circuit signature (2 * w₂ + 1) (2 * w₁ + 1) :=
    Circuit.wiring signature (Fin.castLE (by omega))
  have hF (bs : List Bool) :
      F.eval interpretation (toFixedBitString w₂ bs) = toFixedBitString w₁ bs := by
    funext i
    simp [F, toFixedBitString, BitString.ofList]
  have hAdv :
      circuitDistinguishingAdvantage D X Y = circuitDistinguishingAdvantage (D.comp F) X Y := by
    simpa only [PMF.map_id] using
      circuitDistinguishingAdvantage_map_eq_comp D F id (fun bs _ => hF bs) (fun bs _ => hF bs)
  rw [hAdv]
  exact hsec (D.comp F) (by
    simp only [Circuit.size_comp, F, Circuit.size_wiring, zero_add]
    exact hD)

/-- Switching the declared width bound from `w₁` to any `w₂` that still bounds both supports costs
at most two gates (zero when `w₂ ≤ w₁`, at most two when `w₁ ≤ w₂`). -/
theorem switch_width {w₁ w₂ sizeBound : ℕ} {err : ℝ≥0} {X Y : PMF (List Bool)}
    (hX : ∀ bs ∈ X.support, bs.length ≤ w₂) (hY : ∀ bs ∈ Y.support, bs.length ≤ w₂)
    (h : CircuitIndistinguishableAt w₁ (sizeBound + 2) err X Y) :
    CircuitIndistinguishableAt w₂ sizeBound err X Y := by
  rcases le_total w₁ w₂ with hle | hle
  · exact h.of_width_le hle
  · exact (h.mono (Nat.le_add_right sizeBound 2) le_rfl).of_width_ge hle hX hY

/-- Postprocessing both word distributions by a function `f` (whose outputs on both supports have
length at most `w₂`) realized on framed words by a circuit `F` of size at most `overhead` preserves
concrete circuit indistinguishability with additive circuit-size cost `overhead`. -/
theorem map_circuit {w₁ w₂ sizeBound overhead : ℕ} {err : ℝ≥0}
    {X Y : PMF (List Bool)} {f : List Bool → List Bool}
    (F : Circuit signature (2 * w₁ + 1) (2 * w₂ + 1)) (hFsize : F.size ≤ overhead)
    (hfX : ∀ bs ∈ X.support, (f bs).length ≤ w₂)
    (hfY : ∀ bs ∈ Y.support, (f bs).length ≤ w₂)
    (hX : ∀ bs ∈ X.support,
      F.eval interpretation (toFixedBitString w₁ bs) = toFixedBitString w₂ (f bs))
    (hY : ∀ bs ∈ Y.support,
      F.eval interpretation (toFixedBitString w₁ bs) = toFixedBitString w₂ (f bs))
    (h : CircuitIndistinguishableAt w₁ (sizeBound + overhead) err X Y) :
    CircuitIndistinguishableAt w₂ sizeBound err (X.map f) (Y.map f) := by
  obtain ⟨-, -, hsec⟩ := h
  refine ⟨?_, ?_, fun D hD => ?_⟩
  · intro bs hbs
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact hfX x hx
  · intro bs hbs
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    exact hfY x hx
  · rw [circuitDistinguishingAdvantage_map_eq_comp D F f hX hY]
    exact hsec (D.comp F) (by simp only [Circuit.size_comp]; omega)

/-- Mixture averaging: if `X a` and `Y a` are `(sizeBound, err)`-indistinguishable for every
`a ∈ μ.support`, then `μ.bind X` and `μ.bind Y` are `(sizeBound, err)`-indistinguishable. -/
theorem bind_of_support {α : Type*} {w sizeBound : ℕ} {err : ℝ≥0}
    (μ : PMF α) (X Y : α → PMF (List Bool))
    (h : ∀ a ∈ μ.support, CircuitIndistinguishableAt w sizeBound err (X a) (Y a)) :
    CircuitIndistinguishableAt w sizeBound err (μ.bind X) (μ.bind Y) := by
  refine ⟨?_, ?_, fun D hD => ?_⟩
  · intro bs hbs
    obtain ⟨a, ha, hba⟩ := (PMF.mem_support_bind_iff _ _ _).mp hbs
    obtain ⟨hXa, -, -⟩ := h a ha
    exact hXa bs hba
  · intro bs hbs
    obtain ⟨a, ha, hba⟩ := (PMF.mem_support_bind_iff _ _ _).mp hbs
    obtain ⟨-, hYa, -⟩ := h a ha
    exact hYa bs hba
  · simp only [circuitDistinguishingAdvantage, PMF.map_bind]
    exact Game.advantage_bind_le_of_support μ _ _ fun a ha => by
      obtain ⟨-, -, hsec⟩ := h a ha
      exact hsec D hD

/-- **Prefix hard-wiring under a shared auxiliary sample**: prepending a sampled prefix `pref a`
(such as `delimit (aux a)` in a framed pair `encProd encBits encBits (aux a, x)`) with
`(pref a).length + wX ≤ wTotal` preserves concrete circuit indistinguishability at cost `+ 2`
gates, because `toFixedBitString` shifts `delimit x` past constant tagged bits of `pref a`. -/
theorem bind_map_append {α : Type*} {wX wTotal sizeBound : ℕ} {err : ℝ≥0}
    (μ : PMF α) (pref : α → List Bool) (X Y : α → PMF (List Bool))
    (hTotal : ∀ a ∈ μ.support, (pref a).length + wX ≤ wTotal)
    (h : ∀ a ∈ μ.support, CircuitIndistinguishableAt wX (sizeBound + 2) err (X a) (Y a)) :
    CircuitIndistinguishableAt wTotal sizeBound err
      (μ.bind fun a => (X a).map (pref a ++ ·))
      (μ.bind fun a => (Y a).map (pref a ++ ·)) := by
  refine bind_of_support μ _ _ fun a ha => ?_
  obtain ⟨hXa, hYa, -⟩ := h a ha
  let F : Circuit signature (2 * wX + 1) (2 * wTotal + 1) :=
    substituteCircuit (prefixFixedSub (pref a) wX wTotal)
  exact map_circuit F (by simp [F])
    (fun x hx => by
      rw [List.length_append]
      exact (Nat.add_le_add_left (hXa x hx) _).trans (hTotal a ha))
    (fun x hx => by
      rw [List.length_append]
      exact (Nat.add_le_add_left (hYa x hx) _).trans (hTotal a ha))
    (fun x hx => by simp [F, toFixedBitString_append_eq_substitute (pref a) (hXa x hx)])
    (fun x hx => by simp [F, toFixedBitString_append_eq_substitute (pref a) (hYa x hx)])
    (h a ha)

end CircuitIndistinguishableAt

/-- **Averaging / hard-wiring extraction lemma**: if a circuit `D` distinguishes two prefix-paired
mixtures `(μ.bind fun a => (X a).map (pref a ++ ·))` and `(μ.bind fun a => (Y a).map (pref a ++ ·))`
with advantage strictly greater than `err`, then there exist a fixed auxiliary sample
`a ∈ μ.support` and an explicit hard-wired circuit `D'` of size at most `D.size + 2` that
distinguishes `X a` from `Y a` with advantage strictly greater than `err`. -/
theorem exists_hardwired_prefix_gt {α : Type*} {wX wTotal : ℕ} {err : ℝ≥0}
    (μ : PMF α) (pref : α → List Bool) (X Y : α → PMF (List Bool))
    (hX : ∀ a ∈ μ.support, ∀ x ∈ (X a).support, x.length ≤ wX)
    (hY : ∀ a ∈ μ.support, ∀ x ∈ (Y a).support, x.length ≤ wX)
    (D : Circuit signature (2 * wTotal + 1) 1)
    (hD : err < circuitDistinguishingAdvantage D
      (μ.bind fun a => (X a).map (pref a ++ ·))
      (μ.bind fun a => (Y a).map (pref a ++ ·))) :
    ∃ a ∈ μ.support, ∃ D' : Circuit signature (2 * wX + 1) 1,
      D'.size ≤ D.size + 2 ∧ err < circuitDistinguishingAdvantage D' (X a) (Y a) := by
  by_contra hnone
  push Not at hnone
  have hle : circuitDistinguishingAdvantage D
      (μ.bind fun a => (X a).map (pref a ++ ·))
      (μ.bind fun a => (Y a).map (pref a ++ ·)) ≤ err := by
    simp only [circuitDistinguishingAdvantage, PMF.map_bind]
    refine Game.advantage_bind_le_of_support μ _ _ fun a ha => ?_
    let F : Circuit signature (2 * wX + 1) (2 * wTotal + 1) :=
      substituteCircuit (prefixFixedSub (pref a) wX wTotal)
    change circuitDistinguishingAdvantage D
      ((X a).map (pref a ++ ·)) ((Y a).map (pref a ++ ·)) ≤ err
    rw [circuitDistinguishingAdvantage_map_eq_comp D F (pref a ++ ·)
      (fun x hx => by simp [F, toFixedBitString_append_eq_substitute (pref a) (hX a ha x hx)])
      (fun x hx => by simp [F, toFixedBitString_append_eq_substitute (pref a) (hY a ha x hx)])]
    exact hnone a ha (D.comp F) (by simp only [Circuit.size_comp, F, size_substituteCircuit]; omega)
  exact hD.not_ge hle

/-! ### Concrete TM-to-circuit bridge -/

/-- **Concrete bridge to time-bounded deterministic advised tests**: any deterministic Boolean test
`V : α × List Bool → Bool` computable in time `t` on `encProd encAux encBits` (with framed word
input decoded by `V`) has its distinguishing advantage on distributions supported on words of
length at most `w` bounded by `err` whenever `CircuitIndistinguishableAt w` holds at the quadratic
simulation size bound `C * (2 * |encAux aux| + 1 + (2 * w + 1) + t (...) + 1) ^ 2 + 2` from
`Cslib.Circuits.Boolean.exists_circuit_of_computableInTime_aux`. -/
theorem CircuitIndistinguishableAt.advantage_le_of_computableInTime
    {α : Type*} {encAux : α ↪ List Bool} {V : α × List Bool → Bool} {t s : ℕ → ℕ}
    (hV : ComputableInTimeAndSpaceOfLength V (encProd encAux encBits) encBool t s) :
    ∃ C : ℕ, ∀ {w : ℕ} {err : ℝ≥0} {X Y : PMF (List Bool)} (aux : α),
      CircuitIndistinguishableAt w
        (C * (2 * (encAux aux).length + 1 + (2 * w + 1) +
          t (2 * (encAux aux).length + 1 + (2 * w + 1)) + 1) ^ 2 + 2) err X Y →
      Game.advantage
        (X.map fun bs => V (aux, List.ofFn (toFixedBitString w bs)))
        (Y.map fun bs => V (aux, List.ofFn (toFixedBitString w bs))) ≤ err := by
  obtain ⟨C, hC⟩ := exists_circuit_of_computableInTime_aux hV
  refine ⟨C, fun {w err X Y} aux hind => ?_⟩
  obtain ⟨-, -, hsec⟩ := hind
  obtain ⟨D, hDsize, hDeval⟩ := hC aux (2 * w + 1)
  have hcongr (P : PMF (List Bool)) :
      P.map (fun bs => V (aux, List.ofFn (toFixedBitString w bs))) =
        P.map (fun bs => D.eval interpretation (toFixedBitString w bs) 0) :=
    congrArg P.map (funext fun bs => (hDeval (toFixedBitString w bs)).symm)
  rw [hcongr X, hcongr Y]
  exact hsec D hDsize

/-- **Polynomial-time bridge on raw unframed words**: any deterministic `ComputableInPolyTime`
Boolean test `V : α × List Bool → Bool` on `encProd encAux encBits` admits a monotone polynomially
bounded size schedule `p` such that, for every fixed `aux : α`, width `w`, and concrete
`CircuitIndistinguishableAt w (p ((encAux aux).length + (2 * w + 1))) err X Y`, the distinguishing
advantage of `fun bs => V (aux, bs)` on `(X, Y)` is at most `err`. Because
`CircuitIndistinguishableAt` bundles support-length bounds `≤ w`, `undelimit` recovers every
supported word losslessly. -/
theorem CircuitIndistinguishableAt.advantage_le_of_computableInPolyTime
    {α : Type*} {encAux : α ↪ List Bool} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encAux encBits) encBool) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {w : ℕ} {err : ℝ≥0} {X Y : PMF (List Bool)} (aux : α),
        CircuitIndistinguishableAt w (p ((encAux aux).length + (2 * w + 1))) err X Y →
        Game.advantage (X.map fun bs => V (aux, bs)) (Y.map fun bs => V (aux, bs)) ≤ err := by
  have hVframed : ComputableInPolyTime (fun (aux, framed) => V (aux, undelimit framed))
      (encProd encAux encBits) encBool :=
    hV.comp ((ComputableInPolyTime.fst encAux encBits).prod
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encAux encBits)))
  obtain ⟨p, hpPoly, hpMono, hp⟩ := exists_circuit_of_computableInPolyTime_aux hVframed
  refine ⟨p, hpPoly, hpMono, fun {w err X Y} aux hind => ?_⟩
  obtain ⟨hX, hY, hsec⟩ := hind
  obtain ⟨D, hDsize, hDeval⟩ := hp aux (2 * w + 1)
  have hcongr (P : PMF (List Bool)) (hP : ∀ bs ∈ P.support, bs.length ≤ w) :
      P.map (fun bs => V (aux, bs)) =
        P.map (fun bs => D.eval interpretation (toFixedBitString w bs) 0) :=
    PMF.bind_congr_on_support P _ _ fun bs hbs => by
      simpa only [Function.comp_apply, undelimit_ofFn_toFixedBitString (hP bs hbs)] using
        congrArg PMF.pure (hDeval (toFixedBitString w bs)).symm
  rw [hcongr X hX, hcongr Y hY]
  exact hsec D hDsize

/-! ### Sub-exponential circuit indistinguishability -/

/-- **Sub-exponential circuit indistinguishability** with reciprocal exponent `d : ℕ` (following
the integer-root convention `m ^ d ≤ κ` of `Cslib.Crypto.PRG.IsSubexponentiallySecure`
[RazborovRudich1997]): both ensembles are supported on words of length at most `width κ`, and for
all sufficiently large `κ` and all `m` with `m ^ d ≤ κ`, every De Morgan circuit of framed width
`2 * width κ + 1` and size at most `2 ^ m` distinguishes `X κ` from `Y κ` with advantage at most
`(2 ^ m)⁻¹`. (`assumptions.md` status: **vocabulary**.) -/
@[expose] def SubExpCircuitIndistinguishableWithExp (d : ℕ) (width : ℕ → ℕ)
    (X Y : ℕ → PMF (List Bool)) : Prop :=
  0 < d ∧
  (∀ κ, ∀ bs ∈ (X κ).support, bs.length ≤ width κ) ∧
  (∀ κ, ∀ bs ∈ (Y κ).support, bs.length ≤ width κ) ∧
  ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
    CircuitIndistinguishableAt (width κ) (2 ^ m) ((2 : ℝ≥0) ^ m)⁻¹ (X κ) (Y κ)

/-- Existential-exponent form of sub-exponential circuit indistinguishability: `X` and `Y` are
sub-exponentially indistinguishable against De Morgan circuits at some reciprocal exponent `d > 0`.
(`assumptions.md` status: **vocabulary**.) -/
@[expose] def SubExpCircuitIndistinguishable (width : ℕ → ℕ)
    (X Y : ℕ → PMF (List Bool)) : Prop :=
  ∃ d : ℕ, SubExpCircuitIndistinguishableWithExp d width X Y

namespace SubExpCircuitIndistinguishableWithExp

/-- Reflexivity for any positive exponent `d` and any ensemble supported on words of length at most
`width κ`. -/
theorem refl {d : ℕ} (hd : 0 < d) {width : ℕ → ℕ} {X : ℕ → PMF (List Bool)}
    (hX : ∀ κ, ∀ bs ∈ (X κ).support, bs.length ≤ width κ) :
    SubExpCircuitIndistinguishableWithExp d width X X :=
  ⟨hd, hX, hX, Eventually.of_forall fun κ _ _ => CircuitIndistinguishableAt.refl (hX κ)⟩

/-- Symmetry of sub-exponential circuit indistinguishability. -/
theorem symm {d : ℕ} {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishableWithExp d width X Y) :
    SubExpCircuitIndistinguishableWithExp d width Y X := by
  obtain ⟨hd, hX, hY, hsec⟩ := h
  refine ⟨hd, hY, hX, ?_⟩
  filter_upwards [hsec] with κ hκ m hm
  exact (hκ m hm).symm

/-- Enlarging the reciprocal exponent `d ≤ d'` weakens the requirement and therefore preserves
sub-exponential circuit indistinguishability. -/
theorem mono_exp {d d' : ℕ} {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishableWithExp d width X Y) (hdd' : d ≤ d') :
    SubExpCircuitIndistinguishableWithExp d' width X Y := by
  obtain ⟨hd, hX, hY, hsec⟩ := h
  refine ⟨lt_of_lt_of_le hd hdd', hX, hY, ?_⟩
  filter_upwards [hsec] with κ hκ m hm
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · refine hκ 0 ?_
    rw [Nat.zero_pow hd]
    exact Nat.zero_le κ
  · exact hκ m ((Nat.pow_le_pow_right hmpos hdd').trans hm)

/-- Transitivity: composing two sub-exponentially indistinguishable pairs at exponents `d₁`, `d₂`
gives sub-exponential indistinguishability at exponent `max d₁ d₂ + 1`. -/
theorem trans {d₁ d₂ : ℕ} {width : ℕ → ℕ} {X Y Z : ℕ → PMF (List Bool)}
    (hXY : SubExpCircuitIndistinguishableWithExp d₁ width X Y)
    (hYZ : SubExpCircuitIndistinguishableWithExp d₂ width Y Z) :
    SubExpCircuitIndistinguishableWithExp (max d₁ d₂ + 1) width X Z := by
  set d := max d₁ d₂
  obtain ⟨-, hX, -, hsec1⟩ := hXY.mono_exp (le_max_left d₁ d₂)
  obtain ⟨-, -, hZ, hsec2⟩ := hYZ.mono_exp (le_max_right d₁ d₂)
  refine ⟨Nat.succ_pos d, hX, hZ, ?_⟩
  filter_upwards [hsec1, hsec2, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 1 1]
    with κ h1 h2 hshift m hm
  have hm1 : (m + 1) ^ d ≤ κ := by simpa only [one_mul] using hshift m hm
  have htri := (h1 (m + 1) hm1).trans (h2 (m + 1) hm1)
  refine htri.mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)) ?_
  have hsum : ((2 : ℝ≥0) ^ (m + 1))⁻¹ + ((2 : ℝ≥0) ^ (m + 1))⁻¹ = ((2 : ℝ≥0) ^ m)⁻¹ := by
    rw [← two_mul, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  exact hsum.le

/-- Widening the declared width schedule from `w₁` to `w₂ ≥ w₁` preserves sub-exponential circuit
indistinguishability at reciprocal exponent `d + 1`. -/
theorem of_width_le {d : ℕ} {w₁ w₂ : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (hw : ∀ κ, w₁ κ ≤ w₂ κ) (h : SubExpCircuitIndistinguishableWithExp d w₁ X Y) :
    SubExpCircuitIndistinguishableWithExp (d + 1) w₂ X Y := by
  obtain ⟨-, hX, hY, hS⟩ := h
  refine ⟨Nat.succ_pos d, fun κ bs hbs => (hX κ bs hbs).trans (hw κ),
    fun κ bs hbs => (hY κ bs hbs).trans (hw κ), ?_⟩
  filter_upwards [hS, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 1 2] with κ hκ hsh m hm
  have hsz : 2 ^ m + 2 ≤ 2 ^ (m + 2) := by
    have := Nat.one_le_pow m 2 (by omega)
    have : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    omega
  refine ((hκ (m + 2) (by simpa only [one_mul] using hsh m hm)).mono hsz ?_).of_width_le (hw κ)
  exact inv_anti₀ (by positivity)
    (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ m + 2))

/-- Sub-exponential circuit indistinguishability implies concrete `(2 ^ m, γ)` circuit
indistinguishability for any constant tolerance `γ > 0` at the same reciprocal exponent `d`. -/
theorem eventually_const_error {d : ℕ} {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishableWithExp d width X Y) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
      CircuitIndistinguishableAt (width κ) (2 ^ m) γ (X κ) (Y κ) := by
  obtain ⟨hd, -, -, hS⟩ := h
  have hrootLow : PolynomiallyLowerBounded (Nat.nthRoot d) :=
    ⟨1, d, fun κ => by simpa only [one_mul] using (Nat.lt_pow_nthRoot_add_one hd.ne' κ).le⟩
  have h0 : Tendsto (fun κ => ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹) atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using
      negligible_inv_two_pow_of_polynomiallyLowerBounded hrootLow 0
  have hneg := h0.eventually (Iio_mem_nhds hγ)
  exact hS.mp (hneg.mono fun κ hlt hκ m hm =>
    (hκ (Nat.nthRoot d κ) (Nat.pow_nthRoot_le (.inl hd.ne'))).mono
      (Nat.pow_le_pow_right (by omega) ((Nat.le_nthRoot_iff hd.ne').2 hm)) hlt.le)

/-- Forget the explicit reciprocal exponent to obtain `SubExpCircuitIndistinguishable`. -/
theorem subExp {d : ℕ} {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishableWithExp d width X Y) :
    SubExpCircuitIndistinguishable width X Y :=
  ⟨d, h⟩

end SubExpCircuitIndistinguishableWithExp

namespace SubExpCircuitIndistinguishable

/-- Reflexivity of `SubExpCircuitIndistinguishable`. -/
theorem refl {width : ℕ → ℕ} {X : ℕ → PMF (List Bool)}
    (hX : ∀ κ, ∀ bs ∈ (X κ).support, bs.length ≤ width κ) :
    SubExpCircuitIndistinguishable width X X :=
  ⟨1, SubExpCircuitIndistinguishableWithExp.refl Nat.one_pos hX⟩

/-- Symmetry of `SubExpCircuitIndistinguishable`. -/
theorem symm {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishable width X Y) :
    SubExpCircuitIndistinguishable width Y X :=
  let ⟨d, hd⟩ := h
  ⟨d, hd.symm⟩

/-- Transitivity of `SubExpCircuitIndistinguishable`. -/
theorem trans {width : ℕ → ℕ} {X Y Z : ℕ → PMF (List Bool)}
    (hXY : SubExpCircuitIndistinguishable width X Y)
    (hYZ : SubExpCircuitIndistinguishable width Y Z) :
    SubExpCircuitIndistinguishable width X Z :=
  let ⟨_, h1⟩ := hXY
  let ⟨_, h2⟩ := hYZ
  ⟨_, h1.trans h2⟩

end SubExpCircuitIndistinguishable

/-! ### Bridge to `NonuniformlyIndistinguishable` and `ComputationallyIndistinguishable` -/

private theorem encAdvisedInput_eq_delimit_append (κ : ℕ) (adv word : List Bool) :
    encAdvisedInput ((κ, adv), word) = delimit (encProd encUnary encBits (κ, adv)) ++ word := by
  simp only [encAdvisedInput, encAdvisedInputWith, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply]

private theorem distinguishingGame_advised_eq_bind_coins
    {test : (ℕ × List Bool) × List Bool → ProbComp Bool}
    {rawEval : List Bool → List Bool → List Bool} {c dCoin κ width : ℕ}
    (adv : List Bool) (P : PMF (List Bool)) (hPlen : ∀ bs ∈ P.support, bs.length ≤ width)
    (hlaw : ∀ (a : (ℕ × List Bool) × List Bool) (length : ℕ),
      c * ((encAdvisedInput a).length + 1) ^ dCoin ≤ length →
      (test a).eval =
        (BitString.uniformList length).map fun coins =>
          (rawEval coins (encAdvisedInput a)).headD false) :
    let pre := delimit (encProd encUnary encBits (κ, adv))
    let coinLen := c * (pre.length + width + 1) ^ dCoin
    distinguishingGame P (fun word => test ((κ, adv), word)) =
      (BitString.uniformList coinLen).bind fun coins =>
        P.map fun word => (rawEval coins (pre ++ word)).headD false := by
  intro pre coinLen
  rw [distinguishingGame_eq_bind]
  refine (PMF.bind_congr_on_support P _
    (fun word => (BitString.uniformList coinLen).bind fun coins =>
      PMF.pure ((rawEval coins (pre ++ word)).headD false)) fun word hword => ?_).trans ?_
  · have hEnc : encAdvisedInput ((κ, adv), word) = pre ++ word :=
      encAdvisedInput_eq_delimit_append κ adv word
    have hlen : (encAdvisedInput ((κ, adv), word)).length ≤ pre.length + width := by
      rw [hEnc, List.length_append]
      exact Nat.add_le_add_left (hPlen word hword) _
    rw [← hEnc]
    exact hlaw ((κ, adv), word) coinLen
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dCoin))
  · simp only [PMF.map, rhl_inline]
    rhl_swap left coins to_front

/-- **Sub-exponential circuit indistinguishability implies nonuniform computational
indistinguishability**: if `X` and `Y` are sub-exponentially indistinguishable against De Morgan
circuits at a polynomially bounded word width `width`, then every uniform strict-PPT distinguisher
with polynomially bounded advice has negligible advantage. -/
theorem SubExpCircuitIndistinguishableWithExp.nonuniformlyIndistinguishable
    {d : ℕ} {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishableWithExp d width X Y)
    (hwidth : PolynomiallyBounded width) :
    NonuniformlyIndistinguishable X Y := by
  intro advice hadvice test htest
  obtain ⟨hd, hXlen, hYlen, hsec⟩ := h
  obtain ⟨c, dCoin, rawEval, hraw, hlaw⟩ := htest.exists_padded_bool_coin_evaluator
  let evalFramed : (List Bool × List Bool) × List Bool → Bool :=
    fun ((coins, preWord), framed) => (rawEval coins (preWord ++ undelimit framed)).headD false
  have hevalFramed :
      ComputableInPolyTime evalFramed (encProd (encProd encBits encBits) encBits) encBool :=
    ComputableInPolyTime.bitsHeadDWithInput
      (hraw.comp (((ComputableInPolyTime.fst _ _).fst').prod
        (((ComputableInPolyTime.fst _ _).snd').bitsAppend
          (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd _ _)))))
      (.const false)
  obtain ⟨polyC, hpolyC, hmonoC, hcirc⟩ :=
    exists_circuit_of_computableInPolyTime_aux hevalFramed
  let pre (κ : ℕ) : List Bool := delimit (encProd encUnary encBits (κ, advice κ))
  let coinLen (κ : ℕ) : ℕ := c * ((pre κ).length + width κ + 1) ^ dCoin
  let auxBound (κ : ℕ) : ℕ := 2 * coinLen κ + 1 + (pre κ).length + (2 * width κ + 1)
  have hprePoly : PolynomiallyBounded (fun κ => (pre κ).length) := by
    have hlen : (fun κ => (pre κ).length) = fun κ => 2 * (2 * κ + 1 + (advice κ).length) + 1 := by
      funext κ
      simp only [pre, Turing.MultiTapeTM.encProd_apply, encUnary_apply,
        Turing.MultiTapeTM.encBits_apply, length_delimit, List.length_append, List.length_replicate]
    rw [hlen]
    fun_prop
  have hauxPoly : PolynomiallyBounded auxBound := by
    dsimp only [auxBound, coinLen]
    fun_prop
  have hrootLow : PolynomiallyLowerBounded (Nat.nthRoot d) :=
    ⟨1, d, fun κ => by simpa only [one_mul] using (Nat.lt_pow_nthRoot_add_one hd.ne' κ).le⟩
  obtain ⟨C, k, hCk⟩ := polynomiallyBounded_iff_le.mp (hpolyC.comp hauxPoly)
  refine negligible_of_eventually_le
    (negligible_inv_two_pow_of_polynomiallyLowerBounded hrootLow) ?_
  filter_upwards [hsec, Nat.eventually_mul_pow_le_two_pow_nthRoot hd C k] with κ hκ hκbig
  rw [distinguishingGame_advised_eq_bind_coins (advice κ) (X κ) (hXlen κ) hlaw,
    distinguishingGame_advised_eq_bind_coins (advice κ) (Y κ) (hYlen κ) hlaw]
  refine Game.advantage_bind_le_of_support (BitString.uniformList (coinLen κ)) _ _ fun coins
      hc => ?_
  obtain ⟨D, hDsize, hDeval⟩ := hcirc (coins, pre κ) (2 * width κ + 1)
  have hauxEq :
      (encProd encBits encBits (coins, pre κ)).length + (2 * width κ + 1) = auxBound κ := by
    simp only [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
      List.length_append, length_delimit, BitString.length_of_mem_support_uniformList hc, auxBound]
  have hmapEq (P : PMF (List Bool)) (hPlen : ∀ bs ∈ P.support, bs.length ≤ width κ) :
      P.map (fun word => (rawEval coins (pre κ ++ word)).headD false) =
        P.map (fun bs => D.eval interpretation (toFixedBitString (width κ) bs) 0) :=
    PMF.bind_congr_on_support P _ _ fun bs hbs => by
      simpa only [Function.comp_apply, evalFramed,
        undelimit_ofFn_toFixedBitString (hPlen bs hbs)] using
        congrArg PMF.pure (hDeval (toFixedBitString (width κ) bs)).symm
  rw [hmapEq (X κ) (hXlen κ), hmapEq (Y κ) (hYlen κ)]
  obtain ⟨-, -, hsecκ⟩ := hκ (Nat.nthRoot d κ) (Nat.pow_nthRoot_le (Or.inl hd.ne'))
  exact hsecκ D (hDsize.trans ((hmonoC hauxEq.le).trans ((hCk κ).trans hκbig)))

/-- Existential-exponent form: sub-exponential circuit indistinguishability at a polynomially
bounded width implies `NonuniformlyIndistinguishable`. -/
theorem SubExpCircuitIndistinguishable.nonuniformlyIndistinguishable
    {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishable width X Y)
    (hwidth : PolynomiallyBounded width) :
    NonuniformlyIndistinguishable X Y :=
  let ⟨_, hd⟩ := h
  hd.nonuniformlyIndistinguishable hwidth

/-- Sub-exponential circuit indistinguishability at a polynomially bounded width implies uniform
`ComputationallyIndistinguishable`. -/
theorem SubExpCircuitIndistinguishable.computationallyIndistinguishable
    {width : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (h : SubExpCircuitIndistinguishable width X Y)
    (hwidth : PolynomiallyBounded width) :
    ComputationallyIndistinguishable X Y :=
  (h.nonuniformlyIndistinguishable hwidth).computationallyIndistinguishable

/-! ### Bridges to `PRG.IsCircuitTest` and `PRG.IsSubexponentiallySecure` -/

/-- Concrete circuit indistinguishability of a generator's word ensemble from
`BitString.uniformList` implies `PRG.Generator.Secure` against `PRG.IsCircuitTest sizeBound`
with zero gate loss. -/
theorem CircuitIndistinguishableAt.prg_secure {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {w sizeBound : ℕ} {err : ℝ≥0} (G : PRG.Generator Seed (BitString w))
    (h : CircuitIndistinguishableAt w sizeBound err
      (G.outputDist.map List.ofFn) (BitString.uniformList w)) :
    G.Secure (PRG.IsCircuitTest sizeBound) err := by
  obtain ⟨-, -, hsec⟩ := h
  intro adversary hadv
  obtain ⟨D, hDsize, rfl⟩ := (PRG.isCircuitTest_iff_exists_circuit adversary).mp hadv
  let wire : Circuit signature (2 * w + 1) w :=
    Circuit.wiring signature fun i : Fin w => ⟨2 * i.val + 1, by omega⟩
  have hwire (y : BitString w) :
      wire.eval interpretation (toFixedBitString w (List.ofFn y)) = y := by
    funext i
    simp [wire, toFixedBitString_odd, List.getD_eq_getElem?_getD]
  simpa only [PRG.Generator.advantage_eq_game, PRG.Generator.realExperiment,
    PRG.Generator.idealExperiment, BitString.uniformList, circuitDistinguishingAdvantage, PMF.map,
    rhl_inline, Circuit.eval_comp, hwire] using
    NNReal.coe_le_coe.mpr (hsec (D.comp wire) (by
      simpa only [Circuit.size_comp, wire, Circuit.size_wiring, zero_add] using hDsize))

/-- Concrete `PRG.Generator.Secure` against `PRG.IsCircuitTest (sizeBound + 2)` implies concrete
circuit indistinguishability `CircuitIndistinguishableAt w sizeBound err` of the generator's word
ensemble from `BitString.uniformList w`. -/
theorem CircuitIndistinguishableAt.of_prg_secure {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {w sizeBound : ℕ} {err : ℝ≥0} (G : PRG.Generator Seed (BitString w))
    (h : G.Secure (PRG.IsCircuitTest (sizeBound + 2)) err) :
    CircuitIndistinguishableAt w sizeBound err
      (G.outputDist.map List.ofFn) (BitString.uniformList w) := by
  refine ⟨?_, ?_, fun D hDsize => ?_⟩
  · intro bs hbs
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · intro bs hbs
    exact (BitString.length_of_mem_support_uniformList hbs).le
  · let F : Circuit signature w (2 * w + 1) := substituteCircuit (delimitExactSub w)
    have hF (y : BitString w) :
        F.eval interpretation y = toFixedBitString w (List.ofFn y) := by
      simp [F, toFixedBitString_ofFn_eq_substitute]
    have hadm : PRG.IsCircuitTest (sizeBound + 2)
        (fun y => PMF.pure ((D.comp F).eval interpretation y 0)) :=
      (PRG.isCircuitTest_iff_exists_circuit _).mpr
        ⟨D.comp F, by simp only [Circuit.size_comp, F, size_substituteCircuit]; omega, rfl⟩
    rw [← NNReal.coe_le_coe]
    simpa only [circuitDistinguishingAdvantage, PRG.Generator.advantage_eq_game,
      PRG.Generator.realExperiment, PRG.Generator.idealExperiment, BitString.uniformList, PMF.map,
      rhl_inline, Circuit.eval_comp, hF] using h _ hadm

/-- Sub-exponential circuit indistinguishability of a length-doubling generator family implies
`Cslib.Crypto.PRG.IsSubexponentiallySecure` with the exact same reciprocal exponent `d`. -/
theorem SubExpCircuitIndistinguishableWithExp.isSubexponentiallySecure
    {d : ℕ} {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))}
    (h : SubExpCircuitIndistinguishableWithExp d (fun k => 2 * k)
      (fun k => (G k).outputDist.map List.ofFn)
      (fun k => BitString.uniformList (2 * k))) :
    PRG.IsSubexponentiallySecure G d := by
  obtain ⟨-, -, -, hsec⟩ := h
  filter_upwards [hsec] with k hk m hm
  exact (hk m hm).prg_secure (G k)

/-- `Cslib.Crypto.PRG.IsSubexponentiallySecure G d` implies
`SubExpCircuitIndistinguishableWithExp (d + 1)` of the generator's word ensemble from
`BitString.uniformList (2 * k)`. -/
theorem SubExpCircuitIndistinguishableWithExp.of_isSubexponentiallySecure
    {d : ℕ} {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))}
    (h : PRG.IsSubexponentiallySecure G d) :
    SubExpCircuitIndistinguishableWithExp (d + 1) (fun k => 2 * k)
      (fun k => (G k).outputDist.map List.ofFn)
      (fun k => BitString.uniformList (2 * k)) := by
  refine ⟨Nat.succ_pos d, ?_, ?_, ?_⟩
  · intro k bs hbs
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simp
  · intro k bs hbs
    exact (BitString.length_of_mem_support_uniformList hbs).le
  · filter_upwards [h, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 1 2] with k hk hshift m hm
    have hm2 : (m + 2) ^ d ≤ k := by simpa only [one_mul] using hshift m hm
    have hsec := hk (m + 2) hm2
    have hsz : 2 ^ m + 2 ≤ 2 ^ (m + 2) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      calc 2 ^ m + 2 ≤ 2 ^ m + 2 * 2 ^ m := by omega
        _ ≤ 4 * 2 ^ m := by omega
        _ = 2 ^ (m + 2) := by ring
    have herr : ((2 : ℝ≥0) ^ (m + 2))⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ m + 2)
    exact CircuitIndistinguishableAt.of_prg_secure (G k)
      (PRG.Generator.Secure.mono herr
        (hsec.of_admissible fun A ⟨f, hf, hA⟩ => ⟨f, hf.trans hsz, hA⟩))

/-- `Cslib.Crypto.PRG.IsSubexponentiallySecure G d` implies
`SubExpCircuitIndistinguishable` of the generator's word ensemble from
`BitString.uniformList (2 * k)`. -/
theorem SubExpCircuitIndistinguishable.of_isSubexponentiallySecure
    {d : ℕ} {G : ∀ k, PRG.Generator (BitString k) (BitString (2 * k))}
    (h : PRG.IsSubexponentiallySecure G d) :
    SubExpCircuitIndistinguishable (fun k => 2 * k)
      (fun k => (G k).outputDist.map List.ofFn)
      (fun k => BitString.uniformList (2 * k)) :=
  (SubExpCircuitIndistinguishableWithExp.of_isSubexponentiallySecure h).subExp

end Cslib.Crypto
