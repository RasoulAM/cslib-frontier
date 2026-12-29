/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionRead
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusCartierEntry
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalPrologueReads
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionFits

/-!
# The Cartier entry in the static region of the diagonal verifier

At the end of a column, the diagonal verifier runs a program that satisfies
`FixedCartierEntry`. The program reads its input from the static region that
`packStaticRegion` lays out: the bit pins that copy the boxed indices and exponents into tier 3,
the guess pins of the entry template and the three scratch sizes of the evaluator.

`StaticRegionInput.installEntry` writes these five fields. The guess pins are
`TorusEntryAddresses.entryPins` at one representative index `seed` and the zero exponent. By
`TorusEntryAddresses.nativePins_eq` they are the same at every pair of indices and every
exponent, so one static region serves every query. The scratch sizes are `sd n`, `U n` and
`se (U n)` at the number `n` of guess pins.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.installEntry`: the
  static input with the pins and scratch sizes of the Cartier entry installed.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.exec_installEntry`: on
  memory that holds the installed static region, a program with `FixedCartierEntry` runs at every
  pair of indices and exponents boxed at `entrySrc`, under the premises of `FixedCartierEntry`
  that the install does not discharge, and register `out` holds `1` with probability
  `Nat.card (BinaryPolynomialEntryChoices …) / 2 ^ R`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.installEntry_pins_fit`:
  both table words of every installed pin fit `w` bits once the end of the bit frame does.
-/

public section

universe u₁ u₂

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent
open Cslib.WordRAM Cslib.Probability RegisterTrace.BinaryChoice CartierRow Turing.MultiTapeTM

namespace StaticRegionInput

variable {ι : Type u₁} {k : Type u₂} [Fintype ι] [DecidableEq ι] [Field k] [Finite k]
  {p a b c H : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- **Install the Cartier entry.** Set `pinsBit` to the bit pins that read the indices and exponents
boxed at `entrySrc` through `param` and `axes`, `pinsGuess` to the guess pins
`TorusEntryAddresses.entryPins` of the packed addresses at destination `tier3Base`, and `sdN`, `uN`
and `seU` to `sd n`, `U n` and `se (U n)`, where `n` is the number of guess pins. The pins are taken
at the representative pair `seed`, `seed` and the zero exponent; by
`TorusEntryAddresses.nativePins_eq` they do not depend on that choice. The enumeration `param` has
`inp.h` coordinates, the number that sizes the index rows and the exponent box at `entrySrc`. Every
other field is copied from `inp`. -/
@[expose] noncomputable def installEntry (inp : StaticRegionInput) (param : ι ≃ Fin inp.h)
    (axes : Option ι ≃ Fin c) (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (seed : Index ι (Fin a) H) (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
    (sd se U : ℕ → ℕ) : StaticRegionInput :=
  let pins := (TorusEntryAddresses.packed c I M (Nat.clog 2 a) inp.tier3Base).entryPins axes B u S
    H W V circuit seed seed fun _ => 0
  { inp with
    sdN := sd pins.length
    uN := U pins.length
    seU := se (U pins.length)
    pinsBit := TorusEntryInput.pins I M (Nat.clog 2 a)
      (TorusEntryInput.addresses param axes inp.entrySrc)
    pinsGuess := pins }

/-- **The Cartier entry on the installed static region.** Let `code` satisfy
`FixedCartierEntry`, and install its entry in `inp` at any representative `seed`; the installed
guess pins serve every pair `i`, `j`. Assume that the configuration register holds
the address of the Cartier header, that memory holds the installed static region, which ends by
`tier3Base`, that the indices `i` and `j` and the exponents `m` are boxed at `entrySrc`, that
`2 * H < 2 ^ I`, that the exponents are below `2 ^ M`, that `circuit` decides the entry threshold
of `g` on `i` and `j`, that the source words of the bit pins fit `w` bits and that the end of the
work area fits `w` bits. Then every run ends within `cartierEntryClock T len n` steps with at most
`R` coin flips, changes no word below `tier3Base` or from the end of the work area on, has exact
binary depth `R`, and register `out` holds `1` with probability
`Nat.card (BinaryPolynomialEntryChoices …) / 2 ^ R`. -/
theorem exec_installEntry {r : ℕ} {code : Code .exact r} {cfgReg out : Fin r}
    {T sd se U : ℕ → ℕ} (entry : FixedCartierEntry.{u₁, u₂} code cfgReg out T sd se U)
    (inp : StaticRegionInput) (param : ι ≃ Fin inp.h) (axes : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (seed i j : Index ι (Fin a) H) (m : ι → ℕ)
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ) {w : ℕ} {x : Data r} :
    let data := inp.installEntry param axes B u S W I M V seed circuit sd se U
    let μ := fun l : Option ι => l.elim 0 m
    let len := TorusEntryInput.span c I M (Nat.clog 2 a)
    let n := data.pinsGuess.length
    let R := c * (b * Nat.clog 2 p) + Nat.clog 2 p
    let res := entryReservation n (sd n) (U n) (se (U n))
    x.regs cfgReg = (packStaticRegion data).tcfg.cartierCfgPtr →
    StaticRegionRead data x.mem →
    inp.topPtr + (packStaticRegion data).rawWords.length ≤ inp.tier3Base →
    TorusEntryInput.Boxed inp.entrySrc param i j m x.mem →
    2 * H < 2 ^ I → (∀ t, m t < 2 ^ M) →
    (∀ z guess, (rawTorusEntryOfIndices axes B u S H W V i j μ z circuit guess).accepts =
      decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) →
    (∀ addr bit, BitFrame.Source.bit addr bit ∈ data.pinsBit → Fits w (x.mem addr)) →
    Fits w (inp.tier3Base + len + res) →
    ∃ law : PMF Bool,
      ExecRandLaw w code x
        (fun y => ∀ z, z < inp.tier3Base ∨ inp.tier3Base + len + res ≤ z → y.mem z = x.mem z)
        (cartierEntryClock T len n) R (fun y => decide (y.regs out = 1)) law ∧
      AtDepth R (codeComp w code x) ∧
      law true = (Nat.card (BinaryPolynomialEntryChoices B u S H V g
        (fun l => (μ l : ℤ)) i j) : ENNReal) / 2 ^ R := by
  dsimp only [installEntry]
  intro hcfg rd hend box hI hM correct read space
  have hsrc := inp.entrySrc_below_cABase
  have hca := inp.cABase_le_tier3Base
  have image := rd.cartierImage hend
  dsimp only at image
  rw [← hcfg] at image
  have hpins := TorusEntryAddresses.nativePins_eq
    (TorusEntryAddresses.packed c I M (Nat.clog 2 a) inp.tier3Base) axes B u S H W V circuit
    i j seed seed (fun l => l.elim 0 m) fun _ => 0
  have run := entry param axes inp.entrySrc B u S W I M V g i j m circuit w (x.regs cfgReg)
    inp.tier3Base x
  dsimp only at hpins run
  rw [hpins] at run
  exact run rfl image box hI (fun | none => Nat.two_pow_pos M | some t => hM t) correct
    (TorusEntryInput.addresses_below param axes inp.entrySrc inp.tier3Base
      (hsrc.1.trans hca) (hsrc.2.1.trans hca) (hsrc.2.2.trans hca)) read space

/-- **Word sizes of the installed pins.** Assume that `tier3Base + TorusEntryInput.span c I M A`,
the end of the bit frame of the installed entry with `A = Nat.clog 2 a`, fits `w` bits. Then both
table words of every installed bit pin and of every installed guess pin fit `w` bits. -/
theorem installEntry_pins_fit (inp : StaticRegionInput) (param : ι ≃ Fin inp.h)
    (axes : Option ι ≃ Fin c) (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (seed : Index ι (Fin a) H) (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
    (sd se U : ℕ → ℕ) {w : ℕ}
    (hEnd : Fits w (inp.tier3Base + TorusEntryInput.span c I M (Nat.clog 2 a))) :
    let data := inp.installEntry param axes B u S W I M V seed circuit sd se U
    (∀ q ∈ data.pinsBit,
      Fits w (BitFrame.Loop.entryTag q) ∧ Fits w (BitFrame.Loop.entryArg q)) ∧
    ∀ q ∈ data.pinsGuess,
      Fits w (GuessFrame.Loop.pinTag q) ∧ Fits w (GuessFrame.Loop.pinArg q) := by
  intro data
  have hsrc := inp.entrySrc_below_cABase
  have hca := inp.cABase_le_tier3Base
  have hc : 0 < c := (axes none).pos
  have hspan : max (Nat.clog 2 a) (max I M) ≤ TorusEntryInput.span c I M (Nat.clog 2 a) := by
    have : 2 * I + M ≤ c * (2 * I + M) := Nat.le_mul_of_pos_left _ hc
    simp only [TorusEntryInput.span]
    exact max_le (by omega) (max_le (by omega) (by omega))
  have hlt : inp.tier3Base + TorusEntryInput.span c I M (Nat.clog 2 a) ≤ 2 ^ w := Nat.le_of_lt hEnd
  have hadv : 2 ≤ inp.tier3Base := by
    have := inp.adviceLen_le_cABase
    simp only [DiagonalLayout.adviceLen, DiagonalLayout.storeLen] at this
    omega
  have hw : 2 ≤ w := Fits.lt_of_pow_le (k := 1) hEnd (by rw [pow_one]; omega)
  dsimp only [data, installEntry]
  refine ⟨TorusEntryInput.pins_fit param axes inp.entrySrc (by fits) (by fits) (by fits)
      (hspan.trans ((Nat.le_add_left _ _).trans hlt)), ?_⟩
  exact TorusEntryAddresses.nativePins_fit inp.tier3Base _ _ hw hlt

end StaticRegionInput

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
