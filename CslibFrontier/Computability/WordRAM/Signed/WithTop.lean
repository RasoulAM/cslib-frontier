/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import Mathlib.Order.WithBot

/-!
# Signed integers and infinity in one word

No integer has the sign-and-magnitude code `1` (`Signed.encode_ne_one`), so this word can stand for
`⊤`. Programs for shortest paths store distances in `WithTop ℤ` in this way.

## Main definitions

* `Cslib.WordRAM.Signed.encodeDist`, `Cslib.WordRAM.Signed.decodeDist`: the encoding of `WithTop ℤ`
  in one word, and its inverse.

## Main results

* `Cslib.WordRAM.Signed.decodeDist_encodeDist`: decoding returns the encoded distance.
-/

@[expose] public section

namespace Cslib.WordRAM.Signed

/-- No integer has sign-and-magnitude code `1`: nonnegative integers have even codes and negative
integers have codes at least `3`. -/
theorem encode_ne_one (z : ℤ) : encode z ≠ 1 := by
  unfold encode
  split_ifs <;> omega

/-- Single-word encoding of `WithTop ℤ`: `1` for `⊤` and `encode z` for `(z : ℤ)`. -/
def encodeDist : WithTop ℤ → ℕ
  | ⊤ => 1
  | (z : ℤ) => encode z

/-- Decode a word produced by `encodeDist` back to `WithTop ℤ`. -/
def decodeDist (x : ℕ) : WithTop ℤ :=
  if x = 1 then ⊤ else (decode x : WithTop ℤ)

@[simp]
theorem encodeDist_top : encodeDist ⊤ = 1 := rfl

@[simp]
theorem encodeDist_coe (z : ℤ) : encodeDist (z : WithTop ℤ) = encode z := rfl

@[simp]
theorem encodeDist_eq_one_iff (d : WithTop ℤ) : encodeDist d = 1 ↔ d = ⊤ := by
  cases d <;> simp [encode_ne_one]

@[simp]
theorem decodeDist_encodeDist (d : WithTop ℤ) : decodeDist (encodeDist d) = d := by
  cases d <;> simp [decodeDist, encode_ne_one]

theorem encodeDist_injective : Function.Injective encodeDist :=
  Function.LeftInverse.injective decodeDist_encodeDist

/-- Half the code of a finite nonnegative number is the number. -/
theorem encodeDist_div_two {v : WithTop ℤ} (h : 0 ≤ v) (hv : v ≠ ⊤) :
    encodeDist v / 2 = (v.untopD 0).toNat := by
  cases v with
  | top => exact absurd rfl hv
  | coe z =>
    have := WithTop.coe_nonneg.mp h
    exact (encode_div_two z).trans (by simp; omega)

end Cslib.WordRAM.Signed
