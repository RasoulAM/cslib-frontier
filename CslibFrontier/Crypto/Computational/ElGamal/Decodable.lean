/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp

/-!
# Decodable group-element ElGamal `INDCPAOn` without `valid` stand-ins

In `CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`, `DDH.indcpaOn_elGamalEncryptProb`
parameterizes the adversary's challenge check by a predicate
`valid : ℕ → List Bool → Msg → Msg → Bool` paired with `AdmitsGroupElements`, because a general
`PrimeOrderGroupFamily` has no efficient group-element membership test or decoder. Over a
`DecodablePrimeOrderGroupFamily`, for a polynomial-time group description family `d : ℕ → F.Desc`,
`elGamalGroupValid F d` supplies the native `Encryption.INDCPAOn` admissibility predicate using
`F.isElem (d n, ·)`, yielding `DDH.indcpaOn_elGamalGroupEncryptProb` without external validity
premises.

The more general parameterized theorem `DDH.indcpaOn_elGamalEncryptProb` remains for arbitrary
typed-message encoders (`encodeBit`), additional client-side challenge constraints, and generic
`PrimeOrderGroupFamily` statements where `F.encDesc` need not have a decoder.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.elGamalGroupValid`: native challenge-pair
  admissibility predicate `F.isElem (d n, m₀) && F.isElem (d n, m₁)`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.indcpaOn_elGamalGroupEncryptProb`: native
  `Encryption.INDCPAOn` security of `(F.elGamalKeyGenProb d, F.elGamalEncryptProb F.isElem
  (fun _ m => m) d)` under DDH for `d : ℕ → F.Desc`.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM Encryption

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-- Challenge-pair admissibility predicate for native `Encryption.INDCPAOn` of multiplicative
ElGamal over a parameterized group description family `d : ℕ → F.Desc`, testing whether both
candidate words represent group elements in `F.Carrier (d n)`. -/
abbrev elGamalGroupValid (d : ℕ → F.Desc) (n : ℕ) (_pk m₀ m₁ : List Bool) : Bool :=
  F.isElem (d n, m₀) && F.isElem (d n, m₁)

/-- `elGamalGroupValid d` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_elGamalGroupValid {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => F.elGamalGroupValid d n pk m₀ m₁)
      (encChallengePairInput encBits) encBool := by
  have _ := F.computableInPolyTime_isElem
  fun_prop [elGamalGroupValid]

/-- On the point-mass setup `fun n => PMF.pure (d n)`, `elGamalGroupValid d` admits only group
elements under the identity word message encoding. -/
theorem admitsGroupElementsOn_elGamalGroupValid (d : ℕ → F.Desc) :
    F.toPrimeOrderGroupFamily.AdmitsGroupElementsOn (fun n => PMF.pure (d n))
      (fun _ m => m) (F.elGamalGroupValid d) := by
  intro n d' hd' _ m₀ m₁ hv
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hd'
  subst hd'
  simp only [elGamalGroupValid, Bool.and_eq_true] at hv
  obtain ⟨x₀, _, hx₀⟩ := F.exists_decode_eq_some_of_isElem hv.1
  obtain ⟨x₁, _, hx₁⟩ := F.exists_decode_eq_some_of_isElem hv.2
  exact ⟨⟨x₀, hx₀.symm⟩, ⟨x₁, hx₁.symm⟩⟩

/-- **Group-element multiplicative ElGamal satisfies `Encryption.INDCPAOn` under DDH** for any
`DecodablePrimeOrderGroupFamily` and polynomial-time group description family `d : ℕ → F.Desc`,
with admissibility defined directly by `F.elGamalGroupValid d` (no external `valid`, `hvalid`, or
`AdmitsGroupElements` arguments). -/
theorem DDH.indcpaOn_elGamalGroupEncryptProb {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    INDCPAOn (F.elGamalGroupValid d) encBits (F.elGamalKeyGenProb d)
      (F.elGamalEncryptProb F.isElem (fun _ m => m) d) :=
  hDDH.indcpaOn_elGamalEncryptProb_on F.isElem_eq_true_iff
    (F.computableInPolyTime_elGamalGroupValid hd)
    (F.admitsGroupElementsOn_elGamalGroupValid d)
    (.snd F.encDesc encBits)

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
