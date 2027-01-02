/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.Tree
import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.Hybrid

/-!
# Indistinguishability obfuscation from sublinear-encryption-time `CompactPKFE` and an `NC⁰` PRG

Assembles the Ananth-Jain (CRYPTO 2015) / Bitansky-Vaikuntanathan (FOCS 2015 / JACM 2018) /
Jain-Lin-Sahai (STOC 2021, Theorem 5.4) tree-obfuscation security reduction turning any uniform
strict-PPT, perfectly correct, sublinear-encryption-time, sub-exponentially IND-secure 1-key
weakly-selective `CompactPKFE` together with an explicit sub-exponentially secure `NC⁰` PRG family
(`PRG.SubExpNC0PRG`) into a sub-exponential indistinguishability obfuscator
(`IndistinguishabilityObfuscator.IsSubExpIO`).

**Hypothesis-budget note:** JLS21 (`arXiv:2008.09317v1`, Theorem 5.4, pp. 21-22), AJ15, and BV15
state the FE-to-`iO` transformation from sublinear-encryption-time 1-key weakly-selective
sub-exponentially secure `CompactPKFE` alone (constructing the PRG internally from the FE scheme).
The theorems below take an explicit `PRG.SubExpNC0PRG G` alongside `CompactPKFE`, which is a
strictly stronger hypothesis than the PKFE-only form of JLS21 Theorem 5.4 (leaving the PKFE-only
variant open), while matching the combined hypothesis budget consumed by JLS21 Theorem 5.5.
Nonuniform `P/poly` (`IsNonuniformIO`) and uniform strict-PPT (`IsUniformIO`) security follow
directly via `IndistinguishabilityObfuscator.IsSubExpIO.toNonuniformIO` and `.toUniformIO`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.feToIOKappaExp`: canonical complexity-leveraging exponent
  `max d_FE d_PRG + 1` strictly exceeding both the `CompactPKFE.IsSubExpIND` and
  `PRG.SubExpNC0PRG` reciprocal exponents.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.feToIO_isSubExpIO_of_exp`: `feToIO E hEnc G κExp` satisfies
  `IndistinguishabilityObfuscator.IsSubExpIO` for any leveraging exponent `κExp` strictly above
  both the `CompactPKFE` and `NC⁰` PRG reciprocal exponents.
* `Cslib.Crypto.Obfuscation.FEToIO.feToIO_isSubExpIO`: `feToIO E hEnc G (feToIOKappaExp hIND hG)`
  satisfies `IndistinguishabilityObfuscator.IsSubExpIO`.
* `Cslib.Crypto.Obfuscation.FEToIO.exists_subExpIO_of_sublinearTimePKFE_nc0PRG`: standalone
  existential headline producing a sub-exponential indistinguishability obfuscator from a
  sublinear-encryption-time `CompactPKFE` together with a `PRG.SubExpNC0PRG`.

## References

* P. Ananth, A. Jain, *Indistinguishability Obfuscation from Compact Functional Encryption*,
  CRYPTO 2015.
* N. Bitansky, V. Vaikuntanathan, *Indistinguishability Obfuscation from Functional Encryption*,
  FOCS 2015 / JACM 2018.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorem 5.4, pp. 21-22.
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Crypto Cslib.Crypto.Obfuscation Cslib.Crypto.Obfuscation.FE

/-- Canonical complexity-leveraging exponent `max d_FE d_PRG + 1` strictly exceeding both the
`CompactPKFE.IsSubExpIND` and `PRG.SubExpNC0PRG` reciprocal exponents. -/
noncomputable def feToIOKappaExp {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) : ℕ :=
  max hIND.choose hG.choose + 1

/-- Explicit-exponent **AJ15/BV15 / JLS21 Theorem 5.4 (with explicit `NC⁰` PRG)**: for any
leveraging exponent `κExp` strictly exceeding both the `CompactPKFE` reciprocal exponent `dFE` and
the `NC⁰` PRG reciprocal exponent `dPRG`, `feToIO E hEnc G κExp` is a sub-exponential
indistinguishability obfuscator. Compared with the PKFE-only form of JLS21 Theorem 5.4
(`arXiv:2008.09317v1`, pp. 21-22) / AJ15 / BV15 (left open), this statement assumes an explicit
sub-exponentially secure `NC⁰` PRG family alongside `CompactPKFE`, matching JLS21 Theorem 5.5. -/
theorem feToIO_isSubExpIO_of_exp {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    {dFE dPRG κExp : ℕ} (hκFE : dFE < κExp) (hκPRG : dPRG < κExp)
    (hFE : ∀ (sizeBound : ℕ → ℕ) (ch : ℕ → FEChallenge),
      PolynomiallyBounded (fun k => sizeBound k + (encMultiBoolCircuit (ch k).circuit).length) →
      (∀ k, (ch k).Admissible (sizeBound k)) →
      ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ SubExpCircuitIndistinguishableWithExp dFE width
        (fun k => E.viewDist k (sizeBound k) (ch k).circuit (ch k).msg₀)
        (fun k => E.viewDist k (sizeBound k) (ch k).circuit (ch k).msg₁))
    (hG : PRG.IsSubexponentiallySecure G.doublingGen dPRG) :
    (feToIO E hEnc G κExp).IsSubExpIO :=
  ⟨feToIO_isPPT hEnc hPPT G κExp, feToIO_correct hEnc hCorr G κExp, 1, Nat.one_pos,
    fun _ _ hC₀ hShape hEq =>
      feToIOObf_subExp_of_exp hPPT hEnc G hκFE hκPRG hFE hG hC₀ hShape hEq⟩

/-- **AJ15/BV15 / JLS21 Theorem 5.4 (concrete obfuscator, with explicit `NC⁰` PRG)**:
`feToIO E hEnc G (feToIOKappaExp hIND hG)` is a sub-exponential indistinguishability obfuscator
from any uniform strict-PPT, perfectly correct, sublinear-encryption-time, sub-exponentially
IND-secure 1-key `CompactPKFE` together with an explicit `PRG.SubExpNC0PRG G`. Requiring an
explicit `PRG.SubExpNC0PRG` strengthens the PKFE-only hypothesis of JLS21 Theorem 5.4
(`arXiv:2008.09317v1`, pp. 21-22) / AJ15 / BV15 (left open) and matches the hypothesis budget of
JLS21 Theorem 5.5. -/
theorem feToIO_isSubExpIO {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsSubExpIO := by
  have hGdbl : PRG.IsSubexponentiallySecure G.doublingGen hG.choose := by
    filter_upwards [hG.choose_spec.2, G.eventually_two_mul_le_outLen] with n hn hle m hm
    exact G.secure_doublingGen_of_le hle (hn m hm)
  exact feToIO_isSubExpIO_of_exp hPPT hEnc hCorr
    (Nat.lt_succ_of_le (le_max_left _ _)) (Nat.lt_succ_of_le (le_max_right _ _))
    hIND.choose_spec.2 hGdbl

/-- **Headline existential AJ15/BV15 / JLS21 Theorem 5.4 (with explicit `NC⁰` PRG)**: any uniform
strict-PPT, perfectly correct, sublinear-encryption-time, sub-exponentially IND-secure 1-key
`CompactPKFE` together with an explicit `PRG.SubExpNC0PRG G` implies the existence of a
sub-exponential indistinguishability obfuscator. This strengthens the PKFE-only hypothesis of JLS21
Theorem 5.4 (`arXiv:2008.09317v1`, pp. 21-22) / AJ15 / BV15 (left open), while matching the
combined hypothesis budget of JLS21 Theorem 5.5. -/
theorem exists_subExpIO_of_sublinearTimePKFE_nc0PRG {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    ∃ O : IndistinguishabilityObfuscator, O.IsSubExpIO :=
  ⟨feToIO E hEnc G (feToIOKappaExp hIND hG), feToIO_isSubExpIO hPPT hEnc hCorr hIND hG⟩

-- Usability check: downstream callers compose the concrete and existential headlines directly
-- with `IsSubExpIO.toNonuniformIO` and `IsSubExpIO.toUniformIO`.
private example {E : CompactPKFE} {G : PRG.NC0PRGFamily}
    (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime) (hCorr : E.Correct)
    (hIND : E.IsSubExpIND) (hG : PRG.SubExpNC0PRG G) :
    (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsNonuniformIO ∧
      (feToIO E hEnc G (feToIOKappaExp hIND hG)).IsUniformIO ∧
      (∃ O : IndistinguishabilityObfuscator, O.IsSubExpIO) :=
  ⟨(feToIO_isSubExpIO hPPT hEnc hCorr hIND hG).toNonuniformIO,
   (feToIO_isSubExpIO hPPT hEnc hCorr hIND hG).toUniformIO,
   exists_subExpIO_of_sublinearTimePKFE_nc0PRG hPPT hEnc hCorr hIND hG⟩

end Cslib.Crypto.Obfuscation.FEToIO
