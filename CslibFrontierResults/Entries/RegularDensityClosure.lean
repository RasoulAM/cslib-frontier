/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.DensityClosure

/-! # Collected results: densities of regular languages under operations -/

register_result "regular-density-operations" where
  title := "Prefixes, infixes, suffixes, unions, intersections, concatenations, morphic images \
    and fractional parts of regular languages of polynomial density"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.8",
      locator := "Vol. 1, Ch. 2, §3.5, p. 81" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.density_prefixes_of_isRegular,
    Cslib.ForMathlib.Language.density_infixes_of_isRegular,
    Cslib.ForMathlib.Language.density_suffixes_of_isRegular,
    Cslib.ForMathlib.Language.density_add,
    Cslib.ForMathlib.Language.density_inf_le,
    Cslib.ForMathlib.Language.density_mul_le_pow,
    Cslib.ForMathlib.Language.IsRegular.exists_density_image_le,
    Cslib.ForMathlib.Language.density_fractionalPart_le
  ]
  corollaries := [
    Cslib.ForMathlib.Language.exists_isRegular_density_eq_one_add_one_le_density_mul,
    Cslib.ForMathlib.Language.density_mono,
    Cslib.ForMathlib.Language.density_mul_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-main-22826 at main \
    commit b517c3bbcc against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 80–81 from rendered page images: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/22826#issuecomment-8114811468). An \
    earlier check by claude-source-22826 at PR commit d0e491fd05 also passed \
    (https://github.com/cslib-community/cslib-frontier/pull/22826#issuecomment-8089856618)."
  scope := "Theorem 3.8: for regular L₁, L₂ over a finite alphabet with densities Θ(n^k) and \
    Θ(n^l), the prefixes, infixes and suffixes of L₁ have density Θ(n^k), L₁ ∪ L₂ has \
    Θ(n^max(k,l)), L₁ ∩ L₂ has O(n^min(k,l)), L₁L₂ has O(n^(k+l)) as printed, h(L₁) has O(n^k) \
    for a morphism h, and (1/m)(L₁) has Θ(n^k). Each Θ is split into its halves. (a)–(c): if \
    ρ_{L₁}(n) ≤ C·(n+1)^k for all n, the prefixes (infixes, suffixes) have density at most \
    C'·(n+1)^k, and at least ρ_{L₁}(n) at every n. (d): ρ_{L₁∪L₂}(n) ≤ ρ_{L₁}(n) + ρ_{L₂}(n) and \
    max(ρ_{L₁}(n), ρ_{L₂}(n)) ≤ ρ_{L₁∪L₂}(n). (e): ρ_{L₁∩L₂}(n) ≤ min(ρ_{L₁}(n), ρ_{L₂}(n)). (f) \
    is corrected: bounds C·(n+1)^k and D·(n+1)^l give C·D·(n+1)^(k+l+1), and the printed \
    O(n^(k+l)) is false since the regular languages a* and b* have density 1 while a*b* has n+1 \
    words of length n (exists_isRegular_density_eq_one_add_one_le_density_mul). (d)–(f) hold for \
    arbitrary languages over a finite alphabet. (g): the morphism is a Language.Hom α β and the \
    image is Language.image. (h): the upper bound: if ρ_L(n) ≤ C·(n+1)^k then the fractional \
    part (1/m)(L) = {x₁ | x₁⋯x_m ∈ L, |x₁| = ⋯ = |x_m|} (fractionalPart 1 m L) has density at \
    most C·m^k·(n+1)^k for m ≥ 1, for any L over a finite alphabet; the lower bound is the entry \
    regular-density-fractional-part-lower-bound. Proofs: (a) follows the chapter's sketch via \
    Theorem 3.6 (the prefixes of x y₁* z₁ ⋯ y_m* z_m lie in finitely many such languages with at \
    most m stars); (c) is the symmetric argument, (b) composes them, and (g) maps each such \
    language to one with the same number of stars."

register_result "regular-density-fractional-part-lower-bound" where
  title := "The lower bound for fractional parts of regular languages of polynomial density: \
    false as printed under the infinitely-often reading, true for constant density under the \
    strict reading"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.8 (h)",
      locator := "Vol. 1, Ch. 2, §3.5, p. 81" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.exists_isRegular_density_odd_eq_one_fractionalPart_eq_zero,
    Cslib.ForMathlib.Language.one_le_density_fractionalPart
  ]
  corollaries := [
    Cslib.ForMathlib.Language.density_mul_le_density_fractionalPart_mul
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-23414 at commit \
    7ef8fd7117 against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), \
    printed pp. 80–82 from rendered page images (text layer pp. 78–83), failed only on wording \
    (https://github.com/cslib-community/cslib-frontier/pull/23414#issuecomment-8127674039); after \
    the fix, the re-check by claude-source-23414-r2 at commit f926e34fb8 (the merged head of \
    #23414): PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23414#issuecomment-8127718813)."
  scope := "Theorem 3.8 (h), lower half: for regular L₁ with ρ_{L₁}(n) = Θ(n^k), the language \
    (1/m)(L₁) = {x₁ | x₁⋯x_m ∈ L₁, |x₁| = ⋯ = |x_m|} (fractionalPart 1 m L₁) has density Ω(n^k). \
    The chapter does not define Θ for densities. Source corrected for the reading in which the \
    lower bound of Θ holds infinitely often, the reading Theorem 3.10 requires, and the only one \
    under which the closing sentence of p. 82 holds (for each regular R, either ρ_R(n) = Θ(f(n)) \
    for a polynomial f or ρ_R(n) is of the order 2^Θ(n); under the strict reading this already \
    fails for (aa)*, whose density is 0 at every odd n): L = a(aa)* over a one-letter alphabet \
    is regular with ρ_L(n) ≤ 1 for all n and ρ_L(n) = 1 at every odd n, but (1/2)(L) is empty, \
    since its words come from words of L of even length \
    (exists_isRegular_density_odd_eq_one_fractionalPart_eq_zero). Under the strict reading \
    (c·n^k ≤ ρ_{L₁}(n) at every large n) the example does not apply. For k = 0 the bound is \
    proved: if L has a word of every length n ≥ N then so has (1/m)(L) for m ≥ 1 \
    (one_le_density_fractionalPart), from ρ_L(m·n) ≤ ρ_{(1/m)(L)}(n)·ρ_{suffixes L}((m-1)·n) \
    (density_mul_le_density_fractionalPart_mul). For k ≥ 1 under the strict reading the lower \
    bound is not formalized and stays open here: the expected argument takes a member x y₁* z₁ ⋯ \
    of a Theorem 3.6 decomposition with k+1 stars that has words at length m·n, and counts the \
    length-n prefixes whose cut falls in its last star block. Counting these as Θ(n^k) distinct \
    words needs a decomposition whose members read their words unambiguously, which the public \
    form of Theorem 3.6 does not provide. Proofs: original; the chapter proves only part (a)."
