/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CondorcetElection
import CslibFrontier.Foundations.BooleanAnalysis.HammingBallLTF
import CslibFrontier.Foundations.BooleanAnalysis.Majority

/-!
# May's Theorem, Hamming ball LTFs, unate total influence, and multi-candidate Arrow
-/

register_result "odonnell-mays-theorem" where
  title := "May's Theorem (symmetric monotone functions as equal-weight LTFs and odd majority)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.3",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 61" }
  ]
  theorems := [
    Cslib.BitString.isSymmetric_and_monotone_iff_exists_threshold,
    Cslib.BitString.isSymmetric_and_monotone_iff_exists_equalWeightLTF,
    Cslib.BitString.isPTF_one_of_isSymmetric_and_monotone,
    Cslib.BitString.odd_and_eq_majority_of_isSymmetric_monotone_odd
  ]
  scope := "Characterizes symmetric monotone Boolean functions on Fin n as threshold functions \
    and equivalently as equal-weight linear threshold functions (a_1 = ... = a_n = 1, using the \
    tie-free strict convention 0 < signVal (f x) * (a_0 + ∑ signVal (x i)), equivalent to \
    sgn(0) = 1 by perturbing a_0, hence IsPTF 1), and proves that any symmetric, monotone, odd \
    Boolean function has odd n and equals majority n."

register_result "odonnell-hamming-ball-ltf" where
  title := "Hamming balls are exactly equal-magnitude linear threshold functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.4",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 61" }
  ]
  theorems := [
    Cslib.BitString.exists_hammingBall_true_iff_exists_hammingBall_false,
    Cslib.BitString.exists_hammingBall_iff_exists_equalAbsLTF,
    Cslib.BitString.exists_hammingBall_true_iff_exists_equalAbsLTF,
    Cslib.BitString.isPTF_one_of_exists_hammingBall
  ]
  scope := "Over any finite coordinate type ι, proves that f : (ι → Bool) → Bool indicates a \
    Hamming ball {x : Δ(x, z) < r} (under either false/+1 or true indicator convention) iff f is \
    an equal-magnitude linear threshold function 0 < signVal (f x) * (a_0 + ∑ a_i signVal (x i)) \
    with |a_i| = |a_j| for all i, j (tie-free strict convention, equivalent to sgn(0) = 1 by \
    perturbing a_0)."

register_result "odonnell-unate-majority-influence" where
  title := "Unate Boolean functions have total influence at most that of majority"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.5(b)",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 61" }
  ]
  theorems := [
    Cslib.BitString.IsUnate.totalInfluence_le_expect_abs_sum,
    Cslib.BitString.IsUnate.totalInfluence_le_majority
  ]
  scope := "Extends the exact total-influence inequality I[f] ≤ 𝔼 |x_1 + ... + x_n| = I[Maj_n] \
    of Theorem 2.33 from monotone Boolean functions to all unate Boolean functions (with \
    Cslib.majority n breaking even-n ties toward true/-1). Covers the inequality of Exercise \
    2.5(b) without the O(n^(-1/2)) error rate of Theorem 2.33's second statement (the leading \
    asymptotic √(2/π) √n is in MajorityInfluence.lean; the O(n^(-1/2)) rate remains open under \
    https://github.com/cslib-community/cslib-frontier/issues/2131)."

register_result "odonnell-arrow-many-candidates" where
  title := "Arrow's Theorem for Condorcet elections with at least three candidates"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.51(b)",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 65" }
  ]
  theorems := [
    Cslib.BitString.exists_forall_eq_of_forall_exists_isCondorcetWinnerM,
    Cslib.BitString.exists_eq_of_forall_exists_isCondorcetWinnerM
  ]
  scope := "Extends CondorcetElection.lean's 3-candidate Condorcet Arrow theorem to any m ≥ 3 \
    candidates over a finite electorate [Finite ι] (for unanimous, antisymmetric pairwise rules \
    F a b, and for a single unanimous rule oriented by a < b): if every profile has a Condorcet \
    winner, a single voter is a dictator across all pairwise elections."
