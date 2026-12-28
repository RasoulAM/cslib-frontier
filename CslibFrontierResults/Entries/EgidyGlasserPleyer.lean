/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.QPrimeWithoutQ

/-! # Egidy, Glaßer and Pleyer: a relativization barrier for Q versus Q′ -/

register_result "egp-q-prime-without-q-oracle" where
  title := "There is an oracle relative to which Q′ holds but Q fails"
  topic := "structural complexity"
  sources := [
    { paper := EgidyGlasserPleyer2026, theorem := "Theorem 58",
      locator := "arXiv:2612.11447v1, §3, pp. 15–24" }
  ]
  theorems := [
    Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_propositionQ'_not_propositionQ,
    Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_propositionQ'_prefixSearchProblem
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet independent agent source check by pr-rev-s1 at 0b67c1fb28, which \
    read arXiv:2612.11447v1 (SHA-256 fa12dfbb) §3, pp. 15–17 (Theorem 58, the constructions of \
    S^O and S′^O, Claim 63, Lemma 64, Definition 65), opened PropositionQ, PropositionQ', \
    TFNPWithOracle, FPSearchWithOracle, prefixSearchProblem, limitOracle and Lemma64, and found \
    the statements faithful with the deviations disclosed in the scope: \
    https://github.com/cslib-community/cslib-frontier/pull/13286#issuecomment-7594537969. \
    Re-confirmed for the merged head db756aa6d9 (identical entry and statements) in \
    https://github.com/cslib-community/cslib-frontier/pull/13286#pullrequestreview-6289834942."
  scope := "Theorem 58: an oracle O with Q′ relative to O and Q failing relative to O (first \
    theorem); the second gives the witness, the search problem S′^O in TFNP relative to O (its \
    solutions have length min(n, ⌈log₂ n⌉²) for every oracle) but not solvable in polynomial \
    time relative to O. Q and Q′ are the library's PropositionQ and \
    PropositionQ' (FFNR). The source's enumerations of polynomial-time oracle transducers and \
    nondeterministic machines are clocked oracle machines, with nondeterministic machines as \
    verifiers whose accepting paths are certificates. Lemma 57 (Glock–Sudakov, ratio 6) is \
    replaced by Alon's Local-Lemma bound for overlapping parts (ratio 22), which changes only the \
    constants of Definition 65. Gaps in the preliminary report are fixed in the proof (Claims 34, \
    39, 74, rule A1b, and the set Q̂ of the proof of Claim 71); see the module docstrings."

register_result "egp-prefix-separation-oracle" where
  title := "Constant solution prefixes are easy and polylogarithmic prefixes are hard on one oracle"
  topic := "structural complexity"
  sources := [
    { paper := EgidyGlasserPleyer2026, theorem := "Corollary 83",
      locator := "arXiv:2612.11447v1, §3, p. 24" }
  ]
  theorems := [Cslib.Complexity.EgidyGlasserPleyer.exists_oracle_prefix_separation]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    EgidyGlasserPleyer2026 (arXiv:2612.11447v1, Section 3, p. 24, Corollary 83; Definition 19; \
    SHA-256 fa12dfbb7f4b587a): verified all six clauses of exists_oracle_prefix_separation, the \
    prefix length l(n) = min(n, ceil(log2 n)^2), and the relativized Proposition Q / Q' and honest \
    one-way permutation definitions. Scope accurately notes fixed-length prefix truncation."
  scope := "All six clauses hold on the oracle of the formalization of Theorem 58. A fixed-length \
    prefix is the whole solution when it is shorter than the requested length. The hard witness \
    is S′^O from Claims 59, 61 and 62, with prefix length l(n) = min(n, ⌈log₂ n⌉²) from \
    Definition 19. The clause on one-way permutations uses honest bijections of binary words \
    and polynomial-time inversion relative to the constructed oracle."
