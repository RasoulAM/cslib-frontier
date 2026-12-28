/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.WordRAM.NondetTuring
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.ArithmeticNepomnjascii.CRT
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation

/-!
# Collected results: word-RAM quasilinear `NTIME`, CRT sign recovery, and quantum time–space
-/

register_result "wordram-additive-quasilinear-ntime" where
  title := "Quasilinear nondeterministic multi-tape Turing simulation of additive word-RAM time"
  topic := "time complexity"
  sources := [
    { paper := GurevichShelah1989,
      theorem := "Section 3, Theorem 2 (NQL = NNLT)",
      locator := "LNCS 363 p. 113 (https://shelah.logic.at/files/130101/277.pdf#page=6) / \
        Jan 1989 author PDF p. 6 (https://web.eecs.umich.edu/~gurevich/Opera/82.pdf#page=6, \
        SHA-256 28091996); §1 p. 3" }
  ]
  theorems := [Cslib.WordRAM.mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive]
  corollaries := [
    Cslib.WordRAM.verifyAdditiveExec_sound,
    Cslib.WordRAM.verifyAdditiveExec_complete,
    Cslib.WordRAM.computableInO_verifyAdditiveExec
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit on 2026-12-11 at commit 6234d7e3c2 \
    (not human review), followed by an independent delta source check on 2026-12-27 against both \
    LNCS 363 p. 113 (https://shelah.logic.at/files/130101/277.pdf#page=6) and the Jan 1989 author \
    PDF p. 6 (https://web.eecs.umich.edu/~gurevich/Opera/82.pdf#page=6, 11 pp., SHA-256 28091996) \
    for Section 3, Theorem 2 (NQL = NNLT) and the lifted uniform-degree statements of \
    computableInO_verifyAdditiveExec, computableInO_verifyAdditiveExecList, and \
    mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive. Did not independently audit the cited \
    Schnorr sorter, paywalled CookReckhow1973, the reverse inclusion, or full RAM/Turing model \
    correspondence."
  scope := "Fixed deterministic word-RAM programs over Basis.additive (RAMTIME .additive enc T; \
    RAM-model background: CookReckhow1973, paywalled) for arbitrary injective encodings \
    enc : alpha -> List Bool and time-constructible T : Nat -> Nat. GurevichShelah1989 Section 3, \
    Theorem 2 establishes NQL = NNLT for random-access computers; this entry formalizes the \
    deterministic Basis.additive word-RAM-to-(NTIME ∩ coNTIME) simulation analogue on bare \
    multi-tape Turing machines at time (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d via \
    chronological-trace verification and LSB radix sort on (addr, time), giving an unconditional \
    quasilinear verifier bound on all certificates (valid or malformed). Making the \
    polylogarithmic exponent d explicitly uniform across all languages A, register counts r, and \
    additive programs p strengthens the preceding Lean quantification (not a strict improvement \
    over the fixed-sorter construction of GurevichShelah1989, which leaves degree uniformity \
    implicit). The verifier bounds (computableInO_verifyAdditiveExec, \
    computableInO_verifyAdditiveExecList) and the class \
    theorem (mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive) quantify their uniform degrees \
    separately, while machine realizations and multiplicative constants may still depend on the \
    program or language. Restricted to Basis.additive rather than multiplication or arbitrary \
    word-RAM instruction sets."

register_result "crt-doubling-sign-recovery" where
  title := "Fair-coin word-RAM path counts and CRT dyadic doubling sign recovery"
  topic := "randomized complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.crt_doubling_sign_recovery_iff,
    Cslib.Complexity.crt_circle_identity
  ]
  corollaries := [
    Cslib.WordRAM.half_lt_randAcceptProb_iff_fairPathCount,
    Cslib.Complexity.crt_doubling_first_unique
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    vanMelkebeekWatson2012 (https://theoryofcomputing.org/articles/v008a001/v008a001.pdf, \
    Theory of Computing 8(1):1-51, 51 pp., SHA-256 2dc98628cad33678, §2.1 p. 7; Gill1977 \
    DOI 10.1137/0206049 paywalled and unrelated to CRT sign recovery): reclassified as \
    original := true with sources := [] because vanMelkebeekWatson2012 only defines unbiased \
    coin-flip operations (§2.1 p. 7) for corollary half_lt_randAcceptProb_iff_fairPathCount and \
    contains zero CRT or sign-recovery proofs. Both primary CRT theorems and both corollaries \
    are sound and non-vacuous (removing stale AllenderBuhrmanKouckyVanMelkebeekRonneburger2006 \
    citations in CRT.lean:30,43-44 remains a follow-up outside registry files)."
  scope := "Independent formulation (original := true) of the elementary Chinese Remainder \
    Theorem circle identity and dyadic doubling sign recovery for any Y >= 1 and integer X with \
    8 * |X| < oddPrimorial Y, using odd primes up to Y and B = crtPrecBits Y dyadic precision \
    bits, together with the exact fair-coin word-RAM path-count identity \
    2 ^ T * randAcceptProb = sum fairPathCount for FairPrTISP_RAM programs whose Instr.rand \
    draws fair coins (regs src = 1). Covers the number-theoretic and fair-coin path-count engine \
    rather than a full TC0/logspace division circuit construction. Background credit: \
    vanMelkebeekWatson2012 (Theory of Computing 8(1):1-51, §2.1 p. 7) motivates unbiased \
    fair-coin operations for corollary half_lt_randAcceptProb_iff_fairPathCount only (containing \
    no CRT/primorial sign-recovery proofs), Gill1977 (DOI 10.1137/0206049, paywalled) covers \
    probabilistic TMs rather than CRT sign recovery, classical CRT sign-recovery sources (e.g., \
    Chiu-Davida-Litow 2001 / Hesse-Allender-Barrington 2002) are not cited in sources, and the \
    previously listed AllenderBuhrmanKouckyVanMelkebeekRonneburger2006 (\"Power from Random \
    Strings\", SICOMP 35(6), Kolmogorov complexity) was removed as a misattribution."

register_result "vmw-bqtisp-subset-prtisp-ram" where
  title := "Time-space efficient unbounded-error randomized simulation of quantum word RAMs"
  topic := "quantum complexity"
  sources := [
    { paper := vanMelkebeekWatson2012,
      theorem := "Theorem 1.1 (measurement-oblivious, real-basis Word RAM specialization) and \
        Section 3.3.1 Lemma 3.4 (exact real-dyadic pair-of-paths special case)",
      locator := "Theory of Computing 8(1):1–51 \
        (https://theoryofcomputing.org/articles/v008a001/v008a001.pdf, SHA-256 2dc98628), §1 \
        Theorem 1.1 p. 2 and §3.3.1 Lemma 3.4 p. 18" }
  ]
  theorems := [
    Cslib.Complexity.BQTISP_RAM_subset_FairPrTISP_RAM,
    Cslib.Complexity.BQTISP_RAM_subset_PrTISP_RAM
  ]
  corollaries := [
    Cslib.Quantum.vmwAcceptProb_eq,
    Cslib.Quantum.half_lt_vmwAcceptProb_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by reviewer-t1-1c-shard7 on \
    2026-12-11 at commit 6234d7e3c2 (not human review). Checked ChannelOp, \
    BQRAMDecidesInTimeAndSpace, BQTISP_RAM, FairPrTISP_RAM, BQTISP_RAM_subset_FairPrTISP_RAM, \
    BQTISP_RAM_subset_PrTISP_RAM, vmwAcceptProb_eq, and half_lt_vmwAcceptProb_iff against \
    vanMelkebeekWatson2012 (Theory of Computing 8(1):1–51, \
    https://theoryofcomputing.org/articles/v008a001/v008a001.pdf, 51 pp., SHA-256 2dc98628, §1 \
    Theorem 1.1 p. 2 and §3.3.1 Lemma 3.4 p. 18). Historical precursors FortnowRogers1999 \
    (BQP ⊆ AWPP ⊆ PP) and Watrous2003 (PL algebraic simulation) are credited in scope rather \
    than sources because neither theorem is formalized here."
  scope := "Word-RAM real-basis specialization of the van Melkebeek-Watson simulation: proves \
    BQTISP_RAM .standard enc t s subset FairPrTISP_RAM .standard enc t s subset PrTISP_RAM \
    .standard enc t s for arbitrary t, s : Nat -> Nat and injective enc : alpha -> List Bool \
    (historical precursors in vanMelkebeekWatson2012 §3.2: FortnowRogers1999 §3 for \
    BQP ⊆ AWPP ⊆ PP and Watrous2003 §4 for PL space-efficient simulation). Whereas \
    vanMelkebeekWatson2012 Theorem 1.1 (and its general approximator Theorems 3.1–3.2, not \
    formalized here) handles general algebraic amplitudes and measurement-dependent classical \
    control in time O(t log t) and space O(s + log t), the measurement-oblivious deterministic \
    word-RAM controller here emits operations over the real universal gate set {H, NOT, CNOT, \
    Toffoli} with mid-circuit computational-basis measurements, qubit resets to |0>, and local \
    classical control, charging classical write-footprint words plus active qubits (W.card + q) \
    to space; because path amplitudes are exact dyadic powers of 1 / √2, vmwAcceptProb_eq gives \
    the exact real-dyadic special case of Lemma 3.4 (which in vanMelkebeekWatson2012 is an \
    approximation inequality for rounded complex amplitudes α ∈ {1, i, -1, -i}), and the \
    simulation incurs constant-factor O(t) time and O(s) space overhead with zero ancilla \
    blowup. Does not cover general complex-amplitude gates, measurement-dependent classical \
    control, or multi-tape quantum Turing machines."
