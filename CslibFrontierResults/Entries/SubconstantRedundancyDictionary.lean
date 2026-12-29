/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

/-!
# Collected result: dynamic dictionary with 1800028 R + 135 w additive redundancy (Section 5)

Registers the flat Word-RAM (`Basis.exact` and `Basis.standard`) Section 5 large-redundancy,
expected-amortized endpoint theorems in
`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy` (with the `Basis.exact`
query, non-`ReadsWidth`, and positive-size corollaries from `Dispatch.Ops`) for Li, Liang, Yu, and
Zhou ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, where printed page `p` is PDF page `p + 1`). Covers
only the Section 5 large-`R` regime; issue `#5349` remains open for the rest of the paper.
-/

section
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

register_result "dict-wordram-subconstant-redundancy-large-r" where
  title := "Dynamic dictionary with 1800028 R + 135 w additive bit redundancy \
    (Section 5 large-R regime)"
  topic := "data structures"
  sources := [
    { paper := LiLiangYuZhou2024,
      theorem := "Theorem 1.1 (Section 5 large-R regime, expected amortized, polynomial-U, \
        O(R) + O(w) redundancy)",
      locator := "arXiv:2310.20536v1, Section 1, p. 1 and footnote 2 (PDF p. 2); \
        Section 5, pp. 24–35 (PDF pp. 25–36); Section 5.5, Lemma 5.3 (related internal \
        post-initialization resampling argument only, not a standalone Word-RAM statement), \
        p. 33 (PDF p. 34), proof p. 34 (PDF p. 35); Section 5.6, pp. 34–35 (PDF pp. 35–36)" }
  ]
  theorems := [
    seq_expected_amortized,
    seq_expected_amortized_standard,
    space_bits_le,
    total_bits_le_benchmarkBits,
    persCount_subroutineCode,
    initTime_le,
    initClearTime_le,
    query_worstCase_standard,
    not_readsWidth_subroutineCode_standard,
    obliviousImpl_hasStepsBy_bounded,
    obliviousImplStandard_hasStepsBy_bounded
  ]
  corollaries := [
    Dispatch.query_worstCase_steps,
    Dispatch.not_readsWidth_subroutineCode,
    Dispatch.subroutineCode_size_pos
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review \
    (and not an outside-fleet check): Gemini, 2026-12-29, against arXiv:2310.20536v1 (31 Oct \
    2023, 46 PDF pages, printed page p = PDF page p + 1; SODA 2024 proceedings PDF not inspected; \
    metadata from references.bib), at commit 06c311169d19f7e536616022898182613f02139e, recorded \
    on #24244 (titles, Lemma 5.3 locator, and scope narrowed afterward; no theorem edits) \
    (https://github.com/cslib-community/cslib-frontier/pull/24244#issuecomment-8180142876)."
  scope := "Flat Word-RAM (Basis.exact and Basis.standard) dynamic dictionary for up to n \
    key-value pairs in Fin U × [0, V) covering only the Section 5 large-redundancy, \
    expected-amortized, polynomial-U, O(R) + O(w)-redundancy regime of Theorem 1.1 (issue #5349 \
    remains open; SODA 2024 proceedings metadata—pp. 171–207, SIAM, 2024, and DOI \
    10.1137/1.9781611977912.9—come from references.bib and were not verified against the \
    proceedings locally). Lemma 5.3's O((N + M) log* N) expected rehashing bound is not stated as \
    a standalone theorem here: initTime_le's O_{q_min, p_max}(n * log* n) initial build and \
    sampling bound comes directly from Init.exists_initTree_core (not RehashExec), while \
    TreeSchedule.expectedCost_runIdealTruncSteps_sqQueryCost_le in RehashExec supplies the \
    post-initialization O(M * log* n) resampling bound (yielding 240 * M * Nat.logStar n, scaled \
    by cUpdReh * (maxLevelStepCost q_min p_max + 1)), relaxed from log* n to log* n + log(n / R) \
    per update inside amortCharge. (1) Large-R floor: ValidRegime requires 1 ≤ R ≤ n and \
    n ^ 10 ≤ R ^ 10 * Nat.log 2 n (slightly stronger than R ≥ n / (log₂ n) ^ 0.1 due to the \
    floor); Section 5 states N / log^{0.1} N ≤ R ≤ N / 2^{log* N} (p. 25, PDF p. 26), and \
    effRedundancy clamps R internally to max 1 ⌊n / max 256 (2 ^ Nat.logStar n)⌋ (so whenever \
    Nat.logStar n < 8, e.g., n = 2 ^ (2 ^ 300) where Nat.logStar n = 6, it also clamps R in \
    (⌊n / 256⌋, n / 2 ^ Nat.logStar n] down to ⌊n / 256⌋). (2) Space and working-space \
    containment: fullSpaceWords h w * w ≤ infoBits U V n + 1800028 * R + 134 * w bits, and with \
    the single persistent register Dispatch.baseReg (persCount = 1), (fullSpaceWords h w + 1) * w \
    ≤ benchmarkBits U V n + 1800028 * R + 135 * w in ℝ (trivial at w = 0), matching Section 5's \
    O(R) when w = O(R) (which under Fits w V implies log₂ V = O(R)) rather than 1 * R in Theorem \
    1.1; w has no upper bound, so subconstant redundancy per key requires R = o(n) and w = o(n). \
    As an unformalized prose remark, recovering the 1 * R space bound requires integer-floor \
    rescaling R' = ⌊(R - 135 * w) / 1800028⌋ with 1 ≤ R' ≤ n and n ^ 10 ≤ R' ^ 10 * Nat.log 2 n; \
    preserving O(log* n + log(n / R)) update time additionally requires 135 * w bounded away from \
    R (e.g., 135 * w ≤ R / 2, so R' = Ω(R)). To fit ExecStepsOfFn and ObliviousSequenceImpl, \
    seq_expected_amortized, seq_expected_amortized_standard, the bundled setup_exec/steps_exec \
    fields and derived initFresh_exec/initClear_exec of obliviousImpl/obliviousImplStandard \
    (since span_exec and zeroFillCode_exec use ExecWithin), and Dispatch.initFresh_exec_coupled \
    are certified only with ExecCodeDist and record only post-state Modifies on \
    [base, base + fullSpaceWords h w) (which alone does not exclude transient reads or \
    write-and-restore scratch outside that block); intermediate-access containment in \
    [0, base + fullSpaceWords h w) (exact at base = 0, no ≥ base lower bound when base > 0) is \
    certified for operation sequences by obliviousImpl_hasStepsBy_bounded and \
    obliviousImplStandard_hasStepsBy_bounded (via ExecStepsBy and ExecCodeDistBounded), per \
    operation by Dispatch.exec_op_coupled (ExecCodeDistBounded), for queries by \
    query_worstCase_standard and Dispatch.query_worstCase_steps (ExecBounded), and for \
    Basis.exact initSetup by Dispatch.setup_exec_coupled (ExecCodeDistBounded; no standalone \
    Basis.standard theorem is exported, though it lifts via \
    ExecCodeDistBounded.mapSimulates .exactStandard). (3) Payloads: 1 ≤ V < 2 ^ w (stronger than \
    Section 5's keys-only text; matches Theorem 1.1 restricted to single-word V < 2 ^ w, not \
    stronger than Theorem 1.1). (4) Polynomial universe: 1 ≤ p_min, 1 ≤ q_min, 1 ≤ q_max, and \
    n ^ (1 + p_min / q_min) ≤ U ≤ n ^ (1 + p_max / q_max), excluding dense/near-linear and \
    super-polynomial U; thresholdN q_min p_max and maxLevelStepCost q_min p_max depend on the raw \
    integers q_min and p_max, not the reduced fractions p_min / q_min and p_max / q_max. \
    (5) Large-n threshold: n ≥ thresholdN q_min p_max ≥ 2 ^ (2 ^ 300). (6) Strict single-word \
    bounds Fits w U and Fits w V (excluding U = 2 ^ w, V = 2 ^ w, and multi-word keys/values; \
    Fits w (U + n) is not required). (7) Address-space fit: Fits w (base + fullSpaceWords h w) \
    (automatic at base = 0 via Layout.fits_fullSpaceWords). (8) Time model: oblivious Las Vegas \
    expected amortized O_{q_min, p_max}(log* n + log(n / R)) steps per insert/delete from \
    arbitrary dirty memory, sampling its own seeds and leaf scheme with ∃ ν₀ quantified before \
    ∀ ops, plus cInitPot * n = O(n) initial potential and O_{q_min, p_max}(n * log* n) expected \
    initialization (initFresh and initClear), rather than unamortized per-operation expected time \
    in Theorem 1.1; queries are deterministic O_{q_min, p_max}(1) worst-case executing zero .rand \
    steps via ExecBounded, though Dispatch.opCode is not syntactically IsRandFree because update \
    arms resample seeds (#20712); query_worstCase_standard and Dispatch.query_worstCase_steps \
    permit writes inside [base, base + fullSpaceWords h w) (not asserted read-only z.mem = x.mem), \
    and query_worstCase_standard omits the obsSW-preservation conjunct retained by \
    Dispatch.query_worstCase_steps. (9) Code, charging, registers, and randomness: \
    Dispatch.opCode is parameter-free (single finite constant size, no explicit numeric size \
    bound) yet noncomputable (Classical.choose), linked to (subroutineCode h w).code by \
    Dispatch.subroutineCode_code; allocSpan and initSetup (hence subroutineCode, with k_init = 0 \
    and initParams := Fin.elim0, so no runtime init-parameter registers) are (h, w)-indexed \
    noncomputable programs with no code-size upper bound; Dispatch.subroutineCode_size_pos \
    certifies 0 < size for code and initFresh on Basis.exact only (not initClear or .toStandard \
    directly); internal tag dispatch is charged inside opCode while prepare, external decode \
    (reading registers 3 and 4 on query while output is register 3, treating any nonzero tag in \
    register 3 as some (some (regs 4)), with no NativeResultRecoding certificate), and the \
    trailing + 1 halt instruction are uncharged; ¬ReadsWidth rules out width-reading ALU \
    operations (Op.ReadsWidth), while allocSpan embeds fullSpaceWords h w, initSetup writes all \
    101 words of initHeaderCfgWord h w (the 6-word physPrefixLens h w header and 95-word \
    canonicalCfgWord h w table, including w at slot 2 / base + 8, streamBase at slot 3, \
    coreRadixBases h w at slots 33–35, coreWords h w at slot 36, scratchWords at slot 37, \
    barrettMuLo/barrettMuHi at slots 53–54, clmulWords at slot 77, and fullSpaceWords h w at slot \
    94 / base + 100), and opCode reads stored w (base + 8) and fullSpaceWords h w (base + 100) \
    from memory; initSetup then invokes the h-indexed, w-independent emitter chosen via \
    Classical.choose from Init.exists_initTree_core (its proof witness embeds only the depth + 1 \
    canonical level-descriptor rows as h-indexed constants, though the existential statement \
    enforces only w-independence, ¬ReadsWidth, the postcondition, and the \
    O_{q_min, p_max}(n * log* n) expected-time bound); the universal noncomputable ℕ constants \
    rSubconst, cQuery, cUpd, cInit, and cInitPot have no explicit numeric upper bound, and the \
    rSubconst - 1 transient caller-overwritable input registers are excluded from \
    total_bits_le_benchmarkBits; Basis.exact and Basis.standard include unit-cost mul, div, and \
    mod, and native Instr.rand dst src draws an exact uniform value in Fin (regs src + 1) \
    ([0, regs src], including non-power-of-two bounds) in 1 step (repo-standard randomized \
    Word-RAM). (10) Concrete mechanisms: trinomialPolyHash below \
    childRouterThreshold, effRedundancy clamping, O_{q_min, p_max}(n_ℓ ^ 2) subtree and in-place \
    ℓ = 0 rehashing, root B-tree and SWAR storage, and always-full sentinel padding. Companion \
    exposed ObliviousSequenceImpl definitions obliviousImpl and obliviousImplStandard carry \
    amortCharge (not listed as theorems since they are defs); their bundled setup_exec and \
    initFresh_exec inherit ObliviousSequenceImpl's zeroed-footprint precondition (discarded in \
    the proof), whereas seq_expected_amortized, seq_expected_amortized_standard, \
    Dispatch.initFresh_exec_coupled, Dispatch.setup_exec_coupled, and initClear_exec accept \
    arbitrary dirty memory. A standalone Word-RAM Lemma 5.3, Section 4's small-R construction, \
    Theorem 1.2 (strongly history-independent dictionary, p. 2, PDF p. 3), dynamic resizing \
    (Section 1, footnote 2), high-probability bounds, and any matching lower-bound tightness \
    claim are not included (tracked under #5349)."

end
