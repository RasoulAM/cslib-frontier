/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness
public import CslibFrontier.Crypto.Computational.Kilian.RawVerifier
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.PCP.Completeness
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Bounded-prefix raw Micali verification, native ROM verifier runtime, and raw ROM soundness

`CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness` verifies structured `MicaliProof` values
under `MicaliSpec α` without charging message decoding, truncating oversized proof strings, or
certifying native oracle-machine verification runtime (`locator not re-verified against primary PDF`
for [Micali2000] and [ChiesaYogev2024]).

This module completes that verification-complexity and raw-proof layer cleanly on top of
`CslibFrontier.Crypto.Computational.Kilian.RawVerifier` and
`CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix`:

* **Framing decoder and uniform proof cap (`encMicaliProof`, `micaliProofDecoder`,
  `micaliMaxProofCap`):** reuses `kilianProverMsgDecoder` and `kilianRawProverCap`. Before querying
  the Fiat-Shamir oracle, the verifier decodes `root` from only the leading `2 * σ + 1` bits and
  enforces exact `σ`-bit root width via `micaliHasRootPrefix σ rawProof`. Any accepted raw proof
  fits inside `micaliMaxProofCap V σ m d x` (`computableInPolyTime_micaliMaxProofCap`), while
  honest proof payload bits satisfy the `O((σ + m + 1)^2 · (log₂ |enc x| + 1))` bound
  `micaliProofBits_micaliProvePure_le_log`.
* **Pure bounded-prefix verifier machine (`micaliVerifyRawBoundedPure`):** agrees unconditionally
  with `micaliVerifyPure` on every proof `prf : MicaliProof` with `prf.root.length = σ`, depends
  only on `rawProof.take (micaliMaxProofCap V σ m d x + 1)`, and runs on one fixed binary
  `MultiTapeTM` in worst-case time and space polynomial in `m + |enc x|` for **all** unbounded raw
  inputs (`computableInTimeAndSpace_micaliVerifyRawBoundedPure_of_params`).
* **Native ROM honest prover and verifier machines (`micaliProveWord`, `micaliVerifyRawBounded`,
  `micaliVerifyRawWord`):** `micaliProveWord` implements the honest prover over `MicaliWordOp`
  with clamped `σ`-bit Merkle replies and bounded Fiat-Shamir challenge replies, bisimulating
  `micaliProve` on `RandomOracle.answer (micaliOracleDist V σ m)` from valid caches
  (`runWith_functionOracle_micaliProveWord_randomOracle`) and running on one fixed halting oracle
  `MultiTapePTM` in polynomial time and polynomial queries
  (`computesOracleInTimeAndQueriesOn_micaliProveWord`). `micaliVerifyRawBounded` and
  `micaliVerifyRawWord` verify proofs against Micali's random oracle with at most `1` Fiat-Shamir
  query and at most `m * d * (kilianDepth V x + 1)` Merkle queries (`IsCostBounded`),
  prevalidating exact `σ`-bit root width and structural opening, position, and sibling-width
  bounds before issuing oracle queries and rejecting short (`< σ`) or oversized (`> σ`) `.merkle`
  replies without silent truncation. `micaliVerifyRawWord` bisimulates `micaliVerifyRawBounded`
  on every stateful handler preserving a state invariant `Inv` under which `.inl` Merkle digests
  have length `= σ` (`runWith_functionOracle_micaliVerifyRawWord_randomOracle`) and runs on one
  fixed halting oracle `MultiTapePTM` in worst-case step count polynomial in `σ + m + |enc x|`
  uniformly over **all** arbitrary unbounded `rawProof : List Bool` and all stateful word
  handlers (`computesOracleInTimeAndQueriesOn_micaliVerifyRawWord`).
* **Adaptive raw-byte ROM soundness & NP CS proofs (`micaliRawSoundness_bound_onSupport`,
  `micaliRawSoundness_bound`, `exists_micaliRawCSProof_of_npRelation`):** proves adaptive
  two-channel ROM soundness against arbitrary randomized raw-byte cheating provers
  `P : ProbOracleComp (MicaliSpec α) (α × List Bool)` budgeted on supported replies of
  `micaliOracleDist V σ m`, and yields complete raw-verified CS proofs for arbitrary NP relations
  with polynomial-time and polynomial-query honest proving, polynomial-time verification,
  valid-cache ROM bisimulations, and polylogarithmic framed wire size
  (`length_encMicaliProof_micaliProvePure_le_log`).

Locators in [Micali2000] and [ChiesaYogev2024] are carried from `Kilian.MicaliSoundness`
(`locator not re-verified against primary PDF`).

## Main definitions

* `Cslib.Crypto.MicaliRawInput`, `Cslib.Crypto.encMicaliRawInput`,
  `Cslib.Crypto.encMicaliProof`, `Cslib.Crypto.micaliProofDecoder`,
  `Cslib.Crypto.micaliHasRootPrefix`, `Cslib.Crypto.micaliFSReplyCap`,
  `Cslib.Crypto.micaliMaxProofCap`, `Cslib.Crypto.kilianCheckStructValid`,
  `Cslib.Crypto.kilianStructValid`.
* `Cslib.Crypto.micaliVerifyRawBoundedPure`, `Cslib.Crypto.micaliVerifyRawBounded`.
* `Cslib.Crypto.MicaliWordOp`, `Cslib.Crypto.micaliWordCodec`,
  `Cslib.Crypto.merkleHashWord`, `Cslib.Crypto.merkleLeafLevelWord`,
  `Cslib.Crypto.merkleParentsWord`, `Cslib.Crypto.merkleRootWord`,
  `Cslib.Crypto.merklePathStepWord`, `Cslib.Crypto.merklePathWord`,
  `Cslib.Crypto.kilianOpenWord`, `Cslib.Crypto.kilianRespondWord`,
  `Cslib.Crypto.micaliProveWord`,
  `Cslib.Crypto.merkleVerifyWord`, `Cslib.Crypto.kilianCheckWord`,
  `Cslib.Crypto.kilianVerifyWord`, `Cslib.Crypto.micaliVerifyRawWord`.
* `Cslib.Crypto.micaliRawSoundnessProg`, `Cslib.Crypto.micaliRawSoundnessGame`.

## Main results

* `Cslib.Crypto.micaliVerifyRawBoundedPure_take_eq`,
  `Cslib.Crypto.micaliVerifyRawBoundedPure_eq_false_of_ne_enc`,
  `Cslib.Crypto.micaliVerifyRawBoundedPure_enc_eq_of_root_eq`,
  `Cslib.Crypto.length_encMicaliProof_micaliProvePure_le_maxProofCap`,
  `Cslib.Crypto.length_encMicaliProof_micaliProvePure_le_log`,
  `Cslib.Crypto.computableInTimeAndSpace_micaliVerifyRawBoundedPure_of_params`.
* `Cslib.Crypto.evalPure_micaliVerifyRawBounded`,
  `Cslib.Crypto.micaliVerifyRawBounded_eq_pure_false_of_not_rootPrefix`,
  `Cslib.Crypto.map_fst_runWith_micaliVerifyRawBounded_of_ne_enc`,
  `Cslib.Crypto.isCostBounded_micaliFSCost_micaliVerifyRawBounded`,
  `Cslib.Crypto.isCostBounded_micaliMTCost_micaliVerifyRawBounded`.
* `Cslib.Crypto.merkleVerifyWord_eq_pure_false_of_invalid`,
  `Cslib.Crypto.kilianCheckWord_eq_pure_false_of_invalid`,
  `Cslib.Crypto.kilianVerifyWord_eq_pure_false_of_invalid`,
  `Cslib.Crypto.micaliVerifyRawWord_eq_pure_false_of_not_rootPrefix`,
  `Cslib.Crypto.runWith_merkleVerifyWord_eq`,
  `Cslib.Crypto.runWith_functionOracle_micaliVerifyRawWord`,
  `Cslib.Crypto.runWith_functionOracle_micaliVerifyRawWord_randomOracle`,
  `Cslib.Crypto.runWith_functionOracle_micaliProveWord`,
  `Cslib.Crypto.runWith_functionOracle_micaliProveWord_randomOracle`,
  `Cslib.Crypto.map_fst_runWith_micaliVerifyRawWordCore_of_ne_enc`,
  `Cslib.Crypto.map_fst_runWith_micaliVerifyRawWord_of_ne_enc`,
  `Cslib.Crypto.isQueryBounded_micaliProveWord`,
  `Cslib.Crypto.isOraclePPTOn_micaliProveWord`,
  `Cslib.Crypto.computesOracleInTimeAndQueriesOn_micaliProveWord`,
  `Cslib.Crypto.computesOracleInTimeAndQueriesOn_micaliVerifyRawWord`.
* `Cslib.Crypto.micaliRawSoundness_bound_onSupport`,
  `Cslib.Crypto.micaliRawSoundness_bound`,
  `Cslib.Crypto.exists_micaliRawCSProof_of_npRelation`.

## References

* [S. Micali, *Computationally Sound Proofs*][Micali2000]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 21.1.1 and Theorem 21.2.1.
-/

@[expose] public section

namespace Cslib.Crypto

open Complexity Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section EncodingsAndCaps

section
variable {α : Type}

/-- Public verifier header `(σ, reps, stmt)` for bounded-prefix raw Micali verification: digest
width `σ`, repetition count `reps`, and statement `stmt`. -/
@[ext]
structure MicaliRawInput (α : Type) where
  /-- Merkle digest bit length `σ`. -/
  sigma : ℕ
  /-- Number `reps` of Fiat–Shamir PCP repetitions. -/
  reps : ℕ
  /-- Public statement `stmt`. -/
  stmt : α
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `MicaliRawInput α` using unary `(sigma, reps)` and `enc` for `stmt`. -/
enc_structure encMicaliRawInput (enc : α ↪ List Bool) : MicaliRawInput α where
  sigma : encUnary, reps : encUnary, stmt : enc

attribute [fun_prop] encMicaliRawInput_sigma_polyTime encMicaliRawInput_reps_polyTime
  encMicaliRawInput_stmt_polyTime encMicaliRawInput_mk_polyTime

/-- Public verifier header and proof encoding for pure bounded-prefix raw Micali verification at a
fixed Merkle digest width `σ`. -/
abbrev encMicaliPureVerifierInput (enc : α ↪ List Bool) :
    (ℕ × α) × List Bool ↪ List Bool :=
  encProd (encProd encUnary enc) encBits

end

/-- Framed encoding of `MicaliProof`: the framed Merkle root, then the Kilian opening response. -/
dec_structure encMicaliProof micaliProofDecoder : MicaliProof where
  root : Decoder.bits, response : kilianResponseDecoder

attribute [fun_prop] encMicaliProof_root_polyTime encMicaliProof_response_polyTime
  encMicaliProof_mk_polyTime

/-- Predicate checking that `rawProof` begins with a complete framed `σ`-bit root within its first
`2 * σ + 1` bits. -/
def micaliHasRootPrefix (σ : ℕ) (rawProof : List Bool) : Bool :=
  let pfx := rawProof.take (2 * σ + 1)
  let root := undelimit pfx
  root.length == σ && (pfx == delimit root)

theorem micaliHasRootPrefix_encMicaliProof {σ : ℕ} (prf : MicaliProof)
    (hroot : prf.root.length = σ) :
    micaliHasRootPrefix σ (encMicaliProof prf) = true := by
  have hpfx : (encMicaliProof prf).take (2 * σ + 1) = delimit prf.root := by
    simp only [encMicaliProof_apply, encProd_apply, encBits_apply]
    rw [List.take_append, List.take_of_length_le (by enc_len), length_delimit, hroot,
      Nat.sub_self, List.take_zero, List.append_nil]
  simp only [micaliHasRootPrefix, hpfx, undelimit_delimit, hroot, beq_self_eq_true, Bool.and_self]

theorem undelimit_take_of_micaliHasRootPrefix {σ : ℕ} {rawProof : List Bool}
    (h : micaliHasRootPrefix σ rawProof = true) :
    let root := undelimit (rawProof.take (2 * σ + 1))
    root.length = σ ∧ delimit root <+: rawProof ∧ undelimit rawProof = root := by
  simp only [micaliHasRootPrefix, Bool.and_eq_true, beq_iff_eq] at h
  set root := undelimit (rawProof.take (2 * σ + 1))
  have hraw : delimit root ++ rawProof.drop (2 * σ + 1) = rawProof :=
    h.2 ▸ List.take_append_drop (2 * σ + 1) rawProof
  exact ⟨h.1, ⟨_, hraw⟩, by rw [← hraw, undelimit_delimit_append]⟩

/-- `micaliHasRootPrefix σ` accepts a canonically encoded `MicaliProof` if and only if its root has
exact width `σ`. -/
theorem micaliHasRootPrefix_encMicaliProof_iff {σ : ℕ} (prf : MicaliProof) :
    micaliHasRootPrefix σ (encMicaliProof prf) = decide (prf.root.length = σ) := by
  by_cases hroot : prf.root.length = σ
  · rw [micaliHasRootPrefix_encMicaliProof prf hroot, decide_eq_true hroot]
  · rw [decide_eq_false hroot]
    refine Bool.eq_false_iff.mpr fun hpos => hroot ?_
    obtain ⟨hlen, -, hunf⟩ := undelimit_take_of_micaliHasRootPrefix hpos
    have hunf' : undelimit (encMicaliProof prf) = prf.root := by
      simp [encMicaliProof_apply, encProd_apply, encBits_apply]
    rw [← hunf', hunf]
    exact hlen

theorem undelimit_take_encMicaliProof {σ : ℕ} (prf : MicaliProof) (hroot : prf.root.length ≤ σ) :
    undelimit ((encMicaliProof prf).take (2 * σ + 1)) = prf.root := by
  simp only [encMicaliProof_apply, encProd_apply, encBits_apply]
  rw [List.take_append, List.take_of_length_le (by simp only [length_delimit]; omega),
    undelimit_delimit_append]

/-- Polynomial upper bound on `(encList encBits ρs).length` when `ρs` has length `m` and each
challenge has at most `c * (Nat.log 2 (enc x).length + 1)` bits. -/
def micaliFSReplyCap {α : Type} (enc : α ↪ List Bool) (c m : ℕ) (x : α) : ℕ :=
  m * (2 * (c * (Nat.log 2 (enc x).length + 1)) + 1)

theorem length_encList_le_micaliFSReplyCap {α : Type} (enc : α ↪ List Bool) {c m : ℕ}
    {V : PCPVerifier α} (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    {x : α} {ρs : List (List Bool)} (hm : ρs.length = m)
    (hρs : ∀ ρ ∈ ρs, ρ.length = V.coins x) :
    (encList encBits ρs).length ≤ micaliFSReplyCap enc c m x := by
  rw [← hm, micaliFSReplyCap]
  refine length_encList_le encBits ρs fun ρ hρ => ?_
  simpa [encBits_apply, hρs ρ hρ] using hcoins x

/-- Deterministic upper bound on `kilianRawProverCap V (List.replicate σ false) x ρs` uniform
over all challenge lists `ρs` of length `m` for a `d`-query PCP verifier `V`. -/
def micaliMaxProofCap {α : Type} (V : PCPVerifier α) (σ m d : ℕ) (x : α) : ℕ :=
  (2 * σ + 1) + m * (2 * (d * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1)) + 1)

theorem kilianRawProverCap_le_micaliMaxProofCap {α : Type} (V : PCPVerifier α) {σ m d : ℕ}
    {x : α} {ρs : List (List Bool)} (hm : ρs.length = m)
    (hq : ∀ ρ ∈ ρs, (V.queries (x, ρ)).length ≤ d) :
    kilianRawProverCap V (List.replicate σ false) x ρs ≤ micaliMaxProofCap V σ m d x := by
  unfold kilianRawProverCap micaliMaxProofCap
  rw [List.length_replicate]
  refine Nat.add_le_add_left ?_ _
  simpa [List.length_map, hm, smul_eq_mul] using
    List.sum_le_length_nsmul
      (ρs.map fun ρ =>
        2 * ((V.queries (x, ρ)).length * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1)) + 1)
      (2 * (d * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1)) + 1)
      fun u hu => by
        obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hu
        have hqd := hq ρ hρ
        gcongr

/-- Structural validity check on one Kilian repetition `(ρ, answers)` ensuring matching query
count, in-range table positions, path lengths, and `root.length`-bit sibling digests before issuing
any Merkle oracle queries. -/
def kilianCheckStructValid {α : Type} (V : PCPVerifier α) (x : α) (root ρ : List Bool)
    (answers : List (MerkleOpening Bool)) : Bool :=
  let queries := V.queries (x, ρ)
  let depth := kilianDepth V x
  answers.length == queries.length &&
    queries.all (fun a => decide (Nat.clog 2 (kilianPosition V x a + 1) ≤ depth)) &&
    answers.all fun o =>
      o.path.length == depth && o.path.all fun s => s.length == root.length

/-- Structural validity check on `resp` ensuring repetition count, query counts, table positions,
path lengths, and digest lengths match `V` and `root` before issuing any Merkle oracle queries. -/
def kilianStructValid {α : Type} (V : PCPVerifier α) (x : α) (root : List Bool)
    (ρs : List (List Bool)) (resp : KilianResponse) : Bool :=
  resp.length == ρs.length &&
    (ρs.zip resp).all fun (ρ, answers) => kilianCheckStructValid V x root ρ answers

private theorem mem_zip_of_mem_right {β γ : Type*} {xs : List β} {ys : List γ}
    (hlen : ys.length = xs.length) {y : γ} (hy : y ∈ ys) :
    ∃ x ∈ xs, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hix : i < xs.length := hlen ▸ hi
  have hiz : i < (xs.zip ys).length := by simp [hlen, hix]
  exact ⟨xs[i]'hix, List.getElem_mem hix, List.getElem_zip ▸ List.getElem_mem hiz⟩

theorem kilianStructValid_of_kilianVerify {α : Type} {H : List Bool → List Bool → List Bool}
    {V : PCPVerifier α} {k : List Bool} {x : α} {root : List Bool} {ρs : List (List Bool)}
    {resp : KilianResponse} (h : kilianVerify H V k x root ρs resp = true) :
    kilianStructValid V x root ρs resp = true := by
  simp only [kilianVerify, kilianStructValid, kilianCheckStructValid, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun ⟨ρ, answers⟩ hmem => ?_⟩
  have hc := h.2 (ρ, answers) hmem
  simp only [kilianCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  refine ⟨⟨hc.1.1, fun a ha => ?_⟩, fun o ho => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hzip : ((V.queries (x, ρ))[i], answers[i]'(hc.1.1.symm ▸ hi)) ∈
        (V.queries (x, ρ)).zip answers :=
      List.getElem_zip ▸ List.getElem_mem (by simp [hc.1.1, hi])
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      (merkleVerify_eq_true_iff.mp (hc.1.2 _ hzip)).2.1
  · obtain ⟨_, _, hzip⟩ := mem_zip_of_mem_right hc.1.1 ho
    have hm := merkleVerify_eq_true_iff.mp (hc.1.2 _ hzip)
    exact ⟨hm.1, fun s hs => hm.2.2.1 s hs⟩

end EncodingsAndCaps

section PureBoundedVerifier

variable {α : Type}

/-- Pure bounded-prefix Micali verifier: decodes `root` from the leading `2 * σ + 1` bits of
`rawProof`, queries `hFS (x, root)`, validates challenge and proof caps, and runs
`kilianVerifyRawBounded`. -/
def micaliVerifyRawBoundedPure (hTree : List Bool → List Bool)
    (hFS : α × List Bool → List (List Bool)) (V : PCPVerifier α) (σ m : ℕ)
    (x : α) (rawProof : List Bool) : Bool :=
  let root := undelimit (rawProof.take (2 * σ + 1))
  let ρs := hFS (x, root)
  micaliHasRootPrefix σ rawProof &&
    (ρs.length == m && ρs.all fun ρ => ρ.length == V.coins x) &&
    kilianVerifyRawBounded (fun _ => hTree) V ⟨List.replicate σ false, x, ρs⟩ rawProof

theorem micaliVerifyRawBoundedPure_eq_false_of_maxCap_lt
    (hTree : List Bool → List Bool) (hFS : α × List Bool → List (List Bool))
    (V : PCPVerifier α) {σ m d : ℕ}
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    {x : α} {rawProof : List Bool} (hlt : micaliMaxProofCap V σ m d x < rawProof.length) :
    micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof = false := by
  unfold micaliVerifyRawBoundedPure
  dsimp only
  set ρs := hFS (x, undelimit (rawProof.take (2 * σ + 1)))
  cases hch : (ρs.length == m && ρs.all fun ρ => ρ.length == V.coins x)
  · simp
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hch
    have hcap :=
      kilianRawProverCap_le_micaliMaxProofCap V (σ := σ) hch.1 fun ρ hρ => hq x ρ (hch.2 ρ hρ)
    simp [kilianVerifyRawBounded_eq_false_of_cap_lt _ V (ch := ⟨List.replicate σ false, x, ρs⟩)
      (lt_of_le_of_lt hcap hlt)]

/-- Prefix truncation invariance for `micaliVerifyRawBoundedPure`: verification depends only on the
first `micaliMaxProofCap V σ m d x + 1` bits of `rawProof`. -/
theorem micaliVerifyRawBoundedPure_take_eq
    (hTree : List Bool → List Bool) (hFS : α × List Bool → List (List Bool))
    (V : PCPVerifier α) {σ m d : ℕ}
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (x : α) (rawProof : List Bool) :
    micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof =
      micaliVerifyRawBoundedPure hTree hFS V σ m x
        (rawProof.take (micaliMaxProofCap V σ m d x + 1)) := by
  by_cases hle : rawProof.length ≤ micaliMaxProofCap V σ m d x
  · rw [List.take_of_length_le (hle.trans (Nat.le_succ _))]
  · have hlt : micaliMaxProofCap V σ m d x <
        (rawProof.take (micaliMaxProofCap V σ m d x + 1)).length := by simp; omega
    rw [micaliVerifyRawBoundedPure_eq_false_of_maxCap_lt hTree hFS V hq (Nat.lt_of_not_ge hle),
      micaliVerifyRawBoundedPure_eq_false_of_maxCap_lt hTree hFS V hq hlt]

private theorem merkleVerify_congr_hash {H₁ H₂ : List Bool → List Bool → List Bool}
    {k₁ k₂ : List Bool} {d : ℕ} {root : List Bool} {i : ℕ} {leaf : List Bool}
    {path : List (List Bool)} (h : H₁ k₁ = H₂ k₂) :
    merkleVerify H₁ k₁ d root i leaf path = merkleVerify H₂ k₂ d root i leaf path := by
  unfold merkleVerify merkleRootOfPath merkleInputs merkleInputsStep
  rw [h]

private theorem kilianVerify_congr_hash {H₁ H₂ : List Bool → List Bool → List Bool}
    {k₁ k₂ : List Bool} (V : PCPVerifier α) (x : α) (root : List Bool)
    (ρs : List (List Bool)) (resp : KilianResponse) (h : H₁ k₁ = H₂ k₂) :
    kilianVerify H₁ V k₁ x root ρs resp = kilianVerify H₂ V k₂ x root ρs resp := by
  unfold kilianVerify kilianCheck MerkleOpening.verify
  simp only [merkleVerify_congr_hash h]

/-- Non-canonical raw proofs (distinct from `encMicaliProof (micaliProofDecoder.decode rawProof)`)
are always rejected by `micaliVerifyRawBoundedPure`. -/
theorem micaliVerifyRawBoundedPure_eq_false_of_ne_enc
    (hTree : List Bool → List Bool) (hFS : α × List Bool → List (List Bool))
    (V : PCPVerifier α) {σ m : ℕ} {x : α} {rawProof : List Bool}
    (hne : encMicaliProof (micaliProofDecoder.decode rawProof) ≠ rawProof) :
    micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof = false := by
  have hne' : encProd encBits encKilianResponse (kilianProverMsgDecoder.decode rawProof) ≠
      rawProof := by
    simpa only [encMicaliProof_apply, micaliProofDecoder, Decoder.map, kilianProverMsgDecoder]
      using hne
  simp [micaliVerifyRawBoundedPure,
    kilianVerifyRawBounded_eq_false_of_ne_enc (fun _ => hTree) V hne']

/-- On any encoded `prf : MicaliProof` with exact root width `prf.root.length = σ`, whenever
`hFS (x, prf.root)` returns `m` valid `V.coins x`-bit challenges, `micaliVerifyRawBoundedPure`
agrees unconditionally with `micaliVerifyPure`. -/
theorem micaliVerifyRawBoundedPure_enc_eq_of_root_eq
    (hTree : List Bool → List Bool) (hFS : α × List Bool → List (List Bool))
    (V : PCPVerifier α) {σ m : ℕ} {x : α} (prf : MicaliProof)
    (hroot : prf.root.length = σ)
    (hm : (hFS (x, prf.root)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, prf.root), ρ.length = V.coins x) :
    micaliVerifyRawBoundedPure hTree hFS V σ m x (encMicaliProof prf) =
      micaliVerifyPure hTree hFS V x prf := by
  have hch : ((hFS (x, prf.root)).length == m &&
      (hFS (x, prf.root)).all fun ρ => ρ.length == V.coins x) = true := by
    simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using ⟨hm, hρs⟩
  have hk := kilianVerifyRawBounded_enc_eq_of_root_le (fun _ => hTree) V
    ⟨List.replicate σ false, x, hFS (x, prf.root)⟩ prf.root prf.response
    (by simpa [List.length_replicate] using hroot.le)
  rw [micaliVerifyRawBoundedPure, micaliVerifyPure, undelimit_take_encMicaliProof prf hroot.le,
    micaliHasRootPrefix_encMicaliProof prf hroot, encMicaliProof_apply]
  dsimp only
  rw [hk]
  simp only [hch, Bool.true_and]
  exact kilianVerify_congr_hash V x prf.root (hFS (x, prf.root)) prf.response rfl

/-- Honest completeness for `micaliVerifyRawBoundedPure`. -/
theorem micaliVerifyRawBoundedPure_micaliProvePure_eq_true
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ m : ℕ} (hlen : ∀ y, (hTree y).length = σ) {x : α}
    {table : List Bool} (htable : V.tableVerifier (x, table) = true)
    (hm : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x) :
    micaliVerifyRawBoundedPure hTree hFS V σ m x
      (encMicaliProof (micaliProvePure hTree hFS V x table)) = true := by
  have hroot : (micaliProvePure hTree hFS V x table).root.length = σ := by
    simpa [micaliProvePure, kilianCommit] using length_merkleRoot (H := fun _ => hTree) hlen _
  rw [micaliVerifyRawBoundedPure_enc_eq_of_root_eq hTree hFS V _ hroot hm hρs]
  exact micaliVerifyPure_micaliProvePure_eq_true hlen htable hρs

/-- Framed wire length bound for `micaliProvePure`: under any `σ`-bit Merkle hash and `m`
`V.coins x`-bit Fiat-Shamir challenges for a `d`-query PCP verifier `V`, the encoded proof
`encMicaliProof (micaliProvePure hTree hFS V x table)` fits within `micaliMaxProofCap V σ m d x`. -/
theorem length_encMicaliProof_micaliProvePure_le_maxProofCap
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ m d : ℕ} (hlen : ∀ y, (hTree y).length = σ) {x : α}
    {table : List Bool}
    (hm : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x)
    (hq : ∀ ρ : List Bool, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    (encMicaliProof (micaliProvePure hTree hFS V x table)).length ≤
      micaliMaxProofCap V σ m d x := by
  have hroot : (kilianCommit (fun _ => hTree) V [] x table).length = σ := by
    simpa [kilianCommit] using length_merkleRoot (H := fun _ => hTree) hlen _
  have hopen (ρ : List Bool) (o : MerkleOpening Bool)
      (ho : o ∈ kilianOpen (fun _ => hTree) V [] x table ρ) :
      (encKilianOpening o).length ≤ kilianOpeningEncBound σ (kilianDepth V x) := by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ho
    have hpath := length_encList_le encBits
      (merklePath (fun _ => hTree) [] (kilianLeaves (kilianTable V x table))
        (kilianPosition V x a))
      (b := σ) fun s hs => by
        rw [merklePath_eq] at hs
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
        rw [List.getD_eq_getElem?_getD]
        cases h : (merkleLevel (fun _ => hTree) [] (kilianLeaves (kilianTable V x table)) t)[
            merkleSibling (kilianPosition V x a / 2 ^ t)]? with
        | none => simp
        | some y =>
          exact (length_of_mem_merkleLevel (H := fun _ => hTree) hlen (List.mem_of_getElem? h)).le
    rw [length_merklePath] at hpath
    have hkl : (kilianLeaves (kilianTable V x table)).length = (V.queryTable x).length := by
      simp [kilianLeaves]
    rw [hkl] at hpath
    simp only [encKilianOpening_apply, length_encProd, encBool_apply, List.length_singleton,
      kilianOpeningEncBound, kilianDepth]
    omega
  have hresp :
      (encKilianResponse
          (kilianRespond (fun _ => hTree) V [] x table
            (hFS (x, kilianCommit (fun _ => hTree) V [] x table)))).length ≤
        m * (2 * (d * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1)) + 1) := by
    refine (length_encList_le _ _
      (b := d * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1)) fun ans hans => ?_).trans
      (by simp [kilianRespond, hm])
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hans
    refine (length_encList_le _ _ (hopen ρ)).trans ?_
    simpa only [kilianOpen, List.length_map] using Nat.mul_le_mul_right _ (hq ρ (hρs ρ hρ))
  simp only [encMicaliProof_apply, encProd_apply, encBits_apply, List.length_append,
    length_delimit, micaliProvePure, hroot, micaliMaxProofCap]
  omega

/-- **Polylogarithmic framed wire size of honest Micali proofs**: for a verifier with at most
`c * (log₂ |enc x| + 1)` random bits and at most `d` queries per random string, the framed wire
encoding `encMicaliProof (micaliProvePure hTree hFS V x table)` has length at most
`(3 + 2 * d * (7 + 4 * c + 4 * Nat.clog 2 d)) * (σ + m + 1) ^ 2 * (Nat.log 2 |enc x| + 1)`. -/
theorem length_encMicaliProof_micaliProvePure_le_log {enc : α ↪ List Bool} {c : ℕ}
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ m d : ℕ} (hlen : ∀ y, (hTree y).length = σ) {x : α}
    {table : List Bool}
    (hm : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x)
    (hq : ∀ ρ : List Bool, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (hcoins : V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) :
    (encMicaliProof (micaliProvePure hTree hFS V x table)).length ≤
      (3 + 2 * d * (7 + 4 * c + 4 * Nat.clog 2 d)) * (σ + m + 1) ^ 2 *
        (Nat.log 2 (enc x).length + 1) := by
  set ℓ := Nat.log 2 (enc x).length + 1
  set L := Nat.clog 2 d
  set S := σ + m + 1
  have hℓ : 1 ≤ ℓ := Nat.le_add_left 1 _
  have hS : 1 ≤ S := by omega
  have hdepth : kilianDepth V x ≤ c * ℓ + L :=
    (kilianDepth_le hq).trans (Nat.add_le_add_right hcoins L)
  have hopen : 2 * kilianOpeningEncBound σ (kilianDepth V x) + 1 ≤
      (7 + 4 * c + 4 * L) * S * ℓ := by
    have h1 : kilianOpeningEncBound σ (kilianDepth V x) ≤ 3 + (c * ℓ + L) * (2 * S) := by
      unfold kilianOpeningEncBound
      have h2σ : 2 * σ + 1 ≤ 2 * S := by omega
      exact Nat.add_le_add_left (Nat.mul_le_mul hdepth h2σ) 3
    have h3 : 7 ≤ 7 * S * ℓ := by nlinarith
    have hL : 2 * (L * (2 * S)) ≤ 4 * L * S * ℓ := by
      calc 2 * (L * (2 * S)) = 4 * L * S * 1 := by ring
        _ ≤ 4 * L * S * ℓ := Nat.mul_le_mul_left _ hℓ
    have hc : 2 * (c * ℓ * (2 * S)) = 4 * c * S * ℓ := by ring
    nlinarith
  have hcap : micaliMaxProofCap V σ m d x ≤
      (3 + 2 * d * (7 + 4 * c + 4 * L)) * S ^ 2 * ℓ := by
    unfold micaliMaxProofCap
    have hS2 : S ≤ S ^ 2 * ℓ := by
      calc S = S * 1 * 1 := by ring
        _ ≤ S * S * ℓ := Nat.mul_le_mul (Nat.mul_le_mul_left S hS) hℓ
        _ = S ^ 2 * ℓ := by ring
    have h2σ : 2 * σ + 1 ≤ 2 * S ^ 2 * ℓ := by
      calc 2 * σ + 1 ≤ 2 * S := by omega
        _ ≤ 2 * (S ^ 2 * ℓ) := Nat.mul_le_mul_left 2 hS2
        _ = 2 * S ^ 2 * ℓ := by ring
    have hm1 : m ≤ S ^ 2 * ℓ := by omega
    have hmS : m * S ≤ S ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right S (by omega)
    have hinner : m * (2 * (d * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1))) ≤
        2 * d * (7 + 4 * c + 4 * L) * S ^ 2 * ℓ := by
      have hmul := Nat.mul_le_mul_left (m * (2 * d)) hopen
      have hmul2 : m * (2 * d) * ((7 + 4 * c + 4 * L) * S * ℓ) ≤
          2 * d * (7 + 4 * c + 4 * L) * S ^ 2 * ℓ := by
        calc m * (2 * d) * ((7 + 4 * c + 4 * L) * S * ℓ)
            = 2 * d * (7 + 4 * c + 4 * L) * (m * S) * ℓ := by ring
          _ ≤ 2 * d * (7 + 4 * c + 4 * L) * S ^ 2 * ℓ := by gcongr
      exact (by linarith : m * (2 * (d * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1))) =
        m * (2 * d) * (2 * kilianOpeningEncBound σ (kilianDepth V x) + 1)) ▸ hmul.trans hmul2
    nlinarith
  exact (length_encMicaliProof_micaliProvePure_le_maxProofCap hlen hm hρs hq).trans hcap

end PureBoundedVerifier

section PureMachineComplexity

variable {α : Type} {enc : α ↪ List Bool}

private theorem computableInPolyTime_kilianDepth {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime (kilianDepth V) enc encUnary :=
  (ComputableInPolyTime.unary_clog_const 2).comp
    ((ComputableInPolyTime.length_list encNat).comp (PCPVerifier.isPolyTime_queryTable hV hcoins))

private theorem computableInPolyTime_micaliHasRootPrefix :
    ComputableInPolyTime (fun p : ℕ × List Bool => micaliHasRootPrefix p.1 p.2)
      (encProd encUnary encBits) encBool := by
  realize_ppt [micaliHasRootPrefix]

theorem computableInPolyTime_micaliMaxProofCap
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c d : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime
      (fun inp : MicaliRawInput α => micaliMaxProofCap V inp.sigma inp.reps d inp.stmt)
      (encMicaliRawInput enc) encUnary := by
  have hdepth := computableInPolyTime_kilianDepth (enc := enc) hV hcoins
  realize_ppt [micaliMaxProofCap, kilianOpeningEncBound]

private theorem kilianVerifyRawBounded_congr_key {H₁ H₂ : List Bool → List Bool → List Bool}
    (V : PCPVerifier α) (ch : KilianChallengeInput α) (rawProver : List Bool)
    (h : H₁ ch.key = H₂ ch.key) :
    kilianVerifyRawBounded H₁ V ch rawProver = kilianVerifyRawBounded H₂ V ch rawProver := by
  unfold kilianVerifyRawBounded
  dsimp only
  rw [kilianVerify_congr_hash V ch.stmt _ ch.challenges _ h]

theorem computableInPolyTime_micaliVerifyRawBoundedPure
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ c : ℕ}
    (hlen : ∀ y, (hTree y).length = σ)
    (hTreePoly : ComputableInPolyTime hTree encBits encBits)
    (hFSPoly : ComputableInPolyTime hFS (encProd enc encBits) (encList encBits))
    (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime
      (fun p : (ℕ × α) × List Bool =>
        let (pars, rawProof) := p
        let (m, x) := pars
        micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof)
      (encMicaliPureVerifierInput enc) encBool := by
  obtain ⟨H', hH'_len, hH'_poly, hH'_eq⟩ := exists_keyedHash_of_unkeyed hlen hTreePoly
  have hhas := computableInPolyTime_micaliHasRootPrefix
  have heq :
      (fun p : (ℕ × α) × List Bool =>
        let (pars, rawProof) := p
        let (m, x) := pars
        micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof) =
      fun p : (ℕ × α) × List Bool =>
        let root := undelimit (p.2.take (2 * σ + 1))
        let ρs := hFS (p.1.2, root)
        (micaliHasRootPrefix σ p.2 &&
          (ρs.length == p.1.1 && ρs.all fun ρ => ρ.length == V.coins p.1.2)) &&
        kilianVerifyRawBounded H' V ⟨List.replicate σ false, p.1.2, ρs⟩ p.2 := by
    funext ⟨⟨m, x⟩, rawProof⟩
    unfold micaliVerifyRawBoundedPure
    dsimp only
    congr 1
    exact kilianVerifyRawBounded_congr_key V _ rawProof hH'_eq.symm
  rw [heq]
  realize_ppt

/-- **Worst-case pure Micali verifier runtime and space on ALL unbounded raw proofs**: for any
polynomial-time fixed-digest hash `hTree` (`σ`-bit outputs), Fiat–Shamir oracle `hFS`, and PCP
verifier `V`, there is one fixed binary `MultiTapeTM` computing `micaliVerifyRawBoundedPure` whose
runtime and space are bounded polynomially in `m + |enc x|` uniformly over **every** `rawProof`
(including exponentially oversized or arbitrarily malformed proof strings). -/
theorem computableInTimeAndSpace_micaliVerifyRawBoundedPure_of_params
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ c d : ℕ}
    (hlen : ∀ y, (hTree y).length = σ)
    (hTreePoly : ComputableInPolyTime hTree encBits encBits)
    (hFSPoly : ComputableInPolyTime hFS (encProd enc encBits) (encList encBits))
    (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State)
      (t s tBound sBound : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      PolynomiallyBounded tBound ∧ PolynomiallyBounded sBound ∧
      tm.ComputesFunInTimeAndSpace (encMicaliPureVerifierInput enc) encBool
        (fun p =>
          let (pars, rawProof) := p
          let (m, x) := pars
          micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof)
        (fun p => t (encProd encUnary enc p.1).length)
        (fun p => s (encProd encUnary enc p.1).length) ∧
      (∀ (m : ℕ) (x : α) (rawProof : List Bool),
        tm.ComputesInTimeAndSpace
          (encMicaliPureVerifierInput enc ((m, x), rawProof))
          (encBool (micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof))
          (tBound (m + (enc x).length))
          (sBound (m + (enc x).length))) := by
  have hcap : ComputableInPolyTime
      (fun p : ℕ × α => micaliMaxProofCap V σ p.1 d p.2) (encProd encUnary enc) encUnary :=
    (computableInPolyTime_micaliMaxProofCap (enc := enc) hV (d := d) hcoins).comp
      (show ComputableInPolyTime (fun p : ℕ × α => MicaliRawInput.mk σ p.1 p.2)
          (encProd encUnary enc) (encMicaliRawInput enc) by fun_prop)
  obtain ⟨k, State, hfin, tm, t, s, ht_pb, hs_pb, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix hcap
      (computableInPolyTime_micaliVerifyRawBoundedPure hlen hTreePoly hFSPoly hV hcoins)
      (fun ⟨m, x⟩ rawProof => micaliVerifyRawBoundedPure_take_eq hTree hFS V hq x rawProof)
  obtain ⟨ct, dt, htle⟩ := polynomiallyBounded_iff_le.mp ht_pb
  obtain ⟨cs, ds, hsle⟩ := polynomiallyBounded_iff_le.mp hs_pb
  refine ⟨k, State, hfin, tm, t, s,
    fun u => ct * (2 * u + 2) ^ dt, fun u => cs * (2 * u + 2) ^ ds, ht_pb, hs_pb,
    by fun_prop,
    by fun_prop, htm, fun m x rawProof => ?_⟩
  have hlen_in : (encProd encUnary enc (m, x)).length + 1 ≤ 2 * (m + (enc x).length) + 2 := by
    enc_len
  have hp := htm ((m, x), rawProof)
  exact ⟨hp.1,
    hp.2.1.mono ((htle _).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hlen_in dt))),
    hp.2.2.mono ((hsle _).trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hlen_in ds)))⟩

end PureMachineComplexity

section NativeROMVerifier

variable {α : Type}

/-- Native two-channel Micali bounded-prefix verifier program over `MicaliSpec α`.
Checks `micaliHasRootPrefix` before issuing the single Fiat–Shamir query `(x, root)`, validates
the received challenge lengths, raw proof cap, canonical `encMicaliProof` re-encoding, and opening
lengths before issuing any Merkle queries, and delegates to `kilianVerifyProg`. -/
def micaliVerifyRawBounded (V : PCPVerifier α) (σ m : ℕ) (x : α)
    (rawProof : List Bool) : OracleComp (MicaliSpec α) Bool := do
  if !micaliHasRootPrefix σ rawProof then
    return false
  let root := undelimit (rawProof.take (2 * σ + 1))
  let ρs ← OracleComp.liftRight (spec₁ := MerkleHashSpec)
    (OracleComp.query (spec := MicaliFSSpec α) (x, root))
  if !(ρs.length == m && ρs.all fun ρ => ρ.length == V.coins x) then
    return false
  if rawProof.length > kilianRawProverCap V (List.replicate σ false) x ρs then
    return false
  let prf := micaliProofDecoder.decode rawProof
  if !(encMicaliProof prf == rawProof) then
    return false
  if !kilianStructValid V x root ρs prf.response then
    return false
  OracleComp.liftLeft (spec₂ := MicaliFSSpec α) (kilianVerifyProg V x root ρs prf.response)

theorem evalPure_micaliVerifyRawBounded (hTree : List Bool → List Bool)
    (hFS : α × List Bool → List (List Bool)) (V : PCPVerifier α) (σ m : ℕ) (x : α)
    (rawProof : List Bool) :
    OracleComp.evalPure (micaliOracle hTree hFS)
        (micaliVerifyRawBounded V σ m x rawProof) =
      micaliVerifyRawBoundedPure hTree hFS V σ m x rawProof := by
  unfold micaliVerifyRawBounded micaliVerifyRawBoundedPure
  dsimp only
  by_cases hhas : micaliHasRootPrefix σ rawProof = true
  · obtain ⟨_, _, hunf⟩ := undelimit_take_of_micaliHasRootPrefix hhas
    have hdec : kilianProverMsgDecoder.decode rawProof =
        (undelimit (rawProof.take (2 * σ + 1)), (micaliProofDecoder.decode rawProof).response) := by
      simp [micaliProofDecoder, Decoder.map, kilianProverMsgDecoder, Decoder.pair, Decoder.bits,
        hunf]
    have henc : encProd encBits encKilianResponse
        (undelimit (rawProof.take (2 * σ + 1)), (micaliProofDecoder.decode rawProof).response) =
        encMicaliProof (micaliProofDecoder.decode rawProof) := by
      simp [encMicaliProof_apply, micaliProofDecoder, Decoder.map, Decoder.pair, Decoder.bits, hunf]
    simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleComp.evalPure_bind,
      OracleComp.evalPure_liftRight, OracleComp.evalPure_query]
    set root := undelimit (rawProof.take (2 * σ + 1))
    set ρs := hFS (x, root)
    by_cases hch : (ρs.length == m && ρs.all fun ρ => ρ.length == V.coins x) = true
    · simp only [hch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, gt_iff_lt]
      by_cases hgt : kilianRawProverCap V (List.replicate σ false) x ρs < rawProof.length
      · simp [hgt, kilianVerifyRawBounded, not_le_of_gt hgt]
      · simp only [hgt, ↓reduceIte, kilianVerifyRawBounded, not_lt.mp hgt, decide_true,
          Bool.true_and, hdec, henc]
        by_cases hcan : (encMicaliProof (micaliProofDecoder.decode rawProof) == rawProof) = true
        · simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          by_cases hst :
              kilianStructValid V x root ρs (micaliProofDecoder.decode rawProof).response = true
          · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              OracleComp.evalPure_liftLeft, evalPure_kilianVerifyProg]
            exact (kilianVerify_congr_hash V x root ρs _ rfl).symm
          · simp [Bool.eq_false_iff.mpr hst,
              Bool.eq_false_iff.mpr (mt kilianStructValid_of_kilianVerify hst)]
        · simp only [Bool.eq_false_iff.mpr hcan, Bool.not_false, ↓reduceIte, Bool.false_and,
            OracleComp.evalPure_pure]
    · simp [Bool.eq_false_iff.mpr hch]
  · simp [Bool.eq_false_iff.mpr hhas]

/-- When `rawProof` fails `micaliHasRootPrefix σ` (for instance, when its framed root does not have
exact width `σ`), `micaliVerifyRawBounded` rejects immediately with zero oracle queries. -/
theorem micaliVerifyRawBounded_eq_pure_false_of_not_rootPrefix (V : PCPVerifier α) (σ m : ℕ)
    (x : α) {rawProof : List Bool} (h : micaliHasRootPrefix σ rawProof = false) :
    micaliVerifyRawBounded V σ m x rawProof = pure false := by
  simp [micaliVerifyRawBounded, h]

/-- Under any stateful oracle handler, `micaliVerifyRawBounded` rejects every non-canonical raw
proof with output distribution `PMF.pure false`. -/
theorem map_fst_runWith_micaliVerifyRawBounded_of_ne_enc {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    (V : PCPVerifier α) (σ m : ℕ) (x : α) {rawProof : List Bool}
    (hne : encMicaliProof (micaliProofDecoder.decode rawProof) ≠ rawProof) (s : State) :
    (OracleComp.runWith oracle (micaliVerifyRawBounded V σ m x rawProof) s).map Prod.fst =
      PMF.pure false := by
  refine Game.succProbability_eq_zero_iff.mp <|
    Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [micaliVerifyRawBounded, beq_false_of_ne hne, Bool.not_false, ite_self,
    apply_ite (fun p => OracleComp.runWith oracle p s), OracleComp.runWith_bind,
    OracleComp.liftRight_query, OracleComp.runWith_query, OracleComp.runWith_pure] <;> rfl

private theorem isCostBounded_mapM_zip_bind_pure {ι β γ δ ε : Type} {spec : OracleSpec ι}
    {cost : ι → ℕ} {xs : List β} {ys : List γ} {f : β × γ → OracleComp spec δ}
    {g : List δ → ε} {k n : ℕ}
    (hlen : (xs.zip ys).length ≤ n)
    (hf : ∀ p ∈ xs.zip ys, OracleComp.IsCostBounded cost (f p) k) :
    OracleComp.IsCostBounded cost ((xs.zip ys).mapM f >>= fun r => pure (g r)) (n * k) :=
  (OracleComp.IsCostBounded.mapM hf).bind_pure.mono (Nat.mul_le_mul_right k hlen)

/-- `micaliVerifyRawBounded` issues at most `1` Fiat–Shamir oracle query on every `rawProof`. -/
theorem isCostBounded_micaliFSCost_micaliVerifyRawBounded (V : PCPVerifier α) (σ m : ℕ) (x : α)
    (rawProof : List Bool) :
    OracleComp.IsCostBounded micaliFSCost (micaliVerifyRawBounded V σ m x rawProof) 1 := by
  unfold micaliVerifyRawBounded
  split_ifs
  · exact .pure _ _
  · refine (OracleComp.IsCostBounded.query (spec := MicaliSpec α) (cost := micaliFSCost)
      (.inr _)).bind_zero_right fun ρs => ?_
    dsimp only
    split_ifs <;> try exact .pure _ _
    exact OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (cost := micaliFSCost)
      (fun _ => rfl) _

private theorem isQueryBounded_kilianVerifyProg_of_structValid {V : PCPVerifier α} {d : ℕ}
    {x : α} {root : List Bool} {ρs : List (List Bool)} {resp : KilianResponse}
    (hq : ∀ ρ ∈ ρs, (V.queries (x, ρ)).length ≤ d)
    (hvalid : kilianStructValid V x root ρs resp = true) :
    OracleComp.IsQueryBounded (kilianVerifyProg V x root ρs resp)
      (ρs.length * (d * (kilianDepth V x + 1))) := by
  simp only [kilianStructValid, kilianCheckStructValid, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hvalid
  refine isCostBounded_mapM_zip_bind_pure (by rw [List.length_zip, hvalid.1, min_self])
    fun ⟨ρ, answers⟩ hmem => ?_
  obtain ⟨⟨hlenA, -⟩, -⟩ := hvalid.2 (ρ, answers) hmem
  refine isCostBounded_mapM_zip_bind_pure (by
      rw [List.length_zip, hlenA, min_self]
      exact hq ρ (List.of_mem_zip hmem).1)
    fun ⟨a, o⟩ _ =>
      isQueryBounded_merkleVerifyProg (kilianDepth V x) root (kilianPosition V x a) [o.leaf] o.path

/-- `micaliVerifyRawBounded` issues at most `m * d * (kilianDepth V x + 1)` Merkle hash queries on
every raw input `rawProof` (even arbitrarily oversized or malformed inputs). -/
theorem isCostBounded_micaliMTCost_micaliVerifyRawBounded {V : PCPVerifier α} {σ m d : ℕ}
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (x : α) (rawProof : List Bool) :
    OracleComp.IsCostBounded micaliMTCost (micaliVerifyRawBounded V σ m x rawProof)
      (m * d * (kilianDepth V x + 1)) := by
  unfold micaliVerifyRawBounded
  split_ifs
  · exact .pure _ _
  · refine (OracleComp.IsCostBounded.query (spec := MicaliSpec α) (cost := micaliMTCost)
      (.inr _)).bind_zero_left fun ρs => ?_
    dsimp only
    split_ifs with hch _ _ hst <;> try exact OracleComp.IsCostBounded.pure _ _
    have hch' : ρs.length = m ∧ ∀ ρ ∈ ρs, ρ.length = V.coins x := by
      simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using hch
    have hkv := isQueryBounded_kilianVerifyProg_of_structValid
      (fun ρ hρ => hq x ρ (hch'.2 ρ hρ)) (by simpa using hst)
    rw [hch'.1, ← Nat.mul_assoc] at hkv
    exact hkv.liftLeft fun _ => le_rfl

end NativeROMVerifier

section FunctionOracleVerifier

/-- Finite operation tag for the native two-channel function-oracle Micali verifier. -/
inductive MicaliWordOp where
  | merkle : MicaliWordOp
  | fs : MicaliWordOp
  deriving DecidableEq, Repr, Inhabited

instance : Finite MicaliWordOp :=
  Finite.of_equiv Bool
    { toFun := fun b => if b then .fs else .merkle
      invFun := fun op => match op with | .merkle => false | .fs => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun op => by cases op <;> rfl }

section WordPrograms

variable {α : Type}

/-- Function-oracle step matching `merkleInputsStepProg`: maintains
`(ok, remainingPath, curIn, pos)` so every intermediate state fits within polynomial space and
`IsOraclePPTOn.iterateWith_spec` applies. Caps each `.merkle` reply at `σ + 1` bits and fails
closed (`ok := false`) on any short (`< σ`) or oversized (`> σ`) digest without issuing further
oracle queries. -/
def merkleWordStep (σ : ℕ) (state : Bool × List (List Bool) × List Bool × ℕ) :
    FunctionOracleComp MicaliWordOp (Bool × List (List Bool) × List Bool × ℕ) := do
  let (ok, rem, curIn, pos) := state
  if !ok then
    return (false, rem.tail, [], pos / 2)
  else
    let node ← List.take (σ + 1) <$> ProbOracleComp.query
      (spec := fun _ : MicaliWordOp × List Bool => List Bool) (.merkle, curIn)
    if node.length != σ then
      return (false, rem.tail, [], pos / 2)
    else
      let sib := rem.headD []
      let nextIn := if pos % 2 = 0 then encProd encBits encBits (node, sib)
        else encProd encBits encBits (sib, node)
      return (true, rem.tail, nextIn, pos / 2)

/-- Function-oracle Merkle verification matching `merkleVerifyProg` at exact digest width `σ`,
prevalidating `root.length = σ`, `path.length = depth`, `i < 2 ^ depth`, and every sibling width
`s.length = σ` before issuing any `.merkle` oracle queries, and rejecting any short (`< σ`) or
oversized (`> σ`) oracle digest without silent truncation. -/
def merkleVerifyWord (σ depth : ℕ) (root : List Bool) (i : ℕ) (leaf : List Bool)
    (path : List (List Bool)) : FunctionOracleComp MicaliWordOp Bool :=
  if root.length = σ ∧ path.length = depth ∧ i < 2 ^ depth ∧
      path.all (fun s => s.length == σ) then do
    let (ok, _, finalIn, _) ←
      OracleComp.iterate path.length (merkleWordStep σ) (true, path, leaf, i)
    if !ok then
      return false
    else
      let cand ← List.take (σ + 1) <$> ProbOracleComp.query
        (spec := fun _ : MicaliWordOp × List Bool => List Bool) (.merkle, finalIn)
      return cand == root
  else
    return false

/-- Function-oracle Kilian single-repetition verification, prevalidating exact root width `σ` and
`kilianCheckStructValid` before issuing any `.merkle` oracle queries. -/
def kilianCheckWord (V : PCPVerifier α) (σ : ℕ) (x : α) (root ρ : List Bool)
    (answers : List (MerkleOpening Bool)) : FunctionOracleComp MicaliWordOp Bool :=
  if root.length == σ && kilianCheckStructValid V x root ρ answers then do
    let queries := V.queries (x, ρ)
    let depth := kilianDepth V x
    let checks ← (queries.zip answers).mapM fun (a, o) =>
      merkleVerifyWord σ depth root (kilianPosition V x a) [o.leaf] o.path
    return checks.all id && V.verdict ⟨x, ρ, answers.map MerkleOpening.leaf⟩
  else
    return false

/-- Function-oracle Kilian multi-repetition verification, prevalidating exact root width `σ` and
`kilianStructValid` before issuing any `.merkle` oracle queries. -/
def kilianVerifyWord (V : PCPVerifier α) (σ : ℕ) (x : α) (root : List Bool)
    (ρs : List (List Bool)) (resp : KilianResponse) : FunctionOracleComp MicaliWordOp Bool :=
  if root.length == σ && kilianStructValid V x root ρs resp then do
    let checks ← (ρs.zip resp).mapM fun (ρ, answers) =>
      kilianCheckWord V σ x root ρ answers
    return checks.all id
  else
    return false

/-- `merkleVerifyWord` fails closed to `pure false` with zero oracle queries whenever root width,
path length, leaf index, or any sibling width fails prevalidation. -/
theorem merkleVerifyWord_eq_pure_false_of_invalid {σ depth : ℕ} {root : List Bool} {i : ℕ}
    {leaf : List Bool} {path : List (List Bool)}
    (h : ¬ (root.length = σ ∧ path.length = depth ∧ i < 2 ^ depth ∧
      path.all (fun s => s.length == σ) = true)) :
    merkleVerifyWord σ depth root i leaf path = pure false := by
  rw [merkleVerifyWord, ite_eq_right fun hg => (h hg).elim]

/-- `kilianCheckWord` fails closed to `pure false` with zero oracle queries whenever root width or
single-repetition structural prevalidation fails. -/
theorem kilianCheckWord_eq_pure_false_of_invalid (V : PCPVerifier α) {σ : ℕ} {x : α}
    {root ρ : List Bool} {answers : List (MerkleOpening Bool)}
    (h : (root.length == σ && kilianCheckStructValid V x root ρ answers) = false) :
    kilianCheckWord V σ x root ρ answers = pure false := by
  simp [kilianCheckWord, h]

/-- `kilianVerifyWord` fails closed to `pure false` with zero oracle queries whenever root width or
multi-repetition structural prevalidation fails. -/
theorem kilianVerifyWord_eq_pure_false_of_invalid (V : PCPVerifier α) {σ : ℕ} {x : α}
    {root : List Bool} {ρs : List (List Bool)} {resp : KilianResponse}
    (h : (root.length == σ && kilianStructValid V x root ρs resp) = false) :
    kilianVerifyWord V σ x root ρs resp = pure false := by
  simp [kilianVerifyWord, h]

/-- Core native function-oracle Micali verifier taking explicit `((σ, m, x), rawProof)` and capping
both the `.fs` challenge reply at `micaliFSReplyCap enc c m x + 1` and every `.merkle` digest
reply at `σ + 1`. Rejecting whenever `fsWord.length > micaliFSReplyCap enc c m x` or any `.merkle`
reply differs in length from `σ` guarantees no malformed oracle reply is silently corrupted by
prefix truncation. -/
def micaliVerifyRawWordCore (V : PCPVerifier α) (enc : α ↪ List Bool) (c : ℕ)
    (input : MicaliRawInput α × List Bool) : FunctionOracleComp MicaliWordOp Bool := do
  let (inp, rawProof) := input
  if !micaliHasRootPrefix inp.sigma rawProof then
    return false
  let root := undelimit (rawProof.take (2 * inp.sigma + 1))
  let fsCap := micaliFSReplyCap enc c inp.reps inp.stmt
  let fsWord ← List.take (fsCap + 1) <$> ProbOracleComp.query
    (spec := fun _ : MicaliWordOp × List Bool => List Bool)
    (.fs, encProd enc encBits (inp.stmt, root))
  if fsWord.length > fsCap then
    return false
  let ρs := (Decoder.list Decoder.bits).decode fsWord
  if !(ρs.length == inp.reps && ρs.all fun ρ => ρ.length == V.coins inp.stmt) then
    return false
  if rawProof.length > kilianRawProverCap V (List.replicate inp.sigma false) inp.stmt ρs then
    return false
  let prf := micaliProofDecoder.decode rawProof
  if !(encMicaliProof prf == rawProof) then
    return false
  if !kilianStructValid V inp.stmt root ρs prf.response then
    return false
  kilianVerifyWord V inp.sigma inp.stmt root ρs prf.response

/-- Bounded-prefix wrapper around `micaliVerifyRawWordCore` that truncates `rawProof` to
`micaliMaxProofCap V inp.sigma inp.reps d inp.stmt + 1` bits first, achieving worst-case halting
oracle runtime polynomial in `σ + m + |enc x|` uniformly over **all** arbitrary unbounded
`rawProof`. -/
def micaliVerifyRawWord (V : PCPVerifier α) (enc : α ↪ List Bool) (c d : ℕ)
    (input : MicaliRawInput α × List Bool) : FunctionOracleComp MicaliWordOp Bool :=
  let (inp, rawProof) := input
  micaliVerifyRawWordCore V enc c
    (inp, rawProof.take (micaliMaxProofCap V inp.sigma inp.reps d inp.stmt + 1))

/-- When `rawProof` fails `micaliHasRootPrefix inp.sigma` (including any root of width `≠ σ`),
`micaliVerifyRawWord` fails closed to `pure false` with zero Fiat-Shamir or Merkle queries. -/
theorem micaliVerifyRawWord_eq_pure_false_of_not_rootPrefix (V : PCPVerifier α)
    (enc : α ↪ List Bool) (c d : ℕ) (inp : MicaliRawInput α) {rawProof : List Bool}
    (h : micaliHasRootPrefix inp.sigma rawProof = false) :
    micaliVerifyRawWord V enc c d (inp, rawProof) = pure false := by
  have hcap : 2 * inp.sigma + 1 ≤ micaliMaxProofCap V inp.sigma inp.reps d inp.stmt + 1 :=
    Nat.le_succ_of_le (Nat.le_add_right _ _)
  have hpfx : (rawProof.take (micaliMaxProofCap V inp.sigma inp.reps d inp.stmt + 1)).take
      (2 * inp.sigma + 1) = rawProof.take (2 * inp.sigma + 1) := by
    rw [List.take_take, Nat.min_eq_left hcap]
  have hhas : micaliHasRootPrefix inp.sigma
      (rawProof.take (micaliMaxProofCap V inp.sigma inp.reps d inp.stmt + 1)) = false := by
    simpa only [micaliHasRootPrefix, hpfx] using h
  simp [micaliVerifyRawWord, micaliVerifyRawWordCore, hhas]

/-- Under any stateful word handler, `micaliVerifyRawWordCore` rejects every non-canonical raw
proof with output distribution `PMF.pure false`. -/
theorem map_fst_runWith_micaliVerifyRawWordCore_of_ne_enc {State : Type}
    (woracle : MicaliWordOp × List Bool → StateT State PMF (List Bool))
    (V : PCPVerifier α) (enc : α ↪ List Bool) (c : ℕ) (inp : MicaliRawInput α)
    {rawProof : List Bool}
    (hne : encMicaliProof (micaliProofDecoder.decode rawProof) ≠ rawProof) (s : State) :
    (ProbOracleComp.runWith woracle
        (micaliVerifyRawWordCore V enc c (inp, rawProof)) s).map Prod.fst =
      PMF.pure false := by
  refine Game.succProbability_eq_zero_iff.mp <|
    Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [micaliVerifyRawWordCore, beq_false_of_ne hne, Bool.not_false, ite_self,
    apply_ite (fun p => ProbOracleComp.runWith woracle p s), runWith_norm] <;> rfl

/-- Under any stateful word handler and PCP query bound `d`, `micaliVerifyRawWord` rejects every
non-canonical raw proof (both within and above `micaliMaxProofCap`) with output distribution
`PMF.pure false`. -/
theorem map_fst_runWith_micaliVerifyRawWord_of_ne_enc {State : Type}
    (woracle : MicaliWordOp × List Bool → StateT State PMF (List Bool))
    {V : PCPVerifier α} (enc : α ↪ List Bool) {c d : ℕ}
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (inp : MicaliRawInput α) {rawProof : List Bool}
    (hne : encMicaliProof (micaliProofDecoder.decode rawProof) ≠ rawProof) (s : State) :
    (ProbOracleComp.runWith woracle
        (micaliVerifyRawWord V enc c d (inp, rawProof)) s).map Prod.fst =
      PMF.pure false := by
  dsimp only [micaliVerifyRawWord]
  set maxCap := micaliMaxProofCap V inp.sigma inp.reps d inp.stmt
  by_cases hle : rawProof.length ≤ maxCap
  · rw [List.take_of_length_le (hle.trans (Nat.le_succ maxCap))]
    exact map_fst_runWith_micaliVerifyRawWordCore_of_ne_enc woracle V enc c inp hne s
  · have hgt : maxCap < (rawProof.take (maxCap + 1)).length := by
      rw [List.length_take]
      omega
    refine Game.succProbability_eq_zero_iff.mp <|
      Game.succProbability_eq_zero_of_support fun b hb => ?_
    supp_cases hb [micaliVerifyRawWordCore,
      apply_ite (fun p => ProbOracleComp.runWith woracle p s), runWith_norm] with
      ⟨_, ⟨_, rfl, _⟩ | ⟨_, _, ⟨⟨w, s₁⟩, _, rfl⟩, hb⟩, rfl⟩
    · rfl
    · dsimp only [Prod.map_apply, id_eq] at hb
      split_ifs at hb with _ hch hraw
      any_goals exact congrArg Prod.fst (by simpa using hb)
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hch
      exact (hraw (lt_of_le_of_lt (kilianRawProverCap_le_micaliMaxProofCap V (σ := inp.sigma)
        hch.1 fun ρ hρ => hq inp.stmt ρ (hch.2 ρ hρ)) hgt)).elim

/-! #### Word-oracle honest prover over `MicaliWordOp` -/

/-- Query `.merkle` on `msg`, keeping at most `σ` bits and zero-padding short replies to exact
width `σ`. -/
def merkleHashWord (σ : ℕ) (msg : List Bool) :
    FunctionOracleComp MicaliWordOp (List Bool) := do
  let raw ← List.take σ <$> ProbOracleComp.query
    (spec := fun _ : MicaliWordOp × List Bool => List Bool) (.merkle, msg)
  return raw ++ List.replicate (σ - raw.length) false

/-- Word-oracle Merkle leaf layer matching `merkleLeafLevelProg` with exact `σ`-bit digests. -/
def merkleLeafLevelWord (σ : ℕ) (leaves : List (List Bool)) :
    FunctionOracleComp MicaliWordOp (List (List Bool)) :=
  (List.range (2 ^ Nat.clog 2 leaves.length)).mapM fun i =>
    merkleHashWord σ (leaves.getD i [])

/-- Word-oracle Merkle parent layer matching `merkleParentsProg` with exact `σ`-bit digests. -/
def merkleParentsWord (σ : ℕ) (level : List (List Bool)) :
    FunctionOracleComp MicaliWordOp (List (List Bool)) :=
  (List.range (level.length / 2)).mapM fun i =>
    merkleHashWord σ (encProd encBits encBits (level.getD (2 * i) [], level.getD (2 * i + 1) []))

/-- Word-oracle Merkle root matching `merkleRootProg` with exact `σ`-bit digests. -/
def merkleRootWord (σ : ℕ) (leaves : List (List Bool)) :
    FunctionOracleComp MicaliWordOp (List Bool) := do
  let level0 ← merkleLeafLevelWord σ leaves
  let top ← OracleComp.iterate (Nat.clog 2 leaves.length) (merkleParentsWord σ) level0
  return top.headD []

/-- One step of word-oracle Merkle path extraction matching `merklePathStepProg`. -/
def merklePathStepWord (σ : ℕ) (state : List (List Bool) × ℕ × List (List Bool)) :
    FunctionOracleComp MicaliWordOp (List (List Bool) × ℕ × List (List Bool)) := do
  let (level, pos, path) := state
  let parents ← merkleParentsWord σ level
  return (parents, pos / 2, path ++ [level.getD (merkleSibling pos) []])

/-- Word-oracle Merkle authentication path matching `merklePathProg` with exact `σ`-bit digests. -/
def merklePathWord (σ : ℕ) (leaves : List (List Bool)) (i : ℕ) :
    FunctionOracleComp MicaliWordOp (List (List Bool)) := do
  let level0 ← merkleLeafLevelWord σ leaves
  let (_, _, path) ←
    OracleComp.iterate (Nat.clog 2 leaves.length) (merklePathStepWord σ) (level0, i, [])
  return path

/-- Word-oracle Kilian single-repetition honest opening matching `kilianOpenProg`. -/
def kilianOpenWord (V : PCPVerifier α) (σ : ℕ) (x : α) (table ρ : List Bool) :
    FunctionOracleComp MicaliWordOp (List (MerkleOpening Bool)) :=
  let t := kilianTable V x table
  let leaves := kilianLeaves t
  (V.queries (x, ρ)).mapM fun a => do
    let i := kilianPosition V x a
    let path ← merklePathWord σ leaves i
    return ⟨t.getD i false, path⟩

/-- Word-oracle Kilian multi-repetition honest response matching `kilianRespondProg`. -/
def kilianRespondWord (V : PCPVerifier α) (σ : ℕ) (x : α) (table : List Bool)
    (ρs : List (List Bool)) : FunctionOracleComp MicaliWordOp KilianResponse :=
  ρs.mapM (kilianOpenWord V σ x table)

/-- Bounded-reply word-oracle honest Micali prover over `MicaliWordOp`: commits with a depth-clog
Merkle root, queries `.fs` reading at most `micaliFSReplyCap enc c inp.reps inp.stmt` bits, clamps
the decoded challenge list to `inp.reps` strings of `V.coins inp.stmt` bits, and opens all queried
positions with exact `σ`-bit sibling paths. -/
def micaliProveWord (V : PCPVerifier α) (enc : α ↪ List Bool) (c : ℕ)
    (input : MicaliRawInput α × List Bool) : FunctionOracleComp MicaliWordOp MicaliProof := do
  let (inp, table) := input
  let leaves := kilianLeaves (kilianTable V inp.stmt table)
  let root ← merkleRootWord inp.sigma leaves
  let fsCap := micaliFSReplyCap enc c inp.reps inp.stmt
  let fsWord ← List.take fsCap <$> ProbOracleComp.query
    (spec := fun _ : MicaliWordOp × List Bool => List Bool)
    (.fs, encProd enc encBits (inp.stmt, root))
  let rawρs := (Decoder.list Decoder.bits).decode fsWord
  let ρs := (rawρs.take inp.reps ++ List.replicate (inp.reps - rawρs.length) []).map
    fun (ρ : List Bool) =>
      ρ.take (V.coins inp.stmt) ++ List.replicate (V.coins inp.stmt - ρ.length) false
  let response ← kilianRespondWord V inp.sigma inp.stmt table ρs
  return ⟨root, response⟩

end WordPrograms

section WordBisimulation

variable {α : Type}

/-- Classical `OracleCodec` embedding `MicaliSpec α` into `MicaliWordOp × List Bool` using
`encProd enc encBits` for Fiat–Shamir queries `(x, root)`. -/
noncomputable def micaliWordCodec (enc : α ↪ List Bool) :
    OracleCodec MicaliWordOp (List Bool ⊕ (α × List Bool)) (MicaliSpec α) where
  encodeQuery q := match q with | .inl w => (.merkle, w) | .inr xr => (.fs, encProd enc encBits xr)
  decodeQuery req :=
    letI := Classical.propDecidable
    match req.1 with
    | .merkle => some (.inl req.2)
    | .fs =>
      if h : ∃ xr : α × List Bool, encProd enc encBits xr = req.2 then
        some (.inr (Classical.choose h))
      else none
  decodeQuery_eq_some_iff req q := by
    let this := Classical.propDecidable
    rcases req with ⟨op, w⟩
    rcases op with _ | _
    · rcases q with u | xr
      · simp [eq_comm]
      · simp
    · rcases q with u | xr
      · simp only
        constructor
        · intro h
          split_ifs at h; cases h
        · intro h
          cases h
      · simp only
        constructor
        · intro h
          split_ifs at h with hex
          · simp only [Option.some.injEq, Sum.inr.injEq] at h
            subst h
            exact congrArg (fun z => (MicaliWordOp.fs, z)) (Classical.choose_spec hex)
        · intro heq
          have hweq : encProd enc encBits xr = w := by simpa using heq
          have hex : ∃ xr' : α × List Bool, encProd enc encBits xr' = w := ⟨xr, hweq⟩
          simp only [hex, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq]
          exact (encProd enc encBits).injective ((Classical.choose_spec hex).trans hweq.symm)
  encodeReply q :=
    match q with
    | .inl _ => encBits
    | .inr _ => encList encBits

private theorem runWith_functionOracle_merkle_take {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (w : List Bool) {s : State} (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (List.take (σ + 1) <$> ProbOracleComp.query
          (spec := fun _ : MicaliWordOp × List Bool => List Bool) (.merkle, w)) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (OracleComp.query (spec := MerkleHashSpec) w)) s := by
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    OracleComp.liftLeft_query, OracleComp.runWith_query]
  erw [congrFun ((micaliWordCodec enc).functionOracle_encodeQuery oracle (.inl w)) s, PMF.map_comp]
  refine (PMF.map_congr_on_support _ _ _root_.id fun ⟨d, s'⟩ hmem => ?_).trans (PMF.map_id _)
  exact Prod.ext (List.take_of_length_le ((hMT w s d s' hs hmem).le.trans (Nat.le_succ σ))) rfl

private theorem runWith_functionOracle_mapM_liftLeft {β State γ : Type}
    (woracle : MicaliWordOp × List Bool → StateT State PMF (List Bool))
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (fW : β → FunctionOracleComp MicaliWordOp γ) (fO : β → OracleComp MerkleHashSpec γ)
    (xs : List β)
    (hstep : ∀ b ∈ xs, ∀ s, Inv s → ProbOracleComp.runWith woracle (fW b) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α) (fO b)) s)
    (s : State) (hs : Inv s) :
    ProbOracleComp.runWith woracle (xs.mapM fW) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α) (xs.mapM fO)) s := by
  induction xs generalizing s with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, hstep hd List.mem_cons_self s hs,
      OracleComp.liftLeft_bind, OracleComp.runWith_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨a, s₁⟩ hmem => ?_
    have hs₁ : Inv s₁ := OracleComp.run_interpret_invariant oracle Inv
      (fun q s hs a s' => hInv q s a s' hs)
      (OracleComp.liftLeft (spec₂ := MicaliFSSpec α) (fO hd)) s hs a s₁
      (OracleComp.runWith_eq_run_interpret _ _ _ ▸ hmem)
    simp only [ProbOracleComp.runWith_pure, OracleComp.liftLeft_pure, OracleComp.runWith_pure,
      ih (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) s₁ hs₁]

/-- **Stateful bisimulation for `merkleVerifyWord`**: when `root` and every sibling in `path` have
exact width `σ` and the underlying `MicaliSpec α` handler preserves an invariant `Inv` on `.inl`
Merkle queries under which every `.inl` Merkle reply has exact length `σ`, `merkleVerifyWord`
produces the exact same joint output and final state distribution as `merkleVerifyProg`. -/
theorem runWith_merkleVerifyWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (depth : ℕ) (root : List Bool) (hroot : root.length = σ) (i : ℕ) (leaf : List Bool)
    (path : List (List Bool)) (hsibs : path.all (fun s => s.length == σ) = true)
    (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (merkleVerifyWord σ depth root i leaf path) s =
      OracleComp.runWith oracle
        (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
          (merkleVerifyProg depth root i leaf path)) s := by
  have hind (rem : List (List Bool)) : ∀ (hist : List (List Bool)) (pos : ℕ) (st : State), Inv st →
      ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
          ((fun stp => (stp.1, stp.2.2.1)) <$>
            OracleComp.iterate rem.length (merkleWordStep σ) (true, rem, hist.headD [], pos)) st =
        OracleComp.runWith oracle
          (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
            ((fun res => (true, res.1.headD [])) <$>
              rem.foldlM merkleInputsStepProg (hist, pos))) st := by
    induction rem with
    | nil => simp
    | cons sib rem' ih =>
      intro hist pos st hst
      have htake := runWith_functionOracle_merkle_take oracle (enc := enc) Inv hMT (hist.headD [])
        hst
      simp only [OracleComp.liftLeft_query, OracleComp.runWith_query] at htake
      rw [List.length_cons, OracleComp.iterate_succ_bind, List.foldlM_cons, map_bind, map_bind]
      simp only [merkleWordStep, merkleInputsStepProg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ProbOracleComp.runWith_bind, List.headD_cons,
        List.tail_cons, htake, OracleComp.liftLeft_bind, OracleComp.liftLeft_query,
        OracleComp.liftLeft_pure, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨node, s'⟩ hmem => ?_
      have hlen : node.length = σ := hMT _ st node s' hst hmem
      simpa only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_bind, List.headD_cons] using
        ih (_ :: hist) (pos / 2) s' (hInv _ st node s' hst hmem)
  have hfold := hind path [leaf] i s hs
  simp only [List.headD_cons] at hfold
  unfold merkleVerifyWord merkleVerifyProg
  simp only [hroot, hsibs, true_and, and_true, Bool.true_and]
  split_ifs
  · rw [← bind_map_left (fun stp : Bool × List (List Bool) × List Bool × ℕ => (stp.1, stp.2.2.1))
        (OracleComp.iterate path.length (merkleWordStep σ) (true, path, leaf, i))
        (fun p => if !p.1 then pure false else
          (List.take (σ + 1) <$> ProbOracleComp.query
            (spec := fun _ : MicaliWordOp × List Bool => List Bool) (.merkle, p.2)) >>=
            fun cand => pure (cand == root)),
      show (merkleRootOfPathProg leaf i path >>= fun cand => pure (cand == root)) =
        ((fun res : List (List Bool) × ℕ => (true, res.1.headD [])) <$>
          path.foldlM merkleInputsStepProg ([leaf], i)) >>= fun p =>
            OracleComp.query p.2 >>= fun cand => pure (cand == root) by
        simp only [merkleRootOfPathProg, merkleInputsProg, bind_assoc, pure_bind, bind_map_left],
      ProbOracleComp.runWith_bind, OracleComp.liftLeft_bind, OracleComp.runWith_bind, hfold]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨ok, finalIn⟩, s₁⟩ hmem => ?_
    have hs₁ : Inv s₁ := OracleComp.run_interpret_invariant (fun w => oracle (.inl w)) Inv
      (fun w st hst d st' => hInv w st d st' hst) _ s hs (ok, finalIn) s₁ <| by
      rw [show oracle = OracleComp.sumHandler (fun w => oracle (.inl w))
          (fun xr => oracle (.inr xr)) from funext fun q => by cases q <;> rfl,
        OracleComp.runWith_sumHandler_liftLeft] at hmem
      exact OracleComp.runWith_eq_run_interpret _ _ _ ▸ hmem
    have hok : ok = true := by
      supp_cases hmem [OracleComp.liftLeft_map, OracleComp.runWith_map] with ⟨⟨_, _⟩, -, heq⟩
      exact (Prod.mk.inj (Prod.mk.inj heq).1).1.symm
    subst hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
      runWith_functionOracle_merkle_take oracle Inv hMT finalIn hs₁,
      OracleComp.liftLeft_bind, OracleComp.runWith_bind]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp
  · simp

private theorem runWith_kilianCheckWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (V : PCPVerifier α) (x : α) (root ρ : List Bool) (answers : List (MerkleOpening Bool))
    (hroot : root.length = σ) (hvalid : kilianCheckStructValid V x root ρ answers = true)
    (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (kilianCheckWord V σ x root ρ answers) s =
      OracleComp.runWith oracle
        (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
          (kilianCheckProg V x root ρ answers)) s := by
  have hv := hvalid
  simp only [kilianCheckStructValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
  simp only [kilianCheckWord, kilianCheckProg, hroot, hvalid, beq_self_eq_true, Bool.true_and,
    ↓reduceIte, hv.1.1, ProbOracleComp.runWith_bind, OracleComp.liftLeft_bind,
    OracleComp.runWith_bind]
  rw [runWith_functionOracle_mapM_liftLeft _ oracle Inv hInv _
    (fun (a, o) => merkleVerifyProg (kilianDepth V x) root (kilianPosition V x a) [o.leaf] o.path)
    _ (fun ⟨a, o⟩ hmem st hst => runWith_merkleVerifyWord_eq oracle (enc := enc) Inv
      (fun w => hInv (.inl w)) hMT
      (kilianDepth V x) root hroot (kilianPosition V x a) [o.leaf] o.path
      (by simpa [hroot] using (hv.2 o (List.of_mem_zip hmem).2).2) st hst) s hs]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp

private theorem runWith_kilianVerifyWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (V : PCPVerifier α) (x : α) (root : List Bool) (ρs : List (List Bool))
    (resp : KilianResponse) (hroot : root.length = σ)
    (hvalid : kilianStructValid V x root ρs resp = true) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (kilianVerifyWord V σ x root ρs resp) s =
      OracleComp.runWith oracle
        (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
          (kilianVerifyProg V x root ρs resp)) s := by
  have hv := hvalid
  simp only [kilianStructValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
  simp only [kilianVerifyWord, kilianVerifyProg, hroot, hvalid, beq_self_eq_true, Bool.true_and,
    ↓reduceIte, hv.1, ProbOracleComp.runWith_bind, OracleComp.liftLeft_bind,
    OracleComp.runWith_bind]
  rw [runWith_functionOracle_mapM_liftLeft _ oracle Inv hInv _
    (fun (ρ, answers) => kilianCheckProg V x root ρ answers)
    _ (fun ⟨ρ, answers⟩ hmem st hst => runWith_kilianCheckWord_eq oracle (enc := enc) Inv hInv hMT
      V x root ρ answers hroot (hv.2 (ρ, answers) hmem) st hst) s hs]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp

/-- **Stateful ROM bisimulation for `micaliVerifyRawWordCore`**: under the function oracle
`((micaliWordCodec enc).functionOracle oracle)` of any stateful `(MicaliSpec α)` handler preserving
a state invariant `Inv` under which every `.inl` Merkle digest has exact length `σ` (with no
condition on `.inr` Fiat-Shamir replies), `micaliVerifyRawWordCore` produces the exact same joint
output and final oracle state distribution as `micaliVerifyRawBounded` from any state satisfying
`Inv`. Note that the `.inl` digest-length `= σ` precondition `hMT` is essential because
`merkleWordStep` and `merkleVerifyWord` reject short (`< σ`) and oversized (`> σ`) `.merkle`
replies while `merkleVerifyProg` does not check intermediate oracle digest widths. -/
theorem runWith_functionOracle_micaliVerifyRawWordCore {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c σ m : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (x : α) (rawProof : List Bool) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (micaliVerifyRawWordCore V enc c (⟨σ, m, x⟩, rawProof)) s =
      OracleComp.runWith oracle (micaliVerifyRawBounded V σ m x rawProof) s := by
  unfold micaliVerifyRawWordCore micaliVerifyRawBounded
  dsimp only
  by_cases hhas : micaliHasRootPrefix σ rawProof = true
  · obtain ⟨hroot, -, -⟩ := undelimit_take_of_micaliHasRootPrefix hhas
    simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set root := undelimit (rawProof.take (2 * σ + 1))
    set fsCap := micaliFSReplyCap enc c m x
    have hqfs : ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
          (List.take (fsCap + 1) <$> ProbOracleComp.query
            (spec := fun _ : MicaliWordOp × List Bool => List Bool)
            (.fs, encProd enc encBits (x, root))) s =
        PMF.map (Prod.map (fun ρs => (encList encBits ρs).take (fsCap + 1)) id)
          (oracle (.inr (x, root)) s) := by
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      erw [congrFun ((micaliWordCodec enc).functionOracle_encodeQuery oracle (.inr (x, root))) s,
        PMF.map_comp]
      rfl
    rw [ProbOracleComp.runWith_bind, hqfs, PMF.bind_map, OracleComp.runWith_bind,
      OracleComp.liftRight_query, OracleComp.runWith_query]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨ρs, s₁⟩ hmem => ?_
    dsimp only [Function.comp_def, Prod.map_apply, id_eq]
    have hs₁ : Inv s₁ := hInv (.inr (x, root)) s ρs s₁ hs hmem
    by_cases hfit : (encList encBits ρs).length ≤ fsCap
    · have htake : (encList encBits ρs).take (fsCap + 1) = encList encBits ρs :=
        List.take_of_length_le (hfit.trans (Nat.le_succ fsCap))
      simp only [htake, not_lt.mpr hfit, ↓reduceIte, (Decoder.list Decoder.bits).decode_enc]
      split_ifs with _ _ _ hst <;> try simp
      exact runWith_kilianVerifyWord_eq oracle Inv hInv hMT V x root ρs
        (micaliProofDecoder.decode rawProof).response hroot (by simpa using hst) s₁ hs₁
    · have hgt : ((encList encBits ρs).take (fsCap + 1)).length > fsCap := by
        rw [List.length_take]
        omega
      have hbad : (ρs.length == m && ρs.all fun ρ => ρ.length == V.coins x) = false :=
        Bool.eq_false_iff.mpr fun htrue => by
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at htrue
          exact hfit (length_encList_le_micaliFSReplyCap enc hcoins htrue.1 htrue.2)
      simp only [hgt, ↓reduceIte, hbad, Bool.not_false, ProbOracleComp.runWith_pure,
        OracleComp.runWith_pure]
  · simp [hhas]

/-- **Stateful ROM bisimulation for `micaliVerifyRawWord`**: lifts
`runWith_functionOracle_micaliVerifyRawWordCore` through the outer `micaliMaxProofCap + 1` prefix
truncation for any stateful handler preserving `Inv` with `.inl` Merkle digests of length `= σ`. -/
theorem runWith_functionOracle_micaliVerifyRawWord {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c d σ m : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d' s', Inv s → (d', s') ∈ (oracle (.inl w) s).support → d'.length = σ)
    (x : α) (rawProof : List Bool) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (micaliVerifyRawWord V enc c d (⟨σ, m, x⟩, rawProof)) s =
      OracleComp.runWith oracle (micaliVerifyRawBounded V σ m x rawProof) s := by
  unfold micaliVerifyRawWord
  dsimp only
  rw [runWith_functionOracle_micaliVerifyRawWordCore oracle hcoins Inv hInv hMT _ _ s hs]
  set maxCap := micaliMaxProofCap V σ m d x
  by_cases hle : rawProof.length ≤ maxCap
  · rw [List.take_of_length_le (hle.trans (Nat.le_succ maxCap))]
  · have hcap : 2 * σ + 1 ≤ maxCap + 1 := Nat.le_succ_of_le (Nat.le_add_right _ _)
    have hpfxEq : (rawProof.take (maxCap + 1)).take (2 * σ + 1) = rawProof.take (2 * σ + 1) := by
      rw [List.take_take, Nat.min_eq_left hcap]
    have hfalse (raw : List Bool) (hr : maxCap < raw.length) :
        OracleComp.runWith oracle (micaliVerifyRawBounded V σ m x raw) s =
          if micaliHasRootPrefix σ raw = true then
            (oracle (.inr (x, undelimit (raw.take (2 * σ + 1)))) s).bind
              (fun p => PMF.pure (false, p.2))
          else PMF.pure (false, s) := by
      unfold micaliVerifyRawBounded
      dsimp only
      by_cases hhas : micaliHasRootPrefix σ raw = true
      · simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          OracleComp.runWith_bind, OracleComp.liftRight_query, OracleComp.runWith_query]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨ρs, s₁⟩ _ => ?_
        dsimp only
        by_cases hch : (ρs.length == m && ρs.all fun ρ => ρ.length == V.coins x) = true
        · have hch' : ρs.length = m ∧ ∀ ρ ∈ ρs, ρ.length = V.coins x := by
            simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using hch
          have hcap := kilianRawProverCap_le_micaliMaxProofCap V (σ := σ) hch'.1 fun ρ hρ =>
            hq x ρ (hch'.2 ρ hρ)
          simp [hch, lt_of_le_of_lt hcap hr]
        · simp [hch]
      · simp [hhas]
    have htakeGt : maxCap < (rawProof.take (maxCap + 1)).length := by
      rw [List.length_take]
      omega
    rw [hfalse _ htakeGt, hfalse rawProof (Nat.lt_of_not_ge hle), micaliHasRootPrefix,
      micaliHasRootPrefix, hpfxEq]

/-- **Lazy random-oracle bisimulation corollary**: on `RandomOracle.answer (micaliOracleDist V σ m)`
started from any cache whose pre-populated `.inl` Merkle entries have exact length `σ` (in
particular, from the empty cache `fun _ => none`), `micaliVerifyRawWord` and
`micaliVerifyRawBounded` produce the exact same joint output and final cache distribution. -/
theorem runWith_functionOracle_micaliVerifyRawWord_randomOracle [DecidableEq α]
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c d σ m : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (x : α) (rawProof : List Bool) (cache : RandomOracle.Cache (MicaliSpec α))
    (hcache : ∀ w d', cache (.inl w) = some d' → d'.length = σ) :
    ProbOracleComp.runWith
        ((micaliWordCodec enc).functionOracle (RandomOracle.answer (micaliOracleDist V σ m)))
        (micaliVerifyRawWord V enc c d (⟨σ, m, x⟩, rawProof)) cache =
      OracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
        (micaliVerifyRawBounded V σ m x rawProof) cache := by
  let P : (q : List Bool ⊕ (α × List Bool)) → MicaliSpec α q → Prop
    | .inl _, d => d.length = σ
    | .inr _, _ => True
  have hP : ∀ q a, a ∈ MicaliSupportReply V σ m q → P q a := by
    rintro (_ | _) _ ha
    · exact ha
    · trivial
  refine runWith_functionOracle_micaliVerifyRawWord
    (RandomOracle.answer (micaliOracleDist V σ m)) hcoins hq
    (fun s => ∀ q a, s q = some a → P q a)
    (fun _ _ _ _ hs hmem => (mem_support_answer_micaliOracleDist V σ m hP hs hmem).2)
    (fun _ _ _ _ hs hmem => (mem_support_answer_micaliOracleDist V σ m hP hs hmem).1)
    x rawProof cache (fun | .inl w, d', hw => hcache w d' hw | .inr _, _, _ => trivial)

private theorem runWith_merkleHashWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (w : List Bool) {s : State} (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (merkleHashWord σ w) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (OracleComp.query (spec := MerkleHashSpec) w)) s := by
  simp only [merkleHashWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, OracleComp.liftLeft_query,
    OracleComp.runWith_query]
  erw [congrFun ((micaliWordCodec enc).functionOracle_encodeQuery oracle (.inl w)) s,
    PMF.map_comp, PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ (fun p => PMF.pure p) fun ⟨d, s'⟩ hmem => ?_).trans
    (PMF.bind_pure _)
  have hd := hMT w s d s' hs hmem
  simp [micaliWordCodec, hd, List.take_of_length_le hd.le]

private theorem runWith_functionOracle_iterate_liftLeft {State γ : Type}
    (woracle : MicaliWordOp × List Bool → StateT State PMF (List Bool))
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (stepW : γ → FunctionOracleComp MicaliWordOp γ) (stepO : γ → OracleComp MerkleHashSpec γ)
    (hstep : ∀ x s, Inv s → ProbOracleComp.runWith woracle (stepW x) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α) (stepO x)) s) :
    ∀ (n : ℕ) (init : γ) (s : State), Inv s →
      ProbOracleComp.runWith woracle (OracleComp.iterate n stepW init) s =
        OracleComp.runWith oracle
          (OracleComp.liftLeft (spec₂ := MicaliFSSpec α) (OracleComp.iterate n stepO init)) s
  | 0, _, _, _ => by simp
  | n + 1, init, s, hs => by
    rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbOracleComp.runWith_bind,
      OracleComp.liftLeft_bind, OracleComp.runWith_bind,
      runWith_functionOracle_iterate_liftLeft woracle oracle Inv hInv stepW stepO hstep n init s hs]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨x, s₁⟩ hmem => ?_
    have hs₁ : Inv s₁ := OracleComp.run_interpret_invariant oracle Inv
      (fun q st hst a st' => hInv q st a st' hst) _ s hs x s₁
      (OracleComp.runWith_eq_run_interpret _ _ _ ▸ hmem)
    exact hstep x s₁ hs₁

private theorem merkleLevelProg_eq_iterate (leaves : List (List Bool)) :
    ∀ j : ℕ, merkleLevelProg leaves j =
      merkleLeafLevelProg leaves >>= OracleComp.iterate j merkleParentsProg
  | 0 => by simp [merkleLevelProg, OracleComp.iterate]
  | j + 1 => by
    rw [merkleLevelProg, merkleLevelProg_eq_iterate leaves j, bind_assoc]
    rfl

private theorem merklePathLoopProg_eq_iterate :
    ∀ (d : ℕ) (st : List (List Bool) × ℕ × List (List Bool)),
      merklePathLoopProg d st = OracleComp.iterate d merklePathStepProg st
  | 0, _ => rfl
  | d + 1, st => by
    rw [merklePathLoopProg, OracleComp.iterate_succ_bind]
    exact congrArg (merklePathStepProg st >>= ·) (funext fun st' =>
      merklePathLoopProg_eq_iterate d st')

private theorem runWith_merkleLeafLevelWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (leaves : List (List Bool)) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (merkleLeafLevelWord σ leaves) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (merkleLeafLevelProg leaves)) s :=
  runWith_functionOracle_mapM_liftLeft _ oracle Inv hInv _ _ _
    (fun i _ _ hst => runWith_merkleHashWord_eq oracle Inv hMT (leaves.getD i []) hst) s hs

private theorem runWith_merkleParentsWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (level : List (List Bool)) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (merkleParentsWord σ level) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (merkleParentsProg level)) s :=
  runWith_functionOracle_mapM_liftLeft _ oracle Inv hInv _ _ _
    (fun _ _ _ hst => runWith_merkleHashWord_eq oracle Inv hMT _ hst) s hs

private theorem runWith_merkleRootWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (leaves : List (List Bool)) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (merkleRootWord σ leaves) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (merkleRootProg leaves)) s := by
  simp only [merkleRootWord, merkleRootProg, merkleLevelProg_eq_iterate, bind_assoc,
    ProbOracleComp.runWith_bind, OracleComp.liftLeft_bind, OracleComp.runWith_bind,
    runWith_merkleLeafLevelWord_eq oracle Inv hInv hMT leaves s hs]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨lvl0, s₁⟩ hmem => ?_
  have hs₁ : Inv s₁ := OracleComp.run_interpret_invariant oracle Inv
    (fun q st hst a st' => hInv q st a st' hst) _ s hs lvl0 s₁
    (OracleComp.runWith_eq_run_interpret _ _ _ ▸ hmem)
  rw [runWith_functionOracle_iterate_liftLeft _ oracle Inv hInv (merkleParentsWord σ)
    merkleParentsProg (runWith_merkleParentsWord_eq oracle Inv hInv hMT) _ lvl0 s₁ hs₁]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp

private theorem runWith_merklePathWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (leaves : List (List Bool)) (i : ℕ) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (merklePathWord σ leaves i) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (merklePathProg leaves i)) s := by
  have hstep : ∀ st s', Inv s' →
      ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
          (merklePathStepWord σ st) s' =
        OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
          (merklePathStepProg st)) s' := fun ⟨lvl, pos, path⟩ s' hs' => by
    simp only [merklePathStepWord, merklePathStepProg, ProbOracleComp.runWith_bind,
      OracleComp.liftLeft_bind, OracleComp.runWith_bind,
      runWith_merkleParentsWord_eq oracle Inv hInv hMT lvl s' hs']
    exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp
  simp only [merklePathWord, merklePathProg, merklePathLoopProg_eq_iterate,
    ProbOracleComp.runWith_bind, OracleComp.liftLeft_bind, OracleComp.runWith_bind,
    runWith_merkleLeafLevelWord_eq oracle Inv hInv hMT leaves s hs]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨lvl0, s₁⟩ hmem => ?_
  have hs₁ : Inv s₁ := OracleComp.run_interpret_invariant oracle Inv
    (fun q st hst a st' => hInv q st a st' hst) _ s hs lvl0 s₁
    (OracleComp.runWith_eq_run_interpret _ _ _ ▸ hmem)
  rw [runWith_functionOracle_iterate_liftLeft _ oracle Inv hInv (merklePathStepWord σ)
    merklePathStepProg hstep _ (lvl0, i, []) s₁ hs₁]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp

private theorem runWith_kilianRespondWord_eq {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {enc : α ↪ List Bool} {σ : ℕ} (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ)
    (V : PCPVerifier α) (x : α) (table : List Bool) (ρs : List (List Bool))
    (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (kilianRespondWord V σ x table ρs) s =
      OracleComp.runWith oracle (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (kilianRespondProg V x table ρs)) s := by
  refine runWith_functionOracle_mapM_liftLeft _ oracle Inv hInv _ _ ρs
    (fun ρ _ st hst => runWith_functionOracle_mapM_liftLeft _ oracle Inv hInv _ _ _
      (fun a _ st' hst' => by
        simp only [ProbOracleComp.runWith_bind, OracleComp.liftLeft_bind, OracleComp.runWith_bind,
          runWith_merklePathWord_eq oracle Inv hInv hMT _ _ st' hst']
        exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp) st hst) s hs

/-- **Stateful ROM bisimulation for `micaliProveWord`**: under
`((micaliWordCodec enc).functionOracle oracle)` of any stateful `(MicaliSpec α)` handler preserving
a state invariant `Inv` under which every `.inl` Merkle digest has exact length `σ` and every
`.inr (x, rt)` Fiat-Shamir reply lies in `MicaliSupportReply V σ m (.inr (x, rt))`,
`micaliProveWord` produces the exact same joint output and final oracle state distribution as
`micaliProve`. -/
theorem runWith_functionOracle_micaliProveWord {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c σ m : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hSupp : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support →
      a ∈ MicaliSupportReply V σ m q)
    (x : α) (table : List Bool) (s : State) (hs : Inv s) :
    ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (micaliProveWord V enc c (⟨σ, m, x⟩, table)) s =
      OracleComp.runWith oracle (micaliProve V x table) s := by
  have hMT : ∀ w s d s', Inv s → (d, s') ∈ (oracle (.inl w) s).support → d.length = σ :=
    fun w s d s' hst hm => hSupp (.inl w) s d s' hst hm
  unfold micaliProveWord micaliProve kilianCommitProg
  dsimp only
  simp only [ProbOracleComp.runWith_bind, OracleComp.runWith_bind,
    runWith_merkleRootWord_eq oracle Inv hInv hMT _ s hs]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨root, s₁⟩ hmem₁ => ?_
  have hs₁ : Inv s₁ := OracleComp.run_interpret_invariant oracle Inv
    (fun q st hst a st' => hInv q st a st' hst) _ s hs root s₁
    (OracleComp.runWith_eq_run_interpret _ _ _ ▸ hmem₁)
  set fsCap := micaliFSReplyCap enc c m x
  have hqfs : ProbOracleComp.runWith ((micaliWordCodec enc).functionOracle oracle)
        (List.take fsCap <$> ProbOracleComp.query
          (spec := fun _ : MicaliWordOp × List Bool => List Bool)
          (.fs, encProd enc encBits (x, root))) s₁ =
      PMF.map (Prod.map (fun ρs => (encList encBits ρs).take fsCap) id)
        (oracle (.inr (x, root)) s₁) := by
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    erw [congrFun ((micaliWordCodec enc).functionOracle_encodeQuery oracle (.inr (x, root))) s₁,
      PMF.map_comp]
    rfl
  rw [hqfs, PMF.bind_map, OracleComp.liftRight_query, OracleComp.runWith_query]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ρs, s₂⟩ hmem₂ => ?_
  dsimp only [Function.comp_def, Prod.map_apply, id_eq]
  have hs₂ : Inv s₂ := hInv (.inr (x, root)) s₁ ρs s₂ hs₁ hmem₂
  obtain ⟨hm, hρs⟩ := hSupp (.inr (x, root)) s₁ ρs s₂ hs₁ hmem₂
  have htake : (encList encBits ρs).take fsCap = encList encBits ρs :=
    List.take_of_length_le (length_encList_le_micaliFSReplyCap enc hcoins hm hρs)
  have hclamp :
      (ρs.take m ++ List.replicate (m - ρs.length) []).map
          (fun ρ : List Bool => ρ.take (V.coins x) ++ List.replicate (V.coins x - ρ.length) false) =
        ρs := by
    simp only [List.take_of_length_le hm.le, hm, Nat.sub_self, List.replicate_zero, List.append_nil]
    simpa only [List.map_id] using
      List.map_congr_left (f := fun ρ : List Bool =>
        ρ.take (V.coins x) ++ List.replicate (V.coins x - ρ.length) false) (g := id)
        fun ρ hρ => by simp [hρs ρ hρ]
  rw [htake, (Decoder.list Decoder.bits).decode_enc, hclamp,
    runWith_kilianRespondWord_eq oracle Inv hInv hMT V x table ρs s₂ hs₂]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by simp

/-- **Lazy random-oracle bisimulation corollary for `micaliProveWord`**: on
`RandomOracle.answer (micaliOracleDist V σ m)` started from any cache whose pre-populated entries
lie in `MicaliSupportReply V σ m` (in particular, from the empty cache `fun _ => none`),
`micaliProveWord` and `micaliProve` produce the exact same joint output and final cache
distribution. -/
theorem runWith_functionOracle_micaliProveWord_randomOracle [DecidableEq α]
    {V : PCPVerifier α} {enc : α ↪ List Bool} {c σ m : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (x : α) (table : List Bool) (cache : RandomOracle.Cache (MicaliSpec α))
    (hcache : ∀ q a, cache q = some a → a ∈ MicaliSupportReply V σ m q) :
    ProbOracleComp.runWith
        ((micaliWordCodec enc).functionOracle (RandomOracle.answer (micaliOracleDist V σ m)))
        (micaliProveWord V enc c (⟨σ, m, x⟩, table)) cache =
      OracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
        (micaliProve V x table) cache :=
  runWith_functionOracle_micaliProveWord
    (RandomOracle.answer (micaliOracleDist V σ m)) hcoins
    (fun s => ∀ q a, s q = some a → a ∈ MicaliSupportReply V σ m q)
    (fun _ _ _ _ hs hmem => (mem_support_answer_micaliOracleDist V σ m (fun _ _ h => h) hs hmem).2)
    (fun _ _ _ _ hs hmem => (mem_support_answer_micaliOracleDist V σ m (fun _ _ h => h) hs hmem).1)
    x table cache hcache

end WordBisimulation

section FunctionOracleComplexity

variable {α : Type} {enc : α ↪ List Bool}

private abbrev merkleStateEnc : Bool × List (List Bool) × List Bool × ℕ ↪ List Bool :=
  encProd encBool (encProd (encList encBits) (encProd encBits encUnary))

private theorem isOraclePPTOn_merkleWordStep :
    IsOraclePPTOn (encProd encUnary merkleStateEnc) merkleStateEnc
      (fun p : ℕ × (Bool × List (List Bool) × List Bool × ℕ) => merkleWordStep p.1 p.2) := by
  realize_ppt [merkleWordStep]

private abbrev merkleWordEnc :
    (ℕ × ℕ × List Bool) × (ℕ × List Bool × List (List Bool)) ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encBits))
    (encProd encUnary (encProd encBits (encList encBits)))

private def merkleWordLoopInv
    (p : ℕ × (Bool × List (List Bool) × List Bool × ℕ)) (j : ℕ)
    (st : Bool × List (List Bool) × List Bool × ℕ) : Prop :=
  st.2.1 = p.2.2.1.drop j ∧ st.2.2.2 ≤ p.2.2.2.2 ∧
    st.2.2.1.length ≤ p.2.2.2.1.length + 2 * p.1 + 2 * (encList encBits p.2.2.1).length + 1

private theorem merkleWordStep_preserve (p : ℕ × (Bool × List (List Bool) × List Bool × ℕ))
    (j : ℕ) (st : Bool × List (List Bool) × List Bool × ℕ) (_ : j < p.2.2.1.length)
    (hinv : merkleWordLoopInv p j st) (next : Bool × List (List Bool) × List Bool × ℕ)
    (hnext : next ∈ OracleComp.support (merkleWordStep p.1 st)) :
    merkleWordLoopInv p (j + 1) next := by
  have hdrop : st.2.1.tail = p.2.2.1.drop (j + 1) := by
    rw [hinv.1, List.tail_drop, Nat.add_comm]
  have hpos : st.2.2.2 / 2 ≤ p.2.2.2.2 := (Nat.div_le_self _ _).trans hinv.2.1
  rcases st with ⟨ok, rem, curIn, pos⟩
  supp_cases hnext [merkleWordStep] with
    ⟨_, rfl⟩ | ⟨_, reply, _, ⟨_, rfl⟩ | ⟨hne, rfl⟩⟩
  · exact ⟨hdrop, hpos, by simp⟩
  · exact ⟨hdrop, hpos, by simp⟩
  · have hnodeLen : reply.length = p.1 := by simpa using hne
    have hsib : (rem.headD []).length ≤ (encList encBits p.2.2.1).length := by
      cases hrem : rem with
      | nil => simp
      | cons h t =>
        have hmem : h ∈ p.2.2.1 :=
          List.mem_of_mem_drop (i := j) (by rw [← hinv.1, hrem]; exact List.mem_cons_self)
        have hle := SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
          p.2.2.1 h hmem
        simp only [encBits_apply] at hle
        rw [List.headD_cons]
        omega
    refine ⟨hdrop, hpos, ?_⟩
    dsimp only
    split_ifs <;> enc_len

private theorem merkleWordLoop_bound (p : ℕ × (Bool × List (List Bool) × List Bool × ℕ))
    (j : ℕ) (st : Bool × List (List Bool) × List Bool × ℕ) (_ : j ≤ p.2.2.1.length)
    (hinv : merkleWordLoopInv p j st) :
    (merkleStateEnc st).length ≤
      14 * ((encProd encUnary merkleStateEnc) p).length + 20 := by
  have hremLen : (encList encBits st.2.1).length ≤ (encList encBits p.2.2.1).length :=
    hinv.1 ▸ SizedListEncoding.length_drop_le (encA := encBits) (encL := encList encBits)
      p.2.2.1 j
  obtain ⟨_, _⟩ := hinv.2
  enc_len [merkleStateEnc]

private theorem isOraclePPTOn_merkleWordLoop :
    IsOraclePPTOn (encProd encUnary merkleStateEnc) merkleStateEnc
      (fun p : ℕ × (Bool × List (List Bool) × List Bool × ℕ) =>
        OracleComp.iterate p.2.2.1.length (merkleWordStep p.1) p.2) :=
  (IsOraclePPTOn.iterateWith_spec
    (input := encProd encUnary merkleStateEnc) (stateEncoding := merkleStateEnc)
    (step := fun p st => merkleWordStep p.1 st)
    ((ComputableInPolyTime.length_list encBits).comp (by fun_prop)) (by fun_prop)
    (isOraclePPTOn_merkleWordStep.preprocess
      (prepare := fun q : (ℕ × (Bool × List (List Bool) × List Bool × ℕ)) ×
          (Bool × List (List Bool) × List Bool × ℕ) => (q.1.1, q.2)) (by fun_prop))
    merkleWordLoopInv (fun _ => ⟨rfl, le_rfl, by simp [Nat.add_assoc]⟩) merkleWordStep_preserve
    (size := fun p => 14 * ((encProd encUnary merkleStateEnc) p).length + 20)
    (PolyBounded.of_forall_le 20 1 fun _ => by rw [Nat.pow_one]; omega)
    merkleWordLoop_bound).1

private def merkleWordGuard
    (w : (ℕ × ℕ × List Bool) × (ℕ × List Bool × List (List Bool))) : Bool :=
  w.1.2.2.length == w.1.1 && w.2.2.2.length == w.1.2.1 &&
    decide (Nat.clog 2 (w.2.1 + 1) ≤ w.1.2.1) &&
    w.2.2.2.all (fun s => s.length == w.1.1)

private theorem computableInPolyTime_merkleWordGuard :
    ComputableInPolyTime merkleWordGuard merkleWordEnc encBool := by
  realize_ppt [merkleWordGuard]

@[local oracle_ppt]
private theorem isOraclePPTOn_merkleVerifyWord :
    IsOraclePPTOn merkleWordEnc encBool
      (fun w : (ℕ × ℕ × List Bool) × (ℕ × List Bool × List (List Bool)) =>
        merkleVerifyWord w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2.1 w.2.2.2) := by
  have hiff (w : (ℕ × ℕ × List Bool) × (ℕ × List Bool × List (List Bool))) :
      (w.1.2.2.length = w.1.1 ∧ w.2.2.2.length = w.1.2.1 ∧ w.2.1 < 2 ^ w.1.2.1 ∧
        w.2.2.2.all (fun s => s.length == w.1.1) = true) ↔ merkleWordGuard w = true := by
    simp [merkleWordGuard, Nat.clog_le_iff_le_pow Nat.one_lt_two, and_assoc]
  have hloop := isOraclePPTOn_merkleWordLoop
  have hguard := computableInPolyTime_merkleWordGuard
  simp only [merkleVerifyWord, hiff]
  realize_ppt

private theorem computableInPolyTime_kilianCheckStructValid
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime
      (fun p : α × List Bool × List Bool × List (MerkleOpening Bool) =>
        kilianCheckStructValid V p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd enc (encProd encBits (encProd encBits (encList encKilianOpening)))) encBool := by
  have _ := PCPVerifier.isPolyTime_queryTable hV hcoins
  have _ := computableInPolyTime_kilianDepth (enc := enc) hV hcoins
  realize_ppt [kilianCheckStructValid, kilianPosition]

private theorem isOraclePPTOn_kilianCheckWord
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    IsOraclePPTOn
      (encProd (encProd encUnary enc)
        (encProd encBits (encProd encBits (encList encKilianOpening))))
      encBool
      (fun p : (ℕ × α) × (List Bool × List Bool × List (MerkleOpening Bool)) =>
        kilianCheckWord V p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  have _ := PCPVerifier.isPolyTime_queryTable hV hcoins
  have _ := computableInPolyTime_kilianDepth (enc := enc) hV hcoins
  have _ := computableInPolyTime_kilianCheckStructValid hV hcoins
  realize_oracle_ppt [kilianCheckWord, kilianPosition]

private theorem computableInPolyTime_kilianStructValid
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime
      (fun p : α × List Bool × List (List Bool) × KilianResponse =>
        kilianStructValid V p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd enc (encProd encBits (encProd (encList encBits) encKilianResponse))) encBool := by
  have _ := computableInPolyTime_kilianCheckStructValid hV hcoins
  realize_ppt [kilianStructValid]

private theorem isOraclePPTOn_kilianVerifyWord
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    IsOraclePPTOn
      (encProd (encProd encUnary enc)
        (encProd encBits (encProd (encList encBits) encKilianResponse)))
      encBool
      (fun p : (ℕ × α) × (List Bool × List (List Bool) × KilianResponse) =>
        kilianVerifyWord V p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) := by
  have _ := isOraclePPTOn_kilianCheckWord hV hcoins
  have _ := computableInPolyTime_kilianStructValid hV hcoins
  realize_oracle_ppt [kilianVerifyWord]

/-- `micaliVerifyRawWordCore` is strict oracle PPT in its full input `(inp, rawProof)`. -/
theorem isOraclePPTOn_micaliVerifyRawWordCore
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    IsOraclePPTOn (encProd (encMicaliRawInput enc) encBits) encBool
      (micaliVerifyRawWordCore V enc c) := by
  have hhas := computableInPolyTime_micaliHasRootPrefix
  have hrawCap : ComputableInPolyTime
      (fun p : List Bool × α × List (List Bool) => kilianRawProverCap V p.1 p.2.1 p.2.2)
      (encProd encBits (encProd enc (encList encBits))) encUnary :=
    (computableInPolyTime_kilianRawProverCap hV hcoins).comp'
      (g := fun p : List Bool × α × List (List Bool) => ⟨p.1, p.2.1, p.2.2⟩) (by realize_ppt)
  have hstruct := computableInPolyTime_kilianStructValid hV hcoins
  have _ : ComputableInPolyTime (fun prf : MicaliProof => encMicaliProof prf)
      encMicaliProof encBits :=
    (ComputableInPolyTime.id' (encIn := encMicaliProof)).of_enc_eq fun _ => rfl
  have hver := isOraclePPTOn_kilianVerifyWord hV hcoins
  realize_ppt [micaliVerifyRawWordCore, micaliFSReplyCap]

private theorem isQueryBounded_iterate_merkleWordStep (σ n : ℕ)
    (st : Bool × List (List Bool) × List Bool × ℕ) :
    ProbOracleComp.IsQueryBounded (OracleComp.iterate n (merkleWordStep σ) st) n := by
  induction n generalizing st with
  | zero => simpa using OracleComp.IsCostBounded.pure st 0
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind]
    have h1 : ProbOracleComp.IsQueryBounded (merkleWordStep σ st) 1 := by
      rcases st with ⟨ok, rem, curIn, pos⟩
      cases ok with
      | false =>
        simp only [merkleWordStep, Bool.not_false, ↓reduceIte]
        exact .pure _ 1
      | true =>
        simp only [merkleWordStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ProbOracleComp.isCostBounded_query_map_bind fun _ => ?_
        split_ifs <;> exact .pure _ 0
    simpa [Nat.add_comm] using h1.bind fun st₁ => ih st₁

private theorem isQueryBounded_merkleVerifyWord (σ depth : ℕ) (root : List Bool) (i : ℕ)
    (leaf : List Bool) (path : List (List Bool)) :
    ProbOracleComp.IsQueryBounded (merkleVerifyWord σ depth root i leaf path)
      (depth + 1) := by
  unfold merkleVerifyWord
  split_ifs with hg
  · rw [← hg.2.1]
    refine (isQueryBounded_iterate_merkleWordStep σ path.length (true, path, leaf, i)).bind
      fun (ok, _, _, _) => ?_
    dsimp only
    split_ifs
    · exact .pure false 1
    · exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0
  · exact .pure false (depth + 1)

private theorem isQueryBounded_kilianVerifyWord_of_structValid {V : PCPVerifier α} {σ d : ℕ}
    {x : α} {root : List Bool} {ρs : List (List Bool)} {resp : KilianResponse}
    (hq : ∀ ρ ∈ ρs, (V.queries (x, ρ)).length ≤ d)
    (hvalid : kilianStructValid V x root ρs resp = true) :
    ProbOracleComp.IsQueryBounded (kilianVerifyWord V σ x root ρs resp)
      (ρs.length * (d * (kilianDepth V x + 1))) := by
  unfold kilianVerifyWord
  split_ifs
  · simp only [kilianStructValid, kilianCheckStructValid, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at hvalid
    refine isCostBounded_mapM_zip_bind_pure (by rw [List.length_zip, hvalid.1, min_self])
      fun ⟨ρ, answers⟩ hmem => ?_
    obtain ⟨⟨hlenA, -⟩, -⟩ := hvalid.2 (ρ, answers) hmem
    unfold kilianCheckWord
    dsimp only
    split_ifs
    · refine isCostBounded_mapM_zip_bind_pure (by
          rw [List.length_zip, hlenA, min_self]
          exact hq ρ (List.of_mem_zip hmem).1)
        fun ⟨a, o⟩ _ =>
          isQueryBounded_merkleVerifyWord σ (kilianDepth V x) root
            (kilianPosition V x a) [o.leaf] o.path
    · exact .pure false _
  · exact .pure false _

/-- `micaliVerifyRawWord` and `micaliVerifyRawWordCore` issue at most
`1 + m * d * (kilianDepth V x + 1)` function-oracle queries on every raw input `rawProof`. -/
theorem isQueryBounded_micaliVerifyRawWordCore {V : PCPVerifier α} {enc : α ↪ List Bool}
    {c d : ℕ} (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (inp : MicaliRawInput α) (rawProof : List Bool) :
    ProbOracleComp.IsQueryBounded (micaliVerifyRawWordCore V enc c (inp, rawProof))
      (1 + inp.reps * d * (kilianDepth V inp.stmt + 1)) := by
  unfold micaliVerifyRawWordCore
  dsimp only
  by_cases hhas : micaliHasRootPrefix inp.sigma rawProof = true
  · simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_comm 1, Nat.mul_assoc]
    refine ProbOracleComp.isCostBounded_query_map_bind fun fsWord => ?_
    split_ifs with _ h2 _ _ h4 <;> try exact .pure _ _
    have hch : ((Decoder.list Decoder.bits).decode fsWord).length = inp.reps ∧
        ∀ ρ ∈ (Decoder.list Decoder.bits).decode fsWord, ρ.length = V.coins inp.stmt := by
      simpa [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using h2
    have hkv := isQueryBounded_kilianVerifyWord_of_structValid (σ := inp.sigma)
      (fun ρ hρ => hq inp.stmt ρ (hch.2 ρ hρ)) (by simpa using h4)
    rwa [hch.1] at hkv
  · simp only [Bool.eq_false_iff.mpr hhas, Bool.not_false, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure _ _

theorem isQueryBounded_micaliVerifyRawWord {V : PCPVerifier α} {enc : α ↪ List Bool}
    {c d : ℕ} (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (inp : MicaliRawInput α) (rawProof : List Bool) :
    ProbOracleComp.IsQueryBounded (micaliVerifyRawWord V enc c d (inp, rawProof))
      (1 + inp.reps * d * (kilianDepth V inp.stmt + 1)) :=
  isQueryBounded_micaliVerifyRawWordCore hq inp _

/-- **Uniform worst-case native ROM verifier halting time and query complexity**: there is one
fixed halting oracle machine `MultiTapePTM` computing `micaliVerifyRawWord` (hence matching
`micaliVerifyRawBounded` under `(micaliWordCodec enc).functionOracle` on every stateful handler
preserving an invariant `Inv` under which `.inl` Merkle digests have length `= σ`, including
`RandomOracle.answer (micaliOracleDist V σ m)` on valid caches via
`runWith_functionOracle_micaliVerifyRawWord_randomOracle`) whose halting step count is bounded
polynomially in `inp.sigma + inp.reps + |enc inp.stmt|` uniformly over **all** `(inp, rawProof)`
and **all** stateful word handlers (independent of `rawProof.length`), and whose query count is at
most `1 + inp.reps * d * (kilianDepth V inp.stmt + 1)`. -/
theorem computesOracleInTimeAndQueriesOn_micaliVerifyRawWord
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c d : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    ∃ tBound : ℕ → ℕ, PolynomiallyBounded tBound ∧
      ComputesOracleInTimeAndQueriesOn (encProd (encMicaliRawInput enc) encBits) encBool
        (fun p => tBound (p.1.sigma + p.1.reps + (enc p.1.stmt).length))
        (fun p => 1 + p.1.reps * d * (kilianDepth V p.1.stmt + 1))
        (micaliVerifyRawWord V enc c d) := by
  let E_in := encProd (encMicaliRawInput enc) encBits
  obtain ⟨tp₀, htp₀_pb, hcore⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
      (isOraclePPTOn_micaliVerifyRawWordCore hV hcoins)
  obtain ⟨c₀, d₀, htp₀_le⟩ := htp₀_pb.exists_le
  have hcap := computableInPolyTime_micaliMaxProofCap (enc := enc) hV (d := d) hcoins
  obtain ⟨c₁, d₁, hcap_le⟩ := hcap.polyBounded_length.exists_le
  let prepare : MicaliRawInput α × List Bool → MicaliRawInput α × List Bool :=
    fun p => (p.1, p.2.take (micaliMaxProofCap V p.1.sigma p.1.reps d p.1.stmt + 1))
  have hprep_poly : ComputableInPolyTime prepare E_in E_in := by
    realize_ppt [prepare]
  obtain ⟨k, State, hfin, tm, tf, sf, htf_pb, _, hprepare⟩ :=
    computableInTimeAndSpace_boundedPrefix hcap hprep_poly
      (fun inp rawProof => by simp [prepare, List.take_take])
  obtain ⟨ctf, dtf, htf_le⟩ := polynomiallyBounded_iff_le.mp htf_pb
  have hcomp := hcore.preprocess ⟨k, State, hfin, tm, hprepare⟩
  let tBound : ℕ → ℕ := fun u =>
    2 * (ctf * (4 * u + 4 + 1) ^ dtf) +
      c₀ * (2 * (4 * u + 4) + 1 + (c₁ * (4 * u + 4 + 1) ^ d₁ + 1) + 1) ^ d₀ + 4
  have ht_pb : PolynomiallyBounded tBound := by
    dsimp only [tBound]
    fun_prop
  refine ⟨tBound, ht_pb, hcomp.mono ?_, fun p => isQueryBounded_micaliVerifyRawWord hq p.1 p.2⟩
  rintro ⟨inp, rawProof⟩
  set u := inp.sigma + inp.reps + (enc inp.stmt).length
  have hhdr : (encMicaliRawInput enc inp).length ≤ 4 * u + 4 := by
    enc_len [encMicaliRawInput_apply, u]
  have htf_bound : tf (encMicaliRawInput enc inp).length ≤ ctf * (4 * u + 4 + 1) ^ dtf :=
    (htf_le _).trans (Nat.mul_le_mul_left ctf (Nat.pow_le_pow_left (by omega) dtf))
  have hcap_u : micaliMaxProofCap V inp.sigma inp.reps d inp.stmt ≤ c₁ * (4 * u + 4 + 1) ^ d₁ := by
    have hc := hcap_le inp
    simp only [encUnary_apply, List.length_replicate] at hc
    exact hc.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁))
  have hprep_len : (E_in (prepare (inp, rawProof))).length + 1 ≤
      2 * (4 * u + 4) + 1 + (c₁ * (4 * u + 4 + 1) ^ d₁ + 1) + 1 := by
    have := List.length_take_le (micaliMaxProofCap V inp.sigma inp.reps d inp.stmt + 1) rawProof
    enc_len [E_in, prepare]
  have htp_bound :
      tp₀ (prepare (inp, rawProof)) ≤
        c₀ * (2 * (4 * u + 4) + 1 + (c₁ * (4 * u + 4 + 1) ^ d₁ + 1) + 1) ^ d₀ :=
    (htp₀_le _).trans (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hprep_len d₀))
  dsimp only [tBound]
  omega

/-! #### Strict oracle-PPT and explicit `(t, q)` bounds for `micaliProveWord` -/

private theorem mem_support_merkleHashWord {σ : ℕ} {msg d : List Bool}
    (hd : d ∈ (merkleHashWord σ msg).support) : d.length = σ := by
  supp_cases hd [merkleHashWord] with ⟨raw, hraw, rfl⟩
  obtain ⟨w, -, rfl⟩ := hraw
  simp only [List.length_append, List.length_replicate, List.length_take]
  omega

private theorem isOraclePPTOn_merkleHashWord :
    IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => merkleHashWord p.1 p.2) := by
  realize_oracle_ppt [merkleHashWord]

private theorem isOraclePPTOn_merkleLeafLevelWord :
    IsOraclePPTOn (encProd encUnary (encList encBits)) (encList encBits)
      (fun p : ℕ × List (List Bool) => merkleLeafLevelWord p.1 p.2) := by
  have _ := isOraclePPTOn_merkleHashWord
  realize_oracle_ppt [merkleLeafLevelWord]

@[local oracle_ppt]
private theorem isOraclePPTOn_merkleParentsWord :
    IsOraclePPTOn (encProd encUnary (encList encBits)) (encList encBits)
      (fun p : ℕ × List (List Bool) => merkleParentsWord p.1 p.2) := by
  have _ := isOraclePPTOn_merkleHashWord
  realize_oracle_ppt [merkleParentsWord]

private theorem isOraclePPTOn_merkleRootLoop :
    IsOraclePPTOn (encProd (encProd encUnary (encList encBits)) (encList encBits))
      (encList encBits)
      (fun p : (ℕ × List (List Bool)) × List (List Bool) =>
        OracleComp.iterate (Nat.clog 2 p.1.2.length) (merkleParentsWord p.1.1) p.2) := by
  let encIn := encProd (encProd encUnary (encList encBits)) (encList encBits)
  let inv (p : (ℕ × List (List Bool)) × List (List Bool)) (_ : ℕ) (lvl : List (List Bool)) : Prop :=
    lvl.length ≤ p.2.length ∧ ∀ d ∈ lvl, d.length ≤ (encList encBits p.2).length + p.1.1
  have hstep : IsOraclePPTOn (encProd encIn (encList encBits)) (encList encBits)
      (fun q : ((ℕ × List (List Bool)) × List (List Bool)) × List (List Bool) =>
        merkleParentsWord q.1.1.1 q.2) :=
    isOraclePPTOn_merkleParentsWord.preprocess
      (prepare := fun q : ((ℕ × List (List Bool)) × List (List Bool)) × List (List Bool) =>
        (q.1.1.1, q.2))
      (by fun_prop)
  have hpres : ∀ p j lvl, j < Nat.clog 2 p.1.2.length → inv p j lvl →
      ∀ nxt ∈ (merkleParentsWord p.1.1 lvl).support, inv p (j + 1) nxt := by
    intro p j lvl _ hinv nxt hnxt
    have hfor := (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hnxt
    have hlen : nxt.length = lvl.length / 2 := by
      simpa [List.length_range] using hfor.length_eq.symm
    refine ⟨(hlen.le.trans (Nat.div_le_self _ _)).trans hinv.1, fun d hd => ?_⟩
    obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.mp hd
    have hdk := mem_support_merkleHashWord (hfor.get (hfor.length_eq.symm ▸ hk) hk)
    omega
  have hsz : PolyBounded (fun p => (encIn p).length)
      (fun p => p.2.length * (2 * ((encList encBits p.2).length + p.1.1) + 1)) := by
    refine PolyBounded.of_forall_le 4 2 fun p => ?_
    have hlen_p2 : p.2.length ≤ (encList encBits p.2).length :=
      length_le_length_encList encBits p.2
    have hlen_enc : (encList encBits p.2).length ≤ (encIn p).length ∧
        p.1.1 ≤ (encIn p).length := by
      constructor <;> enc_len [encIn]
    nlinarith
  exact (IsOraclePPTOn.iterateWith_spec (input := encIn) (stateEncoding := encList encBits)
    (count := fun p => Nat.clog 2 p.1.2.length) (initial := fun p => p.2)
    (step := fun p lvl => merkleParentsWord p.1.1 lvl)
    (by realize_ppt) (by fun_prop) hstep inv
    (fun p => ⟨le_rfl, fun d hd => by
      have := SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
        p.2 d hd
      simp only [encBits_apply] at this
      omega⟩)
    hpres hsz fun p j lvl _ hinv =>
      (length_encList_le encBits lvl hinv.2).trans (Nat.mul_le_mul_right _ hinv.1)).1

@[local oracle_ppt]
private theorem isOraclePPTOn_merkleRootWord :
    IsOraclePPTOn (encProd encUnary (encList encBits)) encBits
      (fun p : ℕ × List (List Bool) => merkleRootWord p.1 p.2) := by
  have _ := isOraclePPTOn_merkleLeafLevelWord
  have _ := isOraclePPTOn_merkleRootLoop
  realize_oracle_ppt [merkleRootWord]

private abbrev merklePathStateEnc : List (List Bool) × ℕ × List (List Bool) ↪ List Bool :=
  encProd (encList encBits) (encProd encUnary (encList encBits))

private theorem isOraclePPTOn_merklePathStepWord :
    IsOraclePPTOn (encProd encUnary merklePathStateEnc) merklePathStateEnc
      (fun p : ℕ × (List (List Bool) × ℕ × List (List Bool)) => merklePathStepWord p.1 p.2) := by
  realize_oracle_ppt [merklePathStepWord, merkleSibling, ForMathlib.Nat.pairSwap]

private theorem isOraclePPTOn_merklePathLoop :
    IsOraclePPTOn (encProd (encProd encUnary (encList encBits)) merklePathStateEnc)
      merklePathStateEnc
      (fun p : (ℕ × List (List Bool)) × (List (List Bool) × ℕ × List (List Bool)) =>
        OracleComp.iterate (Nat.clog 2 p.1.2.length) (merklePathStepWord p.1.1) p.2) := by
  let encIn := encProd (encProd encUnary (encList encBits)) merklePathStateEnc
  let inv (p : (ℕ × List (List Bool)) × (List (List Bool) × ℕ × List (List Bool))) (j : ℕ)
      (st : List (List Bool) × ℕ × List (List Bool)) : Prop :=
    st.1.length ≤ p.2.1.length ∧ (∀ d ∈ st.1, d.length ≤ (encIn p).length) ∧
      st.2.1 ≤ p.2.2.1 ∧ st.2.2.length ≤ p.2.2.2.length + j ∧
        ∀ d ∈ st.2.2, d.length ≤ (encIn p).length
  have hstep := isOraclePPTOn_merklePathStepWord.preprocess
    (ComputableInPolyTime.pair (enc₁ := encUnary) (enc₂ := merklePathStateEnc)
      ((ComputableInPolyTime.fst encUnary (encList encBits)).comp
        ((ComputableInPolyTime.fst (encProd encUnary (encList encBits)) merklePathStateEnc).comp
          (ComputableInPolyTime.fst encIn merklePathStateEnc)))
      (ComputableInPolyTime.snd encIn merklePathStateEnc))
  have hpres : ∀ p j st, j < Nat.clog 2 p.1.2.length → inv p j st →
      ∀ nxt ∈ (merklePathStepWord p.1.1 st).support, inv p (j + 1) nxt := by
    intro p j ⟨lvl, pos, path⟩ _ hinv nxt hnxt
    supp_cases hnxt [merklePathStepWord] with ⟨parents, hpar, rfl⟩
    have hfor := (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hpar
    refine ⟨((by simpa [List.length_range] using hfor.length_eq.symm :
        parents.length = lvl.length / 2).le.trans (Nat.div_le_self _ _)).trans hinv.1,
      fun d hd => by
        obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.mp hd
        have hdk := mem_support_merkleHashWord (hfor.get (hfor.length_eq.symm ▸ hk) hk)
        exact hdk.le.trans (by enc_len [encIn, merklePathStateEnc]),
      (Nat.div_le_self _ _).trans hinv.2.2.1,
      by simpa only [List.length_append, List.length_singleton, ← Nat.add_assoc] using
        Nat.add_le_add_right hinv.2.2.2.1 1,
      fun d hd => ?_⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact hinv.2.2.2.2 d hd
    · rw [List.mem_singleton.mp hd, List.getD_eq_getElem?_getD]
      cases hget : lvl[merkleSibling pos]? with
      | none => simp
      | some y => exact hinv.2.1 y (List.mem_of_getElem? hget)
  have helem (xs : List (List Bool)) {d : List Bool} (hd : d ∈ xs) :
      d.length ≤ (encList encBits xs).length :=
    SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) xs d hd
  exact (IsOraclePPTOn.iterateWith_spec (input := encIn) (stateEncoding := merklePathStateEnc)
    (count := fun p => Nat.clog 2 p.1.2.length) (initial := fun p => p.2)
    (step := fun p st => merklePathStepWord p.1.1 st)
    (by realize_ppt) (ComputableInPolyTime.snd _ _) hstep inv
    (fun p => ⟨le_rfl, fun d hd => (helem _ hd).trans (by enc_len [encIn, merklePathStateEnc]),
      le_rfl, by simp, fun d hd => (helem _ hd).trans (by enc_len [encIn, merklePathStateEnc])⟩)
    hpres (PolyBounded.of_forall_le 16 2 fun _ => le_rfl) fun p j st hj hinv => by
      have h1 := (length_encList_le encBits st.1 hinv.2.1).trans (Nat.mul_le_mul_right _ hinv.1)
      have hclog : Nat.clog 2 p.1.2.length ≤ p.1.2.length :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_self (by decide)).le
      have h2 := (length_encList_le encBits st.2.2 hinv.2.2.2.2).trans
        (Nat.mul_le_mul_right _ (hinv.2.2.2.1.trans (Nat.add_le_add_left (hj.trans hclog) _)))
      have hlen : p.2.1.length ≤ (encIn p).length ∧ p.2.2.2.length ≤ (encIn p).length ∧
          p.1.2.length ≤ (encIn p).length ∧ st.2.1 ≤ (encIn p).length :=
        ⟨(length_le_length_encList encBits _).trans (by enc_len [encIn, merklePathStateEnc]),
         (length_le_length_encList encBits _).trans (by enc_len [encIn, merklePathStateEnc]),
         (length_le_length_encList encBits _).trans (by enc_len [encIn, merklePathStateEnc]),
         hinv.2.2.1.trans (by enc_len [encIn, merklePathStateEnc])⟩
      have hst : (merklePathStateEnc st).length ≤ 2 * (encList encBits st.1).length + 1 +
          (2 * st.2.1 + 1 + (encList encBits st.2.2).length) := by enc_len [merklePathStateEnc]
      nlinarith).1

private theorem isOraclePPTOn_merklePathWord :
    IsOraclePPTOn (encProd encUnary (encProd (encList encBits) encUnary)) (encList encBits)
      (fun p : ℕ × List (List Bool) × ℕ => merklePathWord p.1 p.2.1 p.2.2) := by
  have _ := isOraclePPTOn_merkleLeafLevelWord
  have _ := isOraclePPTOn_merklePathLoop
  realize_oracle_ppt [merklePathWord]

private theorem isOraclePPTOn_kilianOpenWord
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    IsOraclePPTOn
      (encProd (encProd encUnary enc) (encProd encBits encBits)) (encList encKilianOpening)
      (fun p : (ℕ × α) × (List Bool × List Bool) =>
        kilianOpenWord V p.1.1 p.1.2 p.2.1 p.2.2) := by
  have _ := PCPVerifier.isPolyTime_queryTable hV hcoins
  have _ := hV.queries
  have _ := isOraclePPTOn_merklePathWord
  realize_oracle_ppt [kilianOpenWord, kilianLeaves, kilianTable, kilianPosition]

private theorem isOraclePPTOn_kilianRespondWord
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    IsOraclePPTOn
      (encProd (encProd encUnary enc) (encProd encBits (encList encBits))) encKilianResponse
      (fun p : (ℕ × α) × (List Bool × List (List Bool)) =>
        kilianRespondWord V p.1.1 p.1.2 p.2.1 p.2.2) := by
  have _ := isOraclePPTOn_kilianOpenWord hV hcoins
  realize_oracle_ppt [kilianRespondWord]

/-- `micaliProveWord` is strict oracle PPT in its full input `(inp, table)`. -/
theorem isOraclePPTOn_micaliProveWord
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    IsOraclePPTOn (encProd (encMicaliRawInput enc) encBits) encMicaliProof
      (micaliProveWord V enc c) := by
  have _ := PCPVerifier.isPolyTime_queryTable hV hcoins
  have _ := hV.coins
  have _ := isOraclePPTOn_kilianRespondWord hV hcoins
  realize_oracle_ppt [micaliProveWord, kilianLeaves, kilianTable, micaliFSReplyCap]

private theorem isQueryBounded_merkleLeafLevelWord (σ : ℕ) (leaves : List (List Bool)) :
    ProbOracleComp.IsQueryBounded (merkleLeafLevelWord σ leaves)
      (2 ^ Nat.clog 2 leaves.length) := by
  simpa [merkleLeafLevelWord] using
    OracleComp.IsCostBounded.mapM (inputs := List.range (2 ^ Nat.clog 2 leaves.length)) (n := 1)
      fun _ _ => ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

private theorem isQueryBounded_merkleParentsWord (σ : ℕ) (level : List (List Bool)) :
    ProbOracleComp.IsQueryBounded (merkleParentsWord σ level) (level.length / 2) := by
  simpa [merkleParentsWord] using
    OracleComp.IsCostBounded.mapM (inputs := List.range (level.length / 2)) (n := 1) fun _ _ =>
      ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

private theorem isQueryBounded_iterate_merkleParentsWord (σ : ℕ) :
    ∀ (j : ℕ) (lvl : List (List Bool)),
      ProbOracleComp.IsQueryBounded (OracleComp.iterate j (merkleParentsWord σ) lvl) lvl.length
  | 0, lvl => .pure lvl lvl.length
  | j + 1, lvl => by
    rw [OracleComp.iterate_succ_bind]
    refine ((isQueryBounded_merkleParentsWord σ lvl).bind_on_support (m := lvl.length / 2)
      fun nxt hnxt => ?_).mono (by omega)
    have hlen : nxt.length = lvl.length / 2 := by
      simpa [merkleParentsWord] using
        ((OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hnxt).length_eq.symm
    exact (isQueryBounded_iterate_merkleParentsWord σ j nxt).mono (by rw [hlen])

private theorem length_of_mem_support_merkleLeafLevelWord {σ : ℕ}
    {leaves lvl0 : List (List Bool)}
    (hlvl0 : lvl0 ∈ (merkleLeafLevelWord σ leaves).support) :
    lvl0.length = 2 ^ Nat.clog 2 leaves.length := by
  simpa [merkleLeafLevelWord] using
    ((OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hlvl0).length_eq.symm

private theorem isQueryBounded_merkleRootWord (σ : ℕ) (leaves : List (List Bool)) :
    ProbOracleComp.IsQueryBounded (merkleRootWord σ leaves) (2 * 2 ^ Nat.clog 2 leaves.length) := by
  refine ((isQueryBounded_merkleLeafLevelWord σ leaves).bind_on_support
    (m := 2 ^ Nat.clog 2 leaves.length) fun lvl0 hlvl0 => ?_).mono (by omega)
  exact ((isQueryBounded_iterate_merkleParentsWord σ (Nat.clog 2 leaves.length) lvl0).mono
    (length_of_mem_support_merkleLeafLevelWord hlvl0).le).bind fun top => .pure (top.headD []) 0

private theorem isQueryBounded_iterate_merklePathStepWord (σ : ℕ) :
    ∀ (j : ℕ) (st : List (List Bool) × ℕ × List (List Bool)),
      ProbOracleComp.IsQueryBounded (OracleComp.iterate j (merklePathStepWord σ) st) st.1.length
  | 0, st => .pure st st.1.length
  | j + 1, ⟨lvl, pos, path⟩ => by
    rw [OracleComp.iterate_succ_bind]
    have hstep : ProbOracleComp.IsQueryBounded (merklePathStepWord σ (lvl, pos, path))
        (lvl.length / 2) := (isQueryBounded_merkleParentsWord σ lvl).bind fun _ => .pure _ 0
    refine (hstep.bind_on_support (m := lvl.length / 2) fun st' hst' => ?_).mono (by
      dsimp only
      omega)
    supp_cases hst' [merklePathStepWord] with ⟨parents, hpar, rfl⟩
    have hlen : parents.length = lvl.length / 2 := by
      simpa [merkleParentsWord] using
        ((OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hpar).length_eq.symm
    exact (isQueryBounded_iterate_merklePathStepWord σ j _).mono (by
      dsimp only
      rw [hlen])

private theorem isQueryBounded_merklePathWord (σ : ℕ) (leaves : List (List Bool)) (i : ℕ) :
    ProbOracleComp.IsQueryBounded (merklePathWord σ leaves i)
      (2 * 2 ^ Nat.clog 2 leaves.length) := by
  refine ((isQueryBounded_merkleLeafLevelWord σ leaves).bind_on_support
    (m := 2 ^ Nat.clog 2 leaves.length) fun lvl0 hlvl0 => ?_).mono (by omega)
  exact ((isQueryBounded_iterate_merklePathStepWord σ (Nat.clog 2 leaves.length)
    (lvl0, i, [])).mono (length_of_mem_support_merkleLeafLevelWord hlvl0).le).bind
      fun st => .pure st.2.2 0

/-- Unconditional query-count bound for `micaliProveWord`: across **all** arbitrary word handlers,
`micaliProveWord` issues at most `1 + (1 + inp.reps * d) * (2 * 2 ^ kilianDepth V inp.stmt)`
queries. -/
theorem isQueryBounded_micaliProveWord {V : PCPVerifier α} {enc : α ↪ List Bool} {c d : ℕ}
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (inp : MicaliRawInput α) (table : List Bool) :
    ProbOracleComp.IsQueryBounded (micaliProveWord V enc c (inp, table))
      (1 + (1 + inp.reps * d) * (2 * 2 ^ kilianDepth V inp.stmt)) := by
  rw [show 1 + (1 + inp.reps * d) * (2 * 2 ^ kilianDepth V inp.stmt) =
      2 * 2 ^ kilianDepth V inp.stmt + (1 + inp.reps * (d * (2 * 2 ^ kilianDepth V inp.stmt)))
    by ring]
  unfold micaliProveWord
  dsimp only
  have hroot : ProbOracleComp.IsQueryBounded
      (merkleRootWord inp.sigma (kilianLeaves (kilianTable V inp.stmt table)))
      (2 * 2 ^ kilianDepth V inp.stmt) := by
    simpa [kilianLeaves, kilianDepth] using
      isQueryBounded_merkleRootWord inp.sigma (kilianLeaves (kilianTable V inp.stmt table))
  refine hroot.bind fun root => ?_
  rw [Nat.add_comm 1]
  refine ProbOracleComp.isCostBounded_query_map_bind fun fsWord => ?_
  set ρs := (((Decoder.list Decoder.bits).decode fsWord).take inp.reps ++
      List.replicate (inp.reps - ((Decoder.list Decoder.bits).decode fsWord).length) []).map
    fun (ρ : List Bool) =>
      ρ.take (V.coins inp.stmt) ++ List.replicate (V.coins inp.stmt - ρ.length) false
  have hρs_len : ρs.length = inp.reps := by
    simp only [ρs, List.length_map, List.length_append, List.length_take, List.length_replicate]
    omega
  have hresp : ProbOracleComp.IsQueryBounded
      (kilianRespondWord V inp.sigma inp.stmt table ρs)
      (inp.reps * (d * (2 * 2 ^ kilianDepth V inp.stmt))) := by
    rw [← hρs_len]
    refine OracleComp.IsCostBounded.mapM fun ρ hρ => ?_
    obtain ⟨ρ', -, rfl⟩ := List.mem_map.mp hρ
    have hρlen : (ρ'.take (V.coins inp.stmt) ++
        List.replicate (V.coins inp.stmt - ρ'.length) false).length = V.coins inp.stmt := by
      simp only [List.length_append, List.length_take, List.length_replicate]
      omega
    refine (OracleComp.IsCostBounded.mapM (n := 2 * 2 ^ kilianDepth V inp.stmt) fun a _ => ?_).mono
      (Nat.mul_le_mul_right _ (hq inp.stmt _ hρlen))
    simpa [kilianLeaves, kilianDepth] using
      (isQueryBounded_merklePathWord inp.sigma (kilianLeaves (kilianTable V inp.stmt table))
        (kilianPosition V inp.stmt a)).bind fun path =>
          OracleComp.IsCostBounded.pure
            (⟨(kilianTable V inp.stmt table).getD (kilianPosition V inp.stmt a) false, path⟩ :
              MerkleOpening Bool) 0
  exact hresp.bind fun resp =>
    OracleComp.IsCostBounded.pure (⟨root, resp⟩ : MicaliProof) 0

/-- **Uniform worst-case native ROM honest prover halting time and query complexity**: for any
polynomial-time PCP verifier `V` (`O(log |enc x|)` coins, `≤ d` queries) and polynomial-time
witness compiler `compile`, there is one fixed halting oracle machine `MultiTapePTM` computing
`(inp, w) ↦ micaliProveWord V enc c (inp, compile (inp.stmt, w))` in halting step count polynomial
in `inp.sigma + inp.reps + |enc inp.stmt| + w.length` and at most
`1 + (1 + inp.reps * d) * (2 * 2 ^ kilianDepth V inp.stmt)` queries across **all** stateful word
handlers. -/
theorem computesOracleInTimeAndQueriesOn_micaliProveWord
    {V : PCPVerifier α} (hV : V.PolyTime enc) {c d : ℕ}
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1))
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    {compile : α × List Bool → List Bool}
    (hcompile : ComputableInPolyTime compile (encProd enc encBits) encBits) :
    ∃ tBound : ℕ → ℕ, PolynomiallyBounded tBound ∧
      ComputesOracleInTimeAndQueriesOn (encProd (encMicaliRawInput enc) encBits) encMicaliProof
        (fun p => tBound (p.1.sigma + p.1.reps + (enc p.1.stmt).length + p.2.length))
        (fun p => 1 + (1 + p.1.reps * d) * (2 * 2 ^ kilianDepth V p.1.stmt))
        (fun p => micaliProveWord V enc c (p.1, compile (p.1.stmt, p.2))) := by
  let E_in := encProd (encMicaliRawInput enc) encBits
  have hcomp_ppt : IsOraclePPTOn E_in encMicaliProof
      (fun p => micaliProveWord V enc c (p.1, compile (p.1.stmt, p.2))) :=
    (isOraclePPTOn_micaliProveWord hV hcoins).preprocess
      (prepare := fun p : MicaliRawInput α × List Bool => (p.1, compile (p.1.stmt, p.2)))
      (by realize_ppt)
  obtain ⟨tp₀, htp₀_pb, hcore⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hcomp_ppt
  obtain ⟨c₀, d₀, htp₀_le⟩ := htp₀_pb.exists_le
  let tBound : ℕ → ℕ := fun u => c₀ * (8 * u + 12) ^ d₀
  have ht_pb : PolynomiallyBounded tBound := by
    dsimp only [tBound]
    fun_prop
  refine ⟨tBound, ht_pb, hcore.mono ?_,
    fun p => isQueryBounded_micaliProveWord hq p.1 (compile (p.1.stmt, p.2))⟩
  rintro ⟨inp, w⟩
  have hlen : (E_in (inp, w)).length + 1 ≤
      8 * (inp.sigma + inp.reps + (enc inp.stmt).length + w.length) + 12 := by
    enc_len [E_in, encMicaliRawInput_apply]
  exact (htp₀_le _).trans (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hlen d₀))

end FunctionOracleComplexity

section RawSoundness

variable {α : Type}

/-- Honest Micali ROM experiment evaluating the raw bounded-prefix verifier
`micaliVerifyRawBounded` on the framed encoding `encMicaliProof proof` produced by `micaliProve`. -/
noncomputable def micaliHonestRawGame [DecidableEq α] (V : PCPVerifier α) (x : α)
    (table : List Bool) (σ m : ℕ) : PMF Bool :=
  (OracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m)) (do
    let proof ← micaliProve V x table
    micaliVerifyRawBounded V σ m x (encMicaliProof proof)) (fun _ => none)).map Prod.fst

/-- **Perfect raw completeness of Micali's construction in the random oracle model**: if
`V.tableVerifier (x, table) = true`, then for every digest width `σ` and repetition count `m`,
the honest raw bounded verifier `micaliVerifyRawBounded` accepts `encMicaliProof proof` with
probability `1`. -/
theorem micaliHonestRawGame_eq_pure_true [DecidableEq α] (V : PCPVerifier α) {x : α}
    {table : List Bool} (htable : V.tableVerifier (x, table) = true) (σ m : ℕ) :
    micaliHonestRawGame V x table σ m = PMF.pure true := by
  unfold micaliHonestRawGame
  refine OracleComp.map_fst_runWith_answer_eq_pure (micaliOracleDist V σ m) _ true fun h hh => ?_
  have hsplit : h = micaliOracle (fun msg => h (.inl msg)) (fun xrt => h (.inr xrt)) :=
    funext fun q => by cases q <;> rfl
  rw [hsplit]
  have hlen : ∀ y, (h (.inl y)).length = σ := fun y =>
    BitString.length_of_mem_support_uniformList (hh (.inl y))
  have hmem := hh (.inr (x, kilianCommit (fun _ => fun msg => h (.inl msg)) V [] x table))
  simp only [micaliOracleDist, kilianChallenges, ProbComp.mem_support_replicate_iff] at hmem
  have hρs : ∀ ρ ∈ h (.inr (x, kilianCommit (fun _ => fun msg => h (.inl msg)) V [] x table)),
      ρ.length = V.coins x := fun ρ hρ =>
    BitString.length_of_mem_support_uniformList (by simpa using hmem.2 ρ hρ)
  simp only [OracleComp.evalPure_bind, evalPure_micaliProve, evalPure_micaliVerifyRawBounded]
  exact micaliVerifyRawBoundedPure_micaliProvePure_eq_true hlen htable hmem.1 hρs

open Classical in
/-- Native raw-byte Micali soundness program: runs a randomized raw cheating prover
`P : ProbOracleComp (MicaliSpec α) (α × List Bool)` returning `(x, rawProof)`, checks
`micaliVerifyRawBounded V σ m x rawProof`, and returns `true` when `x ∉ L` and the verifier
accepts. -/
noncomputable def micaliRawSoundnessProg (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (P : ProbOracleComp (MicaliSpec α) (α × List Bool)) :
    ProbOracleComp (MicaliSpec α) Bool := do
  let (x, rawProof) ← P
  let ok ← OracleComp.liftRight (spec₁ := unifSpec) (micaliVerifyRawBounded V σ m x rawProof)
  return decide (x ∉ L) && ok

/-- Native raw-byte Micali ROM soundness experiment against the shared lazy random oracle
`RandomOracle.answer (micaliOracleDist V σ m)` starting from an empty cache, with fresh private
coins for `P`. -/
noncomputable def micaliRawSoundnessGame [DecidableEq α] (V : PCPVerifier α) (L : Set α)
    (P : ProbOracleComp (MicaliSpec α) (α × List Bool)) (σ m : ℕ) : PMF Bool :=
  (ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
    (micaliRawSoundnessProg V L σ m P) (fun _ => none)).map Prod.fst

private noncomputable def sanitizeRaw (V : PCPVerifier α) (σ m d : ℕ)
    (x : α) (rawProof : List Bool) : MicaliProof :=
  let prf := micaliProofDecoder.decode rawProof
  if micaliHasRootPrefix σ rawProof = true ∧
      rawProof.length ≤ micaliMaxProofCap V σ m d x ∧
      prf.response.length = m ∧
      ∀ ans ∈ prf.response, ans.length ≤ d ∧ ∀ o ∈ ans, o.path.length = kilianDepth V x then
    prf
  else
    ⟨undelimit (rawProof.take (2 * σ + 1)), []⟩

private theorem isCostBounded_micaliMTCost_micaliVerify_sanitizeRaw (V : PCPVerifier α)
    (σ m d : ℕ) (x : α) (rawProof : List Bool) :
    OracleComp.IsCostBounded micaliMTCost
      (micaliVerify V x (sanitizeRaw V σ m d x rawProof))
      (m * d * (kilianDepth V x + 1)) := by
  classical
  unfold micaliVerify sanitizeRaw
  refine (OracleComp.IsCostBounded.query (spec := MicaliSpec α) (cost := micaliMTCost)
    (.inr _)).bind_zero_left fun ρs => ?_
  dsimp only
  split_ifs with hsan
  · have hkv : OracleComp.IsQueryBounded
        (kilianVerifyProg V x (micaliProofDecoder.decode rawProof).root ρs
          (micaliProofDecoder.decode rawProof).response)
        (m * (d * (kilianDepth V x + 1))) :=
      isCostBounded_mapM_zip_bind_pure (by
          rw [List.length_zip, hsan.2.2.1]
          exact Nat.min_le_right _ _)
        fun ⟨ρ, answers⟩ hmem => by
          have hansProps := hsan.2.2.2 answers (List.of_mem_zip hmem).2
          refine isCostBounded_mapM_zip_bind_pure
            ((List.length_zip ▸ Nat.min_le_right _ _).trans hansProps.1)
            fun ⟨a, o⟩ _ =>
              isQueryBounded_merkleVerifyProg (kilianDepth V x)
                (micaliProofDecoder.decode rawProof).root (kilianPosition V x a)
                [o.leaf] o.path
    exact (Nat.mul_assoc m d _ ▸ hkv).liftLeft fun _ => le_rfl
  · simp only [kilianVerifyProg, List.zip_nil_right, List.mapM_nil, pure_bind]
    exact ((OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)).liftLeft fun _ => le_rfl

private theorem map_fst_runWith_micaliVerifyRawBounded_le {State : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    (V : PCPVerifier α) {σ m d : ℕ}
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (x : α) (rawProof : List Bool) (s : State) :
    (OracleComp.runWith oracle (micaliVerifyRawBounded V σ m x rawProof) s).map Prod.fst true ≤
      (OracleComp.runWith oracle
        (micaliVerify V x (sanitizeRaw V σ m d x rawProof)) s).map Prod.fst true := by
  classical
  by_cases hsan : micaliHasRootPrefix σ rawProof = true ∧
      rawProof.length ≤ micaliMaxProofCap V σ m d x ∧
      (micaliProofDecoder.decode rawProof).response.length = m ∧
      ∀ ans ∈ (micaliProofDecoder.decode rawProof).response,
        ans.length ≤ d ∧ ∀ o ∈ ans, o.path.length = kilianDepth V x
  · have hroot : (micaliProofDecoder.decode rawProof).root =
        undelimit (rawProof.take (2 * σ + 1)) := by
      simpa [micaliProofDecoder, Decoder.map, Decoder.pair, Decoder.bits]
        using (undelimit_take_of_micaliHasRootPrefix hsan.1).2.2
    rw [sanitizeRaw, ite_eq_left hsan, micaliVerifyRawBounded, micaliVerify, hroot]
    simp only [hsan.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OracleComp.runWith_bind,
      OracleComp.liftRight_query, OracleComp.runWith_query, PMF.map_bind, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨ρs, s₁⟩ => mul_le_mul_right ?_ _
    split_ifs <;> simp
  · refine le_of_eq_of_le ((PMF.apply_eq_zero_iff _ _).mpr ?_) bot_le
    rw [PMF.mem_support_map_iff]
    rintro ⟨⟨_, s'⟩, hmem, rfl⟩
    apply hsan
    unfold micaliVerifyRawBounded at hmem
    split_ifs at hmem with hhas
    · simp at hmem
    · have hhas' : micaliHasRootPrefix σ rawProof = true := by simpa using hhas
      supp_cases hmem [OracleComp.runWith_bind, OracleComp.liftRight_query,
        OracleComp.runWith_query] with ⟨⟨ρs, s₁⟩, _, hrest⟩
      dsimp only at hrest
      have ⟨hch', hle, hst'⟩ :
          (ρs.length = m ∧ ∀ ρ ∈ ρs, ρ.length = V.coins x) ∧
            rawProof.length ≤ kilianRawProverCap V (List.replicate σ false) x ρs ∧
            kilianStructValid V x (undelimit (rawProof.take (2 * σ + 1))) ρs
              (micaliProofDecoder.decode rawProof).response = true := by
        split_ifs at hrest with hch hgt hcan hst
        iterate 4 · simp at hrest
        exact ⟨by simpa [Bool.and_eq_true, beq_iff_eq] using hch, not_lt.mp hgt,
          by simpa using hst⟩
      have hcap := kilianRawProverCap_le_micaliMaxProofCap V (σ := σ) hch'.1 fun ρ hρ =>
        hq x ρ (hch'.2 ρ hρ)
      simp only [kilianStructValid, kilianCheckStructValid, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hst'
      refine ⟨hhas', hle.trans hcap, hst'.1.trans hch'.1, fun ans hans => ?_⟩
      obtain ⟨ρ, hρ, hmemZip⟩ := mem_zip_of_mem_right hst'.1 hans
      have hpair := hst'.2 _ hmemZip
      exact ⟨hpair.1.1 ▸ hq x ρ (hch'.2 ρ hρ), fun o ho => (hpair.2 o ho).1⟩

/-- **Adaptive two-channel ROM soundness for bounded-prefix raw Micali proofs (on-support
budgets)**: for any PCP verifier `V` with per-repetition soundness error `≤ 1 / 2` outside `L` and
query complexity `≤ d`, and any randomized raw-byte cheating prover
`P : ProbOracleComp (MicaliSpec α) (α × List Bool)` making at most `t_MT` Merkle hash queries and
`t_FS` Fiat-Shamir queries on supported replies of `micaliOracleDist V σ m` such that every
on-support candidate output `(x, rawProof) ∈ (micaliProbClamp V σ m P).support` satisfies
`m * d * (kilianDepth V x + 1) ≤ q_V`, `micaliRawSoundnessGame` accepts a false statement with
probability at most
`(t_FS + 1) * (1 / 2) ^ m + (t_MT + q_V) * ((3 * (t_MT + q_V) + (t_FS + 1)) * (1 / 2 ^ σ))`. -/
-- game-spelling: exempt[ennreal-in-signature] (PMF ENNReal bridge; NNReal API in MicaliConcrete)
theorem micaliRawSoundness_bound_onSupport [DecidableEq α] (V : PCPVerifier α) (L : Set α)
    (σ m d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    {P : ProbOracleComp (MicaliSpec α) (α × List Bool)} {t_MT t_FS q_V : ℕ}
    (hMT : OracleComp.IsCostBounded micaliProbMTCost (micaliProbClamp V σ m P) t_MT)
    (hFS : OracleComp.IsCostBounded micaliProbFSCost (micaliProbClamp V σ m P) t_FS)
    (hdepth : ∀ x rawProof, (x, rawProof) ∈ (micaliProbClamp V σ m P).support →
      m * d * (kilianDepth V x + 1) ≤ q_V) :
    micaliRawSoundnessGame V L P σ m true ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  let Pc : ProbOracleComp (MicaliSpec α) (α × List Bool) := micaliProbClamp V σ m P
  let P' : ProbOracleComp (MicaliSpec α) (α × MicaliProof) := do
    let (x, rawProof) ← Pc
    return (x, sanitizeRaw V σ m d x rawProof)
  have hV' : ∀ x proof, (x, proof) ∈ P'.support →
      OracleComp.IsCostBounded micaliMTCost (micaliVerify V x proof) q_V := by
    intro x proof hmem
    supp_cases hmem [P'] with ⟨⟨x₀, rawProof⟩, hmemP, rfl, rfl⟩
    exact (isCostBounded_micaliMTCost_micaliVerify_sanitizeRaw V σ m d x rawProof).mono
      (hdepth x rawProof hmemP)
  have hgameEq : micaliRawSoundnessGame V L P σ m = micaliRawSoundnessGame V L Pc σ m := by
    simp only [micaliRawSoundnessGame, micaliRawSoundnessProg, ProbOracleComp.runWith_bind,
      runWith_answer_micaliProbClamp V σ m P (fun _ => none) (fun _ _ h => by simp at h), Pc]
  rw [hgameEq]
  refine le_trans ?_ (micaliSoundness_bound_of_prover_verifier V L σ m hsound
    (hMT.bind fun _ => OracleComp.IsCostBounded.pure _ 0)
    (hFS.bind fun _ => OracleComp.IsCostBounded.pure _ 0) hV')
  simp only [micaliRawSoundnessGame, micaliSoundnessGame, micaliRawSoundnessProg,
    micaliSoundnessProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_liftRight, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨x, rawProof⟩, s₁⟩ => mul_le_mul_right ?_ _
  simp only [PMF.pure_map]
  by_cases hxL : x ∈ L
  · simp [hxL]
  · simp only [hxL, not_false_eq_true, decide_true, Bool.true_and]
    simpa [PMF.map_apply] using
      map_fst_runWith_micaliVerifyRawBounded_le (RandomOracle.answer (micaliOracleDist V σ m)) V hq
        x rawProof s₁

/-- **Adaptive two-channel ROM soundness for bounded-prefix raw Micali proofs (all-replies
budgets)**: corollary of `micaliRawSoundness_bound_onSupport` for raw provers budgeted
unconditionally over all oracle replies. -/
theorem micaliRawSoundness_bound [DecidableEq α] (V : PCPVerifier α) (L : Set α) (σ m d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    {P : ProbOracleComp (MicaliSpec α) (α × List Bool)} {t_MT t_FS q_V : ℕ}
    (hMT : OracleComp.IsCostBounded micaliProbMTCost P t_MT)
    (hFS : OracleComp.IsCostBounded micaliProbFSCost P t_FS)
    (hdepth : ∀ x rawProof, (x, rawProof) ∈ P.support →
      m * d * (kilianDepth V x + 1) ≤ q_V) :
    micaliRawSoundnessGame V L P σ m true ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  micaliRawSoundness_bound_onSupport V L σ m d hsound hq
    (isCostBounded_micaliProbClamp_of_isCostBounded hMT)
    (isCostBounded_micaliProbClamp_of_isCostBounded hFS)
    fun x rawProof hmem => hdepth x rawProof (by
      rw [support_micaliProbClamp] at hmem
      exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) P hmem)

/-- **Native raw-byte Micali CS Proofs for arbitrary NP relations** (compare [Micali2000];
[ChiesaYogev2024], Construction 21.1.1 and Theorem 21.2.1; `locator not re-verified against primary
PDF`): every NP relation `R : NPRelation enc` admits a PCP verifier `V` (`≤ c * (log₂ |enc x| + 1)`
random coins, `≤ d` queries) and a polynomial-time witness compiler
`compile : α × List Bool → List Bool` such that:
1. `compile` compiles every `R`-witness into a compact table accepted by `V.tableVerifier`, and the
   raw bounded verifier `micaliVerifyRawBounded` accepts honest framed proofs with probability `1`
   (`micaliHonestRawGame_eq_pure_true`),
2. there is one fixed halting oracle machine (`MultiTapePTM`) implementing the composed honest
   prover `(inp, w) ↦ micaliProveWord V enc c (inp, compile (inp.stmt, w))` whose worst-case
   runtime is bounded by a polynomial `tProveBound (σ + m + |enc x| + |w|)` and whose query count
   is bounded by `1 + (1 + m * d) * (2 * 2 ^ kilianDepth V x) ≤ qProveBound (m + |enc x|)` across
   all stateful word handlers, bisimulating `micaliProve` on
   `RandomOracle.answer (micaliOracleDist V σ m)` from any valid cache, while `micaliProvePure`
   composed with `compile` runs in polynomial time for any fixed-width polynomial-time
   deterministic oracles,
3. there is one fixed halting oracle machine (`MultiTapePTM`) implementing `micaliVerifyRawWord`
   whose worst-case runtime is bounded by a single polynomial `tWordBound (σ + m + |enc x|)`
   uniformly over **all** arbitrary unbounded `rawProof : List Bool` and **all** stateful word
   handlers, using at most `1 + m * d * (kilianDepth V x + 1)` queries, and bisimulating
   `micaliVerifyRawBounded` on `RandomOracle.answer (micaliOracleDist V σ m)` from any valid
   cache,
4. `micaliRawSoundnessGame` satisfies the on-support `micaliRawSoundness_bound_onSupport`
   inequality against arbitrary randomized adaptive two-channel raw cheating provers
   `P : ProbOracleComp (MicaliSpec α) _` budgeted on supported replies of
   `micaliOracleDist V σ m`, and
5. both honest proof payload bits `micaliProofBits (micaliProvePure hTree hFS V x table)` and
   framed wire length `(encMicaliProof (micaliProvePure hTree hFS V x table)).length` fit within
   `C * (σ + m + 1)^2 * (Nat.log 2 |enc x| + 1)`. -/
theorem exists_micaliRawCSProof_of_npRelation [DecidableEq α] {enc : α ↪ List Bool}
    (R : NPRelation enc) :
    ∃ (V : PCPVerifier α) (compile : α × List Bool → List Bool) (c d : ℕ)
      (tProveBound qProveBound tWordBound : ℕ → ℕ),
      V.PolyTime enc ∧
      (∀ x, V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) ∧
      (∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) ∧
      ComputableInPolyTime compile (encProd enc encBits) encBits ∧
      PolynomiallyBounded tProveBound ∧
      PolynomiallyBounded qProveBound ∧
      ComputesOracleInTimeAndQueriesOn (encProd (encMicaliRawInput enc) encBits) encMicaliProof
        (fun p => tProveBound (p.1.sigma + p.1.reps + (enc p.1.stmt).length + p.2.length))
        (fun p => 1 + (1 + p.1.reps * d) * (2 * 2 ^ kilianDepth V p.1.stmt))
        (fun p => micaliProveWord V enc c (p.1, compile (p.1.stmt, p.2))) ∧
      (∀ m x, 1 + (1 + m * d) * (2 * 2 ^ kilianDepth V x) ≤ qProveBound (m + (enc x).length)) ∧
      (∀ σ m x table (cache : RandomOracle.Cache (MicaliSpec α)),
        (∀ q a, cache q = some a → a ∈ MicaliSupportReply V σ m q) →
        ProbOracleComp.runWith
            ((micaliWordCodec enc).functionOracle (RandomOracle.answer (micaliOracleDist V σ m)))
            (micaliProveWord V enc c (⟨σ, m, x⟩, table)) cache =
          OracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
            (micaliProve V x table) cache) ∧
      (∀ (σ : ℕ) (hTree : List Bool → List Bool) (hFS : α × List Bool → List (List Bool)),
        (∀ y, (hTree y).length = σ) →
        ComputableInPolyTime hTree encBits encBits →
        ComputableInPolyTime hFS (encProd enc encBits) (encList encBits) →
        ComputableInPolyTime
          (fun p : α × List Bool => encMicaliProof (micaliProvePure hTree hFS V p.1 (compile p)))
          (encProd enc encBits) encBits) ∧
      (∀ x, x ∈ R.language ↔ ∃ table, V.tableVerifier (x, table) = true) ∧
      (∀ x w, R.IsWitness x w → V.tableVerifier (x, compile (x, w)) = true) ∧
      (∀ x w, R.IsWitness x w →
        ∀ σ m, micaliHonestRawGame V x (compile (x, w)) σ m = PMF.pure true) ∧
      PolynomiallyBounded tWordBound ∧
      ComputesOracleInTimeAndQueriesOn (encProd (encMicaliRawInput enc) encBits) encBool
        (fun p => tWordBound (p.1.sigma + p.1.reps + (enc p.1.stmt).length))
        (fun p => 1 + p.1.reps * d * (kilianDepth V p.1.stmt + 1))
        (micaliVerifyRawWord V enc c d) ∧
      (∀ σ m x rawProof (cache : RandomOracle.Cache (MicaliSpec α)),
        (∀ w d', cache (.inl w) = some d' → d'.length = σ) →
        ProbOracleComp.runWith
            ((micaliWordCodec enc).functionOracle (RandomOracle.answer (micaliOracleDist V σ m)))
            (micaliVerifyRawWord V enc c d (⟨σ, m, x⟩, rawProof)) cache =
          OracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
            (micaliVerifyRawBounded V σ m x rawProof) cache) ∧
      (∀ (P : ProbOracleComp (MicaliSpec α) (α × List Bool)) (t_MT t_FS q_V σ m : ℕ),
        OracleComp.IsCostBounded micaliProbMTCost (micaliProbClamp V σ m P) t_MT →
        OracleComp.IsCostBounded micaliProbFSCost (micaliProbClamp V σ m P) t_FS →
        (∀ x rawProof, (x, rawProof) ∈ (micaliProbClamp V σ m P).support →
          m * d * (kilianDepth V x + 1) ≤ q_V) →
        micaliRawSoundnessGame V R.language P σ m true ≤
          ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
            ((t_MT + q_V : ℕ) : ℝ≥0∞) *
              (((3 * (t_MT + q_V) + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))) ∧
      ∃ C : ℕ, ∀ (σ m : ℕ) (hTree : List Bool → List Bool)
        (hFS : α × List Bool → List (List Bool)) (x : α) (table : List Bool),
        (∀ y, (hTree y).length = σ) →
        (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m →
        (∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x) →
          micaliProofBits (micaliProvePure hTree hFS V x table) ≤
            C * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) ∧
          (encMicaliProof (micaliProvePure hTree hFS V x table)).length ≤
            C * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) := by
  obtain ⟨V, compile, c, d, hV, hpcp, hcompile, hacc⟩ := exists_pcpVerifier_of_npRelation enc R
  have hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d := fun x ρ hρ => by
    simpa using hpcp.length_queries_le x ρ hρ
  obtain ⟨tProveBound, htP_pb, hprove⟩ :=
    computesOracleInTimeAndQueriesOn_micaliProveWord hV hpcp.coins_le hq hcompile
  obtain ⟨tWordBound, ht_pb, hword⟩ :=
    computesOracleInTimeAndQueriesOn_micaliVerifyRawWord hV hpcp.coins_le hq
  let qProveBound : ℕ → ℕ := fun u => 1 + (1 + u * d) * (2 * (2 * ((2 * u + 2) ^ c * d) + 1))
  have hqP_pb : PolynomiallyBounded qProveBound := by
    dsimp only [qProveBound]
    fun_prop
  refine ⟨V, compile, c, d, tProveBound, qProveBound, tWordBound, hV, hpcp.coins_le, hq, hcompile,
    htP_pb, hqP_pb, hprove, fun m x => ?_,
    fun σ m x table cache hcache =>
      runWith_functionOracle_micaliProveWord_randomOracle hpcp.coins_le x table cache hcache,
    fun σ hTree hFS hlen hTreePoly hFSPoly => ?_,
    hpcp.mem_iff_exists_tableVerifier, hacc,
    fun x w hw σ m => micaliHonestRawGame_eq_pure_true V (hacc x w hw) σ m,
    ht_pb, hword,
    fun σ m x rawProof cache hcache =>
      runWith_functionOracle_micaliVerifyRawWord_randomOracle hpcp.coins_le hq x rawProof cache
        hcache,
    fun P t_MT t_FS q_V σ m hMT hFS hdepth =>
      micaliRawSoundness_bound_onSupport V R.language σ m d hpcp.sound hq hMT hFS hdepth,
    max (1 + d + d * c + d * Nat.clog 2 d) (3 + 2 * d * (7 + 4 * c + 4 * Nat.clog 2 d)),
    fun σ m hTree hFS x table hlen hm hρs =>
      ⟨(micaliProofBits_micaliProvePure_le_log hlen hm hρs (fun ρ hρ => hq x ρ hρ)
          (hpcp.coins_le x)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (le_max_left _ _))),
        (length_encMicaliProof_micaliProvePure_le_log hlen hm hρs (fun ρ hρ => hq x ρ hρ)
          (hpcp.coins_le x)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (le_max_right _ _)))⟩⟩
  · exact Nat.add_le_add_left (micaliProve_mtQueries_le_poly (hpcp.coins_le x) (hq x) m) 1
  · have hpure := computableInPolyTime_micaliProvePure hlen hTreePoly hFSPoly hV hpcp.coins_le
    have hcomp : ComputableInPolyTime
        (fun p : α × List Bool =>
          let prf := micaliProvePure hTree hFS V p.1 (compile p)
          (prf.root, prf.response))
        (encProd enc encBits) (encProd encBits encKilianResponse) :=
      hpure.comp (by realize_ppt : ComputableInPolyTime (fun p : α × List Bool => (p.1, compile p))
        (encProd enc encBits) (encProd enc encBits))
    exact hcomp.of_enc_eq fun p => by simp [encMicaliProof_apply]

end RawSoundness

end FunctionOracleVerifier

end Cslib.Crypto
