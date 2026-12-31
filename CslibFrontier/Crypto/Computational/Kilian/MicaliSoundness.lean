/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.Micali
public import CslibFrontier.Crypto.Computational.Kilian.Soundness
public import CslibFrontier.Crypto.Computational.Kilian.Succinct
public import CslibFrontier.Crypto.Computational.MerkleTree.ROMExtract
public import CslibFrontier.Computability.Complexity.Classes.NP.Relation
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Sum
import CslibFrontier.Computability.PCP.Completeness
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Soundness of Micali's Computationally Sound Proofs in the Random Oracle Model

This module proves an explicit soundness bound for an unsalted, two-channel adaptation of
Micali's non-interactive random-oracle compilation of Kilian's protocol ([Micali2000];
[ChiesaYogev2024], Construction 21.1.1 and Theorem 21.2.1, printed pp. 239–242) by
combining the straight-line Merkle trace extractor of
`CslibFrontier/Crypto/Computational/MerkleTree/ROMExtract.lean` with a union bound over the
Fiat–Shamir challenge queries:

1. **Pure / fixed-trace soundness bridge (`micaliVerifyPure_sound_of_traceCollisionFree`).**
   Given a deterministic Merkle hash `H k` (or unkeyed `hTree`), a Fiat–Shamir oracle `hFS`, and a
   recorded Merkle query-answer trace `tr : List (List Bool × List Bool)`: if `tr` is
   collision-free (`TraceCollisionFree tr`) and records every hash evaluation along the openings of
   `proof : MicaliProof` (`AllOpeningsQueriedInTrace`), then whenever `micaliVerifyPure` accepts
   `(x, proof)`, the PCP verifier `V` accepts the single extracted proof
   `micaliExtractProof V tr x proof.root` on every challenge string `ρ ∈ hFS (x, proof.root)` of
   length `V.coins x`. Equivalently, an accepting Micali proof whose opened paths lie in `tr`
   either exhibits a collision in `tr` (`¬ TraceCollisionFree tr`, from which
   `extractTraceCollision` extracts a concrete hash collision when `TraceConsistentWith (H k) tr`)
   or convinces `V` on the extracted PCP proof
   (`not_traceCollisionFree_or_accepts_of_micaliVerifyPure`,
   `exists_collision_of_micaliVerifyPure_of_rejects`).
2. **Fiat–Shamir challenge union bound & two-stage ROM soundness
   (`toOuterMeasure_run_memoize_not_fsTraceSound_le`, `toOuterMeasure_twoStageMicali_le`).**
   For any false statement `x ∉ L` and any fixed Merkle root `rt` (which determines the extracted
   PCP proof `micaliExtractProof V tr x rt` from `tr`), a fresh challenge draw
   `ρs ← kilianChallenges V m x` makes `V` accept on all `m` repetitions with probability at most
   `(1 / 2) ^ m` (`toOuterMeasure_kilianChallenges_accepts_le`, shared with Kilian soundness in
   `CslibFrontier.Crypto.Computational.Kilian.Soundness`). Across at most `Q_FS` queries to
   the lazy Fiat–Shamir oracle, the probability that any queried `(x, rt)` with `x ∉ L` passes all
   `m` PCP repetitions against `micaliExtractProof V tr x rt` is at most `Q_FS * (1 / 2) ^ m`.
   Combining this bound with `toOuterMeasure_run_memoize_not_traceCollisionFree_le` bounds a
   two-stage execution (a `Q_MT`-query Merkle phase followed by a `(t_FS + 1)`-query Fiat-Shamir
   phase) by `(t_FS + 1) * (1 / 2) ^ m + Q_MT * (Q_MT * (1 / 2 ^ σ))`.
3. **Full adaptive two-channel ROM soundness (`micaliSoundness_bound`).**
   When a randomized single-stage cheating prover
   `P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)` interleaves private coin sampling
   (`unifSpec`), Merkle hash queries (`Sum.inl`), and Fiat-Shamir queries (`Sum.inr`) arbitrarily,
   a fresh `σ`-bit Merkle digest preserves the extracted proof `micaliExtractProof V tr x rt` of
   every earlier Fiat-Shamir query `(x, rt)` unless it collides with an existing Merkle digest,
   inverts the left or right child of an existing Merkle query, or hits an earlier Fiat-Shamir root
   `rt` (`micaliExtractProof_cons_of_ne`), while private coin draws leave the ROM state unchanged
   and cost `0` on both oracle channels. Clamping oracle replies to the exact support
   `MicaliSupportReply V σ m` of `micaliOracleDist V σ m` (`micaliClamp`, `micaliProbClamp`) leaves
   every random-oracle execution unchanged (`runWith_answer_micaliProbClamp`) while relaxing query
   and output-support hypotheses so provers are never restricted on impossible off-support oracle
   replies. Bounding this joint bad event across `Q_MT` on-support Merkle queries and `t_FS + 1`
   on-support Fiat-Shamir queries yields the unconditional ROM soundness bound for this unsalted
   two-channel variant:
   `micaliSoundnessGame V L P σ m true ≤`
   `(t_FS + 1) * (1 / 2) ^ m + Q_MT * ((3 * Q_MT + (t_FS + 1)) * (1 / 2 ^ σ))`.
4. **Honest prover efficiency and unsalted two-channel CS proofs for NP
   (`exists_micaliCSProof_of_npRelation`, `exists_micaliCSProof_of_mem_NP`).** Combining this
   unsalted two-channel Micali construction with the PCP theorem and its witness compiler
   (`exists_pcpVerifier_of_npRelation`) gives unconditional non-interactive random-oracle CS proofs
   with polylogarithmic proof size for any NP relation `R : NPRelation enc` and every language
   `L ∈ NP`: `compile` maps arbitrary `R`-witnesses to accepted compact tables in polynomial time,
   `micaliProve` makes at most `1` Fiat-Shamir query and polynomially many Merkle queries on
   supported oracle replies (`isCostBounded_micaliFSCost_micaliClamp_micaliProve`,
   `isCostBounded_micaliMTCost_micaliClamp_micaliProve`), and `micaliProvePure` runs in polynomial
   time for any fixed-width polynomial-time deterministic oracles
   (`computableInPolyTime_micaliProvePure`).

The cited construction includes privacy parameters and a salt in the Fiat-Shamir query; here
that query is `(x, root)`. Part 2's auxiliary single-channel / two-stage lemmas operate on
deterministic `OracleComp` programs, whereas the full adaptive Micali ROM soundness theorems
(`micaliSoundness_bound`, `micaliSoundness_bound_of_prover_verifier_onSupport`,
`exists_micaliCSProof_of_npRelation`, `exists_micaliCSProof_of_mem_NP`) cover arbitrary randomized
`ProbOracleComp (MicaliSpec α)` cheating provers with private coins (`unifSpec`) budgeted only on
supported replies of `micaliOracleDist V σ m`. Our explicit error expression counts all Merkle
queries in the prover and verifier execution, including queries on malformed paths, and is not the
source's literal multi-extraction bound. Native word-oracle ROM runtime for both the honest prover
and the bounded-prefix raw verifier is established in
`CslibFrontier.Crypto.Computational.Kilian.MicaliRaw`.

## Main definitions

* `Cslib.Crypto.AllOpeningsQueriedInTrace`: all Merkle opening paths in a `KilianResponse` are
  recorded in a hash trace `tr`.
* `Cslib.Crypto.micaliExtractCompactTable`, `Cslib.Crypto.micaliExtractProof`: straight-line
  extraction of the compact bit table and full PCP proof from a Merkle trace `tr`.
* `Cslib.Crypto.FSTraceSound`, `Cslib.Crypto.MicaliGoodState`: soundness invariants on the
  Fiat-Shamir trace and combined `(tr_MT, tr_FS)` ROM state.
* `Cslib.Crypto.micaliMTCost`, `Cslib.Crypto.micaliFSCost`, `Cslib.Crypto.micaliProbMTCost`,
  `Cslib.Crypto.micaliProbFSCost`: per-channel query cost functions on `MicaliSpec α` and
  `probOracleSpec (MicaliSpec α)` (assigning cost `0` to private coin draws).
* `Cslib.Crypto.MicaliSupportReply`, `Cslib.Crypto.MicaliProbSupportReply`,
  `Cslib.Crypto.micaliClampReply`, `Cslib.Crypto.micaliClamp`, `Cslib.Crypto.micaliProbClamp`:
  reply-support predicates and semantics-preserving reply-clamping adapters matching
  `micaliOracleDist V σ m`.
* `Cslib.Crypto.micaliSoundnessProg`, `Cslib.Crypto.micaliSoundnessGame`,
  `Cslib.Crypto.micaliMemoize`: the Micali ROM soundness experiment and its list-cache handler.
* `Cslib.Crypto.micaliProofBits`: payload bit length of a `MicaliProof`.

## Main results

* `Cslib.Crypto.kilianVerify_sound_of_traceCollisionFree`,
  `Cslib.Crypto.micaliVerifyPure_sound_of_traceCollisionFree`,
  `Cslib.Crypto.not_traceCollisionFree_or_accepts_of_micaliVerifyPure`,
  `Cslib.Crypto.exists_collision_of_micaliVerifyPure_of_rejects`: pure fixed-trace soundness and
  dual collision extraction for Micali verification.
* `Cslib.Crypto.toOuterMeasure_run_memoize_not_fsTraceSound_le`,
  `Cslib.Crypto.toOuterMeasure_twoStageMicali_le`: Fiat-Shamir challenge union bound and two-stage
  ROM soundness bound.
* `Cslib.Crypto.micaliExtractProof_cons_of_ne`: invariance of extracted PCP proofs under
  non-inverting Merkle trace extensions.
* `Cslib.Crypto.support_micaliProbClamp`, `Cslib.Crypto.mem_support_answer_micaliOracleDist`,
  `Cslib.Crypto.runWith_answer_micaliProbClamp`,
  `Cslib.Crypto.micaliSoundness_bound`,
  `Cslib.Crypto.micaliSoundness_bound_of_prover_verifier_onSupport`,
  `Cslib.Crypto.micaliSoundness_bound_of_prover_verifier`: on-support reply-clamping equivalences
  and explicit ROM soundness bounds for the unsalted two-channel variant against adaptive
  randomized cheating provers.
* `Cslib.Crypto.isCostBounded_micaliMTCost_micaliClamp_micaliVerify`,
  `Cslib.Crypto.isCostBounded_micaliFSCost_micaliClamp_micaliProve`,
  `Cslib.Crypto.isCostBounded_micaliMTCost_micaliClamp_micaliProve`,
  `Cslib.Crypto.computableInPolyTime_micaliProvePure`: verifier and honest prover polynomial query
  counts on supported ROM replies and polynomial-time pure proving.
* `Cslib.Crypto.micaliProofBits_micaliProvePure_le`,
  `Cslib.Crypto.micaliProofBits_micaliProvePure_le_log`: succinctness of honest Micali proofs.
* `Cslib.Crypto.exists_micaliCSProof_of_npRelation`,
  `Cslib.Crypto.exists_micaliCSProof_of_mem_NP`: every NP relation and language in `NP` has an
  unsalted two-channel Micali CS proof system in the random oracle model, with polynomial-time
  witness compilation and honest proving, polynomial honest query complexity, and on-support
  adaptive ROM soundness.

## References

* [S. Micali, *Computationally Sound Proofs*][Micali2000]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 21.1.1 and Theorem 21.2.1, printed pp. 239–242, March 25, 2026 version.
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [J. Kilian, *A note on efficient zero-knowledge proofs and arguments*][Kilian1992]
-/

public section

namespace Cslib.Crypto

open Complexity Probability OracleComp Turing.MultiTapeTM
open scoped ENNReal

variable {α : Type}

/-! ### Part 1: Pure / Fixed-Trace Soundness Bridge -/

/-- Every Merkle authentication path in `response` for challenge strings `ρs` on statement `x` has
all of its hash steps recorded in `tr`. -/
@[expose]
def AllOpeningsQueriedInTrace (H : List Bool → List Bool → List Bool) (k : List Bool)
    (V : PCPVerifier α) (tr : List (List Bool × List Bool)) (x : α)
    (ρs : List (List Bool)) (response : KilianResponse) : Prop :=
  ∀ o ∈ kilianOpenings V x ρs response,
    o.casesOn fun a opening =>
      PathQueriedInTrace H k tr (kilianPosition V x a) [opening.leaf] opening.path

instance (H : List Bool → List Bool → List Bool) (k : List Bool) (V : PCPVerifier α)
    (tr : List (List Bool × List Bool)) (x : α) (ρs : List (List Bool))
    (response : KilianResponse) :
    Decidable (AllOpeningsQueriedInTrace H k V tr x ρs response) :=
  letI : DecidablePred (fun o : _ × MerkleOpening Bool =>
    o.casesOn fun a opening =>
      PathQueriedInTrace H k tr (kilianPosition V x a) [opening.leaf] opening.path) :=
    fun ⟨_, _⟩ => inferInstance
  inferInstanceAs (Decidable (∀ o ∈ kilianOpenings V x ρs response,
    o.casesOn fun a opening =>
      PathQueriedInTrace H k tr (kilianPosition V x a) [opening.leaf] opening.path))

/-- Extract the compact bit table (of length `2 ^ kilianDepth V x`) committed under Merkle root
`rt` from a recorded hash query-answer trace `tr`, taking the first bit (`headD false`) of each
extracted leaf. -/
@[expose]
def micaliExtractCompactTable (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (x : α) (rt : List Bool) : List Bool :=
  (extractTableFromTrace tr (kilianDepth V x) rt []).map fun leaf => leaf.headD false

/-- Extract the full PCP proof (indexed by PCP addresses `a`) committed under Merkle root `rt`
from a recorded hash query-answer trace `tr`. -/
@[expose]
def micaliExtractProof (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (x : α) (rt : List Bool) : List Bool :=
  kilianProof V x fun j => (micaliExtractCompactTable V tr x rt).getD j false

@[simp]
theorem length_micaliExtractCompactTable (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (x : α) (rt : List Bool) :
    (micaliExtractCompactTable V tr x rt).length = 2 ^ kilianDepth V x := by
  simp [micaliExtractCompactTable]

private theorem getD_micaliExtractCompactTable (V : PCPVerifier α)
    (tr : List (List Bool × List Bool)) (x : α) (rt : List Bool) (i : ℕ) :
    (micaliExtractCompactTable V tr x rt).getD i false =
      ((extractTableFromTrace tr (kilianDepth V x) rt []).getD i []).headD false := by
  simp only [micaliExtractCompactTable, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (extractTableFromTrace tr (kilianDepth V x) rt [])[i]? <;> rfl

/-- If `tr` is collision-free and records the authentication path of an accepted one-bit leaf
`[b]` at position `i`, then entry `i` of `micaliExtractCompactTable V tr x rt` is `b`. -/
private theorem getD_micaliExtractCompactTable_eq_of_merkleVerify
    {H : List Bool → List Bool → List Bool} {k : List Bool} {V : PCPVerifier α}
    {tr : List (List Bool × List Bool)} {x : α} {rt : List Bool} {i : ℕ} {b : Bool}
    {path : List (List Bool)} (hfree : TraceCollisionFree tr)
    (hpath : PathQueriedInTrace H k tr i [b] path)
    (hver : merkleVerify H k (kilianDepth V x) rt i [b] path = true) :
    (micaliExtractCompactTable V tr x rt).getD i false = b := by
  rw [getD_micaliExtractCompactTable,
    getD_extractTableFromTrace_eq_of_merkleVerify hfree hpath hver, List.headD_cons]

/-- **Fixed-trace soundness of `kilianVerify`**: if `tr` is collision-free and records all hash
steps of every opening in `response`, then `kilianVerify H V k x rt ρs response = true` implies
that the PCP verifier `V` accepts the single extracted proof `micaliExtractProof V tr x rt` on
every challenge string `ρ ∈ ρs` of length `V.coins x`. -/
theorem kilianVerify_sound_of_traceCollisionFree
    {H : List Bool → List Bool → List Bool} {k : List Bool} {V : PCPVerifier α}
    {tr : List (List Bool × List Bool)} {x : α} {rt : List Bool}
    {ρs : List (List Bool)} {response : KilianResponse}
    (hfree : TraceCollisionFree tr)
    (hpaths : AllOpeningsQueriedInTrace H k V tr x ρs response)
    (hver : kilianVerify H V k x rt ρs response = true)
    {ρ : List Bool} (hρ : ρ ∈ ρs) (hlen : ρ.length = V.coins x) :
    V.accepts x (micaliExtractProof V tr x rt) ρ = true := by
  refine accepts_kilianProof hver (fun ⟨a, opening⟩ ho => ?_) hρ hlen
  exact (getD_micaliExtractCompactTable_eq_of_merkleVerify hfree (hpaths (a, opening) ho)
    (merkleVerify_of_mem_kilianOpenings hver ho)).symm

/-- **Pure / fixed-trace soundness bridge for Micali verification**
([ChiesaYogev2024], Lemma 18.5.7 and Theorem 21.2.1): if `tr` is collision-free and records all
hash steps of the openings in `proof : MicaliProof`, then
`micaliVerifyPure hTree hFS V x proof = true` implies that the PCP verifier `V` accepts the
extracted proof `micaliExtractProof V tr x proof.root` on every challenge string
`ρ ∈ hFS (x, proof.root)` of length `V.coins x`. -/
theorem micaliVerifyPure_sound_of_traceCollisionFree
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {tr : List (List Bool × List Bool)} {x : α} {proof : MicaliProof}
    (hfree : TraceCollisionFree tr)
    (hpaths : AllOpeningsQueriedInTrace (fun _ => hTree) [] V tr x
      (hFS (x, proof.root)) proof.response)
    (hver : micaliVerifyPure hTree hFS V x proof = true)
    {ρ : List Bool} (hρ : ρ ∈ hFS (x, proof.root)) (hlen : ρ.length = V.coins x) :
    V.accepts x (micaliExtractProof V tr x proof.root) ρ = true :=
  kilianVerify_sound_of_traceCollisionFree hfree hpaths hver hρ hlen

/-- **Disjunctive fixed-trace soundness of `micaliVerifyPure`**: if `micaliVerifyPure` accepts
`proof` and all opened paths are in `tr`, then either `tr` contains a hash collision
(`¬ TraceCollisionFree tr`) or `V` accepts the extracted proof
`micaliExtractProof V tr x proof.root` on every challenge string of length `V.coins x` in
`hFS (x, proof.root)`. -/
theorem not_traceCollisionFree_or_accepts_of_micaliVerifyPure
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {tr : List (List Bool × List Bool)} {x : α} {proof : MicaliProof}
    (hpaths : AllOpeningsQueriedInTrace (fun _ => hTree) [] V tr x
      (hFS (x, proof.root)) proof.response)
    (hver : micaliVerifyPure hTree hFS V x proof = true) :
    ¬ TraceCollisionFree tr ∨
      ∀ ρ ∈ hFS (x, proof.root), ρ.length = V.coins x →
        V.accepts x (micaliExtractProof V tr x proof.root) ρ = true := by
  by_cases hfree : TraceCollisionFree tr
  · exact Or.inr fun ρ hρ hlen =>
      micaliVerifyPure_sound_of_traceCollisionFree hfree hpaths hver hρ hlen
  · exact Or.inl hfree

/-- **Dual collision extraction for `micaliVerifyPure`**: if `tr` is consistent with `H k` and
records all opened paths of a proof accepted by `micaliVerifyPure (H k) hFS V x proof`, yet `V`
rejects the extracted proof `micaliExtractProof V tr x proof.root` on some challenge
`ρ ∈ hFS (x, proof.root)` of length `V.coins x`, then `tr` contains two distinct queries with the
same hash under `H k`. -/
theorem exists_collision_of_micaliVerifyPure_of_rejects
    {H : List Bool → List Bool → List Bool} {k : List Bool}
    {hFS : α × List Bool → List (List Bool)} {V : PCPVerifier α}
    {tr : List (List Bool × List Bool)} {x : α} {proof : MicaliProof}
    (hcons : TraceConsistentWith (H k) tr)
    (hpaths : AllOpeningsQueriedInTrace H k V tr x (hFS (x, proof.root)) proof.response)
    (hver : micaliVerifyPure (H k) hFS V x proof = true)
    {ρ : List Bool} (hρ : ρ ∈ hFS (x, proof.root)) (hlen : ρ.length = V.coins x)
    (hrej : V.accepts x (micaliExtractProof V tr x proof.root) ρ = false) :
    ∃ q₁ ∈ tr.map Prod.fst, ∃ q₂ ∈ tr.map Prod.fst, q₁ ≠ q₂ ∧ H k q₁ = H k q₂ := by
  by_contra hno_col
  have hall : ∀ o ∈ kilianOpenings V x (hFS (x, proof.root)) proof.response,
      extractLeafFromTrace tr (kilianDepth V x) proof.root (kilianPosition V x o.1) =
        some [o.2.leaf] := fun ⟨a, opening⟩ ho =>
    by_contra fun hne => hno_col <| exists_collision_of_extractLeafFromTrace_ne hcons
      (hpaths (a, opening) ho) (merkleVerify_of_mem_kilianOpenings (H := H) (k := k) hver ho) hne
  have hacc : V.accepts x (micaliExtractProof V tr x proof.root) ρ = true :=
    accepts_kilianProof hver (fun ⟨a, opening⟩ ho => by
      have hi := (merkleVerify_eq_true_iff.mp (merkleVerify_of_mem_kilianOpenings hver ho)).2.1
      rw [getD_micaliExtractCompactTable, getD_extractTableFromTrace hi, hall (a, opening) ho]
      rfl) hρ hlen
  exact Bool.false_ne_true (hrej.symm.trans hacc)

/-! ### Part 2: Fiat–Shamir Challenge Union Bound & Two-Stage ROM Soundness -/

/-- A Fiat–Shamir query-answer trace `tr_FS` has no accepting false-statement entry relative to the
Merkle trace `tr` if for every recorded `((x, rt), ρs) ∈ tr_FS` with `x ∉ L`, the PCP verifier `V`
rejects `micaliExtractProof V tr x rt` on at least one challenge `ρ ∈ ρs`. -/
@[expose]
def FSTraceSound (V : PCPVerifier α) (L : Set α) (tr : List (List Bool × List Bool))
    (tr_FS : List ((α × List Bool) × List (List Bool))) : Prop :=
  ∀ x rt ρs, ((x, rt), ρs) ∈ tr_FS → x ∉ L →
    ¬ ∀ ρ ∈ ρs, V.accepts x (micaliExtractProof V tr x rt) ρ = true

@[simp]
theorem fsTraceSound_nil (V : PCPVerifier α) (L : Set α) (tr : List (List Bool × List Bool)) :
    FSTraceSound V L tr [] := by
  rintro _ _ _ ⟨⟩

private theorem fsTraceSound_cons_iff {V : PCPVerifier α} {L : Set α}
    {tr : List (List Bool × List Bool)} {x : α} {rt : List Bool} {ρs : List (List Bool)}
    {tr_FS : List ((α × List Bool) × List (List Bool))} :
    FSTraceSound V L tr (((x, rt), ρs) :: tr_FS) ↔
      (x ∉ L → ¬ ∀ ρ ∈ ρs, V.accepts x (micaliExtractProof V tr x rt) ρ = true) ∧
        FSTraceSound V L tr tr_FS := by
  refine ⟨fun h => ⟨h x rt ρs List.mem_cons_self, fun x' rt' ρs' he => h x' rt' ρs'
    (List.mem_cons_of_mem _ he)⟩, fun ⟨hhead, htail⟩ x' rt' ρs' he => ?_⟩
  rcases List.mem_cons.mp he with ⟨⟨rfl, rfl⟩, rfl⟩ | he
  exacts [hhead, htail x' rt' ρs' he]

/-- **Single-step Fiat–Shamir bad-event bound**: from a Fiat–Shamir trace `tr_FS` satisfying
`FSTraceSound V L tr tr_FS`, one call to the lazy Fiat–Shamir oracle violates `FSTraceSound` with
probability at most `(1 / 2) ^ m`. -/
private theorem toOuterMeasure_memoize_not_fsTraceSound_step [BEq α] (V : PCPVerifier α)
    (L : Set α) (m : ℕ) (tr : List (List Bool × List Bool))
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (q : α × List Bool) {tr_FS : List ((α × List Bool) × List (List Bool))}
    (htr : FSTraceSound V L tr tr_FS) :
    (memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1))
      q tr_FS).toOuterMeasure {out | ¬ FSTraceSound V L tr out.2} ≤ (1 / 2) ^ m := by
  rcases q with ⟨x, rt⟩
  cases hlookup : tr_FS.lookup (x, rt) with
  | some ρs => simp [memoize_of_some _ _ _ _ hlookup, htr]
  | none =>
    rw [memoize_of_none _ _ _ hlookup]
    change ((ProbComp.eval (kilianChallenges V m x)).map
      (fun ρs => (ρs, ((x, rt), ρs) :: tr_FS))).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hx : x ∈ L
    · simp [fsTraceSound_cons_iff, hx, htr]
    · refine le_trans ?_ (toOuterMeasure_kilianChallenges_accepts_le V m
          (hsound x hx (micaliExtractProof V tr x rt)))
      exact (ProbComp.eval (kilianChallenges V m x)).toOuterMeasure.mono fun ρs hbad =>
        not_not.mp fun hnot => hbad (fsTraceSound_cons_iff.mpr ⟨fun _ => hnot, htr⟩)

/-- **Fiat-Shamir challenge union bound**: any deterministic `OracleComp` program making at most
`Q_FS` queries to the lazy Fiat-Shamir oracle starting from the empty trace violates
`FSTraceSound V L tr` with probability at most `Q_FS * (1 / 2) ^ m`. -/
theorem toOuterMeasure_run_memoize_not_fsTraceSound_le [BEq α] {β : Type}
    (V : PCPVerifier α) (L : Set α) (m : ℕ) (tr : List (List Bool × List Bool))
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {prog : OracleComp (MicaliFSSpec α) β} {Q_FS : ℕ} (hQ : IsQueryBounded prog Q_FS) :
    ((OracleComp.interpret
      (memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)))
      prog).run []).toOuterMeasure {out | ¬ FSTraceSound V L tr out.2} ≤
      (Q_FS : ℝ≥0∞) * (1 / 2) ^ m := by
  simpa using OracleComp.toOuterMeasure_bad_le
    (handler := memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)))
    (bad := fun tr_FS => ¬ FSTraceSound V L tr tr_FS)
    (fun _ => 1)
    (fun _ => (1 / 2) ^ m)
    0
    (fun q tr_FS htr => by
      simpa only [Nat.cast_one, one_mul] using
        toOuterMeasure_memoize_not_fsTraceSound_step V L m tr hsound q (not_not.mp htr))
    (fun _ _ _ _ _ _ => le_self_add) hQ hQ (s := []) (not_not.mpr (fsTraceSound_nil V L tr))

/-- List-cache state for the two-channel Micali random oracle: a Merkle hash trace and a
Fiat–Shamir challenge trace. -/
abbrev MicaliTraceState (α : Type) :=
  List (List Bool × List Bool) × List ((α × List Bool) × List (List Bool))

/-- Good-state invariant of the two-channel Micali ROM state `(tr_MT, tr_FS)`: the Merkle trace
`tr_MT` is collision-free and the Fiat–Shamir trace `tr_FS` has no accepting false-statement entry
relative to `tr_MT`. -/
@[expose]
def MicaliGoodState (V : PCPVerifier α) (L : Set α) : MicaliTraceState α → Prop
  | (tr_MT, tr_FS) => TraceCollisionFree tr_MT ∧ FSTraceSound V L tr_MT tr_FS

@[simp]
theorem micaliGoodState_nil (V : PCPVerifier α) (L : Set α) :
    MicaliGoodState V L ([], []) :=
  ⟨traceCollisionFree_nil, fsTraceSound_nil V L []⟩

/-- **Two-stage ROM soundness bound** (for deterministic two-stage `OracleComp` programs,
combining `toOuterMeasure_run_memoize_not_traceCollisionFree_le` with
`toOuterMeasure_run_memoize_not_fsTraceSound_le`): if a first stage `mtProg` makes at most `Q_MT`
queries to a uniform `σ`-bit Merkle random oracle (producing a state `st` and Merkle trace `tr`) and
a second stage `fsProg st` makes at most `t_FS + 1` queries to the Fiat–Shamir random oracle
(producing a Fiat–Shamir trace `tr_FS`), then the probability that the final trace state
`(tr, tr_FS)` is not a `MicaliGoodState` (`tr` has a collision or `tr_FS` violates
`FSTraceSound V L tr`) is at most `(t_FS + 1) * (1 / 2) ^ m + Q_MT * (Q_MT * (1 / 2 ^ σ))`. -/
theorem toOuterMeasure_twoStageMicali_le [BEq α] {γ β : Type}
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {mtProg : OracleComp MerkleHashSpec γ} {fsProg : γ → OracleComp (MicaliFSSpec α) β}
    {Q_MT t_FS : ℕ} (hMT : IsQueryBounded mtProg Q_MT)
    (hFS : ∀ st, IsQueryBounded (fsProg st) (t_FS + 1)) :
    (((OracleComp.interpret (memoize (fun _ : List Bool => BitString.uniformList σ))
      mtProg).run []).bind fun (st, tr) =>
        ((OracleComp.interpret
          (memoize (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)))
          (fsProg st)).run []).map fun (res, tr_FS) =>
            (res, tr, tr_FS)).toOuterMeasure
      {out | ¬ MicaliGoodState V L out.2} ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        (Q_MT : ℝ≥0∞) * ((Q_MT : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  refine (Probability.PMF.toOuterMeasure_bind_failure_le _ _
    {y | TraceCollisionFree y.2} _ (((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m) ?_).trans ?_
  · rintro ⟨st, tr⟩ _ hcol
    rw [PMF.toOuterMeasure_map_apply]
    let fsHandler := memoize fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)
    refine le_trans ?_ (toOuterMeasure_run_memoize_not_fsTraceSound_le V L m tr hsound (hFS st))
    exact ((OracleComp.interpret fsHandler (fsProg st)).run []).toOuterMeasure.mono
      fun ⟨_, tr_FS⟩ hbad hfs => hbad ⟨hcol, hfs⟩
  · exact (add_le_add (toOuterMeasure_run_memoize_not_traceCollisionFree_le σ hMT) le_rfl).trans
      (add_comm _ _).le

/-! ### Part 3: Full Adaptive Two-Channel ROM Soundness -/

/-! #### Invariance of trace extraction under non-inverting Merkle additions -/

/-- Prepending `(q, ans)` to `tr` leaves `micaliExtractProof` at `rt` unchanged whenever `ans ≠ rt`
and `ans` does not equal `undelimit p.1` or `dropDelimited p.1` for any `p ∈ tr`. -/
theorem micaliExtractProof_cons_of_ne (V : PCPVerifier α) (tr : List (List Bool × List Bool))
    (q : List Bool) {ans rt : List Bool} (x : α) (hrt : ans ≠ rt)
    (hchildren : ∀ p ∈ tr, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    micaliExtractProof V ((q, ans) :: tr) x rt = micaliExtractProof V tr x rt := by
  simp only [micaliExtractProof, micaliExtractCompactTable,
    extractTableFromTrace_cons_of_ne tr q (kilianDepth V x) [] hrt hchildren]

/-! #### Two-channel query costs, good-state invariant, and accumulated bad-state lemma -/

/-- Cost of a Micali oracle call on the Merkle hash channel (`Sum.inl`). -/
@[expose]
def micaliMTCost : List Bool ⊕ (α × List Bool) → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost of a Micali oracle call on the Fiat-Shamir channel (`Sum.inr`). -/
@[expose]
def micaliFSCost : List Bool ⊕ (α × List Bool) → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Merkle hash query cost on `ProbOracleComp (MicaliSpec α)`: private coin draws cost `0`,
Merkle hash queries cost `1`, and Fiat-Shamir queries cost `0`. -/
abbrev micaliProbMTCost : ℕ ⊕ (List Bool ⊕ (α × List Bool)) → ℕ :=
  Sum.elim (fun _ => 0) micaliMTCost

/-- Fiat-Shamir query cost on `ProbOracleComp (MicaliSpec α)`: private coin draws and Merkle hash
queries cost `0`, and Fiat-Shamir queries cost `1`. -/
abbrev micaliProbFSCost : ℕ ⊕ (List Bool ⊕ (α × List Bool)) → ℕ :=
  Sum.elim (fun _ => 0) micaliFSCost

/-- `micaliVerify V x proof` always makes at most `1` Fiat-Shamir query (`(x, proof.root)`). -/
private theorem isCostBounded_micaliFSCost_micaliVerify (V : PCPVerifier α) (x : α)
    (proof : MicaliProof) :
    IsCostBounded micaliFSCost (micaliVerify V x proof) 1 := by
  unfold micaliVerify
  exact (IsCostBounded.query (spec := MicaliSpec α) (cost := micaliFSCost)
    (Sum.inr (x, proof.root))).bind fun ρs =>
      IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
        (kilianVerifyProg V x proof.root ρs proof.response)

open Classical in
/-- The Micali soundness execution as a `ProbOracleComp (MicaliSpec α)` program: run the
randomized cheating prover `P` to obtain `(x, proof)`, run `micaliVerify V x proof`, and return
`true` when `x ∉ L` and the verifier accepts. -/
@[expose] noncomputable def micaliSoundnessProg (V : PCPVerifier α) (L : Set α)
    (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) :
    ProbOracleComp (MicaliSpec α) Bool := do
  let (x, proof) ← P
  let ok ← OracleComp.liftRight (spec₁ := unifSpec) (micaliVerify V x proof)
  return decide (x ∉ L) && ok

/-- If the randomized cheating prover `P` makes at most `t_FS` Fiat-Shamir queries, then
`micaliSoundnessProg V L P` makes at most `t_FS + 1` Fiat-Shamir queries. -/
theorem isCostBounded_micaliFSCost_micaliSoundnessProg (V : PCPVerifier α) (L : Set α)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_FS : ℕ}
    (hFS : IsCostBounded micaliProbFSCost P t_FS) :
    IsCostBounded micaliProbFSCost (micaliSoundnessProg V L P) (t_FS + 1) := by
  unfold micaliSoundnessProg
  open Classical in
  exact hFS.bind fun (x, proof) =>
    ((isCostBounded_micaliFSCost_micaliVerify V x proof).liftRight
      (cost := micaliProbFSCost) fun _ => le_rfl).bind_pure

/-- If the randomized cheating prover `P` makes at most `t_MT` Merkle hash queries and
`micaliVerify V x proof` makes at most `q_V` Merkle hash queries for every `(x, proof)` that `P`
can output, then `micaliSoundnessProg V L P` makes at most `t_MT + q_V` Merkle hash queries. -/
theorem isCostBounded_micaliMTCost_micaliSoundnessProg (V : PCPVerifier α) (L : Set α)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_MT q_V : ℕ}
    (hMT : IsCostBounded micaliProbMTCost P t_MT)
    (hV : ∀ x proof, (x, proof) ∈ P.support →
      IsCostBounded micaliMTCost (micaliVerify V x proof) q_V) :
    IsCostBounded micaliProbMTCost (micaliSoundnessProg V L P) (t_MT + q_V) := by
  unfold micaliSoundnessProg
  open Classical in
  exact hMT.bind_on_support fun (x, proof) hmem =>
    ((hV x proof hmem).liftRight (cost := micaliProbMTCost) fun _ => le_rfl).bind_pure

/-- The Micali ROM soundness experiment with `σ`-bit Merkle digests and `m` PCP repetitions: runs
`micaliSoundnessProg V L P` (with fresh private randomness for `P`) against the shared lazy random
oracle `RandomOracle.answer (micaliOracleDist V σ m)` starting from an empty cache. -/
@[expose] noncomputable def micaliSoundnessGame [DecidableEq α] (V : PCPVerifier α) (L : Set α)
    (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (σ m : ℕ) : PMF Bool :=
  (ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
    (micaliSoundnessProg V L P) (fun _ => none)).map Prod.fst

/-- Two-channel association-list handler implementing
`RandomOracle.answer (micaliOracleDist V σ m)`: Merkle queries are memoized in the first trace and
Fiat-Shamir queries in the second. -/
noncomputable abbrev micaliMemoize [BEq α] (V : PCPVerifier α) (σ m : ℕ) :
    (q : List Bool ⊕ (α × List Bool)) → StateT (MicaliTraceState α) PMF (MicaliSpec α q) :=
  RandomOracle.memoizeSum (fun _ : List Bool => BitString.uniformList σ)
    (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1))

/-- `micaliSoundnessGame` has the same output distribution as running `micaliSoundnessProg` under
`micaliMemoize` from the empty trace pair `([], [])`. -/
private theorem micaliSoundnessGame_eq_run_micaliMemoize [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (σ m : ℕ) :
    micaliSoundnessGame V L P σ m =
      (ProbOracleComp.runWith (micaliMemoize V σ m) (micaliSoundnessProg V L P) ([], [])).map
        Prod.fst := by
  simpa only [micaliSoundnessGame, PMF.map_comp, Function.comp_def, show RandomOracle.Cache.sum
      (RandomOracle.ofList ([] : List (List Bool × List Bool)))
      (RandomOracle.ofList ([] : List ((α × List Bool) × List (List Bool)))) = fun _ => none
    from funext fun | .inl _ | .inr _ => rfl] using (congrArg (PMF.map Prod.fst) <|
    ProbOracleComp.runWith_map_state (micaliMemoize V σ m)
      (RandomOracle.answer (micaliOracleDist V σ m))
      (fun st => RandomOracle.Cache.sum (RandomOracle.ofList st.1) (RandomOracle.ofList st.2))
      (fun q ⟨_, _⟩ => by
        rw [show micaliOracleDist V σ m = sumHandler _ _ from funext fun | .inl _ | .inr _ => rfl]
        rcases q with q | q <;>
          simp only [micaliMemoize, RandomOracle.memoizeSum_inl, RandomOracle.memoizeSum_inr,
            RandomOracle.answer_sum_inl, RandomOracle.answer_sum_inr,
            ← RandomOracle.memoize_map_ofList, PMF.map_comp, Function.comp_def]
        · rfl
        · rfl)
      (micaliSoundnessProg V L P) ([], [])).symm

/-- The list of digests in `(tr_MT, tr_FS)` that a fresh Merkle hash answer must avoid in order to
preserve `MicaliGoodState`: existing Merkle outputs, left/right child digests of existing Merkle
queries, and roots of existing Fiat–Shamir queries. -/
private def micaliForbiddenDigests : MicaliTraceState α → List (List Bool)
  | (tr_MT, tr_FS) =>
    tr_MT.map Prod.snd ++ tr_MT.map (fun (msg, _) => undelimit msg) ++
      tr_MT.map (fun (msg, _) => dropDelimited msg) ++ tr_FS.map (fun ((_, rt), _) => rt)

private theorem length_micaliForbiddenDigests (tr_MT : List (List Bool × List Bool))
    (tr_FS : List ((α × List Bool) × List (List Bool))) :
    (micaliForbiddenDigests (tr_MT, tr_FS)).length = 3 * tr_MT.length + tr_FS.length := by
  simp only [micaliForbiddenDigests, List.length_append, List.length_map]
  omega

/-- If `MicaliGoodState V L (tr_MT, tr_FS)` holds and prepending `(msg, ans)` to `tr_MT` violates
`MicaliGoodState`, then `ans` belongs to `micaliForbiddenDigests (tr_MT, tr_FS)`. -/
private theorem mem_micaliForbiddenDigests_of_not_micaliGoodState_cons
    {V : PCPVerifier α} {L : Set α} {tr_MT : List (List Bool × List Bool)}
    {tr_FS : List ((α × List Bool) × List (List Bool))} {msg ans : List Bool}
    (hgood : MicaliGoodState V L (tr_MT, tr_FS))
    (hbad : ¬ MicaliGoodState V L ((msg, ans) :: tr_MT, tr_FS)) :
    ans ∈ micaliForbiddenDigests (tr_MT, tr_FS) := by
  obtain ⟨hfree, hfs⟩ := hgood
  by_contra hnot_mem
  simp only [micaliForbiddenDigests, List.mem_append, List.mem_map, not_or, not_exists,
    not_and] at hnot_mem
  obtain ⟨⟨⟨hnot_snd, hnot_left⟩, hnot_right⟩, hnot_rt⟩ := hnot_mem
  refine hbad ⟨traceCollisionFree_cons_iff.mpr
    ⟨hfree, fun p hp heq => (hnot_snd p hp heq).elim⟩, fun x rt ρs he hx => ?_⟩
  rw [micaliExtractProof_cons_of_ne V tr_MT msg x (fun heq => hnot_rt ((x, rt), ρs) he heq.symm)
    fun ⟨m, a⟩ hp => ⟨mt Eq.symm (hnot_left (m, a) hp), mt Eq.symm (hnot_right (m, a) hp)⟩]
  exact hfs x rt ρs he hx

/-- **Single-step bad-state bound for `micaliMemoize`**: from a good state `(tr_MT, tr_FS)`, a call
`q` violates `MicaliGoodState V L` with probability at most
`micaliMTCost q * ((3 * tr_MT.length + tr_FS.length) * (1 / 2 ^ σ)) +
micaliFSCost q * (1 / 2) ^ m`. -/
private theorem toOuterMeasure_micaliMemoize_not_goodState_step [BEq α]
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    (q : List Bool ⊕ (α × List Bool)) :
    ∀ {st : MicaliTraceState α}, MicaliGoodState V L st →
      (micaliMemoize V σ m q st).toOuterMeasure {out | ¬ MicaliGoodState V L out.2} ≤
        (micaliMTCost q : ℝ≥0∞) *
          ((let (tr_MT, tr_FS) := st; ((3 * tr_MT.length + tr_FS.length : ℕ) : ℝ≥0∞)) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) +
        (micaliFSCost q : ℝ≥0∞) * (1 / 2) ^ m
  | (tr_MT, tr_FS), hst => by
    cases q with
    | inl msg =>
      simp only [micaliMTCost, micaliFSCost, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
        add_zero, RandomOracle.memoizeSum_inl, PMF.toOuterMeasure_map_apply]
      cases hlookup : tr_MT.lookup msg with
      | some ans => simp [memoize_of_some _ _ _ _ hlookup, hst]
      | none =>
        rw [memoize_of_none _ _ _ hlookup]
        change ((BitString.uniformList σ).map
          (fun ans => (ans, (msg, ans) :: tr_MT))).toOuterMeasure _ ≤ _
        rw [PMF.toOuterMeasure_map_apply]
        refine le_trans ?_ (by
          simpa [length_micaliForbiddenDigests] using
            PMF.toOuterMeasure_uniformList_mem_list_le σ (micaliForbiddenDigests (tr_MT, tr_FS)))
        exact (BitString.uniformList σ).toOuterMeasure.mono fun ans hans =>
          mem_micaliForbiddenDigests_of_not_micaliGoodState_cons hst hans
    | inr xrt =>
      simp only [micaliMTCost, micaliFSCost, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
        zero_add, RandomOracle.memoizeSum_inr, PMF.toOuterMeasure_map_apply]
      let fsHandler := memoize fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)
      refine le_trans ?_
        (toOuterMeasure_memoize_not_fsTraceSound_step V L m tr_MT hsound xrt hst.2)
      exact (fsHandler xrt tr_FS).toOuterMeasure.mono fun _ hbad hfs => hbad ⟨hst.1, hfs⟩

/-- **Accumulated bad-state bound for `micaliMemoize`**: any randomized `ProbOracleComp` program
with Merkle query budget `Q_MT` and Fiat-Shamir query budget `Q_FS` starting from `([], [])`
violates `MicaliGoodState V L` with probability at most
`Q_FS * (1 / 2) ^ m + Q_MT * ((3 * Q_MT + Q_FS) * (1 / 2 ^ σ))`. -/
private theorem toOuterMeasure_run_micaliMemoize_not_goodState_le [BEq α] {β : Type}
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {prog : ProbOracleComp (MicaliSpec α) β} {Q_MT Q_FS : ℕ}
    (hMT : IsCostBounded micaliProbMTCost prog Q_MT)
    (hFS : IsCostBounded micaliProbFSCost prog Q_FS) :
    (ProbOracleComp.runWith (micaliMemoize V σ m) prog ([], [])).toOuterMeasure
      {out | ¬ MicaliGoodState V L out.2} ≤
      (Q_FS : ℝ≥0∞) * (1 / 2) ^ m +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + Q_FS : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  let u : ℝ≥0∞ := (1 : ℝ≥0∞) / 2 ^ σ
  have hstep (a b k : ℕ) (h : a ≤ b + k) : (a : ℝ≥0∞) * u ≤ (b : ℝ≥0∞) * u + (k : ℝ≥0∞) * u :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le).trans_eq
      (by rw [Nat.cast_add, add_mul])
  refine (toOuterMeasure_bad_le_two
    (handler := sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (micaliMemoize V σ m))
    (bad := fun st => ¬ MicaliGoodState V L st) micaliProbMTCost micaliProbFSCost
    (fun (tr_MT, tr_FS) => ((3 * tr_MT.length + tr_FS.length : ℕ) : ℝ≥0∞) * u)
    (3 * u) u ((1 / 2) ^ m)
    (fun
      | .inl n, st, hst => (PMF.toOuterMeasure_bind_apply (ProbComp.unifOracle n)
          (fun a => PMF.pure (a, st)) _).trans_le (by simp [not_not.mp hst])
      | .inr q, st, hst =>
        toOuterMeasure_micaliMemoize_not_goodState_step V L σ m hsound q (not_not.mp hst))
    (fun
      | .inl n, (tr_MT, tr_FS), _, x, hx, _ => by
        rcases (PMF.mem_support_bind_iff (ProbComp.unifOracle n) _ x).mp hx with ⟨_, _, ha⟩
        simp [(PMF.mem_support_pure_iff _ _).mp (by simpa using ha)]
      | .inr (.inl msg), (tr_MT, tr_FS), _, x, hx, _ => by
        supp_cases hx [RandomOracle.memoizeSum_inl] with ⟨⟨_, tr_MT'⟩, hmem, rfl⟩
        have := RandomOracle.length_le_of_mem_support_memoize _ msg tr_MT hmem
        simpa [micaliMTCost, micaliFSCost] using hstep (3 * tr_MT'.length + tr_FS.length)
          (3 * tr_MT.length + tr_FS.length) 3 (by dsimp at this; omega)
      | .inr (.inr xrt), (tr_MT, tr_FS), _, x, hx, _ => by
        supp_cases hx [RandomOracle.memoizeSum_inr] with ⟨⟨_, tr_FS'⟩, hmem, rfl⟩
        have := RandomOracle.length_le_of_mem_support_memoize _ xrt tr_FS hmem
        simpa [micaliMTCost, micaliFSCost] using hstep (3 * tr_MT.length + tr_FS'.length)
          (3 * tr_MT.length + tr_FS.length) 1 (by dsimp at this; omega))
    hMT hFS (s := ([], [])) (not_not.mpr (micaliGoodState_nil V L))).trans (le_of_eq ?_)
  simp only [List.length_nil, mul_zero, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, u]
  ring

/-! #### Support invariants of `memoize`, `kilianVerifyProg` and `micaliVerify` -/

private theorem allOpenings_of_mem_support_mapM_kilianCheckProg
    (dist : List Bool → PMF (List Bool)) (V : PCPVerifier α) (x : α) (root : List Bool)
    (ra : List (List Bool × List (MerkleOpening Bool)))
    {tr tr' : List (List Bool × List Bool)} {checks : List Bool}
    (hmem : (checks, tr') ∈
      ((OracleComp.interpret (memoize dist)
        (ra.mapM fun (ρ, answers) => kilianCheckProg V x root ρ answers)).run tr).support)
    (hall : checks.all id = true)
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    ∀ p ∈ ra, ∀ o ∈ (V.queries (x, p.1)).zip p.2,
      let (a, opening) := o
      PathQueriedInTrace (fun _ => h) [] tr' (kilianPosition V x a)
        [opening.leaf] opening.path := by
  induction ra generalizing tr checks with
  | nil => rintro _ ⟨⟩
  | cons hd tl ih =>
    rcases hd with ⟨ρ, answers⟩
    supp_cases hmem [List.mapM_cons, kilianCheckProg, run_interpret_bind, run_interpret_pure]
      with ⟨_, ⟨⟨subchecks, tr₁⟩, hsub, rfl⟩, ⟨cs, tr₂⟩, hcs, rfl, rfl⟩
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
    rcases hall with ⟨⟨⟨_, hsub_all⟩, _⟩, hcs_all⟩
    obtain ⟨hlk₂, hsub₂, -, -⟩ := RandomOracle.mem_support_run_memoize_lookup dist _ hcs
    have hhd := pathQueriedInTrace_of_mem_support_mapM_merkleVerifyProg hsub hsub_all
      (kilianDepth V x) (fun _ => root) (fun (a, _) => kilianPosition V x a)
      (fun (_, opening) => [opening.leaf]) (fun (_, opening) => opening.path)
      (fun ⟨_, _⟩ => rfl) fun k v hk => hh k v (hlk₂ k v hk)
    rintro p hp ⟨a, opening⟩ ho
    rcases List.mem_cons.mp hp with rfl | htl
    · exact fun q hq => hsub₂ _ (hhd (a, opening) ho q hq)
    · exact ih hcs hcs_all p htl (a, opening) ho

/-- Any accepting run of `kilianVerifyProg V x root ρs response` under `memoize dist` records every
opening path in `tr'`, so `AllOpeningsQueriedInTrace (fun _ => h) [] V tr' x ρs response` holds. -/
private theorem allOpeningsQueriedInTrace_of_mem_support_kilianVerifyProg
    (dist : List Bool → PMF (List Bool)) (V : PCPVerifier α) (x : α) (root : List Bool)
    (ρs : List (List Bool)) (response : KilianResponse)
    {tr tr' : List (List Bool × List Bool)}
    (hmem : (true, tr') ∈
      ((OracleComp.interpret (memoize dist)
        (kilianVerifyProg V x root ρs response)).run tr).support)
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    AllOpeningsQueriedInTrace (fun _ => h) [] V tr' x ρs response := by
  supp_cases hmem [kilianVerifyProg, run_interpret_bind, run_interpret_pure]
    with ⟨⟨checks, tr₁⟩, hchecks, hok, rfl⟩
  have hchecks_all : checks.all id = true := (Bool.and_eq_true_iff.mp hok.symm).2
  rintro ⟨a, opening⟩ ho
  obtain ⟨p, hp, ho⟩ := List.mem_flatMap.mp ho
  exact allOpenings_of_mem_support_mapM_kilianCheckProg dist V x root (ρs.zip response)
    hchecks hchecks_all hh p hp (a, opening) ho

/-- Any outcome `(true, st')` in the support of `micaliSoundnessProg V L P` under `micaliMemoize`
must violate `MicaliGoodState V L st'`. -/
private theorem not_micaliGoodState_of_mem_support_micaliSoundnessProg [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) {st' : MicaliTraceState α}
    (hmem : (true, st') ∈
      (ProbOracleComp.runWith (micaliMemoize V σ m) (micaliSoundnessProg V L P)
        ([], [])).support) :
    ¬ MicaliGoodState V L st' := by
  supp_cases hmem [micaliSoundnessProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret] with
    ⟨⟨⟨x, proof⟩, st₁⟩, hP, ⟨ok, st₃⟩, hMV, hwin, rfl⟩
  obtain ⟨hx_not_L, rfl⟩ : x ∉ L ∧ ok = true := by
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hwin.symm
  supp_cases hMV [micaliVerify, run_interpret_bind] with ⟨⟨ρs, st₂⟩, hFS_call, hKV⟩
  obtain ⟨⟨hnodup_MT₁, hsupp_MT₁⟩, hnodup_FS₁, hsupp_FS₁⟩ :=
    ProbOracleComp.runWith_invariant (micaliMemoize V σ m)
      (fun st =>
        ((st.1.map Prod.fst).Nodup ∧ ∀ e ∈ st.1, e.2 ∈ (BitString.uniformList σ).support) ∧
        ((st.2.map Prod.fst).Nodup ∧
          ∀ e ∈ st.2, e.2 ∈ (ProbComp.eval (kilianChallenges V m e.1.1)).support))
      (fun
        | .inl msg, ⟨_, _⟩, ⟨h₁, h₂⟩, _, _, hs =>
          let ⟨_, hm, heq⟩ := RandomOracle.mem_support_memoizeSum_inl.mp hs
          heq ▸ ⟨(mem_support_memoize_nodup _ msg h₁.1 h₁.2 hm).2.2, h₂⟩
        | .inr xrt, ⟨_, _⟩, ⟨h₁, h₂⟩, _, _, hs =>
          let ⟨_, hm, heq⟩ := RandomOracle.mem_support_memoizeSum_inr.mp hs
          heq ▸ ⟨h₁, (mem_support_memoize_nodup _ xrt h₂.1 h₂.2 hm).2.2⟩)
      P ([], []) (by simp) (x, proof) st₁ hP
  rcases st₁ with ⟨tr_MT₁, tr_FS₁⟩
  supp_cases hFS_call [liftRight_query, run_interpret_query, RandomOracle.memoizeSum_inr]
    with ⟨⟨ρs', tr_FS₂⟩, hfs_mem, rfl, rfl⟩
  obtain ⟨hρs_in_FS₂, -, -, hsupp_FS₂⟩ := mem_support_memoize_nodup
    (fun q : α × List Bool => ProbComp.eval (kilianChallenges V m q.1)) (x, proof.root)
    hnodup_FS₁ hsupp_FS₁ hfs_mem
  supp_cases hKV [RandomOracle.run_interpret_memoizeSum_liftLeft]
    with ⟨⟨ok', tr_MT₃⟩, hkv_mem, rfl, rfl⟩
  obtain ⟨-, hnodup_MT₃, -, heval⟩ :=
    mem_support_run_memoize_invariant (fun _ : List Bool => BitString.uniformList σ)
      (kilianVerifyProg V x proof.root ρs' proof.response) hnodup_MT₁ hsupp_MT₁ hkv_mem
  set hTree : List Bool → List Bool := fun q => (tr_MT₃.lookup q).getD []
  have hpaths := allOpeningsQueriedInTrace_of_mem_support_kilianVerifyProg _ V x proof.root ρs'
    proof.response hkv_mem (h := hTree) fun k v hv => by simp [hTree, hv]
  have hver : kilianVerify (fun _ => hTree) V [] x proof.root ρs' proof.response = true := by
    simpa [evalPure_kilianVerifyProg] using
      (heval hTree (traceConsistentWith_lookup_of_nodup tr_MT₃ [] hnodup_MT₃)).symm
  have hsupp_ρs := (ProbComp.mem_support_replicate_iff ..).mp (hsupp_FS₂ _ hρs_in_FS₂)
  rintro ⟨hfree, hfs_sound⟩
  exact hfs_sound x proof.root ρs' hρs_in_FS₂ hx_not_L fun ρ hρ =>
    kilianVerify_sound_of_traceCollisionFree hfree hpaths hver hρ
      (BitString.length_of_mem_support_uniformList (by simpa using hsupp_ρs.2 ρ hρ))

/-! #### On-support reply clamping for `micaliOracleDist` -/

/-- Exact set of replies emitted by `micaliOracleDist V σ m` on each query `q`: `σ`-bit digests on
the Merkle channel (`.inl`) and length-`m` lists of `V.coins x`-bit challenge strings on the
Fiat-Shamir channel (`.inr (x, _)`). -/
@[expose] def MicaliSupportReply (V : PCPVerifier α) (σ m : ℕ) :
    (q : List Bool ⊕ (α × List Bool)) → Set (MicaliSpec α q)
  | .inl _ => {d | d.length = σ}
  | .inr (x, _) => {ρs | ρs.length = m ∧ ∀ ρ ∈ ρs, ρ.length = V.coins x}

/-- Support reply set on `ProbOracleComp (MicaliSpec α)`: private coin draws are unrestricted and
external Micali queries lie in `MicaliSupportReply V σ m`. -/
@[expose] def MicaliProbSupportReply (V : PCPVerifier α) (σ m : ℕ) :
    (q : ℕ ⊕ (List Bool ⊕ (α × List Bool))) → Set (probOracleSpec (MicaliSpec α) q)
  | .inl _ => Set.univ
  | .inr q => MicaliSupportReply V σ m q

/-- Total reply clamping map projecting arbitrary `MicaliSpec α` replies onto
`MicaliSupportReply V σ m` while acting as the identity on every reply emitted by
`micaliOracleDist V σ m`. -/
@[expose] def micaliClampReply (V : PCPVerifier α) (σ m : ℕ) :
    (q : List Bool ⊕ (α × List Bool)) → MicaliSpec α q → MicaliSpec α q
  | .inl _, d => d.take σ ++ List.replicate (σ - d.length) false
  | .inr (x, _), ρs =>
    (ρs.take m ++ List.replicate (m - ρs.length) []).map fun (ρ : List Bool) =>
      ρ.take (V.coins x) ++ List.replicate (V.coins x - ρ.length) false

private theorem length_clampBits (k : ℕ) (bs : List Bool) :
    (bs.take k ++ List.replicate (k - bs.length) false).length = k := by
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

private theorem clampBits_eq_self {k : ℕ} {bs : List Bool} (h : bs.length = k) :
    bs.take k ++ List.replicate (k - bs.length) false = bs := by
  simp [h]

private theorem micaliClampReply_mem_supportReply (V : PCPVerifier α) (σ m : ℕ)
    (q : List Bool ⊕ (α × List Bool)) (a : MicaliSpec α q) :
    micaliClampReply V σ m q a ∈ MicaliSupportReply V σ m q := by
  cases q with
  | inl _ => exact length_clampBits σ a
  | inr xr =>
    refine ⟨?_, fun ρ hρ => ?_⟩
    · simp only [micaliClampReply, List.length_map, List.length_append, List.length_take,
        List.length_replicate]
      omega
    · obtain ⟨ρ', -, rfl⟩ := List.mem_map.mp hρ
      exact length_clampBits (V.coins xr.1) ρ'

private theorem micaliClampReply_eq_self {V : PCPVerifier α} {σ m : ℕ}
    {q : List Bool ⊕ (α × List Bool)} {a : MicaliSpec α q}
    (ha : a ∈ MicaliSupportReply V σ m q) :
    micaliClampReply V σ m q a = a := by
  cases q with
  | inl _ => exact clampBits_eq_self ha
  | inr xr =>
    obtain ⟨hm, hρs⟩ := ha
    simp only [micaliClampReply, List.take_of_length_le hm.le, hm, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    simpa only [List.map_id] using
      List.map_congr_left (f := fun ρ : List Bool =>
        ρ.take (V.coins xr.1) ++ List.replicate (V.coins xr.1 - ρ.length) false) (g := id)
        fun ρ hρ => clampBits_eq_self (hρs ρ hρ)

/-- Reply-clamping adapter on deterministic `OracleComp (MicaliSpec α)` programs: projects every
oracle reply into `MicaliSupportReply V σ m`. -/
@[expose] def micaliClamp (V : PCPVerifier α) (σ m : ℕ) {β : Type}
    (prog : OracleComp (MicaliSpec α) β) : OracleComp (MicaliSpec α) β :=
  OracleComp.interpret (fun q => micaliClampReply V σ m q <$> OracleComp.query q) prog

/-- Reply-clamping adapter on randomized `ProbOracleComp (MicaliSpec α)` programs: leaves private
coin draws untouched and projects every external Micali reply into `MicaliSupportReply V σ m`. -/
@[expose] def micaliProbClamp (V : PCPVerifier α) (σ m : ℕ) {β : Type}
    (prog : ProbOracleComp (MicaliSpec α) β) : ProbOracleComp (MicaliSpec α) β :=
  OracleComp.interpret (fun
    | Sum.inl n => OracleComp.query (spec := probOracleSpec (MicaliSpec α)) (Sum.inl n)
    | Sum.inr q => micaliClampReply V σ m q <$> ProbOracleComp.query q) prog

/-- Any unconditional cost bound on `prog` carries over to `micaliClamp V σ m prog`. -/
theorem isCostBounded_micaliClamp_of_isCostBounded {V : PCPVerifier α} {σ m : ℕ} {β : Type}
    {cost : List Bool ⊕ (α × List Bool) → ℕ} {prog : OracleComp (MicaliSpec α) β} {n : ℕ}
    (h : IsCostBounded cost prog n) :
    IsCostBounded cost (micaliClamp V σ m prog) n :=
  h.interpret fun q => (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query q)

/-- Any unconditional cost bound on `P` carries over to `micaliProbClamp V σ m P`. -/
theorem isCostBounded_micaliProbClamp_of_isCostBounded {V : PCPVerifier α} {σ m : ℕ} {β : Type}
    {cost : ℕ ⊕ (List Bool ⊕ (α × List Bool)) → ℕ} {P : ProbOracleComp (MicaliSpec α) β} {n : ℕ}
    (h : IsCostBounded cost P n) :
    IsCostBounded cost (micaliProbClamp V σ m P) n :=
  h.interpret fun
    | Sum.inl k => IsCostBounded.query (spec := probOracleSpec (MicaliSpec α)) (Sum.inl k)
    | Sum.inr q => (isCostBounded_map_iff _ _ _).mpr
        (IsCostBounded.query (spec := probOracleSpec (MicaliSpec α)) (Sum.inr q))

/-- Clamping a lifted deterministic oracle program commutes with `OracleComp.liftRight`. -/
theorem micaliProbClamp_liftRight (V : PCPVerifier α) (σ m : ℕ) {β : Type}
    (prog : OracleComp (MicaliSpec α) β) :
    micaliProbClamp V σ m (OracleComp.liftRight (spec₁ := unifSpec) prog) =
      OracleComp.liftRight (spec₁ := unifSpec) (micaliClamp V σ m prog) := by
  induction prog using OracleComp.induction with
  | pure a => simp [micaliProbClamp, micaliClamp]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [micaliProbClamp, micaliClamp, OracleComp.liftRight_bind, OracleComp.liftRight_query,
      OracleComp.interpret_bind, OracleComp.interpret_query, bind_map_left, ProbOracleComp.query]
    exact congrArg _ (funext fun a => ih (micaliClampReply V σ m q a))

/-- The support of `micaliProbClamp V σ m P` is exactly the on-support output set
`OracleComp.supportWith (MicaliProbSupportReply V σ m) P` reachable along replies in
`micaliOracleDist V σ m`. -/
theorem support_micaliProbClamp (V : PCPVerifier α) (σ m : ℕ) {β : Type}
    (P : ProbOracleComp (MicaliSpec α) β) :
    (micaliProbClamp V σ m P).support =
      OracleComp.supportWith (MicaliProbSupportReply V σ m) P := by
  rw [micaliProbClamp, OracleComp.support, OracleComp.supportWith_interpret]
  congr 1
  funext q
  rcases q with k | q
  · simp [MicaliProbSupportReply]
  · ext a
    simp only [OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query, Set.mem_univ,
      true_and, MicaliProbSupportReply]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ micaliClampReply_mem_supportReply V σ m q b,
      fun ha => ⟨a, micaliClampReply_eq_self ha⟩⟩

private theorem runWith_micaliProbClamp_of_inv {State β : Type}
    (oracle : (q : List Bool ⊕ (α × List Bool)) → StateT State PMF (MicaliSpec α q))
    (V : PCPVerifier α) (σ m : ℕ) (Inv : State → Prop)
    (hInv : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support → Inv s')
    (hSupp : ∀ q s a s', Inv s → (a, s') ∈ (oracle q s).support →
      a ∈ MicaliSupportReply V σ m q)
    (P : ProbOracleComp (MicaliSpec α) β) {s : State} (hs : Inv s) :
    ProbOracleComp.runWith oracle (micaliProbClamp V σ m P) s =
      ProbOracleComp.runWith oracle P s := by
  induction P using OracleComp.induction generalizing s with
  | pure a => simp [micaliProbClamp]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · simp only [micaliProbClamp, OracleComp.interpret_bind, OracleComp.interpret_query,
        ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s₁⟩ hmem => by
        supp_cases hmem [StateT.lift] with ⟨a', -, rfl, rfl⟩
        exact ih a' hs
    · simp only [micaliProbClamp, OracleComp.interpret_bind, OracleComp.interpret_query,
        bind_map_left, ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, ProbOracleComp.query]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s₁⟩ hmem => ?_
      rw [micaliClampReply_eq_self (hSupp q s a s₁ hs hmem)]
      exact ih a (hInv q s a s₁ hs hmem)

private theorem mem_supportReply_of_mem_micaliOracleDist (V : PCPVerifier α) (σ m : ℕ)
    (q : List Bool ⊕ (α × List Bool)) {a : MicaliSpec α q}
    (ha : a ∈ (micaliOracleDist V σ m q).support) :
    a ∈ MicaliSupportReply V σ m q := by
  cases q with
  | inl _ => exact BitString.length_of_mem_support_uniformList ha
  | inr xr =>
    have hrep := (ProbComp.mem_support_replicate_iff _ _ _).mp
      (by simpa [micaliOracleDist, kilianChallenges] using ha)
    exact ⟨hrep.1, fun ρ hρ =>
      BitString.length_of_mem_support_uniformList (by simpa using hrep.2 ρ hρ)⟩

/-- Single-step cache-support invariant for `RandomOracle.answer (micaliOracleDist V σ m)`: for
any reply predicate `P` satisfied by every `MicaliSupportReply V σ m` value, answering query `q`
from a cache whose pre-populated entries satisfy `P` returns a reply satisfying `P q` and yields a
cache whose entries all satisfy `P`. -/
theorem mem_support_answer_micaliOracleDist [DecidableEq α] (V : PCPVerifier α) (σ m : ℕ)
    {P : (q : List Bool ⊕ (α × List Bool)) → MicaliSpec α q → Prop}
    (hP : ∀ q a, a ∈ MicaliSupportReply V σ m q → P q a)
    {q : List Bool ⊕ (α × List Bool)} {c c' : RandomOracle.Cache (MicaliSpec α)}
    {a : MicaliSpec α q}
    (hc : ∀ q' b, c q' = some b → P q' b)
    (hmem : (a, c') ∈ (RandomOracle.answer (micaliOracleDist V σ m) q c).support) :
    P q a ∧ ∀ q' b, c' q' = some b → P q' b := by
  cases hcq : c q with
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hcq, PMF.mem_support_pure_iff] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
    exact ⟨hc q a hcq, hc⟩
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hcq, PMF.mem_support_map_iff] at hmem
    obtain ⟨v, hv, heq⟩ := hmem
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have ha : P q v := hP q v (mem_supportReply_of_mem_micaliOracleDist V σ m q hv)
    refine ⟨ha, fun q' b hq' => ?_⟩
    by_cases hqq' : q' = q
    · subst hqq'
      rw [Function.update_self, Option.some.injEq] at hq'
      exact hq' ▸ ha
    · rw [Function.update_of_ne hqq'] at hq'
      exact hc q' b hq'

/-- Clamping replies with `micaliProbClamp V σ m` preserves the exact joint output and cache
distribution under `RandomOracle.answer (micaliOracleDist V σ m)` from any cache whose
pre-populated entries lie in `MicaliSupportReply V σ m` (in particular, from `fun _ => none`). -/
theorem runWith_answer_micaliProbClamp [DecidableEq α] {β : Type} (V : PCPVerifier α) (σ m : ℕ)
    (P : ProbOracleComp (MicaliSpec α) β) (cache : RandomOracle.Cache (MicaliSpec α))
    (hcache : ∀ q a, cache q = some a → a ∈ MicaliSupportReply V σ m q) :
    ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m))
        (micaliProbClamp V σ m P) cache =
      ProbOracleComp.runWith (RandomOracle.answer (micaliOracleDist V σ m)) P cache :=
  runWith_micaliProbClamp_of_inv (RandomOracle.answer (micaliOracleDist V σ m)) V σ m
    (fun c => ∀ q a, c q = some a → a ∈ MicaliSupportReply V σ m q)
    (fun _ _ _ _ hc hmem => (mem_support_answer_micaliOracleDist V σ m (fun _ _ h => h) hc hmem).2)
    (fun _ _ _ _ hc hmem => (mem_support_answer_micaliOracleDist V σ m (fun _ _ h => h) hc hmem).1)
    P hcache

private theorem isCostBounded_micaliMTCost_micaliProbClamp_micaliSoundnessProg
    (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_MT q_V : ℕ}
    (hMT : IsCostBounded micaliProbMTCost (micaliProbClamp V σ m P) t_MT)
    (hV : ∀ x proof, (x, proof) ∈ (micaliProbClamp V σ m P).support →
      IsCostBounded micaliMTCost (micaliClamp V σ m (micaliVerify V x proof)) q_V) :
    IsCostBounded micaliProbMTCost (micaliProbClamp V σ m (micaliSoundnessProg V L P))
      (t_MT + q_V) := by
  classical
  unfold micaliSoundnessProg
  simp only [micaliProbClamp, OracleComp.interpret_bind]
  refine hMT.bind_on_support fun (x, proof) hmem => ?_
  change IsCostBounded micaliProbMTCost
    (micaliProbClamp V σ m (OracleComp.liftRight (spec₁ := unifSpec) (micaliVerify V x proof)) >>=
      fun ok => micaliProbClamp V σ m (pure (decide (x ∉ L) && ok))) q_V
  rw [micaliProbClamp_liftRight V σ m (micaliVerify V x proof)]
  exact ((hV x proof hmem).liftRight (cost := micaliProbMTCost) fun _ => le_rfl).bind fun ok =>
    .pure _ 0

/-- **Adaptive ROM soundness for the unsalted two-channel variant** (compare [Micali2000];
[ChiesaYogev2024], Theorem 21.2.1, printed pp. 241-242):
for any PCP verifier `V` whose soundness error on statements outside `L` is at most `1 / 2` per
repetition, and any randomized cheating prover `P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)`
making at most `t_FS` Fiat-Shamir queries on supported replies of `micaliOracleDist V σ m` such
that the combined execution `micaliSoundnessProg V L P` makes at most `Q_MT` Merkle hash queries on
supported replies, the probability that `P` outputs `(x, proof)` with `x ∉ L` accepted by
`micaliVerify` is at most
`(t_FS + 1) * (1 / 2) ^ m + Q_MT * ((3 * Q_MT + (t_FS + 1)) * (1 / 2 ^ σ))`. -/
theorem micaliSoundness_bound [DecidableEq α] (V : PCPVerifier α) (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded micaliProbFSCost (micaliProbClamp V σ m P) t_FS)
    (hMT : IsCostBounded micaliProbMTCost
      (micaliProbClamp V σ m (micaliSoundnessProg V L P)) Q_MT) :
    micaliSoundnessGame V L P σ m true ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  have hfs_prog : IsCostBounded micaliProbFSCost
      (micaliProbClamp V σ m (micaliSoundnessProg V L P)) (t_FS + 1) := by
    unfold micaliSoundnessProg
    simp only [micaliProbClamp, OracleComp.interpret_bind]
    refine hFS.bind fun (x, proof) => ?_
    change IsCostBounded micaliProbFSCost
      (micaliProbClamp V σ m (OracleComp.liftRight (spec₁ := unifSpec) (micaliVerify V x proof)) >>=
        fun ok => micaliProbClamp V σ m (pure (decide (x ∉ L) && ok))) 1
    rw [micaliProbClamp_liftRight V σ m (micaliVerify V x proof)]
    exact ((isCostBounded_micaliClamp_of_isCostBounded
      (isCostBounded_micaliFSCost_micaliVerify V x proof)).liftRight
      (cost := micaliProbFSCost) fun _ => le_rfl).bind fun ok => .pure _ 0
  let Inv : MicaliTraceState α → Prop := fun st =>
    (∀ e ∈ st.1, e.2 ∈ (BitString.uniformList σ).support) ∧
      (∀ e ∈ st.2, e.2 ∈ (ProbComp.eval (kilianChallenges V m e.1.1)).support)
  have hstep : ∀ q st a st', Inv st → (a, st') ∈ (micaliMemoize V σ m q st).support →
      Inv st' ∧ a ∈ MicaliSupportReply V σ m q := by
    intro q ⟨tr₁, tr₂⟩ a st' hst hmem
    cases q with
    | inl msg =>
      obtain ⟨tr₁', hm, rfl⟩ := RandomOracle.mem_support_memoizeSum_inl.mp hmem
      have hinv := RandomOracle.memoize_invariant (fun _ : List Bool => BitString.uniformList σ)
        (fun _ v => v ∈ (BitString.uniformList σ).support) msg tr₁ hst.1 (fun _ hv => hv) _ hm
      exact ⟨⟨hinv.2, hst.2⟩, mem_supportReply_of_mem_micaliOracleDist V σ m (.inl msg) hinv.1⟩
    | inr xrt =>
      obtain ⟨tr₂', hm, rfl⟩ := RandomOracle.mem_support_memoizeSum_inr.mp hmem
      have hinv := RandomOracle.memoize_invariant
        (fun q' : α × List Bool => ProbComp.eval (kilianChallenges V m q'.1))
        (fun q' v => v ∈ (ProbComp.eval (kilianChallenges V m q'.1)).support)
        xrt tr₂ hst.2 (fun _ hv => hv) _ hm
      exact ⟨⟨hst.1, hinv.2⟩, mem_supportReply_of_mem_micaliOracleDist V σ m (.inr xrt) hinv.1⟩
  have hclamp : ProbOracleComp.runWith (micaliMemoize V σ m)
      (micaliProbClamp V σ m (micaliSoundnessProg V L P)) ([], []) =
      ProbOracleComp.runWith (micaliMemoize V σ m) (micaliSoundnessProg V L P) ([], []) :=
    runWith_micaliProbClamp_of_inv (micaliMemoize V σ m) V σ m Inv
      (fun q st a st' hst hmem => (hstep q st a st' hst hmem).1)
      (fun q st a st' hst hmem => (hstep q st a st' hst hmem).2)
      (micaliSoundnessProg V L P) (by simp [Inv])
  rw [micaliSoundnessGame_eq_run_micaliMemoize]
  refine (Probability.PMF.map_apply_le_toOuterMeasure _ Prod.fst true
    (s := {out | ¬ MicaliGoodState V L out.2}) fun ⟨_, _⟩ hmem hres =>
      not_micaliGoodState_of_mem_support_micaliSoundnessProg V L σ m P (hres ▸ hmem)).trans ?_
  rw [← hclamp]
  exact toOuterMeasure_run_micaliMemoize_not_goodState_le V L σ m hsound hMT hfs_prog

/-- **Adaptive ROM soundness for the unsalted two-channel variant (on-support separate
prover/verifier Merkle budgets)** (compare [Micali2000]; [ChiesaYogev2024], Theorem 21.2.1,
printed pp. 241-242): if `P` makes at most `t_MT` Merkle hash queries and at most `t_FS`
Fiat-Shamir queries on supported replies of `micaliOracleDist V σ m`, and `micaliVerify V x proof`
makes at most `q_V` Merkle hash queries on supported replies for every `(x, proof)` in the
on-support output set `(micaliProbClamp V σ m P).support`, then `micaliSoundnessGame` accepts a
false statement with probability at most
`(t_FS + 1) * (1 / 2) ^ m + (t_MT + q_V) * ((3 * (t_MT + q_V) + (t_FS + 1)) * (1 / 2 ^ σ))`. -/
-- game-spelling: exempt[ennreal-in-signature] (PMF ENNReal bridge; NNReal API in MicaliConcrete)
theorem micaliSoundness_bound_of_prover_verifier_onSupport [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded micaliProbMTCost (micaliProbClamp V σ m P) t_MT)
    (hFS : IsCostBounded micaliProbFSCost (micaliProbClamp V σ m P) t_FS)
    (hV : ∀ x proof, (x, proof) ∈ (micaliProbClamp V σ m P).support →
      IsCostBounded micaliMTCost (micaliClamp V σ m (micaliVerify V x proof)) q_V) :
    micaliSoundnessGame V L P σ m true ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  micaliSoundness_bound V L σ m hsound hFS
    (isCostBounded_micaliMTCost_micaliProbClamp_micaliSoundnessProg V L σ m hMT hV)

/-- **Adaptive ROM soundness for the unsalted two-channel variant (all-replies separate
prover/verifier Merkle budgets)**: corollary of
`micaliSoundness_bound_of_prover_verifier_onSupport` for provers budgeted unconditionally over all
oracle replies. -/
theorem micaliSoundness_bound_of_prover_verifier [DecidableEq α] (V : PCPVerifier α) (L : Set α)
    (σ m : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool, 2 * V.acceptCount x π ≤ 2 ^ V.coins x)
    {P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded micaliProbMTCost P t_MT)
    (hFS : IsCostBounded micaliProbFSCost P t_FS)
    (hV : ∀ x proof, (x, proof) ∈ P.support →
      IsCostBounded micaliMTCost (micaliVerify V x proof) q_V) :
    micaliSoundnessGame V L P σ m true ≤
      ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  micaliSoundness_bound_of_prover_verifier_onSupport V L σ m hsound
    (isCostBounded_micaliProbClamp_of_isCostBounded hMT)
    (isCostBounded_micaliProbClamp_of_isCostBounded hFS)
    fun x proof hmem =>
      isCostBounded_micaliClamp_of_isCostBounded
        (hV x proof (by
          rw [support_micaliProbClamp] at hmem
          exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) P hmem))

/-! ### Part 4: Honest Prover Efficiency, Succinctness, and CS-Proofs for `NP` -/

/-- On supported replies of `micaliOracleDist V σ m`, `micaliVerify V x proof` makes at most
`m * (d * (kilianDepth V x + 1))` Merkle hash queries whenever `V` makes at most `d` queries on
every `V.coins x`-bit challenge string. -/
theorem isCostBounded_micaliMTCost_micaliClamp_micaliVerify {V : PCPVerifier α} {σ m d : ℕ}
    {x : α} (hq : ∀ ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (proof : MicaliProof) :
    IsCostBounded micaliMTCost (micaliClamp V σ m (micaliVerify V x proof))
      (m * (d * (kilianDepth V x + 1))) := by
  unfold micaliVerify micaliClamp
  simp only [OracleComp.interpret_bind, OracleComp.liftRight_query, OracleComp.interpret_query,
    bind_map_left]
  refine ((IsCostBounded.query (spec := MicaliSpec α) (cost := micaliMTCost)
    (.inr (x, proof.root))).bind (m := m * (d * (kilianDepth V x + 1))) fun ρs => ?_).mono
      (by simp [micaliMTCost])
  obtain ⟨hm, hρs⟩ := micaliClampReply_mem_supportReply V σ m (.inr (x, proof.root)) ρs
  refine isCostBounded_micaliClamp_of_isCostBounded
    (IsCostBounded.liftLeft (cost := micaliMTCost) ?_ fun _ => le_rfl)
  unfold kilianVerifyProg
  refine ((IsCostBounded.mapM (n := d * (kilianDepth V x + 1)) fun ⟨ρ, answers⟩ hmem => ?_).mono
    (Nat.mul_le_mul_right _ ((List.length_zip ▸ Nat.min_le_left _ _).trans hm.le))).bind_pure
  unfold kilianCheckProg
  exact ((IsCostBounded.mapM (n := kilianDepth V x + 1) fun ⟨a, o⟩ _ =>
    isQueryBounded_merkleVerifyProg (kilianDepth V x) proof.root (kilianPosition V x a)
      [o.leaf] o.path).mono
    (Nat.mul_le_mul_right _ ((List.length_zip ▸ Nat.min_le_left _ _).trans
      (hq ρ (hρs ρ (List.of_mem_zip hmem).1))))).bind_pure

private theorem isQueryBounded_merkleLeafLevelProg (leaves : List (List Bool)) :
    IsQueryBounded (merkleLeafLevelProg leaves) (2 ^ Nat.clog 2 leaves.length) := by
  simpa [merkleLeafLevelProg] using
    IsCostBounded.mapM (inputs := List.range (2 ^ Nat.clog 2 leaves.length))
      (program := fun i => OracleComp.query (spec := MerkleHashSpec) (leaves.getD i []))
      (n := 1) fun _ _ => IsCostBounded.query _

private theorem isQueryBounded_merkleParentsProg (level : List (List Bool)) :
    IsQueryBounded (merkleParentsProg level) (level.length / 2) := by
  simpa [merkleParentsProg] using
    IsCostBounded.mapM (inputs := List.range (level.length / 2))
      (program := fun i => OracleComp.query (spec := MerkleHashSpec)
        (encProd encBits encBits (level.getD (2 * i) [], level.getD (2 * i + 1) [])))
      (n := 1) fun _ _ => IsCostBounded.query _

private theorem length_mem_support_merkleLevelProg (leaves : List (List Bool)) (j : ℕ) :
    ∀ lvl ∈ (merkleLevelProg leaves j).support,
      lvl.length = 2 ^ Nat.clog 2 leaves.length / 2 ^ j := by
  induction j with
  | zero =>
    intro lvl hlvl
    have hfor := (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hlvl
    simpa [merkleLevelProg, merkleLeafLevelProg] using hfor.length_eq.symm
  | succ j ih =>
    intro lvl hlvl
    obtain ⟨prev, hprev, hpar⟩ := OracleComp.mem_supportWith_bind_iff.mp hlvl
    have hfor := (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hpar
    have hlen : lvl.length = prev.length / 2 := by
      simpa [merkleParentsProg] using hfor.length_eq.symm
    rw [hlen, ih prev hprev, Nat.div_div_eq_div_mul, ← pow_succ]

private theorem isQueryBounded_merkleLevelProg (leaves : List (List Bool)) (j : ℕ) :
    IsQueryBounded (merkleLevelProg leaves j)
      (2 * 2 ^ Nat.clog 2 leaves.length - 2 ^ Nat.clog 2 leaves.length / 2 ^ j) := by
  induction j with
  | zero =>
    have h := isQueryBounded_merkleLeafLevelProg leaves
    exact h.mono (by omega)
  | succ j ih =>
    set n := 2 ^ Nat.clog 2 leaves.length
    have hstep := ih.bind_on_support fun prev hprev =>
      (isQueryBounded_merkleParentsProg prev).mono
        (by rw [length_mem_support_merkleLevelProg leaves j prev hprev])
    refine hstep.mono ?_
    have hdiv1 : n / 2 ^ j ≤ n := Nat.div_le_self n _
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    set k := n / 2 ^ j
    omega

private theorem isQueryBounded_merkleRootProg (leaves : List (List Bool)) :
    IsQueryBounded (merkleRootProg leaves) (2 * 2 ^ Nat.clog 2 leaves.length) :=
  ((isQueryBounded_merkleLevelProg leaves (Nat.clog 2 leaves.length)).bind_pure).mono
    (Nat.sub_le _ _)

private theorem isQueryBounded_merklePathLoopProg (d : ℕ) :
    ∀ state : List (List Bool) × ℕ × List (List Bool),
      IsQueryBounded (merklePathLoopProg d state) state.1.length := by
  induction d with
  | zero =>
    intro state
    exact .pure state state.1.length
  | succ d ih =>
    intro ⟨level, pos, path⟩
    have hstep : IsQueryBounded (merklePathStepProg (level, pos, path)) (level.length / 2) :=
      (isQueryBounded_merkleParentsProg level).bind_pure
    refine (hstep.bind_on_support (m := level.length / 2) fun st' hst' => ?_).mono (by
      dsimp only
      omega)
    obtain ⟨parents, hpar, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hst'
    rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hpure
    have hfor := (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp hpar
    have hlen : st'.1.length = level.length / 2 := by
      rw [hpure]
      simpa [merkleParentsProg] using hfor.length_eq.symm
    exact (ih st').mono (by rw [hlen])

private theorem isQueryBounded_merklePathProg (leaves : List (List Bool)) (i : ℕ) :
    IsQueryBounded (merklePathProg leaves i) (2 * 2 ^ Nat.clog 2 leaves.length) := by
  refine ((isQueryBounded_merkleLeafLevelProg leaves).bind_on_support
    (m := 2 ^ Nat.clog 2 leaves.length) fun level0 h0 => ?_).mono (by omega)
  have hfor := (OracleComp.mem_supportWith_mapM_iff _ _ _ _).mp h0
  have hlen : level0.length = 2 ^ Nat.clog 2 leaves.length := by
    simpa [merkleLeafLevelProg] using hfor.length_eq.symm
  exact ((isQueryBounded_merklePathLoopProg (Nat.clog 2 leaves.length) (level0, i, [])).mono
    (by rw [hlen])).bind_pure

private theorem isQueryBounded_kilianOpenProg {V : PCPVerifier α} {d : ℕ} {x : α}
    (table : List Bool) {ρ : List Bool} (hq : (V.queries (x, ρ)).length ≤ d) :
    IsQueryBounded (kilianOpenProg V x table ρ) (d * (2 * 2 ^ kilianDepth V x)) := by
  refine (IsCostBounded.mapM (n := 2 * 2 ^ kilianDepth V x) fun a _ => ?_).mono
    (Nat.mul_le_mul_right _ hq)
  have hpath := isQueryBounded_merklePathProg (kilianLeaves (kilianTable V x table))
    (kilianPosition V x a)
  simpa [kilianLeaves, kilianDepth] using hpath.bind fun path => .pure
    ({ leaf := (kilianTable V x table).getD (kilianPosition V x a) false, path := path } :
      MerkleOpening Bool) 0

/-- On supported replies of `micaliOracleDist V σ m`, the honest prover `micaliProve` makes at most
`1` Fiat-Shamir query. -/
theorem isCostBounded_micaliFSCost_micaliClamp_micaliProve (V : PCPVerifier α) (σ m : ℕ)
    (x : α) (table : List Bool) :
    IsCostBounded micaliFSCost (micaliClamp V σ m (micaliProve V x table)) 1 := by
  refine isCostBounded_micaliClamp_of_isCostBounded ?_
  unfold micaliProve
  refine (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _).bind_zero_left fun root => ?_
  refine (IsCostBounded.query (spec := MicaliSpec α) (cost := micaliFSCost)
    (.inr (x, root))).bind_zero_right fun ρs => ?_
  exact (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _).bind_pure

/-- On supported replies of `micaliOracleDist V σ m`, the honest prover `micaliProve` makes at most
`(1 + m * d) * (2 * 2 ^ kilianDepth V x)` Merkle hash queries whenever `V` makes at most `d`
queries on `V.coins x`-bit coins. -/
theorem isCostBounded_micaliMTCost_micaliClamp_micaliProve {V : PCPVerifier α} {σ m d : ℕ}
    {x : α} (hq : ∀ ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d)
    (table : List Bool) :
    IsCostBounded micaliMTCost (micaliClamp V σ m (micaliProve V x table))
      ((1 + m * d) * (2 * 2 ^ kilianDepth V x)) := by
  have hcommit : IsCostBounded micaliMTCost
      (micaliClamp V σ m (OracleComp.liftLeft (spec₂ := MicaliFSSpec α)
        (kilianCommitProg V x table))) (2 * 2 ^ kilianDepth V x) :=
    isCostBounded_micaliClamp_of_isCostBounded <| by
      simpa [kilianCommitProg, kilianLeaves, kilianDepth] using
        (isQueryBounded_merkleRootProg (kilianLeaves (kilianTable V x table))).liftLeft
          (cost := micaliMTCost) fun _ => le_rfl
  rw [show (1 + m * d) * (2 * 2 ^ kilianDepth V x) =
      2 * 2 ^ kilianDepth V x + m * (d * (2 * 2 ^ kilianDepth V x)) by ring]
  unfold micaliProve
  simp only [micaliClamp, OracleComp.interpret_bind, OracleComp.liftRight_query,
    OracleComp.interpret_query, bind_map_left]
  refine hcommit.bind fun root => ?_
  refine (IsCostBounded.query (spec := MicaliSpec α) (cost := micaliMTCost)
    (.inr (x, root))).bind_zero_left fun ρs => ?_
  set ρs' := micaliClampReply V σ m (.inr (x, root)) ρs
  obtain ⟨hm, hρs⟩ := micaliClampReply_mem_supportReply V σ m (.inr (x, root)) ρs
  have hresp : IsQueryBounded (kilianRespondProg V x table ρs')
      (m * (d * (2 * 2 ^ kilianDepth V x))) := by
    simpa [kilianRespondProg, hm] using
      IsCostBounded.mapM fun ρ hρ => isQueryBounded_kilianOpenProg table (hq ρ (hρs ρ hρ))
  exact (isCostBounded_micaliClamp_of_isCostBounded
    (hresp.liftLeft (cost := micaliMTCost) fun _ => le_rfl)).bind fun resp =>
      .pure ({ root := root, response := resp } : MicaliProof) 0

private theorem pow_kilianDepth_le_poly {enc : α ↪ List Bool} {V : PCPVerifier α} {c d : ℕ}
    {x : α} (hcoins : V.coins x ≤ c * (Nat.log 2 (enc x).length + 1))
    (hq : ∀ ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    2 ^ kilianDepth V x ≤ 2 * ((2 * (enc x).length + 2) ^ c * d) + 1 := by
  have hclog : ∀ n : ℕ, 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := fun n => by
    rcases n with _ | _ | n
    · decide
    · decide
    · have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) (by omega)
      have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
        (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
      have hpow : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      change 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) + 1
      omega
  have hlog : 2 ^ (Nat.log 2 (enc x).length + 1) ≤ 2 * (enc x).length + 2 := by
    by_cases h0 : (enc x).length = 0
    · simp [h0]
    · have hle := Nat.pow_log_le_self 2 h0
      rw [pow_succ]
      omega
  have hcoinsPow : 2 ^ V.coins x ≤ (2 * (enc x).length + 2) ^ c :=
    (Nat.pow_le_pow_right (by decide) hcoins).trans <| by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hlog c
  have hqt : (V.queryTable x).length ≤ (2 * (enc x).length + 2) ^ c * d :=
    (length_queryTable_le hq).trans (Nat.mul_le_mul_right d hcoinsPow)
  exact (hclog (V.queryTable x).length).trans (by omega)

/-- Fixed-width keyed hash adapter lifting an unkeyed `σ`-bit polynomial-time hash `hTree` to a
length-preserving keyed hash family `H' : List Bool → List Bool → List Bool` agreeing with `hTree`
at key `List.replicate σ false`. -/
theorem exists_keyedHash_of_unkeyed {hTree : List Bool → List Bool} {σ : ℕ}
    (hlen : ∀ y, (hTree y).length = σ)
    (hTreePoly : ComputableInPolyTime hTree encBits encBits) :
    ∃ H' : List Bool → List Bool → List Bool,
      (∀ k y, (H' k y).length = k.length) ∧
      ComputableInPolyTime (fun p : List Bool × List Bool => H' p.1 p.2)
        (encProd encBits encBits) encBits ∧
      H' (List.replicate σ false) = hTree := by
  refine ⟨fun k y => if k.length == σ then hTree y else List.replicate k.length false,
    fun k y => ?_, ?_, funext fun y => by simp⟩
  · dsimp only
    split_ifs with h
    · rw [hlen y, beq_iff_eq.mp h]
    · simp
  · realize_ppt

/-- On-support Merkle query count `(1 + m * d) * (2 * 2 ^ kilianDepth V x)` of the honest Micali
prover is bounded by a fixed polynomial in `m + (enc x).length`. -/
theorem micaliProve_mtQueries_le_poly {enc : α ↪ List Bool} {V : PCPVerifier α} {c d : ℕ}
    {x : α} (hcoins : V.coins x ≤ c * (Nat.log 2 (enc x).length + 1))
    (hq : ∀ ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) (m : ℕ) :
    (1 + m * d) * (2 * 2 ^ kilianDepth V x) ≤
      (1 + (m + (enc x).length) * d) *
        (2 * (2 * ((2 * (m + (enc x).length) + 2) ^ c * d) + 1)) := by
  have hpow := pow_kilianDepth_le_poly hcoins hq
  have h1 : 1 + m * d ≤ 1 + (m + (enc x).length) * d :=
    Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_add_right _ _)) 1
  have h2 : 2 ^ kilianDepth V x ≤ 2 * ((2 * (m + (enc x).length) + 2) ^ c * d) + 1 :=
    hpow.trans <| Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d
      (Nat.pow_le_pow_left (by omega) c))) 1
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul_left 2 h2)

/-- **Pure honest Micali prover efficiency**: for any fixed-width polynomial-time deterministic
Merkle hash `hTree` (`σ`-bit outputs), polynomial-time Fiat-Shamir hash `hFS`, and polynomial-time
PCP verifier `V` with `O(log |enc x|)` coins, `micaliProvePure hTree hFS V` runs in polynomial
time in `(x, table)`. -/
theorem computableInPolyTime_micaliProvePure {enc : α ↪ List Bool}
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ c : ℕ}
    (hlen : ∀ y, (hTree y).length = σ)
    (hTreePoly : ComputableInPolyTime hTree encBits encBits)
    (hFSPoly : ComputableInPolyTime hFS (encProd enc encBits) (encList encBits))
    (hV : V.PolyTime enc)
    (hcoins : ∀ a, V.coins a ≤ c * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        let prf := micaliProvePure hTree hFS V p.1 p.2
        (prf.root, prf.response))
      (encProd enc encBits) (encProd encBits encKilianResponse) := by
  obtain ⟨H', hH'_len, hH'_poly, hH'_eq⟩ := exists_keyedHash_of_unkeyed hlen hTreePoly
  have hpar_eq : merkleParents (fun _ => hTree) [] =
      merkleParents H' (List.replicate σ false) :=
    funext fun _ => by simp [merkleParents, hH'_eq]
  have hstep_eq : merklePathStep (fun _ => hTree) [] =
      merklePathStep H' (List.replicate σ false) :=
    funext fun _ => by simp [merklePathStep, hpar_eq]
  have hcommit_eq : ∀ x table,
      kilianCommit (fun _ => hTree) V [] x table =
        kilianCommit H' V (List.replicate σ false) x table := fun x table => by
    simp [kilianCommit, merkleRoot, merkleLevel, merkleLeafLevel, hpar_eq, hH'_eq]
  have hrespond_eq : ∀ x table ρs,
      kilianRespond (fun _ => hTree) V [] x table ρs =
        kilianRespond H' V (List.replicate σ false) x table ρs := fun x table ρs => by
    simp [kilianRespond, kilianOpen, merklePath, merkleLeafLevel, hstep_eq, hH'_eq]
  have hcommit := computableInPolyTime_kilianCommit hH'_poly hH'_len hV hcoins
  have hrespond := computableInPolyTime_kilianRespond hH'_poly hH'_len hV hcoins
  have heq :
      (fun p : α × List Bool =>
        let prf := micaliProvePure hTree hFS V p.1 p.2
        (prf.root, prf.response)) =
      fun p : α × List Bool =>
        let pin : KilianProverInput α := ⟨List.replicate σ false, p.1, p.2⟩
        let root := kilianCommit H' V pin.key pin.stmt pin.table
        (root, kilianRespond H' V pin.key pin.stmt pin.table (hFS (p.1, root))) := by
    funext ⟨x, table⟩
    simp only [micaliProvePure, hcommit_eq, hrespond_eq]
  rw [heq]
  realize_ppt

/-- The payload bits of a non-interactive Micali proof: the Merkle root and the opening
responses. -/
@[expose]
def micaliProofBits (proof : MicaliProof) : ℕ :=
  proof.root.length + kilianResponseBits proof.response

/-- **Honest Micali proof size** in the PCP parameters: with `σ`-bit Merkle digests and `m`
Fiat–Shamir challenge strings of `r = V.coins x` bits, the honest proof `micaliProvePure` has at
most `σ + m * (q * (1 + (r + ⌈log₂ q⌉) * σ))` payload bits. -/
theorem micaliProofBits_micaliProvePure_le {hTree : List Bool → List Bool}
    {hFS : α × List Bool → List (List Bool)} {V : PCPVerifier α} {σ m : ℕ}
    (hlen : ∀ y, (hTree y).length = σ) {x : α} {table : List Bool}
    (hm : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x)
    {q : ℕ} (hq : ∀ ρ : List Bool, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ q) :
    micaliProofBits (micaliProvePure hTree hFS V x table) ≤
      σ + m * (q * (1 + (V.coins x + Nat.clog 2 q) * σ)) := by
  set H : List Bool → List Bool → List Bool := fun k y =>
    if k.length = σ then hTree y else List.replicate k.length false
  set k₀ : List Bool := List.replicate σ false
  have hH_eq : H k₀ = hTree := funext fun y => by simp [H, k₀]
  have hlenH : ∀ k y, (H k y).length = k.length := fun k y => by
    by_cases hk : k.length = σ <;> simp [H, hk, hlen y]
  have hstep_eq : merklePathStep (fun _ => hTree) [] = merklePathStep H k₀ :=
    funext fun _ => by simp [merklePathStep, merkleParents, hH_eq]
  have hrespond (ρs : List (List Bool)) :
      kilianRespond (fun _ => hTree) V [] x table ρs = kilianRespond H V k₀ x table ρs := by
    simp [kilianRespond, kilianOpen, merklePath, merkleLeafLevel, hstep_eq, hH_eq]
  have hroot : (kilianCommit (fun _ => hTree) V [] x table).length ≤ σ :=
    (length_merkleRoot (H := fun _ => hTree) (k := []) hlen _).le
  have hresp := kilianResponseBits_kilianRespond_le hlenH (k := k₀) (table := table) hq hρs
  have hdepth : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length *
      (q * (1 + kilianDepth V x * k₀.length)) ≤
      m * (q * (1 + (V.coins x + Nat.clog 2 q) * σ)) := by
    rw [hm, List.length_replicate]
    gcongr
    exact kilianDepth_le hq
  simp only [micaliProofBits, micaliProvePure, hrespond]
  omega

/-- **Polylogarithmic Micali proof size**: for a verifier with at most `c * (log₂ |enc x| + 1)`
random bits and at most `q` queries per random string, the honest proof `micaliProvePure` with
`σ`-bit Merkle digests and `m` repetitions has at most
`(1 + q + q * c + q * ⌈log₂ q⌉) * (σ + m + 1) ^ 2 * (log₂ |enc x| + 1)` payload bits. -/
theorem micaliProofBits_micaliProvePure_le_log {enc : α ↪ List Bool} {c : ℕ}
    {hTree : List Bool → List Bool} {hFS : α × List Bool → List (List Bool)}
    {V : PCPVerifier α} {σ m : ℕ} (hlen : ∀ y, (hTree y).length = σ)
    {x : α} {table : List Bool}
    (hm : (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m)
    (hρs : ∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x)
    {q : ℕ} (hq : ∀ ρ : List Bool, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ q)
    (hcoins : V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) :
    micaliProofBits (micaliProvePure hTree hFS V x table) ≤
      (1 + q + q * c + q * Nat.clog 2 q) * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) := by
  set ℓ := Nat.log 2 (enc x).length + 1
  set L := Nat.clog 2 q
  have hℓ : 1 ≤ ℓ := Nat.le_add_left 1 _
  have hstep : σ + m * (q * (1 + (V.coins x + L) * σ)) ≤
      σ + m * (q * (1 + (c * ℓ + L) * σ)) := by gcongr
  refine ((micaliProofBits_micaliProvePure_le hlen hm hρs hq).trans hstep).trans ?_
  have hms : m * σ ≤ (σ + m + 1) ^ 2 := by nlinarith
  have hmℓ : m ≤ (σ + m + 1) ^ 2 * ℓ := by nlinarith
  have h₄ : m * σ ≤ (σ + m + 1) ^ 2 * ℓ := by nlinarith
  nlinarith [Nat.mul_le_mul_left q hmℓ,
    Nat.mul_le_mul_left (q * c) (Nat.mul_le_mul_right ℓ hms), Nat.mul_le_mul_left (q * L) h₄]

/-- **Unsalted two-channel Micali CS proofs for arbitrary NP relations in the Random Oracle
Model** (compare [Micali2000]; [ChiesaYogev2024], Construction 21.1.1 and Theorem 21.2.1): every
NP relation `R : NPRelation enc` has a polynomial-time PCP verifier `V` with `O(log n)` random bits
and at most `d` queries per random string together with a polynomial-time witness compiler
`compile : α × List Bool → List Bool` such that:
* `compile` turns every `R`-witness into a table accepted by `V.tableVerifier`, and the honest
  unsalted two-channel Micali ROM protocol accepts `compile (x, w)` with probability `1` for every
  `R.IsWitness x w` (`micaliHonestGame_eq_pure_true`),
* the honest prover `micaliProve` makes at most `1` Fiat-Shamir query and polynomially many
  (`(1 + m * d) * (2 * 2 ^ kilianDepth V x) ≤ qProve (m + |enc x|)`) Merkle queries on supported
  replies of `micaliOracleDist V σ m`, and `micaliProvePure` composed with `compile` runs in
  polynomial time for any fixed-width polynomial-time deterministic oracles `(hTree, hFS)`,
* the protocol satisfies the unconditional on-support ROM soundness bound `micaliSoundness_bound`
  against any randomized cheating prover `P` with on-support Fiat-Shamir budget `t_FS` and total
  on-support Merkle budget `Q_MT`, and
* honest proofs have `O((σ + m + 1)² · (log₂ |enc x| + 1))` payload bits.

Native word-oracle ROM runtime for both the honest prover and the bounded-prefix raw verifier is
certified in `exists_micaliRawCSProof_of_npRelation` (`Kilian.MicaliRaw`). -/
theorem exists_micaliCSProof_of_npRelation [DecidableEq α] {enc : α ↪ List Bool}
    (R : NPRelation enc) :
    ∃ (V : PCPVerifier α) (compile : α × List Bool → List Bool) (c d : ℕ) (qProve : ℕ → ℕ),
      V.PolyTime enc ∧
      (∀ x, V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) ∧
      (∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) ∧
      ComputableInPolyTime compile (encProd enc encBits) encBits ∧
      PolynomiallyBounded qProve ∧
      (∀ σ m x table,
        IsCostBounded micaliFSCost (micaliClamp V σ m (micaliProve V x table)) 1 ∧
        IsCostBounded micaliMTCost (micaliClamp V σ m (micaliProve V x table))
          ((1 + m * d) * (2 * 2 ^ kilianDepth V x)) ∧
        (1 + m * d) * (2 * 2 ^ kilianDepth V x) ≤ qProve (m + (enc x).length)) ∧
      (∀ (σ : ℕ) (hTree : List Bool → List Bool) (hFS : α × List Bool → List (List Bool)),
        (∀ y, (hTree y).length = σ) →
        ComputableInPolyTime hTree encBits encBits →
        ComputableInPolyTime hFS (encProd enc encBits) (encList encBits) →
        ComputableInPolyTime
          (fun p : α × List Bool =>
            let prf := micaliProvePure hTree hFS V p.1 (compile p)
            (prf.root, prf.response))
          (encProd enc encBits) (encProd encBits encKilianResponse)) ∧
      (∀ x, x ∈ R.language ↔ ∃ table, V.tableVerifier (x, table) = true) ∧
      (∀ x w, R.IsWitness x w → V.tableVerifier (x, compile (x, w)) = true) ∧
      (∀ x w, R.IsWitness x w →
        ∀ σ m, micaliHonestGame V x (compile (x, w)) σ m = PMF.pure true) ∧
      (∀ (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (t_FS Q_MT σ m : ℕ),
        IsCostBounded micaliProbFSCost (micaliProbClamp V σ m P) t_FS →
        IsCostBounded micaliProbMTCost (micaliProbClamp V σ m (micaliSoundnessProg V R.language P))
          Q_MT →
        micaliSoundnessGame V R.language P σ m true ≤
          ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
            (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))) ∧
      ∃ C : ℕ, ∀ (σ m : ℕ) (hTree : List Bool → List Bool)
        (hFS : α × List Bool → List (List Bool)) (x : α) (table : List Bool),
        (∀ y, (hTree y).length = σ) →
        (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m →
        (∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x) →
          micaliProofBits (micaliProvePure hTree hFS V x table) ≤
            C * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) := by
  obtain ⟨V, compile, c, d, hV, hpcp, hcompile, hacc⟩ := exists_pcpVerifier_of_npRelation enc R
  have hq (x : α) (ρ : List Bool) (hρ : ρ.length = V.coins x) : (V.queries (x, ρ)).length ≤ d :=
    by simpa using hpcp.length_queries_le x ρ hρ
  let qProve : ℕ → ℕ := fun u => (1 + u * d) * (2 * (2 * ((2 * u + 2) ^ c * d) + 1))
  have hqProve_pb : PolynomiallyBounded qProve := by
    dsimp only [qProve]
    fun_prop
  refine ⟨V, compile, c, d, qProve, hV, hpcp.coins_le, hq, hcompile, hqProve_pb,
    fun σ m x table => ⟨isCostBounded_micaliFSCost_micaliClamp_micaliProve V σ m x table,
      isCostBounded_micaliMTCost_micaliClamp_micaliProve (fun ρ hρ => hq x ρ hρ) table, ?_⟩,
    fun σ hTree hFS hlen hTreePoly hFSPoly => ?_,
    hpcp.mem_iff_exists_tableVerifier, hacc,
    fun x w hw σ m => micaliHonestGame_eq_pure_true V (hacc x w hw) σ m,
    fun P t_FS Q_MT σ m hFS hMT => micaliSoundness_bound V R.language σ m hpcp.sound hFS hMT,
    _, fun σ m hTree hFS x table hlen hm hρs =>
      micaliProofBits_micaliProvePure_le_log hlen hm hρs (fun ρ hρ => hq x ρ hρ)
        (hpcp.coins_le x)⟩
  · exact micaliProve_mtQueries_le_poly (hpcp.coins_le x) (hq x) m
  · have hpure := computableInPolyTime_micaliProvePure hlen hTreePoly hFSPoly hV hpcp.coins_le
    have harg : ComputableInPolyTime (fun p : α × List Bool => (p.1, compile p))
        (encProd enc encBits) (encProd enc encBits) := by
      realize_ppt
    simpa only [Function.comp_def] using hpure.comp harg

/-- **Unsalted two-channel Micali CS proofs for `NP` in the Random Oracle Model** (compare
[Micali2000]; [ChiesaYogev2024], Construction 21.1.1 and Theorem 21.2.1): every language `L ∈ NP`
has a polynomial-time PCP verifier `V` with `O(log n)` random bits and a constant number of queries
whose accepted compact tables (`V.tableVerifier`) characterize `L`, such that the unsalted
two-channel non-interactive ROM protocol over `V`:
* accepts the honest prover with probability `1` on every accepted compact table
  (`micaliHonestGame_eq_pure_true`), with polynomial on-support honest prover query complexity and
  polynomial-time pure proving,
* satisfies the unconditional on-support ROM soundness bound `micaliSoundness_bound` against any
  randomized cheating prover `P` with on-support Fiat-Shamir budget `t_FS` and total on-support
  Merkle budget `Q_MT`, and
* produces honest proofs of `O((σ + m + 1)² · (log₂ |enc x| + 1))` payload bits. -/
theorem exists_micaliCSProof_of_mem_NP [DecidableEq α] {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ NP enc) :
    ∃ (V : PCPVerifier α) (c d : ℕ) (qProve : ℕ → ℕ), V.PolyTime enc ∧
      (∀ x, V.coins x ≤ c * (Nat.log 2 (enc x).length + 1)) ∧
      (∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) ∧
      PolynomiallyBounded qProve ∧
      (∀ σ m x table,
        IsCostBounded micaliFSCost (micaliClamp V σ m (micaliProve V x table)) 1 ∧
        IsCostBounded micaliMTCost (micaliClamp V σ m (micaliProve V x table))
          ((1 + m * d) * (2 * 2 ^ kilianDepth V x)) ∧
        (1 + m * d) * (2 * 2 ^ kilianDepth V x) ≤ qProve (m + (enc x).length)) ∧
      (∀ (σ : ℕ) (hTree : List Bool → List Bool) (hFS : α × List Bool → List (List Bool)),
        (∀ y, (hTree y).length = σ) →
        ComputableInPolyTime hTree encBits encBits →
        ComputableInPolyTime hFS (encProd enc encBits) (encList encBits) →
        ComputableInPolyTime
          (fun p : α × List Bool =>
            let prf := micaliProvePure hTree hFS V p.1 p.2
            (prf.root, prf.response))
          (encProd enc encBits) (encProd encBits encKilianResponse)) ∧
      (∀ x, x ∈ L ↔ ∃ table, V.tableVerifier (x, table) = true) ∧
      (∀ x table, V.tableVerifier (x, table) = true →
        ∀ σ m, micaliHonestGame V x table σ m = PMF.pure true) ∧
      (∀ (P : ProbOracleComp (MicaliSpec α) (α × MicaliProof)) (t_FS Q_MT σ m : ℕ),
        IsCostBounded micaliProbFSCost (micaliProbClamp V σ m P) t_FS →
        IsCostBounded micaliProbMTCost (micaliProbClamp V σ m (micaliSoundnessProg V L P)) Q_MT →
        micaliSoundnessGame V L P σ m true ≤
          ((t_FS + 1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ m +
            (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (t_FS + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))) ∧
      ∃ C : ℕ, ∀ (σ m : ℕ) (hTree : List Bool → List Bool)
        (hFS : α × List Bool → List (List Bool)) (x : α) (table : List Bool),
        (∀ y, (hTree y).length = σ) →
        (hFS (x, kilianCommit (fun _ => hTree) V [] x table)).length = m →
        (∀ ρ ∈ hFS (x, kilianCommit (fun _ => hTree) V [] x table), ρ.length = V.coins x) →
          micaliProofBits (micaliProvePure hTree hFS V x table) ≤
            C * (σ + m + 1) ^ 2 * (Nat.log 2 (enc x).length + 1) := by
  obtain ⟨R, rfl⟩ := (mem_NP_iff_exists_npRelation (enc := enc)).mp hL
  obtain ⟨V, _, c, d, qProve, hV, hcoins, hq, -, hqP_pb, hqP, -, hmem, -, -, hsound, hbits⟩ :=
    exists_micaliCSProof_of_npRelation R
  exact ⟨V, c, d, qProve, hV, hcoins, hq, hqP_pb, hqP,
    fun _ _ _ hlen hT hF => computableInPolyTime_micaliProvePure hlen hT hF hV hcoins,
    hmem, fun x table htable σ m => micaliHonestGame_eq_pure_true V htable σ m, hsound, hbits⟩

end Cslib.Crypto
