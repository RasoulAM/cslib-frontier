/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.Invertible
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Probability.Product.ReplaceAt
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp

/-!
# The Plinko client-preprocessing single-server PIR scheme

This module formalizes the deterministic and structural core of the Plinko updateable
client-preprocessing single-server PIR scheme of
[Hoover, Patel, Persiano and Yeo][HooverPatelPersianoYeo2025] (Section 5 and Appendix A, Figure 7).

A database `db : Fin c × Fin w → Bool` of `n = c * w` bits is partitioned into `c` blocks of size
`w`. The client maintains `nReg` regular hint slots and `nBackup` backup/promoted hint slots,
indexed by `Fin (nReg + nBackup)`, together with one invertible PRF key `keys α : Key` per block
`α : Fin c` for an iPRF `iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)`.

* **Hint lookup via iPRF inversion** (`matchingHintSlots`, `matchingHintSlotsScan`,
  `matchingHintSlots_eq_matchingHintSlotsScan`, `sampleHint`, `getHint`, `getHintScan`,
  `getHint_eq_getHintScan`): to find an active hint containing `x = (α, β)`, `matchingHintSlots`
  filters the candidate slot set `iF.inv (keys α) β` for active matching hints and `sampleHint`
  draws one uniformly at random (matching Figure 7 `GetHint` random-order scanning). The
  deterministic smallest-slot helper `getHint` is also retained for comparison. When
  `iF.IsCorrectKey (keys α)` holds, both `matchingHintSlots` and `getHint` agree with their full
  linear-scan counterparts over all `nReg + nBackup` slots.
* **Offline single-pass entry streaming** (`initPlinkoState`, `streamEntry`, `streamPreprocess`,
  `foldr_streamEntry_univ`, `PlinkoState.valid_streamPreprocess`): streaming each database entry
  `x = (α, β)` once and updating only the slots in `iF.inv (keys α) β` establishes the parity and
  cache validity invariant `PlinkoState.Valid`.
* **Online query, answer, reconstruction, and backup promotion** (`buildQuery`, `plinkoAnswer`,
  `plinkoReconstruct`, `plinkoScheme`, `PlinkoState.step_plinkoScheme_mem_support`,
  `PlinkoState.isCorrectFrom_plinkoScheme_of_canAnswerSeq`): on an uncached query `x = (α, β)`,
  `plinkoScheme` draws a uniform matching active hint via `sampleHint`, removes `α` from its
  `(c / 2 + 1)`-block set `P` to obtain `P' = P.erase α`, randomly sends either `P'` or
  `Finset.univ \ P'` according to a fair coin `b : Bool`, replaces `α`'s offset with a random
  offset `r : Fin w`, reconstructs `db x = p + r_b`, consumes the matched hint, promotes the next
  backup hint `T[j']` into `H[j']`, and caches `(db x, j')` in `cache x`. Under `Valid` and
  `CanAnswerSeq`, `plinkoScheme` satisfies `Scheme.IsCorrectFrom` and preserves `Valid` across
  every reachable slot choice and cache path.
* **Multi-query ideal-iPRF privacy, query map, and idealized stand-in**
  (`eval_buildQuery_conditioned_eq_plinkoSim`, `eval_queryTranscript_plinkoScheme_of_nodup`,
  `plinkoHybridScheme`, `isPerfectlyPrivateWith_plinkoHybridScheme`): when `Even c`, `buildQuery`
  sends a uniform regular hint conditioned on containing `x = (α, β)`, together with a uniform coin
  and replacement offset, to `plinkoSim c w` (a uniform `(c / 2)`-subset of blocks with independent
  uniform offsets). Using `sampleHint` inside `plinkoScheme` with `idealInvertiblePRF`,
  `eval_queryTranscript_plinkoScheme_of_nodup` proves that the non-adaptive query transcript of
  `plinkoScheme` on any duplicate-free list `xs` of length at most `nBackup + 1` has the exact law
  of `simTranscript (plinkoSim c w) xs.length` (whereas deterministic smallest-slot `getHint`
  combined with end-promotion breaks 2-query privacy even under `idealInvertiblePRF`). The
  idealized stand-in `plinkoHybridScheme` additionally establishes adaptive perfect privacy without
  a hint table or iPRF; full computational iPRF privacy and repeated-query adaptive privacy of
  `plinkoScheme` remain open (#5736).
* **Database and hint updates** (`updateDB`, `updateHint`, `updateState`,
  `PlinkoState.valid_updateHint_delta`, `PlinkoState.valid_updateHint`,
  `PlinkoState.valid_updateState`, `PlinkoState.canAnswer_updateHint_iff`):
  updating entry `i = (α, β)` to `d` via summary `δ = ⟨i, db i + d⟩` touches three things: the
  candidate slots in `iF.inv (keys α) β`, the active promoted hint linked to the cached entry
  (its stored entry is `i`, and its slot need not be a candidate), and the cache entry `cache i`.
  It preserves `PlinkoState.Valid` against `Function.update db i d` as well as
  `PlinkoState.CanAnswer`.

## Main definitions

* `blockParity`, `PlinkoQuery`, `buildQuery`, `plinkoAnswer`, `plinkoReconstruct`:
  block-offset parities, online query construction, server answer, and client reconstruction.
* `ActiveHint`, `BackupHint`, `PlinkoState`, `ExtractedHint`, `MatchedHint`, `getHintAt`,
  `matchingHintSlots`, `matchingHintSlotsScan`, `sampleHint`, `getHint`, `getHintScan`: client hint
  state, randomized Figure 7 hint lookup via `iF.inv`, and deterministic smallest-slot / linear-scan
  helpers.
* `initPlinkoState`, `streamEntry`, `streamPreprocess`:
  offline single-pass entry streaming (`HintInit`).
* `refreshPlinkoState`, `PlinkoState.Valid`, `PlinkoState.CanAnswer`, `PlinkoState.CanAnswerSeq`,
  `PlinkoState.nextStateAt`: online backup promotion, state validity invariant, and answerability.
* `plinkoSim`, `plinkoScheme`, `plinkoHybridScheme`: simulator, full Plinko `Scheme`, and an
  idealized stand-in `Scheme` with no iPRF, keys or hint table (#5736).
* `queryBlocksEquiv`, `queryOffsetsEquiv`: bijections that decompose a query message.
* `UpdateSummary`, `updateDB`, `updateHint`, `applyUpdates`, `updateState`: update summaries and
  the database and hint update algorithms (Definition 5.2 and Figure 7).

## Main results

* `plinkoReconstruct_plinkoAnswer_eq`: online reconstruction identity.
* `matchingHintSlots_eq_matchingHintSlotsScan`, `findHintSlot_eq_findHintSlotScan`,
  `getHint_eq_getHintScan`: equivalence of `iF.inv` lookup and linear scan.
* `foldr_streamEntry_univ`, `PlinkoState.valid_streamPreprocess`: offline streaming correctness.
* `PlinkoState.Valid.getHintAt_spec`, `PlinkoState.Valid.getHint_spec`,
  `PlinkoState.valid_nextStateAt`, `PlinkoState.step_plinkoScheme_mem_support`,
  `PlinkoState.isCorrectFrom_plinkoScheme_of_canAnswerSeq`: matched-hint specification, online
  state-validity preservation, and multi-query correctness of `plinkoScheme` under `CanAnswerSeq`.
* `PlinkoState.valid_of_mem_support_preprocess`: every preprocessed state is `Valid`, with
  inversion-correct keys when `iF.IsCorrectOnGen` holds.
* `eval_buildQuery_conditioned_eq_plinkoSim`: the query map sends a uniform regular hint
  conditioned on containing `x` to `plinkoSim c w`.
* `eval_queryTranscript_plinkoScheme_of_nodup`: exact multi-query non-adaptive transcript
  uniformity of `plinkoScheme` under `idealInvertiblePRF` for every duplicate-free query list of
  length at most `nBackup + 1`.
* `isPerfectlyPrivateWith_plinkoHybridScheme`, `eval_queryTranscript_plinkoHybridScheme`: perfect
  privacy and transcript uniformity of the idealized stand-in `plinkoHybridScheme` (#5736).
* `PlinkoState.valid_updateHint_delta`, `PlinkoState.valid_updateHint`,
  `PlinkoState.valid_updateState`, `PlinkoState.canAnswer_updateHint_iff`: hint update correctness.

## What is not proved

* Adaptive privacy of `plinkoScheme`, computational iPRF/PMNS security, and the asymptotic
  efficiency and failure bounds of Theorem 5.3 are open (#5736). For `plinkoScheme`,
  `eval_queryTranscript_plinkoScheme_of_nodup` proves exact non-adaptive transcript uniformity
  under `idealInvertiblePRF` on duplicate-free query sequences of length at most `nBackup + 1`;
  adaptive privacy is proved only for the idealized stand-in `plinkoHybridScheme` (which draws a
  fresh conditioned hint per query without an iPRF or hint table). The paper's computational
  reduction via forward iPRF security (Section 5.2, p. 23) is not formalized, and no iPRF security
  notion is defined here.
* Repeated queries (`¬ xs.Nodup`) of length `≥ 3` are not covered by
  `eval_queryTranscript_plinkoScheme_of_nodup` because `plinkoScheme` only caches `x` when a
  matching hint is found and a backup promoted; a later repeat of an index whose first query missed
  therefore observes the miss event.
* The Chernoff load bound on `|iF.inv (keys α) β|` (Section 5.2, p. 23), the failure-probability
  bound for `CanAnswerSeq`, amortized re-streaming after `nBackup` queries, the Appendix B
  Plinko-Piano variant (Figure 8), `B`-bit entries, the FHE offline phase, and the asymptotic
  runtime/storage bounds of Theorem 5.3 are not formalized (#5736).

## Modelling choices

* `plinkoScheme.query` uses `sampleHint`, which selects a matching active slot uniformly at random
  from `matchingHintSlots iF st x` (equivalent to Figure 7 `GetHint` scanning `iF.inv (K[α], β)`
  in uniformly random order and Section 5.2, p. 22 picking a random unused hint). The deterministic
  smallest-slot helper `getHint` is kept for reference, but combining smallest-slot selection with
  end-promotion at `j' ≥ nReg` breaks 2-query privacy even under `idealInvertiblePRF`.
* On a repeated (cached) query, Figure 7 `Query` issues a real query for a fresh random index that
  has not been queried before, consuming and promoting a hint for it. `plinkoScheme` instead sends
  a dummy message drawn from `plinkoSim` and leaves the hint state unchanged; the cached bit is
  returned in both cases (#5736).
* If no matching hint or no backup hint is left, the paper's scheme has failed. `plinkoScheme` then
  sends a dummy message and its output is unspecified; correctness is only claimed under
  `PlinkoState.CanAnswerSeq`.
* Regular and backup block sets are sampled for every slot, and `streamPreprocess` uses the regular
  set only in slots `j < nReg` and the backup set only in slots `j ≥ nReg`.

## References

* [A. Hoover, S. Patel, G. Persiano, K. Yeo, *Plinko: Single-Server PIR with Efficient Updates via
  Invertible PRFs*][HooverPatelPersianoYeo2025], Section 5 (Definitions 5.1–5.2, Figure 5, and
  Theorem 5.3) and Appendix A (p. 30; Figure 7, p. 31; locators follow IACR ePrint 2024/318).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing.Plinko

open Probability
open Cslib.Crypto.PRF
open scoped ENNReal NNReal

variable {c w nReg nBackup : ℕ} {Key : Type}

/-! ### Block-offset parities, queries, server answers, and reconstruction -/

/-- The parity `⊕_{a ∈ P} db (a, o a)` of database `db : Fin c × Fin w → Bool` over a subset of
blocks `P : Finset (Fin c)` at offsets `o : Fin c → Fin w`, using `BooleanRing Bool` addition
(XOR). -/
@[expose] def blockParity (db : Fin c × Fin w → Bool) (P : Finset (Fin c))
    (o : Fin c → Fin w) : Bool :=
  ∑ a ∈ P, db (a, o a)

private theorem blockParity_erase_add (db : Fin c × Fin w → Bool) {P : Finset (Fin c)} {α : Fin c}
    (hα : α ∈ P) (o : Fin c → Fin w) :
    db (α, o α) + blockParity db (P.erase α) o = blockParity db P o :=
  Finset.add_sum_erase P (fun a => db (a, o a)) hα

private theorem blockParity_insert_of_notMem (db : Fin c × Fin w → Bool) {P : Finset (Fin c)}
    {α : Fin c} (hα : α ∉ P) (o : Fin c → Fin w) :
    blockParity db (insert α P) o = db (α, o α) + blockParity db P o :=
  Finset.sum_insert hα

private theorem blockParity_update_of_notMem (db : Fin c × Fin w → Bool) {P : Finset (Fin c)}
    {α : Fin c} (hα : α ∉ P) (o : Fin c → Fin w) (β : Fin w) :
    blockParity db P (Function.update o α β) = blockParity db P o :=
  Finset.sum_congr rfl fun a ha => by simp [show a ≠ α from fun h => hα (h ▸ ha)]

/-- A Plinko online query message `(P', o)` sent to the server
([Hoover, Patel, Persiano and Yeo, Figure 7, `Query` and `Answer`][HooverPatelPersianoYeo2025]),
consisting of a block subset `blocks : Finset (Fin c)` and one offset per block
`offsets : Fin c → Fin w`. -/
@[ext]
structure PlinkoQuery (c w : ℕ) where
  /-- Subset of blocks `P'` selected by the query. -/
  blocks : Finset (Fin c)
  /-- Offset in `Fin w` for each block `a : Fin c`. -/
  offsets : Fin c → Fin w
  deriving DecidableEq

instance (c w : ℕ) : Fintype (PlinkoQuery c w) :=
  Fintype.ofEquiv (Finset (Fin c) × (Fin c → Fin w))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun q => (q.blocks, q.offsets)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (c w : ℕ) [NeZero w] : Nonempty (PlinkoQuery c w) :=
  ⟨⟨∅, fun _ => 0⟩⟩

/-- Constructs the Plinko query message from a matched hint `(P, o)` for target `x = (α, β)`,
coin `b : Bool`, and replacement offset `r : Fin w`
([Hoover, Patel, Persiano and Yeo, Section 5.2 and Figure 7, `Query`][HooverPatelPersianoYeo2025]):
removes `x.1` from `P` to form `P' = P.erase x.1`, complements `P'` when `b = true`, and replaces
the offset in block `x.1` with `r`. -/
@[expose] def buildQuery (x : Fin c × Fin w) (P : Finset (Fin c)) (o : Fin c → Fin w) (b : Bool)
    (r : Fin w) : PlinkoQuery c w :=
  ⟨if b then Finset.univ \ P.erase x.1 else P.erase x.1, Function.update o x.1 r⟩

/-- Deterministic server answer algorithm `(r₀, r₁)`
([Hoover, Patel, Persiano and Yeo, Figure 7, `Answer`][HooverPatelPersianoYeo2025]): `r₀` is the
parity of database entries in `q.blocks`, and `r₁` is the parity of database entries in
`Finset.univ \ q.blocks`. -/
@[expose] def plinkoAnswer (db : Fin c × Fin w → Bool) (q : PlinkoQuery c w) : Bool × Bool :=
  (blockParity db q.blocks q.offsets, blockParity db (Finset.univ \ q.blocks) q.offsets)

/-- Client bit reconstruction `a = p ⊕ r_b`
([Hoover, Patel, Persiano and Yeo, Figure 7, `Recon`][HooverPatelPersianoYeo2025]). -/
@[expose] def plinkoReconstruct (p b : Bool) (ans : Bool × Bool) : Bool :=
  p + (if b then ans.2 else ans.1)

/-- Online reconstruction identity
([Hoover, Patel, Persiano and Yeo, Section 5.2 and Figure 7, `Recon`][HooverPatelPersianoYeo2025]):
if `(P, o)` contains `x` (`x.1 ∈ P` and `o x.1 = x.2`), then XORing the hint parity
`blockParity db P o` with the `b`-th server parity from `plinkoAnswer db (buildQuery x P o b r)`
recovers `db x`. -/
theorem plinkoReconstruct_plinkoAnswer_eq (db : Fin c × Fin w → Bool) (x : Fin c × Fin w)
    (P : Finset (Fin c)) (o : Fin c → Fin w) (b : Bool) (r : Fin w)
    (hP : x.1 ∈ P) (ho : o x.1 = x.2) :
    plinkoReconstruct (blockParity db P o) b (plinkoAnswer db (buildQuery x P o b r)) = db x := by
  have hsel : (if b then (plinkoAnswer db (buildQuery x P o b r)).2
      else (plinkoAnswer db (buildQuery x P o b r)).1) = blockParity db (P.erase x.1) o := by
    cases b <;>
      simp [plinkoAnswer, buildQuery, blockParity_update_of_notMem db (Finset.notMem_erase x.1 P)]
  rw [plinkoReconstruct, hsel, ← blockParity_erase_add db hP o, ho, Prod.mk.eta, add_assoc,
    BooleanRing.add_self, add_zero]

/-! ### Hint state, `getHint` via `iF.inv` vs. linear scan, and single-pass entry streaming -/

/-- An active hint entry in table `H` of
[Hoover, Patel, Persiano and Yeo, Figure 7][HooverPatelPersianoYeo2025]: either an initial regular
hint `(P, p)` or a promoted backup hint `(P, x, p)` whose effective block set is `insert x.1 P`
with `x.1 ∉ P`. -/
inductive ActiveHint (c w : ℕ) where
  /-- Unconsumed regular hint with block subset `blocks` and parity `parity`. -/
  | regular (blocks : Finset (Fin c)) (parity : Bool)
  /-- Unconsumed promoted backup hint with base block subset `blocks` (`entry.1 ∉ blocks`),
  promoted index `entry`, and parity `parity`. -/
  | promoted (blocks : Finset (Fin c)) (entry : Fin c × Fin w) (parity : Bool)
  deriving DecidableEq

/-- An unconsumed backup hint `(B, p₁, p₂)` in table `T` of
[Hoover, Patel, Persiano and Yeo, Figure 7][HooverPatelPersianoYeo2025]. -/
@[ext]
structure BackupHint (c : ℕ) where
  /-- Block subset `B` of size `c / 2`. -/
  blocks : Finset (Fin c)
  /-- Parity `p₁` of database entries in blocks `a ∈ B`. -/
  parityIn : Bool
  /-- Parity `p₂` of database entries in blocks `a ∈ Finset.univ \ B`. -/
  parityOut : Bool
  deriving DecidableEq

/-- Persistent client state `(K, H, T, Q)` of Plinko
([Hoover, Patel, Persiano and Yeo, Figure 7][HooverPatelPersianoYeo2025]). -/
@[ext]
structure PlinkoState (c w nReg nBackup : ℕ) (Key : Type) where
  /-- Per-block iPRF keys `K[α]`. -/
  keys : Fin c → Key
  /-- Active regular and promoted hint table `H`, indexed by `Fin (nReg + nBackup)`. -/
  H : Fin (nReg + nBackup) → Option (ActiveHint c w)
  /-- Unconsumed backup hint table `T`, indexed by `Fin (nReg + nBackup)`. -/
  T : Fin (nReg + nBackup) → Option (BackupHint c)
  /-- Query cache `Q`, mapping each previously queried index `x` to `(db x, promotedSlot)`. -/
  cache : Fin c × Fin w → Option (Bool × Fin (nReg + nBackup))

/-- The effective block set, parity and offset vector of an active hint that contains a queried
index, as returned by `extractActiveHint`. -/
@[ext]
structure ExtractedHint (c w : ℕ) where
  /-- Effective block set of the hint (for a promoted hint, its base set plus the promoted
  block). -/
  blocks : Finset (Fin c)
  /-- Stored parity of the hint. -/
  parity : Bool
  /-- Offset of the hint in each block. -/
  offsets : Fin c → Fin w
  deriving DecidableEq

/-- A hint found by `getHint` or `getHintScan`: the slot `j` it occupies in the table `H`,
together with its effective block set, parity and offset vector. -/
@[ext]
structure MatchedHint (c w N : ℕ) where
  /-- Slot of the matched hint in the table `H`. -/
  slot : Fin N
  /-- Effective block set of the hint. -/
  blocks : Finset (Fin c)
  /-- Stored parity of the hint. -/
  parity : Bool
  /-- Offset of the hint in each block. -/
  offsets : Fin c → Fin w
  deriving DecidableEq

/-- Checks whether an active hint `h : ActiveHint c w` at slot `j` contains block `x.1` (compatible
with offset `x.2` at `x.1` when `iF.eval (keys x.1) j = x.2`) and returns its effective block set,
parity, and offset vector
([Hoover, Patel, Persiano and Yeo, Figure 7, `GetHint`][HooverPatelPersianoYeo2025]). -/
@[expose] def extractActiveHint (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (keys : Fin c → Key) (j : Fin (nReg + nBackup)) (h : ActiveHint c w) (x : Fin c × Fin w) :
    Option (ExtractedHint c w) :=
  let o : Fin c → Fin w := fun a => iF.eval (keys a) j
  match h with
  | .regular P p =>
    if x.1 ∈ P then some ⟨P, p, o⟩ else none
  | .promoted P y p =>
    if (x.1 = y.1 ∧ x.2 = y.2) ∨ (x.1 ≠ y.1 ∧ x.1 ∈ P) then
      some ⟨insert y.1 P, p, Function.update o y.1 y.2⟩
    else none

/-- Boolean predicate testing whether slot `j` in `st.H` has an active hint matching `x` under
`extractActiveHint`. -/
@[expose] def slotMatchesBlock (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (j : Fin (nReg + nBackup)) : Bool :=
  match st.H j with
  | some h => (extractActiveHint iF st.keys j h x).isSome
  | none => false

/-- Extracts the matched active hint at slot `j` in `st.H` when `st.H j` contains `x`. -/
@[expose] def getHintAt (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (j : Fin (nReg + nBackup)) : Option (MatchedHint c w (nReg + nBackup)) := do
  let h ← st.H j
  let t ← extractActiveHint iF st.keys j h x
  pure ⟨j, t.blocks, t.parity, t.offsets⟩

/-- All candidate slots in `iF.inv (st.keys x.1) x.2` whose active hint matches `x`
([Hoover, Patel, Persiano and Yeo, Figure 7, `GetHint`][HooverPatelPersianoYeo2025]). -/
@[expose] def matchingHintSlots (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    Finset (Fin (nReg + nBackup)) :=
  (iF.inv (st.keys x.1) x.2).filter (fun j => slotMatchesBlock iF st x j)

/-- Linear-scan counterpart of `matchingHintSlots` over all `nReg + nBackup` hint slots via
forward evaluations `iF.eval`. -/
@[expose] def matchingHintSlotsScan (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    Finset (Fin (nReg + nBackup)) :=
  Finset.univ.filter (fun j => iF.eval (st.keys x.1) j = x.2 ∧ slotMatchesBlock iF st x j)

/-- Algorithmic equivalence of `matchingHintSlots` and linear scan
([Hoover, Patel, Persiano and Yeo, Section 5.2, p. 21][HooverPatelPersianoYeo2025]): when
`iF.IsCorrectKey (st.keys x.1)` holds, `matchingHintSlots` via `iF.inv` equals
`matchingHintSlotsScan` over `Fin (nReg + nBackup)`. -/
theorem matchingHintSlots_eq_matchingHintSlotsScan
    {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (hcorr : iF.IsCorrectKey (st.keys x.1)) :
    matchingHintSlots iF st x = matchingHintSlotsScan iF st x := by
  ext j
  simp [matchingHintSlots, matchingHintSlotsScan, hcorr j x.2]

/-- Randomized `GetHint` via `iF.inv`
([Hoover, Patel, Persiano and Yeo, Section 5.2 and Figure 7,
`GetHint`][HooverPatelPersianoYeo2025]): samples a matching candidate slot uniformly from
`matchingHintSlots iF st x` (equivalent to scanning `iF.inv (st.keys x.1) x.2` in uniformly random
order and returning the first active match), returning `none` if no matching hint exists. -/
@[expose] noncomputable def sampleHint (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    ProbComp (Option (MatchedHint c w (nReg + nBackup))) :=
  let slots := matchingHintSlots iF st x
  if h : slots.Nonempty then
    haveI : Nonempty slots := h.to_subtype
    do
      let j ← ProbComp.uniform slots
      pure (getHintAt iF st x j.val)
  else
    pure none

/-- Deterministic smallest-slot candidate lookup in `iF.inv (st.keys x.1) x.2`. Not used by
`plinkoScheme.query` (which samples uniformly via `sampleHint` to preserve multi-query privacy). -/
@[expose] def findHintSlot (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    Option (Fin (nReg + nBackup)) :=
  ((iF.inv (st.keys x.1) x.2).sort (· ≤ ·)).find? (slotMatchesBlock iF st x)

/-- Full linear scan over all `nReg + nBackup` hint slots finding the first slot `j` where
`iF.eval (st.keys x.1) j = x.2` and `slotMatchesBlock iF st x j` holds. -/
@[expose] def findHintSlotScan (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    Option (Fin (nReg + nBackup)) :=
  (List.finRange (nReg + nBackup)).find?
    (fun j => decide (iF.eval (st.keys x.1) j = x.2) && slotMatchesBlock iF st x j)

/-- Deterministic smallest-slot `GetHint` via `iF.inv`: returns the smallest candidate slot
`j ∈ iF.inv (st.keys x.1) x.2` with a matching active hint. Retained for reference and negative
regression testing; `plinkoScheme.query` uses randomized `sampleHint` instead. -/
@[expose] def getHint (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    Option (MatchedHint c w (nReg + nBackup)) := do
  let j ← findHintSlot iF st x
  getHintAt iF st x j

/-- Linear-scan counterpart of `getHint` scanning all `nReg + nBackup` slots via forward
evaluations `iF.eval`. -/
@[expose] def getHintScan (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    Option (MatchedHint c w (nReg + nBackup)) := do
  let j ← findHintSlotScan iF st x
  getHintAt iF st x j

/-- Algorithmic equivalence of `findHintSlot` and linear scan
([Hoover, Patel, Persiano and Yeo, Section 5.2, p. 21][HooverPatelPersianoYeo2025]): when
`iF.IsCorrectKey (st.keys x.1)` holds, `findHintSlot` via `iF.inv` returns the exact same slot as
the full linear scan `findHintSlotScan` over `Fin (nReg + nBackup)`. -/
theorem findHintSlot_eq_findHintSlotScan
    {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (hcorr : iF.IsCorrectKey (st.keys x.1)) :
    findHintSlot iF st x = findHintSlotScan iF st x := by
  rw [findHintSlot, findHintSlotScan, Finset.sort_eq_filter_finRange, List.find?_filter]
  congr 1
  funext j
  simp [hcorr j x.2]

/-- When `iF.IsCorrectKey (st.keys x.1)` holds, `getHint` via `iF.inv` returns the exact same
matched hint as `getHintScan`. -/
theorem getHint_eq_getHintScan
    {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (hcorr : iF.IsCorrectKey (st.keys x.1)) :
    getHint iF st x = getHintScan iF st x := by
  rw [getHint, getHintScan, findHintSlot_eq_findHintSlotScan st x hcorr]

/-- Initializes `PlinkoState` prior to streaming the database, with regular hints in slots
`j < nReg`, backup hints in slots `j ≥ nReg`, all parities set to `false`, and an empty cache
([Hoover, Patel, Persiano and Yeo, Figure 7, `HintInit`][HooverPatelPersianoYeo2025]). -/
@[expose] def initPlinkoState (keys : Fin c → Key)
    (regBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (backupBlocks : Fin (nReg + nBackup) → Finset (Fin c)) :
    PlinkoState c w nReg nBackup Key where
  keys := keys
  H := fun j => if j.val < nReg then some (.regular (regBlocks j) false) else none
  T := fun j => if j.val < nReg then none else some ⟨backupBlocks j, false, false⟩
  cache := fun _ => none

/-- Streams a single database entry `x = (α, β)` with bit `d = db x`, updating only the candidate
slots `j ∈ iF.inv (st.keys x.1) x.2`
([Hoover, Patel, Persiano and Yeo, Figure 7, `HintInit`][HooverPatelPersianoYeo2025]). -/
@[expose] def streamEntry (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (x : Fin c × Fin w) (d : Bool) (st : PlinkoState c w nReg nBackup Key) :
    PlinkoState c w nReg nBackup Key :=
  let cand := iF.inv (st.keys x.1) x.2
  { keys := st.keys
    H := fun j =>
      if j ∈ cand then
        match st.H j with
        | some (.regular P p) =>
          if x.1 ∈ P then some (.regular P (d + p)) else some (.regular P p)
        | other => other
      else st.H j
    T := fun j =>
      if j ∈ cand then
        match st.T j with
        | some ⟨B, p₁, p₂⟩ =>
          if x.1 ∈ B then some ⟨B, d + p₁, p₂⟩ else some ⟨B, p₁, d + p₂⟩
        | none => none
      else st.T j
    cache := st.cache }

/-- Offline preprocessing result (`HintInit`) after streaming all entries `Finset.univ` of `db`. -/
@[expose] def streamPreprocess (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (db : Fin c × Fin w → Bool) (keys : Fin c → Key)
    (regBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (backupBlocks : Fin (nReg + nBackup) → Finset (Fin c)) :
    PlinkoState c w nReg nBackup Key where
  keys := keys
  H := fun j =>
    if j.val < nReg then
      some (.regular (regBlocks j) (blockParity db (regBlocks j) (fun a => iF.eval (keys a) j)))
    else none
  T := fun j =>
    if j.val < nReg then none
    else
      some ⟨backupBlocks j,
        blockParity db (backupBlocks j) (fun a => iF.eval (keys a) j),
        blockParity db (Finset.univ \ backupBlocks j) (fun a => iF.eval (keys a) j)⟩
  cache := fun _ => none

private def streamUpTo (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (db : Fin c × Fin w → Bool) (s : Finset (Fin c × Fin w)) (keys : Fin c → Key)
    (regBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (backupBlocks : Fin (nReg + nBackup) → Finset (Fin c)) :
    PlinkoState c w nReg nBackup Key where
  keys := keys
  H := fun j =>
    if j.val < nReg then
      some (.regular (regBlocks j)
        (∑ a ∈ regBlocks j, if (a, iF.eval (keys a) j) ∈ s then db (a, iF.eval (keys a) j)
          else false))
    else none
  T := fun j =>
    if j.val < nReg then none
    else
      some ⟨backupBlocks j,
        ∑ a ∈ backupBlocks j, if (a, iF.eval (keys a) j) ∈ s then db (a, iF.eval (keys a) j)
          else false,
        ∑ a ∈ Finset.univ \ backupBlocks j,
          if (a, iF.eval (keys a) j) ∈ s then db (a, iF.eval (keys a) j) else false⟩
  cache := fun _ => none

/-- Indicator sum over `a ∈ P` for `(a, o a) = x`. -/
private theorem sum_ite_pair_eq (P : Finset (Fin c)) (o : Fin c → Fin w) (x : Fin c × Fin w)
    (v : Bool) :
    (∑ a ∈ P, if (a, o a) = x then v else false) =
      if o x.1 = x.2 ∧ x.1 ∈ P then v else false := by
  rcases x with ⟨α, β⟩
  have hcongr : ∀ a ∈ P, (if (a, o a) = (α, β) then v else false) =
      if a = α then (if o α = β then v else 0) else 0 := fun a _ => by
    by_cases ha : a = α <;> simp [ha, ← Bool.zero_eq_false]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  by_cases hP : α ∈ P <;> by_cases ho : o α = β <;> simp [hP, ho, ← Bool.zero_eq_false]

private theorem sum_ite_mem_insert (db : Fin c × Fin w → Bool)
    (o : Fin c → Fin w) (P : Finset (Fin c)) {s : Finset (Fin c × Fin w)} {x : Fin c × Fin w}
    (hx : x ∉ s) :
    (∑ a ∈ P, if (a, o a) ∈ insert x s then db (a, o a) else false) =
      (if o x.1 = x.2 ∧ x.1 ∈ P then db x else false) +
        ∑ a ∈ P, if (a, o a) ∈ s then db (a, o a) else false := by
  have hpoint : ∀ a ∈ P,
      (if (a, o a) ∈ insert x s then db (a, o a) else false) =
        (if (a, o a) = x then db x else false) +
          (if (a, o a) ∈ s then db (a, o a) else false) := fun a _ => by
    by_cases hax : (a, o a) = x <;> simp [Finset.mem_insert, hax, hx, ← Bool.zero_eq_false]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, sum_ite_pair_eq]

private theorem streamEntry_streamUpTo {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    (db : Fin c × Fin w → Bool) {s : Finset (Fin c × Fin w)} {x : Fin c × Fin w} (hx : x ∉ s)
    (keys : Fin c → Key) (regBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (backupBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (hcorr : iF.IsCorrectKey (keys x.1)) :
    streamEntry iF x (db x) (streamUpTo iF db s keys regBlocks backupBlocks) =
      streamUpTo iF db (insert x s) keys regBlocks backupBlocks := by
  ext j
  · rfl
  · simp only [streamEntry, streamUpTo, hcorr j x.2]
    by_cases hj : j.val < nReg
    · rw [sum_ite_mem_insert db (fun a => iF.eval (keys a) j) (regBlocks j) hx]
      by_cases hev : iF.eval (keys x.1) j = x.2 <;> by_cases hP : x.1 ∈ regBlocks j <;>
        simp [hj, hev, hP, ← Bool.zero_eq_false]
    · simp [hj]
  · simp only [streamEntry, streamUpTo, hcorr j x.2]
    by_cases hj : j.val < nReg
    · simp [hj]
    · rw [sum_ite_mem_insert db (fun a => iF.eval (keys a) j) (backupBlocks j) hx,
        sum_ite_mem_insert db (fun a => iF.eval (keys a) j) (Finset.univ \ backupBlocks j) hx]
      by_cases hev : iF.eval (keys x.1) j = x.2 <;> by_cases hB : x.1 ∈ backupBlocks j <;>
        simp [hj, hev, hB, ← Bool.zero_eq_false]
  · rfl

/-- Offline single-pass entry streaming correctness
([Hoover, Patel, Persiano and Yeo, Figure 7, `HintInit`][HooverPatelPersianoYeo2025]): folding
`streamEntry` once over `(Finset.univ : Finset (Fin c × Fin w)).toList` starting from
`initPlinkoState` produces `streamPreprocess`. -/
theorem foldr_streamEntry_univ {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    (db : Fin c × Fin w → Bool) (keys : Fin c → Key)
    (regBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (backupBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (hcorr : ∀ α : Fin c, iF.IsCorrectKey (keys α)) :
    (Finset.univ : Finset (Fin c × Fin w)).toList.foldr
      (fun x st => streamEntry iF x (db x) st)
      (initPlinkoState keys regBlocks backupBlocks) =
      streamPreprocess iF db keys regBlocks backupBlocks := by
  rw [Cslib.ForMathlib.Finset.foldr_stream_univ (fun x st => streamEntry iF x (db x) st)
    (fun s => streamUpTo iF db s keys regBlocks backupBlocks)
    (by ext <;> simp [streamUpTo, initPlinkoState, ← Bool.zero_eq_false])
    (fun {x _} hx => streamEntry_streamUpTo db hx keys regBlocks backupBlocks (hcorr x.1))]
  ext <;> simp [streamUpTo, streamPreprocess, blockParity]

/-! ### State validity, online execution, and conditional multi-query correctness -/

/-- Finds the first unconsumed backup slot `j' : Fin (nReg + nBackup)` where `T j'` is `some _`
([Hoover, Patel, Persiano and Yeo, Figure 7, `Recon`,
`j' ← arg min_j (T[j] ≠ ⊥)`][HooverPatelPersianoYeo2025]). -/
@[expose] def findBackupSlot (T : Fin (nReg + nBackup) → Option (BackupHint c)) :
    Option (Fin (nReg + nBackup)) :=
  (List.finRange (nReg + nBackup)).find? (fun j => (T j).isSome)

/-- Retained per-query client state between `query`, `reconstruct`, and `refresh` in
`plinkoScheme`. -/
structure PlinkoQueryRecord (nReg nBackup : ℕ) where
  /-- `some a` when the queried index `x` was found in `st.cache`, `none` otherwise. -/
  cachedBit : Option Bool
  /-- Matched active hint slot `j` in `st.H` when `x` was not cached. -/
  matchedSlot : Option (Fin (nReg + nBackup))
  /-- Parity `p` of the matched active hint. -/
  matchedParity : Bool
  /-- Random order bit `b : Bool` indicating whether `P'` was complemented. -/
  coin : Bool

/-- Updates the client hint state after reconstructing bit `a` for query `x`
([Hoover, Patel, Persiano and Yeo, Figure 7, `Recon`][HooverPatelPersianoYeo2025]): on a cache hit,
the state is unchanged; on an uncached query matching slot `j`, slot `j` in `H` is consumed
(`none`), the first available backup slot `j'` in `T` is promoted to `H[j']`, `T[j']` is set to
`none`, and `cache x` records `(a, j')`. -/
@[expose] def refreshPlinkoState (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (rec : PlinkoQueryRecord nReg nBackup) (a : Bool) :
    PlinkoState c w nReg nBackup Key :=
  match rec.cachedBit with
  | some _ => st
  | none =>
    match rec.matchedSlot, findBackupSlot st.T with
    | some j, some j' =>
      match st.T j' with
      | some bk =>
        let P_prom := if x.1 ∈ bk.blocks then Finset.univ \ bk.blocks else bk.blocks
        let p_prom := (if x.1 ∈ bk.blocks then bk.parityOut else bk.parityIn) + a
        { keys := st.keys
          H := Function.update (Function.update st.H j none) j'
            (some (.promoted P_prom x p_prom))
          T := Function.update st.T j' none
          cache := Function.update st.cache x (some (a, j')) }
      | none => st
    | _, _ => st

namespace PlinkoState

/-- Parity and structural validity invariant for `st : PlinkoState c w nReg nBackup Key` against
database `db` and iPRF `iF`:

1. Every active regular hint `st.H j = some (.regular P p)` has
   `p = blockParity db P (fun a => iF.eval (st.keys a) j)`.
2. Every active promoted hint `st.H j = some (.promoted P x p)` has `x.1 ∉ P`,
   `p = db x + blockParity db P (fun a => iF.eval (st.keys a) j)`, and
   `st.cache x = some (db x, j)`.
3. Every unconsumed backup hint `st.T j = some bk` has
   `bk.parityIn = blockParity db bk.blocks (fun a => iF.eval (st.keys a) j)`,
   `bk.parityOut = blockParity db (Finset.univ \ bk.blocks) (fun a => iF.eval (st.keys a) j)`,
   `st.H j = none`, and no cache entry pointing to `j`.
4. Every cache entry `st.cache x = some (a, j)` stores `a = db x` and, if `st.H j = some h`,
   `h` is a promoted hint for `x`. -/
structure Valid (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (db : Fin c × Fin w → Bool) (st : PlinkoState c w nReg nBackup Key) : Prop where
  /-- Regular hint parity invariant. -/
  valid_regular : ∀ (j : Fin (nReg + nBackup)) (P : Finset (Fin c)) (p : Bool),
    st.H j = some (.regular P p) →
      p = blockParity db P (fun a => iF.eval (st.keys a) j)
  /-- Promoted backup hint parity and cache-link invariant. -/
  valid_promoted : ∀ (j : Fin (nReg + nBackup)) (P : Finset (Fin c)) (x : Fin c × Fin w)
    (p : Bool),
    st.H j = some (.promoted P x p) →
      x.1 ∉ P ∧ p = db x + blockParity db P (fun a => iF.eval (st.keys a) j) ∧
        st.cache x = some (db x, j)
  /-- Unconsumed backup hint parity and slot-disjointness invariant. -/
  valid_backup : ∀ (j : Fin (nReg + nBackup)) (bk : BackupHint c),
    st.T j = some bk →
      bk.parityIn = blockParity db bk.blocks (fun a => iF.eval (st.keys a) j) ∧
        bk.parityOut =
          blockParity db (Finset.univ \ bk.blocks) (fun a => iF.eval (st.keys a) j) ∧
        st.H j = none ∧ ∀ x : Fin c × Fin w, (st.cache x).map Prod.snd ≠ some j
  /-- Query cache bit and slot invariant. -/
  valid_cache : ∀ (x : Fin c × Fin w) (a : Bool) (j : Fin (nReg + nBackup)),
    st.cache x = some (a, j) →
      a = db x ∧ ∀ h : ActiveHint c w, st.H j = some h → ∃ P p, h = .promoted P x p

/-- Offline preprocessing produces a valid state
([Hoover, Patel, Persiano and Yeo, Figure 7, `HintInit`][HooverPatelPersianoYeo2025]). -/
theorem valid_streamPreprocess (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (db : Fin c × Fin w → Bool) (keys : Fin c → Key)
    (regBlocks : Fin (nReg + nBackup) → Finset (Fin c))
    (backupBlocks : Fin (nReg + nBackup) → Finset (Fin c)) :
    Valid iF db (streamPreprocess iF db keys regBlocks backupBlocks) where
  valid_regular j P p hH := by
    simp only [streamPreprocess] at hH
    split_ifs at hH
    cases hH; rfl
  valid_promoted j P x p hH := by
    simp only [streamPreprocess] at hH
    split_ifs at hH
    cases hH
  valid_backup j bk hT := by
    simp only [streamPreprocess] at hT ⊢
    split_ifs at hT with hj
    cases hT
    exact ⟨rfl, rfl, by simp [hj], fun _ => by simp⟩
  valid_cache _ _ _ hC := by simp [streamPreprocess] at hC

/-- If `getHintAt iF st x j = some ⟨j, P, p, o⟩` for a candidate slot
`j ∈ iF.inv (st.keys x.1) x.2` on a valid state `st` with `iF.IsCorrectKey (st.keys x.1)`, then
`st.H j ≠ none`, `x.1 ∈ P`, `o x.1 = x.2`, and `p = blockParity db P o`. -/
theorem Valid.getHintAt_spec {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key} {x : Fin c × Fin w}
    {j : Fin (nReg + nBackup)} {P : Finset (Fin c)} {p : Bool} {o : Fin c → Fin w}
    (hvalid : st.Valid iF db) (hcorr : iF.IsCorrectKey (st.keys x.1))
    (hj : j ∈ iF.inv (st.keys x.1) x.2)
    (hget : getHintAt iF st x j = some ⟨j, P, p, o⟩) :
    st.H j ≠ none ∧ x.1 ∈ P ∧ o x.1 = x.2 ∧ p = blockParity db P o := by
  simp only [getHintAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, MatchedHint.mk.injEq] at hget
  obtain ⟨h, hH, ⟨P_t, p_t, o_t⟩, hext, -, rfl, rfl, rfl⟩ := hget
  have hj_eval : iF.eval (st.keys x.1) j = x.2 := (hcorr j x.2).mp hj
  cases h with
  | regular P₀ p₀ =>
    simp only [extractActiveHint] at hext
    split_ifs at hext with hxP₀
    cases hext
    exact ⟨by simp [hH], hxP₀, hj_eval, hvalid.valid_regular j P_t p_t hH⟩
  | promoted P₀ y p₀ =>
    simp only [extractActiveHint] at hext
    split_ifs at hext with hcond
    cases hext
    obtain ⟨hyP₀, hp₀, -⟩ := hvalid.valid_promoted j P₀ y p_t hH
    have hpar : p_t = blockParity db (insert y.1 P₀)
        (Function.update (fun a => iF.eval (st.keys a) j) y.1 y.2) := by
      rw [blockParity_insert_of_notMem db hyP₀, Function.update_self, Prod.mk.eta,
        blockParity_update_of_notMem db hyP₀, hp₀]
    rcases hcond with ⟨hx1, hx2⟩ | ⟨hne, hxP₀⟩
    · exact ⟨by simp [hH], by simp [hx1], by simp [hx1, hx2], hpar⟩
    · exact ⟨by simp [hH], Finset.mem_insert_of_mem hxP₀,
        by simp [Function.update_of_ne hne, hj_eval], hpar⟩

/-- If `getHint iF st x = some ⟨j, P, p, o⟩` on a valid state `st` and
`iF.IsCorrectKey (st.keys x.1)` holds, then `st.H j ≠ none`, `x.1 ∈ P`, `o x.1 = x.2`, and
`p = blockParity db P o`. -/
theorem Valid.getHint_spec {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key} {x : Fin c × Fin w}
    {j : Fin (nReg + nBackup)} {P : Finset (Fin c)} {p : Bool} {o : Fin c → Fin w}
    (hvalid : st.Valid iF db) (hcorr : iF.IsCorrectKey (st.keys x.1))
    (hget : getHint iF st x = some ⟨j, P, p, o⟩) :
    st.H j ≠ none ∧ x.1 ∈ P ∧ o x.1 = x.2 ∧ p = blockParity db P o := by
  simp only [getHint, Option.bind_eq_bind, Option.bind_eq_some_iff] at hget
  obtain ⟨j₀, hfind, hgetAt⟩ := hget
  have hj₀ : j₀ = j := by
    simp only [getHintAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, MatchedHint.mk.injEq] at hgetAt
    obtain ⟨_, _, _, _, hEq, _, _, _⟩ := hgetAt
    exact hEq
  subst hj₀
  exact hvalid.getHintAt_spec hcorr
    ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_find?_eq_some hfind)) hgetAt

private theorem getHintAt_eq_some_of_slotMatchesBlock
    {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {st : PlinkoState c w nReg nBackup Key} {x : Fin c × Fin w} {j : Fin (nReg + nBackup)}
    (hm : slotMatchesBlock iF st x j = true) :
    ∃ P p o, getHintAt iF st x j = some ⟨j, P, p, o⟩ := by
  dsimp only [slotMatchesBlock] at hm
  cases hH : st.H j with
  | none => simp [hH] at hm
  | some h =>
    simp only [hH] at hm
    obtain ⟨⟨P, p, o⟩, hext⟩ := Option.isSome_iff_exists.mp hm
    exact ⟨P, p, o, by simp [getHintAt, hH, hext]⟩

/-- Precondition for answering query `x` from state `st`: either `x` is already in `st.cache`, or
`matchingHintSlots iF st x` is nonempty and `st.T` has an unconsumed backup hint. -/
@[expose] def CanAnswer (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) : Prop :=
  (st.cache x).isSome ∨ ((matchingHintSlots iF st x).Nonempty ∧ (findBackupSlot st.T).isSome)

/-- Next hint state produced after an honest query-answer-reconstruct-refresh step on database `db`
and index `x` when active slot `slot` is consumed (ignored on a cache hit). -/
@[expose] def nextStateAt (db : Fin c × Fin w → Bool)
    (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (slot : Option (Fin (nReg + nBackup))) :
    PlinkoState c w nReg nBackup Key :=
  refreshPlinkoState st x
    ⟨(st.cache x).map Prod.fst, if (st.cache x).isSome then none else slot, false, false⟩
    (db x)

@[simp]
theorem refreshPlinkoState_keys (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (rec : PlinkoQueryRecord nReg nBackup) (a : Bool) :
    (refreshPlinkoState st x rec a).keys = st.keys := by
  dsimp only [refreshPlinkoState]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

@[simp]
theorem nextStateAt_keys (db : Fin c × Fin w → Bool) (st : PlinkoState c w nReg nBackup Key)
    (x : Fin c × Fin w) (slot : Option (Fin (nReg + nBackup))) :
    (st.nextStateAt db x slot).keys = st.keys :=
  refreshPlinkoState_keys st x _ (db x)

/-- Sequential availability predicate over a query list `xs : List (Fin c × Fin w)`: on a cache
hit, availability continues from `st`; on an uncached query, a matching hint and backup slot exist
and availability continues from `st.nextStateAt db x (some j)` for every matching slot
`j ∈ matchingHintSlots iF st x`. -/
@[expose] def CanAnswerSeq (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (db : Fin c × Fin w → Bool) : PlinkoState c w nReg nBackup Key → List (Fin c × Fin w) → Prop
  | _, [] => True
  | st, x :: xs =>
    st.CanAnswer iF x ∧
      match st.cache x with
      | some _ => CanAnswerSeq iF db st xs
      | none => ∀ j ∈ matchingHintSlots iF st x,
          CanAnswerSeq iF db (st.nextStateAt db x (some j)) xs

/-- Preservation of `Valid` under `nextStateAt`
([Hoover, Patel, Persiano and Yeo, Section 5.2 and Figure 7, `Recon`][HooverPatelPersianoYeo2025]):
for any `x` and `slot`, if `st.Valid iF db` holds then `st.nextStateAt db x slot` satisfies
`Valid iF db`. -/
theorem valid_nextStateAt {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key} {x : Fin c × Fin w}
    {slot : Option (Fin (nReg + nBackup))} (hvalid : st.Valid iF db) :
    (st.nextStateAt db x slot).Valid iF db := by
  dsimp only [nextStateAt, refreshPlinkoState]
  cases hcache : st.cache x with | some _ => simpa [hcache] using hvalid | none =>
  cases slot with | none => simpa [hcache] using hvalid | some j =>
  cases hbak : findBackupSlot st.T with | none => simpa [hcache, hbak] using hvalid | some j' =>
  cases hbk : st.T j' with | none => simpa [hcache, hbak, hbk] using hvalid | some bk =>
  obtain ⟨hbk_in, hbk_out, -, hcache_j'⟩ := hvalid.valid_backup j' bk hbk
  simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hbk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k P_k p_k hHk
    have hne1 : k ≠ j' := fun h => by simp [h] at hHk
    have hne2 : k ≠ j := fun h => by simp [h, h ▸ hne1] at hHk
    exact hvalid.valid_regular k P_k p_k (by update_simp using hHk)
  · intro k P_k y p_k hHk
    by_cases hkj' : k = j'
    · subst hkj'
      simp only [Function.update_self] at hHk
      cases hHk
      exact ⟨by split_ifs <;> simp [*],
        by split_ifs <;> simp [*, add_comm], by simp⟩
    · have hkj : k ≠ j := fun h => by simp [h, h ▸ hkj'] at hHk
      obtain ⟨hyP, hp_k, hcy⟩ := hvalid.valid_promoted k P_k y p_k (by update_simp using hHk)
      have hyx : y ≠ x := fun h => by simp [h, hcache] at hcy
      exact ⟨hyP, hp_k, by simp [Function.update_of_ne hyx, hcy]⟩
  · intro k bk_k hTk
    have hkj' : k ≠ j' := fun h => by simp [h] at hTk
    obtain ⟨hin, hout, hHk_none, hck⟩ := hvalid.valid_backup k bk_k (by update_simp using hTk)
    refine ⟨hin, hout, ?_, fun y => ?_⟩
    · rcases eq_or_ne k j with rfl | hkj
      · update_simp
      · update_simp using hHk_none
    · by_cases hyx : y = x <;> simp [hyx, Ne.symm hkj', hck y]
  · intro y a_y k hcy
    by_cases hyx : y = x
    · subst hyx
      simp only [Function.update_self] at hcy
      cases hcy
      exact ⟨rfl, fun h hh => by
        simp only [Function.update_self] at hh
        cases hh
        exact ⟨_, _, rfl⟩⟩
    · obtain ⟨rfl, hprom⟩ := hvalid.valid_cache y a_y k (by update_simp using hcy)
      have hkj' : k ≠ j' := fun heq => by
        subst heq
        have hcy' : st.cache y = some (db y, k) := by update_simp using hcy
        simpa [hcy'] using hcache_j' y
      refine ⟨rfl, fun h hh => ?_⟩
      have hkj : k ≠ j := fun h => by simp [h, h ▸ hkj'] at hh
      exact hprom h (by update_simp using hh)

end PlinkoState

/-! ### Block-set subtypes, simulator, and `plinkoScheme` -/

private theorem finset_card_nonempty {c k : ℕ} (hk : k ≤ c) :
    Nonempty { S : Finset (Fin c) // S.card = k } := by
  have hle : k ≤ (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hk
  obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.mpr hle
  exact ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩⟩

/-- The subtype of `(c / 2)`-element block subsets of `Fin c`. -/
@[expose] def HalfBlocks (c : ℕ) : Type :=
  { S : Finset (Fin c) // S.card = c / 2 }

instance (c : ℕ) : Fintype (HalfBlocks c) :=
  Subtype.fintype _

instance (c : ℕ) : DecidableEq (HalfBlocks c) :=
  inferInstanceAs (DecidableEq { S : Finset (Fin c) // S.card = c / 2 })

instance (c : ℕ) : Nonempty (HalfBlocks c) :=
  finset_card_nonempty (Nat.div_le_self c 2)

/-- The subtype of `(min (c / 2 + 1) c)`-element regular block subsets of `Fin c`. -/
@[expose] def RegBlocks (c : ℕ) : Type :=
  { P : Finset (Fin c) // P.card = min (c / 2 + 1) c }

instance (c : ℕ) : Fintype (RegBlocks c) :=
  Subtype.fintype _

instance (c : ℕ) : DecidableEq (RegBlocks c) :=
  inferInstanceAs (DecidableEq { P : Finset (Fin c) // P.card = min (c / 2 + 1) c })

instance (c : ℕ) : Nonempty (RegBlocks c) :=
  finset_card_nonempty (Nat.min_le_right _ _)

/-- The subtype of `(c / 2 + 1)`-element block subsets of `Fin c` that contain block `α`. -/
@[expose] def RegBlocksContaining (c : ℕ) (α : Fin c) : Type :=
  { P : Finset (Fin c) // P.card = c / 2 + 1 ∧ α ∈ P }

instance (c : ℕ) (α : Fin c) : Fintype (RegBlocksContaining c α) :=
  Subtype.fintype _

instance (c : ℕ) (α : Fin c) : DecidableEq (RegBlocksContaining c α) :=
  inferInstanceAs (DecidableEq { P : Finset (Fin c) // P.card = c / 2 + 1 ∧ α ∈ P })

/-- The subtype of offset vectors `o : Fin c → Fin w` satisfying `o x.1 = x.2`. -/
@[expose] def OffsetsContaining (c w : ℕ) (x : Fin c × Fin w) : Type :=
  { o : Fin c → Fin w // o x.1 = x.2 }

instance (c w : ℕ) (x : Fin c × Fin w) : Fintype (OffsetsContaining c w x) :=
  Subtype.fintype _

instance (c w : ℕ) (x : Fin c × Fin w) : DecidableEq (OffsetsContaining c w x) :=
  inferInstanceAs (DecidableEq { o : Fin c → Fin w // o x.1 = x.2 })

instance (c w : ℕ) (x : Fin c × Fin w) : Nonempty (OffsetsContaining c w x) :=
  ⟨⟨fun _ => x.2, rfl⟩⟩

/-- Index-independent query simulator for Plinko
([Hoover, Patel, Persiano and Yeo, Section 5.2, p. 22][HooverPatelPersianoYeo2025]):
samples a uniform `(c / 2)`-subset of blocks `S : HalfBlocks c` and an independent uniform offset
vector `o : Fin c → Fin w`. -/
@[expose] noncomputable def plinkoSim (c w : ℕ) [NeZero w] : ProbComp (PlinkoQuery c w) := do
  let S ← ProbComp.uniform (HalfBlocks c)
  let o ← ProbComp.uniform (Fin c → Fin w)
  pure ⟨S.val, o⟩

/-- `Preprocessing.Scheme` packaging of Plinko
([Hoover, Patel, Persiano and Yeo, Figure 7][HooverPatelPersianoYeo2025]). `HintInit` samples one
key per block from `iF.gen` (`OracleComp.replicateFin c iF.gen`), a uniform `(c / 2 + 1)`-block
regular set and a uniform `(c / 2)`-block backup set per slot, and computes the parities with
`streamPreprocess`. On uncached queries, `query` selects a matching active hint uniformly via
`sampleHint` (matching Figure 7 `GetHint` random-order scanning); on a cached query, `query` sends
a dummy `plinkoSim` message and leaves the hint state unchanged (#5736). -/
@[expose] noncomputable def plinkoScheme (c w nReg nBackup : ℕ) [NeZero w]
    (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)) :
    Scheme (Fin c × Fin w) (PlinkoState c w nReg nBackup Key)
      (PlinkoQueryRecord nReg nBackup) (PlinkoQuery c w) (Bool × Bool) where
  preprocess db := do
    let keys ← OracleComp.replicateFin c iF.gen
    let regB ← ProbComp.uniform (Fin (nReg + nBackup) → RegBlocks c)
    let bakB ← ProbComp.uniform (Fin (nReg + nBackup) → HalfBlocks c)
    pure (streamPreprocess iF db keys (fun j => (regB j).val) (fun j => (bakB j).val))
  query st x := do
    let b ← ProbComp.uniform Bool
    let r ← ProbComp.uniform (Fin w)
    let qDummy ← plinkoSim c w
    match st.cache x with
    | some (cachedBit, _) =>
      pure (⟨some cachedBit, none, false, b⟩, qDummy)
    | none =>
      let mh ← sampleHint iF st x
      match mh with
      | some ⟨j, P, p, o⟩ =>
        pure (⟨none, some j, p, b⟩, buildQuery x P o b r)
      | none =>
        pure (⟨none, none, false, b⟩, qDummy)
  answer db q := plinkoAnswer db q
  reconstruct rec ans :=
    match rec.cachedBit with
    | some a => a
    | none => plinkoReconstruct rec.matchedParity rec.coin ans
  refresh st x rec a := pure (refreshPlinkoState st x rec a)

namespace PlinkoState

variable [NeZero w]

/-- Every state in the support of `(plinkoScheme c w nReg nBackup iF).preprocess db` is `Valid` for
`db`, and when `iF.IsCorrectOnGen` holds every block key is inversion-correct. -/
theorem valid_of_mem_support_preprocess
    {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)} {db : Fin c × Fin w → Bool}
    {st : PlinkoState c w nReg nBackup Key}
    (hmem : st ∈ (ProbComp.eval ((plinkoScheme c w nReg nBackup iF).preprocess db)).support) :
    st.Valid iF db ∧ (iF.IsCorrectOnGen → ∀ α : Fin c, iF.IsCorrectKey (st.keys α)) := by
  supp_cases hmem [plinkoScheme] with ⟨keys, hkeys, regB, bakB, rfl⟩
  exact ⟨valid_streamPreprocess iF db keys _ _,
    fun hgen α => hgen (keys α) ((ProbComp.mem_support_replicateFin_iff c iF.gen keys).mp hkeys α)⟩

/-- Single-step support characterization of `plinkoScheme`: when `st.Valid iF db`,
`st.CanAnswer iF x`, and `iF.IsCorrectKey (st.keys x.1)` hold, every outcome `(st', β)` in the
support of `(plinkoScheme c w nReg nBackup iF).step db st x` reconstructs `β = db x`, leaves `st`
unchanged on a cache hit, and transitions to `st.nextStateAt db x (some j)` for some matching slot
`j ∈ matchingHintSlots iF st x` on an uncached query. -/
theorem step_plinkoScheme_mem_support {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key} {x : Fin c × Fin w}
    {st' : PlinkoState c w nReg nBackup Key} {β : Bool}
    (hvalid : st.Valid iF db) (hcorr : iF.IsCorrectKey (st.keys x.1))
    (hcan : st.CanAnswer iF x)
    (hmem : (st', β) ∈ (ProbComp.eval ((plinkoScheme c w nReg nBackup iF).step db st x)).support) :
    β = db x ∧
      match st.cache x with
      | some _ => st' = st
      | none => ∃ j ∈ matchingHintSlots iF st x, st' = st.nextStateAt db x (some j) := by
  simp only [Scheme.step, plinkoScheme] at hmem
  cases hcache : st.cache x with
  | some cj =>
    obtain ⟨hadb, -⟩ := hvalid.valid_cache x cj.1 cj.2 hcache
    simp only [hcache, hadb, refreshPlinkoState, rhl_inline, PMF.bind_const, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.2, hmem.1⟩
  | none =>
    rcases hcan with hc | ⟨hne, _⟩
    · simp only [hcache, Option.isSome_none, Bool.false_eq_true] at hc
    · simp only [hcache, sampleHint, hne, ↓reduceDIte, rhl_inline, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨b, -, r, -, qDummy, -, j, -, rq, hrq, hEq⟩ := hmem
      obtain ⟨hj_inv, hj_match⟩ := Finset.mem_filter.mp j.property
      obtain ⟨P, p, o, hget⟩ := getHintAt_eq_some_of_slotMatchesBlock hj_match
      obtain ⟨-, hxP, hox, hp⟩ := hvalid.getHintAt_spec hcorr hj_inv hget
      simp only [hget, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hrq
      rcases hrq with rfl
      simp only [hp, plinkoReconstruct_plinkoAnswer_eq db x P o b r hxP hox,
        Prod.mk.injEq] at hEq
      refine ⟨hEq.2, j.val, j.property, ?_⟩
      simpa [nextStateAt, refreshPlinkoState, hcache] using hEq.1

/-- Conditional multi-query correctness of `plinkoScheme` under `CanAnswerSeq` (deterministic
availability core of [Hoover, Patel, Persiano and Yeo, Section 5.2 and
Figure 7][HooverPatelPersianoYeo2025]; the `CanAnswerSeq` failure-probability bound is open in
#5736): if `st.Valid iF db`, `∀ α, iF.IsCorrectKey (st.keys α)`, and `st.CanAnswerSeq iF db xs`
hold, then `(plinkoScheme c w nReg nBackup iF).IsCorrectFrom db st xs` holds, and every hint state
reached after `xs` satisfies `Valid iF db`. -/
theorem isCorrectFrom_plinkoScheme_of_canAnswerSeq
    {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key}
    {xs : List (Fin c × Fin w)} (hvalid : st.Valid iF db)
    (hcorr : ∀ α : Fin c, iF.IsCorrectKey (st.keys α))
    (hcan : st.CanAnswerSeq iF db xs) :
    (plinkoScheme c w nReg nBackup iF).IsCorrectFrom db st xs ∧
      ∀ st' βs,
        (st', βs) ∈ (ProbComp.eval
          ((plinkoScheme c w nReg nBackup iF).runQueriesFrom db st xs)).support →
        st'.Valid iF db := by
  have hres := Scheme.isCorrectFrom_and_invariant
    (Inv := fun s => s.Valid iF db ∧ ∀ α : Fin c, iF.IsCorrectKey (s.keys α))
    (Can := CanAnswerSeq iF db)
    (fun s x ys ⟨hv, hc⟩ ⟨hx, hys⟩ s' β hmem => by
      obtain ⟨rfl, hst'⟩ := step_plinkoScheme_mem_support hv (hc x.1) hx hmem
      cases hcache : s.cache x with
      | some cj =>
        simp only [hcache] at hst' hys
        subst hst'
        exact ⟨rfl, ⟨hv, hc⟩, hys⟩
      | none =>
        simp only [hcache] at hst' hys
        obtain ⟨j, hj, rfl⟩ := hst'
        exact ⟨rfl, ⟨valid_nextStateAt hv, by simpa using hc⟩, hys j hj⟩)
    ⟨hvalid, hcorr⟩ hcan
  exact ⟨hres.1, fun st' βs hmem => (hres.2 st' βs hmem).1⟩

end PlinkoState

/-! ### Bijective query decompositions and idealized stand-in privacy -/

private theorem card_sdiff_univ_of_even {c : ℕ} (hc : Even c) {s : Finset (Fin c)}
    (hs : s.card = c / 2) : (Finset.univ \ s).card = c / 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs]
  obtain ⟨k, rfl⟩ := hc
  omega

/-- Bijection between `(c / 2 + 1)`-subsets of `Fin c` containing `α` paired with the order bit
`b : Bool` and `(c / 2)`-subsets of `Fin c` (`HalfBlocks c`), when `Even c`. -/
@[expose] def queryBlocksEquiv {c : ℕ} (hc : Even c) (α : Fin c) :
    RegBlocksContaining c α × Bool ≃ HalfBlocks c where
  toFun := fun ⟨⟨P, hcard, hα⟩, b⟩ =>
    let P' := P.erase α
    have hP' : P'.card = c / 2 := by
      rw [Finset.card_erase_of_mem hα, hcard, Nat.add_sub_cancel]
    ⟨if b then Finset.univ \ P' else P',
      by cases b
         · exact hP'
         · exact card_sdiff_univ_of_even hc hP'⟩
  invFun S :=
    if hα : α ∈ S.val then
      (⟨insert α (Finset.univ \ S.val),
        by
          have hnot : α ∉ Finset.univ \ S.val := by simp [hα]
          rw [Finset.card_insert_of_notMem hnot, card_sdiff_univ_of_even hc S.property],
        Finset.mem_insert_self α _⟩,
       true)
    else
      (⟨insert α S.val,
        by rw [Finset.card_insert_of_notMem hα, S.property],
        Finset.mem_insert_self α _⟩,
       false)
  left_inv := by
    rintro ⟨⟨P, hcard, hαP⟩, b⟩
    cases b
    · simp [Finset.notMem_erase α P, Finset.insert_erase hαP]
    · simp [Finset.insert_erase hαP]
  right_inv := by
    rintro ⟨S, hcard⟩
    apply Subtype.ext
    by_cases hα : α ∈ S
    · simp [hα, Finset.erase_insert (show α ∉ Finset.univ \ S by simp [hα])]
    · simp [hα, Finset.erase_insert hα]

/-- When `Even c`, `RegBlocksContaining c α` is nonempty for every `α : Fin c`. -/
instance {c : ℕ} [Fact (Even c)] (α : Fin c) : Nonempty (RegBlocksContaining c α) :=
  ⟨((queryBlocksEquiv Fact.out α).symm (Classical.arbitrary (HalfBlocks c))).1⟩

/-- Bijection between offset vectors `o : Fin c → Fin w` with `o x.1 = x.2` paired with a
replacement offset `r : Fin w` and arbitrary offset vectors `Fin c → Fin w`. -/
@[expose] def queryOffsetsEquiv (x : Fin c × Fin w) :
    OffsetsContaining c w x × Fin w ≃ (Fin c → Fin w) where
  toFun := fun ⟨⟨o, _⟩, r⟩ => Function.update o x.1 r
  invFun q := (⟨Function.update q x.1 x.2, Function.update_self _ _ _⟩, q x.1)
  left_inv := by
    rintro ⟨⟨o, ho⟩, r⟩
    refine Prod.ext (Subtype.ext ?_) (by simp)
    simp only [Function.update_idem, ← ho, Function.update_eq_self]
  right_inv q := funext fun a => by simp

private theorem uniformOfFintype_bind_buildQuery {c w : ℕ} [Fact (Even c)] [NeZero w]
    {ε : Type*} (x : Fin c × Fin w) (k : PlinkoQuery c w → PMF ε) :
    ((PMF.uniformOfFintype (RegBlocksContaining c x.1)).bind fun P =>
      (PMF.uniformOfFintype (OffsetsContaining c w x)).bind fun o =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin w)).bind fun r =>
            k (buildQuery x P.val o.val b r)) =
      (ProbComp.eval (plinkoSim c w)).bind k := by
  simp only [plinkoSim, ProbComp.eval_uniform, rhl_inline]
  rhl_swap left b before o
  relabel_uniform (queryBlocksEquiv Fact.out x.1) with S
  relabel_uniform (queryOffsetsEquiv x)

/-- Single-query distribution step for `buildQuery` under an assumed conditioned-uniform hint law
(after [Hoover, Patel, Persiano and Yeo, Section 5.2, p. 22][HooverPatelPersianoYeo2025]; not
privacy of `plinkoScheme`, #5736): when `Even c`, if `(P, o)` is drawn uniformly from
`RegBlocksContaining c x.1 × OffsetsContaining c w x` and `b` and `r` are a uniform coin and
uniform replacement offset, then `buildQuery x P.1 o.1 b r` has law `plinkoSim c w` for every `x`.
The law of the hints consumed by `plinkoScheme` is not analysed here (#5736). -/
theorem eval_buildQuery_conditioned_eq_plinkoSim {c w : ℕ} [Fact (Even c)] [NeZero w]
    (x : Fin c × Fin w) :
    ProbComp.eval (do
      let P ← ProbComp.uniform (RegBlocksContaining c x.1)
      let o ← ProbComp.uniform (OffsetsContaining c w x)
      let b ← ProbComp.uniform Bool
      let r ← ProbComp.uniform (Fin w)
      pure (buildQuery x P.val o.val b r)) =
      ProbComp.eval (plinkoSim c w) := by
  simpa only [ProbComp.eval_uniform, rhl_inline] using uniformOfFintype_bind_buildQuery x PMF.pure

/-- Idealized stand-in for Plinko (not an implementation of
[Hoover, Patel, Persiano and Yeo, Section 5.2][HooverPatelPersianoYeo2025]; full-client privacy is
open in #5736): it has no iPRF, no keys and no hint table, keeps `db` in its state, and at each
online query for `x = (α, β)` draws a fresh conditioned regular hint
`(P, o) ← RegBlocksContaining c x.1 × OffsetsContaining c w x`, computes
`p = blockParity db P.1 o.1` online from `db`, sends `buildQuery x P.1 o.1 b r`, and reconstructs
`db x = plinkoReconstruct p b ans`. Because it resamples a fresh conditioned hint on every query,
its privacy skips the hint-table refresh invariant and iPRF reduction of `plinkoScheme` (#5736). -/
@[expose] noncomputable def plinkoHybridScheme (c w : ℕ) [Fact (Even c)] [NeZero w] :
    Scheme (Fin c × Fin w) (Fin c × Fin w → Bool) (Bool × Bool) (PlinkoQuery c w)
      (Bool × Bool) where
  preprocess db := pure db
  query db x := do
    let P ← ProbComp.uniform (RegBlocksContaining c x.1)
    let o ← ProbComp.uniform (OffsetsContaining c w x)
    let b ← ProbComp.uniform Bool
    let r ← ProbComp.uniform (Fin w)
    pure ((blockParity db P.val o.val, b), buildQuery x P.val o.val b r)
  answer db q := plinkoAnswer db q
  reconstruct rec ans := plinkoReconstruct rec.1 rec.2 ans
  refresh db _ _ _ := pure db

section HybridProperties

variable [Fact (Even c)] [NeZero w]

/-- Perfect privacy for the idealized stand-in `plinkoHybridScheme`, not for `plinkoScheme` and not
the computational privacy claim of
[Hoover, Patel, Persiano and Yeo, Section 5.2, p. 23][HooverPatelPersianoYeo2025] (#5736): because
`plinkoHybridScheme` keeps `db` in its state and draws a fresh conditioned hint for each query
without an iPRF or hint table, when `Even c` it is perfectly private with simulator `plinkoSim c w`
against every adaptive server. -/
theorem isPerfectlyPrivateWith_plinkoHybridScheme :
    (plinkoHybridScheme c w).IsPerfectlyPrivateWith (plinkoSim c w) :=
  Scheme.isPerfectlyPrivateWith_of_eval_query_snd fun _ x => by
    simpa only [plinkoHybridScheme, rhl_inline] using eval_buildQuery_conditioned_eq_plinkoSim x

/-- Existential perfect privacy for the idealized stand-in `plinkoHybridScheme` (which has no iPRF,
keys or hint table; not privacy of `plinkoScheme`, #5736). -/
theorem isPerfectlyPrivate_plinkoHybridScheme :
    (plinkoHybridScheme c w).IsPerfectlyPrivate :=
  isPerfectlyPrivateWith_plinkoHybridScheme.isPerfectlyPrivate

/-- Zero adaptive-server distinguishing advantage for the idealized stand-in `plinkoHybridScheme`
(which has no iPRF, keys or hint table; not privacy of `plinkoScheme`, #5736). -/
theorem privacyAdvantage_plinkoHybridScheme_eq_zero {St : Type}
    (adv : AdaptiveServer (Fin c × Fin w) (PlinkoQuery c w) (Bool × Bool) St)
    (finalize : St → Bool) (db : Fin c × Fin w → Bool) (k : ℕ) (st₀ : St) :
    (plinkoHybridScheme c w).privacyAdvantage (plinkoSim c w) adv finalize db k st₀ = 0 :=
  isPerfectlyPrivateWith_plinkoHybridScheme.privacyAdvantage_eq_zero adv finalize db k st₀

/-- Non-adaptive query-transcript uniformity for the idealized stand-in `plinkoHybridScheme` (not
for `plinkoScheme`, #5736): for every database `db` and query list `xs`, the query transcript of
`plinkoHybridScheme c w` has the same distribution as `xs.length` independent draws from
`plinkoSim c w`. -/
theorem eval_queryTranscript_plinkoHybridScheme (db : Fin c × Fin w → Bool)
    (xs : List (Fin c × Fin w)) :
    ProbComp.eval ((plinkoHybridScheme c w).queryTranscript db xs) =
      ProbComp.eval (simTranscript (plinkoSim c w) xs.length) :=
  isPerfectlyPrivateWith_plinkoHybridScheme.eval_queryTranscript_eq db xs

end HybridProperties

/-! ### Exact multi-query transcript privacy of `plinkoScheme` under `idealInvertiblePRF` -/

section IdealPrivacy

/-- Promotes a backup hint `(B, o) : HalfBlocks c × (Fin c → Fin w)` on target index `x` into a
regular hint containing `x` ([Hoover, Patel, Persiano and Yeo, Figure 7,
`Recon`][HooverPatelPersianoYeo2025]). -/
@[expose] def promoteBackupHint {c w : ℕ} (hc : Even c) (x : Fin c × Fin w)
    (bk : HalfBlocks c × (Fin c → Fin w)) : RegBlocks c × (Fin c → Fin w) :=
  let P := ((queryBlocksEquiv hc x.1).symm bk.1).1
  (⟨P.val, P.property.1.trans (min_eq_left
    (Nat.succ_le_of_lt (Nat.div_lt_self (Fin.pos x.1) Nat.one_lt_two))).symm⟩,
    ((queryOffsetsEquiv x).symm bk.2).1.val)

private theorem promoteBk_val {c w : ℕ} (hc : Even c) (x : Fin c × Fin w)
    (bk : HalfBlocks c × (Fin c → Fin w)) :
    ((promoteBackupHint hc x bk).1.val, (promoteBackupHint hc x bk).2) =
      (insert x.1 (if x.1 ∈ bk.1.val then Finset.univ \ bk.1.val else bk.1.val),
        Function.update bk.2 x.1 x.2) := by
  by_cases h : x.1 ∈ bk.1.val <;> simp [promoteBackupHint, queryBlocksEquiv, queryOffsetsEquiv, h]

/-- **Backup promotion uniformity** ([Hoover, Patel, Persiano and Yeo, Section 5.2,
p. 22][HooverPatelPersianoYeo2025]): promoting a uniformly random backup hint `(B, o)` on `x`
produces the exact same law as drawing a uniform regular hint conditioned on containing `x`. -/
theorem eval_promoteBackupHint_eq_conditioned {c w : ℕ} [Fact (Even c)] [NeZero w]
    (x : Fin c × Fin w) :
    (PMF.uniformOfFintype (HalfBlocks c × (Fin c → Fin w))).map (promoteBackupHint Fact.out x) =
      (PMF.uniformOfFintype (RegBlocksContaining c x.1 × OffsetsContaining c w x)).map
        fun m => (⟨m.1.val, m.1.property.1.trans (min_eq_left
          (Nat.succ_le_of_lt (Nat.div_lt_self (Fin.pos x.1) Nat.one_lt_two))).symm⟩, m.2.val) := by
  have h1 : (PMF.uniformOfFintype (HalfBlocks c)).map
      (fun S => ((queryBlocksEquiv Fact.out x.1).symm S).1) =
      PMF.uniformOfFintype (RegBlocksContaining c x.1) := by
    rw [show (fun S => ((queryBlocksEquiv Fact.out x.1).symm S).1) =
        Prod.fst ∘ (queryBlocksEquiv Fact.out x.1).symm from rfl,
      ← PMF.map_comp, PMF.uniformOfFintype_map_equiv,
      Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]
  have h2 : (PMF.uniformOfFintype (Fin c → Fin w)).map
      (fun o => ((queryOffsetsEquiv x).symm o).1) =
      PMF.uniformOfFintype (OffsetsContaining c w x) := by
    rw [show (fun o => ((queryOffsetsEquiv x).symm o).1) =
        Prod.fst ∘ (queryOffsetsEquiv x).symm from rfl,
      ← PMF.map_comp, PMF.uniformOfFintype_map_equiv,
      Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_bind,
    ← h1, PMF.bind_map]
  congr 1 with S : 1
  simp only [promoteBackupHint, pmf_norm]
  rw [← h2, PMF.map_comp]
  rfl

/-- Active indices in a regular hint table matching target index `x`. -/
@[expose] def tableMatch {c w nReg : ℕ} (active : Fin nReg → RegBlocks c × (Fin c → Fin w))
    (x : Fin c × Fin w) : Finset (Fin nReg) :=
  Finset.univ.filter fun i => x.1 ∈ (active i).1.val ∧ (active i).2 x.1 = x.2

/-- Single uniform-slot query-and-replace step on an `nReg`-hint table
`active : Fin nReg → RegBlocks c × (Fin c → Fin w)`: if at least one active hint matches `x`, picks
a matching index `i` uniformly at random, constructs `buildQuery x (active i).1 (active i).2 b r`,
and replaces slot `i` with a freshly promoted uniform backup hint; otherwise emits `plinkoSim c w`
and leaves `active` unchanged. -/
@[expose] noncomputable def plinkoTableStep {c w nReg : ℕ} [Fact (Even c)] [NeZero w]
    (active : Fin nReg → RegBlocks c × (Fin c → Fin w)) (x : Fin c × Fin w) :
    PMF ((Fin nReg → RegBlocks c × (Fin c → Fin w)) × PlinkoQuery c w) :=
  if h : (tableMatch active x).Nonempty then
    haveI : Nonempty (tableMatch active x) := h.to_subtype
    (PMF.uniformOfFintype (tableMatch active x)).bind fun i =>
      (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.uniformOfFintype (Fin w)).bind fun r =>
          (PMF.uniformOfFintype (HalfBlocks c × (Fin c → Fin w))).map fun bk =>
            (Function.update active i.val (promoteBackupHint Fact.out x bk),
              buildQuery x (active i.val).1.val (active i.val).2 b r)
  else
    (ProbComp.eval (plinkoSim c w)).map (active, ·)

/-- **Single-step uniform-table stationarity** ([Hoover, Patel, Persiano and Yeo, Section 5.2,
p. 22][HooverPatelPersianoYeo2025]): starting from `nReg` i.i.d. uniform active hints, one
`plinkoTableStep` on `x` preserves the uniform table distribution and emits an independent
`plinkoSim c w` query. -/
theorem eval_bind_plinkoTableStep_eq {c w nReg : ℕ} [Fact (Even c)] [NeZero w]
    (x : Fin c × Fin w) :
    (PMF.uniformOfFintype (Fin nReg → RegBlocks c × (Fin c → Fin w))).bind
        (fun active => plinkoTableStep active x) =
      (PMF.uniformOfFintype (Fin nReg → RegBlocks c × (Fin c → Fin w))).bind fun active' =>
        (ProbComp.eval (plinkoSim c w)).map (active', ·) := by
  let P : RegBlocks c × (Fin c → Fin w) → Prop := fun h => x.1 ∈ h.1.val ∧ h.2 x.1 = x.2
  have hle : c / 2 + 1 ≤ c := Nat.succ_le_of_lt (Nat.div_lt_self (Fin.pos x.1) Nat.one_lt_two)
  let eMatch : {h : RegBlocks c × (Fin c → Fin w) // P h} ≃
      RegBlocksContaining c x.1 × OffsetsContaining c w x :=
    { toFun := fun ⟨⟨⟨S, hS⟩, o⟩, hP⟩ => (⟨S, by rw [hS, min_eq_left hle], hP.1⟩, ⟨o, hP.2⟩)
      invFun := fun m => ⟨(⟨m.1.val, m.1.property.1.trans (min_eq_left hle).symm⟩, m.2.val),
        ⟨m.1.property.2, m.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Nonempty {h : RegBlocks c × (Fin c → Fin w) // P h} :=
    ⟨eMatch.symm (Classical.arbitrary _)⟩
  let qLaw : {h : RegBlocks c × (Fin c → Fin w) // P h} → PMF (PlinkoQuery c w) := fun h =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (PMF.uniformOfFintype (Fin w)).map fun r => buildQuery x h.val.1.val h.val.2 b r
  have hsim : (PMF.uniformOfFintype {h : RegBlocks c × (Fin c → Fin w) // P h}).bind qLaw =
      ProbComp.eval (plinkoSim c w) := by
    rw [← eval_buildQuery_conditioned_eq_plinkoSim x]
    simp only [ProbComp.eval_uniform, pmf_norm, qLaw, PMF.map]
    relabel_uniform eMatch with m
  have hpr : (PMF.uniformOfFintype (HalfBlocks c × (Fin c → Fin w))).map
      (promoteBackupHint Fact.out x) =
      (PMF.uniformOfFintype {h : RegBlocks c × (Fin c → Fin w) // P h}).map Subtype.val := by
    rw [eval_promoteBackupHint_eq_conditioned]
    relabel_uniform ← eMatch with m
  have hstep_eq : ∀ active : Fin nReg → RegBlocks c × (Fin c → Fin w),
      plinkoTableStep active x =
        if h : (tableMatch active x).Nonempty then
          have : Nonempty (tableMatch active x) := h.to_subtype
          (PMF.uniformOfFintype (tableMatch active x)).bind fun i =>
            (PMF.uniformOfFintype {h : RegBlocks c × (Fin c → Fin w) // P h}).bind fun m =>
              (qLaw ⟨active i.val, (Finset.mem_filter.mp i.property).2⟩).map
                (Function.update active i.val m.val, ·)
        else (ProbComp.eval (plinkoSim c w)).map (active, ·) := fun active => by
    dsimp only [plinkoTableStep]
    split_ifs with hne
    · congr 1 with i : 1
      have h1 (b : Bool) (r : Fin w) :
          (PMF.uniformOfFintype (HalfBlocks c × (Fin c → Fin w))).map
            (fun bk => (Function.update active i.val (promoteBackupHint Fact.out x bk),
              buildQuery x (active i.val).1.val (active i.val).2 b r)) =
          (PMF.uniformOfFintype {h : RegBlocks c × (Fin c → Fin w) // P h}).map
            (fun m => (Function.update active i.val m.val,
              buildQuery x (active i.val).1.val (active i.val).2 b r)) := by
        rw [show (fun bk => (Function.update active i.val (promoteBackupHint Fact.out x bk),
            buildQuery x (active i.val).1.val (active i.val).2 b r)) =
            (fun h => (Function.update active i.val h,
              buildQuery x (active i.val).1.val (active i.val).2 b r)) ∘
              promoteBackupHint Fact.out x from rfl,
          ← PMF.map_comp, hpr, PMF.map_comp]
        rfl
      simp_rw [h1]
      simp only [qLaw, pmf_norm]
      pmf_swap
    · rfl
  simp_rw [hstep_eq]
  exact Cslib.Probability.PMF.uniform_bind_replaceAt_eq P qLaw (ProbComp.eval (plinkoSim c w)) hsim

private noncomputable def plinkoTableTranscript {c w nReg : ℕ} [Fact (Even c)] [NeZero w] :
    (Fin nReg → RegBlocks c × (Fin c → Fin w)) → List (Fin c × Fin w) →
      PMF (List (PlinkoQuery c w))
  | _, [] => PMF.pure []
  | active, x :: xs =>
    (plinkoTableStep active x).bind fun p => (plinkoTableTranscript p.1 xs).map (p.2 :: ·)

private theorem eval_bind_plinkoTableTranscript_eq {c w nReg : ℕ} [Fact (Even c)] [NeZero w]
    (xs : List (Fin c × Fin w)) :
    (PMF.uniformOfFintype (Fin nReg → RegBlocks c × (Fin c → Fin w))).bind
        (fun active => plinkoTableTranscript active xs) =
      ProbComp.eval (simTranscript (plinkoSim c w) xs.length) := by
  induction xs with
  | nil => simp [plinkoTableTranscript, simTranscript]
  | cons x xs ih =>
    simp only [plinkoTableTranscript, ← PMF.bind_bind, eval_bind_plinkoTableStep_eq,
      List.length_cons, simTranscript, pmf_norm]
    pmf_swap with q
    exact (PMF.map_bind ..).symm.trans (congrArg (PMF.map (q :: ·)) ih)

private def effH (st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w))
    (j : Fin (nReg + nBackup)) : Option (Finset (Fin c) × (Fin c → Fin w)) :=
  match st.H j with
  | none => none
  | some (.regular P _) => some (P, fun a => st.keys a j)
  | some (.promoted P y _) => some (insert y.1 P, Function.update (fun a => st.keys a j) y.1 y.2)

private structure MatchesTable
    (st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w))
    (A B : Finset (Fin (nReg + nBackup))) (C : Finset (Fin c × Fin w))
    (e : Fin nReg ≃ A) (active : Fin nReg → RegBlocks c × (Fin c → Fin w))
    (bk : B → HalfBlocks c × (Fin c → Fin w)) : Prop where
  h_active : ∀ j, effH st j =
    if hj : j ∈ A then some ((active (e.symm ⟨j, hj⟩)).1.val, (active (e.symm ⟨j, hj⟩)).2) else none
  h_prom : ∀ j P y p, st.H j = some (.promoted P y p) → (st.cache y).isSome
  h_bk : ∀ j, (st.T j).map (fun b => (b.blocks, fun a => st.keys a j)) =
    if hj : j ∈ B then some ((bk ⟨j, hj⟩).1.val, (bk ⟨j, hj⟩).2) else none
  h_cache : ∀ y, (st.cache y).isSome ↔ y ∈ C

private def swapSlot {ι : Type*} [DecidableEq ι] {A : Finset ι} {j j' : ι}
    (hj : j ∈ A) (hj' : j' ∉ A) : A ≃ (insert j' (A.erase j) : Finset ι) where
  toFun k := if h : k.val = j then ⟨j', Finset.mem_insert_self _ _⟩
    else ⟨k.val, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, k.property⟩)⟩
  invFun k := if h : k.val = j' then ⟨j, hj⟩
    else ⟨k.val, Finset.mem_of_mem_erase ((Finset.mem_insert.mp k.property).resolve_left h)⟩
  left_inv k := by
    by_cases h : k.val = j
    · simp [h, Subtype.ext_iff]
    · simp [h, show k.val ≠ j' from fun h' => hj' (h' ▸ k.property)]
  right_inv k := by
    by_cases h : k.val = j'
    · simp [h, Subtype.ext_iff]
    · have hk := Finset.mem_erase.mp ((Finset.mem_insert.mp k.property).resolve_left h)
      simp [h, hk.1]

private def splitBkEquiv {B : Finset (Fin (nReg + nBackup))} {j' : Fin (nReg + nBackup)}
    (hj' : j' ∈ B) :
    (B → HalfBlocks c × (Fin c → Fin w)) ≃
      (HalfBlocks c × (Fin c → Fin w)) × (B.erase j' → HalfBlocks c × (Fin c → Fin w)) :=
  let eSub : {k : B // k ≠ ⟨j', hj'⟩} ≃ B.erase j' :=
    { toFun := fun k => ⟨k.val.val, Finset.mem_erase.mpr
        ⟨fun h => k.property (Subtype.ext h), k.val.property⟩⟩
      invFun := fun k => ⟨⟨k.val, Finset.mem_of_mem_erase k.property⟩,
        fun h => (Finset.mem_erase.mp k.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (Equiv.piSplitAt ⟨j', hj'⟩ (fun _ : B => HalfBlocks c × (Fin c → Fin w))).trans
    (Equiv.prodCongrRight fun _ =>
      Equiv.piCongrLeft' (fun _ => HalfBlocks c × (Fin c → Fin w)) eSub)

private theorem mem_matchingHintSlots_of_matchesTable [NeZero w]
    {st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w)}
    {A B : Finset (Fin (nReg + nBackup))} {C : Finset (Fin c × Fin w)} {e : Fin nReg ≃ A}
    {active : Fin nReg → RegBlocks c × (Fin c → Fin w)} {bk : B → HalfBlocks c × (Fin c → Fin w)}
    (hM : MatchesTable st A B C e active bk) {x : Fin c × Fin w} (hxC : x ∉ C)
    (j : Fin (nReg + nBackup)) :
    j ∈ matchingHintSlots (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w)) st x ↔
      ∃ i ∈ tableMatch active x, (e i).val = j := by
  have hcache : st.cache x = none :=
    Option.not_isSome_iff_eq_none.mp (by simpa [hM.h_cache] using hxC)
  have h_eff : j ∈ matchingHintSlots (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w)) st x ↔
      ∃ P o, effH st j = some (P, o) ∧ x.1 ∈ P ∧ o x.1 = x.2 := by
    rw [matchingHintSlots, Finset.mem_filter]
    simp only [idealInvertiblePRF, Finset.mem_filter, Finset.mem_univ, true_and,
      slotMatchesBlock, effH]
    cases hH : st.H j with
    | none => simp
    | some h =>
      cases h with
      | regular P p => by_cases hP : x.1 ∈ P <;> simp [extractActiveHint, hP, and_comm]
      | promoted P y p =>
        by_cases hx1 : x.1 = y.1
        · have hne : x.2 ≠ y.2 := fun h2 => by
            simpa [← Prod.ext hx1 h2, hcache] using hM.h_prom j P y p hH
          simp [extractActiveHint, hx1, hne, Ne.symm hne]
        · by_cases hP : x.1 ∈ P <;> simp [extractActiveHint, hx1, hP, and_comm]
  rw [h_eff, hM.h_active j]
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, tableMatch, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ => ⟨e.symm ⟨j, hj⟩, h, congrArg Subtype.val
        (e.apply_symm_apply ⟨j, hj⟩)⟩,
      fun ⟨i, hi, hij⟩ => ⟨_, _, ⟨rfl, rfl⟩, by
        have hEq : e.symm ⟨j, hj⟩ = i := e.symm_apply_eq.mpr (Subtype.ext hij.symm)
        simpa [hEq] using hi⟩⟩
  · simp only [hj, ↓reduceDIte, reduceCtorEq, false_and, exists_false, false_iff, not_exists,
      not_and]
    intro i _ hij
    exact hj (hij ▸ (e i).property)

private def matchSlotEquiv [NeZero w]
    {st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w)}
    {A B : Finset (Fin (nReg + nBackup))} {C : Finset (Fin c × Fin w)} {e : Fin nReg ≃ A}
    {active : Fin nReg → RegBlocks c × (Fin c → Fin w)} {bk : B → HalfBlocks c × (Fin c → Fin w)}
    (hM : MatchesTable st A B C e active bk) {x : Fin c × Fin w} (hxC : x ∉ C) :
    tableMatch active x ≃
      matchingHintSlots (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w)) st x where
  toFun i := ⟨(e i.val).val, (mem_matchingHintSlots_of_matchesTable hM hxC _).mpr
    ⟨i.val, i.property, rfl⟩⟩
  invFun j :=
    have hjA : j.val ∈ A :=
      let ⟨i, _, hij⟩ := (mem_matchingHintSlots_of_matchesTable hM hxC j.val).mp j.property
      hij ▸ (e i).property
    ⟨e.symm ⟨j.val, hjA⟩, by
      obtain ⟨i, hi, hij⟩ := (mem_matchingHintSlots_of_matchesTable hM hxC j.val).mp j.property
      have hEq : e.symm ⟨j.val, hjA⟩ = i := e.symm_apply_eq.mpr (Subtype.ext hij.symm)
      simpa [hEq] using hi⟩
  left_inv i := Subtype.ext (by simp)
  right_inv j := Subtype.ext (by simp)

private theorem getHintAt_of_matchesTable [NeZero w]
    {st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w)}
    {A B : Finset (Fin (nReg + nBackup))} {C : Finset (Fin c × Fin w)} {e : Fin nReg ≃ A}
    {active : Fin nReg → RegBlocks c × (Fin c → Fin w)} {bk : B → HalfBlocks c × (Fin c → Fin w)}
    (hM : MatchesTable st A B C e active bk) {x : Fin c × Fin w} (hxC : x ∉ C)
    (i : tableMatch active x) :
    ∃ p, getHintAt (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w)) st x
        (matchSlotEquiv hM hxC i).val =
      some ⟨(e i.val).val, (active i.val).1.val, p, (active i.val).2⟩ := by
  have hm := (Finset.mem_filter.mp ((mem_matchingHintSlots_of_matchesTable hM hxC (e i.val).val).mpr
    ⟨i.val, i.property, rfl⟩)).2
  obtain ⟨P, p, o, hget⟩ := PlinkoState.getHintAt_eq_some_of_slotMatchesBlock hm
  have hact : effH st (e i.val).val = some (P, o) := by
    simp only [getHintAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, MatchedHint.mk.injEq] at hget
    obtain ⟨h, hH, ⟨_, _, _⟩, hext, -, rfl, rfl, rfl⟩ := hget
    cases h <;> simp only [extractActiveHint] at hext <;> split_ifs at hext <;>
      cases hext <;> simp [effH, hH, idealInvertiblePRF]
  have hpo : (P, o) = ((active i.val).1.val, (active i.val).2) := by
    simpa [hM.h_active (e i.val).val, (e i.val).property] using hact.symm
  rcases Prod.mk.inj hpo with ⟨rfl, rfl⟩
  exact ⟨p, hget⟩

private noncomputable def refreshedState [NeZero w] (db : Fin c × Fin w → Bool)
    {st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w)}
    {A B : Finset (Fin (nReg + nBackup))} {C : Finset (Fin c × Fin w)} {e : Fin nReg ≃ A}
    {active : Fin nReg → RegBlocks c × (Fin c → Fin w)} {bk : B → HalfBlocks c × (Fin c → Fin w)}
    (hM : MatchesTable st A B C e active bk) {x : Fin c × Fin w} (hxC : x ∉ C)
    (i : tableMatch active x) (b : Bool) (r : Fin w) :
    PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w) :=
  let p := (getHintAt_of_matchesTable hM hxC i).choose
  let q := buildQuery x (active i.val).1.val (active i.val).2 b r
  refreshPlinkoState st x ⟨none, some (e i.val).val, p, b⟩
    (plinkoReconstruct p b (plinkoAnswer db q))

private theorem matchesTable_refresh [Fact (Even c)]
    {st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w)}
    {A B : Finset (Fin (nReg + nBackup))} (hdisj : Disjoint A B) {C : Finset (Fin c × Fin w)}
    {e : Fin nReg ≃ A} {active : Fin nReg → RegBlocks c × (Fin c → Fin w)}
    {j' : Fin (nReg + nBackup)} (hj' : j' ∈ B)
    (hbak : (List.finRange (nReg + nBackup)).find? (fun j => decide (j ∈ B)) = some j')
    (bk₀ : HalfBlocks c × (Fin c → Fin w))
    (bk_rest : B.erase j' → HalfBlocks c × (Fin c → Fin w))
    (hM : MatchesTable st A B C e active ((splitBkEquiv hj').symm (bk₀, bk_rest)))
    (x : Fin c × Fin w) (i : Fin nReg) (p b a : Bool) :
    MatchesTable (refreshPlinkoState st x ⟨none, some (e i).val, p, b⟩ a)
      (insert j' (A.erase (e i).val)) (B.erase j') (insert x C)
      (e.trans (swapSlot (e i).property (Finset.disjoint_right.mp hdisj hj')))
      (Function.update active i (promoteBackupHint Fact.out x bk₀)) bk_rest := by
  have hfind : findBackupSlot st.T = some j' := hbak ▸ congrArg (List.find? · _) (funext fun k =>
    by by_cases hkB : k ∈ B <;> simpa [hkB] using congrArg Option.isSome (hM.h_bk k))
  have ⟨b', hT', hb⟩ := (Option.map_eq_some_iff (b := (bk₀.1.val, bk₀.2))).mp
    ((hM.h_bk j').trans (by simp [hj', splitBkEquiv]))
  simp only [refreshPlinkoState, hfind, hT']
  refine ⟨fun k => if h : k = j' then by simp [h, effH, swapSlot, promoteBk_val, Prod.mk.inj hb]
    else if hki : k = (e i).val then by simp [hki, hki ▸ h, effH]
    else by by_cases hA : k ∈ A <;> simpa [effH, h, hki, hA, swapSlot,
      show ∀ hm, e.symm ⟨k, hm⟩ ≠ i from fun _ he => hki (by simp [← he])] using hM.h_active k,
    fun k P y p' hH => if h : k = j' then by simp [(by simpa [h] using hH : _ ∧ x = y ∧ _).2.1.symm]
      else by by_cases hyx : y = x <;> simp [hyx, hM.h_prom k P y p'
        (by simpa [h, show k ≠ (e i).val from fun hk => by simp [hk, hk ▸ h] at hH] using hH)],
    fun k => if h : k = j' then by simp [h] else by simpa [splitBkEquiv, h] using hM.h_bk k,
    fun y => by by_cases hyx : y = x <;> simp [hyx, hM.h_cache y]⟩

private theorem eval_queryStep_matchesTable [NeZero w] (db : Fin c × Fin w → Bool)
    {st : PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w)}
    {A B : Finset (Fin (nReg + nBackup))} {C : Finset (Fin c × Fin w)} {e : Fin nReg ≃ A}
    {active : Fin nReg → RegBlocks c × (Fin c → Fin w)} {bk : B → HalfBlocks c × (Fin c → Fin w)}
    (hM : MatchesTable st A B C e active bk) {x : Fin c × Fin w} (hxC : x ∉ C) :
    ProbComp.eval ((plinkoScheme c w nReg nBackup
        (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w))).queryStep db st x) =
      if hne : (tableMatch active x).Nonempty then
        haveI : Nonempty (tableMatch active x) := hne.to_subtype
        (PMF.uniformOfFintype (tableMatch active x)).bind fun i =>
          (PMF.uniformOfFintype Bool).bind fun b => (PMF.uniformOfFintype (Fin w)).bind fun r =>
            PMF.pure (refreshedState db hM hxC i b r,
              buildQuery x (active i.val).1.val (active i.val).2 b r)
      else (ProbComp.eval (plinkoSim c w)).bind fun q => PMF.pure (st, q) := by
  have hcache := Option.not_isSome_iff_eq_none.mp (mt (hM.h_cache x).mp hxC)
  have hneS := Finset.nonempty_coe_sort.symm.trans
    ((matchSlotEquiv hM hxC).nonempty_congr.symm.trans Finset.nonempty_coe_sort)
  simp only [Scheme.queryStep, plinkoScheme, hcache, sampleHint]
  by_cases hne : (tableMatch active x).Nonempty
  · have := hne.to_subtype
    have := (hneS.mpr hne).to_subtype
    simp only [hne, hneS, ↓reduceDIte, ProbComp.eval_uniform, pmf_norm]
    pmf_swap with b r
    drop_uniform with qD
    relabel_uniform ← matchSlotEquiv hM hxC with i
    rw [(getHintAt_of_matchesTable hM hxC i).choose_spec]
    simp only [refreshedState, pmf_norm]
  · simp only [hne, hneS, ↓reduceDIte, refreshPlinkoState, pmf_norm, PMF.bind_const]

private theorem eval_bind_queryTranscriptFrom_eq_plinkoTableTranscript [Fact (Even c)] [NeZero w]
    (db : Fin c × Fin w → Bool) (xs : List (Fin c × Fin w)) (hnodup : xs.Nodup)
    (A B : Finset (Fin (nReg + nBackup))) (hdisj : Disjoint A B) (C : Finset (Fin c × Fin w))
    (hC : ∀ x ∈ xs, x ∉ C) (hlen : xs.length ≤ B.card + 1) (e : Fin nReg ≃ A)
    (active : Fin nReg → RegBlocks c × (Fin c → Fin w))
    (stOfBk : (B → HalfBlocks c × (Fin c → Fin w)) →
      PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w))
    (hM : ∀ bk, MatchesTable (stOfBk bk) A B C e active bk) :
    (PMF.uniformOfFintype (B → HalfBlocks c × (Fin c → Fin w))).bind (fun bk =>
      ProbComp.eval ((plinkoScheme c w nReg nBackup
        (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w))).queryTranscriptFrom
          db (stOfBk bk) xs)) = plinkoTableTranscript active xs := by
  induction xs generalizing A B C e active stOfBk with
  | nil => simp [Scheme.queryTranscriptFrom, plinkoTableTranscript]
  | cons x xs ih =>
    obtain ⟨hx_not, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hxC : x ∉ C := hC x List.mem_cons_self
    have hC' : ∀ y ∈ xs, y ∉ C := fun y hy => hC y (List.mem_cons_of_mem x hy)
    simp only [Scheme.queryTranscriptFrom, plinkoTableTranscript, plinkoTableStep, pmf_norm]
    simp_rw [eval_queryStep_matchesTable db (hM _) hxC]
    by_cases hne : (tableMatch active x).Nonempty
    · have : Nonempty (tableMatch active x) := hne.to_subtype
      simp only [hne, ↓reduceDIte, pmf_norm]
      pmf_swap with i b r
      cases xs with
      | nil => simp [Scheme.queryTranscriptFrom, plinkoTableTranscript, pmf_norm]
      | cons y ys =>
        have hB : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => by simp [h] at hlen)
        obtain ⟨j', hbak⟩ := Option.isSome_iff_exists.mp (List.find?_isSome
          (p := (decide <| · ∈ B)).mpr ⟨hB.choose, List.mem_finRange _, by simp [hB.choose_spec]⟩)
        have hj' : j' ∈ B := by simpa using List.find?_some hbak
        have hdisj' := Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j' B,
          hdisj.mono (Finset.erase_subset (e i.val).val _) (Finset.erase_subset _ _)⟩
        have hih (bk₀) := ih hnodup' _ (B.erase j') hdisj' (insert x C)
          (fun z hz => by simp [show z ≠ x from fun h => hx_not (h ▸ hz), hC' z hz])
          (Nat.le_of_succ_le_succ (by simpa [Finset.card_erase_add_one hj'] using hlen))
          _ (Function.update active i.val (promoteBackupHint Fact.out x bk₀))
          (fun r' => refreshedState db (hM ((splitBkEquiv hj').symm (bk₀, r'))) hxC i b r)
          (fun r' => matchesTable_refresh hdisj hj' hbak bk₀ r' (hM _) x i.val _ _ _)
        simp_rw [← hih, pmf_norm]
        relabel_uniform ← (splitBkEquiv hj').symm with pBk
    · simp only [hne, ↓reduceDIte, pmf_norm]
      pmf_swap with q
      have hih := ih hnodup' A B hdisj C hC' (Nat.le_of_succ_le hlen) e active stOfBk hM
      exact (PMF.map_bind ..).symm.trans (congrArg (PMF.map (q :: ·)) hih)

private def initActiveSet (nReg nBackup : ℕ) : Finset (Fin (nReg + nBackup)) :=
  Finset.univ.filter fun j => j.val < nReg

private def initBackupSet (nReg nBackup : ℕ) : Finset (Fin (nReg + nBackup)) :=
  Finset.univ.filter fun j => ¬ j.val < nReg

private def initActiveEquiv (nReg nBackup : ℕ) : Fin nReg ≃ initActiveSet nReg nBackup where
  toFun i := ⟨Fin.castAdd nBackup i, by simp [initActiveSet]⟩
  invFun j := ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩
  left_inv i := Fin.ext rfl
  right_inv j := Subtype.ext (Fin.ext rfl)

private def initBackupEquiv (nReg nBackup : ℕ) : Fin nBackup ≃ initBackupSet nReg nBackup where
  toFun k := ⟨Fin.natAdd nReg k, by simp [initBackupSet]⟩
  invFun j := ⟨j.val.val - nReg, by
    have := (Finset.mem_filter.mp j.property).2
    have := j.val.isLt
    omega⟩
  left_inv k := Fin.ext (by simp)
  right_inv j := Subtype.ext (Fin.ext (by
    have := (Finset.mem_filter.mp j.property).2
    simp only [Fin.val_natAdd]
    omega))

private def initPreprocessEquiv (c w nReg nBackup : ℕ) :
    ((Fin c → Fin (nReg + nBackup) → Fin w) ×
      ((Fin (nReg + nBackup) → RegBlocks c) × (Fin (nReg + nBackup) → HalfBlocks c))) ≃
    (((initBackupSet nReg nBackup → RegBlocks c) × (Fin nReg → HalfBlocks c)) ×
      ((Fin nReg → RegBlocks c × (Fin c → Fin w)) ×
        (initBackupSet nReg nBackup → HalfBlocks c × (Fin c → Fin w)))) where
  toFun p :=
    ((fun j => p.2.1 j.val, fun i => p.2.2 (Fin.castAdd nBackup i)),
      (fun i => (p.2.1 (Fin.castAdd nBackup i), fun a => p.1 a (Fin.castAdd nBackup i)),
        fun j => (p.2.2 j.val, fun a => p.1 a j.val)))
  invFun q :=
    (fun a j => if hj : j.val < nReg then (q.2.1 ⟨j.val, hj⟩).2 a
        else (q.2.2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).2 a,
      (fun j => if hj : j.val < nReg then (q.2.1 ⟨j.val, hj⟩).1
        else q.1.1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩,
      fun j => if hj : j.val < nReg then q.1.2 ⟨j.val, hj⟩
        else (q.2.2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).1))
  left_inv p :=
    Prod.ext (funext fun a => funext fun j => by by_cases hj : j.val < nReg <;> simp [hj])
      (Prod.ext (funext fun j => by by_cases hj : j.val < nReg <;> simp [hj])
        (funext fun j => by by_cases hj : j.val < nReg <;> simp [hj]))
  right_inv q := Prod.ext
    (Prod.ext (funext fun j => by simp [(Finset.mem_filter.mp j.property).2])
      (funext fun i => by simp))
    (Prod.ext (funext fun i => by simp)
      (funext fun j => by simp [(Finset.mem_filter.mp j.property).2]))

private noncomputable def initStreamState [NeZero w] (db : Fin c × Fin w → Bool)
    (u : (initBackupSet nReg nBackup → RegBlocks c) × (Fin nReg → HalfBlocks c))
    (active : Fin nReg → RegBlocks c × (Fin c → Fin w))
    (bk : initBackupSet nReg nBackup → HalfBlocks c × (Fin c → Fin w)) :
    PlinkoState c w nReg nBackup (Fin (nReg + nBackup) → Fin w) :=
  let q := (initPreprocessEquiv c w nReg nBackup).symm (u, active, bk)
  streamPreprocess (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w)) db q.1
    (fun j => (q.2.1 j).val) (fun j => (q.2.2 j).val)

private theorem matchesTable_initStreamState [NeZero w] (db : Fin c × Fin w → Bool)
    (u : (initBackupSet nReg nBackup → RegBlocks c) × (Fin nReg → HalfBlocks c))
    (active : Fin nReg → RegBlocks c × (Fin c → Fin w))
    (bk : initBackupSet nReg nBackup → HalfBlocks c × (Fin c → Fin w)) :
    MatchesTable (initStreamState db u active bk) (initActiveSet nReg nBackup)
      (initBackupSet nReg nBackup) ∅ (initActiveEquiv nReg nBackup) active bk := by
  have hA (j) : j ∈ initActiveSet nReg nBackup ↔ j.val < nReg := by simp [initActiveSet]
  have hB (j) : j ∈ initBackupSet nReg nBackup ↔ ¬ j.val < nReg := by simp [initBackupSet]
  refine ⟨fun j => by by_cases hj : j.val < nReg <;> simp [effH, initStreamState, streamPreprocess,
      initActiveEquiv, initPreprocessEquiv, Equiv.coe_fn_mk, idealInvertiblePRF, hA, hj],
    fun j P y p hH => by
      by_cases hj : j.val < nReg <;> simp [initStreamState, streamPreprocess, hj] at hH,
    fun j => by by_cases hj : j.val < nReg <;> simp [initStreamState, streamPreprocess,
      initPreprocessEquiv, Equiv.coe_fn_mk, idealInvertiblePRF, hB, hj],
    fun y => by simp [initStreamState, streamPreprocess]⟩

/-- **Exact multi-query non-adaptive transcript privacy of `plinkoScheme` under
`idealInvertiblePRF`** (ideal-iPRF core of [Hoover, Patel, Persiano and Yeo, Section 5.2,
p. 22-23][HooverPatelPersianoYeo2025]): when `Even c`, using uniform randomized hint selection
(`sampleHint`), the non-adaptive server query transcript of `plinkoScheme c w nReg nBackup` with
`idealInvertiblePRF` on any duplicate-free query list `xs` of length at most `nBackup + 1` has the
exact distribution of `xs.length` independent draws from `plinkoSim c w`. -/
theorem eval_queryTranscript_plinkoScheme_of_nodup [Fact (Even c)] [NeZero w]
    (db : Fin c × Fin w → Bool) (xs : List (Fin c × Fin w))
    (hnodup : xs.Nodup) (hlen : xs.length ≤ nBackup + 1) :
    ProbComp.eval
      ((plinkoScheme c w nReg nBackup
        (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w))).queryTranscript db xs) =
      ProbComp.eval (simTranscript (plinkoSim c w) xs.length) := by
  have hrep : ProbComp.eval (OracleComp.replicateFin c
      (idealInvertiblePRF (Fin (nReg + nBackup)) (Fin w)).gen) = PMF.uniformOfFintype _ := by
    simpa [OracleComp.replicateFin, idealInvertiblePRF] using
      ProbComp.eval_pi_uniform (α := fun _ : Fin c => Fin (nReg + nBackup) → Fin w)
  have hcard : (initBackupSet nReg nBackup).card = nBackup := by
    simpa [Fintype.card_coe] using (Fintype.card_congr (initBackupEquiv nReg nBackup)).symm
  rw [Scheme.queryTranscript, ProbComp.eval_bind,
    ← eval_bind_plinkoTableTranscript_eq (nReg := nReg) xs]
  conv_lhs =>
    enter [1, 1]
    dsimp only [plinkoScheme]
  simp only [ProbComp.eval_uniform, hrep, pmf_norm]
  trans ((PMF.uniformOfFintype _).bind fun u => (PMF.uniformOfFintype _).bind fun active =>
    (PMF.uniformOfFintype _).bind fun bk => ProbComp.eval ((plinkoScheme c w nReg nBackup
      (idealInvertiblePRF _ (Fin w))).queryTranscriptFrom db (initStreamState db u active bk) xs))
  · relabel_uniform (initPreprocessEquiv c w nReg nBackup) with p
    simp only [initStreamState, Prod.mk.eta, Equiv.symm_apply_apply]
  · simp_rw [eval_bind_queryTranscriptFrom_eq_plinkoTableTranscript db xs hnodup (initActiveSet _ _)
      (initBackupSet _ _) (Finset.disjoint_filter.mpr fun _ _ h => not_not.mpr h) ∅ (by simp)
      (hcard.symm ▸ hlen) _ _ _ (matchesTable_initStreamState db _ _)]
    exact PMF.bind_const _ _

end IdealPrivacy

/-! ### Database and hint updates (`UpdateDB` and `UpdateHint`, Definition 5.2 and Figure 7) -/

private theorem blockParity_update_db (db : Fin c × Fin w → Bool) (u : Fin c × Fin w) (d : Bool)
    (P : Finset (Fin c)) (o : Fin c → Fin w) :
    blockParity (Function.update db u (d + db u)) P o =
      (if o u.1 = u.2 ∧ u.1 ∈ P then d else false) + blockParity db P o := by
  have hpoint : ∀ a ∈ P,
      Function.update db u (d + db u) (a, o a) =
        (if (a, o a) = u then d else false) + db (a, o a) := fun a _ => by
    by_cases hau : (a, o a) = u <;> simp [hau, ← Bool.zero_eq_false]
  unfold blockParity
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, sum_ite_pair_eq]

private theorem blockParity_update_db_cand {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    (db : Fin c × Fin w → Bool) (keys : Fin c → Key) (u : Fin c × Fin w) (d : Bool)
    (j : Fin (nReg + nBackup)) (P : Finset (Fin c)) (hcorr : iF.IsCorrectKey (keys u.1)) :
    (if j ∈ iF.inv (keys u.1) u.2 ∧ u.1 ∈ P then
        d + blockParity db P (fun a => iF.eval (keys a) j)
      else blockParity db P (fun a => iF.eval (keys a) j)) =
      blockParity (Function.update db u (d + db u)) P (fun a => iF.eval (keys a) j) := by
  rw [blockParity_update_db]
  simp only [hcorr j u.2]
  by_cases hcond : iF.eval (keys u.1) j = u.2 ∧ u.1 ∈ P <;> simp [hcond, ← Bool.zero_eq_false]

/-- An update summary `δ = (i, u)`
([Hoover, Patel, Persiano and Yeo, Definition 5.2][HooverPatelPersianoYeo2025]): entry `i` of the
database is XORed with `u`. -/
@[ext]
structure UpdateSummary (c w : ℕ) where
  /-- The updated entry `i`. -/
  entry : Fin c × Fin w
  /-- The XOR difference `u` between the new and the old bit. -/
  delta : Bool
  deriving DecidableEq

/-- Server database update algorithm `UpdateDB(i, d; D)`
([Hoover, Patel, Persiano and Yeo, Definition 5.2 and Figure 7][HooverPatelPersianoYeo2025]):
when entry `i` is updated to new bit `d`, returns the update summary `δ = (i, db i + d)` together
with the updated database `Function.update db i d`. -/
@[expose] def updateDB (db : Fin c × Fin w → Bool) (i : Fin c × Fin w) (d : Bool) :
    UpdateSummary c w × (Fin c × Fin w → Bool) :=
  (⟨i, db i + d⟩, Function.update db i d)

/-- Client hint update algorithm `UpdateHint(δ; st)` for an update summary `δ = (i, u)` where
`u : Bool` is the XOR delta at entry `i : Fin c × Fin w`
([Hoover, Patel, Persiano and Yeo, Definition 5.2 and Figure 7][HooverPatelPersianoYeo2025]):
1. Computes the candidate hint slots `cand := iF.inv (st.keys i.1) i.2` via the iPRF inverse.
2. For each slot `j ∈ cand`, flips the parity of `st.H j` if `i.1` lies in its base block set,
   and flips `parityIn` (if `i.1 ∈ B`) or `parityOut` (if `i.1 ∉ B`) of `st.T j`.
3. If `st.cache i = some (a, j')`, updates `st.cache i` to `some (u + a, j')` and (if `st.H j'` is
   still active as a promoted hint for `i`) flips its parity by `u`. -/
@[expose] def updateHint (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (δ : UpdateSummary c w) (st : PlinkoState c w nReg nBackup Key) :
    PlinkoState c w nReg nBackup Key :=
  let i := δ.entry
  let u := δ.delta
  let cand := iF.inv (st.keys i.1) i.2
  { keys := st.keys
    H := fun j =>
      match st.H j with
      | some (.regular P p) =>
        some (.regular P (if j ∈ cand ∧ i.1 ∈ P then u + p else p))
      | some (.promoted P y p) =>
        let p₁ := if j ∈ cand ∧ i.1 ∈ P then u + p else p
        let p₂ := if y = i then u + p₁ else p₁
        some (.promoted P y p₂)
      | none => none
    T := fun j =>
      match st.T j with
      | some ⟨B, p₁, p₂⟩ =>
        some ⟨B,
          if j ∈ cand ∧ i.1 ∈ B then u + p₁ else p₁,
          if j ∈ cand ∧ i.1 ∉ B then u + p₂ else p₂⟩
      | none => none
    cache := Function.update st.cache i ((st.cache i).map fun ak => (u + ak.1, ak.2)) }

/-- Applies a list of database XOR update summaries `updates : List (UpdateSummary c w)` to
`db`. -/
@[expose] def applyUpdates (updates : List (UpdateSummary c w))
    (db : Fin c × Fin w → Bool) : Fin c × Fin w → Bool :=
  updates.foldr (fun δ d => Function.update d δ.entry (δ.delta + d δ.entry)) db

/-- Updates the client state `st` across a list of database XOR update summaries
`updates : List (UpdateSummary c w)`
([Hoover, Patel, Persiano and Yeo, Figure 7, `UpdateHint`][HooverPatelPersianoYeo2025]). -/
@[expose] def updateState (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (updates : List (UpdateSummary c w)) (st : PlinkoState c w nReg nBackup Key) :
    PlinkoState c w nReg nBackup Key :=
  updates.foldr (fun δ s => updateHint iF δ s) st

@[simp]
theorem applyUpdates_nil (db : Fin c × Fin w → Bool) :
    applyUpdates [] db = db := rfl

@[simp]
theorem applyUpdates_cons (δ : UpdateSummary c w) (updates : List (UpdateSummary c w))
    (db : Fin c × Fin w → Bool) :
    applyUpdates (δ :: updates) db =
      Function.update (applyUpdates updates db) δ.entry
        (δ.delta + applyUpdates updates db δ.entry) := rfl

@[simp]
theorem updateState_nil (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (st : PlinkoState c w nReg nBackup Key) :
    updateState iF [] st = st := rfl

@[simp]
theorem updateState_cons (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (δ : UpdateSummary c w) (updates : List (UpdateSummary c w))
    (st : PlinkoState c w nReg nBackup Key) :
    updateState iF (δ :: updates) st = updateHint iF δ (updateState iF updates st) := rfl

namespace PlinkoState

@[simp]
theorem updateHint_keys (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (δ : UpdateSummary c w) (st : PlinkoState c w nReg nBackup Key) :
    (updateHint iF δ st).keys = st.keys :=
  rfl

@[simp]
theorem updateState_keys (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (updates : List (UpdateSummary c w)) (st : PlinkoState c w nReg nBackup Key) :
    (updateState iF updates st).keys = st.keys := by
  induction updates <;> simp [*]

/-- Single-entry XOR-delta update preserves `PlinkoState.Valid`
([Hoover, Patel, Persiano and Yeo, Figure 7, `UpdateHint`][HooverPatelPersianoYeo2025]): if
`st.Valid iF db` and `iF.IsCorrectKey (st.keys u.1)` hold, then `updateHint iF ⟨u, d⟩ st` is valid
for the updated database `Function.update db u (d + db u)`. -/
theorem valid_updateHint_delta {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key}
    (u : Fin c × Fin w) (d : Bool) (hvalid : st.Valid iF db)
    (hcorr : iF.IsCorrectKey (st.keys u.1)) :
    (updateHint iF ⟨u, d⟩ st).Valid iF (Function.update db u (d + db u)) where
  valid_regular j P p' hH := by
    dsimp only [updateHint] at hH ⊢
    rcases hHj : st.H j with _ | ⟨P₀, p⟩ | _ <;> simp only [hHj] at hH <;> cases hH
    rw [hvalid.valid_regular j P p hHj, blockParity_update_db_cand _ _ _ _ _ _ hcorr]
  valid_promoted j P y p' hH := by
    dsimp only [updateHint] at hH ⊢
    rcases hHj : st.H j with _ | _ | ⟨P₀, y₀, p⟩ <;> simp only [hHj] at hH <;> cases hH
    obtain ⟨hyP, hp, hcache⟩ := hvalid.valid_promoted j P y p hHj
    refine ⟨hyP, ?_, by by_cases hyu : y = u <;> simp_all⟩
    rw [hp, ← blockParity_update_db_cand db st.keys u d j P hcorr]
    by_cases hyu : y = u <;>
      by_cases hc : j ∈ iF.inv (st.keys u.1) u.2 ∧ u.1 ∈ P <;>
      simp [hyu, hc, add_assoc, add_left_comm]
  valid_backup j bk' hT := by
    dsimp only [updateHint] at hT ⊢
    rcases hTj : st.T j with _ | ⟨B, p₁, p₂⟩ <;> simp only [hTj] at hT <;> cases hT
    obtain ⟨hin, hout, hHnone, hcache⟩ := hvalid.valid_backup j ⟨B, p₁, p₂⟩ hTj
    dsimp only at hin hout
    refine ⟨?_, ?_, by simp [hHnone], fun x => ?_⟩
    · dsimp only
      rw [hin, blockParity_update_db_cand _ _ _ _ _ _ hcorr]
    · dsimp only
      have hmem : (j ∈ iF.inv (st.keys u.1) u.2 ∧ u.1 ∈ Finset.univ \ B) ↔
          (j ∈ iF.inv (st.keys u.1) u.2 ∧ u.1 ∉ B) := by simp
      rw [hout, ← blockParity_update_db_cand db st.keys u d j (Finset.univ \ B) hcorr]
      simp only [hmem]
    · by_cases hxu : x = u
      · subst hxu
        simpa [Option.map_map, Function.comp_def] using hcache x
      · simpa [Function.update_of_ne hxu] using hcache x
  valid_cache x a' j hC := by
    have hprom_upd (hprom : ∀ h, st.H j = some h → ∃ P p, h = .promoted P x p)
        (h' : ActiveHint c w) (hh' : (updateHint iF ⟨u, d⟩ st).H j = some h') :
        ∃ P p, h' = .promoted P x p := by
      dsimp only [updateHint] at hh'
      cases hHj : st.H j with
      | none => simp [hHj] at hh'
      | some h =>
        obtain ⟨P, p, rfl⟩ := hprom h hHj
        simp only [hHj] at hh'
        cases hh'
        exact ⟨P, _, rfl⟩
    dsimp only [updateHint] at hC
    by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_self, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hC
      obtain ⟨a, j₀, hcx, rfl, rfl⟩ := hC
      obtain ⟨rfl, hprom⟩ := hvalid.valid_cache x a j₀ hcx
      exact ⟨by simp, hprom_upd hprom⟩
    · obtain ⟨rfl, hprom⟩ := hvalid.valid_cache x a' j (by update_simp using hC)
      exact ⟨by simp [Function.update_of_ne hxu], hprom_upd hprom⟩

/-- Database and hint update correctness (`UpdateDB` / `UpdateHint`, Figure 7 of
[Hoover, Patel, Persiano and Yeo, Section 5.2 and Figure 7][HooverPatelPersianoYeo2025]): if
`st.Valid iF db` and `iF.IsCorrectKey (st.keys i.1)` hold, updating entry `i` to new bit `d` via
summary `⟨i, db i + d⟩ = (updateDB db i d).1` yields a client state valid for
`Function.update db i d = (updateDB db i d).2`. -/
theorem valid_updateHint {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key}
    (i : Fin c × Fin w) (d : Bool) (hvalid : st.Valid iF db)
    (hcorr : iF.IsCorrectKey (st.keys i.1)) :
    (updateHint iF ⟨i, db i + d⟩ st).Valid iF (Function.update db i d) := by
  simpa [show (db i + d) + db i = d by cases db i <;> cases d <;> rfl] using
    valid_updateHint_delta i (db i + d) hvalid hcorr

private theorem slotMatchesBlock_updateHint (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (δ : UpdateSummary c w) (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w)
    (j : Fin (nReg + nBackup)) :
    slotMatchesBlock iF (updateHint iF δ st) x j = slotMatchesBlock iF st x j := by
  dsimp only [slotMatchesBlock, updateHint]
  cases st.H j with
  | none => rfl
  | some h => cases h <;> dsimp only [extractActiveHint] <;> split_ifs <;> rfl

private theorem matchingHintSlots_updateHint (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (δ : UpdateSummary c w) (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    matchingHintSlots iF (updateHint iF δ st) x = matchingHintSlots iF st x := by
  ext j
  simp only [matchingHintSlots, Finset.mem_filter, updateHint_keys, slotMatchesBlock_updateHint]

private theorem findBackupSlot_updateHint (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (δ : UpdateSummary c w) (st : PlinkoState c w nReg nBackup Key) :
    findBackupSlot (updateHint iF δ st).T = findBackupSlot st.T := by
  have hpred : (fun j : Fin (nReg + nBackup) => ((updateHint iF δ st).T j).isSome) =
      (fun j : Fin (nReg + nBackup) => (st.T j).isSome) := funext fun j => by
    dsimp only [updateHint]
    cases st.T j <;> rfl
  simp [findBackupSlot, hpred]

/-- `updateHint` preserves `CanAnswer` for every query `x`. -/
@[simp]
theorem canAnswer_updateHint_iff (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (δ : UpdateSummary c w) (st : PlinkoState c w nReg nBackup Key) (x : Fin c × Fin w) :
    (updateHint iF δ st).CanAnswer iF x ↔ st.CanAnswer iF x := by
  have hcache : ((updateHint iF δ st).cache x).isSome = (st.cache x).isSome := by
    by_cases hxu : x = δ.entry <;> simp [updateHint, hxu]
  simp [CanAnswer, hcache, matchingHintSlots_updateHint, findBackupSlot_updateHint]

/-- Batch database update (`UpdateHint`, Figure 7 of
[Hoover, Patel, Persiano and Yeo][HooverPatelPersianoYeo2025]) preserves `PlinkoState.Valid`: if
`st.Valid iF db` and `∀ α, iF.IsCorrectKey (st.keys α)` hold, then `updateState iF updates st` is
valid for `applyUpdates updates db`. -/
theorem valid_updateState {iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w)}
    {db : Fin c × Fin w → Bool} {st : PlinkoState c w nReg nBackup Key}
    (updates : List (UpdateSummary c w)) (hvalid : st.Valid iF db)
    (hcorr : ∀ α : Fin c, iF.IsCorrectKey (st.keys α)) :
    (updateState iF updates st).Valid iF (applyUpdates updates db) := by
  induction updates with
  | nil => exact hvalid
  | cons δ updates ih =>
    simp only [updateState_cons, applyUpdates_cons]
    refine valid_updateHint_delta δ.entry δ.delta ih ?_
    rw [updateState_keys]
    exact hcorr δ.entry.1

/-- `updateState` preserves `CanAnswer` for every query `x`. -/
@[simp]
theorem canAnswer_updateState_iff (iF : InvertiblePRF Key (Fin (nReg + nBackup)) (Fin w))
    (updates : List (UpdateSummary c w)) (st : PlinkoState c w nReg nBackup Key)
    (x : Fin c × Fin w) :
    (updateState iF updates st).CanAnswer iF x ↔ st.CanAnswer iF x := by
  induction updates <;> simp [*]

end PlinkoState

end Cslib.Crypto.Protocols.PIR.Preprocessing.Plinko

end
