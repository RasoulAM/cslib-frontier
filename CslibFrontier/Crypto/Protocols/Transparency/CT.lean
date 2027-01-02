/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.Transparency.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.TLog.PolyTime
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# RFC 9162 Certificate Transparency v2.0: STH Non-Equivocation & `SUBPROOF` Transitivity

This module stacks directly on `CslibFrontier.Crypto.Protocols.TLog.MerkleLog` and
`CslibFrontier.Crypto.Protocols.TLog.Security` (reusing RFC 6962 / RFC 9162 `mth`,
`inclusionProof`, `verifyInclusion`, `consistencySubproof`, `consistencyProof`,
`verifyConsistency`, and their deterministic collision extractors read-only) to formalize:

1. **Structural `SUBPROOF` properties ([RFC9162], Section 2.1.4):** exact base-case normal forms
   (`consistencySubproof_zero`, `consistencySubproof_of_lt`, `consistencySubproof_self_true`,
   `consistencySubproof_self_false`) and the sharp logarithmic length bound
   `length_consistencySubproof_le` (`≤ Nat.log 2 (leaves.length - 1) + 2`).
2. **Untrusted-STH leaf-level non-equivocation (`extractSTHLeafEquivocationCollision`,
   `ctSTHLeafEquivocationGame`, `CTSTHLeafEquivocationFree`):** in the realistic RFC 9162 client
   and monitor threat model, the adversary outputs binary tree sizes and leaf index
   `size₁, size₂, index` (`encNat`), untrusted STH digests `root₁, root₂ : D` (not required to be
   computed by `mth`), distinct leaves `leaf₁ ≠ leaf₂`, a consistency proof `consProof`, and two
   inclusion proofs `incProof₁`, `incProof₂`. Whenever `verifyConsistency` and both
   `verifyInclusion` calls accept, `extractSTHLeafEquivocationCollision` deterministically extracts
   an explicit `H`-collision in `O(log size₂)` hash evaluations without full leaf lists, yielding a
   zero-loss, certified uniform strict-PPT reduction (`ctSTHLeafEquivocatorToCollisionFinder`) from
   `Cslib.Crypto.CollisionResistantForOn`.
3. **Known-snapshot append-only transitivity (`verifyConsistency_trans_of_prefix`,
   `extractTransitivityCollision`, `ct_consistency_transitivity_or_collision`,
   `CTSnapshotTransitivitySound`) and known-snapshot leaf non-equivocation
   (`extractLeafEquivocationCollision`, `CTSnapshotLeafEquivocationFree`):** stronger-assumption
   snapshot-auditing theorems where full leaf-list preimages are provided and tree heads are
   recomputed via `mth`.

## Scope

* **Untrusted-STH monitoring (`CTSTHLeafEquivocationFree`):** models RFC 9162 Section 2.1.3-2.1.4
  client/monitor verification against arbitrary untrusted STH `(size, root)` pairs with binary
  (`encNat`) sizes and indices (covering superpolynomial tree sizes such as `2 ^ n` with `O(n)`
  proofs, as well as rogue non-`mth` STH digests).
* **Known-snapshot auditing (`CTSnapshotTransitivitySound`, `CTSnapshotLeafEquivocationFree`):**
  requires the adversary to exhibit full leaf-list preimages `firstLeaves`, `secondLeaves` (and
  `thirdLeaves`) with tree heads recomputed honestly via `mth` and unary leaf indices. That
  stronger assumption does not rule out rogue non-`mth` STHs or superpolynomial binary tree sizes;
  use `CTSTHLeafEquivocationFree` for untrusted-STH leaf non-equivocation.

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.extractTransitivityCollision`,
  `Cslib.Crypto.Protocols.Transparency.CTSnapshotTransitivityOutput`,
  `Cslib.Crypto.Protocols.Transparency.encCTSnapshotTransitivityOutput`,
  `Cslib.Crypto.Protocols.Transparency.CTSnapshotTransitivityBreaker`,
  `Cslib.Crypto.Protocols.Transparency.isCTSnapshotTransitivityBreak`,
  `Cslib.Crypto.Protocols.Transparency.ctSnapshotTransitivityGame`,
  `Cslib.Crypto.Protocols.Transparency.CTSnapshotTransitivitySound`,
  `Cslib.Crypto.Protocols.Transparency.ctSnapshotTransitivityBreakerToCollisionFinder`:
  known-snapshot RFC 9162 append-only consistency transitivity extractor, security game, and
  collision reduction.
* `Cslib.Crypto.Protocols.Transparency.extractLeafEquivocationCollision`,
  `Cslib.Crypto.Protocols.Transparency.CTSnapshotLeafEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.encCTSnapshotLeafEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.CTSnapshotLeafEquivocator`,
  `Cslib.Crypto.Protocols.Transparency.isCTSnapshotLeafEquivocation`,
  `Cslib.Crypto.Protocols.Transparency.ctSnapshotLeafEquivocationGame`,
  `Cslib.Crypto.Protocols.Transparency.CTSnapshotLeafEquivocationFree`,
  `Cslib.Crypto.Protocols.Transparency.ctSnapshotLeafEquivocatorToCollisionFinder`: known-snapshot
  RFC 9162 leaf-level non-equivocation extractor, security game, and collision reduction.
* `Cslib.Crypto.Protocols.Transparency.extractSTHLeafEquivocationCollision`,
  `Cslib.Crypto.Protocols.Transparency.CTSTHLeafEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.encCTSTHLeafEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.CTSTHLeafEquivocator`,
  `Cslib.Crypto.Protocols.Transparency.isCTSTHLeafEquivocation`,
  `Cslib.Crypto.Protocols.Transparency.ctSTHLeafEquivocationGame`,
  `Cslib.Crypto.Protocols.Transparency.CTSTHLeafEquivocationFree`,
  `Cslib.Crypto.Protocols.Transparency.ctSTHLeafEquivocatorToCollisionFinder`: untrusted-STH,
  binary-size RFC 9162 leaf-level non-equivocation extractor, security game, and collision
  reduction.

## Main results

* `Cslib.Crypto.Protocols.Transparency.length_consistencySubproof_le`: sharp logarithmic bound on
  RFC 9162 `SUBPROOF` digest count.
* `Cslib.Crypto.Protocols.Transparency.verifyConsistency_trans_of_prefix`,
  `Cslib.Crypto.Protocols.Transparency.extractTransitivityCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.ct_consistency_transitivity_or_collision`: deterministic
  snapshot transitivity completeness and explicit collision dichotomy.
* `succProbability_ctSnapshotTransitivityGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_ctSnapshotTransitivityBreakerToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.ctSnapshotTransitivitySound_of_collisionResistantForOn`:
  zero-loss, certified strict-PPT CRHF reduction for known-snapshot CT consistency transitivity.
* `Cslib.Crypto.Protocols.Transparency.extractLeafEquivocationCollision_spec`,
  `succProbability_ctSnapshotLeafEquivocationGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_ctSnapshotLeafEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.ctSnapshotLeafEquivocationFree_of_collisionResistantForOn`:
  deterministic and certified strict-PPT CRHF reductions for known-snapshot CT leaf-level
  non-equivocation.
* `Cslib.Crypto.Protocols.Transparency.extractSTHLeafEquivocationCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractSTHLeafEquivocationCollision`,
  `succProbability_ctSTHLeafEquivocationGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_ctSTHLeafEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.ctSTHLeafEquivocationFree_of_collisionResistantForOn`:
  `O(log size₂)` untrusted-STH collision extraction, uniform polynomial-time certificate, and
  zero-loss strict-PPT CRHF reduction for `CTSTHLeafEquivocationFree`.

## References

* [B. Laurie, E. Messeri, R. Stradling, *Certificate Transparency Version 2.0*,
  RFC 9162][RFC9162], Sections 2.1.3 and 2.1.4.
* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Sections 2.1.1 and 2.1.2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.1-8.1.1 (Attack Game 8.1 and Definitions 8.1-8.2,
  printed pp. 290-291).
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### RFC 9162 `SUBPROOF` normal forms and logarithmic length bound -/

/-- `SUBPROOF(0, D[n], b) = []`. -/
@[simp, scoped grind =]
theorem consistencySubproof_zero {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) (complete : Bool) :
    consistencySubproof H toBytes 0 leaves complete = [] := by
  rw [consistencySubproof_eq]
  simp

/-- `SUBPROOF(m, D[n], b) = []` whenever `n < m`. -/
@[simp, scoped grind =]
theorem consistencySubproof_of_lt {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {first : ℕ} {leaves : List (List UInt8)} (h : leaves.length < first) (complete : Bool) :
    consistencySubproof H toBytes first leaves complete = [] := by
  rw [consistencySubproof_eq]
  simp [h]

/-- `SUBPROOF(n, D[n], true) = []` for `n > 0` ([RFC9162], Section 2.1.4.1). -/
@[simp, scoped grind =]
theorem consistencySubproof_self_true {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {leaves : List (List UInt8)} (hpos : 0 < leaves.length) :
    consistencySubproof H toBytes leaves.length leaves true = [] := by
  rw [consistencySubproof_eq]
  have hne : leaves.length ≠ 0 := by omega
  simp [hne]

/-- `SUBPROOF(n, D[n], false) = [MTH(D[n])]` for `n > 0` ([RFC9162], Section 2.1.4.1). -/
@[simp, scoped grind =]
theorem consistencySubproof_self_false {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {leaves : List (List UInt8)} (hpos : 0 < leaves.length) :
    consistencySubproof H toBytes leaves.length leaves false = [mth H toBytes leaves] := by
  rw [consistencySubproof_eq]
  have hne : leaves.length ≠ 0 := by omega
  simp [hne]

/-- Sharp logarithmic upper bound on RFC 9162 `SUBPROOF(first, leaves, complete)` digest count:
at most `Nat.log 2 (leaves.length - 1) + 2` digests (attained e.g. at `(first = 3, n = 7)`). -/
theorem length_consistencySubproof_le {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (first : ℕ) (leaves : List (List UInt8)) (complete : Bool) :
    (consistencySubproof H toBytes first leaves complete).length ≤
      Nat.log 2 (leaves.length - 1) + 2 := by
  induction hn : leaves.length using Nat.strong_induction_on
      generalizing first leaves complete with
  | ind n ih =>
    rw [consistencySubproof_eq]
    by_cases hbad : first = 0 ∨ leaves.length < first
    · simp [hbad]
    · simp only [hbad, ↓reduceIte]
      by_cases heq : first = leaves.length
      · simp only [heq, ↓reduceIte]
        cases complete <;> simp
      · simp only [heq, ↓reduceIte]
        have h2 : 2 ≤ n := by omega
        set k := largestPowerOfTwoLt leaves.length
        have hk_eq : k = 2 ^ Nat.log 2 (n - 1) := by
          simpa only [k, hn] using largestPowerOfTwoLt_eq_two_pow_log h2
        have hk_pos : 0 < k := by
          simpa only [k, hn] using largestPowerOfTwoLt_pos h2
        have hk_lt : k < n := by
          simpa only [k, hn] using largestPowerOfTwoLt_lt (by omega : 1 ≤ n)
        have h2k : n ≤ 2 * k := by
          simpa only [k, hn] using le_two_mul_largestPowerOfTwoLt h2
        by_cases hmk : first ≤ k
        · simp only [hmk, ↓reduceIte, List.length_append, List.length_singleton]
          have hlen_l : (leaves.take k).length = k := by rw [List.length_take, hn]; omega
          by_cases hk1 : k = 1
          · have hfeq : first = (leaves.take k).length := by omega
            have hpos_l : 0 < (leaves.take k).length := by omega
            cases complete
            · rw [hfeq, consistencySubproof_self_false H toBytes hpos_l]; simp
            · rw [hfeq, consistencySubproof_self_true H toBytes hpos_l]; simp
          · have hrec := ih k hk_lt first (leaves.take k) complete hlen_l
            have hlt : k - 1 < 2 ^ Nat.log 2 (n - 1) := by omega
            have hlog := Nat.log_lt_of_lt_pow (by omega : k - 1 ≠ 0) hlt
            omega
        · simp only [hmk, ↓reduceIte, List.length_append, List.length_singleton]
          have hlen_r : (leaves.drop k).length = n - k := by rw [List.length_drop, hn]
          by_cases hr1 : n - k = 1
          · have hf1 : first - k = 1 := by omega
            rw [hf1, ← hr1, ← hlen_r, consistencySubproof_eq]
            simp [hlen_r, hr1]
          · have hrec := ih (n - k) (by omega) (first - k) (leaves.drop k) false hlen_r
            have hlt : n - k - 1 < 2 ^ Nat.log 2 (n - 1) := by omega
            have hlog := Nat.log_lt_of_lt_pow (by omega : n - k - 1 ≠ 0) hlt
            omega

scoped grind_pattern length_consistencySubproof_le =>
  consistencySubproof H toBytes first leaves complete

/-! ### Append-only consistency transitivity -/

/-- **Honest append-only consistency transitivity**: if `L₁ <+: L₂` and `L₂ <+: L₃` with
`0 < L₁.length`, then `L₁ <+: L₃` and `consistencyProof H toBytes L₃ L₁.length` verifies
`mth L₁` against `mth L₃` whenever `H`-outputs have fixed serialized byte length. -/
theorem verifyConsistency_trans_of_prefix {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (hlen : ∃ ℓ, ∀ x, (toBytes (H x)).length = ℓ)
    {L₁ L₂ L₃ : List (List UInt8)} (hpos : 0 < L₁.length)
    (h12 : L₁ <+: L₂) (h23 : L₂ <+: L₃) :
    L₁ <+: L₃ ∧
      verifyConsistency H toBytes L₁.length L₃.length
        (mth H toBytes L₁) (mth H toBytes L₃) (consistencyProof H toBytes L₃ L₁.length) = true := by
  have h13 : L₁ <+: L₃ := h12.trans h23
  refine ⟨h13, ?_⟩
  obtain ⟨t, ht⟩ := h13
  have htake : L₃.take L₁.length = L₁ := by rw [← ht, List.take_left]
  have hle : L₁.length ≤ L₃.length := by rw [← ht, List.length_append]; omega
  simpa only [htake] using verifyConsistency_consistencyProof H toBytes hlen L₃ hpos hle

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from a
transitivity violation where `verifyConsistency` accepts `(L₁, L₂, p₁₂)` and `(L₂, L₃, p₂₃)` while
`L₁` is not a prefix of `L₃`. -/
@[expose] def extractTransitivityCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ L₃ : List (List UInt8)) (p₁₂ p₂₃ : List D) :
    Option (List UInt8 × List UInt8) :=
  if L₁ ≠ L₂.take L₁.length then
    extractConsistencyCollision H toBytes L₁ L₂ p₁₂
  else
    extractConsistencyCollision H toBytes L₂ L₃ p₂₃

/-- **Soundness of append-only consistency transitivity**: if `verifyConsistency` accepts both
`(L₁, L₂, p₁₂)` and `(L₂, L₃, p₂₃)` while `L₁ ≠ L₃.take L₁.length`, then
`extractTransitivityCollision` explicitly constructs an `H`-collision. -/
theorem extractTransitivityCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ L₃ : List (List UInt8)} {p₁₂ p₂₃ : List D}
    (h12 : verifyConsistency H toBytes L₁.length L₂.length
      (mth H toBytes L₁) (mth H toBytes L₂) p₁₂ = true)
    (h23 : verifyConsistency H toBytes L₂.length L₃.length
      (mth H toBytes L₂) (mth H toBytes L₃) p₂₃ = true)
    (hne : L₁ ≠ L₃.take L₁.length) :
    ∃ u v, extractTransitivityCollision H toBytes L₁ L₂ L₃ p₁₂ p₂₃ = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  have hle12 : L₁.length ≤ L₂.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₂.length < L₁.length)] at h12
  unfold extractTransitivityCollision
  by_cases hpre12 : L₁ ≠ L₂.take L₁.length
  · rw [ite_eq_left hpre12]
    exact extractConsistencyCollision_spec hpair h12 hpre12
  · rw [ite_eq_right hpre12]
    have heq12 : L₁ = L₂.take L₁.length := not_not.mp hpre12
    have hpre23 : L₂ ≠ L₃.take L₂.length := fun heq23 => hne (by
      conv_lhs => rw [heq12, heq23, List.take_take, Nat.min_eq_left hle12])
    exact extractConsistencyCollision_spec hpair h23 hpre23

/-- **Deterministic RFC 9162 transitivity dichotomy**: whenever `verifyConsistency` accepts
`(L₁, L₂, p₁₂)` and `(L₂, L₃, p₂₃)` (under `DigestPairInjective` and fixed digest byte length),
either `L₁ <+: L₃` and `consistencyProof H toBytes L₃ L₁.length` verifies `(L₁, L₃)`, or
`extractTransitivityCollision` produces an explicit `H`-collision. -/
theorem ct_consistency_transitivity_or_collision {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    (hlen : ∃ ℓ, ∀ x, (toBytes (H x)).length = ℓ)
    {L₁ L₂ L₃ : List (List UInt8)} {p₁₂ p₂₃ : List D}
    (h12 : verifyConsistency H toBytes L₁.length L₂.length
      (mth H toBytes L₁) (mth H toBytes L₂) p₁₂ = true)
    (h23 : verifyConsistency H toBytes L₂.length L₃.length
      (mth H toBytes L₂) (mth H toBytes L₃) p₂₃ = true) :
    (L₁ <+: L₃ ∧ verifyConsistency H toBytes L₁.length L₃.length
      (mth H toBytes L₁) (mth H toBytes L₃) (consistencyProof H toBytes L₃ L₁.length) = true) ∨
    (∃ u v, extractTransitivityCollision H toBytes L₁ L₂ L₃ p₁₂ p₂₃ = some (u, v) ∧
      u ≠ v ∧ H u = H v) := by
  have hpos1 : 0 < L₁.length := by
    by_contra h0
    have hz : L₁.length = 0 := by omega
    rw [hz, verifyConsistency_zero_left] at h12
    simp at h12
  have hle12 : L₁.length ≤ L₂.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₂.length < L₁.length)] at h12
  have hle23 : L₂.length ≤ L₃.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₃.length < L₂.length)] at h23
  by_cases h13 : L₁ = L₃.take L₁.length
  · left
    refine ⟨h13 ▸ List.take_prefix L₁.length L₃, ?_⟩
    simpa only [← h13] using
      verifyConsistency_consistencyProof H toBytes hlen L₃ hpos1 (hle12.trans hle23)
  · right
    exact extractTransitivityCollision_spec hpair h12 h23 h13

/-! ### Probabilistic game and CRHF reduction for known-snapshot CT consistency transitivity -/

/-- Output of a known-snapshot RFC 9162 consistency-transitivity adversary: three full log
snapshots `firstLeaves`, `middleLeaves`, `thirdLeaves`, and two claimed consistency proofs
`proof₁₂`, `proof₂₃`. -/
@[ext]
structure CTSnapshotTransitivityOutput (D : Type) where
  /-- Earliest log snapshot `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Intermediate log snapshot `L₂`. -/
  middleLeaves : List (List UInt8)
  /-- Latest log snapshot `L₃`. -/
  thirdLeaves : List (List UInt8)
  /-- Claimed consistency proof from `L₁` to `L₂`. -/
  proof₁₂ : List D
  /-- Claimed consistency proof from `L₂` to `L₃`. -/
  proof₂₃ : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `CTSnapshotTransitivityOutput D`: framed logs `L₁, L₂, L₃` and consistency proofs
`proof₁₂, proof₂₃`. -/
enc_structure encCTSnapshotTransitivityOutput (D : Type) (encD : D ↪ List Bool) :
    CTSnapshotTransitivityOutput D where
  firstLeaves : (encList encUInt8List), middleLeaves : (encList encUInt8List),
  thirdLeaves : (encList encUInt8List), proof₁₂ : (encList encD), proof₂₃ : (encList encD)

/-- A known-snapshot CT consistency-transitivity adversary receives `(n, d)` and outputs a
`CTSnapshotTransitivityOutput (Digest d)`. -/
abbrev CTSnapshotTransitivityBreaker (Param : Type) (Digest : Param → Type) :=
  (n : ℕ) → (d : Param) → ProbComp (CTSnapshotTransitivityOutput (Digest d))

/-- Winning condition for the known-snapshot CT consistency-transitivity game: `verifyConsistency`
accepts both `(L₁, L₂, proof₁₂)` and `(L₂, L₃, proof₂₃)` against their honest `mth` roots, yet
`L₁` is not a prefix of `L₃`. -/
@[expose] def isCTSnapshotTransitivityBreak {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : CTSnapshotTransitivityOutput D) : Bool :=
  decide (out.firstLeaves ≠ out.thirdLeaves.take out.firstLeaves.length) &&
    verifyConsistency H toBytes out.firstLeaves.length out.middleLeaves.length
      (mth H toBytes out.firstLeaves) (mth H toBytes out.middleLeaves) out.proof₁₂ &&
    verifyConsistency H toBytes out.middleLeaves.length out.thirdLeaves.length
      (mth H toBytes out.middleLeaves) (mth H toBytes out.thirdLeaves) out.proof₂₃

/-- Propositional characterization of `isCTSnapshotTransitivityBreak`. -/
@[simp, scoped grind =]
theorem isCTSnapshotTransitivityBreak_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : CTSnapshotTransitivityOutput D} :
    isCTSnapshotTransitivityBreak H toBytes out = true ↔
      out.firstLeaves ≠ out.thirdLeaves.take out.firstLeaves.length ∧
      verifyConsistency H toBytes out.firstLeaves.length out.middleLeaves.length
        (mth H toBytes out.firstLeaves) (mth H toBytes out.middleLeaves) out.proof₁₂ = true ∧
      verifyConsistency H toBytes out.middleLeaves.length out.thirdLeaves.length
        (mth H toBytes out.middleLeaves) (mth H toBytes out.thirdLeaves) out.proof₂₃ = true := by
  simp only [isCTSnapshotTransitivityBreak, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Known-snapshot CT append-only consistency transitivity game**: draw `d ← setup n`, run
`adversary n d`, and accept when its output satisfies `isCTSnapshotTransitivityBreak` under
`fun xs => H d (encUInt8List xs)`. -/
@[expose] noncomputable def ctSnapshotTransitivityGame {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : CTSnapshotTransitivityBreaker Param Digest) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isCTSnapshotTransitivityBreak (fun xs => H d (encUInt8List xs)) (toBytes d) out

/-- Asymptotic known-snapshot append-only consistency transitivity of RFC 9162 CT v2 logs for a
parameter-indexed digest family `Digest : Param → Type`: every uniform strict PPT
`CTSnapshotTransitivityBreaker` wins `ctSnapshotTransitivityGame` with negligible probability. -/
abbrev CTSnapshotTransitivitySound {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8) : Prop :=
  Game.Indistinguishable
    (ctSnapshotTransitivityGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam)
        (Cslib.Encoding.encSigma encParam fun d =>
          encCTSnapshotTransitivityOutput (Digest d) (encDigest d))
        (fun p => Sigma.mk p.2 <$> adversary p.1 p.2))

/-- Explicit collision-finding reduction from a `CTSnapshotTransitivityBreaker`: run
`adversary n d`, serialize digests via `toBytes d`, and invoke `extractTransitivityCollision`. -/
def ctSnapshotTransitivityBreakerToCollisionFinder {Param : Type} {Digest : Param → Type}
    (H : (d : Param) → List Bool → Digest d) (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : CTSnapshotTransitivityBreaker Param Digest) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractTransitivityCollision
      (fun xs => toBytes d (H d (encUInt8List xs))) id
      out.firstLeaves out.middleLeaves out.thirdLeaves
      (out.proof₁₂.map (toBytes d)) (out.proof₂₃.map (toBytes d)))

/-! ### Private `TLog` `toBytes`-transport and extractor-equivariance helpers -/

private theorem mth_toBytes {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) :
    mth (fun xs => toBytes (H xs)) id leaves = toBytes (mth H toBytes leaves) := by
  induction hn : leaves.length using Nat.strong_induction_on generalizing leaves with
  | ind n ih =>
    match leaves with
    | [] => simp [mth_nil]
    | [x] => simp [mth_singleton, leafHash, leafHashInput]
    | x :: y :: rest =>
      have h2 : 2 ≤ (x :: y :: rest).length := by simp
      rw [mth_of_two_le _ _ h2, mth_of_two_le _ _ h2]
      have hlt₁ := length_take_largestPowerOfTwoLt_lt (l := x :: y :: rest) (by omega)
      have hlt₂ := length_drop_largestPowerOfTwoLt_lt (l := x :: y :: rest) h2
      rw [ih _ (hn ▸ hlt₁) _ rfl, ih _ (hn ▸ hlt₂) _ rfl]
      rfl

private theorem foldConsistency_toBytes {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fn sn : ℕ) (fr sr : D) (proof : List D) :
    foldConsistency (fun xs => toBytes (H xs)) id fn sn (toBytes fr) (toBytes sr)
        (proof.map toBytes) =
      (foldConsistency H toBytes fn sn fr sr proof).map (Prod.map toBytes toBytes) := by
  induction proof generalizing fn sn fr sr with
  | nil =>
    simp only [List.map_nil, foldConsistency]
    split_ifs <;> rfl
  | cons c rest ih =>
    simp only [List.map_cons, foldConsistency]
    split_ifs
    · rfl
    · exact ih _ _ _ _
    · exact ih _ _ _ _

private theorem foldInclusion_toBytes {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (fn sn : ℕ) (r : D) (proof : List D) :
    foldInclusion (fun xs => toBytes (H xs)) id fn sn (toBytes r) (proof.map toBytes) =
      (foldInclusion H toBytes fn sn r proof).map toBytes := by
  rw [foldInclusion_eq_map_snd_foldConsistency (fr := toBytes r),
    foldInclusion_eq_map_snd_foldConsistency (fr := r),
    foldConsistency_toBytes, Option.map_map, Option.map_map]
  rfl

private theorem evalConsistency_toBytes {D : Type*} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (first second : ℕ) (complete : Bool)
    (firstRoot : D) (proof : List D) :
    evalConsistency (fun xs => toBytes (H xs)) id first second complete
        (toBytes firstRoot) (proof.map toBytes) =
      (evalConsistency H toBytes first second complete firstRoot proof).map
        (Prod.map toBytes toBytes) := by
  unfold evalConsistency
  split_ifs
  · rfl
  · cases proof <;> rfl
  · rcases proof with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  · exact foldConsistency_toBytes H toBytes _ _ firstRoot firstRoot proof
  · cases proof with
    | nil => rfl
    | cons c rest => exact foldConsistency_toBytes H toBytes _ _ c c rest

private theorem extractMthCollision_toBytes {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (L₁ L₂ : List (List UInt8)) :
    extractMthCollision (fun xs => toBytes (H xs)) id L₁ L₂ =
      extractMthCollision H toBytes L₁ L₂ := by
  have hmthIn : ∀ L, mthInput (fun xs => toBytes (H xs)) id L = mthInput H toBytes L := by
    rintro (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> simp [mthInput, mth_toBytes, nodeHashInput]
  induction hn : L₁.length using Nat.strong_induction_on generalizing L₁ L₂ with
  | ind n ih =>
    rw [extractMthCollision_eq, extractMthCollision_eq]
    simp only [mth_toBytes, hinj.ne_iff, hmthIn]
    split_ifs <;> try rfl
    match L₁, L₂ with
    | _ :: _ :: _, _ :: _ :: _ =>
      dsimp only
      split_ifs
      · exact ih _ (hn ▸ length_take_largestPowerOfTwoLt_lt (by simp)) _ _ rfl
      · exact ih _ (hn ▸ length_drop_largestPowerOfTwoLt_lt (by simp)) _ _ rfl
    | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] => rfl

private theorem extractInclusionCollision_toBytes {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (leaves : List (List UInt8)) (index : ℕ) (leaf' : List UInt8) (proof : List D) :
    extractInclusionCollision (fun xs => toBytes (H xs)) id leaves index leaf'
        (proof.map toBytes) =
      extractInclusionCollision H toBytes leaves index leaf' proof := by
  induction hn : leaves.length using Nat.strong_induction_on generalizing leaves index proof with
  | ind n ih =>
    rw [extractInclusionCollision_eq, extractInclusionCollision_eq]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    match leaves with
    | [] => rfl
    | [x] => exact ite_congr (by simp only [leafHash, hinj.eq_iff]) (fun _ => rfl) (fun _ => rfl)
    | x :: y :: rest =>
      dsimp only
      rw [← List.map_reverse]
      cases proof.reverse with
      | nil => rfl
      | cons sib revRest =>
        simp only [List.map_cons, ← List.map_reverse, mth_toBytes, nodeHashInput, id_eq]
        refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
        · rw [show leafHash (fun xs => toBytes (H xs)) leaf' = toBytes (leafHash H leaf') from rfl,
            foldInclusion_toBytes]
          cases foldInclusion H toBytes index (largestPowerOfTwoLt (x :: y :: rest).length - 1)
              (leafHash H leaf') revRest.reverse
          · rfl
          · simp only [Option.map_some, hinj.eq_iff]
            exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))
              (fun _ => ih _ (hn ▸ length_take_largestPowerOfTwoLt_lt (by simp)) _ _ _ rfl)
        · rw [show leafHash (fun xs => toBytes (H xs)) leaf' = toBytes (leafHash H leaf') from rfl,
            foldInclusion_toBytes]
          cases foldInclusion H toBytes (index - largestPowerOfTwoLt (x :: y :: rest).length)
              ((x :: y :: rest).length - largestPowerOfTwoLt (x :: y :: rest).length - 1)
              (leafHash H leaf') revRest.reverse
          · rfl
          · simp only [Option.map_some, hinj.eq_iff]
            exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))
              (fun _ => ih _ (hn ▸ length_drop_largestPowerOfTwoLt_lt (by simp)) _ _ _ rfl)

private theorem extractConsistencySubproofCollision_toBytes {D : Type*} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (first : ℕ) (leaves : List (List UInt8)) (complete : Bool)
    (firstRoot : D) (proof : List D) :
    extractConsistencySubproofCollision (fun xs => toBytes (H xs)) id first leaves complete
        (toBytes firstRoot) (proof.map toBytes) =
      extractConsistencySubproofCollision H toBytes first leaves complete firstRoot proof := by
  induction hn : leaves.length using Nat.strong_induction_on
      generalizing first leaves complete firstRoot proof with
  | ind n ih =>
    rw [extractConsistencySubproofCollision_eq, extractConsistencySubproofCollision_eq]
    refine ite_congr rfl (fun _ => rfl) fun hbad => ?_
    dsimp only
    rw [← List.map_reverse]
    cases proof.reverse with
    | nil => rfl
    | cons sib revRest =>
      simp only [List.map_cons, ← List.map_reverse, mth_toBytes, nodeHashInput, id_eq]
      refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
      · rw [evalConsistency_toBytes]
        cases evalConsistency H toBytes first (largestPowerOfTwoLt leaves.length) complete
            firstRoot revRest.reverse
        · rfl
        · simp only [Option.map_some, hinj.eq_iff]
          exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))
            (fun _ => ih _ (hn ▸ length_take_largestPowerOfTwoLt_lt (by omega)) _ _ _ _ _ rfl)
      · rw [evalConsistency_toBytes]
        cases evalConsistency H toBytes (first - largestPowerOfTwoLt leaves.length)
            (leaves.length - largestPowerOfTwoLt leaves.length) false firstRoot revRest.reverse
        · rfl
        · simp only [Option.map_some, hinj.eq_iff]
          exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))
            (fun _ => ih _ (hn ▸ length_drop_largestPowerOfTwoLt_lt (by omega)) _ _ _ _ _ rfl)

private theorem extractConsistencyCollision_toBytes {D : Type*} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (L₁ L₂ : List (List UInt8)) (proof : List D) :
    extractConsistencyCollision (fun xs => toBytes (H xs)) id L₁ L₂ (proof.map toBytes) =
      extractConsistencyCollision H toBytes L₁ L₂ proof := by
  simp only [extractConsistencyCollision_eq, mth_toBytes, hinj.eq_iff,
    extractConsistencyRootCollision_eq, extractMthCollision_toBytes hinj,
    extractConsistencySubproofCollision_toBytes hinj]

/-- **Zero-loss known-snapshot CT consistency-transitivity reduction**: for every security
parameter `n` and adversary, the transitivity-breaking probability is at most the `collisionGameFor`
probability of `ctSnapshotTransitivityBreakerToCollisionFinder`. -/
theorem succProbability_ctSnapshotTransitivityGame_le_collisionGameFor
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (adversary : CTSnapshotTransitivityBreaker Param Digest) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (ctSnapshotTransitivityGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor setup H valid
        (ctSnapshotTransitivityBreakerToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [ctSnapshotTransitivityGame, collisionGameFor, Game.withSetup, collisionExperiment,
    ctSnapshotTransitivityBreakerToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isCTSnapshotTransitivityBreak (fun xs => H d (encUInt8List xs)) (toBytes d) out
  · simp
  · obtain ⟨hne, h12, h23⟩ := isCTSnapshotTransitivityBreak_eq_true_iff.mp hwin
    obtain ⟨u, v, hcol, huv, hHeq⟩ := extractTransitivityCollision_spec (hpair d) h12 h23 hne
    have hcol' : extractTransitivityCollision (fun xs => toBytes d (H d (encUInt8List xs))) id
        out.firstLeaves out.middleLeaves out.thirdLeaves
        (out.proof₁₂.map (toBytes d)) (out.proof₂₃.map (toBytes d)) = some (u, v) := by
      simpa only [extractTransitivityCollision,
        extractConsistencyCollision_toBytes (injective_toBytes_of_digestPairInjective (hpair d))]
        using hcol
    simp [hcol', unwrapCollisionPair, isCollisionFor, hvalid d hd,
      encUInt8List.injective.ne huv, hHeq]

private theorem ctSnapshotTransitivityView_polyTime {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool) :
    ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, CTSnapshotTransitivityOutput (Digest d)) =>
        (q.2.1, (⟨q.2.2.firstLeaves, q.2.2.middleLeaves, q.2.2.thirdLeaves,
          q.2.2.proof₁₂.map (encDigest q.2.1),
          q.2.2.proof₂₃.map (encDigest q.2.1)⟩ : CTSnapshotTransitivityOutput (List Bool))))
      (encProd (encProd encUnary encParam) (Cslib.Encoding.encSigma encParam fun d =>
        encCTSnapshotTransitivityOutput (Digest d) (encDigest d)))
      (encProd encParam (encCTSnapshotTransitivityOutput (List Bool) encBits)) :=
  (ComputableInPolyTime.snd _ _).of_enc_eq fun q => by
    simp only [Cslib.Encoding.encSigma_apply, encProd_apply, encCTSnapshotTransitivityOutput_apply,
      encCTSnapshotTransitivityOutputFields, encList_eq_encList_bits_map (encDigest q.2.1)]

/-- **PPT efficiency witness for `ctSnapshotTransitivityBreakerToCollisionFinder`**: uniform strict
PPT whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_ctSnapshotTransitivityBreakerToCollisionFinder {Param : Type}
    {Digest : Param → Type}
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {H : (d : Param) → List Bool → Digest d} {toBytes : (d : Param) → Digest d → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {adversary : CTSnapshotTransitivityBreaker Param Digest}
    (hAdv : IsPPTOn (encProd encUnary encParam)
      (Cslib.Encoding.encSigma encParam fun d =>
        encCTSnapshotTransitivityOutput (Digest d) (encDigest d))
      (fun p => Sigma.mk p.2 <$> adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ctSnapshotTransitivityBreakerToCollisionFinder H toBytes adversary p.1 p.2) := by
  have hview := ctSnapshotTransitivityView_polyTime encParam encDigest
  have hL₁ := encCTSnapshotTransitivityOutput_firstLeaves_polyTime (List Bool) encBits hview.snd'
  have hL₂ := encCTSnapshotTransitivityOutput_middleLeaves_polyTime (List Bool) encBits hview.snd'
  have hL₃ := encCTSnapshotTransitivityOutput_thirdLeaves_polyTime (List Bool) encBits hview.snd'
  have hHBytes :=
    computableInPolyTime_depDigest_toBytes htoBytes (.fst encParam encBits) hH fun _ => rfl
  have hDlenBytes := exists_poly_length_depToBytes_hash hDlen htoBytes
  have _ := computableInPolyTime_extractConsistencyCollision hHBytes hDlenBytes .id' hview.fst'
    hL₁ hL₂ (computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
      (encCTSnapshotTransitivityOutput_proof₁₂_polyTime _ _ hview.snd') fun _ => rfl)
  have _ := computableInPolyTime_extractConsistencyCollision hHBytes hDlenBytes .id' hview.fst'
    hL₂ hL₃ (computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
      (encCTSnapshotTransitivityOutput_proof₂₃_polyTime _ _ hview.snd') fun _ => rfl)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, CTSnapshotTransitivityOutput (Digest d)) =>
        unwrapCollisionPair (extractTransitivityCollision
          (byteHash (fun d x => toBytes d (H d x)) q.2.1) id
          q.2.2.firstLeaves q.2.2.middleLeaves q.2.2.thirdLeaves
          (q.2.2.proof₁₂.map (toBytes q.2.1)) (q.2.2.proof₂₃.map (toBytes q.2.1))))
      (encProd (encProd encUnary encParam) (Cslib.Encoding.encSigma encParam fun d =>
        encCTSnapshotTransitivityOutput (Digest d) (encDigest d)))
      (encProd encBits encBits) :=
    computableInPolyTime_unwrapCollisionPair.comp (by realize_ppt [extractTransitivityCollision])
  exact (hAdv.map_pair hstep).congr fun p => by
    simp only [ctSnapshotTransitivityBreakerToCollisionFinder, pmf_norm]
    rfl

/-- **Asymptotic known-snapshot CT consistency transitivity from collision resistance**: if `H` is
`CollisionResistantForOn` for a parameter-indexed digest family `Digest : Param → Type` under
`setup` on a domain eventually containing all byte-aligned inputs, `H` and `toBytes` are
polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d)` holds for all `d`, then
known-snapshot RFC 9162 consistency proofs are asymptotically transitive
(`CTSnapshotTransitivitySound`). -/
theorem ctSnapshotTransitivitySound_of_collisionResistantForOn {Param : Type}
    {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {setup : ℕ → PMF Param} {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    CTSnapshotTransitivitySound encParam encDigest setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (ctSnapshotTransitivityBreakerToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_ctSnapshotTransitivityBreakerToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_ctSnapshotTransitivityGame_le_collisionGameFor setup H toBytes valid
        hpair adversary n hn

/-! ### Leaf-level non-equivocation across consistent CT snapshots -/

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from two
snapshots `(L₁, L₂)` linked by a verifying consistency proof `consProof` together with verifying
inclusion proofs `incProof₁`, `incProof₂` opening index `index < L₁.length` to distinct leaves
`leaf₁ ≠ leaf₂`. -/
def extractLeafEquivocationCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) (index : ℕ)
    (leaf₁ leaf₂ : List UInt8) (consProof incProof₁ incProof₂ : List D) :
    Option (List UInt8 × List UInt8) :=
  if leaf₁ ≠ L₁.getD index [] then
    extractInclusionCollision H toBytes L₁ index leaf₁ incProof₁
  else if leaf₂ ≠ L₂.getD index [] then
    extractInclusionCollision H toBytes L₂ index leaf₂ incProof₂
  else
    extractConsistencyCollision H toBytes L₁ L₂ consProof

/-- **Soundness of CT leaf-level non-equivocation**: whenever two trees `L₁`, `L₂` carry a valid
`SUBPROOF` consistency proof and open the same position `index < L₁.length` to differing leaves
`leaf₁ ≠ leaf₂`, `extractLeafEquivocationCollision` explicitly constructs an `H`-collision. -/
theorem extractLeafEquivocationCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ : List (List UInt8)} {index : ℕ} {leaf₁ leaf₂ : List UInt8}
    {consProof incProof₁ incProof₂ : List D}
    (hi₁ : index < L₁.length) (hne : leaf₁ ≠ leaf₂)
    (hcons : verifyConsistency H toBytes L₁.length L₂.length
      (mth H toBytes L₁) (mth H toBytes L₂) consProof = true)
    (hinc₁ : verifyInclusion H toBytes index L₁.length leaf₁ incProof₁ (mth H toBytes L₁) = true)
    (hinc₂ : verifyInclusion H toBytes index L₂.length leaf₂ incProof₂ (mth H toBytes L₂) = true) :
    ∃ u v, extractLeafEquivocationCollision H toBytes L₁ L₂ index leaf₁ leaf₂
        consProof incProof₁ incProof₂ = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  have hle : L₁.length ≤ L₂.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₂.length < L₁.length)] at hcons
  have hi₂ : index < L₂.length := lt_of_lt_of_le hi₁ hle
  unfold extractLeafEquivocationCollision
  rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]
  by_cases h1 : leaf₁ ≠ L₁[index]
  · rw [ite_eq_left h1]
    exact extractInclusionCollision_spec hpair hi₁ hinc₁ h1
  · rw [ite_eq_right h1]
    by_cases h2 : leaf₂ ≠ L₂[index]
    · rw [ite_eq_left h2]
      exact extractInclusionCollision_spec hpair hi₂ hinc₂ h2
    · rw [ite_eq_right h2]
      have hne_pre : L₁ ≠ L₂.take L₁.length := fun heq => by
        have hget : L₁.getD index [] = (L₂.take L₁.length).getD index [] :=
          congrArg (fun l => l.getD index []) heq
        rw [List.getD_eq_getElem _ _ hi₁,
          List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take] at hget
        exact hne ((not_not.mp h1).trans (hget.trans (not_not.mp h2).symm))
      exact extractConsistencyCollision_spec hpair hcons hne_pre

/-- Output of a known-snapshot CT leaf-level equivocation adversary: two full snapshots
`firstLeaves`, `secondLeaves`, a target position `index`, two claimed distinct leaves `leaf₁`,
`leaf₂`, a consistency proof, and two inclusion proofs. -/
@[ext]
structure CTSnapshotLeafEquivocationOutput (D : Type) where
  /-- Earlier log snapshot `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Later log snapshot `L₂`. -/
  secondLeaves : List (List UInt8)
  /-- Target leaf index (encoded in unary). -/
  index : ℕ
  /-- Claimed leaf at `index` in `L₁`. -/
  leaf₁ : List UInt8
  /-- Claimed distinct leaf at `index` in `L₂`. -/
  leaf₂ : List UInt8
  /-- Claimed RFC 9162 consistency proof between `L₁` and `L₂`. -/
  consProof : List D
  /-- Claimed inclusion proof for `leaf₁` in `L₁`. -/
  incProof₁ : List D
  /-- Claimed inclusion proof for `leaf₂` in `L₂`. -/
  incProof₂ : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `CTSnapshotLeafEquivocationOutput D`. -/
enc_structure encCTSnapshotLeafEquivocationOutput (D : Type) (encD : D ↪ List Bool) :
    CTSnapshotLeafEquivocationOutput D where
  firstLeaves : (encList encUInt8List), secondLeaves : (encList encUInt8List),
  index : encUnary, leaf₁ : encUInt8List, leaf₂ : encUInt8List,
  consProof : (encList encD), incProof₁ : (encList encD), incProof₂ : (encList encD)

/-- A known-snapshot CT leaf-equivocation adversary receives `(n, d)` and outputs a
`CTSnapshotLeafEquivocationOutput (Digest d)`. -/
abbrev CTSnapshotLeafEquivocator (Param : Type) (Digest : Param → Type) :=
  (n : ℕ) → (d : Param) → ProbComp (CTSnapshotLeafEquivocationOutput (Digest d))

/-- Winning condition for the known-snapshot CT leaf-level non-equivocation game:
`index < firstLeaves.length`, `leaf₁ ≠ leaf₂`, `verifyConsistency` accepts
`(firstLeaves, secondLeaves, consProof)` against honest `mth` roots, and `verifyInclusion` accepts
both `(index, leaf₁, incProof₁)` against `mth firstLeaves` and `(index, leaf₂, incProof₂)` against
`mth secondLeaves`. -/
@[expose] def isCTSnapshotLeafEquivocation {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : CTSnapshotLeafEquivocationOutput D) : Bool :=
  decide (out.index < out.firstLeaves.length ∧ out.leaf₁ ≠ out.leaf₂) &&
    verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
      (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.consProof &&
    verifyInclusion H toBytes out.index out.firstLeaves.length out.leaf₁ out.incProof₁
      (mth H toBytes out.firstLeaves) &&
    verifyInclusion H toBytes out.index out.secondLeaves.length out.leaf₂ out.incProof₂
      (mth H toBytes out.secondLeaves)

/-- Propositional characterization of `isCTSnapshotLeafEquivocation`. -/
@[simp, scoped grind =]
theorem isCTSnapshotLeafEquivocation_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : CTSnapshotLeafEquivocationOutput D} :
    isCTSnapshotLeafEquivocation H toBytes out = true ↔
      out.index < out.firstLeaves.length ∧ out.leaf₁ ≠ out.leaf₂ ∧
      verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
        (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.consProof = true ∧
      verifyInclusion H toBytes out.index out.firstLeaves.length out.leaf₁ out.incProof₁
        (mth H toBytes out.firstLeaves) = true ∧
      verifyInclusion H toBytes out.index out.secondLeaves.length out.leaf₂ out.incProof₂
        (mth H toBytes out.secondLeaves) = true := by
  simp only [isCTSnapshotLeafEquivocation, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Known-snapshot CT leaf-level non-equivocation game**: draw `d ← setup n`, run
`adversary n d`, and accept when its output satisfies `isCTSnapshotLeafEquivocation` under
`fun xs => H d (encUInt8List xs)`. -/
@[expose] noncomputable def ctSnapshotLeafEquivocationGame {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : CTSnapshotLeafEquivocator Param Digest) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isCTSnapshotLeafEquivocation (fun xs => H d (encUInt8List xs)) (toBytes d) out

/-- Asymptotic known-snapshot leaf-level non-equivocation of RFC 9162 CT v2 logs for a
parameter-indexed digest family `Digest : Param → Type`: every uniform strict PPT
`CTSnapshotLeafEquivocator` wins `ctSnapshotLeafEquivocationGame` with negligible probability. -/
abbrev CTSnapshotLeafEquivocationFree {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8) : Prop :=
  Game.Indistinguishable
    (ctSnapshotLeafEquivocationGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam)
        (Cslib.Encoding.encSigma encParam fun d =>
          encCTSnapshotLeafEquivocationOutput (Digest d) (encDigest d))
        (fun p => Sigma.mk p.2 <$> adversary p.1 p.2))

/-- Explicit collision-finding reduction from a `CTSnapshotLeafEquivocator`: run `adversary n d`,
serialize digests via `toBytes d`, and invoke `extractLeafEquivocationCollision`. -/
def ctSnapshotLeafEquivocatorToCollisionFinder {Param : Type} {Digest : Param → Type}
    (H : (d : Param) → List Bool → Digest d) (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : CTSnapshotLeafEquivocator Param Digest) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractLeafEquivocationCollision
      (fun xs => toBytes d (H d (encUInt8List xs))) id
      out.firstLeaves out.secondLeaves out.index out.leaf₁ out.leaf₂
      (out.consProof.map (toBytes d)) (out.incProof₁.map (toBytes d))
      (out.incProof₂.map (toBytes d)))

/-- **Zero-loss known-snapshot CT leaf-level non-equivocation reduction**: for every security
parameter `n` and adversary, the snapshot leaf-equivocation probability is at most the
`collisionGameFor` probability of `ctSnapshotLeafEquivocatorToCollisionFinder`. -/
theorem succProbability_ctSnapshotLeafEquivocationGame_le_collisionGameFor
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (adversary : CTSnapshotLeafEquivocator Param Digest) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (ctSnapshotLeafEquivocationGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor setup H valid
        (ctSnapshotLeafEquivocatorToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [ctSnapshotLeafEquivocationGame, collisionGameFor, Game.withSetup, collisionExperiment,
    ctSnapshotLeafEquivocatorToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isCTSnapshotLeafEquivocation (fun xs => H d (encUInt8List xs)) (toBytes d) out
  · simp
  · obtain ⟨hi, hne, hcons, hinc₁, hinc₂⟩ := isCTSnapshotLeafEquivocation_eq_true_iff.mp hwin
    obtain ⟨u, v, hcol, huv, hHeq⟩ :=
      extractLeafEquivocationCollision_spec (hpair d) hi hne hcons hinc₁ hinc₂
    have hinj := injective_toBytes_of_digestPairInjective (hpair d)
    have hcol' : extractLeafEquivocationCollision (fun xs => toBytes d (H d (encUInt8List xs))) id
        out.firstLeaves out.secondLeaves out.index out.leaf₁ out.leaf₂
        (out.consProof.map (toBytes d)) (out.incProof₁.map (toBytes d))
        (out.incProof₂.map (toBytes d)) = some (u, v) := by
      simpa only [extractLeafEquivocationCollision, extractInclusionCollision_toBytes hinj,
        extractConsistencyCollision_toBytes hinj] using hcol
    simp [hcol', unwrapCollisionPair, isCollisionFor, hvalid d hd,
      encUInt8List.injective.ne huv, hHeq]

private theorem ctSnapshotLeafEquivocationView_polyTime {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool) :
    ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, CTSnapshotLeafEquivocationOutput (Digest d)) =>
        (q.2.1, (⟨q.2.2.firstLeaves, q.2.2.secondLeaves, q.2.2.index, q.2.2.leaf₁, q.2.2.leaf₂,
          q.2.2.consProof.map (encDigest q.2.1), q.2.2.incProof₁.map (encDigest q.2.1),
          q.2.2.incProof₂.map (encDigest q.2.1)⟩ : CTSnapshotLeafEquivocationOutput (List Bool))))
      (encProd (encProd encUnary encParam) (Cslib.Encoding.encSigma encParam fun d =>
        encCTSnapshotLeafEquivocationOutput (Digest d) (encDigest d)))
      (encProd encParam (encCTSnapshotLeafEquivocationOutput (List Bool) encBits)) :=
  (ComputableInPolyTime.snd _ _).of_enc_eq fun q => by
    simp only [Cslib.Encoding.encSigma_apply, encProd_apply,
      encCTSnapshotLeafEquivocationOutput_apply, encCTSnapshotLeafEquivocationOutputFields,
      encList_eq_encList_bits_map (encDigest q.2.1)]

/-- **PPT efficiency witness for `ctSnapshotLeafEquivocatorToCollisionFinder`**: uniform strict PPT
whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_ctSnapshotLeafEquivocatorToCollisionFinder {Param : Type} {Digest : Param → Type}
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {H : (d : Param) → List Bool → Digest d} {toBytes : (d : Param) → Digest d → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {adversary : CTSnapshotLeafEquivocator Param Digest}
    (hAdv : IsPPTOn (encProd encUnary encParam)
      (Cslib.Encoding.encSigma encParam fun d =>
        encCTSnapshotLeafEquivocationOutput (Digest d) (encDigest d))
      (fun p => Sigma.mk p.2 <$> adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ctSnapshotLeafEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) := by
  have hview := ctSnapshotLeafEquivocationView_polyTime encParam encDigest
  have hDlenBytes := exists_poly_length_depToBytes_hash hDlen htoBytes
  have hHBytes :=
    computableInPolyTime_depDigest_toBytes htoBytes (.fst encParam encBits) hH fun _ => rfl
  have hL₁ :=
    encCTSnapshotLeafEquivocationOutput_firstLeaves_polyTime (List Bool) encBits hview.snd'
  have hL₂ :=
    encCTSnapshotLeafEquivocationOutput_secondLeaves_polyTime (List Bool) encBits hview.snd'
  have hidx := encCTSnapshotLeafEquivocationOutput_index_polyTime (List Bool) encBits hview.snd'
  have hlf₁ := encCTSnapshotLeafEquivocationOutput_leaf₁_polyTime (List Bool) encBits hview.snd'
  have hlf₂ := encCTSnapshotLeafEquivocationOutput_leaf₂_polyTime (List Bool) encBits hview.snd'
  have _ := computableInPolyTime_extractInclusionCollision hHBytes hDlenBytes .id' hview.fst'
    hL₁ hidx hlf₁ (computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
      (encCTSnapshotLeafEquivocationOutput_incProof₁_polyTime _ _ hview.snd') fun _ => rfl)
  have _ := computableInPolyTime_extractInclusionCollision hHBytes hDlenBytes .id' hview.fst'
    hL₂ hidx hlf₂ (computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
      (encCTSnapshotLeafEquivocationOutput_incProof₂_polyTime _ _ hview.snd') fun _ => rfl)
  have _ := computableInPolyTime_extractConsistencyCollision hHBytes hDlenBytes .id' hview.fst'
    hL₁ hL₂ (computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
      (encCTSnapshotLeafEquivocationOutput_consProof_polyTime _ _ hview.snd') fun _ => rfl)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, CTSnapshotLeafEquivocationOutput (Digest d)) =>
        unwrapCollisionPair (extractLeafEquivocationCollision
          (byteHash (fun d x => toBytes d (H d x)) q.2.1) id
          q.2.2.firstLeaves q.2.2.secondLeaves q.2.2.index q.2.2.leaf₁ q.2.2.leaf₂
          (q.2.2.consProof.map (toBytes q.2.1)) (q.2.2.incProof₁.map (toBytes q.2.1))
          (q.2.2.incProof₂.map (toBytes q.2.1))))
      (encProd (encProd encUnary encParam) (Cslib.Encoding.encSigma encParam fun d =>
        encCTSnapshotLeafEquivocationOutput (Digest d) (encDigest d)))
      (encProd encBits encBits) :=
    computableInPolyTime_unwrapCollisionPair.comp
      (by realize_ppt [extractLeafEquivocationCollision])
  exact (hAdv.map_pair hstep).congr fun p => by
    simp only [ctSnapshotLeafEquivocatorToCollisionFinder, pmf_norm]
    rfl

/-- **Asymptotic known-snapshot CT leaf-level non-equivocation from collision resistance**: if `H`
is `CollisionResistantForOn` for a parameter-indexed digest family `Digest : Param → Type` under
`setup` on a domain eventually containing all byte-aligned inputs, `H` and `toBytes` are
polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d)` holds for all `d`, then
known-snapshot RFC 9162 logs are asymptotically leaf-equivocation-free
(`CTSnapshotLeafEquivocationFree`). -/
theorem ctSnapshotLeafEquivocationFree_of_collisionResistantForOn {Param : Type}
    {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {setup : ℕ → PMF Param} {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    CTSnapshotLeafEquivocationFree encParam encDigest setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (ctSnapshotLeafEquivocatorToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_ctSnapshotLeafEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_ctSnapshotLeafEquivocationGame_le_collisionGameFor setup H toBytes valid
        hpair adversary n hn

/-! ### Untrusted-STH, binary-size RFC 9162 leaf-level non-equivocation -/

private theorem xor_size_sub_one_spec {a b : ℕ} (hlt : a < b) :
    let k := (a ^^^ b).size - 1
    a / 2 ^ (k + 1) = b / 2 ^ (k + 1) ∧ (a / 2 ^ k) % 2 = 0 ∧ (b / 2 ^ k) % 2 = 1 ∧
      a / 2 ^ k = b / 2 ^ k - 1 := by
  have hx0 : 0 < a ^^^ b := Nat.pos_of_ne_zero fun h => hlt.ne (Nat.eq_of_testBit_eq fun i => by
    have hi := congrArg (·.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all)
  have hspos : 0 < (a ^^^ b).size := Nat.size_pos.mpr hx0
  set k := (a ^^^ b).size - 1
  have hhi : a / 2 ^ (k + 1) = b / 2 ^ (k + 1) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have hlt2 : a ^^^ b < 2 ^ (i + (k + 1)) :=
      Nat.lt_of_not_le (mt Nat.lt_size.mpr (by omega))
    have hxor := Nat.testBit_lt_two_pow hlt2
    rw [Nat.testBit_xor] at hxor
    cases ha : a.testBit (i + (k + 1)) <;> cases hb : b.testBit (i + (k + 1)) <;> simp_all
  have hge : 2 ^ k ≤ a ^^^ b := Nat.lt_size.mp (by omega)
  have hlt1 : a ^^^ b < 2 ^ (k + 1) := Nat.lt_of_not_le (mt Nat.lt_size.mpr (by omega))
  have hdiv1 : (a ^^^ b) / 2 ^ k = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hge) (by simpa [Nat.pow_succ'] using hlt1)
  have hbit : (a ^^^ b).testBit k = true := by
    simp [Nat.testBit_eq_decide_div_mod_eq, hdiv1]
  rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hle : a / 2 ^ k ≤ b / 2 ^ k := Nat.div_le_div_right hlt.le
  have hhalf : a / 2 ^ k / 2 = b / 2 ^ k / 2 := by
    simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ] using hhi
  have hda := Nat.div_add_mod (a / 2 ^ k) 2
  have hdb := Nat.div_add_mod (b / 2 ^ k) 2
  refine ⟨hhi, ?_, ?_, ?_⟩ <;>
    by_cases ha : a / 2 ^ k % 2 = 1 <;> by_cases hb : b / 2 ^ k % 2 = 1 <;>
    simp [ha, hb] at hbit <;> omega

private theorem shiftTrailingOnes_step :
    ∀ k f a b, a ≤ f → (a / 2 ^ k) % 2 = 0 → a % 2 ^ k = 2 ^ k - 1 →
      (fun x : ℕ × ℕ => if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[f] (a, b) =
        (a / 2 ^ k, b / 2 ^ k)
  | 0, f, a, b, _, hev, _ =>
    let step : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x
    (Function.iterate_fixed (f := step) (ite_eq_right (by simpa using hev)) f).trans (by simp)
  | k + 1, 0, a, _, hle, _, hrm => by
    have hpos := Nat.two_pow_pos k
    rw [Nat.eq_zero_of_le_zero hle, Nat.pow_succ', Nat.zero_mod] at hrm
    omega
  | k + 1, f' + 1, a, b, hle, hev, hrm => by
    have hpos := Nat.two_pow_pos k
    have hmod := Nat.mod_mul_right_mod a 2 (2 ^ k)
    have hdiv := Nat.mod_mul_right_div_self a 2 (2 ^ k)
    rw [Nat.pow_succ'] at hrm
    rw [Function.iterate_succ_apply]
    dsimp only
    rw [ite_eq_left (by omega : a % 2 = 1)]
    simpa only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using shiftTrailingOnes_step k f' (a / 2)
      (b / 2) (by omega) (by simpa only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using hev)
      (by omega)

private theorem shiftTrailingOnes_spec (n m : ℕ) :
    let t := (n ^^^ (n + 1)).size - 1
    (n / 2 ^ t) % 2 = 0 ∧ n % 2 ^ t = 2 ^ t - 1 ∧
      (fun x : ℕ × ℕ => if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[n] (n, m) =
        (n / 2 ^ t, m / 2 ^ t) := by
  obtain ⟨_, heven, hodd, _⟩ := xor_size_sub_one_spec (Nat.lt_add_one n)
  set t := (n ^^^ (n + 1)).size - 1
  have hrem : n % 2 ^ t = 2 ^ t - 1 := by
    have := Nat.mod_lt n (Nat.two_pow_pos t)
    have := Nat.div_add_mod' n (2 ^ t)
    by_contra hne
    rw [Nat.div_eq_of_lt_le ((Nat.div_mul_le_self n (2 ^ t)).trans (Nat.le_succ n))
      (Nat.succ_mul _ _ ▸ by omega)] at hodd
    omega
  exact ⟨heven, hrem, shiftTrailingOnes_step t n n m le_rfl heven hrem⟩

private theorem shiftZeros_spec :
    ∀ (k a b : ℕ), a ≤ k →
      let q := (fun x : ℕ × ℕ =>
        if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[k] (a, b)
      ∃ z, q = (a / 2 ^ z, b / 2 ^ z) ∧ (q.1 = 0 ∨ q.1 % 2 = 1) ∧ a % 2 ^ z = 0
  | 0, a, b, hle => by
    obtain rfl : a = 0 := by omega
    exact ⟨0, by simp, Or.inl rfl, rfl⟩
  | k + 1, a, b, hle => by
    let step : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x
    dsimp only
    rw [Function.iterate_succ_apply]
    dsimp only
    by_cases h : a ≠ 0 ∧ a % 2 = 0
    · rw [ite_eq_left h]
      obtain ⟨z, hq, hodd, hmod⟩ := shiftZeros_spec k (a / 2) (b / 2) (by omega)
      refine ⟨z + 1, ?_, hodd, ?_⟩
      · simpa only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using hq
      · have hdiv : a = 2 * (a / 2) := by omega
        rw [Nat.pow_succ', hdiv, Nat.mul_mod_mul_left, hmod, Nat.mul_zero]
    · have hfix : step (a, b) = (a, b) := ite_eq_right h
      rw [ite_eq_right h, Function.iterate_fixed (f := step) hfix k]
      exact ⟨0, by simp, by omega, Nat.mod_one a⟩

private theorem shiftZeros_eq_of_le :
    ∀ (k₁ k₂ a b : ℕ), a ≤ k₁ → a ≤ k₂ →
      (fun x : ℕ × ℕ => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[k₁] (a, b) =
        (fun x : ℕ × ℕ => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[k₂] (a, b)
  | 0, k₂, a, b, h1, _ => by
    obtain rfl : a = 0 := by omega
    let step : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x
    exact (Function.iterate_fixed (f := step) (by simp [step]) k₂).symm
  | k₁ + 1, 0, a, b, _, h2 => by
    obtain rfl : a = 0 := by omega
    let step : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x
    exact Function.iterate_fixed (f := step) (by simp [step]) (k₁ + 1)
  | k₁ + 1, k₂ + 1, a, b, h1, h2 => by
    let step : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    dsimp only
    by_cases h : a ≠ 0 ∧ a % 2 = 0
    · rw [ite_eq_left h]
      exact shiftZeros_eq_of_le k₁ k₂ (a / 2) (b / 2) (by omega) (by omega)
    · have hfix : step (a, b) = (a, b) := ite_eq_right h
      rw [ite_eq_right h, Function.iterate_fixed (f := step) hfix k₁,
        Function.iterate_fixed (f := step) hfix k₂]

private theorem shiftZeros_diag (fn sn : ℕ) :
    let step : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x
    step^[fn] (fn, fn) = ((step^[fn] (fn, sn)).1, (step^[fn] (fn, sn)).1) := by
  intro step
  suffices ∀ k a b, step^[k] (a, a) = ((step^[k] (a, b)).1, (step^[k] (a, b)).1) from this fn fn sn
  intro k
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro a b
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    dsimp only [step]
    split_ifs
    · exact ih (a / 2) (b / 2)
    · exact ih a b

private theorem foldInclusion_double_diag {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {fn : ℕ} (heven : fn % 2 = 0) (r : D) (proof : List D) :
    foldInclusion H toBytes fn fn r proof = foldInclusion H toBytes (fn / 2) (fn / 2) r proof := by
  by_cases h0 : fn = 0
  · exact h0 ▸ rfl
  · cases proof with
    | nil => simp [foldInclusion, h0, show fn / 2 ≠ 0 by omega]
    | cons p rest =>
      let step : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x
      have hsh : step^[fn] (fn, fn) = step^[fn / 2] (fn / 2, fn / 2) := by
        rw [congrFun (congrArg (Nat.iterate step) (show fn = (fn - 1) + 1 by omega)) _,
          Function.iterate_succ_apply]
        dsimp only [step]
        rw [ite_eq_left ⟨h0, heven⟩]
        exact shiftZeros_eq_of_le (fn - 1) (fn / 2) (fn / 2) (fn / 2) (by omega) le_rfl
      dsimp only [step] at hsh
      simp only [foldInclusion, h0, show fn / 2 ≠ 0 by omega, or_true, ↓reduceIte, hsh]

private theorem foldInclusion_split_pow {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (k fn sn : ℕ) (r : D) (proof : List D),
      (fn / 2 ^ k < sn / 2 ^ k ∨ (fn / 2 ^ k = sn / 2 ^ k ∧ sn % 2 ^ k = 2 ^ k - 1)) →
      foldInclusion H toBytes fn sn r proof =
        (foldInclusion H toBytes (fn % 2 ^ k) (2 ^ k - 1) r (proof.take k)).bind
          (fun d => foldInclusion H toBytes (fn / 2 ^ k) (sn / 2 ^ k) d (proof.drop k))
  | 0, _, _, _, _, _ => by simp [foldInclusion]
  | k + 1, fn, sn, r, proof, hcond => by
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2k1 : 2 ^ (k + 1) - 1 ≠ 0 := by
      rw [Nat.pow_succ']
      omega
    have hsn0 : sn ≠ 0 := fun h0 => by
      subst h0
      rcases hcond with hlt | ⟨_, hrem⟩
      · simp at hlt
      · rw [Nat.zero_mod, Nat.pow_succ'] at hrem
        omega
    rcases proof with _ | ⟨p, rest⟩
    · simp [foldInclusion, hsn0, h2k1]
    · have hmod2 : fn % 2 ^ (k + 1) % 2 = fn % 2 := by rw [Nat.pow_succ', Nat.mod_mul_right_mod]
      have hdiv_sn : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        rw [Nat.pow_succ']
        omega
      have hdiv_fn : (fn % 2 ^ (k + 1)) / 2 = (fn / 2) % 2 ^ k := by
        rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
      have hodd_iff : (fn % 2 = 1 ∨ fn = sn) ↔
          (fn % 2 ^ (k + 1) % 2 = 1 ∨ fn % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) := by
        refine ⟨fun h => h.elim (fun h1 => Or.inl (hmod2.trans h1)) fun heq => ?_,
          fun h => h.elim (fun h1 => Or.inl (hmod2.symm.trans h1)) fun heq => Or.inl (by
            rw [← hmod2, heq, Nat.pow_succ']
            omega)⟩
        rcases hcond with hlt | ⟨_, hrem⟩
        · exact absurd (heq ▸ hlt) (lt_irrefl _)
        · exact Or.inr (heq ▸ hrem)
      have hsub : (fn / 2) / 2 ^ k < (sn / 2) / 2 ^ k ∨
          ((fn / 2) / 2 ^ k = (sn / 2) / 2 ^ k ∧ (sn / 2) % 2 ^ k = 2 ^ k - 1) := by
        rcases hcond with hlt | ⟨heq, hrem⟩
        · exact Or.inl (by simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using hlt)
        · refine Or.inr ⟨by simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using heq, ?_⟩
          rw [← Nat.mod_mul_right_div_self, ← Nat.pow_succ', hrem, Nat.pow_succ']
          omega
      simp only [List.take_succ_cons, List.drop_succ_cons]
      rw [foldInclusion, ite_eq_right hsn0, foldInclusion, ite_eq_right h2k1]
      by_cases hodd : fn % 2 = 1 ∨ fn = sn
      · have hfn_odd : fn % 2 = 1 := hodd.elim id fun heq => by
          rcases hcond with hlt | ⟨_, hrem⟩
          · exact absurd (heq ▸ hlt) (lt_irrefl _)
          · rw [heq, ← Nat.mod_mul_right_mod sn 2 (2 ^ k), ← Nat.pow_succ', hrem, Nat.pow_succ']
            omega
        let stp : ℕ × ℕ → ℕ × ℕ := fun x => if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x
        have hsh1 : stp^[fn] (fn, sn) = (fn, sn) :=
          Function.iterate_fixed (f := stp) (by simp [stp, hfn_odd]) fn
        have hsh2 : stp^[fn % 2 ^ (k + 1)] (fn % 2 ^ (k + 1), 2 ^ (k + 1) - 1) =
            (fn % 2 ^ (k + 1), 2 ^ (k + 1) - 1) :=
          Function.iterate_fixed (f := stp) (by simp [stp, hmod2, hfn_odd]) _
        rw [ite_eq_left hodd, ite_eq_left (hodd_iff.mp hodd), hsh1, hsh2]
        dsimp only
        rw [hdiv_fn, hdiv_sn]
        simpa only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using
          foldInclusion_split_pow H toBytes k (fn / 2) (sn / 2) (nodeHash H toBytes p r) rest hsub
      · rw [ite_eq_right hodd, ite_eq_right (mt hodd_iff.mpr hodd), hdiv_fn, hdiv_sn]
        simpa only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using
          foldInclusion_split_pow H toBytes k (fn / 2) (sn / 2) (nodeHash H toBytes r p) rest hsub

private structure ConsScanState (D : Type) where
  fn : ℕ
  sn : ℕ
  fr : D
  sr : D
  found : Bool
  target : D
  pf1Rev : List D
  pf2Rev : List D

private enc_structure encConsScanState (D : Type) (encD : D ↪ List Bool) : ConsScanState D where
  fn : encNat, sn : encNat, fr : encD, sr : encD, found : encBool, target : encD,
  pf1Rev : (encList encD), pf2Rev : (encList encD)

private def consScanStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) (q₁ : ℕ)
    (st : ConsScanState D) (elem : D) : ConsScanState D :=
  if st.sn = 0 then st
  else if st.fn % 2 = 1 ∨ st.fn = st.sn then
    let q := (fun x : ℕ × ℕ =>
      if x.1 ≠ 0 ∧ x.1 % 2 = 0 then (x.1 / 2, x.2 / 2) else x)^[st.fn] (st.fn, st.sn)
    if st.found then
      ⟨q.1 / 2, q.2 / 2, st.fr, st.sr, true, st.target, elem :: st.pf1Rev, elem :: st.pf2Rev⟩
    else if q.1 = q₁ then
      ⟨q.1 / 2, q.2 / 2, st.fr, st.sr, true, elem, [st.fr], [st.sr]⟩
    else
      ⟨q.1 / 2, q.2 / 2, nodeHash H toBytes elem st.fr, nodeHash H toBytes elem st.sr,
        false, st.target, [], []⟩
  else
    if st.found then
      ⟨st.fn / 2, st.sn / 2, st.fr, st.sr, true, st.target, st.pf1Rev, elem :: st.pf2Rev⟩
    else
      ⟨st.fn / 2, st.sn / 2, st.fr, nodeHash H toBytes st.sr elem, false, st.target, [], []⟩

private theorem consScan_found_spec {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (q₁ : ℕ) :
    ∀ (rest : List D) (fn sn : ℕ) (fr sr fr0 sr0 target r₁ r₂ : D) (pf1Rev pf2Rev : List D),
      fn ≤ sn → foldConsistency H toBytes fn sn fr0 sr0 rest = some (r₁, r₂) →
      let st := rest.foldl (consScanStep H toBytes q₁)
        ⟨fn, sn, fr, sr, true, target, pf1Rev, pf2Rev⟩
      st.target = target ∧
      ∃ tail1 tail2,
        st.pf1Rev.reverse = pf1Rev.reverse ++ tail1 ∧
        st.pf2Rev.reverse = pf2Rev.reverse ++ tail2 ∧
        foldInclusion H toBytes fn fn fr0 tail1 = some r₁ ∧
        foldInclusion H toBytes fn sn sr0 tail2 = some r₂
  | [], fn, sn, _, _, fr0, sr0, target, r₁, r₂, pf1Rev, pf2Rev, hle, hc => by
    simp only [foldConsistency] at hc
    split_ifs at hc with hsn
    cases hc
    obtain rfl : fn = 0 := by omega
    exact ⟨rfl, [], [], by simp, by simp, by simp [foldInclusion], by simp [foldInclusion, hsn]⟩
  | elem :: rest, fn, sn, fr, sr, fr0, sr0, target, r₁, r₂, pf1Rev, pf2Rev, hle, hc => by
    simp only [foldConsistency] at hc
    by_cases hsn : sn = 0
    · simp [hsn] at hc
    · simp only [hsn, ↓reduceIte] at hc
      dsimp only
      rw [List.foldl_cons]
      by_cases hcond : fn % 2 = 1 ∨ fn = sn
      · rw [ite_eq_left hcond] at hc
        have hfn0 : fn ≠ 0 := by omega
        obtain ⟨z, hq, _, _⟩ := shiftZeros_spec fn fn sn le_rfl
        have hst : consScanStep H toBytes q₁ ⟨fn, sn, fr, sr, true, target, pf1Rev, pf2Rev⟩ elem =
            ⟨fn / 2 ^ z / 2, sn / 2 ^ z / 2, fr, sr, true, target, elem :: pf1Rev,
              elem :: pf2Rev⟩ := by
          simp only [consScanStep, hsn, hcond, hq, ↓reduceIte]
        rw [hst]
        rw [hq] at hc
        obtain ⟨htgt, tail1, tail2, hp1, hp2, hf1, hf2⟩ := consScan_found_spec H toBytes q₁ rest
          _ _ fr sr (nodeHash H toBytes elem fr0) (nodeHash H toBytes elem sr0) target r₁ r₂
          (elem :: pf1Rev) (elem :: pf2Rev) (Nat.div_le_div_right (Nat.div_le_div_right hle)) hc
        refine ⟨htgt, elem :: tail1, elem :: tail2, by simpa using hp1, by simpa using hp2, ?_, ?_⟩
        · simp only [foldInclusion, hfn0, or_true, ↓reduceIte, shiftZeros_diag fn sn, hq]
          exact hf1
        · simp only [foldInclusion, hsn, hcond, ↓reduceIte, hq]
          exact hf2
      · rw [ite_eq_right hcond] at hc
        have hst : consScanStep H toBytes q₁ ⟨fn, sn, fr, sr, true, target, pf1Rev, pf2Rev⟩ elem =
            ⟨fn / 2, sn / 2, fr, sr, true, target, pf1Rev, elem :: pf2Rev⟩ := by
          simp only [consScanStep, hsn, hcond, ↓reduceIte]
        rw [hst]
        obtain ⟨htgt, tail1, tail2, hp1, hp2, hf1, hf2⟩ := consScan_found_spec H toBytes q₁ rest
          (fn / 2) (sn / 2) fr sr fr0 (nodeHash H toBytes sr0 elem) target r₁ r₂
          pf1Rev (elem :: pf2Rev) (Nat.div_le_div_right hle) hc
        refine ⟨htgt, tail1, elem :: tail2, hp1, by simpa using hp2, ?_, ?_⟩
        · rw [foldInclusion_double_diag H toBytes (by omega)]
          exact hf1
        · simp only [foldInclusion, hsn, hcond, ↓reduceIte]
          exact hf2

private theorem div_pow_odd_bounds {fn z m q₁ : ℕ} (hq₁ : q₁ % 2 = 1) (hdiv : fn / 2 ^ m = q₁)
    (hmod : fn % 2 ^ z = 0) :
    z ≤ m ∧ (z < m → fn / 2 ^ z ≠ q₁ ∧ ∀ n, (n / 2 ^ z / 2) / 2 ^ (m - z - 1) = n / 2 ^ m) := by
  have hzm : z ≤ m := by
    by_contra hgt
    have h2 : 2 ∣ q₁ := by
      rw [← hdiv, ← Nat.div_add_mod fn (2 ^ z), hmod, add_zero,
        show 2 ^ z = 2 ^ m * 2 ^ (z - m) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
        mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    omega
  refine ⟨hzm, fun hlt => ⟨fun heq => ?_, fun n => ?_⟩⟩
  · rw [show fn / 2 ^ m = (fn / 2 ^ z) / 2 ^ (m - z) by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hlt.le], heq] at hdiv
    exact absurd hdiv (Nat.ne_of_lt (Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))))
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ', ← Nat.pow_add,
      show z + (m - z - 1 + 1) = m by omega]

private theorem consScan_search_spec {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {q₁ : ℕ} (hq₁ : q₁ % 2 = 1) :
    ∀ (rest : List D) (m fn sn : ℕ) (fr sr target r₁ r₂ : D),
      fn ≤ sn → fn / 2 ^ m = q₁ →
      foldConsistency H toBytes fn sn fr sr rest = some (r₁, r₂) →
      let st := rest.foldl (consScanStep H toBytes q₁) ⟨fn, sn, fr, sr, false, target, [], []⟩
      st.target ∈ rest ∧
      foldInclusion H toBytes (q₁ - 1) q₁ st.target st.pf1Rev.reverse = some r₁ ∧
      foldInclusion H toBytes (q₁ - 1) (sn / 2 ^ m) st.target st.pf2Rev.reverse = some r₂
  | [], m, fn, sn, _, _, _, _, _, hle, hdiv, hc => by
    simp only [foldConsistency] at hc
    split_ifs at hc with hsn
    obtain rfl : fn = 0 := by omega
    simp at hdiv
    omega
  | elem :: rest, m, fn, sn, fr, sr, target, r₁, r₂, hle, hdiv, hc => by
    simp only [foldConsistency] at hc
    by_cases hsn : sn = 0
    · simp [hsn] at hc
    · simp only [hsn, ↓reduceIte] at hc
      dsimp only
      rw [List.foldl_cons]
      by_cases hcond : fn % 2 = 1 ∨ fn = sn
      · rw [ite_eq_left hcond] at hc
        obtain ⟨z, hq, _, hmod⟩ := shiftZeros_spec fn fn sn le_rfl
        obtain ⟨hzm, hlt_spec⟩ := div_pow_odd_bounds hq₁ hdiv hmod
        by_cases hzeq : z = m
        · subst hzeq
          have hst : consScanStep H toBytes q₁ ⟨fn, sn, fr, sr, false, target, [], []⟩ elem =
              ⟨q₁ / 2, sn / 2 ^ z / 2, fr, sr, true, elem, [fr], [sr]⟩ := by
            simp only [consScanStep, hsn, hcond, hq, hdiv, Bool.false_eq_true, ↓reduceIte]
          rw [hst]
          rw [hq, hdiv] at hc
          have hq1_le : q₁ ≤ sn / 2 ^ z := hdiv ▸ Nat.div_le_div_right hle
          obtain ⟨htgt, tail1, tail2, hp1, hp2, hf1, hf2⟩ := consScan_found_spec H toBytes q₁ rest
            (q₁ / 2) (sn / 2 ^ z / 2) fr sr (nodeHash H toBytes elem fr)
            (nodeHash H toBytes elem sr) elem r₁ r₂ [fr] [sr] (Nat.div_le_div_right hq1_le) hc
          refine ⟨htgt.symm ▸ List.mem_cons_self, ?_, ?_⟩ <;>
            simp only [htgt, hp1, hp2, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, foldInclusion, show q₁ ≠ 0 by omega,
              show sn / 2 ^ z ≠ 0 by omega, show ¬ ((q₁ - 1) % 2 = 1 ∨ q₁ - 1 = q₁) by omega,
              show ¬ ((q₁ - 1) % 2 = 1 ∨ q₁ - 1 = sn / 2 ^ z) by omega, ↓reduceIte,
              show (q₁ - 1) / 2 = q₁ / 2 by omega] <;> assumption
        · obtain ⟨hne, hstep⟩ := hlt_spec (by omega)
          rw [show consScanStep H toBytes q₁ ⟨fn, sn, fr, sr, false, target, [], []⟩ elem =
              ⟨fn / 2 ^ z / 2, sn / 2 ^ z / 2, nodeHash H toBytes elem fr,
                nodeHash H toBytes elem sr, false, target, [], []⟩ by
            simp only [consScanStep, hsn, hcond, hq, hne, Bool.false_eq_true, ↓reduceIte]]
          rw [hq] at hc
          obtain ⟨hmem, hf1, hf2⟩ := consScan_search_spec H toBytes hq₁ rest (m - z - 1)
            (fn / 2 ^ z / 2) (sn / 2 ^ z / 2) (nodeHash H toBytes elem fr)
            (nodeHash H toBytes elem sr) target r₁ r₂
            (Nat.div_le_div_right (Nat.div_le_div_right hle)) ((hstep fn).trans hdiv) hc
          exact ⟨List.mem_cons_of_mem elem hmem, hf1, hstep sn ▸ hf2⟩
      · rw [ite_eq_right hcond] at hc
        rw [show consScanStep H toBytes q₁ ⟨fn, sn, fr, sr, false, target, [], []⟩ elem =
            ⟨fn / 2, sn / 2, fr, nodeHash H toBytes sr elem, false, target, [], []⟩ by
          simp only [consScanStep, hsn, hcond, Bool.false_eq_true, ↓reduceIte]]
        have hmpos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
          subst hm0
          simp at hdiv
          omega
        have hstep : ∀ n, (n / 2) / 2 ^ (m - 1) = n / 2 ^ m := fun n => by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (m - 1).succ = m by omega]
        obtain ⟨hmem, hf1, hf2⟩ := consScan_search_spec H toBytes hq₁ rest (m - 1)
          (fn / 2) (sn / 2) fr (nodeHash H toBytes sr elem) target r₁ r₂
          (Nat.div_le_div_right hle) ((hstep fn).trans hdiv) hc
        exact ⟨List.mem_cons_of_mem elem hmem, hf1, hstep sn ▸ hf2⟩

private def sthSelect {D : Type} [DecidableEq D] (H : List UInt8 → D) (toBytes : D → List UInt8)
    (size₁ size₂ index k p2k : ℕ) (root₁ : D) (leaf₁ leaf₂ : List UInt8)
    (incProof₁ incProof₂ : List D) (isEmpty : Bool) (st : ConsScanState D)
    (f₁ f₂ : Option D) : Option (List UInt8 × List UInt8) :=
  if size₁ = size₂ then
    extractTwoInclusionCollision H toBytes index size₁ leaf₁ leaf₂ incProof₁ incProof₂
  else if isEmpty then none
  else if f₁.isSome then
    if f₂.isSome then
      if f₁.getD root₁ ≠ st.target then
        extractFoldInclusionCollision H toBytes (index / p2k) ((size₁ - 1) / p2k)
          (f₁.getD root₁) st.target (incProof₁.drop k) st.pf1Rev.reverse
      else if f₂.getD root₁ ≠ st.target then
        extractFoldInclusionCollision H toBytes (index / p2k) ((size₂ - 1) / p2k)
          (f₂.getD root₁) st.target (incProof₂.drop k) st.pf2Rev.reverse
      else
        extractTwoInclusionCollision H toBytes (index % p2k) p2k
          leaf₁ leaf₂ (incProof₁.take k) (incProof₂.take k)
    else none
  else none

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) directly
from two untrusted RFC 9162 STHs `(size₁, root₁)` and `(size₂, root₂)`, a verifying consistency
proof `consProof`, and two verifying inclusion proofs `incProof₁`, `incProof₂` opening the same
position `index < size₁` to distinct leaves `leaf₁ ≠ leaf₂`, in `O(log size₂)` hash evaluations
without requiring full leaf lists. -/
def extractSTHLeafEquivocationCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (size₁ size₂ index : ℕ) (root₁ : D)
    (leaf₁ leaf₂ : List UInt8) (consProof incProof₁ incProof₂ : List D) :
    Option (List UInt8 × List UInt8) :=
  let pf' := if isPowerOfTwo size₁ then root₁ :: consProof else consProof
  let c := pf'.headD root₁
  let t := ((size₁ - 1) ^^^ size₁).size - 1
  let fn₀ := (size₁ - 1) / 2 ^ t
  let sn₀ := (size₂ - 1) / 2 ^ t
  let same := decide (index / 2 ^ t = fn₀)
  let k := if same then t else (index ^^^ (size₁ - 1)).size - 1
  let p2k := 2 ^ k
  let st := pf'.tail.foldl (consScanStep H toBytes ((size₁ - 1) / p2k))
    ⟨fn₀, sn₀, c, c, same, c, [], []⟩
  let f₁ := foldInclusion H toBytes (index % p2k) (p2k - 1) (leafHash H leaf₁) (incProof₁.take k)
  let f₂ := foldInclusion H toBytes (index % p2k) (p2k - 1) (leafHash H leaf₂) (incProof₂.take k)
  sthSelect H toBytes size₁ size₂ index k p2k root₁ leaf₁ leaf₂ incProof₁ incProof₂
    pf'.isEmpty st f₁ f₂

private theorem foldInc_eq_hash {D : Type} {H : List UInt8 → D}
    {toBytes : D → List UInt8} {fn sn : ℕ} {x : List UInt8} {r : D} {p : List D}
    (hf : foldInclusion H toBytes fn sn (leafHash H x) p = some r) :
    ∃ w, r = H w := by
  rw [foldInclusion_eq_map_snd_foldConsistency (fr := leafHash H x), Option.map_eq_some_iff] at hf
  obtain ⟨⟨_, _⟩, hfc, rfl⟩ := hf
  exact (foldConsistency_snd_mem_or_hash H toBytes p fn sn _ _ hfc).elim (· ▸ ⟨_, rfl⟩) id

private theorem extractSTH_cons_bridge {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8}
    {size₁ size₂ index : ℕ} {root₁ root₂ c : D} {rest : List D}
    (hi : index < size₁) (hlt : size₁ < size₂)
    (hfc : foldConsistency H toBytes
      ((fun x : ℕ × ℕ => if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[size₁ - 1]
        (size₁ - 1, size₂ - 1)).1
      ((fun x : ℕ × ℕ => if x.1 % 2 = 1 then (x.1 / 2, x.2 / 2) else x)^[size₁ - 1]
        (size₁ - 1, size₂ - 1)).2 c c rest = some (root₁, root₂)) :
    let t := ((size₁ - 1) ^^^ size₁).size - 1
    let same := decide (index / 2 ^ t = (size₁ - 1) / 2 ^ t)
    let k := if same then t else (index ^^^ (size₁ - 1)).size - 1
    let st := rest.foldl (consScanStep H toBytes ((size₁ - 1) / 2 ^ k))
      ⟨(size₁ - 1) / 2 ^ t, (size₂ - 1) / 2 ^ t, c, c, same, c, [], []⟩
    st.target ∈ c :: rest ∧
    (index / 2 ^ k < (size₁ - 1) / 2 ^ k ∨
      (index / 2 ^ k = (size₁ - 1) / 2 ^ k ∧ (size₁ - 1) % 2 ^ k = 2 ^ k - 1)) ∧
    index / 2 ^ k < (size₂ - 1) / 2 ^ k ∧
    foldInclusion H toBytes (index / 2 ^ k) ((size₁ - 1) / 2 ^ k) st.target st.pf1Rev.reverse =
      some root₁ ∧
    foldInclusion H toBytes (index / 2 ^ k) ((size₂ - 1) / 2 ^ k) st.target st.pf2Rev.reverse =
      some root₂ := by
  obtain ⟨heven₁, hrem₁, hsh⟩ := shiftTrailingOnes_spec (size₁ - 1) (size₂ - 1)
  rw [show size₁ - 1 + 1 = size₁ by omega] at heven₁ hrem₁ hsh
  rw [hsh] at hfc
  set t := ((size₁ - 1) ^^^ size₁).size - 1
  have hdm := Nat.div_add_mod' (size₁ - 1) (2 ^ t)
  have hfn_lt : (size₁ - 1) / 2 ^ t < (size₂ - 1) / 2 ^ t :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mpr (Nat.succ_mul _ _ ▸ by omega)
  by_cases hsame : index / 2 ^ t = (size₁ - 1) / 2 ^ t
  · simp only [hsame, decide_true, ↓reduceIte]
    obtain ⟨htgt, _, _, hp1, hp2, hf1, hf2⟩ :=
      consScan_found_spec H toBytes _ rest _ _ c c c c c root₁ root₂ [] [] hfn_lt.le hfc
    exact ⟨htgt.symm ▸ List.mem_cons_self, Or.inr ⟨trivial, hrem₁⟩, hfn_lt,
      by simpa [htgt, hp1] using hf1, by simpa [htgt, hp2] using hf2⟩
  · simp only [hsame, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hdiv_eq, _, ho, hq0⟩ := xor_size_sub_one_spec
      (Nat.lt_of_le_of_ne (by omega) fun he => hsame (congrArg (· / 2 ^ t) he))
    set k := (index ^^^ (size₁ - 1)).size - 1
    have ht_lt : t < k := Nat.lt_of_not_ge fun hge => hge.eq_or_lt.elim
      (fun h => absurd (h ▸ ho) (by omega)) fun h => hsame (by rw [← Nat.add_sub_of_le h,
        Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq])
    have hdp n : (n / 2 ^ t) / 2 ^ (k - t) = n / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' ht_lt.le]
    obtain ⟨hmem, hf1, hf2⟩ := consScan_search_spec H toBytes ho rest (k - t) _ _ c c c root₁
      root₂ hfn_lt.le (hdp _) hfc
    have hlt0 := hq0.symm ▸ Nat.sub_lt (Nat.pos_of_ne_zero fun h => by simp [h] at ho) one_pos
    exact ⟨List.mem_cons_of_mem c hmem, Or.inl hlt0, hlt0.trans_le (Nat.div_le_div_right
      (by omega)), hq0.symm ▸ hf1, hq0.symm ▸ hdp (size₂ - 1) ▸ hf2⟩

/-- **Soundness of untrusted-STH CT leaf-level non-equivocation**: whenever `verifyConsistency`
accepts `(size₁, size₂, root₁, root₂, consProof)` and `verifyInclusion` accepts both
`(index, size₁, leaf₁, incProof₁, root₁)` and `(index, size₂, leaf₂, incProof₂, root₂)` with
`index < size₁` and `leaf₁ ≠ leaf₂`, `extractSTHLeafEquivocationCollision` explicitly constructs an
`H`-collision in `O(log size₂)` hash evaluations without requiring any leaf lists. -/
theorem extractSTHLeafEquivocationCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {size₁ size₂ index : ℕ} {root₁ root₂ : D} {leaf₁ leaf₂ : List UInt8}
    {consProof incProof₁ incProof₂ : List D}
    (hi : index < size₁) (hne : leaf₁ ≠ leaf₂)
    (hcons : verifyConsistency H toBytes size₁ size₂ root₁ root₂ consProof = true)
    (hinc₁ : verifyInclusion H toBytes index size₁ leaf₁ incProof₁ root₁ = true)
    (hinc₂ : verifyInclusion H toBytes index size₂ leaf₂ incProof₂ root₂ = true) :
    ∃ u v, extractSTHLeafEquivocationCollision H toBytes size₁ size₂ index root₁
        leaf₁ leaf₂ consProof incProof₁ incProof₂ = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  have hle : size₁ ≤ size₂ := not_lt.mp fun h => by simp [verifyConsistency_of_lt _ _ h] at hcons
  by_cases heq : size₁ = size₂
  · subst heq
    rw [verifyConsistency_self H toBytes (by omega), Bool.and_eq_true, decide_eq_true_eq] at hcons
    simpa only [extractSTHLeafEquivocationCollision, sthSelect, ↓reduceIte] using
      extractTwoInclusionCollision_spec hpair hne hinc₁ (hcons.2 ▸ hinc₂)
  · simp only [extractSTHLeafEquivocationCollision, sthSelect, verifyConsistency, verifyInclusion,
      Nat.ne_zero_of_lt hi, Nat.not_lt.mpr hle, Nat.not_le.mpr hi, Nat.not_le.mpr (hi.trans_le hle),
      or_self, heq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcons hinc₁ hinc₂ ⊢
    cases hpf : (if isPowerOfTwo size₁ then root₁ :: consProof else consProof) with
    | nil => simp [hpf] at hcons
    | cons c rest =>
      simp only [hpf, beq_iff_eq, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons] at hcons ⊢
      obtain ⟨hmem, hsp1, hsp2, hpf1, hpf2⟩ := extractSTH_cons_bridge hi (by omega) hcons.2
      set k := if decide (index / 2 ^ (((size₁ - 1) ^^^ size₁).size - 1) =
          (size₁ - 1) / 2 ^ (((size₁ - 1) ^^^ size₁).size - 1)) then
        ((size₁ - 1) ^^^ size₁).size - 1 else (index ^^^ (size₁ - 1)).size - 1
      obtain ⟨d₁, hd1_low, hd1_hi⟩ := Option.bind_eq_some_iff.mp
        ((foldInclusion_split_pow H toBytes k _ _ _ _ hsp1).symm.trans hinc₁.2)
      obtain ⟨d₂, hd2_low, hd2_hi⟩ := Option.bind_eq_some_iff.mp
        ((foldInclusion_split_pow H toBytes k _ _ _ _ (Or.inl hsp2)).symm.trans hinc₂.2)
      have htgtLen := (foldInc_eq_hash hinc₂.2).imp fun _ hw => hw ▸ beq_iff_eq.mp
        (List.all_eq_true.mp (show (c :: rest).all (fun d => (toBytes d).length ==
          (toBytes root₂).length) = true from hpf ▸ by split_ifs <;> simp [hcons.1]) _ hmem)
      have hex := @extractFoldInclusionCollision_spec D _ H toBytes hpair
      simp only [hd1_low, hd2_low, Option.isSome_some, Option.getD_some, ↓reduceIte]
      split_ifs with h1 h2
      · exact hex ((foldInc_eq_hash hd1_low).imp fun _ h => by rw [h]) htgtLen h1 hd1_hi hpf1
      · exact hex ((foldInc_eq_hash hd2_low).imp fun _ h => by rw [h]) htgtLen h2 hd2_hi hpf2
      · exact extractTwoInclusionCollision_of_foldInclusion hpair hne hd1_low
          (((not_not.mp h1).trans (not_not.mp h2).symm) ▸ hd2_low)

/-! ### Polynomial-time certificates for untrusted-STH collision extraction -/

section
open ComputableInPolyTime

private theorem computableInPolyTime_consScan {γ Param D : Type}
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ p : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ p.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {q₁ fn₀ sn₀ : γ → ℕ} {c : γ → D} {same : γ → Bool} {rest : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam) (hq₁ : ComputableInPolyTime q₁ encIn encNat)
    (hf : ComputableInPolyTime fn₀ encIn encNat) (hs : ComputableInPolyTime sn₀ encIn encNat)
    (hc : ComputableInPolyTime c encIn encD) (hsame : ComputableInPolyTime same encIn encBool)
    (hr : ComputableInPolyTime rest encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => (rest x).foldl (consScanStep (byteHash H (d x)) toBytes (q₁ x))
        ⟨fn₀ x, sn₀ x, c x, c x, same x, c x, [], []⟩)
      encIn (encConsScanState D encD) := by
  obtain ⟨p, hp⟩ := hDlen
  have _ := computableInPolyTime_shiftRightWhileEven_encNat
  let encS := encConsScanState D encD
  let B x := p.eval (encParam (d x)).length + (encD (c x)).length + (encList encD (rest x)).length
  refine (foldlWith_spec (encA := encD) (encL := encList encD) (step := fun q s e =>
      consScanStep (byteHash H q.1) toBytes q.2 s e) (hd.prod hq₁) hr (by realize_ppt)
      (by realize_ppt [consScanStep, nodeHash])
    (fun x pref st => st.fn ≤ fn₀ x ∧ st.sn ≤ sn₀ x ∧ st.pf1Rev.length ≤ pref.length + 1 ∧
      st.pf2Rev.length ≤ pref.length + 1 ∧
      ∀ y ∈ st.fr :: st.sr :: st.target :: (st.pf1Rev ++ st.pf2Rev), (encD y).length ≤ B x)
    (fun _ => ⟨le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _, by
      simpa using Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)⟩)
    (fun x _ st elem hpre ⟨h1, h2, hl1, hl2, hB⟩ => by
      have helB : (encD elem).length ≤ B x := (SizedListEncoding.length_elem_le (rest x) elem
        (hpre.subset (by simp))).trans (Nat.le_add_left _ _)
      have hHB w : (encD (H (d x) w)).length ≤ B x :=
        (hp (d x) w).trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hsh := halve_fst_snd_le (fun n => n != 0 && n % 2 == 0) st.fn st.fn st.sn
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, consScanStep] at hsh ⊢
      split_ifs <;> simp only [List.length_cons, List.length_nil, List.length_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq] at hB ⊢ <;>
        exact ⟨by omega, by omega, by omega, by omega, by simp_all [nodeHash, byteHash]⟩)
    (size := fun x => 4 * (encNat (fn₀ x)).length + 4 * (encNat (sn₀ x)).length +
      16 * B x + 8 * (((rest x).length + 1) * (2 * B x + 1)) + 32)
    (by growth_poly [hf.polyBounded_length, hs.polyBounded_length, hc.polyBounded_length,
        hr.polyBounded_length, PolyBounded.of_polynomiallyBounded_comp (.polynomial_eval p)
          hd.polyBounded_length,
        hr.polyBounded_length.mono fun x => SizedListEncoding.length_le (encA := encD) (rest x)])
    (fun x pref st hp' ⟨h1, h2, hl1, hl2, b⟩ => by
      simp only [List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq] at b
      have ⟨_, _⟩ := (⟨length_encNat_mono h1, length_encNat_mono h2⟩ : _ ∧ _)
      have := length_encList_le_mul _ (hl1.trans (Nat.add_le_add_right hp'.length_le 1)) b.2.2.2.1
      have := length_encList_le_mul _ (hl2.trans (Nat.add_le_add_right hp'.length_le 1)) b.2.2.2.2
      enc_len [encS, encConsScanState_apply])).1

private theorem sthSelect_ppt {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ p : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ p.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {size₁ size₂ index k p2k : γ → ℕ} {root₁ : γ → D}
    {leaf₁ leaf₂ : γ → List UInt8} {incProof₁ incProof₂ : γ → List D}
    {isE : γ → Bool} {st : γ → ConsScanState D} {f₁ f₂ : γ → Option D}
    (hd : ComputableInPolyTime d encIn encParam) (hs₁ : ComputableInPolyTime size₁ encIn encNat)
    (hs₂ : ComputableInPolyTime size₂ encIn encNat)
    (hindex : ComputableInPolyTime index encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary) (hp2k : ComputableInPolyTime p2k encIn encNat)
    (hr₁ : ComputableInPolyTime root₁ encIn encD)
    (hleaf₁ : ComputableInPolyTime leaf₁ encIn encUInt8List)
    (hleaf₂ : ComputableInPolyTime leaf₂ encIn encUInt8List)
    (hp₁ : ComputableInPolyTime incProof₁ encIn (encList encD))
    (hp₂ : ComputableInPolyTime incProof₂ encIn (encList encD))
    (hisE : ComputableInPolyTime isE encIn encBool)
    (hst : ComputableInPolyTime st encIn (encConsScanState D encD))
    (hf1 : ComputableInPolyTime f₁ encIn (encOption encD))
    (hf2 : ComputableInPolyTime f₂ encIn (encOption encD)) :
    ComputableInPolyTime (fun x => sthSelect (byteHash H (d x)) toBytes (size₁ x) (size₂ x)
      (index x) (k x) (p2k x) (root₁ x) (leaf₁ x) (leaf₂ x) (incProof₁ x) (incProof₂ x)
      (isE x) (st x) (f₁ x) (f₂ x)) encIn encByteCollisionOption := by
  have hfn : ComputableInPolyTime (fun x => index x / p2k x) encIn encNat := by realize_ppt
  have htgt := encConsScanState_target_polyTime D encD hst
  have _ := computableInPolyTime_extractTwoInclusionCollision hH hDlen htoBytes hd hindex hs₁
    hleaf₁ hleaf₂ hp₁ hp₂
  have _ := computableInPolyTime_extractTwoInclusionCollision hH hDlen htoBytes hd
    (index := fun x => index x % p2k x) (by realize_ppt) hp2k hleaf₁ hleaf₂
    (listTakeWithInput hp₁ hk) (listTakeWithInput hp₂ hk)
  have _ := computableInPolyTime_extractFoldInclusionCollision hH hDlen htoBytes hd hfn
    (sn := fun x => (size₁ x - 1) / p2k x) (by realize_ppt) (hf1.optionGetDWithInput hr₁) htgt
    (listDropWithInput hp₁ hk) ((listReverse encD).comp (encConsScanState_pf1Rev_polyTime _ _ hst))
  have _ := computableInPolyTime_extractFoldInclusionCollision hH hDlen htoBytes hd hfn
    (sn := fun x => (size₂ x - 1) / p2k x) (by realize_ppt) (hf2.optionGetDWithInput hr₁) htgt
    (listDropWithInput hp₂ hk) ((listReverse encD).comp (encConsScanState_pf2Rev_polyTime _ _ hst))
  realize_ppt [sthSelect]

/-- `extractSTHLeafEquivocationCollision` is computable in polynomial time on binary-encoded
(`encNat`) sizes and index whenever `H` and `toBytes` are polynomial-time with polynomially bounded
encoded digests. -/
@[program_certificate]
theorem computableInPolyTime_extractSTHLeafEquivocationCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ p : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ p.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {size₁ size₂ index : γ → ℕ} {root₁ : γ → D}
    {leaf₁ leaf₂ : γ → List UInt8} {consProof incProof₁ incProof₂ : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hs₁ : ComputableInPolyTime size₁ encIn encNat) (hs₂ : ComputableInPolyTime size₂ encIn encNat)
    (hindex : ComputableInPolyTime index encIn encNat) (hr₁ : ComputableInPolyTime root₁ encIn encD)
    (hleaf₁ : ComputableInPolyTime leaf₁ encIn encUInt8List)
    (hleaf₂ : ComputableInPolyTime leaf₂ encIn encUInt8List)
    (hcons : ComputableInPolyTime consProof encIn (encList encD))
    (hinc₁ : ComputableInPolyTime incProof₁ encIn (encList encD))
    (hinc₂ : ComputableInPolyTime incProof₂ encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractSTHLeafEquivocationCollision (byteHash H (d x)) toBytes
        (size₁ x) (size₂ x) (index x) (root₁ x) (leaf₁ x) (leaf₂ x)
        (consProof x) (incProof₁ x) (incProof₂ x))
      encIn encByteCollisionOption := by
  have _ : ComputableInPolyTime isPowerOfTwo encNat encBool :=
    (by realize_ppt : ComputableInPolyTime (fun n : ℕ => n != 0 && n == 2 ^ (n.size - 1))
      encNat encBool).of_enc_eq fun n => by simp only [isPowerOfTwo, Nat.log2_eq_size_sub_one]
  let p x := if isPowerOfTwo (size₁ x) then root₁ x :: consProof x else consProof x
  let t x := ((size₁ x - 1) ^^^ size₁ x).size - 1
  let s x := decide (index x / 2 ^ t x = (size₁ x - 1) / 2 ^ t x)
  let k x := if s x then t x else (index x ^^^ (size₁ x - 1)).size - 1
  have _ : ComputableInPolyTime p encIn (encList encD) := by realize_ppt [p]
  have _ := binary_two_pow.comp (by realize_ppt [t] : ComputableInPolyTime t encIn encUnary)
  have hs : ComputableInPolyTime s encIn encBool := by realize_ppt [s]
  have hk : ComputableInPolyTime k encIn encUnary := by realize_ppt [k]
  have hp2k := binary_two_pow.comp hk
  have hfl {lf pf} (hl : ComputableInPolyTime lf encIn _) (hp : ComputableInPolyTime pf encIn _) :=
    computableInPolyTime_foldInclusion hH hDlen htoBytes hd (fn := fun x => index x % 2 ^ k x)
      (sn := fun x => 2 ^ k x - 1) (by realize_ppt) (by realize_ppt)
      (computableInPolyTime_byteHash hH hd (computableInPolyTime_leafHashInput hl))
      (listTakeWithInput hp hk)
  exact sthSelect_ppt hH hDlen htoBytes hd hs₁ hs₂ hindex hk hp2k hr₁ hleaf₁ hleaf₂ hinc₁ hinc₂
    (by realize_ppt) (computableInPolyTime_consScan hH hDlen htoBytes hd (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hs (by realize_ppt)) (hfl hleaf₁ hinc₁)
    (hfl hleaf₂ hinc₂)

end

private theorem extractSTHLeafEquivocationCollision_toBytes {D : Type} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hinj : Function.Injective toBytes)
    (size₁ size₂ index : ℕ) (root₁ : D) (leaf₁ leaf₂ : List UInt8)
    (consProof incProof₁ incProof₂ : List D) :
    extractSTHLeafEquivocationCollision (fun xs => toBytes (H xs)) id size₁ size₂ index
        (toBytes root₁) leaf₁ leaf₂ (consProof.map toBytes)
        (incProof₁.map toBytes) (incProof₂.map toBytes) =
      extractSTHLeafEquivocationCollision H toBytes size₁ size₂ index root₁
        leaf₁ leaf₂ consProof incProof₁ incProof₂ := by
  let mapSt : ConsScanState D → ConsScanState (List UInt8) := fun st =>
    ⟨st.fn, st.sn, toBytes st.fr, toBytes st.sr, st.found, toBytes st.target,
      st.pf1Rev.map toBytes, st.pf2Rev.map toBytes⟩
  have hscan : ∀ (q₁ : ℕ) (rest : List D) (st : ConsScanState D),
      (rest.map toBytes).foldl (consScanStep (fun xs => toBytes (H xs)) id q₁) (mapSt st) =
        mapSt (rest.foldl (consScanStep H toBytes q₁) st) := by
    intro q₁ rest
    induction rest with
    | nil => exact fun _ => rfl
    | cons elem rest ih =>
      intro st
      simp only [List.map_cons, List.foldl_cons]
      have hstep : consScanStep (fun xs => toBytes (H xs)) id q₁ (mapSt st) (toBytes elem) =
          mapSt (consScanStep H toBytes q₁ st elem) := by
        unfold consScanStep
        dsimp only [mapSt]
        split_ifs <;> rfl
      rw [hstep, ih]
  unfold extractSTHLeafEquivocationCollision sthSelect
  by_cases heq : size₁ = size₂
  · simp only [heq, ↓reduceIte, extractTwoInclusionCollision_toBytes hinj]
  · simp only [heq, ↓reduceIte]
    have hpf : (if isPowerOfTwo size₁ then toBytes root₁ :: consProof.map toBytes
        else consProof.map toBytes) =
        (if isPowerOfTwo size₁ then root₁ :: consProof else consProof).map toBytes := by
      split_ifs <;> rfl
    rw [hpf]
    cases (if isPowerOfTwo size₁ then root₁ :: consProof else consProof) with
    | nil => rfl
    | cons c rest =>
      simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
        List.tail_cons]
      rw [show (⟨_, _, toBytes c, toBytes c, _, toBytes c, [], []⟩ : ConsScanState (List UInt8)) =
        mapSt ⟨_, _, c, c, _, c, [], []⟩ from rfl, hscan]
      dsimp only [mapSt]
      rw [← List.map_take, ← List.map_take, ← List.map_drop, ← List.map_drop, ← List.map_reverse,
        ← List.map_reverse, show leafHash (fun xs => toBytes (H xs)) leaf₁ =
          toBytes (leafHash H leaf₁) from rfl,
        show leafHash (fun xs => toBytes (H xs)) leaf₂ = toBytes (leafHash H leaf₂) from rfl,
        foldInclusion_toBytes, foldInclusion_toBytes]
      cases foldInclusion H toBytes _ _ (leafHash H leaf₁) (incProof₁.take _) <;>
      cases foldInclusion H toBytes _ _ (leafHash H leaf₂) (incProof₂.take _) <;> try rfl
      simp only [Option.map_some, Option.isSome_some, Option.getD_some, ↓reduceIte, hinj.ne_iff,
        extractFoldInclusionCollision_toBytes hinj, extractTwoInclusionCollision_toBytes hinj]
      split_ifs <;> rfl

/-! ### Probabilistic game and CRHF reduction for untrusted-STH CT leaf-level non-equivocation -/

/-- Output of an untrusted-STH RFC 9162 CT leaf-level equivocation adversary: binary tree sizes
`size₁`, `size₂` and target position `index`, untrusted STH roots `root₁`, `root₂`, two claimed
distinct leaves `leaf₁`, `leaf₂`, a consistency proof, and two inclusion proofs (no leaf lists). -/
@[ext]
structure CTSTHLeafEquivocationOutput (D : Type) where
  /-- Earlier STH tree size (encoded in binary via `encNat`). -/
  size₁ : ℕ
  /-- Later STH tree size (encoded in binary via `encNat`). -/
  size₂ : ℕ
  /-- Target leaf position (encoded in binary via `encNat`). -/
  index : ℕ
  /-- Untrusted earlier STH root digest. -/
  root₁ : D
  /-- Untrusted later STH root digest. -/
  root₂ : D
  /-- Claimed leaf at `index` under `root₁`. -/
  leaf₁ : List UInt8
  /-- Claimed distinct leaf at `index` under `root₂`. -/
  leaf₂ : List UInt8
  /-- Claimed RFC 9162 consistency proof between `(size₁, root₁)` and `(size₂, root₂)`. -/
  consProof : List D
  /-- Claimed RFC 9162 inclusion proof for `leaf₁` under `(size₁, root₁)`. -/
  incProof₁ : List D
  /-- Claimed RFC 9162 inclusion proof for `leaf₂` under `(size₂, root₂)`. -/
  incProof₂ : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `CTSTHLeafEquivocationOutput D` with binary `encNat` sizes and index. -/
enc_structure encCTSTHLeafEquivocationOutput (D : Type) (encD : D ↪ List Bool) :
    CTSTHLeafEquivocationOutput D where
  size₁ : encNat, size₂ : encNat, index : encNat, root₁ : encD, root₂ : encD,
  leaf₁ : encUInt8List, leaf₂ : encUInt8List,
  consProof : (encList encD), incProof₁ : (encList encD), incProof₂ : (encList encD)

/-- An untrusted-STH CT leaf-equivocation adversary receives `(n, d)` and outputs a
`CTSTHLeafEquivocationOutput (Digest d)`. -/
abbrev CTSTHLeafEquivocator (Param : Type) (Digest : Param → Type) :=
  (n : ℕ) → (d : Param) → ProbComp (CTSTHLeafEquivocationOutput (Digest d))

/-- Winning condition for the untrusted-STH CT leaf-level non-equivocation game: `index < size₁`,
`leaf₁ ≠ leaf₂`, `verifyConsistency` accepts `(size₁, size₂, root₁, root₂, consProof)`, and
`verifyInclusion` accepts both `(index, size₁, leaf₁, incProof₁, root₁)` and
`(index, size₂, leaf₂, incProof₂, root₂)`. -/
@[expose] def isCTSTHLeafEquivocation {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : CTSTHLeafEquivocationOutput D) : Bool :=
  decide (out.index < out.size₁ ∧ out.leaf₁ ≠ out.leaf₂) &&
    verifyConsistency H toBytes out.size₁ out.size₂ out.root₁ out.root₂ out.consProof &&
    verifyInclusion H toBytes out.index out.size₁ out.leaf₁ out.incProof₁ out.root₁ &&
    verifyInclusion H toBytes out.index out.size₂ out.leaf₂ out.incProof₂ out.root₂

/-- Propositional characterization of `isCTSTHLeafEquivocation`. -/
@[simp]
theorem isCTSTHLeafEquivocation_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : CTSTHLeafEquivocationOutput D} :
    isCTSTHLeafEquivocation H toBytes out = true ↔
      out.index < out.size₁ ∧ out.leaf₁ ≠ out.leaf₂ ∧
      verifyConsistency H toBytes out.size₁ out.size₂ out.root₁ out.root₂ out.consProof = true ∧
      verifyInclusion H toBytes out.index out.size₁ out.leaf₁ out.incProof₁ out.root₁ = true ∧
      verifyInclusion H toBytes out.index out.size₂ out.leaf₂ out.incProof₂ out.root₂ = true := by
  simp only [isCTSTHLeafEquivocation, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Untrusted-STH CT leaf-level non-equivocation game**: draw `d ← setup n`, run `adversary n d`,
and accept when its output satisfies `isCTSTHLeafEquivocation` under
`fun xs => H d (encUInt8List xs)`. -/
@[expose] noncomputable def ctSTHLeafEquivocationGame {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : CTSTHLeafEquivocator Param Digest) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isCTSTHLeafEquivocation (fun xs => H d (encUInt8List xs)) (toBytes d) out

/-- Asymptotic untrusted-STH leaf-level non-equivocation of RFC 9162 CT v2 logs for a
parameter-indexed digest family `Digest : Param → Type`: every uniform strict PPT
`CTSTHLeafEquivocator` (with binary `encNat` sizes and index) wins `ctSTHLeafEquivocationGame`
with negligible probability. -/
abbrev CTSTHLeafEquivocationFree {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8) : Prop :=
  Game.Indistinguishable
    (ctSTHLeafEquivocationGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam)
        (Cslib.Encoding.encSigma encParam fun d =>
          encCTSTHLeafEquivocationOutput (Digest d) (encDigest d))
        (fun p => Sigma.mk p.2 <$> adversary p.1 p.2))

/-- Explicit collision-finding reduction from a `CTSTHLeafEquivocator`: run `adversary n d`,
serialize digests via `toBytes d`, and invoke `extractSTHLeafEquivocationCollision`. -/
def ctSTHLeafEquivocatorToCollisionFinder {Param : Type} {Digest : Param → Type}
    (H : (d : Param) → List Bool → Digest d) (toBytes : (d : Param) → Digest d → List UInt8)
    (adversary : CTSTHLeafEquivocator Param Digest) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractSTHLeafEquivocationCollision
      (fun xs => toBytes d (H d (encUInt8List xs))) id
      out.size₁ out.size₂ out.index (toBytes d out.root₁) out.leaf₁ out.leaf₂
      (out.consProof.map (toBytes d)) (out.incProof₁.map (toBytes d))
      (out.incProof₂.map (toBytes d)))

/-- **Zero-loss untrusted-STH CT leaf-level non-equivocation reduction**: for every security
parameter `n` and adversary, the untrusted-STH leaf-equivocation probability is at most the
`collisionGameFor` probability of `ctSTHLeafEquivocatorToCollisionFinder`. -/
theorem succProbability_ctSTHLeafEquivocationGame_le_collisionGameFor
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param) (H : (d : Param) → List Bool → Digest d)
    (toBytes : (d : Param) → Digest d → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (adversary : CTSTHLeafEquivocator Param Digest) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (ctSTHLeafEquivocationGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor setup H valid
        (ctSTHLeafEquivocatorToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [ctSTHLeafEquivocationGame, collisionGameFor, Game.withSetup, collisionExperiment,
    ctSTHLeafEquivocatorToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isCTSTHLeafEquivocation (fun xs => H d (encUInt8List xs)) (toBytes d) out
  · simp
  · obtain ⟨hi, hne, hcons, hinc₁, hinc₂⟩ := isCTSTHLeafEquivocation_eq_true_iff.mp hwin
    obtain ⟨u, v, hcol, huv, hHeq⟩ :=
      extractSTHLeafEquivocationCollision_spec (hpair d) hi hne hcons hinc₁ hinc₂
    rw [← extractSTHLeafEquivocationCollision_toBytes
      (injective_toBytes_of_digestPairInjective (hpair d))] at hcol
    simp [hcol, unwrapCollisionPair, isCollisionFor, hvalid d hd,
      encUInt8List.injective.ne huv, hHeq]

private theorem ctSTHLeafEquivocationView_polyTime {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (encDigest : (d : Param) → Digest d ↪ List Bool) :
    ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, CTSTHLeafEquivocationOutput (Digest d)) =>
        (q.2.1, (⟨q.2.2.size₁, q.2.2.size₂, q.2.2.index,
          encDigest q.2.1 q.2.2.root₁, encDigest q.2.1 q.2.2.root₂,
          q.2.2.leaf₁, q.2.2.leaf₂,
          q.2.2.consProof.map (encDigest q.2.1), q.2.2.incProof₁.map (encDigest q.2.1),
          q.2.2.incProof₂.map (encDigest q.2.1)⟩ : CTSTHLeafEquivocationOutput (List Bool))))
      (encProd (encProd encUnary encParam) (Cslib.Encoding.encSigma encParam fun d =>
        encCTSTHLeafEquivocationOutput (Digest d) (encDigest d)))
      (encProd encParam (encCTSTHLeafEquivocationOutput (List Bool) encBits)) :=
  (ComputableInPolyTime.snd _ _).of_enc_eq fun q => by
    simp only [Cslib.Encoding.encSigma_apply, encProd_apply,
      encCTSTHLeafEquivocationOutput_apply, encCTSTHLeafEquivocationOutputFields, encBits_apply,
      encList_eq_encList_bits_map (encDigest q.2.1)]

/-- **PPT efficiency witness for `ctSTHLeafEquivocatorToCollisionFinder`**: uniform strict PPT
whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_ctSTHLeafEquivocatorToCollisionFinder {Param : Type} {Digest : Param → Type}
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {H : (d : Param) → List Bool → Digest d} {toBytes : (d : Param) → Digest d → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    {adversary : CTSTHLeafEquivocator Param Digest}
    (hAdv : IsPPTOn (encProd encUnary encParam)
      (Cslib.Encoding.encSigma encParam fun d =>
        encCTSTHLeafEquivocationOutput (Digest d) (encDigest d))
      (fun p => Sigma.mk p.2 <$> adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ctSTHLeafEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) := by
  have hview := ctSTHLeafEquivocationView_polyTime encParam encDigest
  have hDlenBytes := exists_poly_length_depToBytes_hash hDlen htoBytes
  have hHBytes :=
    computableInPolyTime_depDigest_toBytes htoBytes (.fst encParam encBits) hH fun _ => rfl
  have hs₁ := encCTSTHLeafEquivocationOutput_size₁_polyTime (List Bool) encBits hview.snd'
  have hs₂ := encCTSTHLeafEquivocationOutput_size₂_polyTime (List Bool) encBits hview.snd'
  have hidx := encCTSTHLeafEquivocationOutput_index_polyTime (List Bool) encBits hview.snd'
  have hr₁ := computableInPolyTime_depDigest_toBytes htoBytes hview.fst'
    (z := fun q => q.2.2.root₁)
    (encCTSTHLeafEquivocationOutput_root₁_polyTime _ _ hview.snd') fun _ => rfl
  have hlf₁ := encCTSTHLeafEquivocationOutput_leaf₁_polyTime (List Bool) encBits hview.snd'
  have hlf₂ := encCTSTHLeafEquivocationOutput_leaf₂_polyTime (List Bool) encBits hview.snd'
  have hcons := computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
    (encCTSTHLeafEquivocationOutput_consProof_polyTime _ _ hview.snd') fun _ => rfl
  have hinc₁ := computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
    (encCTSTHLeafEquivocationOutput_incProof₁_polyTime _ _ hview.snd') fun _ => rfl
  have hinc₂ := computableInPolyTime_depDigestList_toBytes htoBytes hview.fst'
    (encCTSTHLeafEquivocationOutput_incProof₂_polyTime _ _ hview.snd') fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Param) × (Σ d : Param, CTSTHLeafEquivocationOutput (Digest d)) =>
        unwrapCollisionPair (extractSTHLeafEquivocationCollision
          (byteHash (fun d x => toBytes d (H d x)) q.2.1) id
          q.2.2.size₁ q.2.2.size₂ q.2.2.index (toBytes q.2.1 q.2.2.root₁) q.2.2.leaf₁ q.2.2.leaf₂
          (q.2.2.consProof.map (toBytes q.2.1)) (q.2.2.incProof₁.map (toBytes q.2.1))
          (q.2.2.incProof₂.map (toBytes q.2.1))))
      (encProd (encProd encUnary encParam) (Cslib.Encoding.encSigma encParam fun d =>
        encCTSTHLeafEquivocationOutput (Digest d) (encDigest d)))
      (encProd encBits encBits) := by
    have _ := computableInPolyTime_extractSTHLeafEquivocationCollision hHBytes hDlenBytes .id'
      hview.fst' hs₁ hs₂ hidx hr₁ hlf₁ hlf₂ hcons hinc₁ hinc₂
    exact computableInPolyTime_unwrapCollisionPair.comp (by realize_ppt)
  exact (hAdv.map_pair hstep).congr fun p => by
    simp only [ctSTHLeafEquivocatorToCollisionFinder, pmf_norm]
    rfl

/-- **Asymptotic untrusted-STH CT leaf-level non-equivocation from collision resistance**: if `H`
is `CollisionResistantForOn` for a parameter-indexed digest family `Digest : Param → Type` under
`setup` on a domain eventually containing all byte-aligned inputs, `H` and `toBytes` are
polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d)` holds for all `d`, then
untrusted-STH RFC 9162 monitoring is asymptotically leaf-equivocation-free
(`CTSTHLeafEquivocationFree`). -/
theorem ctSTHLeafEquivocationFree_of_collisionResistantForOn {Param : Type}
    {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {encDigest : (d : Param) → Digest d ↪ List Bool}
    {setup : ℕ → PMF Param} {H : (d : Param) → List Bool → Digest d}
    {toBytes : (d : Param) → Digest d → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x,
      (encDigest d (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime (fun p : Σ d : Param, Digest d => toBytes p.1 p.2)
      (Cslib.Encoding.encSigma encParam encDigest) encUInt8List)
    (hpair : ∀ d, DigestPairInjective (fun xs => H d (encUInt8List xs)) (toBytes d))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    CTSTHLeafEquivocationFree encParam encDigest setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (ctSTHLeafEquivocatorToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_ctSTHLeafEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_ctSTHLeafEquivocationGame_le_collisionGameFor setup H toBytes valid
        hpair adversary n hn

end Cslib.Crypto.Protocols.Transparency
