/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Adaptive interactive two-session partial blindness for Abe–Okamoto signatures

This module establishes adaptive interactive two-session partial blindness for the Abe–Okamoto
CRYPTO 2000 partially blind Schnorr-OR signature construction over a
`DecodablePrimeOrderGroupFamily` against arbitrarily interleaved (concurrent or sequential)
malicious signers, together with a sharp boundary refutation showing that the shared-tag condition
`z₀ = z₁` is necessary:

1. **Exact ideal concurrent partial blindness (`pbsTwoSessionWordIdealView_false_eq_true`)**: for
   any shared canonical tag `z`, any messages `(m₀, m₁)`, any hash function `H`, and **any**
   stateful adaptive malicious word signer `PbsWordBlindSigner` emitting arbitrary raw wire
   `PbsCommitPairWord` commitments and `PbsSignerRespWord` responses in arbitrary interleaving
   (with move-1 `pbsCommitValid` subgroup validation aborting invalid sessions with `none` before
   blinding, and without requiring `ViewValid` from the signer or any efficiency bound on the
   signer or distinguisher), swapping `(m₀, m₁)` induces identical `PbsWordBlindnessView`
   distributions in the ideal blinding model (`0` advantage).
2. **Concrete and asymptotic word-level partial blindness (`closeTo_pbsTwoSessionWordView`,
   `advantage_pbsTwoSessionWordGame_le`, `negligible_pbsTwoSessionWordGame`)**: with
   `F.pbsSampleNonzeroBlindingCoins n d`, the real view stays within statistical distance
   `12 / 2 ^ n` of the ideal view, giving distinguishing advantage at most `24 / 2 ^ n` and
   negligible advantage asymptotically.
3. **Shared-tag necessity (`not_partialBlindness_diffTag`)**: whenever `z₀ ≠ 0`, `z₁ ≠ 0`, and
   `z₀ ≠ z₁`, there exist `(pk, m₀, m₁, H, signer, D)` achieving exact distinguishing advantage `1`
   at every security parameter `n`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordBlindSigner`: stateful adaptive malicious signer
  engaging in two arbitrarily interleaved (concurrent or sequential) blind-signing sessions.
* `Cslib.Crypto.PrimeOrderGroupFamily.PbsWordBlindnessView`: full distinguisher view (both blinded
  challenges, final signer state, and canonical-order output signatures on valid transcripts).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordIdealView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionDiffTagWordView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordGame`: ideal, general-tag,
  shared-tag, and distinguisher concurrent partial blindness experiments.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.pbsTwoSessionWordIdealView_false_eq_true`: exact (`0`
  advantage) ideal concurrent two-session partial blindness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.closeTo_pbsTwoSessionWordView`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_pbsTwoSessionWordGame_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.negligible_pbsTwoSessionWordGame`:
  statistical-distance, concrete advantage (`≤ 24 / 2 ^ n`), and asymptotic negligibility bounds
  against arbitrary concurrent signers.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_partialBlindness_diffTag`: exact advantage-`1`
  boundary refutation when the two sessions use distinct nonzero tags `z₀ ≠ z₁`.

## Implementation notes

The proof of `pbsTwoSessionWordIdealView_false_eq_true` never relies on the signer following the
protocol or running the two sessions sequentially. Given any opening session selector `first`,
session commitments, and responses `(r₀, r₁)` (which may depend jointly on both blinded challenges
`(e₀, e₁)`), we exchange the `tsum` over the signer's adaptive transitions with the finite sum over
blinding coins `(bc₀, bc₁)` (`tsum_wordView_reorder`) and evaluate the inner blinding-coin mass
directly by factoring the double sum via `Finset.sum_mul_sum` (`sessionPairMass_symm`):

* When either transcript fails `pbsCommitValid` or `wordViewValid`, invalid move-1 commitments
  abort deterministically with `none`, while on canonical commitments the bijection
  `blindChallengeEquiv` (fixing `(t₁, t₂)` and shifting `(t₃, t₄)` along the `b`-branch) shows each
  blinded challenge is individually uniform in `ZMod q` (`sum_wordBlindChallenge_eq`), so the
  session challenge mass (`stepChalMass_eq`) and output mass on `sigs = none` are independent of
  `(m₀, m₁)`.
* When both transcripts pass `wordViewValid`, `pbsIdealNonzeroBlindingCoins` assigns exact uniform
  mass `(q ^ 2 * (q - 1) ^ 2)⁻¹` to the unique `matchBlinding` tuple for every candidate canonical
  valid signature `SessionAcceptsSig` with non-identity commitments on both branches (and `0`
  otherwise), with zero bias toward any group element (`sum_wordBlindChallenge_unblind_eq`),
  depending solely on `(pk, z, msg, H, sig)` so the joint mass factors symmetrically in `(m₀, m₁)`
  (`sessionPairMass_symm`).

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.7.2 and 19.8.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open scoped ENNReal NNReal

/-- An arbitrary stateful randomized cheating word signer engaging in two arbitrarily interleaved
(concurrent or sequential) three-move blind-signing sessions: `init` chooses which session to open
first (`false` opens session `0` first, `true` opens session `1` first) together with that
session's raw wire commitment `PbsCommitPairWord` and initial state; `mid` reads the first
session's blinded challenge (`none` if the user aborted on an invalid move-1 commitment) and
outputs the second session's raw wire commitment and intermediate state; and `finish` reads the
second session's blinded challenge (`none` on move-1 abort) and outputs canonical-order responses
`(resp₀, resp₁)` together with the final signer state. -/
structure PbsWordBlindSigner (St₀ St₁ St₂ : Type) where
  /-- Opening session selector (`false` opens session `0` first, `true` opens session `1` first),
  first-opened session raw wire commitment, and initial state. -/
  init : PMF (Bool × PbsCommitPairWord × St₀)
  /-- Second-opened session raw wire commitment and intermediate state after seeing the first
  challenge (`none` if move-1 commitment validation aborted). -/
  mid : St₀ → Option (List Bool) → PMF (PbsCommitPairWord × St₁)
  /-- Canonical-order responses `(resp₀, resp₁)` and final adversary state after seeing both
  blinded challenges (`none` if move-1 commitment validation aborted). -/
  finish : St₁ → Option (List Bool) → PMF (PbsSignerRespWord × PbsSignerRespWord × St₂)

/-- Complete distinguisher view in the two-session partial blindness experiment: both blinded
challenges sent to the signer (`none` on move-1 commitment validation abort), the signer's final
state, and canonical-order `(m₀, m₁)` output signatures when both sessions validate and satisfy
`pbsViewValidWord` (or `none` on cheat/abort). -/
structure PbsWordBlindnessView (St₂ : Type) where
  /-- Blinded challenge sent in session `0` (`none` if move-1 commitment failed validation). -/
  chal₀ : Option (List Bool)
  /-- Blinded challenge sent in session `1` (`none` if move-1 commitment failed validation). -/
  chal₁ : Option (List Bool)
  /-- Final internal state of the malicious signer. -/
  st : St₂
  /-- Unblinded signatures `(sig_m₀, sig_m₁)` if both sessions pass `pbsViewValidWord`. -/
  sigs : Option (PbsSignatureWord × PbsSignatureWord)

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig PrimeOrderGroupFamily
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Ideal and word-level two-session blindness games -/

private noncomputable def wordBlindChallenge (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bc : BlindingCoins (F.order d)) : ZMod (F.order d) :=
  blindChallenge (fun a b z' m => ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d ⟨a, b⟩,
    F.encode d z', m)))) (F.generator d) pk z msg cm bc

private noncomputable def wordBlindChallengeWord (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bc : BlindingCoins (F.order d)) : List Bool :=
  (wordBlindChallenge F d pk z msg H cm bc).val.bits

private noncomputable def wordUnblind (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : BlindingCoins (F.order d)) : PbsSignatureWord :=
  F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp) bc)

private def wordViewValid (d : F.Desc) (pk z : F.Carrier d)
    (cm : PbsCommitPairWord) (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  F.pbsViewValidWord d (F.encode d pk) (F.encode d z) cm e resp

private noncomputable def wordViewSigs (d : F.Desc) (pk z : F.Carrier d)
    (cm₀ cm₁ : PbsCommitPairWord) (c₀ c₁ : Option (List Bool))
    (r₀ r₁ : PbsSignerRespWord) (bc₀ bc₁ : BlindingCoins (F.order d))
    (swap : Bool) : Option (PbsSignatureWord × PbsSignatureWord) :=
  match c₀, c₁ with
  | some e₀, some e₁ =>
    if wordViewValid F d pk z cm₀ e₀ r₀ && wordViewValid F d pk z cm₁ e₁ r₁ then
      some (cond swap (wordUnblind F d r₁ bc₁, wordUnblind F d r₀ bc₀)
        (wordUnblind F d r₀ bc₀, wordUnblind F d r₁ bc₁))
    else
      none
  | _, _ => none

private noncomputable def idealBlindStep (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : PbsCommitPairWord) :
    PMF (Option (List Bool) × BlindingCoins (F.order d)) :=
  match F.decode d cm.a, F.decode d cm.b with
  | some a, some b' =>
    (F.pbsIdealNonzeroBlindingCoins d pk z ⟨a, b'⟩).map fun bc =>
      (some (wordBlindChallengeWord F d pk z msg H ⟨a, b'⟩ bc), bc)
  | _, _ => PMF.pure (none, ⟨0, 0, 0, 0⟩)

private noncomputable def realBlindStep (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : PbsCommitPairWord) :
    PMF (Option (List Bool) × PbsBlindingCoinsWord) :=
  if F.pbsCommitValid d cm then (do
    let bc ← ProbComp.eval (F.pbsSampleNonzeroBlindingCoins n d (F.encode d pk)
      (F.encode d z) cm)
    let cm' := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d z) cm bc
    let e := F.pbsBlindChallengeWord d (H (encPbsHashInput (cm', F.encode d z, msg))) bc
    PMF.pure (some e, bc))
  else PMF.pure (none, ⟨[], [], [], []⟩)

/-- Ideal two-session adaptive concurrent partial blindness view using canonical move-1 commitment
validation (`F.decode` on `cm.a` and `cm.b`, aborting with `none` on non-canonical wire words) and
exact uniform non-identity blinding coins `pbsIdealNonzeroBlindingCoins` (realized by randomized
nonzero shifts on both OR branches). -/
@[expose] noncomputable def pbsTwoSessionWordIdealView (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let h : F.Carrier d → F.Carrier d → F.Carrier d → List Bool → ZMod (F.order d) :=
    fun a b' z' m => ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d ⟨a, b'⟩,
      F.encode d z', m)))
  let ⟨first, cmFirst, st₀⟩ ← signer.init
  let msgFirst := if first then msg₁ else msg₀
  let msgSecond := if first then msg₀ else msg₁
  let ⟨eFirst, bcFirst⟩ ← (match F.decode d cmFirst.a, F.decode d cmFirst.b with
    | some a, some b' =>
      (F.pbsIdealNonzeroBlindingCoins d pk z ⟨a, b'⟩).map fun bc =>
        (some (blindChallenge h (F.generator d) pk z msgFirst ⟨a, b'⟩ bc).val.bits, bc)
    | _, _ => PMF.pure (none, ⟨0, 0, 0, 0⟩))
  let ⟨cmSecond, st₁⟩ ← signer.mid st₀ eFirst
  let ⟨eSecond, bcSecond⟩ ← (match F.decode d cmSecond.a, F.decode d cmSecond.b with
    | some a, some b' =>
      (F.pbsIdealNonzeroBlindingCoins d pk z ⟨a, b'⟩).map fun bc =>
        (some (blindChallenge h (F.generator d) pk z msgSecond ⟨a, b'⟩ bc).val.bits, bc)
    | _, _ => PMF.pure (none, ⟨0, 0, 0, 0⟩))
  let ⟨resp₀, resp₁, st₂⟩ ← signer.finish st₁ eSecond
  let (cm₀, cm₁) := if first then (cmSecond, cmFirst) else (cmFirst, cmSecond)
  let (bc₀, bc₁) := if first then (bcSecond, bcFirst) else (bcFirst, bcSecond)
  let (e₀, e₁) := if first then (eSecond, eFirst) else (eFirst, eSecond)
  let sigs := match e₀, e₁ with
    | some c₀, some c₁ =>
      let ok := F.pbsViewValidWord d (F.encode d pk) (F.encode d z) cm₀ c₀ resp₀ &&
        F.pbsViewValidWord d (F.encode d pk) (F.encode d z) cm₁ c₁ resp₁
      let s₀ := F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp₀) bc₀)
      let s₁ := F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp₁) bc₁)
      if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none
    | _, _ => none
  return ⟨e₀, e₁, st₂, sigs⟩

/-- Real word-level two-session adaptive concurrent partial blindness view with explicit session
tags `(z₀, z₁)`, enforcing canonical move-1 subgroup membership `F.pbsCommitValid` (`F.isElem` on
both commitment coordinates, aborting with `none` before blinding on invalid wire words), matching
the `pbsSampleNonzeroBlindingCoins` blinding step of `pbsSignSessionHonest`, and used to show both
shared-tag blindness (`z₀ = z₁`) and the distinct-tag refutation. -/
@[expose] noncomputable def pbsTwoSessionDiffTagWordView (n : ℕ) (d : F.Desc)
    (pk z₀ z₁ : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let ⟨first, cmFirst, st₀⟩ ← signer.init
  let zFirst := if first then z₁ else z₀
  let zSecond := if first then z₀ else z₁
  let msgFirst := if first then msg₁ else msg₀
  let msgSecond := if first then msg₀ else msg₁
  let ⟨eFirst, bcFirst⟩ ← (if F.pbsCommitValid d cmFirst then (do
      let bc ← ProbComp.eval (F.pbsSampleNonzeroBlindingCoins n d (F.encode d pk)
        (F.encode d zFirst) cmFirst)
      let cm' := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d zFirst) cmFirst bc
      let e := F.pbsBlindChallengeWord d
        (H (encPbsHashInput (cm', F.encode d zFirst, msgFirst))) bc
      PMF.pure (some e, bc))
    else PMF.pure (none, ⟨[], [], [], []⟩))
  let ⟨cmSecond, st₁⟩ ← signer.mid st₀ eFirst
  let ⟨eSecond, bcSecond⟩ ← (if F.pbsCommitValid d cmSecond then (do
      let bc ← ProbComp.eval (F.pbsSampleNonzeroBlindingCoins n d (F.encode d pk)
        (F.encode d zSecond) cmSecond)
      let cm' := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d zSecond) cmSecond bc
      let e := F.pbsBlindChallengeWord d
        (H (encPbsHashInput (cm', F.encode d zSecond, msgSecond))) bc
      PMF.pure (some e, bc))
    else PMF.pure (none, ⟨[], [], [], []⟩))
  let ⟨resp₀, resp₁, st₂⟩ ← signer.finish st₁ eSecond
  let (cm₀, cm₁) := if first then (cmSecond, cmFirst) else (cmFirst, cmSecond)
  let (bc₀, bc₁) := if first then (bcSecond, bcFirst) else (bcFirst, bcSecond)
  let (e₀, e₁) := if first then (eSecond, eFirst) else (eFirst, eSecond)
  let sigs := match e₀, e₁ with
    | some c₀, some c₁ =>
      let ok := F.pbsViewValidWord d (F.encode d pk) (F.encode d z₀) cm₀ c₀ resp₀ &&
        F.pbsViewValidWord d (F.encode d pk) (F.encode d z₁) cm₁ c₁ resp₁
      let s₀ := F.pbsUnblindWord d resp₀ bc₀
      let s₁ := F.pbsUnblindWord d resp₁ bc₁
      if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none
    | _, _ => none
  return ⟨e₀, e₁, st₂, sigs⟩

/-- Real word-level two-session adaptive partial blindness view on a shared tag `z`. -/
@[expose] noncomputable def pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) :=
  F.pbsTwoSessionDiffTagWordView n d pk z z m₀ m₁ H signer b

/-- Boolean partial-blindness distinguishing experiment for a distinguisher `D`. -/
@[expose] noncomputable def pbsTwoSessionWordGame (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) (b : Bool) : Game :=
  (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b).bind D

/-! ### Exact blinding-coin mass factorization -/

section MassAnalysis

variable (d : F.Desc) (pk z : F.Carrier d)

/-- Bijection showing that for fixed `(pk, z, msg, H, cm)`, the blinded challenge under
`pbsIdealNonzeroBlindingCoins` is uniformly distributed over `ZMod (F.order d)`: the non-identity
condition `(a' ≠ 0 ∧ b' ≠ 0)` depends only on `(t₁, t₂, t₃ + α * t₄)`, while `t₄` randomizes
`e = H(a', b', z, msg) - t₂ - t₄` bijectively. -/
private noncomputable def blindChallengeEquiv (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) :
    BlindingCoins (F.order d) ≃
      (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
  let α := Classical.choose (F.smul_generator_surjective d z)
  have hα : α • F.generator d = z := Classical.choose_spec (F.smul_generator_surjective d z)
  let h : CommitPair (F.Carrier d) → ZMod (F.order d) := fun cm' =>
    ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d cm', F.encode d z, msg)))
  have hcm (t₁ t₂ t₃ t₄ : ZMod (F.order d)) :
      blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩ =
        ⟨cm.a + t₁ • F.generator d + t₂ • pk, cm.b + (t₃ + α * t₄) • F.generator d⟩ := by
    ext
    · rfl
    · simp only [blindCommit, ← hα]
      module
  { toFun := fun bc =>
      (bc.t₁, bc.t₂, bc.t₃ + α * bc.t₄, wordBlindChallenge F d pk z msg H cm bc)
    invFun := fun ⟨t₁, t₂, v, e⟩ =>
      let t₄ := h ⟨cm.a + t₁ • F.generator d + t₂ • pk, cm.b + v • F.generator d⟩ - t₂ - e
      ⟨t₁, t₂, v - α * t₄, t₄⟩
    left_inv := fun ⟨t₁, t₂, t₃, t₄⟩ => by
      have ht₄ : h ⟨cm.a + t₁ • F.generator d + t₂ • pk, cm.b + (t₃ + α * t₄) • F.generator d⟩ -
          t₂ - wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ = t₄ := by
        simp only [wordBlindChallenge, blindChallenge, hcm]
        ring
      ext <;> simp [ht₄]
    right_inv := fun ⟨t₁, t₂, v, e⟩ => by
      let t₄ := h ⟨cm.a + t₁ • F.generator d + t₂ • pk, cm.b + v • F.generator d⟩ - t₂ - e
      have hv : v - α * t₄ + α * t₄ = v := sub_add_cancel _ _
      have he : wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, v - α * t₄, t₄⟩ = e := by
        simp only [wordBlindChallenge, blindChallenge, hcm, hv]
        dsimp only [t₄]
        ring
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext hv he)) }

private theorem sum_wordBlindChallenge_eq (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (e : ZMod (F.order d)) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e then
        F.pbsIdealNonzeroBlindingCoins d pk z cm bc else 0) =
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  set α := Classical.choose (F.smul_generator_surjective d z)
  have hα : α • F.generator d = z := Classical.choose_spec (F.smul_generator_surjective d z)
  obtain ⟨cA, hcA⟩ := F.smul_generator_surjective d cm.a
  obtain ⟨cPK, hcPK⟩ := F.smul_generator_surjective d pk
  obtain ⟨cB, hcB⟩ := F.smul_generator_surjective d cm.b
  dsimp only at hcA hcPK hcB
  let w : ℝ≥0∞ := ((((F.order d : ℝ≥0) ^ 2 * ((F.order d - 1 : ℕ) : ℝ≥0) ^ 2)⁻¹ : ℝ≥0))
  let fA (t₁ t₂ : ZMod (F.order d)) : ℝ≥0∞ := if t₁ ≠ -cA - t₂ * cPK then 1 else 0
  let fB (v : ZMod (F.order d)) : ℝ≥0∞ := if v ≠ -cB then 1 else 0
  let fE (e' : ZMod (F.order d)) : ℝ≥0∞ := if e' = e then 1 else 0
  rw [Fintype.sum_equiv (blindChallengeEquiv F d pk z msg H cm) _
    (fun p => fA p.1 p.2.1 * (fB p.2.2.1 * (fE p.2.2.2 * w)))]
  · rw [show (∑ p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d),
          fA p.1 p.2.1 * (fB p.2.2.1 * (fE p.2.2.2 * w))) =
        (∑ t₁, ∑ t₂, fA t₁ t₂) * ((∑ v, fB v) * ((∑ e', fE e') * w)) by
      simp only [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]]
    simp only [fA, fB, fE, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
    have hcardNe (c : ZMod (F.order d)) :
        (∑ x : ZMod (F.order d), if x ≠ c then (1 : ℝ≥0∞) else 0) =
          ((F.order d - 1 : ℕ) : ℝ≥0∞) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card]
    rw [Finset.sum_comm]
    simp_rw [hcardNe, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    have hqm0 : ((F.order d - 1 : ℕ) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (F.prime_order d).one_lt).ne'
    simp only [w]
    rw [← ENNReal.coe_natCast (F.order d), ← ENNReal.coe_natCast (F.order d - 1),
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_inv hq0]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by field_simp)
  · rintro ⟨t₁, t₂, t₃, t₄⟩
    rw [F.pbsIdealNonzeroBlindingCoins_apply]
    have hA : (blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩).a ≠ 0 ↔
        t₁ ≠ -cA - t₂ * cPK := by
      have ha : (blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩).a =
          (cA + t₁ + t₂ * cPK) • F.generator d := by
        simp only [blindCommit, ← hcA, ← hcPK, smul_smul, ← add_smul]
      rw [ha, ne_eq, smul_eq_zero, or_iff_left (F.generator_ne_zero d)]
      exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have hB : (blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩).b ≠ 0 ↔
        t₃ + α * t₄ ≠ -cB := by
      have hb : (blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩).b =
          (cB + (t₃ + α * t₄)) • F.generator d := by
        rw [blindCommit, ← hcB, ← hα]
        module
      rw [hb, ne_eq, smul_eq_zero, or_iff_left (F.generator_ne_zero d)]
      exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have hαDef : Classical.choose (F.smul_generator_surjective d z) = α := rfl
    simp only [blindChallengeEquiv, Equiv.coe_fn_mk, hαDef, hA, hB, fA, fB, fE]
    by_cases he : wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ = e
    · simp only [he, ↓reduceIte, one_mul]
      by_cases ha : t₁ = -cA - t₂ * cPK <;> by_cases hb : t₃ + α * t₄ = -cB <;>
        simp only [ha, hb, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false,
          false_and, ↓reduceIte, ENNReal.coe_zero, one_mul, mul_zero, zero_mul, w]
    · simp only [he, ↓reduceIte, zero_mul, mul_zero]

/-- A word signature `sig` is accepted by a session on `(pk, z, msg, H)` when it is canonically
encoded, has non-identity reconstructed commitments on both OR branches, and its decoded scalars
satisfy `PartiallyBlindSig.verify`. -/
private structure SessionAcceptsSig (msg : List Bool) (H : List Bool → List Bool)
    (sig : PbsSignatureWord) : Prop where
  canonical : F.toPbsSignatureWord d (F.decodePbsSignature d sig) = sig
  nonIdentityA : (reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).a ≠ 0
  nonIdentityB : (reconCommit (F.generator d) pk z (F.decodePbsSignature d sig)).b ≠ 0
  valid : verify (fun a b z' m => ofBits (H (encPbsHashInput
    (F.toPbsCommitPairWord d ⟨a, b⟩, F.encode d z', m)))) (F.generator d) pk z msg
    (F.decodePbsSignature d sig)

/-- Exact unbiased blinding-coin probability mass for `sig` on `(pk, z, msg, H)`: `0` outside
`SessionAcceptsSig` and uniform `(q ^ 2 * (q - 1) ^ 2)⁻¹` on every accepting signature,
independent of `(cm, e, resp)` and with zero bias toward any commitment element. -/
private noncomputable def sessionSigMass (msg : List Bool) (H : List Bool → List Bool)
    (sig : PbsSignatureWord) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (SessionAcceptsSig F d pk z msg H sig) (Classical.propDecidable _)
    ((((F.order d : ℝ≥0) ^ 2 * ((F.order d - 1 : ℕ) : ℝ≥0) ^ 2)⁻¹ : ℝ≥0))
    0

private theorem sum_wordBlindChallenge_unblind_eq (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (e : ZMod (F.order d)) (resp : PbsSignerRespWord)
    (hv : wordViewValid F d pk z (F.toPbsCommitPairWord d cm) e.val.bits resp = true)
    (sig : PbsSignatureWord) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e ∧ wordUnblind F d resp bc = sig then
        F.pbsIdealNonzeroBlindingCoins d pk z cm bc else 0) =
      sessionSigMass F d pk z msg H sig := by
  classical
  have hvv : ViewValid (F.generator d) pk z cm e (F.decodePbsSignerResp d resp) := by
    simpa only [ofBits_bits, ZMod.natCast_zmod_val] using
      ((F.pbsViewValidWord_eq_true_iff d pk z cm e.val.bits resp).mp hv).2.2.2.2.2
  by_cases hsig : SessionAcceptsSig F d pk z msg H sig
  · set bcStar := matchBlinding (F.decodePbsSignerResp d resp) (F.decodePbsSignature d sig)
    have hcond (bc : BlindingCoins (F.order d)) :
        (wordBlindChallenge F d pk z msg H cm bc = e ∧ wordUnblind F d resp bc = sig) ↔
          bc = bcStar :=
      ⟨fun ⟨_, h2⟩ => eq_matchBlinding_of_unblind
        (by simpa [wordUnblind] using congrArg (F.decodePbsSignature d) h2),
       fun h => h ▸ ⟨blindChallenge_matchBlinding hvv hsig.valid,
         by simp [wordUnblind, bcStar, unblind_matchBlinding, hsig.canonical]⟩⟩
    simp_rw [hcond]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      F.pbsIdealNonzeroBlindingCoins_apply, bcStar, blindCommit_matchBlinding hvv]
    simp [sessionSigMass, hsig, hsig.nonIdentityA, hsig.nonIdentityB]
  · simp only [sessionSigMass, hsig, ↓reduceIte]
    refine Finset.sum_eq_zero fun bc _ => ?_
    rw [F.pbsIdealNonzeroBlindingCoins_apply]
    split_ifs with hcond hnz
    · exfalso
      obtain ⟨he, rfl⟩ := hcond
      have hvv' := he ▸ hvv
      have hrec : reconCommit (F.generator d) pk z
          (unblind (F.decodePbsSignerResp d resp) bc) = blindCommit (F.generator d) pk z cm bc := by
        ext <;> simp only [reconCommit, unblind, blindCommit, hvv'.commitA_eq, hvv'.commitB_eq,
          add_smul] <;> abel
      refine hsig ⟨by simp [wordUnblind], ?_, ?_, ?_⟩
      · simpa [wordUnblind, hrec] using hnz.1
      · simpa [wordUnblind, hrec] using hnz.2
      · rw [wordUnblind, decodePbsSignature_toWord, PartiallyBlindSig.verify, hrec]
        have hch := hvv'.chal_eq
        simp only [unblind, wordBlindChallenge, blindChallenge] at hch ⊢
        linear_combination hch
    · rfl
    · rfl

private theorem wordBlindChallengeWord_eq_iff (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d)) (c : List Bool) :
    wordBlindChallengeWord F d pk z msg H cm bc = c ↔
      (ofBits c : ZMod (F.order d)).val.bits = c ∧
        wordBlindChallenge F d pk z msg H cm bc = ofBits c :=
  ⟨fun hw => by
    have he : wordBlindChallenge F d pk z msg H cm bc = ofBits c := by
      simpa [wordBlindChallengeWord, ofBits_bits, ZMod.natCast_zmod_val] using
        congrArg (fun l => (ofBits l : ZMod (F.order d))) hw
    exact ⟨he ▸ hw, he⟩,
   fun ⟨hc, he⟩ => by simp only [wordBlindChallengeWord, he, hc]⟩

private noncomputable def stepChalMass (msg : List Bool) (H : List Bool → List Bool)
    (cm : PbsCommitPairWord) (c : Option (List Bool)) : ℝ≥0∞ :=
  ∑' p : Option (List Bool) × BlindingCoins (F.order d),
    idealBlindStep F d pk z msg H cm p * if p.1 = c then (1 : ℝ≥0∞) else 0

private theorem stepChalMass_eq (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    (cm : PbsCommitPairWord) (c : Option (List Bool)) :
    stepChalMass F d pk z m₀ H cm c = stepChalMass F d pk z m₁ H cm c := by
  unfold stepChalMass idealBlindStep
  cases hda : F.decode d cm.a with
  | none => rfl
  | some a =>
    cases hdb : F.decode d cm.b with
    | none => rfl
    | some b' =>
      have heval (msg : List Bool) :
          (∑' p, ((F.pbsIdealNonzeroBlindingCoins d pk z ⟨a, b'⟩).map fun bc =>
              (some (wordBlindChallengeWord F d pk z msg H ⟨a, b'⟩ bc), bc)) p *
              if p.1 = c then (1 : ℝ≥0∞) else 0) =
            match c with
            | none => 0
            | some w =>
              if (ofBits w : ZMod (F.order d)).val.bits = w then (F.order d : ℝ≥0∞)⁻¹ else 0 := by
        rw [Cslib.Probability.PMF.tsum_map_mul]
        cases c with
        | none => simp
        | some w =>
          simp only [Option.some.injEq, wordBlindChallengeWord_eq_iff, mul_ite, mul_one, mul_zero,
            tsum_fintype]
          by_cases hw : (ofBits w : ZMod (F.order d)).val.bits = w
          · simp only [hw, true_and, ↓reduceIte]
            exact sum_wordBlindChallenge_eq F d pk z msg H ⟨a, b'⟩ (ofBits w)
          · simp only [hw, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [heval m₀, heval m₁]

private theorem sum_idealBlindStep_unblind_eq (msg : List Bool) (H : List Bool → List Bool)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord)
    (hv : wordViewValid F d pk z (F.toPbsCommitPairWord d cm) e resp = true)
    (s : PbsSignatureWord) :
    (∑' p, idealBlindStep F d pk z msg H (F.toPbsCommitPairWord d cm) p *
      if p.1 = some e ∧ wordUnblind F d resp p.2 = s then (1 : ℝ≥0∞) else 0) =
    if (ofBits e : ZMod (F.order d)).val.bits = e then sessionSigMass F d pk z msg H s else 0 := by
  rcases cm with ⟨a, b'⟩
  dsimp only [idealBlindStep, toPbsCommitPairWord]
  rw [F.decode_encode, F.decode_encode, Cslib.Probability.PMF.tsum_map_mul]
  simp only [Option.some.injEq, wordBlindChallengeWord_eq_iff, mul_ite, mul_one, mul_zero,
    tsum_fintype]
  by_cases he : (ofBits e : ZMod (F.order d)).val.bits = e
  · simp only [he, true_and, ↓reduceIte]
    exact sum_wordBlindChallenge_unblind_eq F d pk z msg H ⟨a, b'⟩ (ofBits e) resp (he.symm ▸ hv) s
  · simp only [he, false_and, ↓reduceIte, Finset.sum_const_zero]

private theorem sessionPairMass_symm (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : PbsCommitPairWord) (c₀ c₁ : Option (List Bool))
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord)) :
    (∑' p₀, ∑' p₁, idealBlindStep F d pk z m₀ H cm₀ p₀ *
      (idealBlindStep F d pk z m₁ H cm₁ p₁ *
        (if p₀.1 = c₀ ∧ p₁.1 = c₁ ∧
            wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ p₀.2 p₁.2 false = sigs
         then (1 : ℝ≥0∞) else 0))) =
    (∑' p₀, ∑' p₁, idealBlindStep F d pk z m₁ H cm₀ p₀ *
      (idealBlindStep F d pk z m₀ H cm₁ p₁ *
        (if p₀.1 = c₀ ∧ p₁.1 = c₁ ∧
            wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ p₀.2 p₁.2 true = sigs
         then (1 : ℝ≥0∞) else 0))) := by
  have hfactor (μ₀ μ₁ : PMF (Option (List Bool) × BlindingCoins (F.order d)))
      (P₀ P₁ : Option (List Bool) × BlindingCoins (F.order d) → Prop)
      [DecidablePred P₀] [DecidablePred P₁] :
      (∑' p₀, ∑' p₁, μ₀ p₀ * (μ₁ p₁ * (if P₀ p₀ ∧ P₁ p₁ then (1 : ℝ≥0∞) else 0))) =
        (∑' p₀, μ₀ p₀ * if P₀ p₀ then 1 else 0) * (∑' p₁, μ₁ p₁ * if P₁ p₁ then 1 else 0) := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun p₀ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun p₁ => ?_
    by_cases h0 : P₀ p₀ <;> by_cases h1 : P₁ p₁ <;> simp [h0, h1]
  by_cases hok : ∃ e₀ e₁, c₀ = some e₀ ∧ c₁ = some e₁ ∧
      wordViewValid F d pk z cm₀ e₀ r₀ = true ∧ wordViewValid F d pk z cm₁ e₁ r₁ = true
  · rcases hok with ⟨e₀, e₁, rfl, rfl, hv₀, hv₁⟩
    have hcmOf {cm e r} (hv : wordViewValid F d pk z cm e r = true) :=
      (F.pbsCommitValid_eq_true_iff d cm).mp (Bool.eq_true_of_not_eq_false fun h =>
        Bool.false_ne_true
          ((F.pbsViewValidWord_eq_false_of_pbsCommitValid_eq_false d _ _ cm e r h).symm.trans hv))
    obtain ⟨cm₀', rfl⟩ := hcmOf hv₀
    obtain ⟨cm₁', rfl⟩ := hcmOf hv₁
    cases sigs with
    | none => simp [wordViewSigs, hv₀, hv₁]
    | some ss =>
      rcases ss with ⟨s₀, s₁⟩
      simp only [wordViewSigs, hv₀, hv₁, Bool.and_self, ↓reduceIte, Bool.cond_false, Bool.cond_true,
        Option.some.injEq, Prod.mk.injEq]
      simp_rw [and_comm (a := wordUnblind F d r₁ _ = s₀),
        show ∀ a b c d : Prop, (a ∧ b ∧ c ∧ d) ↔ (a ∧ c) ∧ (b ∧ d) from fun _ _ _ _ => by tauto]
      rw [hfactor _ _ (fun p => p.1 = some e₀ ∧ wordUnblind F d r₀ p.2 = s₀)
          (fun p => p.1 = some e₁ ∧ wordUnblind F d r₁ p.2 = s₁),
        hfactor _ _ (fun p => p.1 = some e₀ ∧ wordUnblind F d r₀ p.2 = s₁)
          (fun p => p.1 = some e₁ ∧ wordUnblind F d r₁ p.2 = s₀),
        sum_idealBlindStep_unblind_eq F d pk z m₀ H cm₀' e₀ r₀ hv₀ s₀,
        sum_idealBlindStep_unblind_eq F d pk z m₁ H cm₁' e₁ r₁ hv₁ s₁,
        sum_idealBlindStep_unblind_eq F d pk z m₁ H cm₀' e₀ r₀ hv₀ s₁,
        sum_idealBlindStep_unblind_eq F d pk z m₀ H cm₁' e₁ r₁ hv₁ s₀]
      split_ifs <;> simp [mul_comm]
  · have hnone (b : Bool) (bc₀ bc₁ : BlindingCoins (F.order d)) :
        wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ b = none := by
      cases c₀ <;> cases c₁ <;> simp only [wordViewSigs]
      rename_i e₀ e₁
      simp [Bool.eq_false_iff.mpr fun h =>
        hok ⟨e₀, e₁, rfl, rfl, (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩]
    cases sigs with
    | none =>
      simp only [hnone, and_true]
      rw [hfactor _ _ (fun p => p.1 = c₀) (fun p => p.1 = c₁),
        hfactor _ _ (fun p => p.1 = c₀) (fun p => p.1 = c₁)]
      exact congrArg₂ (· * ·) (stepChalMass_eq F d pk z m₀ m₁ H cm₀ c₀)
        (stepChalMass_eq F d pk z m₁ m₀ H cm₁ c₁)
    | some _ => simp [hnone]

private theorem reorder_view_term {P : Prop} [Decidable P] {St₂ : Type}
    (u₀ u₁ : ℝ≥0∞) (fMid fFin : Option (List Bool) → ℝ≥0∞)
    (eF cF eS cS e₀ c₀ e₁ c₁ : Option (List Bool)) (st₂' st₂ : St₂)
    (vs sigs : Option (PbsSignatureWord × PbsSignatureWord))
    (hF : (eF = cF ∧ eS = cS) ↔ (e₀ = c₀ ∧ e₁ = c₁))
    (hP : P ↔ e₀ = c₀ ∧ e₁ = c₁ ∧ st₂' = st₂ ∧ vs = sigs) :
    u₀ * (fMid eF * (u₁ * (fFin eS * (if P then (1 : ℝ≥0∞) else 0)))) =
      fMid cF * (fFin cS * (@ite ℝ≥0∞ (st₂' = st₂) (Classical.propDecidable _) 1 0) *
        (u₀ * (u₁ * (if e₀ = c₀ ∧ e₁ = c₁ ∧ vs = sigs then (1 : ℝ≥0∞) else 0)))) := by
  classical
  by_cases h0 : e₀ = c₀
  · by_cases h1 : e₁ = c₁
    · obtain ⟨heF, heS⟩ := hF.mpr ⟨h0, h1⟩
      by_cases hs : st₂' = st₂
      · by_cases hsig : vs = sigs
        · simp only [hP, h0, h1, heF, heS, hs, hsig, and_self, ↓reduceIte, mul_one]
          ac_rfl
        · simp only [hP, hsig, and_false, ↓reduceIte, mul_zero]
      · simp only [hP, hs, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [hP, h1, false_and, and_false, ↓reduceIte, mul_zero]
  · simp only [hP, h0, false_and, ↓reduceIte, mul_zero]

private theorem tsum_wordView_reorder (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner St₀ St₁ St₂)
    (b : Bool) (v : PbsWordBlindnessView St₂) :
    F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b v =
      let ma := if b then m₁ else m₀
      let mb := if b then m₀ else m₁
      ∑' p : Bool × PbsCommitPairWord × St₀,
        let (first, cmFirst, st₀) := p
        signer.init p *
          ∑' x : PbsCommitPairWord × St₁,
            let (cmSecond, st₁) := x
            let cm₀ := if first then cmSecond else cmFirst
            let cm₁ := if first then cmFirst else cmSecond
            signer.mid st₀ (if first then v.chal₁ else v.chal₀) x *
              ∑' y : PbsSignerRespWord × PbsSignerRespWord × St₂,
                let (r₀, r₁, st₂') := y
                signer.finish st₁ (if first then v.chal₀ else v.chal₁) y *
                  (@ite ℝ≥0∞ (st₂' = v.st) (Classical.propDecidable _) 1 0) *
                  ∑' p₀, ∑' p₁, idealBlindStep F d pk z ma H cm₀ p₀ *
                    (idealBlindStep F d pk z mb H cm₁ p₁ *
                      (if p₀.1 = v.chal₀ ∧ p₁.1 = v.chal₁ ∧
                          wordViewSigs F d pk z cm₀ cm₁ v.chal₀ v.chal₁ r₀ r₁ p₀.2 p₁.2 b = v.sigs
                       then (1 : ℝ≥0∞) else 0)) := by
  classical
  obtain ⟨c₀, c₁, st₂, sigs⟩ := v
  have hideal :
      F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b =
        let ma := if b then m₁ else m₀
        let mb := if b then m₀ else m₁
        signer.init.bind fun ⟨first, cmFirst, st₀⟩ =>
          (idealBlindStep F d pk z (if first then mb else ma) H cmFirst).bind fun ⟨eF, bcF⟩ =>
            (signer.mid st₀ eF).bind fun ⟨cmSecond, st₁⟩ =>
              (idealBlindStep F d pk z (if first then ma else mb) H cmSecond).bind fun ⟨eS, bcS⟩ =>
                (signer.finish st₁ eS).bind fun ⟨r₀, r₁, st₂'⟩ =>
                  let (cm₀, cm₁) := if first then (cmSecond, cmFirst) else (cmFirst, cmSecond)
                  let (bc₀, bc₁) := if first then (bcS, bcF) else (bcF, bcS)
                  let (e₀, e₁) := if first then (eS, eF) else (eF, eS)
                  PMF.pure ⟨e₀, e₁, st₂', wordViewSigs F d pk z cm₀ cm₁ e₀ e₁ r₀ r₁ bc₀ bc₁ b⟩ := by
    dsimp only [pbsTwoSessionWordIdealView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine congrArg (PMF.bind signer.init) (funext fun ⟨first, cmFirst, st₀⟩ =>
      congrArg (PMF.bind _) (funext fun ⟨eF, bcF⟩ =>
        congrArg (PMF.bind _) (funext fun ⟨cmSecond, st₁⟩ =>
          congrArg (PMF.bind _) (funext fun ⟨eS, bcS⟩ =>
            congrArg (PMF.bind _) (funext fun ⟨r₀, r₁, st₂'⟩ => by
              cases first <;> cases eF <;> cases eS <;> cases b <;> rfl)))))
  rw [hideal]
  simp only [PMF.bind_apply, PMF.pure_apply]
  refine tsum_congr fun ⟨first, cmFirst, st₀⟩ => congrArg _ ?_
  have hP {cm₀ cm₁ e₀ e₁ r₀ r₁ bc₀ bc₁ st₂'} :
      (⟨c₀, c₁, st₂, sigs⟩ : PbsWordBlindnessView St₂) =
        ⟨e₀, e₁, st₂', wordViewSigs F d pk z cm₀ cm₁ e₀ e₁ r₀ r₁ bc₀ bc₁ b⟩ ↔
        e₀ = c₀ ∧ e₁ = c₁ ∧ st₂' = st₂ ∧
          wordViewSigs F d pk z cm₀ cm₁ c₀ c₁ r₀ r₁ bc₀ bc₁ b = sigs := by
    simp only [PbsWordBlindnessView.mk.injEq, eq_comm (a := sigs), eq_comm (a := st₂),
      eq_comm (a := c₀), eq_comm (a := c₁)]
    exact and_congr_right fun h0 => and_congr_right fun h1 => by rw [h0, h1]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ⟨cm₁, st₁⟩ => ?_
    rw [tsum_congr fun _ => tsum_comm, tsum_comm]
    refine tsum_congr fun ⟨r₀, r₁, st₂'⟩ => tsum_congr fun _ => tsum_congr fun _ =>
      reorder_view_term _ _ (fun e => signer.mid st₀ e (cm₁, st₁))
        (fun e => signer.finish st₁ e (r₀, r₁, st₂')) _ c₀ _ c₁ _ c₀ _ c₁ st₂' st₂ _ sigs
        Iff.rfl hP
  · simp only [↓reduceIte, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ⟨cm₀, st₁⟩ => ?_
    rw [tsum_congr fun _ => tsum_comm, tsum_comm]
    refine tsum_congr fun ⟨r₀, r₁, st₂'⟩ => ?_
    rw [tsum_comm]
    refine tsum_congr fun _ => tsum_congr fun _ =>
      (reorder_view_term _ _ (fun e => signer.mid st₀ e (cm₀, st₁))
        (fun e => signer.finish st₁ e (r₀, r₁, st₂')) _ c₁ _ c₀ _ c₀ _ c₁ st₂' st₂ _ sigs
        and_comm hP).trans (congrArg _ (congrArg _ (mul_left_comm _ _ _)))

end MassAnalysis

/-- **Exact ideal concurrent two-session adaptive partial blindness**: against any arbitrary
stateful malicious word signer emitting raw `PbsCommitPairWord` commitments in arbitrary
interleaving (with move-1 `F.decode` validation and no `ViewValid` hypothesis),
`pbsTwoSessionWordIdealView` has identical distribution whether `b = false` or `b = true`. -/
theorem pbsTwoSessionWordIdealView_false_eq_true (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    {St₀ St₁ St₂ : Type} (signer : PbsWordBlindSigner St₀ St₁ St₂) :
    F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer false =
      F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer true := by
  ext v
  rw [tsum_wordView_reorder, tsum_wordView_reorder]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact tsum_congr fun ⟨first, cmFirst, st₀⟩ => congrArg _ (tsum_congr fun ⟨cmSecond, st₁⟩ =>
    congrArg _ (tsum_congr fun ⟨r₀, r₁, st₂⟩ =>
      congrArg _ (sessionPairMass_symm F d pk z m₀ m₁ H
        (if first then cmSecond else cmFirst) (if first then cmFirst else cmSecond)
        v.chal₀ v.chal₁ r₀ r₁ v.sigs)))

/-! ### Word-level and asymptotic partial blindness -/

private theorem closeTo_idealBlindStep (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : PbsCommitPairWord) :
    CloseTo ((realBlindStep F n d pk z msg H cm).map (Prod.map id (F.decodePbsBlindingCoins d)))
      (idealBlindStep F d pk z msg H cm) (6 / 2 ^ n : ℝ≥0) := by
  dsimp only [realBlindStep]
  split_ifs with hcm
  · obtain ⟨⟨a, b'⟩, rfl⟩ := (F.pbsCommitValid_eq_true_iff d cm).mp hcm
    have hrew (bcW : PbsBlindingCoinsWord) :
        F.pbsBlindChallengeWord d (H (encPbsHashInput (F.pbsBlindCommitWord d (F.encode d pk)
          (F.encode d z) (F.toPbsCommitPairWord d ⟨a, b'⟩) bcW, F.encode d z, msg))) bcW =
          wordBlindChallengeWord F d pk z msg H ⟨a, b'⟩ (F.decodePbsBlindingCoins d bcW) := by
      rw [F.pbsBlindCommitWord_encode]
      simpa only [pbsBlindChallengeWord, ofBits_bits, ZMod.val_natCast, Nat.mod_mod,
        wordBlindChallengeWord, wordBlindChallenge, blindChallenge, decodePbsBlindingCoins] using
        congrArg (fun x : ZMod (F.order d) => x.val.bits)
          (F.pbsBlindChallengeWord_cast d (H (encPbsHashInput
            (F.toPbsCommitPairWord d (blindCommit (F.generator d) pk z ⟨a, b'⟩
              (F.decodePbsBlindingCoins d bcW)), F.encode d z, msg))) bcW)
    dsimp only [idealBlindStep, toPbsCommitPairWord]
    rw [F.decode_encode, F.decode_encode]
    have hstep := (F.closeTo_pbsSampleNonzeroBlindingCoins n d pk z ⟨a, b'⟩).symm.map
      (fun bcW => (some (wordBlindChallengeWord F d pk z msg H ⟨a, b'⟩
        (F.decodePbsBlindingCoins d bcW)), F.decodePbsBlindingCoins d bcW))
    rw [PMF.map_comp] at hstep
    convert hstep using 1
    · simp only [pmf_norm, PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq]
      exact congrArg _ (funext fun bcW =>
        congrArg PMF.pure (Prod.ext (congrArg some (hrew bcW)) rfl))
    · simp [Function.comp_def]
  · have hbad : idealBlindStep F d pk z msg H cm = PMF.pure (none, ⟨0, 0, 0, 0⟩) := by
      unfold idealBlindStep
      cases hda : F.decode d cm.a <;> cases hdb : F.decode d cm.b <;> try rfl
      exact absurd ((F.pbsCommitValid_eq_true_iff d cm).mpr ⟨⟨_, _⟩,
        PbsCommitPairWord.ext (F.encode_eq_of_decode_eq_some hda).symm
          (F.encode_eq_of_decode_eq_some hdb).symm⟩) hcm
    rw [hbad]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq,
      decodePbsBlindingCoins, show ofBits [] = 0 from rfl, Nat.cast_zero]
    exact (CloseTo.refl _).mono (by positivity)

/-- `pbsTwoSessionWordView` stays within statistical distance `12 / 2 ^ n` of
`pbsTwoSessionWordIdealView`. -/
theorem closeTo_pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner St₀ St₁ St₂) (b : Bool) :
    CloseTo (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b)
      (F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b) (12 / 2 ^ n : ℝ≥0) := by
  let mkView (first : Bool) (cmFirst cmSecond : PbsCommitPairWord)
      (pF pS : Option (List Bool) × BlindingCoins (F.order d))
      (y : PbsSignerRespWord × PbsSignerRespWord × St₂) : PbsWordBlindnessView St₂ :=
    let (cm₀, cm₁) := if first then (cmSecond, cmFirst) else (cmFirst, cmSecond)
    let (bc₀, bc₁) := if first then (pS.2, pF.2) else (pF.2, pS.2)
    let (e₀, e₁) := if first then (pS.1, pF.1) else (pF.1, pS.1)
    ⟨e₀, e₁, y.2.2, wordViewSigs F d pk z cm₀ cm₁ e₀ e₁ y.1 y.2.1 bc₀ bc₁ b⟩
  unfold pbsTwoSessionWordView pbsTwoSessionDiffTagWordView pbsTwoSessionWordIdealView
  peel_binds p₀
  rcases p₀ with ⟨first, cmFirst, st₀⟩
  rw [show ((12 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = (6 / 2 ^ n : ℝ≥0) + (6 / 2 ^ n : ℝ≥0) from by
    exact_mod_cast (by ring : (12 / 2 ^ n : ℝ≥0) = 6 / 2 ^ n + 6 / 2 ^ n)]
  let msgF := if first then (if b then m₀ else m₁) else (if b then m₁ else m₀)
  let msgS := if first then (if b then m₁ else m₀) else (if b then m₀ else m₁)
  have hmatch :
      CloseTo
        ((realBlindStep F n d pk z msgF H cmFirst).bind fun pF => (signer.mid st₀ pF.1).bind
          fun p₁ => (realBlindStep F n d pk z msgS H p₁.1).bind fun pS =>
            (signer.finish p₁.2 pS.1).bind fun y => PMF.pure (mkView first cmFirst p₁.1
              (pF.1, F.decodePbsBlindingCoins d pF.2) (pS.1, F.decodePbsBlindingCoins d pS.2) y))
        ((idealBlindStep F d pk z msgF H cmFirst).bind fun pF => (signer.mid st₀ pF.1).bind
          fun p₁ => (idealBlindStep F d pk z msgS H p₁.1).bind fun pS =>
            (signer.finish p₁.2 pS.1).bind fun y => PMF.pure (mkView first cmFirst p₁.1 pF pS y))
        ((6 / 2 ^ n : ℝ≥0) + (6 / 2 ^ n : ℝ≥0)) := by
    have hcore := (closeTo_idealBlindStep F n d pk z msgF H cmFirst).bind
      (f := fun pF => (signer.mid st₀ pF.1).bind fun p₁ =>
        ((realBlindStep F n d pk z msgS H p₁.1).map (Prod.map id (F.decodePbsBlindingCoins d))).bind
          fun pS => (signer.finish p₁.2 pS.1).bind fun y =>
            PMF.pure (mkView first cmFirst p₁.1 pF pS y))
      (g := fun pF => (signer.mid st₀ pF.1).bind fun p₁ =>
        (idealBlindStep F d pk z msgS H p₁.1).bind fun pS =>
          (signer.finish p₁.2 pS.1).bind fun y => PMF.pure (mkView first cmFirst p₁.1 pF pS y))
      fun pF _ => by
        peel_binds p₁
        exact (closeTo_idealBlindStep F n d pk z msgS H p₁.1).bind_left _
    simpa only [PMF.bind_map, Function.comp_def, Prod.map, id_eq] using hcore
  convert hmatch using 1
  · simp only [F.pbsUnblindWord_eq]
    cases first <;>
      refine congrArg (PMF.bind _) (funext fun ⟨eF, bcF⟩ =>
        congrArg (PMF.bind _) (funext fun ⟨cmS, st₁⟩ =>
          congrArg (PMF.bind _) (funext fun ⟨eS, bcS⟩ =>
            congrArg (PMF.bind _) (funext fun ⟨r₀, r₁, st₂⟩ => ?_)))) <;>
      (cases eF <;> cases eS <;> cases b <;> rfl)
  · cases first <;>
      refine congrArg (PMF.bind _) (funext fun ⟨eF, bcF⟩ =>
        congrArg (PMF.bind _) (funext fun ⟨cmS, st₁⟩ =>
          congrArg (PMF.bind _) (funext fun ⟨eS, bcS⟩ =>
            congrArg (PMF.bind _) (funext fun ⟨r₀, r₁, st₂⟩ => ?_)))) <;>
      (cases eF <;> cases eS <;> cases b <;> rfl)

/-- **Interactive concurrent two-session partial blindness**: against any arbitrary stateful
adaptive cheating word signer emitting raw `PbsCommitPairWord` commitments in arbitrary
interleaving on shared canonical `z`, swapping `(m₀, m₁)` induces advantage at most `24 / 2 ^ n`
for every distinguisher `D`. -/
theorem advantage_pbsTwoSessionWordGame_le (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) :
    Game.advantage (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D false)
        (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D true) ≤
      (24 / 2 ^ n : ℝ≥0) := by
  have hf := F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer false
  rw [F.pbsTwoSessionWordIdealView_false_eq_true d pk z m₀ m₁ H signer] at hf
  have hsum : ((12 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((12 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((24 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (by ring : (12 / 2 ^ n : ℝ≥0) + 12 / 2 ^ n = 24 / 2 ^ n)
  exact Game.advantage_bind_le_of_closeTo
    (hsum ▸ hf.trans (F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer true).symm) D

/-- **Asymptotic interactive concurrent two-session partial blindness**: for every sequence of
canonical keys, shared tags, messages, hash functions, arbitrarily interleaved adaptive word
signers, and distinguishers, the two-session partial blindness advantage is negligible. -/
theorem negligible_pbsTwoSessionWordGame (d : ℕ → F.Desc)
    (pk z : (n : ℕ) → F.Carrier (d n)) (m₀ m₁ : ℕ → List Bool)
    (H : ℕ → List Bool → List Bool) {St₀ St₁ St₂ : ℕ → Type}
    (signer : (n : ℕ) → PbsWordBlindSigner (St₀ n) (St₁ n) (St₂ n))
    (D : (n : ℕ) → PbsWordBlindnessView (St₂ n) → Game) :
    Negligible fun n =>
      Game.advantage
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n) false)
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n)
          true) := by
  negligible using (fun n => mod_cast F.advantage_pbsTwoSessionWordGame_le n (d n) (pk n) (z n)
    (m₀ n) (m₁ n) (H n) (signer n) (D n) : ∀ n, (_ : ℝ) ≤ 24 / 2 ^ n)

/-! ### Shared-tag boundary refutation -/

/-- Hash separating info tag `z₀` from all distinct tags via `[true]` vs. `[]`. -/
@[expose] def pbsDiffTagHash (d : F.Desc) (z₀ : F.Carrier d) (w : List Bool) : List Bool :=
  let p := (Decoder.bits.pair Decoder.bits).decode w
  if p.2 == delimit (F.encode d z₀) then [true] else []

/-- Honest unit-key (`sk = 1`, `u = 1`, `s = 1`, `d = 0`) word signer used in the distinct-tag
linking refutation. -/
@[expose] noncomputable def pbsDiffTagSigner (d : F.Desc) :
    PbsWordBlindSigner Unit (Option (List Bool)) Unit where
  init := PMF.pure (false, F.toPbsCommitPairWord d ⟨F.generator d, F.generator d⟩, ())
  mid _ e₀ := PMF.pure (F.toPbsCommitPairWord d ⟨F.generator d, F.generator d⟩, e₀)
  finish e₀ e₁ :=
    PMF.pure (F.pbsSignerRespondWord d [true] (e₀.getD []) ⟨[true], [true], []⟩,
      F.pbsSignerRespondWord d [true] (e₁.getD []) ⟨[true], [true], []⟩, ())

/-- Distinguisher checking whether the first unblinded signature passes `pbsVerifyWord` under
`pk = F.encode d (F.generator d)`, tag `z₀`, and digest `[true]`. -/
@[expose] noncomputable def pbsDiffTagDistinguisher (d : F.Desc) (z₀ : F.Carrier d)
    (view : PbsWordBlindnessView Unit) : Game :=
  PMF.pure (match view.sigs with
    | some (s₀, _) =>
      F.pbsVerifyWord d (F.encode d (F.generator d)) (F.encode d z₀) s₀ [true]
    | none => false)

/-- Explicit advantage-`1` distinct-tag linking witness for `pbsTwoSessionDiffTagWordView`
whenever `z₀ ≠ 0`, `z₁ ≠ 0`, and `z₀ ≠ z₁`. -/
theorem advantage_pbsDiffTag_eq_one (n : ℕ) (d : F.Desc) {z₀ z₁ : F.Carrier d}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz : z₀ ≠ z₁) :
    Game.advantage
      ((F.pbsTwoSessionDiffTagWordView n d (F.generator d) z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) false).bind (F.pbsDiffTagDistinguisher d z₀))
      ((F.pbsTwoSessionDiffTagWordView n d (F.generator d) z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) true).bind (F.pbsDiffTagDistinguisher d z₀)) = 1 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h1 : ofBits [true] = 1 := rfl
  have h0 : ofBits [] = 0 := rfl
  have hsk1 : (ofBits [true] : ZMod (F.order d)) • F.generator d = F.generator d := by simp [h1]
  have hscEq (zv : F.Carrier d) :
      signerCommit (F.generator d) zv (F.decodePbsSignerCoins d ⟨[true], [true], []⟩) =
        ⟨F.generator d, F.generator d⟩ := by simp [signerCommit, decodePbsSignerCoins, h1, h0]
  have hvalid {zv : F.Carrier d} (hzv : zv ≠ 0) (e : List Bool) :
      F.pbsViewValidWord d (F.encode d (F.generator d)) (F.encode d zv)
        (F.toPbsCommitPairWord d ⟨F.generator d, F.generator d⟩) e
        (F.pbsSignerRespondWord d [true] e ⟨[true], [true], []⟩) = true := by
    rw [← hscEq zv, ← F.pbsSignerCommitWord_encode]
    exact F.pbsViewValidWord_honest d [true] (F.generator d) zv (F.generator_ne_zero d) hzv hsk1
      ⟨[true], [true], []⟩ (by simp [h1]) (by
        rw [hscEq]
        exact F.generator_ne_zero d) e
  have hH (cmW : PbsCommitPairWord) (zv : F.Carrier d) :
      F.pbsDiffTagHash d z₀ (encPbsHashInput (cmW, F.encode d zv, [])) =
        if zv = z₀ then [true] else [] := by
    have hdec : ((Decoder.bits.pair Decoder.bits).decode
        (encPbsHashInput (cmW, F.encode d zv, []))).2 = delimit (F.encode d zv) := by
      simpa only [encPbsHashInput, encProd_apply, encBits_apply, List.append_nil] using
        congrArg Prod.snd (Decoder.decode_enc (Decoder.bits.pair Decoder.bits)
          (encPbsCommitPairWord cmW, delimit (F.encode d zv)))
    simp only [pbsDiffTagHash, hdec]
    simp [(F.encode_injective d).eq_iff]
  have hverTrue {bcW : PbsBlindingCoinsWord}
      (hbc : bcW ∈ (ProbComp.eval (F.pbsSampleNonzeroBlindingCoins n d
        (F.encode d (F.generator d)) (F.encode d z₀)
        (F.toPbsCommitPairWord d ⟨F.generator d, F.generator d⟩))).support) :
      F.pbsVerifyWord d (F.encode d (F.generator d)) (F.encode d z₀)
        (F.pbsUnblindWord d (F.pbsSignerRespondWord d [true]
          (F.pbsBlindChallengeWord d [true] bcW) ⟨[true], [true], []⟩) bcW) [true] = true := by
    obtain ⟨ha, hb⟩ := F.blindCommit_ne_zero_of_mem_pbsSampleNonzeroBlindingCoins n d
      (F.generator d) z₀ ⟨F.generator d, F.generator d⟩ hbc
    rw [← hscEq z₀] at ha hb
    exact (F.pbsVerifyWord_unblind_honest d [true] (F.generator d) z₀
      (F.generator_ne_zero d) hz₀ hsk1 ⟨[true], [true], []⟩ bcW [true] ha hb).2
  have hverFalse (bcW : PbsBlindingCoinsWord) :
      F.pbsVerifyWord d (F.encode d (F.generator d)) (F.encode d z₀)
        (F.pbsUnblindWord d (F.pbsSignerRespondWord d [true]
          (F.pbsBlindChallengeWord d [] bcW) ⟨[true], [true], []⟩) bcW) [true] = false := by
    rw [Bool.eq_false_iff]
    intro hv
    obtain ⟨-, -, -, -, hch⟩ := (F.pbsVerifyWord_eq_true_iff d _ _ _ _).mp hv
    simp only [pbsUnblindWord_eq, decodePbsSignature_toWord,
      decodePbsSignerResp_pbsSignerRespondWord, pbsBlindChallengeWord_cast,
      unblind, signerRespond, decodePbsBlindingCoins, h0, h1, Nat.cast_zero, Nat.cast_one] at hch
    exact zero_ne_one (by linear_combination hch : (0 : ZMod (F.order d)) = 1)
  have hgame (b : Bool) :
      (F.pbsTwoSessionDiffTagWordView n d (F.generator d) z₀ z₁ [] [] (F.pbsDiffTagHash d z₀)
        (F.pbsDiffTagSigner d) b).bind (F.pbsDiffTagDistinguisher d z₀) = PMF.pure (!b) := by
    cases b <;> simp only [pbsTwoSessionDiffTagWordView, pbsDiffTagSigner, pbsDiffTagDistinguisher,
      F.pbsCommitValid_toWord, Option.getD_some, pmf_norm, Bool.false_eq_true, ↓reduceIte, hH,
      hz.symm, hvalid hz₀, hvalid hz₁, Bool.and_self, Bool.not_false, Bool.not_true]
    · exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun bc₀ hbc₀ => by
        simp only [hverTrue hbc₀, PMF.bind_const]).trans (PMF.bind_const _ _)
    · simp only [hverFalse, PMF.bind_const]
  simp [hgame, Game.advantage, Game.succProbability]

/-- **Necessity of the shared tag `z₀ = z₁` for partial blindness**: if session `0` uses nonzero
tag `z₀ ≠ 0` and session `1` uses a distinct nonzero tag `z₁ ≠ 0` (`z₀ ≠ z₁`), there exist
`(pk, m₀, m₁, H, signer, D)` achieving exact distinguishing advantage `1` at every security
parameter `n`. -/
theorem not_partialBlindness_diffTag (d : F.Desc) {z₀ z₁ : F.Carrier d}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz : z₀ ≠ z₁) :
    ∃ (pk : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool)
      (signer : PbsWordBlindSigner Unit (Option (List Bool)) Unit)
      (D : PbsWordBlindnessView Unit → Game), ∀ n : ℕ,
      Game.advantage
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer false).bind D)
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer true).bind D) = 1 :=
  ⟨F.generator d, [], [], F.pbsDiffTagHash d z₀, F.pbsDiffTagSigner d,
    F.pbsDiffTagDistinguisher d z₀, fun n => F.advantage_pbsDiffTag_eq_one n d hz₀ hz₁ hz⟩

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
