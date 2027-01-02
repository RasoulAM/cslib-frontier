/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Data.List.GetD
public import CslibFrontier.Crypto.Computational.IndexedSignature.Counter
public import CslibFrontier.Crypto.Computational.MerkleSignature
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Crypto.Computational.OneWay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.OneWayToSignature
import CslibFrontier.Crypto.Game.MultiGuess
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Security of Merkle signatures

A forgery against `MerkleSignature.scheme S H depth` either contains a collision of `H k`, or it
is a one-time forgery against `S` at the leaf it names. Two reductions turn this into a bound with
an explicit loss, for every forger `A` and every security parameter `n`:

  `Pr[A forges] ≤ 2 ^ depth n * Pr[oneTimeForger A forges against S] + Pr[collisionFinder A
  finds a collision of H]`.

* `MerkleSignature.collisionFinder` generates all keys itself, answers `A`'s signing queries
  honestly, and extracts a collision from the forgery. If the forged verification key differs from
  the one at the named leaf, both open the same position of the tree, and
  `extractMerkleCollision` finds a collision in the tree. Otherwise, if the leaf already signed
  another message with the same digest, those two messages collide.
* `MerkleSignature.oneTimeForger` plants its challenge key at a uniform leaf `i`, generates the
  other keys itself, and answers the query at leaf `i` with its one-time signing oracle. Because
  the indexed game never signs twice at one leaf, it makes at most one query, and its simulation of
  the signing oracle is exact. A forgery at leaf `i` that is not a collision is a one-time forgery
  on a new digest. The factor `2 ^ depth n` is exact: the leaf is drawn from exactly
  `2 ^ depth n` values.

Merkle ([Merkle1989], Section 6) gives the construction with an informal argument. The bound is
the composition, original to this library, of the plug-and-pray argument for indexed signatures
from one-time signatures ([BonehShoup2023], Section 14.6.1, referring to Exercise 13.2), the
collision extraction behind [BonehShoup2023], Theorem 8.8, for the shrunken public key, and the
hash-and-sign bound of [BonehShoup2023], Theorem 13.1, for the digest.

## Main definitions

* `Cslib.Crypto.MerkleSignature.collisionOf`, `Cslib.Crypto.MerkleSignature.collisionFinder`: the
  reduction to collision finding.
* `Cslib.Crypto.MerkleSignature.leafIndex`, `Cslib.Crypto.MerkleSignature.plantKeys`,
  `Cslib.Crypto.MerkleSignature.plantedHandler`, `Cslib.Crypto.MerkleSignature.oneTimeForgerAt`,
  `Cslib.Crypto.MerkleSignature.oneTimeForger`: the reduction to one-time forgery.

## Main results

* `Cslib.Crypto.MerkleSignature.succProbability_indexedEufCmaGame_le`: the explicit bound.
* `Cslib.Crypto.MerkleSignature.isPPT_collisionFinder`,
  `Cslib.Crypto.MerkleSignature.isOraclePPT_oneTimeForger`: the reductions are efficient.
* `Cslib.Crypto.MerkleSignature.eval_leafIndex`, `Cslib.Crypto.MerkleSignature.isPPTOn_leafIndex`:
  the leaf is exactly uniform and sampled efficiently.
* `Cslib.Crypto.SignatureScheme.OneTimeEUFCMA.indexedEUFCMA_merkle`: one-time security of `S` and
  collision resistance of `H` give indexed EUF-CMA security (a step: the hash premise covers all
  words).
* `Cslib.Crypto.OneWay.exists_indexedEUFCMA`: a one-way function and a collision-resistant hash
  family give indexed EUF-CMA secure signatures of every polynomial capacity `2 ^ depth n`.
* `Cslib.Crypto.OneWay.exists_counterEUFCMA`: used with a counter, they give counter-stateful
  many-time signatures of every polynomial capacity (a step toward [Merkle1989], Sections 6–7).

## References

* [R. C. Merkle, *A Certified Digital Signature*][Merkle1989], Section 6.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 8.9, 13.2 and 14.6.1.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace MerkleSignature

variable (S : SignatureScheme) (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)

/-! ### The reduction to collision finding -/

/-- The candidate collision of `H k` in a forgery `out = ((u, msg, sig), signed)` against the
keys `keys`: a collision in the tree if the forged verification key is not the one at leaf `u`,
and otherwise the forged message with a message signed at leaf `u` with the same digest. -/
def collisionOf (k : List Bool) (keys : List (List Bool × List Bool))
    (out : (ℕ × List Bool × List Bool) × List (ℕ × List Bool)) : List Bool × List Bool :=
  let ((u, msg, sig), signed) := out
  let (vk, _, path) := signatureDecoder.decode sig
  let vks := keys.map Prod.fst
  if vk == vks.getD u [] then
    (msg, (signed.find? fun e => e.1 == u && H k e.2 == H k msg).elim [] Prod.snd)
  else
    extractMerkleCollision H k vk (vks.getD u []) u path (merklePath H k vks u)

/-- The collision finder: given the hash key `k`, generate the one-time keys, answer the forger's
signing queries honestly, and return `collisionOf` its forgery. -/
noncomputable def collisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    (adversary : IndexedForger) : CollisionFinder := fun n k => do
  let keys ← OracleComp.replicate (2 ^ depth n) (S.keyGen n)
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((scheme S H depth hH hlen hcap).indexedSigningOracle n (secretKey k keys)))
    (adversary n (publicKey H k keys))).run []
  return collisionOf H k keys out

/-! ### The reduction to one-time forgery -/

/-- A uniform leaf below `2 ^ depth n`, from `depth n` fair bits. -/
noncomputable def leafIndex (n : ℕ) : ProbComp ℕ :=
  BitString.boundedBinaryValue (2 ^ depth n) <$> BitString.sampleList (depth n)

/-- Sample a hash key and the one-time keys of every leaf except leaf `i`, where the
verification key `vk` is planted with an empty secret key. -/
noncomputable def plantKeys (n i : ℕ) (vk : List Bool) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let k ← BitString.sampleList n
  let front ← OracleComp.replicate i (S.keyGen n)
  let back ← OracleComp.replicate (2 ^ depth n - i - 1) (S.keyGen n)
  return (k, front ++ (vk, []) :: back)

/-- The one-time forger's answer to a signing request: as the indexed signing oracle, except that
leaf `i` is signed by an external query to the one-time signing oracle, whose reply is truncated
to `bound` bits. -/
def plantedHandler (n : ℕ) (k : List Bool) (keys : List (List Bool × List Bool)) (i bound : ℕ)
    (request : Unit × List Bool) :
    StateT (List (ℕ × List Bool)) (FunctionOracleComp Unit) (List Bool) := fun signed =>
  let r := IndexedSignatureScheme.requestDecoder.decode request.2
  if r.1 < 2 ^ depth n ∧ r.1 ∉ signed.map Prod.fst then
    if r.1 = i then
      (fun ots => (encodeSignature (keys.getD i ([], [])).1 ots
        (merklePath H k (keys.map Prod.fst) i), r :: signed)) <$>
          (List.take bound <$> ProbOracleComp.query ((), H k r.2))
    else
      (fun sig => (sig, r :: signed)) <$> ProbOracleComp.sample (signWith S H k keys r.1 r.2)
  else
    pure ([], signed)

/-- The one-time forger with its challenge planted at leaf `i`. -/
noncomputable def oneTimeForgerAt (bound : ℕ → ℕ) (adversary : IndexedForger) (i : ℕ) :
    Forger := fun n vk => do
  let setup ← ProbOracleComp.sample (plantKeys S depth n i vk)
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (plantedHandler S H depth n setup.1 setup.2 i (bound n)))
    (adversary n (publicKey H setup.1 setup.2))).run []
  let ((_, msg, sig), _) := out
  let (_, ots, _) := signatureDecoder.decode sig
  return (H setup.1 msg, ots)

/-- The one-time forger: plant the challenge at a uniform leaf. -/
noncomputable def oneTimeForger (bound : ℕ → ℕ) (adversary : IndexedForger) : Forger :=
  fun n vk => do
    let i ← ProbOracleComp.sample (leafIndex depth n)
    oneTimeForgerAt S H depth bound adversary i n vk

/-! ### Exact simulation by the one-time forger -/

/-- The log of the one-time signing oracle implied by an indexed log: the digest of the message
signed at leaf `i`, if any. -/
private def otsLogOf (i : ℕ) (k : List Bool) (signed : List (ℕ × List Bool)) : List (List Bool) :=
  (signed.filter fun e => e.1 == i).map fun e => H k e.2

variable {S H depth} in
/-- The one-time forger's handler, followed by the one-time signing oracle on the planted key,
is the indexed signing oracle on the real keys: the joint run is the real run, with the one-time
oracle's log determined by the indexed log. -/
private theorem eval_run_plantedHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    {n b : ℕ} {k : List Bool} {front back : List (List Bool × List Bool)}
    {x : List Bool × List Bool} (hk : k.length = n)
    (hbound : ∀ msg, msg.length = n → ∀ σ ∈ (ProbComp.eval (S.sign x.2 msg)).support,
      σ.length ≤ b)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q s => ProbComp.eval (S.oneTimeSigningOracle n x.2 q s))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (plantedHandler S H depth n k (front ++ (x.1, []) :: back) front.length b))
        program).run []) [] =
    (ProbOracleComp.runWith (fun q s => ProbComp.eval
      ((scheme S H depth hH hlen hcap).indexedSigningOracle n (secretKey k (front ++ x :: back))
        q s)) program []).map
      (fun r => (r, otsLogOf H front.length k r.2)) := by
  rw [ProbOracleComp.runWith_run_interpret]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun (q : Unit × List Bool) (signed : List (ℕ × List Bool)) => ProbComp.eval
      ((scheme S H depth hH hlen hcap).indexedSigningOracle n
        (secretKey k (front ++ x :: back)) q signed))
    (oracle' := fun (q : Unit × List Bool) (state : List (ℕ × List Bool) × List (List Bool)) =>
      (ProbOracleComp.runWith (fun q s => ProbComp.eval (S.oneTimeSigningOracle n x.2 q s))
        ((plantedHandler S H depth n k (front ++ (x.1, []) :: back) front.length b q).run
          state.1) state.2).map (fun result => (result.1.1, result.1.2, result.2)))
    (represent := fun signed => (signed, otsLogOf H front.length k signed))
    (invariant := fun _ => True) (by simp)
    (step := by
      have hmapApply {σ β γ : Type} (f : β → γ) (p : StateT σ PMF β) (state : σ) :
          (f <$> p) state = (p state).map (fun r => (f r.1, r.2)) := rfl
      have hpureApply {σ β : Type} (a : β) (state : σ) :
          (pure a : StateT σ PMF β) state = PMF.pure (a, state) := rfl
      have hsampleApply {β : Type} (p : ProbComp β) (state : List (List Bool)) :
          (OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
              (fun q s => ProbComp.eval (S.oneTimeSigningOracle n x.2 q s)))
            (ProbOracleComp.sample p)) state = (ProbComp.eval p).map (·, state) :=
        ProbOracleComp.run_interpret_sample _ p state
      rintro ⟨⟨⟩, w⟩ signed -
      unfold IndexedSignatureScheme.indexedSigningOracle plantedHandler
      simp only [scheme, StateT.run, ProbOracleComp.runWith_eq_run_interpret]
      obtain ⟨u, m⟩ := IndexedSignatureScheme.requestDecoder.decode w
      dsimp only
      by_cases hguard : u < 2 ^ depth n ∧ u ∉ signed.map Prod.fst
      · simp only [hguard, not_false_eq_true, and_self, ↓reduceIte]
        have hkeys : (front ++ (x.1, []) :: back).map Prod.fst =
            (front ++ x :: back).map Prod.fst := by
          simp
        by_cases hi : u = front.length
        · subst hi
          have hempty : otsLogOf H front.length k signed = [] := by
            simp only [otsLogOf, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
            exact fun e he heq => hguard.2 (List.mem_map.mpr ⟨e, he, heq⟩)
          simp only [↓reduceIte, hempty, sign, secretKey, secretKeyDecoder.decode_enc, signWith,
            List.getD_append_cons_length, hkeys, OracleComp.interpret_map,
            ProbOracleComp.interpret_query, SignatureScheme.oneTimeSigningOracle,
            SignatureScheme.oneTimeSigningOracleOn, hlen, hk, beq_self_eq_true, List.isEmpty_nil,
            Bool.and_self, hmapApply, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun σ hσ => ?_
          have hots : otsLogOf H front.length k ((front.length, m) :: signed) = [H k m] :=
            (by simp [otsLogOf] : otsLogOf H front.length k ((front.length, m) :: signed) =
              H k m :: otsLogOf H front.length k signed).trans (congrArg _ hempty)
          rw [hots, List.take_of_length_le (hbound _ (by rw [hlen, hk]) σ hσ)]
        · have hots : otsLogOf H front.length k ((u, m) :: signed) =
              otsLogOf H front.length k signed := by
            simp [otsLogOf, hi]
          simp only [hi, ↓reduceIte, sign, secretKey, secretKeyDecoder.decode_enc, signWith, hkeys,
            List.getD_append_cons_of_ne front back x (x.1, []) ([], []) hi,
            OracleComp.interpret_map, hmapApply, hsampleApply, hots, pmf_norm]
      · simp only [hguard, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, OracleComp.interpret_pure,
          hpureApply])
    program [] trivial
  rw [show otsLogOf H front.length k [] = [] from rfl] at hsim
  erw [← hsim, PMF.map_comp]
  rfl

/-- The run of the forger against the honest indexed signing oracle on the keys `keys`. -/
private noncomputable def realRun
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    (adversary : IndexedForger) (n : ℕ) (k : List Bool) (keys : List (List Bool × List Bool)) :
    PMF ((ℕ × List Bool × List Bool) × List (ℕ × List Bool)) :=
  ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((scheme S H depth hH hlen hcap).indexedSigningOracle n (secretKey k keys)))
    (adversary n (publicKey H k keys))).run [])

/-- The one-time forger at leaf `i` wins, read off the real run. -/
private def otsWin (n i : ℕ) (k : List Bool) (keys : List (List Bool × List Bool))
    (r : (ℕ × List Bool × List Bool) × List (ℕ × List Bool)) : Bool :=
  ((H k r.1.2.1).length == n) && !(otsLogOf H i k r.2).contains (H k r.1.2.1) &&
    S.verify (keys.getD i ([], [])).1 (H k r.1.2.1) (signatureDecoder.decode r.1.2.2).2.1

variable {S H depth} in
private theorem eval_eufOneTimeGame_oneTimeForgerAt
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    {bound : ℕ → ℕ} {n : ℕ}
    (hbound : ∀ x ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ σ ∈ (ProbComp.eval (S.sign x.2 msg)).support, σ.length ≤ bound n)
    (adversary : IndexedForger) (i : ℕ) :
    ProbComp.eval (S.eufOneTimeGame (oneTimeForgerAt S H depth bound adversary i) n) =
      (ProbComp.eval (S.keyGen n)).bind fun x =>
        (BitString.uniformList n).bind fun k =>
          (ProbComp.eval (OracleComp.replicate i (S.keyGen n))).bind fun front =>
            (ProbComp.eval (OracleComp.replicate (2 ^ depth n - i - 1) (S.keyGen n))).bind
              fun back => (realRun S H depth hH hlen hcap adversary n k (front ++ x :: back)).map
                (otsWin S H n i k (front ++ x :: back)) := by
  simp only [SignatureScheme.eufOneTimeGame, oneTimeForgerAt,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, plantKeys,
    BitString.eval_sampleList, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  refine PMF.bind_congr_on_support _ _ _ fun front hfront => ?_
  refine PMF.bind_congr_on_support _ _ _ fun back _ => ?_
  have hklen : k.length = n := BitString.length_of_mem_support_uniformList hk
  have hfrontLen : front.length = i :=
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hfront).1
  subst hfrontLen
  rw [eval_run_plantedHandler hH hlen hcap hklen (hbound x hx) (adversary n _)]
  have hpk : publicKey H k (front ++ (x.1, []) :: back) = publicKey H k (front ++ x :: back) := by
    simp [publicKey]
  rw [hpk, PMF.bind_map, realRun, ProbOracleComp.eval_run_interpret_eq_runWith,
    ← PMF.bind_pure_comp]
  congr 1 with r : 1
  simp only [Function.comp_apply, otsWin, List.getD_append_cons_length]

/-- The real experiment: the hash key, the one-time keys and the forger's run. -/
private noncomputable def realExp
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    (adversary : IndexedForger) (n : ℕ) :
    PMF (List Bool × List (List Bool × List Bool) ×
      ((ℕ × List Bool × List Bool) × List (ℕ × List Bool))) := do
  let k ← BitString.uniformList n
  let keys ← ProbComp.eval (OracleComp.replicate (2 ^ depth n) (S.keyGen n))
  (realRun S H depth hH hlen hcap adversary n k keys).map fun r => (k, keys, r)

variable {S H depth} in
private theorem map_otsWin_realExp
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    {bound : ℕ → ℕ} {n : ℕ}
    (hbound : ∀ x ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ σ ∈ (ProbComp.eval (S.sign x.2 msg)).support, σ.length ≤ bound n)
    (adversary : IndexedForger) {i : ℕ} (hi : i < 2 ^ depth n) :
    (realExp S H depth hH hlen hcap adversary n).map
        (fun t => otsWin S H n i t.1 t.2.1 t.2.2) =
      ProbComp.eval (S.eufOneTimeGame (oneTimeForgerAt S H depth bound adversary i) n) := by
  rw [eval_eufOneTimeGame_oneTimeForgerAt hH hlen hcap hbound adversary i, realExp]
  have hsplit : 2 ^ depth n = i + ((2 ^ depth n - i - 1) + 1) := by omega
  rw [hsplit, ← ProbComp.eval_replicate_splice, ← hsplit]
  simp only [pmf_norm]
  rw [PMF.bind_comm]

variable {S H depth} in
private theorem eval_indexedEufCmaGame_eq
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    (adversary : IndexedForger) (n : ℕ) :
    ProbComp.eval ((scheme S H depth hH hlen hcap).indexedEufCmaGame adversary n) =
      (realExp S H depth hH hlen hcap adversary n).map fun t =>
        decide (t.2.2.1.1 < 2 ^ depth n) && !t.2.2.2.contains (t.2.2.1.1, t.2.2.1.2.1) &&
          verify S H depth (publicKey H t.1 t.2.1) t.2.2.1.1 t.2.2.1.2.1 t.2.2.1.2.2 := by
  simp only [IndexedSignatureScheme.indexedEufCmaGame, scheme, keyGen, realExp, realRun,
    BitString.eval_sampleList, pmf_norm]
  rfl

variable {S H depth} in
private theorem eval_collisionGame_eq
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    (adversary : IndexedForger) (n : ℕ) :
    ProbComp.eval (collisionGame H (fun _ _ => true)
        (collisionFinder S H depth hH hlen hcap adversary) n) =
      (realExp S H depth hH hlen hcap adversary n).map fun t =>
        isCollision H (fun _ _ => true) n t.1 (collisionOf H t.1 t.2.1 t.2.2).1
          (collisionOf H t.1 t.2.1 t.2.2).2 := by
  simp only [collisionGame, collisionFinder, realExp, realRun, BitString.eval_sampleList, pmf_norm]
  rfl

variable {S H depth} in
/-- **The case split of a forgery**: a valid forgery on a fresh pair either contains a collision
of `H k`, found by `collisionOf`, or is a one-time forgery at the leaf it names. -/
private theorem win_cases (hlen : ∀ k m, (H k m).length = k.length) {n : ℕ} {k : List Bool}
    {keys : List (List Bool × List Bool)} (hk : k.length = n)
    (hkeys : keys.length = 2 ^ depth n)
    (r : (ℕ × List Bool × List Bool) × List (ℕ × List Bool))
    (hwin : (!r.2.contains (r.1.1, r.1.2.1) &&
      verify S H depth (publicKey H k keys) r.1.1 r.1.2.1 r.1.2.2) = true) :
    isCollision H (fun _ _ => true) n k (collisionOf H k keys r).1
        (collisionOf H k keys r).2 = true ∨
      (List.range (2 ^ depth n)).any (fun i => otsWin S H n i k keys r) = true := by
  obtain ⟨⟨u, m, sig⟩, signed⟩ := r
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    verify, publicKey, encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    encBits_apply, beq_self_eq_true, Bool.true_and, hk] at hwin
  obtain ⟨hnot, ⟨_, hopen⟩, hots⟩ := hwin
  have hu : u < 2 ^ depth n := (merkleVerify_eq_true_iff.mp hopen).2.1
  have hdepth : Nat.clog 2 (keys.map Prod.fst).length = depth n := by
    rw [List.length_map, hkeys, Nat.clog_pow _ _ (by norm_num)]
  have hu' : u < keys.length := hkeys ▸ hu
  have hvks : (keys.map Prod.fst).getD u [] = (keys.getD u ([], [])).1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hu'), List.getD_eq_getElem _ _ hu',
      List.getElem_map]
  by_cases hvk : (signatureDecoder.decode sig).1 = (keys.map Prod.fst).getD u []
  · cases he' : signed.find? fun e => e.1 == u && H k e.2 == H k m with
    | some e' =>
      left
      have hprop := List.find?_some he'
      simp only [Bool.and_eq_true, beq_iff_eq] at hprop
      have hne : m ≠ e'.2 := fun h => hnot (h ▸ hprop.1 ▸ List.mem_of_find?_eq_some he')
      simp only [collisionOf, hvk, beq_self_eq_true, ↓reduceIte, he', Option.elim_some,
        isCollision_eq_true_iff]
      exact ⟨trivial, trivial, hne, hprop.2.symm⟩
    | none =>
      right
      simp only [List.any_eq_true, List.mem_range]
      refine ⟨u, hu, ?_⟩
      have hnotin : (otsLogOf H u k signed).contains (H k m) = false := by
        simp only [List.contains_eq_mem, decide_eq_false_iff_not, otsLogOf, List.mem_map,
          List.mem_filter, beq_iff_eq]
        rintro ⟨e, ⟨he, heu⟩, hem⟩
        exact absurd (by simp [heu, hem]) (List.find?_eq_none.mp he' e he)
      simp only [otsWin, hlen, hk, beq_self_eq_true, hnotin, Bool.not_false, Bool.true_and]
      rwa [← hvks, ← hvk]
  · left
    simpa only [collisionOf, beq_iff_eq, hvk, ↓reduceIte] using
      isCollision_of_merkleVerify_merklePath hdepth hopen hvk n

/-- **The leaf is exactly uniform** below `2 ^ depth n`, the law of
`ProbComp.sampleBinaryNat (depth n)` (`ProbComp.eval_sampleBinaryNat`). `leafIndex` reads its bits
with `BitString.boundedBinaryValue`, whose cap `2 ^ depth n` never binds, because the reduction
needs the leaf in unary (`isPPTOn_leafIndex`), and `Probability.isPPTOn_sampleBinaryNat` outputs
it in binary. -/
theorem eval_leafIndex (n : ℕ) :
    ProbComp.eval (leafIndex depth n) =
      (PMF.uniformOfFintype (Fin (2 ^ depth n))).map Fin.val := by
  simp only [leafIndex, ProbComp.eval_map, BitString.eval_sampleList,
    BitString.uniformList_boundedBinaryValue]
  congr 1 with i : 1
  exact Nat.min_eq_right i.isLt.le

variable {S H depth} in
/-- Unfold `S.eufOneTimeGame` on `oneTimeForger` into the uniform mixture over leaf indices
`Fin (2 ^ depth n)`. -/
theorem eval_eufOneTimeGame_oneTimeForger (bound : ℕ → ℕ) (adversary : IndexedForger)
    (n : ℕ) :
    ProbComp.eval (S.eufOneTimeGame (oneTimeForger S H depth bound adversary) n) =
      (PMF.uniformOfFintype (Fin (2 ^ depth n))).bind fun i =>
        ProbComp.eval (S.eufOneTimeGame (oneTimeForgerAt S H depth bound adversary i.val) n) := by
  simp only [SignatureScheme.eufOneTimeGame, oneTimeForger,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, eval_leafIndex, pmf_norm]
  rw [PMF.bind_comm]

/-! ### The explicit bound -/

variable {S H depth} in
/-- **Security of Merkle signatures, with an explicit loss.** For every forger and every security
parameter `n`, the forging probability against `MerkleSignature.scheme S H depth` is at most
`2 ^ depth n` times the success of `oneTimeForger` against `S` in the one-time game, plus the
success of `collisionFinder` in the collision game of `H`. The bound `bound n` must cover the
length of every one-time signature on an `n`-bit message under a supported key; the one-time
forger truncates replies to it. -/
theorem succProbability_indexedEufCmaGame_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    {bound : ℕ → ℕ} {n : ℕ}
    (hbound : ∀ x ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ σ ∈ (ProbComp.eval (S.sign x.2 msg)).support, σ.length ≤ bound n)
    (adversary : IndexedForger) :
    Game.succProbability
        (ProbComp.eval ((scheme S H depth hH hlen hcap).indexedEufCmaGame adversary n)) ≤
      2 ^ depth n * Game.succProbability
          (ProbComp.eval (S.eufOneTimeGame (oneTimeForger S H depth bound adversary) n)) +
        Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
          (collisionFinder S H depth hH hlen hcap adversary) n)) := by
  set X := realExp S H depth hH hlen hcap adversary n
  rw [eval_indexedEufCmaGame_eq hH hlen hcap adversary n,
    eval_collisionGame_eq hH hlen hcap adversary n,
    eval_eufOneTimeGame_oneTimeForger, add_comm]
  refine (Game.succProbability_bind_pure_le_add X
    (g₂ := fun t => (List.range (2 ^ depth n)).any fun i => otsWin S H n i t.1 t.2.1 t.2.2)
    fun t ht hwin => ?_).trans (add_le_add le_rfl ?_)
  · supp_cases ht [X, realExp] with ⟨k, hk, keys, hkeys, r, _, rfl⟩
    rw [Bool.and_assoc, Bool.and_eq_true] at hwin
    exact win_cases hlen (BitString.length_of_mem_support_uniformList hk)
      ((ProbComp.mem_support_replicate_iff _ _ _).mp hkeys).1 r hwin.2
  · rw [show (2 : ℝ≥0) ^ depth n = ((2 ^ depth n : ℕ) : ℝ≥0) by simp]
    exact Game.succProbability_map_le_mul_uniform_of_exists (k := 2 ^ depth n) (N := 2 ^ depth n)
      le_rfl X (fun i t => otsWin S H n i t.1 t.2.1 t.2.2)
      (fun i => ProbComp.eval (S.eufOneTimeGame (oneTimeForgerAt S H depth bound adversary i) n))
      (fun _ _ h => by simpa only [List.any_eq_true, List.mem_range] using h)
      (fun i hi => le_of_eq <| congrArg Game.succProbability
        (map_otsWin_realExp hH hlen hcap hbound adversary hi))

/-! ### Efficiency of the reductions -/

section Efficiency

variable {S H depth}
variable (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
  (encProd encBits encBits) encBits)
  (hlen : ∀ k m, (H k m).length = k.length)
  (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)

include hH hlen in
private theorem computableInPolyTime_collisionOf :
    ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List (List Bool × List Bool)) ×
          ((ℕ × List Bool × List Bool) × List (ℕ × List Bool)) =>
        collisionOf H q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encBits) (encList (encProd encBits encBits)))
        (encProd (encProd encUnary (encProd encBits encBits)) (encList (encProd encUnary encBits))))
      (encProd encBits encBits) := by
  have := computableInPolyTime_merklePath hH hlen
  have := computableInPolyTime_extractMerkleCollision hH hlen
  realize_ppt [collisionOf]

include hH hlen hcap in
/-- The collision finder is uniformly strict PPT for every oracle-PPT forger. -/
theorem isPPT_collisionFinder {adversary : IndexedForger}
    (hadversary : IsOraclePPT (encProd encUnary (encProd encBits encBits)) adversary) :
    IsPPT (encProd encBits encBits) (collisionFinder S H depth hH hlen hcap adversary) := by
  have _ := S.keyGen_ppt
  have _ := computableInPolyTime_publicKey hH hlen
  have _ := (scheme S H depth hH hlen hcap).isPPTOn_run_indexedSigningOracle hadversary
  have _ := computableInPolyTime_collisionOf hH hlen
  realize_ppt [collisionFinder, secretKey]

include hcap in
/-- Sampling a uniform leaf is uniformly strict PPT. -/
theorem isPPTOn_leafIndex : IsPPTOn encUnary encUnary (leafIndex depth) := by
  have _ := computableInPolyTime_depth hcap
  realize_ppt [leafIndex]

include hcap in
private theorem isPPTOn_plantKeys :
    IsPPTOn (encProd (encProd encUnary encBits) encUnary)
      (encProd encBits (encList (encProd encBits encBits)))
      (fun c : (ℕ × List Bool) × ℕ => plantKeys S depth c.1.1 c.2 c.1.2) := by
  have _ := S.keyGen_ppt
  realize_ppt [plantKeys]

/-- Unary security parameter paired with the one-time challenge verification key. -/
private structure PlantedHeader where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Challenge one-time verification key `vk`. -/
  challengeVk : List Bool

private enc_structure encPlantedHeader : PlantedHeader where
  secParam : encUnary,
  challengeVk : encBits

/-- Challenge header paired with the planted leaf index `i`. -/
private structure PlantedTarget where
  /-- Security parameter and challenge verification key. -/
  header : PlantedHeader
  /-- Uniformly chosen planted leaf index (unary). -/
  leaf : ℕ

private enc_structure encPlantedTarget : PlantedTarget where
  header : encPlantedHeader,
  leaf : encUnary

/-- Caller context of `oneTimeForger`: target parameters paired with planted Merkle tree keys. -/
private structure PlantedCaller where
  /-- Security parameter, challenge key, and planted leaf index. -/
  target : PlantedTarget
  /-- Hash key `k`. -/
  hashKey : List Bool
  /-- List of one-time `(vk, sk)` keypairs with `challengeVk` planted at `leaf`. -/
  keys : List (List Bool × List Bool)

private enc_structure encPlantedCaller : PlantedCaller where
  target : encPlantedTarget,
  hashKey : encBits,
  keys : (encList (encProd encBits encBits))

/-- The encoding of the planted handler's input: the caller, the request and the indexed log. -/
private noncomputable abbrev encHandlerInput :
    (PlantedCaller × ((Unit × List Bool) × List (ℕ × List Bool))) ↪ List Bool :=
  encProd encPlantedCaller
    (encProd (encProd (encFinEnum Unit) encBits) (encList (encProd encUnary encBits)))

include hH hlen hcap in
private theorem isOraclePPTOn_plantedHandler {bound : ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary) :
    IsOraclePPTOn encHandlerInput (encProd encBits (encList (encProd encUnary encBits)))
      (fun p : PlantedCaller × ((Unit × List Bool) × List (ℕ × List Bool)) =>
        plantedHandler S H depth p.1.target.header.secParam p.1.hashKey p.1.keys
          p.1.target.leaf (bound p.1.target.header.secParam) p.2.1 p.2.2) := by
  have := S.sign_ppt
  have := computableInPolyTime_merklePath hH hlen
  have hsignWith : IsPPTOn
      (encProd encBits (encProd (encList (encProd encBits encBits)) (encProd encUnary encBits)))
      encBits (fun q => signWith S H q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    realize_ppt [signWith, encodeSignature]
  realize_ppt [plantedHandler, encodeSignature]

include hH hlen hcap in
/-- The one-time forger is uniformly strict oracle PPT for every oracle-PPT indexed forger and
every polynomial-time truncation bound. -/
theorem isOraclePPT_oneTimeForger {bound : ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime bound encUnary encUnary) {adversary : IndexedForger}
    (hadversary : IsOraclePPT (encProd encUnary (encProd encBits encBits)) adversary) :
    IsOraclePPT (encProd encBits encBits) (oneTimeForger S H depth bound adversary) := by
  have := computableInPolyTime_publicKey hH hlen
  have := isPPTOn_leafIndex hcap
  have := isPPTOn_plantKeys (S := S) hcap
  have hrunStruct :=
    hadversary.on.run_interpret_preprocess_open_of_cons_le
      (input := encPlantedCaller) (operationEncoding := encFinEnum Unit)
      (entryEncoding := encProd encUnary encBits)
      (prepare := fun c : PlantedCaller =>
        (c.target.header.secParam, publicKey H c.hashKey c.keys))
      (handler := fun c req signed =>
        plantedHandler S H depth c.target.header.secParam c.hashKey c.keys c.target.leaf
          (bound c.target.header.secParam) req signed)
      (initial := fun _ => ([] : List (ℕ × List Bool)))
      (entryBound := fun _ w => 3 * w.length + 1)
      (by realize_ppt) (isOraclePPTOn_plantedHandler (S := S) hH hlen hcap hboundPoly) (.const [])
      (by growth_poly) fun c request signed result hres => by
        have hu := length_undelimit_le request.2
        have hm := length_dropDelimited_le request.2
        have hdecLen :
            (encProd encUnary encBits
              (IndexedSignatureScheme.requestDecoder.decode request.2)).length ≤
              3 * request.2.length + 1 := by
          change (encProd encUnary encBits
            ((undelimit request.2).length, dropDelimited request.2)).length ≤ _
          enc_len
        unfold plantedHandler at hres
        dsimp only at hres
        split_ifs at hres with hguard hi
        · supp_cases hres with ⟨ots, _, rfl⟩
          exact Or.inr ⟨_, rfl, hdecLen⟩
        · supp_cases hres with ⟨sig, _, rfl⟩
          exact Or.inr ⟨_, rfl, hdecLen⟩
        · supp_cases hres
          exact Or.inl rfl
  have hrun := hrunStruct.preprocess
    (input := encProd (encProd (encProd encUnary encBits) encUnary)
      (encProd encBits (encList (encProd encBits encBits))))
    (prepare := fun (((n, vk), i), k, keys) => PlantedCaller.mk ⟨⟨n, vk⟩, i⟩ k keys)
    (by realize_ppt)
  realize_ppt [oneTimeForger, oneTimeForgerAt]

end Efficiency

/-! ### Security -/

/-- Step toward the security of Merkle's tree-compressed indexed signature ([Merkle1989], Section 6;
[BonehShoup2023], Section 14.6.1, "Shrinking the public-key", p. 597), not the cited result.
Neither source states it as a theorem: Merkle gives the construction with an informal argument, and
Section 14.6.1 describes the tree without a security statement; the bound here is the composition
described in the module docstring. This scheme also signs the digest `H k msg` of each message with
the one-time key, so its premise `CollisionResistant H` asks for collision resistance on all words.
The source's tree hashes only its own inputs, the one-time public keys and pairs of digests, and
needs collision resistance only there; a hash may be collision resistant there and constant
elsewhere (#5686).

If `S` is one-time EUF-CMA secure and `H` is collision resistant, then
`MerkleSignature.scheme S H depth` is an indexed EUF-CMA secure signature scheme of capacity
`2 ^ depth n`. The reductions are `oneTimeForger`, with loss `2 ^ depth n`, and `collisionFinder`,
with loss `1` (`succProbability_indexedEufCmaGame_le`). -/
theorem _root_.Cslib.Crypto.SignatureScheme.OneTimeEUFCMA.indexedEUFCMA_merkle
    {S : SignatureScheme} (hS : S.OneTimeEUFCMA) {H : List Bool → List Bool → List Bool}
    (hcr : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length) {depth : ℕ → ℕ}
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary) :
    (scheme S H depth hH hlen hcap).IndexedEUFCMA := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S.exists_sign_length_bound_of_length_eq
  apply IndexedSignatureScheme.IndexedEUFCMA.of_negligible
  intro adversary hadversary
  have hB := hS.negligible (oneTimeForger S H depth bound adversary)
    (isOraclePPT_oneTimeForger hH hlen hcap hboundPoly hadversary)
  have hC := hcr.negligible (collisionFinder S H depth hH hlen hcap adversary)
    (isPPT_collisionFinder hH hlen hcap hadversary)
  have hN : PolynomiallyBounded (fun n => 2 ^ depth n) := hcap.polynomiallyBounded
  refine negligible_of_le ((hB.polynomiallyBounded_mul hN).add hC) fun n => ?_
  have h := succProbability_indexedEufCmaGame_le hH hlen hcap (hbound n) adversary
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Pi.add_apply] using h

/-- **Indexed signatures from one-way functions and collision-resistant hashing**: Lamport's
one-time scheme on any one-way function, under Merkle's tree with any collision-resistant hash
family, gives an indexed EUF-CMA secure signature scheme of every polynomial capacity
`2 ^ depth n`. -/
theorem _root_.Cslib.Crypto.OneWay.exists_indexedEUFCMA {f : List Bool → List Bool}
    (hf : OneWay f) {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    {depth : ℕ → ℕ} (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary) :
    ∃ S : IndexedSignatureScheme, (∀ n, S.capacity n = 2 ^ depth n) ∧ S.IndexedEUFCMA := by
  obtain ⟨S, hS⟩ := hf.exists_oneTimeSignature
  exact ⟨scheme S H depth hH.polyTime hH.length_eq hcap, fun _ => rfl,
    hS.indexedEUFCMA_merkle hH.collisionResistant hH.polyTime hH.length_eq hcap⟩

/-- Step toward Merkle's stateful tree signatures ([Merkle1989], Sections 6–7), not the cited
result: no inspection of the primary source is recorded, the `OneWay` premise accepts preimages of
any length (`OneWay.exists_oneTimeSignature` specializes `OneWayOn.oneTimeEUFCMA_lamport`), and the
proof rests on the step `SignatureScheme.OneTimeEUFCMA.indexedEUFCMA_merkle` (#5686).

A one-way function and a hash family give a counter EUF-CMA secure indexed scheme of every
polynomial capacity `2 ^ depth n`; the witness is Merkle's tree signature over Lamport's one-time
scheme, with the signer choosing the leaves by a counter. -/
theorem _root_.Cslib.Crypto.OneWay.exists_counterEUFCMA {f : List Bool → List Bool}
    (hf : OneWay f) {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    {depth : ℕ → ℕ} (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary) :
    ∃ S : IndexedSignatureScheme, (∀ n, S.capacity n = 2 ^ depth n) ∧ S.CounterEUFCMA :=
  let ⟨S, hcapS, hS⟩ := hf.exists_indexedEUFCMA hH hcap
  ⟨S, hcapS, hS.counterEUFCMA⟩

end MerkleSignature

end Cslib.Crypto
