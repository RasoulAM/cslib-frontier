/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MerkleSignature.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Potential
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete query accounting, collision breaks, and plug-and-pray sharpness for Merkle signatures

This module adds concrete `Game.WithinAllQueries` query accounting, `1`-query hash-collision
attacks, and plug-and-pray factor `2 ^ depth n` sharpness bounds over
`CslibFrontier.Crypto.Computational.MerkleSignature.Security`:

* **Query accounting (`oneTimeForgerAt_isQueryBounded_one`, `oneTimeForger_isQueryBounded_one`,
  `withinAllQueries_oneTimeForger`)**: `oneTimeForger` and `oneTimeForgerAt` issue at most `1`
  external one-time signing query unconditionally (even for arbitrary unbounded `IndexedForger`s),
  and convert every `q`-query indexed forger into a `min q 1`-query one-time forger.
* **Collision lower bound (`succProbability_indexedEufCmaGame_eq_one_of_collision`)**: for any
  underlying scheme `S`, a single key-universal collision `(m₀, m₁)` of `H` gives a `1`-query
  forger winning with probability `1`, proving the collision term is necessary even for `1`-query
  forgers.
* **Factor `2 ^ depth n` optimality (`succProbability_indexedEufCmaGame_oneQueryLeafZeroPkForger`,
  `succProbability_eufOneTimeGame_oneTimeForger_leafZero_le`)**: when a one-time signature can be
  synthesized from `pk` alone and cross-key verification separates distinct public keys, a
  `1`-query leaf-`0` forger wins against `MerkleSignature.scheme` with probability `1` while keeping
  `oneTimeForger`'s success probability at most
  `(1 + (2 ^ depth n - 1) * p_keyColl) / 2 ^ depth n`.

## Main definitions

* `Cslib.Crypto.MerkleSignature.collisionForgeAdv`: `1`-query collision forgery witness.
* `Cslib.Crypto.MerkleSignature.oneQueryLeafZeroPkForger`: `1`-query leaf-`0` verification-key
  forgery witness.

## Main results

* `Cslib.Crypto.MerkleSignature.oneTimeForgerAt_isQueryBounded_one`,
  `Cslib.Crypto.MerkleSignature.oneTimeForger_isQueryBounded_one`,
  `Cslib.Crypto.MerkleSignature.withinAllQueries_oneTimeForger`: unconditional `≤ 1` and
  `min q 1` external-query bounds for `oneTimeForger`.
* `Cslib.Crypto.MerkleSignature.withinAllQueries_collisionForgeAdv`,
  `Cslib.Crypto.MerkleSignature.succProbability_indexedEufCmaGame_eq_one_of_collision`:
  probability-`1` break from any key-universal hash collision using `1` query.
* `Cslib.Crypto.MerkleSignature.withinAllQueries_oneQueryLeafZeroPkForger`,
  `Cslib.Crypto.MerkleSignature.succProbability_indexedEufCmaGame_oneQueryLeafZeroPkForger`,
  `Cslib.Crypto.MerkleSignature.succProbability_eufOneTimeGame_oneTimeForger_leafZero_le`:
  optimality of the `2 ^ depth n` plug-and-pray factor.

## References

* [R. C. Merkle, *A Certified Digital Signature*][Merkle1989], Section 6.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 8.9,
  13.2, and 14.6.1.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace MerkleSignature

/-! ### Query-count bounds for `oneTimeForger` -/

private def plantedRem (i : ℕ) (signed : List (ℕ × List Bool)) : ℕ :=
  if i ∈ signed.map Prod.fst then 0 else 1

private theorem isQueryBounded_plantedQuery_step (H : List Bool → List Bool → List Bool)
    (k : List Bool) (keys : List (List Bool × List Bool)) (i bound : ℕ)
    (r : ℕ × List Bool) (signed : List (ℕ × List Bool)) :
    ProbOracleComp.IsQueryBounded
      (spec := fun _ : Unit × List Bool => List Bool)
      ((fun ots => (encodeSignature (keys.getD i ([], [])).1 ots
        (merklePath H k (keys.map Prod.fst) i), r :: signed)) <$>
        (List.take bound <$> ProbOracleComp.query ((), H k r.2))) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

private theorem isQueryBounded_run_plantedHandler (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)
    (n : ℕ) (k : List Bool) (keys : List (List Bool × List Bool)) (i bound : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) (signed : List (ℕ × List Bool)) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
        (plantedHandler S H depth n k keys i bound)) prog).run signed).IsQueryBounded
      (plantedRem i signed) := by
  refine ProbOracleComp.isQueryBounded_run_interpret_of_potential (plantedRem i)
    (fun req signed cont hcont => ?_) prog signed
  unfold plantedHandler
  dsimp only
  set r := IndexedSignatureScheme.requestDecoder.decode req.2
  split_ifs with hguard hi
  · have hnotin : i ∉ signed.map Prod.fst := hi ▸ hguard.2
    have hrem0 : plantedRem i (r :: signed) = 0 := by simp [plantedRem, hi]
    have hrem1 : plantedRem i signed = 1 := by simp [plantedRem, hnotin]
    rw [← bind_pure_comp, bind_assoc, hrem1]
    simp only [pure_bind]
    exact ProbOracleComp.isCostBounded_query_map_bind fun ots =>
      (hcont (encodeSignature (keys.getD i ([], [])).1 ots
        (merklePath H k (keys.map Prod.fst) i), r :: signed)).mono (Nat.le_of_eq hrem0)
  · have hrem_le : plantedRem i (r :: signed) ≤ plantedRem i signed := by
      simp only [plantedRem, List.map_cons, List.mem_cons, Ne.symm hi, false_or]
      exact le_rfl
    rw [← bind_pure_comp, bind_assoc]
    simp only [pure_bind]
    exact ProbOracleComp.isCostBounded_sample_bind fun sig =>
      (hcont (sig, r :: signed)).mono hrem_le
  · rw [pure_bind]
    exact hcont ([], signed)

/-- Unconditionally for every indexed forger `adversary` (even without a query bound),
`oneTimeForgerAt` makes at most `1` external query to `S`'s one-time signing oracle. -/
theorem oneTimeForgerAt_isQueryBounded_one (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ) (bound : ℕ → ℕ)
    (adversary : IndexedForger) (i n : ℕ) (vk : List Bool) :
    (oneTimeForgerAt S H depth bound adversary i n vk).IsQueryBounded 1 := by
  unfold oneTimeForgerAt
  refine ProbOracleComp.isCostBounded_sample_bind fun setup => ?_
  have hrun := isQueryBounded_run_plantedHandler S H depth n setup.1 setup.2 i (bound n)
    (adversary n (publicKey H setup.1 setup.2)) []
  have hrem : plantedRem i ([] : List (ℕ × List Bool)) = 1 := by simp [plantedRem]
  rw [hrem] at hrun
  exact hrun.bind_pure

/-- Unconditionally for every indexed forger `adversary` (even without a query bound),
`oneTimeForger` makes at most `1` external query to `S`'s one-time signing oracle. -/
theorem oneTimeForger_isQueryBounded_one (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ) (bound : ℕ → ℕ)
    (adversary : IndexedForger) (n : ℕ) (vk : List Bool) :
    (oneTimeForger S H depth bound adversary n vk).IsQueryBounded 1 :=
  ProbOracleComp.isCostBounded_sample_bind fun i =>
    oneTimeForgerAt_isQueryBounded_one S H depth bound adversary i n vk

/-- Every `Game.WithinAllQueries n q` indexed forger induces a `Game.WithinAllQueries n (min q 1)`
one-time forger through `oneTimeForger`. -/
theorem withinAllQueries_oneTimeForger (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ) (bound : ℕ → ℕ)
    (adversary : IndexedForger) {n q : ℕ}
    (h : Game.WithinAllQueries n q adversary) :
    Game.WithinAllQueries n (min q 1)
      (oneTimeForger S H depth bound adversary) := by
  intro vk
  by_cases hzero : q = 0
  · subst hzero
    rw [Nat.zero_min]
    unfold oneTimeForger oneTimeForgerAt
    refine ProbOracleComp.isCostBounded_sample_bind fun i =>
      ProbOracleComp.isCostBounded_sample_bind fun setup => ?_
    have hhandler : ∀ req (signed : List (ℕ × List Bool)),
        ((plantedHandler S H depth n setup.1 setup.2 i (bound n) req).run
          signed).IsQueryBounded 1 := by
      intro req signed
      unfold plantedHandler
      dsimp only [StateT.run]
      split_ifs
      · exact isQueryBounded_plantedQuery_step H setup.1 setup.2 i (bound n) _ signed
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.sample _)).mono (Nat.zero_le 1)
      · exact .pure _ 1
    exact (ProbOracleComp.IsCostBounded.run_interpret hhandler
      (h (publicKey H setup.1 setup.2)) []).bind_pure
  · rw [min_eq_right (Nat.one_le_iff_ne_zero.mpr hzero)]
    exact oneTimeForger_isQueryBounded_one S H depth bound adversary n vk

/-! ### Quantitative `1`-query collision break and plug-and-pray factor optimality -/

/-- One-query forger exploiting a known hash collision `(m₀, m₁)` at leaf `0`: queries `(0, m₀)`
once and outputs the returned signature on `m₁` at leaf `0`. -/
def collisionForgeAdv (m₀ m₁ : List Bool) : IndexedForger := fun _ _ => do
  let sig ← ProbOracleComp.query ((), encProd encUnary encBits (0, m₀))
  return (0, m₁, sig)

/-- `collisionForgeAdv m₀ m₁` satisfies `Game.WithinAllQueries n 1`. -/
theorem withinAllQueries_collisionForgeAdv (m₀ m₁ : List Bool) (n : ℕ) :
    Game.WithinAllQueries n 1 (collisionForgeAdv m₀ m₁) := fun _ =>
  (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem undelimit_publicKey (H : List Bool → List Bool → List Bool)
    (k : List Bool) (keys : List (List Bool × List Bool)) :
    undelimit (publicKey H k keys) = k := by
  simp [publicKey, encProd_apply, encBits_apply]

/-- For any underlying scheme `S`, a distinct message pair `(m₀, m₁)` colliding under every `n`-bit
hash key `k` yields an explicit `1`-query forger winning `MerkleSignature.scheme`'s indexed
EUF-CMA game with probability `1`. Thus the additive collision-resistance term is necessary even
against `1`-query adversaries and even when `S` is `OneTimeEUFCMA`. -/
theorem succProbability_indexedEufCmaGame_eq_one_of_collision (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    {n : ℕ} {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (hcoll : ∀ k : List Bool, k.length = n → H k m₀ = H k m₁) :
    Game.succProbability (ProbComp.eval
      ((scheme S H depth hH hlen hcap).indexedEufCmaGame (collisionForgeAdv m₀ m₁) n)) = 1 := by
  have hpos : 0 < 2 ^ depth n := Nat.one_le_two_pow
  have hone : ProbComp.eval
      ((scheme S H depth hH hlen hcap).indexedEufCmaGame (collisionForgeAdv m₀ m₁) n) =
      PMF.pure true := by
    simp only [IndexedSignatureScheme.indexedEufCmaGame, collisionForgeAdv, scheme,
      ProbComp.eval_bind, ProbComp.eval_pure, interp_norm, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    obtain ⟨k, otsKeys, hk, _, _, heq⟩ := mem_support_keyGen hkeys
    simp only [IndexedSignatureScheme.indexedSigningOracle, StateT.run,
      IndexedSignatureScheme.requestDecoder.decode_enc, hpos, List.map_nil, List.not_mem_nil,
      not_false_eq_true, and_self, ↓reduceIte]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    have hver0 : verify S H depth keys.1 0 m₀ sig = true :=
      verify_sign hlen n keys hkeys hpos m₀ sig hsig
    have hkeq : undelimit keys.1 = k := by
      rw [heq]
      exact undelimit_publicKey H k otsKeys
    have hverify1 : verify S H depth keys.1 0 m₁ sig = verify S H depth keys.1 0 m₀ sig := by
      simp only [verify, hkeq, hcoll k hk]
    have hnot : (0, m₁) ≠ (0, m₀) := fun h => hne (congrArg Prod.snd h).symm
    simp only [decide_true, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_eq_false_iff_ne.mpr hnot, Bool.not_false, hverify1, hver0, Bool.and_self]
  simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- One-query leaf-`0` forger: queries `(0, m₀)` to extract the leaf-`0` verification key `vk₀` and
Merkle authentication path `path₀`, reads the hash key `k` from `pk`, and synthesizes an unqueried
signature `otsOfVk k vk₀` on `m₁ ≠ m₀` at leaf `0`. -/
def oneQueryLeafZeroPkForger (m₀ m₁ : List Bool)
    (otsOfVk : List Bool → List Bool → List Bool) : IndexedForger := fun _ pk => do
  let sig₀ ← ProbOracleComp.query ((), encProd encUnary encBits (0, m₀))
  let (vk₀, _, path₀) := signatureDecoder.decode sig₀
  let k := undelimit pk
  return (0, m₁, encodeSignature vk₀ (otsOfVk k vk₀) path₀)

/-- `oneQueryLeafZeroPkForger m₀ m₁ otsOfVk` satisfies `Game.WithinAllQueries n 1`. -/
theorem withinAllQueries_oneQueryLeafZeroPkForger (m₀ m₁ : List Bool)
    (otsOfVk : List Bool → List Bool → List Bool) (n : ℕ) :
    Game.WithinAllQueries n 1
      (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk) := fun _ =>
  (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Whenever `otsOfVk k vk` produces valid `S`-signatures on `H k m₁` for supported verification
keys of `S`, `oneQueryLeafZeroPkForger` breaks `MerkleSignature.scheme` with probability `1`
using `1` signing query. -/
theorem succProbability_indexedEufCmaGame_oneQueryLeafZeroPkForger (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)
    {n : ℕ} {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (otsOfVk : List Bool → List Bool → List Bool)
    (hots : ∀ k : List Bool, k.length = n →
      ∀ x ∈ (ProbComp.eval (S.keyGen n)).support, S.verify x.1 (H k m₁) (otsOfVk k x.1) = true) :
    Game.succProbability (ProbComp.eval ((scheme S H depth hH hlen hcap).indexedEufCmaGame
      (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk) n)) = 1 := by
  have hpos : 0 < 2 ^ depth n := Nat.one_le_two_pow
  have hone : ProbComp.eval ((scheme S H depth hH hlen hcap).indexedEufCmaGame
      (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk) n) = PMF.pure true := by
    simp only [IndexedSignatureScheme.indexedEufCmaGame, oneQueryLeafZeroPkForger, scheme,
      ProbComp.eval_bind, ProbComp.eval_pure, interp_norm, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    obtain ⟨k, otsKeys, hk, hotsLen, hotsMem, heq⟩ := mem_support_keyGen hkeys
    simp only [IndexedSignatureScheme.indexedSigningOracle, StateT.run,
      IndexedSignatureScheme.requestDecoder.decode_enc, hpos, List.map_nil, List.not_mem_nil,
      not_false_eq_true, and_self, ↓reduceIte]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun sig₀ hsig₀ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    have hkeq : undelimit keys.1 = k := by
      rw [heq]
      exact undelimit_publicKey H k otsKeys
    have hver0 : verify S H depth keys.1 0 m₀ sig₀ = true :=
      verify_sign hlen n keys hkeys hpos m₀ sig₀ hsig₀
    rw [heq] at hsig₀
    supp_cases hsig₀ [sign, secretKey, secretKeyDecoder.decode_enc, signWith] with ⟨ots, _, rfl⟩
    have hmem0 : otsKeys.getD 0 ([], []) ∈ (ProbComp.eval (S.keyGen n)).support := by
      rcases otsKeys with _ | ⟨hd, tl⟩
      · exact absurd hotsLen (Nat.ne_of_lt Nat.one_le_two_pow)
      · exact hotsMem hd List.mem_cons_self
    have hver0' := hver0
    simp only [verify, Bool.and_eq_true, encodeSignature, signatureDecoder.decode_enc,
      hkeq] at hver0'
    have hpk : (encProd encBits encBits (k, dropDelimited keys.1) == keys.1) = true :=
      hver0'.1.1.1
    have hmerkle : merkleVerify H k (depth k.length) (dropDelimited keys.1) 0
        (otsKeys.getD 0 ([], [])).1 (merklePath H k (otsKeys.map Prod.fst) 0) = true :=
      hver0'.1.2
    have hnot : (0, m₁) ≠ (0, m₀) := fun h => hne (congrArg Prod.snd h).symm
    simp only [verify, encodeSignature, signatureDecoder.decode_enc, decide_true,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne.mpr hnot,
      Bool.not_false, hkeq, hpk, beq_self_eq_true, hmerkle, hots k hk _ hmem0, Bool.and_self]
  simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Support helper: in `plantKeys S depth n i vk` with `i ≥ 1`, every leaf-`0` key pair `(front ++
(vk, []) :: back).getD 0 ([], [])` is sampled from `S.keyGen n`. -/
private theorem eval_plantKeys_leafZero {S : SignatureScheme} {depth : ℕ → ℕ} {n i : ℕ}
    (hi : 1 ≤ i) (vk : List Bool) :
    (ProbComp.eval (plantKeys S depth n i vk)).map (fun setup => setup.2.getD 0 ([], [])) =
      ProbComp.eval (S.keyGen n) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [plantKeys, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_pure,
    pmf_norm]
  refine (PMF.bind_const _ _).trans ?_
  have hhd : ∀ (a : List Bool × List Bool) (t : List (List Bool × List Bool)),
      (a :: t).getD 0 ([], []) = a := fun _ _ => by simp
  simp only [List.cons_append, hhd]
  calc ((S.keyGen n).eval.bind fun a =>
        (ProbComp.eval (OracleComp.replicate j (S.keyGen n))).bind fun _ =>
          (ProbComp.eval (OracleComp.replicate (2 ^ depth n - (j + 1) - 1) (S.keyGen n))).bind
            fun _ => PMF.pure a)
      = (S.keyGen n).eval.bind PMF.pure := by
          congr 1 with a : 1
          rw [PMF.bind_const, PMF.bind_const]
    _ = (S.keyGen n).eval := PMF.bind_pure _

private theorem succProbability_eufOneTimeGame_oneTimeForgerAt_le
    (S : SignatureScheme) (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)
    (bound : ℕ → ℕ) {n : ℕ} {m₀ m₁ : List Bool} (otsOfVk : List Bool → List Bool → List Bool)
    (hdisj : ∀ k : List Bool, k.length = n →
      ∀ x₀ ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ x₁ ∈ (ProbComp.eval (S.keyGen n)).support,
      S.verify x₁.1 (H k m₁) (otsOfVk k x₀.1) = true → x₀.1 = x₁.1)
    {i : ℕ} (hi : 1 ≤ i) :
    ProbComp.eval (S.eufOneTimeGame (oneTimeForgerAt S H depth bound
        (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk) i) n) true ≤
      ((ProbComp.eval (S.keyGen n)).bind fun x₀ =>
        (ProbComp.eval (S.keyGen n)).map fun x₁ => decide (x₀.1 = x₁.1)) true := by
  have hlt0 : 0 < 2 ^ depth n := Nat.one_le_two_pow
  have hne0 : 0 ≠ i := by omega
  have heq_pColl : ((ProbComp.eval (S.keyGen n)).bind fun x₀ =>
      (ProbComp.eval (S.keyGen n)).map fun x₁ => decide (x₀.1 = x₁.1)) =
      (ProbComp.eval (S.keyGen n)).bind fun vk =>
        (ProbComp.eval (plantKeys S depth n i vk.1)).map fun setup =>
          decide ((setup.2.getD 0 ([], [])).1 = vk.1) := by
    refine congrArg (PMF.bind (ProbComp.eval (S.keyGen n))) (funext fun vk => ?_)
    rw [← @eval_plantKeys_leafZero S depth n i hi vk.1, PMF.map_comp]
    congr 1
    ext setup
    simp only [Function.comp_apply, eq_comm]
  rw [heq_pColl]
  simp only [SignatureScheme.eufOneTimeGame, oneTimeForgerAt, oneQueryLeafZeroPkForger,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith,
    interp_norm, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun vk hvk => ?_
  change _ ≤ ((plantKeys S depth n i vk.1).eval.bind fun setup =>
    PMF.pure (decide ((setup.2.getD 0 ([], [])).1 = vk.1))) true
  refine PMF.bind_apply_mono_on_support _ true fun setup hsetup => ?_
  have hk_len : setup.1.length = n := by
    supp_cases hsetup [plantKeys, BitString.eval_sampleList] with ⟨k, hk, _, _, _, _, rfl⟩
    exact BitString.length_of_mem_support_uniformList hk
  have hmem0 : setup.2.getD 0 ([], []) ∈ (ProbComp.eval (S.keyGen n)).support := by
    have hsupp : setup.2.getD 0 ([], []) ∈
        ((ProbComp.eval (plantKeys S depth n i vk.1)).map
          (fun st => st.2.getD 0 ([], []))).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨setup, hsetup, rfl⟩
    rwa [eval_plantKeys_leafZero hi vk.1] at hsupp
  simp only [StateT.run, plantedHandler, IndexedSignatureScheme.requestDecoder.decode_enc,
    hlt0, List.map_nil, List.not_mem_nil, not_false_eq_true, and_self, ↓reduceIte, hne0,
    signWith, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, Prod.map_apply, id_eq,
    pmf_norm]
  simp only [encodeSignature, signatureDecoder.decode_enc, List.contains_nil, Bool.not_false,
    Bool.and_true, undelimit_publicKey]
  by_cases hv :
      S.verify vk.1 (H setup.1 m₁) (otsOfVk setup.1 (setup.2.getD 0 ([], [])).1) = true
  · have heq := hdisj setup.1 hk_len (setup.2.getD 0 ([], [])) hmem0 vk hvk hv
    simp only [heq, decide_true, PMF.pure_apply, ↓reduceIte]
    exact PMF.coe_le_one _ _
  · have hvf :
        S.verify vk.1 (H setup.1 m₁) (otsOfVk setup.1 (setup.2.getD 0 ([], [])).1) = false :=
      Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.and_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, zero_le]

/-- When cross-key verification under `otsOfVk` rejects mismatching verification keys,
`oneTimeForger` applied to `oneQueryLeafZeroPkForger` succeeds with probability at most
`(1 + (2 ^ depth n - 1) * p_keyColl) / 2 ^ depth n`. Together with
`succProbability_indexedEufCmaGame_oneQueryLeafZeroPkForger`, this shows the `2 ^ depth n` factor
on `oneTimeForger` in `succProbability_indexedEufCmaGame_le` (a function of `n`, specific to that
reduction) cannot be improved to a smaller factor when `p_keyColl` and the additive
`collisionFinder` term stay small. -/
theorem succProbability_eufOneTimeGame_oneTimeForger_leafZero_le (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ) (bound : ℕ → ℕ)
    {n : ℕ} {m₀ m₁ : List Bool} (otsOfVk : List Bool → List Bool → List Bool)
    (hdisj : ∀ k : List Bool, k.length = n →
      ∀ x₀ ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ x₁ ∈ (ProbComp.eval (S.keyGen n)).support,
      S.verify x₁.1 (H k m₁) (otsOfVk k x₀.1) = true → x₀.1 = x₁.1) :
    Game.succProbability (ProbComp.eval
      (S.eufOneTimeGame (oneTimeForger S H depth bound
        (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk)) n)) ≤
      (1 + ((2 ^ depth n - 1 : ℕ) : ℝ≥0) * (((ProbComp.eval (S.keyGen n)).bind fun x₀ =>
        (ProbComp.eval (S.keyGen n)).map fun x₁ => decide (x₀.1 = x₁.1)) true).toNNReal) /
        (2 ^ depth n : ℝ≥0) := by
  let pColl : PMF Bool := (ProbComp.eval (S.keyGen n)).bind fun x₀ =>
    (ProbComp.eval (S.keyGen n)).map fun x₁ => decide (x₀.1 = x₁.1)
  have hsum : (2 ^ depth n : ℝ≥0∞) * ProbComp.eval (S.eufOneTimeGame (oneTimeForger S H depth bound
      (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk)) n) true ≤
      1 + ((2 ^ depth n - 1 : ℕ) : ℝ≥0∞) * pColl true := by
    rw [eval_eufOneTimeGame_oneTimeForger, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ← mul_assoc]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    have hsplit0 := Finset.add_sum_erase Finset.univ (fun i : Fin (2 ^ depth n) =>
      ProbComp.eval (S.eufOneTimeGame (oneTimeForgerAt S H depth bound
        (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk) i.val) n) true)
      (Finset.mem_univ (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ depth n)))
    rw [← hsplit0]
    refine add_le_add (PMF.coe_le_one _ _) ?_
    have hcard : (Finset.univ.erase (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ depth n))).card =
        2 ^ depth n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    calc ∑ i ∈ Finset.univ.erase (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ depth n)),
          (ProbComp.eval (S.eufOneTimeGame (oneTimeForgerAt S H depth bound
            (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk) i.val) n)) true
        ≤ ∑ _ ∈ Finset.univ.erase (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ depth n)), pColl true :=
          Finset.sum_le_sum fun i hi =>
            succProbability_eufOneTimeGame_oneTimeForgerAt_le S H depth bound otsOfVk hdisj
              (Nat.one_le_iff_ne_zero.mpr fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))
      _ = ((2 ^ depth n - 1 : ℕ) : ℝ≥0∞) * pColl true := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hdiv : ProbComp.eval (S.eufOneTimeGame (oneTimeForger S H depth bound
      (oneQueryLeafZeroPkForger m₀ m₁ otsOfVk)) n) true ≤
      (1 + ((2 ^ depth n - 1 : ℕ) : ℝ≥0∞) * pColl true) / (2 ^ depth n : ℝ≥0∞) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), mul_comm]
    exact hsum
  ennreal_to_nnreal [Game.succProbability, pColl] using hdiv

end MerkleSignature

end Cslib.Crypto
