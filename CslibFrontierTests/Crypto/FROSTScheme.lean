/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked clients for the word-level FROST threshold Schnorr scheme

Private test client exercising `CslibFrontier.Crypto.Computational.FROST.Scheme` over the
order-`11` Schnorr subgroup modulo `23` (`(23, 11, 2)`):

* Wire decoder polynomial-time composition (`decFROSTSignReq`, `decFROSTCommitWord`).
* Executable `decide` and `ZMod 11` checks on Lagrange reconstruction
  (`Polynomial.evalCoeffListMod`, `frostLagrangeWeight`, `shamirNodes_nodup_zmod`), parameter and
  quorum checks (`frostParamsValid`, `frostQuorumValid`), commitment map lookup
  (`frostLookupCommit`), and round-1 commitment validation (`frostCommitValid`,
  `frostCorruptCommitsValid`), including rejection of identity, non-subgroup, and out-of-range
  elements.
* Positive and negative share, signature, key-generation, and signing-session checks
  (`frostVerifyShareWord`, `frostVerifyWord`, `frostKeyGen`, `frostSignSession`, `frostCommitPair`)
  covering non-canonical scalars, trailing zeros, unvalidated commitments, `threshold = 0`,
  `parties ≥ F.order d`, constant sharing polynomials, malformed requests, and non-identity honest
  commitments.
* Cross-module oracle-PPT instantiation (`isOraclePPTOn_frostSignSession`) and `@[fun_prop]`
  composition checks (`frostParamsValid`, `frostCommitValid`, `frostBindPayload`,
  `frostSessionCommitsB`, `frostSessionReplies`, `frostCorruptCommitsValid`) on
  `schnorrDecodableGroups`, plus a concrete non-vacuous `frost_honest_completeness` theorem on
  `(23, 11, 2)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.FROSTScheme

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.FROST Turing.MultiTapeTM Probability

/-! ### Wire codecs -/

example :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
        (decFROSTSignReq.decode p.1, decFROSTCommitWord.decode p.2))
      (encProd encBits encBits) (encProd encFROSTSignReq encFROSTCommitWord) := by
  have h1 := decFROSTSignReq.computableInPolyTime
  have h2 := decFROSTCommitWord.computableInPolyTime
  polytime

/-! ### Executable checks on Shamir evaluation, quorum validation, and `SchnorrGroup.isElem` -/

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

example :
    ((frostLagrangeWeight 11 [0, 2] 0 * Polynomial.evalCoeffListMod 11 1 [5, 3] +
      frostLagrangeWeight 11 [0, 2] 2 * Polynomial.evalCoeffListMod 11 3 [5, 3] : ℕ) :
        ZMod 11) = 5 := by
  have hnodes : (([0, 2].map (· + 1)).map (Nat.cast : ℕ → ZMod 11)).Nodup :=
    shamirNodes_nodup_zmod (q := 11) (by decide)
      (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
  have hdeg : (Polynomial.ofCoeffList ([5, 3].map (Nat.cast : ℕ → ZMod 11))).degree <
      ([0, 2].map (· + 1)).length := by
    have hnat : (Polynomial.ofCoeffList ([5, 3].map (Nat.cast : ℕ → ZMod 11))).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_ofCoeffList_le ([5, 3].map (Nat.cast : ℕ → ZMod 11))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by simpa using hnat))
  have : Fact (11 : ℕ).Prime := ⟨by norm_num⟩
  have heval := eval_eq_sum_lagrangeWeightNat_mul_eval (q := 11) hnodes hdeg 0
  simp only [Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    frostLagrangeWeight, Nat.cast_add, Nat.cast_mul, Nat.reduceAdd] at heval ⊢
  rw [Polynomial.natCast_evalCoeffListMod, Polynomial.natCast_evalCoeffListMod]
  simp only [List.map_cons, List.map_nil]
  rw [← heval, Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
  simp

example : schnorrGroups.frostParamsValid d23 3 2 = true := by decide
example : schnorrGroups.frostParamsValid d23 3 0 = false := by decide
example : schnorrGroups.frostParamsValid d23 1 2 = false := by decide
example : schnorrGroups.frostParamsValid d23 11 2 = false := by decide
example : schnorrGroups.frostParamsValid d23 12 2 = false := by decide
example : (schnorrGroups.frostParamsValid d23 3 2 = true) ↔ (1 ≤ 2 ∧ 2 ≤ 3 ∧ 3 < 11) :=
  schnorrGroups.frostParamsValid_iff d23 3 2

example : frostQuorumValid 3 2 [0, 2] = true := by decide
example : frostQuorumValid 3 2 [0, 1, 2] = true := by decide
example : frostQuorumValid 3 2 [1, 1] = false := by decide
example : frostQuorumValid 3 2 [0, 3] = false := by decide
example : frostQuorumValid 3 2 [0] = false := by decide
example : frostQuorumValid 3 2 [] = false := by decide
example : frostQuorumValid 3 0 [] = false := by decide
example : frostQuorumValid 3 0 [0] = false := by decide

example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 1 = ⟨[true], [false]⟩ := by decide
example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 0 = ⟨[], []⟩ := by decide

-- Order-11 subgroup mod 23: `2` and `4` are non-identity subgroup elements; `1` (identity), `5`
-- (unit order 22), `25` (out of range), and `[]` fail.
example : schnorrGroups.frostCommitValid SchnorrGroup.isElem d23
    ⟨(2 : ℕ).bits, (4 : ℕ).bits⟩ = true := by decide
example : schnorrGroups.frostCommitValid SchnorrGroup.isElem d23
    ⟨(1 : ℕ).bits, (2 : ℕ).bits⟩ = false := by decide
example : schnorrGroups.frostCommitValid SchnorrGroup.isElem d23
    ⟨(2 : ℕ).bits, (1 : ℕ).bits⟩ = false := by decide
example : schnorrGroups.frostCommitValid SchnorrGroup.isElem d23
    ⟨(25 : ℕ).bits, (2 : ℕ).bits⟩ = false := by decide
example : schnorrGroups.frostCommitValid SchnorrGroup.isElem d23
    ⟨(5 : ℕ).bits, (5 : ℕ).bits⟩ = false := by decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (4 : ℕ).bits⟩)] = true := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(1 : ℕ).bits, (1 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (5 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨[], (2 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1] [] = false := by
  decide

/-! ### Word-algebraic bridges and negative share, signature, keygen, and session checks -/

private theorem wrong_partial_rejected (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (d : F.Desc) (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (F.order d)) • F.generator d
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1
    F.frostVerifyShareWord isElem d (F.frostCommitPair d dN eN) rho lam c
      (F.encode d vk) badZ.val.bits = false := by
  intro vk badZ
  rw [frostCommitPair_encode, Bool.eq_false_iff]
  intro h
  have hvs := ((F.frostVerifyShareWord_encode_iff hmem d
    (commitNonces (F.generator d) (⟨dN, eN⟩ : NoncePair (F.order d))) rho lam c vk badZ).mp h).2.2
  have hhon := verifyShare_partialSign (F.generator d)
    (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c
  have heq : badZ • F.generator d =
      partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d :=
    hvs.trans hhon.symm
  have hbad : badZ = partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1 := rfl
  rw [hbad, add_smul, one_smul] at heq
  set lhs := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d
  have hzero : F.generator d = 0 := calc
    F.generator d = -lhs + (lhs + F.generator d) := (neg_add_cancel_left _ _).symm
    _ = -lhs + lhs := by rw [heq]
    _ = 0 := neg_add_cancel _
  exact (F.generator_ne_zero d) hzero

example (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (schnorrGroups.order d23)) rho lam share c + 1
    schnorrGroups.frostVerifyShareWord schnorrDecodableGroups.isElem d23
      (schnorrGroups.frostCommitPair d23 dN eN) rho lam c
      (schnorrGroups.encode d23 vk) badZ.val.bits = false :=
  wrong_partial_rejected schnorrGroups schnorrDecodableGroups.isElem_eq_true_iff d23 dN eN rho lam
    share c

-- Positive and negative `frostVerifyShareWord` regression checks on `(23, 11, 2)`:
-- valid canonical share passes; shifted `z + 11`, trailing zero, isolated out-of-range
-- `D = 25` (`⟨25, 2⟩`, `z = 1`), isolated identity `E = 1` (`⟨2, 1⟩`, `z = 0`), non-subgroup
-- `(5, 5)`, identity `(1, 1)`, and non-subgroup `vk = 5` (`rho = 2, lam = 1, c = 1, z = 6`,
-- where `2^6 * 5^10 ≡ 1 mod 23` so `encodeSchnorrVerify = true` and only `isElem (d, vk)`
-- rejects) are all rejected.
example :
    let g := schnorrGroups.encode d23 (schnorrGroups.generator d23)
    let vk := schnorrGroups.smul (d23, 5, g)
    let cp := schnorrGroups.frostCommitPair d23 3 4
    let z := schnorrGroups.frostPartialSignWord d23 3 4 2 1 5 2
    let zAlias := ((1 + 2 * 1 * 5) % 11).bits
    let cpOutOfRange : FROSTCommitWord := ⟨(25 : ℕ).bits, (2 : ℕ).bits⟩
    let cpIdentityE : FROSTCommitWord := ⟨(2 : ℕ).bits, (1 : ℕ).bits⟩
    schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23 cp 2 1 2 vk z = true ∧
      schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23 cp 2 1 2 vk
        (ofBits z + 11).bits = false ∧
      schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23 cp 2 1 2 vk
        (z ++ [false]) = false ∧
      schnorrGroups.encodeSchnorrVerify d23 vk
        (schnorrGroups.frostBoundCommitWord d23 cpOutOfRange 1)
        ((2 * 1).bits) (1 : ℕ).bits = true ∧
      schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23
        cpOutOfRange 1 1 2 vk (1 : ℕ).bits = false ∧
      schnorrGroups.encodeSchnorrVerify d23 vk
        (schnorrGroups.frostBoundCommitWord d23 cpIdentityE 1)
        ((2 * 1).bits) [] = true ∧
      schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23
        cpIdentityE 1 1 2 vk [] = false ∧
      schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23
        ⟨(5 : ℕ).bits, (5 : ℕ).bits⟩ 1 1 2 vk zAlias = false ∧
      schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23
        ⟨(1 : ℕ).bits, (1 : ℕ).bits⟩ 2 1 2 vk ((2 * 1 * 5 % 11).bits) = false ∧
      schnorrGroups.encodeSchnorrVerify d23 (5 : ℕ).bits
        (schnorrGroups.frostBoundCommitWord d23 cp 2)
        ((1 * 1).bits) (6 : ℕ).bits = true ∧
      schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23 cp 2 1 1
        (5 : ℕ).bits (6 : ℕ).bits = false := by
  decide

example (cp : FROSTCommitWord) (rho lam c : ℕ) (vk : List Bool) (z : ℕ) :
    schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23 cp rho lam c vk
      (z + 11).bits = false := by
  have hdec := Decoder.nat.decode_enc (z + 11)
  change ofBits (z + 11).bits = z + 11 at hdec
  have hge : schnorrGroups.order d23 ≤ ofBits (z + 11).bits := by
    change 11 ≤ ofBits (z + 11).bits
    omega
  exact schnorrGroups.frostVerifyShareWord_eq_false_of_noncanonical_scalar SchnorrGroup.isElem d23
    cp rho lam c vk (z + 11).bits (Or.inl hge)

example (rho lam c : ℕ) (vk zWord : List Bool) :
    schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23
      ⟨(25 : ℕ).bits, (2 : ℕ).bits⟩ rho lam c vk zWord = false ∧
    schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23
      ⟨(2 : ℕ).bits, (1 : ℕ).bits⟩ rho lam c vk zWord = false ∧
    schnorrGroups.frostVerifyShareWord SchnorrGroup.isElem d23
      ⟨(5 : ℕ).bits, (5 : ℕ).bits⟩ rho lam c vk zWord = false :=
  ⟨schnorrGroups.frostVerifyShareWord_eq_false_of_invalid_commit SchnorrGroup.isElem d23 _ rho lam
      c vk zWord (by decide),
    schnorrGroups.frostVerifyShareWord_eq_false_of_invalid_commit SchnorrGroup.isElem d23 _ rho lam
      c vk zWord (by decide),
    schnorrGroups.frostVerifyShareWord_eq_false_of_invalid_commit SchnorrGroup.isElem d23 _ rho lam
      c vk zWord (by decide)⟩

example (cp : CommitPair (schnorrGroups.Carrier d23)) :
    schnorrGroups.frostCommitValid schnorrDecodableGroups.isElem d23
        ⟨schnorrGroups.encode d23 cp.D, schnorrGroups.encode d23 cp.E⟩ = true ↔
      cp.D ≠ 0 ∧ cp.E ≠ 0 :=
  schnorrGroups.frostCommitValid_encode_iff schnorrDecodableGroups.isElem_eq_true_iff d23 cp

-- Negative `frostVerifyWord` regression checks: shifted `z + 11`, trailing zero, and identity `pk`
-- all short-circuit to `PMF.pure (false, st)` with zero RO queries.
example (width : ℕ) (pk msg R : List Bool) (z : ZMod (schnorrGroups.order d23))
    {Store : Type} (handler : Unit × List Bool → StateT Store PMF (List Bool)) (st : Store) :
    ProbOracleComp.runWith handler
        (schnorrGroups.frostVerifyWord d23 width pk msg
          (encProd encBits encBits (R, (z.val + 11).bits))) st = PMF.pure (false, st) ∧
      ProbOracleComp.runWith handler
        (schnorrGroups.frostVerifyWord d23 width pk msg
          (encProd encBits encBits (R, (2 : ℕ).bits ++ [false]))) st = PMF.pure (false, st) ∧
      ProbOracleComp.runWith handler
        (schnorrGroups.frostVerifyWord d23 width (schnorrGroups.encode d23 0) msg
          (encProd encBits encBits (schnorrGroups.encode d23 0, []))) st =
        PMF.pure (false, st) := by
  refine ⟨schnorrGroups.frostVerifyWord_noncanonical_eq_false d23 width pk msg _ handler st
      (Or.inr (Or.inr (Or.inl ?_))),
    schnorrGroups.frostVerifyWord_noncanonical_eq_false d23 width pk msg _ handler st
      (Or.inr (Or.inr (Or.inr ?_))),
    schnorrGroups.frostVerifyWord_noncanonical_eq_false d23 width _ msg _ handler st (Or.inl rfl)⟩
  · rw [(Decoder.bits.pair Decoder.bits).decode_enc]
    have hdec := Decoder.nat.decode_enc (z.val + 11)
    change ofBits (z.val + 11).bits = z.val + 11 at hdec
    change 11 ≤ ofBits (z.val + 11).bits
    omega
  · rw [(Decoder.bits.pair Decoder.bits).decode_enc]
    dsimp only
    decide

-- Negative `frostKeyGen` regression checks: `threshold = 0` and `parties = 11` emit empty shares
-- and non-identity `pk`; valid `2`-of-`3` never emits identity `pk` or constant shares.
example (n : ℕ) {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (h0 : (pk, vks, shares) ∈ (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 0)).support) :
    pk ≠ schnorrGroups.encode d23 0 ∧ vks = [] ∧ shares = [] :=
  schnorrGroups.frostKeyGen_invalid_params_empty_shares n d23 3 0 (by decide) h0

example (n : ℕ) {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hwrap : (pk, vks, shares) ∈ (ProbComp.eval (schnorrGroups.frostKeyGen n d23 11 2)).support) :
    pk ≠ schnorrGroups.encode d23 0 ∧ vks = [] ∧ shares = [] :=
  schnorrGroups.frostKeyGen_invalid_params_empty_shares n d23 11 2 (by decide) hwrap

example (n a : ℕ) (pk : List Bool) (vks : List (List Bool)) :
    (pk, vks, List.replicate 3 a) ∉
      (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support :=
  schnorrGroups.frostKeyGen_not_constant_shares n d23 3 2 (by decide) (by decide) (by decide)
    pk vks a

example (n : ℕ) {pk : List Bool} {vks : List (List Bool)} {shares : List ℕ}
    (hkey : (pk, vks, shares) ∈ (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support) :
    pk ≠ schnorrGroups.encode d23 0 :=
  schnorrGroups.frostKeyGen_pk_ne_zero n d23 3 2 hkey

-- Negative `frostSignSession` regression checks: malformed request words are rejected with zero
-- RO queries, and every honest reply carries non-identity commitments `(D_i, E_i)`.
example (n width : ℕ) (pk : List Bool) (corrupt shares : List ℕ)
    {Store : Type} (handler : Unit × List Bool → StateT Store PMF (List Bool)) (st : Store) :
    ProbOracleComp.runWith handler
        (schnorrGroups.frostSignSession SchnorrGroup.isElem n d23 3 2 width pk corrupt shares [])
        st = PMF.pure (encSilentOption (encList encFROSTShareReply) none, st) ∧
      ProbOracleComp.runWith handler
        (schnorrGroups.frostSignSession SchnorrGroup.isElem n d23 3 2 width pk corrupt shares
          [false])
        st = PMF.pure (encSilentOption (encList encFROSTShareReply) none, st) ∧
      ProbOracleComp.runWith handler
        (schnorrGroups.frostSignSession SchnorrGroup.isElem n d23 3 2 width pk corrupt shares
          [true])
        st = PMF.pure (encSilentOption (encList encFROSTShareReply) none, st) := by
  have hshort : ∀ (w : List Bool), w.length < 2 →
      encFROSTSignReq (decFROSTSignReq.decode w) ≠ w := by
    intro w hw heq
    have hlen := congrArg List.length heq
    simp only [encFROSTSignReq_apply, encFROSTSignReqFields, encProd_apply, delimit,
      List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  exact ⟨schnorrGroups.frostSignSession_rejects_malformed_req SchnorrGroup.isElem n d23 3 2 width
      pk corrupt shares [] handler st (hshort [] (by decide)),
    schnorrGroups.frostSignSession_rejects_malformed_req SchnorrGroup.isElem n d23 3 2 width
      pk corrupt shares [false] handler st (hshort [false] (by decide)),
    schnorrGroups.frostSignSession_rejects_malformed_req SchnorrGroup.isElem n d23 3 2 width
      pk corrupt shares [true] handler st (hshort [true] (by decide))⟩

example (n width : ℕ) (pk : List Bool) (corrupt shares : List ℕ) (reqWord : List Bool)
    {Store : Type} (handler : Unit × List Bool → StateT Store PMF (List Bool))
    {st st' : Store} {replies : List FROSTShareReply}
    (hsig : (encSilentOption (encList encFROSTShareReply) (some replies), st') ∈
      (ProbOracleComp.runWith handler
        (schnorrGroups.frostSignSession SchnorrGroup.isElem n d23 3 2 width pk corrupt shares
          reqWord) st).support) :
    ∀ r ∈ replies, r.commit.D ≠ schnorrGroups.encode d23 0 ∧
      r.commit.E ≠ schnorrGroups.encode d23 0 :=
  schnorrGroups.frostSignSession_honest_commits_nonidentity n d23 3 2 width pk corrupt shares
    reqWord handler hsig

/-! ### Efficiency certificates (`@[fun_prop]`, `IsOraclePPTOn`) and completeness -/

example {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → schnorrGroups.Desc} {parties threshold width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      schnorrGroups.frostSignSession schnorrDecodableGroups.isElem (n a) (d a)
        (parties a) (threshold a) (width a) (pk a) (corrupt a) (shares a) (reqWord a)) :=
  schnorrGroups.isOraclePPTOn_frostSignSession
    schnorrDecodableGroups.computableInPolyTime_isElem schnorrDecodableGroups.isElem_eq_true_iff
    hn hd hp ht hw hpk hcorr hsh hreq

example {α : Type} {enc : α ↪ List Bool}
    {d : α → schnorrGroups.Desc} {parties threshold : α → ℕ}
    {quorum corrupt shares : α → List ℕ}
    {pk msg : α → List Bool} {cc : α → List (ℕ × FROSTCommitWord)}
    {hn : α → List (ℕ × ℕ × ℕ)} {rhoNats : α → List ℕ} {cNat dN eN : α → ℕ}
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hpk : ComputableInPolyTime pk enc encBits) (hmsg : ComputableInPolyTime msg enc encBits)
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat))
    (hc : ComputableInPolyTime cNat enc encNat) (hdn : ComputableInPolyTime dN enc encNat)
    (hen : ComputableInPolyTime eN enc encNat) :
    ComputableInPolyTime (fun a => schnorrGroups.frostParamsValid (d a) (parties a) (threshold a))
      enc encBool ∧
    ComputableInPolyTime (fun a => frostQuorumValid (parties a) (threshold a) (quorum a))
      enc encBool ∧
    ComputableInPolyTime (fun a => frostLagrangeWeight (schnorrGroups.order (d a)) (quorum a) 0)
      enc encNat ∧
    ComputableInPolyTime (fun a => schnorrGroups.frostCommitPair (d a) (dN a) (eN a))
      enc encFROSTCommitWord ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostCommitValid schnorrDecodableGroups.isElem (d a)
          (schnorrGroups.frostCommitPair (d a) (dN a) (eN a))) enc encBool ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostBindPayload (d a) (pk a) 0 (msg a) (cc a)) enc encBits ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostSessionReplies (d a) (quorum a) (corrupt a) (shares a)
          (schnorrGroups.frostSessionCommitsB (d a) (quorum a) (corrupt a) (cc a) (hn a))
          (hn a) (rhoNats a) (cNat a)) enc (encList encFROSTShareReply) ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostCorruptCommitsValid schnorrDecodableGroups.isElem (d a) (corrupt a)
          (quorum a) (cc a)) enc encBool := by
  have helem := schnorrDecodableGroups.computableInPolyTime_isElem
  refine ⟨by polytime, by polytime, by polytime, by polytime, by polytime, by polytime,
    by polytime, by polytime⟩

private theorem d23_honest_completeness_nonvacuous (n width : ℕ) (msg : List Bool)
    (store : List (List Bool × BitString width)) :
    ∃ (pk : List Bool) (vks : List (List Bool)) (shares : List ℕ)
      (replies : List FROSTShareReply) (rhoBits : List (BitString width))
      (R : schnorrGroups.Carrier d23) (c : BitString width)
      (store' : List (List Bool × BitString width)),
      (pk, vks, shares) ∈ (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support ∧
      replies.map FROSTShareReply.party = [0, 2] ∧
      rhoBits.length = replies.length ∧
      (∀ p ∈ replies.zip rhoBits,
        store'.lookup
            (schnorrGroups.frostBindPayload d23 pk p.1.party msg
              (replies.map fun r => (r.party, r.commit))) = some p.2 ∧
          schnorrGroups.frostVerifyShareWord schnorrDecodableGroups.isElem d23 p.1.commit
            (ofBits (List.ofFn p.2))
            (frostLagrangeWeight (schnorrGroups.order d23) [0, 2] p.1.party)
            (ofBits (List.ofFn c)) (vks.getD p.1.party []) p.1.response = true) ∧
      schnorrGroups.encode d23 R = schnorrGroups.frostGroupCommitWord
        schnorrDecodableGroups.isElem d23
        ((replies.zip rhoBits).map fun p => (p.1.commit, ofBits (List.ofFn p.2))) ∧
      store'.lookup (schnorrGroups.frostSigPayload d23 (schnorrGroups.encode d23 R) pk msg) =
        some c ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (schnorrGroups.frostVerifyWord d23 width pk msg
            (schnorrGroups.frostAggregateWord d23 (schnorrGroups.encode d23 R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨⟨pk, vks, shares⟩, hkey⟩ :=
    (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support_nonempty
  obtain ⟨⟨repliesWord, store'⟩, hsig⟩ :=
    (ProbOracleComp.runWith (frostLazyROM width)
      (schnorrGroups.frostSignSession schnorrDecodableGroups.isElem n d23 3 2 width
        pk [] shares (encFROSTSignReq ⟨[0, 2], msg, []⟩)) store).support_nonempty
  obtain ⟨replies, rhoBits, R, c, -, hparties, hrhoLen, hbindVer, hRword, hlook, hver⟩ :=
    schnorrGroups.frost_honest_completeness schnorrDecodableGroups.isElem_eq_true_iff
      n d23 3 2 width (by decide : 3 < schnorrGroups.order d23)
      hkey (by decide : frostQuorumValid 3 2 [0, 2] = true) msg hsig
  exact ⟨pk, vks, shares, replies, rhoBits, R, c, store', hkey, hparties, hrhoLen, hbindVer,
    hRword, hlook, hver⟩

end CslibFrontierTests.Crypto.FROSTScheme
