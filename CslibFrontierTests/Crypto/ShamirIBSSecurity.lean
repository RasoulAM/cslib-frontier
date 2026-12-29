/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.ShamirIBS.Security
import CslibFrontier.Crypto.Computational.ShamirIBS.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete checks and clients for RSA Shamir IBS security

Validates `Cslib.Crypto.ShamirIBS` on concrete `ZMod 35` witnesses (`desc35`), concrete fork
extraction and `eval_shamirForkPass` execution, a randomized Bertrand-prime RSA generator client
(`uniformBertrandRSAGen`, satisfying unconditional key-size and exponent bounds while deriving
`EUFIDCMA` conditionally on `RSAUnitOneWay` or `RSAOneWay`), positive non-degeneracy and
deterministic-generator falsification witnesses (`not_rsaOneWay_pure_of_computable`), and the
explicit non-vacuity refutation `not_eufIdCma_rsa35` via `not_eufIdCma_of_bounded_totient`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.ShamirIBSSecurity

open Cslib Cslib.Crypto Cslib.Crypto.ShamirIBS Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Concrete small RSA parameters `N = 5 * 7 = 35`, `e = 5`, `d = 5`. -/
@[expose] def desc35 : RSADesc where
  p := 5
  q := 7
  e := 5
  d := 5
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete honest key extraction, signing, and verification modulo `35`. -/
example :
    verifyWord desc35.publicKey 4 3
      (signCoreWord desc35.modulus desc35.e (extractKeyWord desc35 4) 2 3) = true := by
  decide

/-- Concrete zero-knowledge simulation agreement (`signCoreWord` vs `simSignCoreWord`) mod `35`. -/
example :
    signCoreWord 35 5 2 27 3 = simSignCoreWord 35 5 (2 ^ 5 % 35) 3 3 := by
  have hklt : BinaryGcd.modInv 3 5 < 5 := BinaryGcd.modInv_lt (by decide)
  have hkmod : 3 * BinaryGcd.modInv 3 5 % 5 = 1 :=
    Eq.trans (BinaryGcd.mul_modInv_modEq_one (by decide : 0 < 5) (by decide : Nat.Coprime 3 5))
      (by decide)
  have hk : BinaryGcd.modInv 3 5 = 2 := by omega
  have hjlt : BinaryGcd.modInv 32 35 < 35 := BinaryGcd.modInv_lt (by decide)
  have hjmod : 32 * BinaryGcd.modInv 32 35 % 35 = 1 :=
    Eq.trans (BinaryGcd.mul_modInv_modEq_one (by decide : 0 < 35) (by decide : Nat.Coprime 32 35))
      (by decide)
  have hj : BinaryGcd.modInv 32 35 = 23 := by omega
  have hid32 : 2 ^ 5 % 35 = 32 := by decide
  simp only [simSignCoreWord, simCommitWord, simRespondWord, hid32, hk, hj]
  decide

/-- Concrete two-pass fork extraction algebraic soundness modulo `35`. -/
example :
    let sk := extractKeyWord desc35 4
    let t := commitWord 35 5 2
    let s1 := respondWord 35 sk 2 1
    let s2 := respondWord 35 sk 2 3
    (forkExtractKeyWord 35 5 1 3 t s1 s2) ^ 5 ≡ 4 [MOD 35] := by
  intro sk t s1 s2
  have hv1 : verifyWord desc35.publicKey 4 1 (encodeSig (t, s1)) = true :=
    verifyWord_signCoreWord_extractKey desc35 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hv2 : verifyWord desc35.publicKey 4 3 (encodeSig (t, s2)) = true :=
    verifyWord_signCoreWord_extractKey desc35 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmod : desc35.modulus = 35 := rfl
  have he : desc35.e = 5 := rfl
  simp only [verifyWord, hmod, he, decodeSig_encodeSig, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, powMod_of_ne_zero (by decide : (35 : ℕ) ≠ 0)] at hv1 hv2
  rcases hv1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, ht⟩, hs1⟩, heq1⟩
  rcases hv2 with ⟨⟨_, hs2⟩, heq2⟩
  have h1 : s1 ^ 5 ≡ 4 * t ^ 1 [MOD 35] := by
    rw [Nat.ModEq]
    simpa only [Nat.mul_mod_mod] using heq1
  have h2 : s2 ^ 5 ≡ 4 * t ^ 3 [MOD 35] := by
    rw [Nat.ModEq]
    simpa only [Nat.mul_mod_mod] using heq2
  exact (forkExtractKeyWord_pow_modEq (by decide) (by decide) (by decide) ht hs1 hs2
    (by decide) h1 h2).2

/-- Boundary checks on `desc35`: wrong challenge, tampered signature, trailing `true` or `false`
bits, internal non-canonical padding on `t`, empty wire, wrong public key, degenerate moduli
`N = 0, 1`, degenerate exponents `e = 0, 1`, zero challenge `c = 0`, trivial commitment `t = 1`
(including `(1, 1)` on `idVal = 1` and nonce `r = 1`), shifted/zero/non-unit identities, and
out-of-range or non-unit `(t, s)` all fail verification, while honest signing on `idVal = 1` with
nontrivial nonce `r = 2` succeeds and `nontrivialUnit` avoids `1`. -/
example :
    let t := commitWord 35 5 2
    let s := respondWord 35 (extractKeyWord desc35 4) 2 3
    let sig := signCoreWord desc35.modulus desc35.e (extractKeyWord desc35 4) 2 3
    verifyWord desc35.publicKey 4 3 sig = true ∧
      verifyWord desc35.publicKey 1 3 (signCoreWord 35 5 (extractKeyWord desc35 1) 2 3) = true ∧
      verifyWord desc35.publicKey 4 2 sig = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t, 1)) = false ∧
      verifyWord desc35.publicKey 4 3 (sig ++ [true]) = false ∧
      verifyWord desc35.publicKey 4 3 (sig ++ [false]) = false ∧
      verifyWord desc35.publicKey 4 3
        (encProd encBits encBits (encNat t ++ [false], encNat s)) = false ∧
      verifyWord desc35.publicKey 4 3 [] = false ∧
      verifyWord ⟨33, 5⟩ 4 3 sig = false ∧
      verifyWord ⟨1, 5⟩ 4 3 [] = false ∧
      verifyWord ⟨1, 5⟩ 4 3 (encodeSig (0, 0)) = false ∧
      verifyWord ⟨0, 5⟩ 4 3 [] = false ∧
      verifyWord ⟨35, 1⟩ 4 3 (encodeSig (1, 4)) = false ∧
      verifyWord ⟨35, 0⟩ 4 3 sig = false ∧
      verifyWord desc35.publicKey 4 0 sig = false ∧
      verifyWord desc35.publicKey 1 3 (encodeSig (1, 1)) = false ∧
      verifyWord desc35.publicKey 4 3 (signCoreWord 35 5 (extractKeyWord desc35 4) 1 3) = false ∧
      verifyWord desc35.publicKey (4 + 35) 3 sig = false ∧
      verifyWord desc35.publicKey 0 3 sig = false ∧
      verifyWord desc35.publicKey 5 3 sig = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t + 35, s)) = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t, s + 35)) = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (5, s)) = false ∧
      verifyWord desc35.publicKey 4 3 (encodeSig (t, 7)) = false ∧
      nontrivialUnit 35 0 = 2 ∧ nontrivialUnit 35 1 = 2 ∧
      nontrivialUnit 35 5 = 2 ∧ nontrivialUnit 6 0 = 5 := by
  decide

private theorem ofBits_append_false (w : List Bool) : ofBits (w ++ [false]) = ofBits w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
    change Nat.bit b (ofBits (ws ++ [false])) = Nat.bit b (ofBits ws)
    rw [ih]

private theorem decodeSig_encodeSig_append_false (t s : ℕ) :
    decodeSig (encodeSig (t, s) ++ [false]) = (t, s) := by
  change (Decoder.nat.decode (undelimit (encProd encBits encBits (encNat t, encNat s) ++ [false])),
    Decoder.nat.decode (dropDelimited (encProd encBits encBits (encNat t, encNat s) ++ [false]))) =
    (t, s)
  rw [encProd_apply, List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append]
  exact Prod.ext (Decoder.nat.decode_enc t)
    ((ofBits_append_false (encNat s)).trans (Decoder.nat.decode_enc s))

private theorem verifyWord_encodeSig_append_false (pk : RSAPublicKey) (idVal c t s : ℕ) :
    verifyWord pk idVal c (encodeSig (t, s) ++ [false]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨_, _, _, hcan, _⟩ := (verifyWord_eq_true_iff_verify pk idVal c _).mp h
  rw [decodeSig_encodeSig_append_false] at hcan
  have hlen := congrArg List.length hcan
  simp only [List.length_append, List.length_singleton] at hlen
  omega

/-- Universal non-canonical wire-framing rejection: any `sig` failing `encodeSig (decodeSig sig) =
sig`, and in particular every trailing-`false` padded signature `encodeSig (t, s) ++ [false]`, is
rejected by `verifyWord` for all `(pk, idVal, c)`. -/
example (pk : RSAPublicKey) (idVal c t s : ℕ) (sig : List Bool)
    (hnc : encodeSig (decodeSig sig) ≠ sig) :
    verifyWord pk idVal c sig = false ∧
      verifyWord pk idVal c (encodeSig (t, s) ++ [false]) = false := by
  have h1 : verifyWord pk idVal c sig = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨_, _, _, hcan, _⟩ := (verifyWord_eq_true_iff_verify pk idVal c sig).mp h
    exact hnc hcan
  exact ⟨h1, verifyWord_encodeSig_append_false pk idVal c t s⟩

/-- Universal end-to-end positive completeness (across every canonical unit identity, including
`idVal = 1`), full-support `sampleNonceWord` alignment, trailing-`false` malleability rejection,
and wire-level uniqueness (`verifyWord_eq_of_commit_eq`) across every valid `RSADesc` with
`1 < desc.e`. -/
example (desc : RSADesc) (he : 1 < desc.e) {idVal n r : ℕ}
    (hid_lt : idVal < desc.modulus) (hid : Nat.Coprime idVal desc.modulus)
    (hr : r ∈ (ProbComp.eval (sampleNonceWord n desc.modulus)).support) {c : ℕ} (hc : 0 < c)
    (sig' : List Bool) (hver' : verifyWord desc.publicKey idVal c sig' = true)
    (ht' : (decodeSig sig').1 = commitWord desc.modulus desc.e r) :
    let sig := signCoreWord desc.modulus desc.e (extractKeyWord desc idVal) r c
    1 < r ∧ r < desc.modulus ∧ Nat.Coprime r desc.modulus ∧
      verifyWord desc.publicKey idVal c sig = true ∧
      verifyWord desc.publicKey idVal c (sig ++ [false]) = false ∧
      sig' = sig := by
  intro sig
  obtain ⟨hr_gt, hr_lt, hr_cop⟩ := mem_support_sampleNonceWord (two_lt_modulus desc) hr
  have hhon : verifyWord desc.publicKey idVal c sig = true :=
    verifyWord_signCoreWord_of_mem_support_sampleNonceWord desc he hid_lt hid hr hc
  have hpad : verifyWord desc.publicKey idVal c (sig ++ [false]) = false :=
    verifyWord_encodeSig_append_false desc.publicKey idVal c _ _
  have ht_eq : (decodeSig sig').1 = (decodeSig sig).1 := by
    simpa only [sig, signCoreWord, decodeSig_encodeSig] using ht'
  exact ⟨hr_gt, hr_lt, hr_cop, hhon, hpad, verifyWord_eq_of_commit_eq desc hver' hhon ht_eq⟩

/-- Universal honest signing oracle completeness: for every `desc : RSADesc` with `1 < desc.e`,
every `(id, msg)` query to `realShamirOracle (.sign, ...)` from the initial oracle state emits a
signature that verifies to `PMF.pure true` against `realH1Query` and `realH2Query` across all unit
identities (including `H₁(id) = 1`). -/
example (desc : RSADesc) (he : 1 < desc.e) (n w : ℕ) (id msg : List Bool)
    {sig : List Bool} {st' : ShamirOracleState desc.modulus}
    (hmem : (sig, st') ∈ (realShamirOracle n w desc (.sign, encProd encBits encBits (id, msg))
      ⟨[], [], [], []⟩).support) :
    ((realH1Query desc.modulus id st'.h1Table).bind fun (u, _) =>
      (realH2Query w (hashPoint id (decodeSig sig).1 msg) st'.h2Table).map fun (chBits, _) =>
        verifyWord desc.publicKey (zmodUnitToNat u) (challengeVal chBits) sig) =
      PMF.pure true := by
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  simp only [realShamirOracle, (Decoder.bits.pair Decoder.bits).decode_enc (id, msg), realH1Query,
    realH2Query, memoize, List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  rcases hmem with ⟨u, _, r, hr, chBits, _, rfl, rfl⟩
  have hver := verifyWord_signCoreWord_of_mem_support_sampleNonceWord desc he
    (zmodUnitToNat_lt u) (coprime_zmodUnitToNat u) hr (challengeVal_pos chBits)
  have ht :
      (decodeSig (signCoreWord desc.modulus desc.e (extractKeyWord desc (zmodUnitToNat u)) r
        (challengeVal chBits))).1 = commitWord desc.modulus desc.e r := by
    simp only [signCoreWord, decodeSig_encodeSig]
  simp only [realH1Query, realH2Query, memoize, List.lookup_cons_self, ht, PMF.monad_pure_eq_pure,
    PMF.pure_bind, PMF.pure_map, hver]

/-- Universal negative regression witnesses for degenerate exponents (`pk.e ≤ 1`), zero challenges
(`c = 0`), trivial commitments (`t ≤ 1`, including `(1, 1)` on `idVal = 1`), and non-identity nonce
sampling (`1 ∉ support(sampleNonceWord n N)` for `2 < N`). -/
example (pk : RSAPublicKey) (desc : RSADesc) (n N idVal c s : ℕ) (sig : List Bool)
    (hN2 : 2 < N) :
    1 ∉ (ProbComp.eval (sampleNonceWord n N)).support ∧
      verifyWord ⟨N, 1⟩ idVal c (encodeSig (1, idVal)) = false ∧
      verifyWord ⟨N, 0⟩ idVal c sig = false ∧
      verifyWord pk idVal 0 sig = false ∧
      verifyWord desc.publicKey 1 c (encodeSig (1, 1)) = false ∧
      verifyWord pk idVal c (encodeSig (1, s)) = false ∧
      verifyWord pk idVal c (encodeSig (0, s)) = false := by
  refine ⟨fun h1 => (mem_support_sampleNonceWord hN2 h1).1.ne' rfl,
    verifyWord_of_e_le_one le_rfl _ _ _, verifyWord_of_e_le_one (Nat.zero_le 1) _ _ _,
    by simp only [verifyWord, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and],
    by simp only [verifyWord, decodeSig_encodeSig, Nat.lt_irrefl, decide_false, Bool.and_false,
      Bool.false_and],
    by simp only [verifyWord, decodeSig_encodeSig, Nat.lt_irrefl, decide_false, Bool.and_false,
      Bool.false_and],
    by simp only [verifyWord, decodeSig_encodeSig, show ¬ (1 < 0) by decide, decide_false,
      Bool.and_false, Bool.false_and]⟩

/-- Universal rejection of out-of-range and shifted identities (`idVal ≥ pk.N`, including
`idVal + k * pk.N` for `k > 0`), non-unit identities, and degenerate moduli (`pk.N ≤ 1`, including
`pk = ⟨1, e⟩` on `[]` and `encodeSig (0, 0)`). -/
example (pk : RSAPublicKey) (e idVal k c : ℕ) (hk : 0 < k) (sig : List Bool) :
    (pk.N ≤ idVal → verifyWord pk idVal c sig = false) ∧
      verifyWord pk (idVal + k * pk.N) c sig = false ∧
      (¬ Nat.Coprime idVal pk.N → verifyWord pk idVal c sig = false) ∧
      (pk.N ≤ 1 → verifyWord pk idVal c sig = false) ∧
      verifyWord ⟨1, e⟩ idVal c [] = false ∧
      verifyWord ⟨1, e⟩ idVal c (encodeSig (0, 0)) = false := by
  have hge : ∀ x, pk.N ≤ x → verifyWord pk x c sig = false := fun x hx => by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨_, _, _, _, hlt, _⟩ := (verifyWord_eq_true_iff_verify pk x c sig).mp h
    omega
  have hshift : verifyWord pk (idVal + k * pk.N) c sig = false := by
    by_cases hN : pk.N = 0
    · rw [Bool.eq_false_iff]
      intro h
      have h1 := ((verifyWord_eq_true_iff_verify pk _ c sig).mp h).1
      omega
    · exact hge (idVal + k * pk.N) (by nlinarith)
  have hcop : ¬ Nat.Coprime idVal pk.N → verifyWord pk idVal c sig = false := fun hnc => by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, hid, _, _, _⟩ :=
      (verifyWord_eq_true_iff_verify pk idVal c sig).mp h
    exact hnc hid
  have hdeg : ∀ (pk' : RSAPublicKey) (s' : List Bool), pk'.N ≤ 1 →
      verifyWord pk' idVal c s' = false := fun pk' s' hN1 => by
    rw [Bool.eq_false_iff]
    intro h
    have h1 := ((verifyWord_eq_true_iff_verify pk' idVal c s').mp h).1
    omega
  exact ⟨hge idVal, hshift, hcop, hdeg pk sig,
    hdeg ⟨1, e⟩ [] le_rfl, hdeg ⟨1, e⟩ (encodeSig (0, 0)) le_rfl⟩

private def haltingPTM : _root_.Turing.MultiTapePTM 1 Bool Unit ShamirOracleOp where
  initial := ()
  tr := fun _ _ _ _ => pure (_root_.Turing.MultiTapeMachine.Action.step
    { inputTape := SignType.zero
      workTapes := fun _ => (none, SignType.zero)
      output := none
      state := none }
    (fun _ => none) (fun _ => SignType.zero))

/-- Concrete `eval_shamirForkPass` check on a halting machine and pre-sampled `desc35` banks. -/
example :
    let answers : Fin 1 → BitString 2 := fun _ => fun _ => false
    let banks : ShamirForkBanks :=
      { y := 1, targetIdx := 0, uSlots := [2], signNonces := [3],
        signChals := [[false, false]], answers := (List.ofFn answers).map List.ofFn }
    ProbComp.eval (shamirForkPass haltingPTM 0 0 0 0 ⟨0, desc35.publicKey, [], banks⟩) =
      PMF.pure ((OracleComp.runWithAnswersOutput
        (OracleComp.forkingAlgorithm (fun _ => false) 1
          (fun t => shamirTypedProgram haltingPTM 0 0 0 0 0 desc35.publicKey banks t)
          [] answers).2).2) := by
  intro answers banks
  exact eval_shamirForkPass haltingPTM 0 0 0 0 0 desc35.publicKey banks [] answers rfl _

/-! ### Randomized Bertrand-prime RSA generator -/

private def bertrandTripleFinset (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Ioc (2 ^ n) (2 * 2 ^ n)).filter Nat.Prime) ×ˢ
    ((Finset.Ioc (2 * 2 ^ n) (4 * 2 ^ n)).filter Nat.Prime) ×ˢ
    ((Finset.Ioc (4 * 2 ^ n) (8 * 2 ^ n)).filter Nat.Prime)

private theorem bertrandTripleFinset_nonempty (n : ℕ) : (bertrandTripleFinset n).Nonempty := by
  have h1 : 2 ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) h1
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ n) (by positivity)
  obtain ⟨e, he, he1, he2⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * 2 ^ n) (by positivity)
  refine ⟨(p, q, e), ?_⟩
  simp only [bertrandTripleFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨⟨hp1, hp2⟩, hp⟩, ⟨⟨hq1, by omega⟩, hq⟩, ⟨⟨he1, by omega⟩, he⟩⟩

private def mkBertrandRSADesc (n : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ bertrandTripleFinset n) :
    RSADesc :=
  have hmem :
      ((2 ^ n < t.1 ∧ t.1 ≤ 2 * 2 ^ n) ∧ t.1.Prime) ∧
      ((2 * 2 ^ n < t.2.1 ∧ t.2.1 ≤ 4 * 2 ^ n) ∧ t.2.1.Prime) ∧
      ((4 * 2 ^ n < t.2.2 ∧ t.2.2 ≤ 8 * 2 ^ n) ∧ t.2.2.Prime) := by
    simpa only [bertrandTripleFinset, Finset.mem_product, Finset.mem_filter,
      Finset.mem_Ioc] using ht
  have hp : t.1.Prime := hmem.1.2
  have hq : t.2.1.Prime := hmem.2.1.2
  have heP : t.2.2.Prime := hmem.2.2.2
  have hp_lt_q : t.1 ≠ t.2.1 := by omega
  have hp_cop : t.2.2.Coprime (t.1 - 1) := heP.coprime_iff_not_dvd.mpr <|
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega)
  have hq_cop : t.2.2.Coprime (t.2.1 - 1) := heP.coprime_iff_not_dvd.mpr <|
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hq.one_lt) (by omega)
  have he_cop : t.2.2.Coprime ((t.1 - 1) * (t.2.1 - 1)) := hp_cop.mul_right hq_cop
  have htot0 : 0 < (t.1 - 1) * (t.2.1 - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
  { p := t.1
    q := t.2.1
    e := t.2.2
    d := BinaryGcd.modInv t.2.2 ((t.1 - 1) * (t.2.1 - 1))
    hp := hp
    hq := hq
    hpq := hp_lt_q
    he := he_cop
    hed := BinaryGcd.mul_modInv_modEq_one htot0 he_cop }

private noncomputable def uniformBertrandRSAGen : RSAGen := fun n =>
  (PMF.uniformOfFinset (bertrandTripleFinset n).attach
    (Finset.attach_nonempty_iff.mpr (bertrandTripleFinset_nonempty n))).map
    fun t => mkBertrandRSADesc n t.val t.property

private theorem uniformBertrandRSAGen_size (n : ℕ) :
    ∀ desc ∈ (uniformBertrandRSAGen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size := by
  intro desc hdesc
  rw [uniformBertrandRSAGen, PMF.support_map] at hdesc
  rcases hdesc with ⟨⟨⟨p, q, e⟩, ht⟩, -, rfl⟩
  simp only [bertrandTripleFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc] at ht
  change n ≤ p.size ∧ n ≤ q.size
  exact ⟨Nat.le_of_lt (Nat.lt_size.mpr ht.1.1.1.le),
    Nat.le_of_lt (Nat.lt_size.mpr (by omega))⟩

private theorem uniformBertrandRSAGen_minFac (n : ℕ) :
    ∀ desc ∈ (uniformBertrandRSAGen n).support, 2 ^ n < desc.e.minFac := by
  intro desc hdesc
  rw [uniformBertrandRSAGen, PMF.support_map] at hdesc
  rcases hdesc with ⟨⟨⟨p, q, e⟩, ht⟩, -, rfl⟩
  simp only [bertrandTripleFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc] at ht
  change 2 ^ n < e.minFac
  rw [ht.2.2.2.minFac_eq]
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem uniformBertrandRSAGen_pubKey_len (n : ℕ) :
    ∀ desc ∈ (uniformBertrandRSAGen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ 5 * n + 13 := by
  intro desc hdesc
  rw [uniformBertrandRSAGen, PMF.support_map] at hdesc
  rcases hdesc with ⟨⟨⟨p, q, e⟩, ht⟩, -, rfl⟩
  simp only [bertrandTripleFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc] at ht
  have hN_lt : p * q < 2 ^ (2 * n + 4) := by
    have hmul : p * q ≤ (2 * 2 ^ n) * (4 * 2 ^ n) := Nat.mul_le_mul ht.1.1.2 ht.2.1.1.2
    have hpow : (2 : ℕ) ^ (2 * n + 4) = 16 * (2 ^ n * 2 ^ n) := by
      rw [pow_add, two_mul, pow_add]
      ring
    have hpos : 0 < 2 ^ n * 2 ^ n := Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n)
    linarith
  have he_lt : e < 2 ^ (n + 4) := by
    have hpow : (2 : ℕ) ^ (n + 4) = 16 * 2 ^ n := by
      rw [pow_add]
      ring
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have hN_size : (p * q).size ≤ 2 * n + 4 := Nat.size_le.mpr hN_lt
  have he_size : e.size ≤ n + 4 := Nat.size_le.mpr he_lt
  change ((encProd Encoding.encNat Encoding.encNat) (p * q, e)).length ≤ _
  rw [length_encProd, Encoding.encNat_apply, Encoding.encNat_apply]
  dsimp only
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  omega

/-- Positive non-degeneracy witness: `uniformBertrandRSAGen 2` has strictly more than one distinct
RSA key description in its support (e.g. `(5, 11, 17)` and `(7, 11, 17)`). -/
private example :
    1 < (uniformBertrandRSAGen 2).support.ncard ∧
      ∃ d₁ ∈ (uniformBertrandRSAGen 2).support,
        ∃ d₂ ∈ (uniformBertrandRSAGen 2).support, d₁ ≠ d₂ := by
  have ht1 : (5, 11, 17) ∈ bertrandTripleFinset 2 := by
    simp only [bertrandTripleFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by decide, by norm_num⟩, ⟨by decide, by norm_num⟩, ⟨by decide, by norm_num⟩⟩
  have ht2 : (7, 11, 17) ∈ bertrandTripleFinset 2 := by
    simp only [bertrandTripleFinset, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by decide, by norm_num⟩, ⟨by decide, by norm_num⟩, ⟨by decide, by norm_num⟩⟩
  have hd1 : mkBertrandRSADesc 2 (5, 11, 17) ht1 ∈ (uniformBertrandRSAGen 2).support := by
    rw [uniformBertrandRSAGen, PMF.support_map]
    exact ⟨⟨(5, 11, 17), ht1⟩, by simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply], rfl⟩
  have hd2 : mkBertrandRSADesc 2 (7, 11, 17) ht2 ∈ (uniformBertrandRSAGen 2).support := by
    rw [uniformBertrandRSAGen, PMF.support_map]
    exact ⟨⟨(7, 11, 17), ht2⟩, by simp [PMF.mem_support_iff, PMF.uniformOfFinset_apply], rfl⟩
  have hne : mkBertrandRSADesc 2 (5, 11, 17) ht1 ≠ mkBertrandRSADesc 2 (7, 11, 17) ht2 := by
    intro h
    have hp := congrArg RSADesc.p h
    norm_num [mkBertrandRSADesc] at hp
  have hfin : (uniformBertrandRSAGen 2).support.Finite := by
    rw [uniformBertrandRSAGen, PMF.support_map]
    exact (Set.toFinite _).image _
  exact ⟨(Set.one_lt_ncard hfin).mpr ⟨_, hd1, _, hd2, hne⟩, _, hd1, _, hd2, hne⟩

/-- Negative falsification witness: any deterministic point-mass RSA generator whose private
exponent `fun n => (f n).d` is polynomial-time computable refutes `RSAOneWay`. -/
private theorem not_rsaOneWay_pure_of_computable (f : ℕ → RSADesc)
    (hd : ComputableInPolyTime (fun n => (f n).d) encUnary encNat) :
    ¬ RSAOneWay (fun n => PMF.pure (f n)) := by
  intro hrsa
  let inv : RSAInverter := fun n pk y =>
    pure ⟨rsaInvert pk.N (f n).d y, Nat.mod_lt _ y.pos⟩
  have hinv : inv.IsPPT := by
    have hsec : ComputableInPolyTime RSAInput.secParam encRSAInput encUnary := by realize_ppt
    have hN : ComputableInPolyTime (fun x : RSAInput => x.publicKey.N) encRSAInput encNat := by
      realize_ppt
    have hy : ComputableInPolyTime (fun x : RSAInput => (x.challenge : ℕ)) encRSAInput encNat := by
      realize_ppt
    have hcomp := computableInPolyTime_rsaInvert hN (hd.comp hsec) hy (fun x => x.challenge.pos)
    simpa only [RSAInverter.IsPPT, inv, map_pure, Function.comp_def] using hcomp.isPPTOn
  have hneg := hrsa inv hinv
  have hgame (n : ℕ) : rsaInversionGame (fun m => PMF.pure (f m)) inv n = PMF.pure true := by
    rw [rsaInversionGame_eq]
    simp only [inv, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      ProbComp.eval_pure]
    have hwin (x : Fin (f n).modulus) :
        (⟨rsaInvert (f n).modulus (f n).d ((f n).publicKey.eval x),
          Nat.mod_lt _ ((f n).publicKey.eval x).pos⟩ : Fin (f n).modulus) = x :=
      Fin.ext (rsaInvert_rsaEval (f n) x.isLt)
    simp only [hwin, decide_true, PMF.bind_const]
  have hone : (fun n => Game.succProbability (rsaInversionGame (fun m => PMF.pure (f m)) inv n)) =
      fun _ => 1 := funext fun n => by simp [hgame n, Game.succProbability]
  rw [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

private example : ¬ RSAOneWay (fun _ => PMF.pure desc35) :=
  not_rsaOneWay_pure_of_computable (fun _ => desc35) (by realize_ppt)

private example (desc : RSADesc) : ¬ RSAOneWay (fun _ => PMF.pure desc) :=
  not_rsaOneWay_pure_of_computable (fun _ => desc) (ComputableInPolyTime.const desc.d)

/-- Conditional client application of `RSAUnitOneWay.shamirIBSEufIdCma` on the randomized
Bertrand-prime generator `uniformBertrandRSAGen`. -/
example (h : RSAUnitOneWay uniformBertrandRSAGen) :
    EUFIDCMA uniformBertrandRSAGen id :=
  h.shamirIBSEufIdCma (challengeWidth := id) (by fun_prop)
    (by simpa using negligible_const_div_two_pow 1)
    ⟨fun n => 5 * n + 13, by fun_prop, Filter.Eventually.of_forall uniformBertrandRSAGen_pubKey_len⟩
    (Filter.Eventually.of_forall uniformBertrandRSAGen_size)
    (Filter.Eventually.of_forall uniformBertrandRSAGen_minFac)

/-- Conditional client application of `RSAOneWay.shamirIBSEufIdCma` on the randomized
Bertrand-prime generator `uniformBertrandRSAGen`. -/
example (h : RSAOneWay uniformBertrandRSAGen) :
    EUFIDCMA uniformBertrandRSAGen id :=
  h.shamirIBSEufIdCma (challengeWidth := id) (by fun_prop)
    (by simpa using negligible_const_div_two_pow 1)
    ⟨fun n => 5 * n + 13, by fun_prop, Filter.Eventually.of_forall uniformBertrandRSAGen_pubKey_len⟩
    (Filter.Eventually.of_forall uniformBertrandRSAGen_size)
    (Filter.Eventually.of_forall uniformBertrandRSAGen_minFac)

/-! ### Unconditional non-vacuity refutation on fixed `ZMod 35` -/

/-- Unconditional non-vacuity check: `ShamirIBS.EUFIDCMA` fails on the small fixed `ZMod 35`
instance via `0`-query `zeroQueryNegOneForger` (`not_eufIdCma_of_bounded_totient`). -/
theorem not_eufIdCma_rsa35 : ¬ EUFIDCMA (fun _ => PMF.pure desc35) (fun _ => 2) :=
  not_eufIdCma_of_bounded_totient (fun _ => 2) 24
    (Filter.Eventually.of_forall fun _ desc hdesc => by
      simp only [PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact ⟨by decide, by decide⟩).frequently

private theorem shamirConcreteError_lt_one_sample :
    shamirConcreteError 1 7 15 ((2 ^ 11 : ℝ≥0)⁻¹) < 1 := by
  refine shamirConcreteError_lt_one (by decide) (by decide) ?_
  norm_num

private theorem not_eufIdCma_bertrand_const_challenge :
    ¬ EUFIDCMA uniformBertrandRSAGen (fun _ => 2) :=
  not_eufIdCma_of_not_negligible_challenge (fun _ => 2)
    (Filter.Eventually.of_forall fun n desc hdesc => by
      have hmin := uniformBertrandRSAGen_minFac n desc hdesc
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      exact lt_of_lt_of_le (by omega) (Nat.minFac_le desc.e_pos))
    (by simpa using not_negligible_const (show (1 / 2 ^ 2 : ℝ≥0) ≠ 0 by norm_num))

private def desc35e1 : RSADesc where
  p := 5
  q := 7
  e := 1
  d := 1
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Unconditional game-level rejection on the `e = 1` key `desc35e1`. -/
private example
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (n : ℕ) :
    shamirIBSEufIdCmaGame (fun _ => PMF.pure desc35e1) (fun _ => 2) program n = PMF.pure false :=
  shamirIBSEufIdCmaGame_eq_pure_false_of_e_le_one (fun _ => PMF.pure desc35e1) (fun _ => 2)
    program fun desc hdesc => by
      simp only [PMF.mem_support_pure_iff] at hdesc
      subst hdesc
      exact le_rfl

/-- Positive regression check on `verifyWord_simSignCoreWord` (across all unit secrets `u`,
including `u = 1`) and `nontrivialUnit_zmodUnitToNat`. -/
private example (desc : RSADesc) (he : 2 ≤ desc.e) {c : ℕ} (hc : Nat.Coprime c desc.e)
    (u : (ZMod desc.modulus)ˣ) {u' r : (ZMod desc.modulus)ˣ} (hu' : u' ≠ 1)
    (hr : r * u ^ (-(BinaryGcd.modInv c desc.e : ℤ)) ≠ 1) :
    nontrivialUnit desc.modulus (zmodUnitToNat u') = zmodUnitToNat u' ∧
      verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e)) c
        (simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e))
          (zmodUnitToNat r) c) = true :=
  ⟨nontrivialUnit_zmodUnitToNat hu', verifyWord_simSignCoreWord desc he hc u hr⟩

private example {εRSA : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame uniformBertrandRSAGen) WithinRSAInversionControl εRSA)
    (hneg : ∀ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile → Negligible fun n => εRSA n b) :
    EUFIDCMA uniformBertrandRSAGen id :=
  shamirIBSEufIdCma_of_rsaControlWithin hrsa hneg (by fun_prop)
    (by simpa using negligible_const_div_two_pow 1)
    ⟨fun n => 5 * n + 13, by fun_prop, Filter.Eventually.of_forall uniformBertrandRSAGen_pubKey_len⟩
    (Filter.Eventually.of_forall uniformBertrandRSAGen_size)
    (Filter.Eventually.of_forall uniformBertrandRSAGen_minFac)

/-! ### Hoisted `ControlProfile` reuse across `(gen, εRSA)` and concrete `< 1` instantiation -/

private def emptyForgeryPTM : _root_.Turing.MultiTapePTM 1 Bool Bool ShamirOracleOp where
  initial := false
  tr := fun st _ _ _ _ => _root_.Turing.MultiTapeMachine.Action.step
    { inputTape := SignType.zero
      workTapes := fun _ => (none, SignType.zero)
      output := some false
      state := if st then none else some true }
    (fun _ => none) (fun _ => SignType.zero)

private def emptyForger :
    ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool) :=
  fun _ _ => pure ([], [], [])

private theorem emptyForgeryPTM_runCoins_two {Query : Type} {spec : OracleSpec Query}
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (b0 b1 : Bool) (inp : List Bool) :
    emptyForgeryPTM.runCoins query [b0, b1] inp = pure [false, false] :=
  rfl

private theorem emptyForger_hcoins (n : ℕ) (pk : List Bool) (Store : Type)
    (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) (s : Store) :
    ProbOracleComp.runWith oracle (⇑encShamirForgery <$> emptyForger n pk) s =
      (BitString.uniformList (savedCoinBudget 2 0 18 1 n)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (emptyForgeryPTM.runCoins (fun op word => ProbOracleComp.query (op, word))
            (List.take (2 * ((encProd encUnary encBits (n, pk)).length + 1) ^ 0) coins)
            (encProd encUnary encBits (n, pk))) s := by
  have hbud : savedCoinBudget 2 0 18 1 n = 2 := by simp only [savedCoinBudget, pow_zero, mul_one]
  have hfg : Prod.map (⇑encShamirForgery) id ((([] : List Bool), [], []), s) =
      ([false, false], s) := rfl
  rw [hbud, emptyForger, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map,
    hfg, ← PMF.bind_const (BitString.uniformList 2) (PMF.pure ([false, false], s))]
  refine PMF.ext fun z => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun coins => ?_
  by_cases hc : coins ∈ (BitString.uniformList 2).support
  · have hlen : coins.length = 2 := BitString.length_of_mem_support_uniformList hc
    rcases coins with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [pow_zero, mul_one, List.take_succ_cons, List.take_zero,
        emptyForgeryPTM_runCoins_two, ProbOracleComp.runWith_pure]
    · simp only [List.length_cons] at hlen; omega
  · rw [PMF.mem_support_iff, not_not] at hc
    rw [hc, zero_mul, zero_mul]

private theorem uniformBertrandRSAGen_shamirHyps {n m : ℕ} (hnm : n ≤ m)
    (hcap : 5 * m + 13 ≤ 18 * (n + 1)) :
    (∀ desc ∈ (uniformBertrandRSAGen m).support,
      (encRSAPublicKey desc.publicKey).length ≤ 18 * (n + 1) ^ 1) ∧
    (∀ desc ∈ (uniformBertrandRSAGen m).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) ∧
    (∀ desc ∈ (uniformBertrandRSAGen m).support, 2 ^ n < desc.e.minFac) := by
  refine ⟨fun desc hd => ?_, fun desc hd => ?_, fun desc hd => ?_⟩
  · simpa only [pow_one] using (uniformBertrandRSAGen_pubKey_len m desc hd).trans hcap
  · have hs := uniformBertrandRSAGen_size m desc hd
    exact ⟨hnm.trans hs.1, hnm.trans hs.2⟩
  · exact (Nat.pow_le_pow_right (by decide) hnm).trans_lt
      (uniformBertrandRSAGen_minFac m desc hd)

private theorem shamirConcreteError_two_lt_one {n : ℕ} (hn : 18 ≤ n) {ε : ℝ≥0}
    (hε : ε ≤ (2 ^ 12 : ℝ≥0)⁻¹) :
    shamirConcreteError 2 n n ε < 1 := by
  have hpow : 2 ^ 18 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  refine (shamirConcreteError_mono hε).trans_lt ?_
  exact shamirConcreteError_lt_one
    ((by decide : 640 * (2 + 2) ^ 2 * (2 + 1) ^ 2 ≤ 2 ^ 18).trans hpow)
    ((by decide : 8 * (2 + 2) * (2 + 1) ≤ 2 ^ 18).trans hpow) (by norm_num)

private theorem eventually_le_inv_two_pow_twelve {ε : ℕ → ℝ≥0} (hneg : Negligible ε) :
    ∀ᶠ n in Filter.atTop, ε n ≤ (2 ^ 12 : ℝ≥0)⁻¹ := by
  have hev := hneg.eventually_le_inv_polynomial (p := fun _ => 2 ^ 12) (by fun_prop)
    (fun _ => by positivity)
  filter_upwards [hev] with n hn
  rw [← NNReal.coe_le_coe]
  simpa only [one_div, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_pow,
    Nat.cast_ofNat] using hn

/-- Positive client check reusing one hoisted `ControlProfile` `b` from
`exists_withinRSAInversionControl_shamirIBSEufIdCma_le` across two distinct `(gen, εRSA)` pairs
(`uniformBertrandRSAGen` and `fun m => uniformBertrandRSAGen (m + 1)`), assuming negligibility of
`ε₁` along polynomially bounded profiles to derive eventual (and `∃ n ≥ 18`) `< 1` bounds without
freezing an uncalibrated small `n`. -/
private example :
    ∃ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile ∧
      (∀ n : ℕ, WithinRSAInversionControl n b
        (shamirToRSAInverter emptyForgeryPTM 2 0 18 1 id)) ∧
      ∀ {ε₁ ε₂ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaUnitInversionGame uniformBertrandRSAGen) WithinRSAInversionControl ε₁ →
        Game.SuccWithin (rsaUnitInversionGame (fun m => uniformBertrandRSAGen (m + 1)))
          WithinRSAInversionControl ε₂ →
        (∀ B : Probability.ControlTime.ControlProfile,
          PolynomiallyBounded B.profile → Negligible fun n => ε₁ n B) →
        (∀ᶠ n in Filter.atTop,
          Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) < 1) ∧
        (∃ n ≥ 18,
          Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) < 1) ∧
        ∀ n : ℕ,
          Game.succProbability
            (shamirIBSEufIdCmaGame (fun m => uniformBertrandRSAGen (m + 1)) id emptyForger n) ≤
            shamirConcreteError 2 n n (ε₂ n b) := by
  obtain ⟨b, hbPoly, hbw, htrans⟩ :=
    exists_withinRSAInversionControl_shamirIBSEufIdCma_le emptyForgeryPTM 2 0 18 1
      (challengeWidth := id) (by fun_prop)
  refine ⟨b, hbPoly, hbw, fun {ε₁ ε₂} hrsa₁ hrsa₂ hneg₁ => ?_⟩
  have hev : ∀ᶠ n in Filter.atTop,
      Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop 18,
      eventually_le_inv_two_pow_twelve (hneg₁ b hbPoly)] with n hn hε
    obtain ⟨hk1, hs1, hw1⟩ := uniformBertrandRSAGen_shamirHyps (n := n) (m := n) le_rfl (by omega)
    have h1 := htrans uniformBertrandRSAGen hrsa₁ emptyForger n hk1
      (fun pk _ => emptyForger_hcoins n pk) hs1 hw1
    simp only [savedCoinBudget, pow_zero, mul_one, id_eq] at h1
    exact h1.trans_lt (shamirConcreteError_two_lt_one hn hε)
  refine ⟨hev, ((Filter.eventually_ge_atTop 18).and hev).exists, fun n => ?_⟩
  obtain ⟨hk2, hs2, hw2⟩ := uniformBertrandRSAGen_shamirHyps (n := n) (m := n + 1)
    (Nat.le_succ n) (by omega)
  have h2 := htrans (fun m => uniformBertrandRSAGen (m + 1)) hrsa₂ emptyForger n hk2
    (fun pk _ => emptyForger_hcoins n pk) hs2 hw2
  simpa only [savedCoinBudget, pow_zero, mul_one, id_eq] using h2

/-- Positive client check reusing one hoisted `ControlProfile` `b` from
`exists_withinRSAInversionControl_shamirIBSEufIdCma_le_rsaInversion` across two distinct
`(gen, εRSA)` pairs for standard `rsaInversionGame`, assuming negligibility of `ε₁` along
polynomially bounded profiles to derive eventual (and `∃ n ≥ 18`) `< 1` bounds. -/
private example :
    ∃ b : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded b.profile ∧
      (∀ n : ℕ, WithinRSAInversionControl n b
        (unitRSAToRSA (shamirToRSAInverter emptyForgeryPTM 2 0 18 1 id))) ∧
      ∀ {ε₁ ε₂ : ℕ → Probability.ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame uniformBertrandRSAGen) WithinRSAInversionControl ε₁ →
        Game.SuccWithin (rsaInversionGame (fun m => uniformBertrandRSAGen (m + 1)))
          WithinRSAInversionControl ε₂ →
        (∀ B : Probability.ControlTime.ControlProfile,
          PolynomiallyBounded B.profile → Negligible fun n => ε₁ n B) →
        (∀ᶠ n in Filter.atTop,
          Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) < 1) ∧
        (∃ n ≥ 18,
          Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) < 1) ∧
        ∀ n : ℕ,
          Game.succProbability
            (shamirIBSEufIdCmaGame (fun m => uniformBertrandRSAGen (m + 1)) id emptyForger n) ≤
            shamirConcreteError 2 n n (ε₂ n b) := by
  obtain ⟨b, hbPoly, hbw, htrans⟩ :=
    exists_withinRSAInversionControl_shamirIBSEufIdCma_le_rsaInversion emptyForgeryPTM 2 0 18 1
      (challengeWidth := id) (by fun_prop)
  refine ⟨b, hbPoly, hbw, fun {ε₁ ε₂} hrsa₁ hrsa₂ hneg₁ => ?_⟩
  have hev : ∀ᶠ n in Filter.atTop,
      Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop 18,
      eventually_le_inv_two_pow_twelve (hneg₁ b hbPoly)] with n hn hε
    obtain ⟨hk1, hs1, hw1⟩ := uniformBertrandRSAGen_shamirHyps (n := n) (m := n) le_rfl (by omega)
    have h1 := htrans uniformBertrandRSAGen hrsa₁ emptyForger n hk1
      (fun pk _ => emptyForger_hcoins n pk) hs1 hw1
    simp only [savedCoinBudget, pow_zero, mul_one, id_eq] at h1
    exact h1.trans_lt (shamirConcreteError_two_lt_one hn hε)
  refine ⟨hev, ((Filter.eventually_ge_atTop 18).and hev).exists, fun n => ?_⟩
  obtain ⟨hk2, hs2, hw2⟩ := uniformBertrandRSAGen_shamirHyps (n := n) (m := n + 1)
    (Nat.le_succ n) (by omega)
  have h2 := htrans (fun m => uniformBertrandRSAGen (m + 1)) hrsa₂ emptyForger n hk2
    (fun pk _ => emptyForger_hcoins n pk) hs2 hw2
  simpa only [savedCoinBudget, pow_zero, mul_one, id_eq] using h2

/-- Fixed cryptographic-size (`n = 1536`, >3072-bit semiprimes) concrete `< 1` witness using
`succProbability_shamirIBSEufIdCma_le_concrete` directly on `uniformBertrandRSAGen`. -/
private example
    (hinv : Game.succProbability
      (rsaUnitInversionGame uniformBertrandRSAGen
        (shamirToRSAInverter emptyForgeryPTM 2 0 18 1 id) 1536) ≤ (2 ^ 12 : ℝ≥0)⁻¹) :
    Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger 1536) ≤
      shamirConcreteError 2 1536 1536 ((2 ^ 12 : ℝ≥0)⁻¹) ∧
    Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger 1536) < 1 := by
  have hgen : ∀ n : ℕ, 18 ≤ n →
      Game.succProbability (rsaUnitInversionGame uniformBertrandRSAGen
        (shamirToRSAInverter emptyForgeryPTM 2 0 18 1 id) n) ≤ (2 ^ 12 : ℝ≥0)⁻¹ →
      Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) ≤
        shamirConcreteError 2 n n ((2 ^ 12 : ℝ≥0)⁻¹) ∧
      Game.succProbability (shamirIBSEufIdCmaGame uniformBertrandRSAGen id emptyForger n) < 1 := by
    intro n hn hinv'
    obtain ⟨hk, hs, hw⟩ := uniformBertrandRSAGen_shamirHyps (n := n) (m := n) le_rfl (by omega)
    have hconc := succProbability_shamirIBSEufIdCma_le_concrete uniformBertrandRSAGen id emptyForger
      emptyForgeryPTM 2 0 18 1 n hk (fun pk _ => emptyForger_hcoins n pk) hs hw
    simp only [savedCoinBudget, pow_zero, mul_one, id_eq] at hconc
    have hle := hconc.trans (shamirConcreteError_mono hinv')
    exact ⟨hle, hle.trans_lt (shamirConcreteError_two_lt_one hn le_rfl)⟩
  exact hgen 1536 (by decide) hinv

end CslibFrontierTests.Crypto.ShamirIBSSecurity
