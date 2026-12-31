/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.ProxySignature.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Warrant-based Schnorr proxy signature ROM security tests

Exercises the public theorems and explicit reductions of
`CslibFrontier.Crypto.Computational.ProxySignature.{Scheme, ForkPass, Security, Concrete}`:

* Concrete `d23` (`q = 11`, `m = 3`) completeness (`eval_proxyVerifyROM_honest`),
  malformed commitment rejection (`proxyVerifyWord`), and two-fork original-signer secret
  extraction (`proxyExtractOriginalSk`).
* Nonzero delegation/signing nonce support, nonzero key generation support, universal rejection of
  identity original keys and zero warrant hashes modulo `q`, and concrete `d23` accept/reject
  discrimination.
* Malicious-proxy warrant EUF-CMA (`ProxyWarrantEUFCMA`) for `schnorrDecodableGroups` via
  `DiscreteLog.warrantEufCma_proxyNativeROMScheme` and an explicit strict oracle-PPT forger
  querying both random oracles.
* Unconditional parameter discharge via Bertrand primes on an additive prime-field instantiation
  `decodablePrimeFields : DecodablePrimeOrderGroupFamily`, refuting `DiscreteLog`.
* Dishonest original-signer proxy-protection counterexample via `not_proxyProtected_unweighted`.
* Concrete `< 1` regime parameters (`proxyConcreteError_lt_one`), existential finite-control steps
  and asymptotic recovery (`WithinDiscreteLogControl`,
  `exists_wordProxyWarrantEufCmaGame_le_of_controlWithin`,
  `warrantEufCma_proxyNativeROMScheme_of_controlWithin`), unweighted-variant cancellation
  query bounds, and `zeroChallengeWarrantForger` necessity witnesses (`ConcreteTests`).
-/

set_option linter.privateModule false

noncomputable section

namespace CslibFrontierTests.Crypto.ProxySignatureSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.ProxySignature ROMSignature DecodablePrimeOrderGroupFamily
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete `d23` (`q = 11`, `m = 3`) native ROM and word-codec checks -/

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : 2 ^ 3 ≤ schnorrDecodableGroups.order d23 := by decide

-- Honest delegation + derived proxy signing + native ROM verification accepts with exact
-- probability `1 - 1 / 2 ^ 3` for every nonzero original secret `xO ≠ 0` when `2 ^ 3 ≤ order d`.
example (d : schnorrDecodableGroups.Desc) (hm : 2 ^ 3 ≤ schnorrDecodableGroups.order d)
    (xO xP : ZMod (schnorrDecodableGroups.order d)) (hxO : xO ≠ 0) :
    let pkO := schnorrDecodableGroups.encode d (xO • schnorrDecodableGroups.generator d)
    let skO := schnorrDecodableGroups.toPrimeOrderGroupFamily.encScalar d xO
    let pkP := schnorrDecodableGroups.encode d (xP • schnorrDecodableGroups.generator d)
    let skP := schnorrDecodableGroups.toPrimeOrderGroupFamily.encScalar d xP
    let reply : Unit × List Bool → StateT (List (List Bool × BitString 3)) PMF (List Bool) :=
      fun q cache => ((oracle (BitString 3) q.2).run cache).map (Prod.map List.ofFn id)
    Game.succProbability ((ProbOracleComp.runWith reply (do
      let delWord ← schnorrDecodableGroups.proxyDelegateROM 5 d 3 skO pkP [true]
      let del := decodeWordDelegation.decode delWord
      let skProxy := schnorrDecodableGroups.proxyDeriveSkWord (d, skP, del)
      let sigWord ← schnorrDecodableGroups.proxySignROM 5 d 3 skProxy del [false, true]
      schnorrDecodableGroups.proxyVerifyROM d 3 pkO pkP [false, true] sigWord) []).map
      Prod.fst) = 1 - (1 / 2 ^ 3 : ℝ≥0) :=
  schnorrDecodableGroups.eval_proxyVerifyROM_honest 5 d 3 hm xO xP hxO [true] [false, true]

-- Non-canonical group word `Nat.bits 32` is rejected cleanly by `proxyVerifyWord`.
example (pkO pkP : List Bool) (hwOut hmOut : List Bool) :
    schnorrDecodableGroups.proxyVerifyWord
      (d23, pkO, pkP, ⟨[true], Nat.bits 32, Nat.bits 9, Nat.bits 5⟩, hwOut, hmOut) =
    false := by
  have hf : schnorrDecodableGroups.isElem (d23, Nat.bits 32) = false := by
    rw [schnorrDecodableGroups_isElem]
    decide
  simp only [DecodablePrimeOrderGroupFamily.proxyVerifyWord, hf, Bool.false_and]

-- Two accepting responses modulo 11 recover `xO = 3` cleanly via `proxyExtractOriginalSk`.
example :
    schnorrDecodableGroups.proxyExtractOriginalSk d23
      (Nat.bits 5) (Nat.bits 0) (Nat.bits 6) (Nat.bits 3) = Nat.bits 3 := by
  decide

/-! ### Explicit malicious-proxy warrant-EUF-CMA client over `schnorrDecodableGroups` -/

private noncomputable def warrantForgerCore (p : List Bool × List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) := do
  let hwOut ← List.take 3 <$> ProbOracleComp.query (true, proxyHwPoint ([true], p.2, p.1))
  let _ ← List.take 3 <$> ProbOracleComp.query (true, proxyHmPoint ([true], p.1, [false], p.2))
  return ([true], encWordProxySig ⟨[true], p.1, p.2, hwOut⟩)

private noncomputable def warrantForger (_n : ℕ) (keysWord : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  let keys := decodeProxyWarrantKeys.decode keysWord
  warrantForgerCore (keys.pkO, keys.pkP)

private theorem warrantForger_ppt : IsOraclePPT (encProd encBits encBits) warrantForger := by
  have hcore : IsOraclePPTOn (encProd encBits encBits) (encProd encBits encBits)
      warrantForgerCore := by
    ppt [warrantForgerCore]
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let keys := decodeProxyWarrantKeys.decode p.2
        (keys.pkO, keys.pkP))
      (encProd encUnary encBits) (encProd encBits encBits) := by
    fun_prop
  exact (hcore.preprocess hprep).isOraclePPT.congr fun _ _ _ _ _ => rfl

example (description : ℕ → schnorrDecodableGroups.Desc)
    (hdescription : PolynomiallyBounded fun n =>
      (schnorrDecodableGroups.encDesc (description n)).length)
    (width : ℕ → ℕ) (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ schnorrDecodableGroups.order (description n))
    (hDL : schnorrDecodableGroups.DiscreteLog fun n => PMF.pure (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    schnorrDecodableGroups.ProxyWarrantEUFCMA description width ∧
    (Negligible fun n => Game.succProbability (wordProxyWarrantEufCmaGame
      (encBitString (width n))
      (schnorrDecodableGroups.proxyWarrantNativeROMScheme n (description n) (width n))
      (warrantForger n))) := by
  have hsec : schnorrDecodableGroups.ProxyWarrantEUFCMA description width :=
    hDL.warrantEufCma_proxyNativeROMScheme hdescription hwidth hwq hchallenge
  exact ⟨hsec, hsec.negligible_succProbability warrantForger warrantForger_ppt⟩

/-! ### Unconditional parameter instantiation via Bertrand primes -/

open CslibFrontierTests.Crypto.PrimeFieldGroups

private def isElemPrimeField (p : PrimeDesc × List Bool) : Bool :=
  (ofBits p.2).bits == p.2 && decide (ofBits p.2 < p.1.val)

private def decodePrimeField (d : PrimeDesc) (w : List Bool) : Option (ZMod d.val) :=
  if isElemPrimeField (d, w) then some (ofBits w : ZMod d.val) else none

private theorem decodePrimeField_encode (d : PrimeDesc) (x : ZMod d.val) :
    decodePrimeField d (primeFields.encode d x) = some x := by
  have : NeZero d.val := ⟨d.property.ne_zero⟩
  have he : isElemPrimeField (d, x.val.bits) = true := by
    simp only [isElemPrimeField, ofBits_bits, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact ZMod.val_lt x
  change (if isElemPrimeField (d, x.val.bits) then
    some (ofBits x.val.bits : ZMod d.val) else none) = some x
  simp only [he, ↓reduceIte, ofBits_bits, ZMod.natCast_zmod_val]

private theorem encode_eq_of_decodePrimeField_eq_some {d : PrimeDesc} {w : List Bool}
    {x : ZMod d.val} (h : decodePrimeField d w = some x) :
    w = primeFields.encode d x := by
  by_cases he : isElemPrimeField (d, w) = true
  · simp only [decodePrimeField, he, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [isElemPrimeField, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    change w = ((ofBits w : ZMod d.val).val).bits
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt he.2, he.1]
  · simp only [decodePrimeField, he, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

private theorem computableInPolyTime_isElemPrimeField :
    ComputableInPolyTime (fun p : PrimeDesc × List Bool => (decodePrimeField p.1 p.2).isSome)
      (encProd primeFields.encDesc encBits) encBool := by
  have hval : ComputableInPolyTime (Subtype.val : PrimeDesc → ℕ) encPrime encNat :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have ha : ComputableInPolyTime (fun p : PrimeDesc × List Bool => ofBits p.2)
      (encProd encPrime encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encPrime encBits)
  have hbeq : ComputableInPolyTime (fun p : PrimeDesc × List Bool => encNat (ofBits p.2) == p.2)
      (encProd encPrime encBits) encBool :=
    ComputableInPolyTime.beq
      (((ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl)).comp ha)
      (ComputableInPolyTime.snd encPrime encBits)
  have hlt : ComputableInPolyTime (fun p : PrimeDesc × List Bool => decide (ofBits p.2 < p.1.val))
      (encProd encPrime encBits) encBool :=
    ComputableInPolyTime.binary_lt.comp
      (ha.prod (hval.comp (ComputableInPolyTime.fst encPrime encBits)))
  exact (hbeq.bool_and' hlt).of_enc_eq fun p => by
    cases h : ((ofBits p.2).bits == p.2 && decide (ofBits p.2 < p.1.val))
    · simp only [encBool_apply, decodePrimeField, isElemPrimeField, encNat_apply, h,
        Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
    · simp only [encBool_apply, decodePrimeField, isElemPrimeField, encNat_apply, h,
        ↓reduceIte, Option.isSome_some]

private def decodablePrimeFields : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := primeFields
  decode := decodePrimeField
  decode_encode := decodePrimeField_encode
  encode_eq_of_decode_eq_some := encode_eq_of_decodePrimeField_eq_some
  computableInPolyTime_isElem := computableInPolyTime_isElemPrimeField

private theorem exists_bertrandPrime (n : ℕ) : ∃ p, p.Prime ∧ 2 ^ n < p ∧ p ≤ 2 * 2 ^ n :=
  Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (pow_ne_zero n two_ne_zero)

private noncomputable def bertrandPrime (n : ℕ) : decodablePrimeFields.Desc :=
  ⟨(exists_bertrandPrime n).choose, (exists_bertrandPrime n).choose_spec.1⟩

private theorem two_pow_le_order_bertrandPrime (n : ℕ) :
    2 ^ n ≤ decodablePrimeFields.order (bertrandPrime n) :=
  (exists_bertrandPrime n).choose_spec.2.1.le

private theorem polynomiallyBounded_bertrandPrime :
    PolynomiallyBounded fun n => (decodablePrimeFields.encDesc (bertrandPrime n)).length := by
  refine PolynomiallyBounded.of_forall_le 2 1 fun n => ?_
  change (exists_bertrandPrime n).choose.bits.length ≤ _
  have hle := (exists_bertrandPrime n).choose_spec.2.2
  have hsize : (exists_bertrandPrime n).choose.size ≤ n + 2 := by
    apply Nat.size_le.mpr
    have hpos := Nat.two_pow_pos n
    rw [pow_succ, pow_succ]
    omega
  rw [Nat.size_eq_bits_len, pow_one]
  omega

/-- The additive family meets the size and order conditions but exposes every exponent. -/
example :
    (PolynomiallyBounded fun n => (decodablePrimeFields.encDesc (bertrandPrime n)).length) ∧
    (∀ n, 2 ^ n ≤ decodablePrimeFields.order (bertrandPrime n)) ∧
    ¬ decodablePrimeFields.DiscreteLog (fun n => PMF.pure (bertrandPrime n)) :=
  ⟨polynomiallyBounded_bertrandPrime, two_pow_le_order_bertrandPrime,
    PrimeFieldGroups.not_discreteLog _⟩

/-- Reduction over an abstract family, independent of the insecure additive fixture. -/
example (G : DecodablePrimeOrderGroupFamily) (desc : ℕ → G.Desc)
    (hsize : PolynomiallyBounded fun n => (G.encDesc (desc n)).length)
    (horder : ∀ n, 2 ^ n ≤ G.order (desc n))
    (hDL : G.DiscreteLog fun n => PMF.pure (desc n)) :
    G.ProxyWarrantEUFCMA desc fun n => n :=
  hDL.warrantEufCma_proxyNativeROMScheme hsize
    (by fun_prop) horder negligible_one_div_two_pow

/-! ### Dishonest original-signer proxy-protection break (unweighted cancellation attack) -/

example :
    ¬ (∀ forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool),
        IsOraclePPT (encProd encBits encBits) forger →
        Negligible fun n => Game.succProbability
          (schnorrDecodableGroups.wordProxyProtectionGame d23 3 n (forger n))) :=
  schnorrDecodableGroups.not_proxyProtected_unweighted
    (ComputableInPolyTime.const d23) (ComputableInPolyTime.const 3) (fun _ => by omega)

/-! ### Concrete security regime, finite-control transfers, and challenge-width necessity -/

section ConcreteTests

open Cslib.Crypto.DecodablePrimeOrderGroupFamily Cslib.Probability.ControlTime

example :
    proxyConcreteError 1 (2 ^ 20) 21 21 0 < 1 ∧
      proxyConcreteError 1 (2 ^ 20) 21 21 (1 / 2 ^ 23) < 1 := by
  refine ⟨proxyConcreteError_lt_one 1 (2 ^ 20) 21 21 0 (by norm_num) (by norm_num) (by norm_num),
    proxyConcreteError_lt_one 1 (2 ^ 20) 21 21 (1 / 2 ^ 23) (by norm_num) (by norm_num) ?_⟩
  push_cast
  norm_num

example {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (n clock keysLen : ℕ)
    (hkeys : ∀ keys ∈ (ProbComp.eval
        (schnorrDecodableGroups.proxyWarrantNativeKeyGen n d23)).support,
      keys.1.length ≤ keysLen)
    (hadv : ∀ keysWord : List Bool, keysWord.length ≤ keysLen →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> warrantForger n keysWord) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle clock (encProd encUnary encBits (n, keysWord))) s) :
    Game.succProbability (wordProxyWarrantEufCmaGame (encBitString 3)
      (schnorrDecodableGroups.proxyWarrantNativeROMScheme n d23 3) (warrantForger n)) ≤
      proxyConcreteError clock (schnorrDecodableGroups.order d23) n 3
        (Game.succProbability (schnorrDecodableGroups.discreteLogGame (fun _ => PMF.pure d23)
          (schnorrDecodableGroups.proxyConcreteForkingAdversary machine (fun _ => 3)
            clock keysLen) n)) :=
  schnorrDecodableGroups.succProbability_wordProxyWarrantEufCmaGame_le_of_runOracle
    (fun _ => d23) (fun _ => 3) machine n clock keysLen (by decide) hkeys (warrantForger n) hadv

-- Positive witness (closed, premise-free on `d23`): a single existential `(c, e, keyC, keyD, B')`
-- from `exists_wordProxyWarrantEufCmaGame_le_of_controlWithin` is hoisted ahead of `εDL` and
-- applies uniformly to every `WithinDiscreteLogControl` bound.
example :
    ∃ (c e keyC keyD : ℕ) (B' : ControlProfile),
      PolynomiallyBounded B'.profile ∧
      ∀ {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (schnorrDecodableGroups.discreteLogGame fun _ => PMF.pure d23)
          (PrimeOrderGroupFamily.WithinDiscreteLogControl
            schnorrDecodableGroups.toPrimeOrderGroupFamily) εDL →
        ∀ n, Game.succProbability (wordProxyWarrantEufCmaGame (encBitString 3)
          (schnorrDecodableGroups.proxyWarrantNativeROMScheme n d23 3)
          (warrantForger n)) ≤
          proxyConcreteError (savedCoinBudget c e keyC keyD n)
            (schnorrDecodableGroups.order d23) n 3 (εDL n B') := by
  obtain ⟨c, e, keyC, keyD, B', hB', hbound⟩ :=
    schnorrDecodableGroups.exists_wordProxyWarrantEufCmaGame_le_of_controlWithin
      (description := fun _ => d23) (PolynomiallyBounded.const _)
      (width := fun _ => 3) (ComputableInPolyTime.const 3) warrantForger_ppt
  exact ⟨c, e, keyC, keyD, B', hB', fun hdlog n => hbound hdlog n (by decide)⟩

-- Positive witness on an abstract polynomial-length schedule: exercises both the hoisted
-- existential control step and asymptotic recovery via
-- `warrantEufCma_proxyNativeROMScheme_of_controlWithin`.
example (description : ℕ → schnorrDecodableGroups.Desc)
    (hdescription : PolynomiallyBounded fun n =>
      (schnorrDecodableGroups.encDesc (description n)).length)
    (width : ℕ → ℕ) (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ schnorrDecodableGroups.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin
      (schnorrDecodableGroups.discreteLogGame fun j => PMF.pure (description j))
      (PrimeOrderGroupFamily.WithinDiscreteLogControl
        schnorrDecodableGroups.toPrimeOrderGroupFamily) εDL)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εDL n B) :
    (∃ (c e keyC keyD : ℕ) (B' : ControlProfile), PolynomiallyBounded B'.profile ∧
      ∀ n, Game.succProbability (wordProxyWarrantEufCmaGame (encBitString (width n))
        (schnorrDecodableGroups.proxyWarrantNativeROMScheme n (description n) (width n))
        (warrantForger n)) ≤
        proxyConcreteError (savedCoinBudget c e keyC keyD n)
          (schnorrDecodableGroups.order (description n)) n (width n) (εDL n B')) ∧
    schnorrDecodableGroups.ProxyWarrantEUFCMA description width := by
  obtain ⟨c, e, keyC, keyD, B', hB', hbound⟩ :=
    schnorrDecodableGroups.exists_wordProxyWarrantEufCmaGame_le_of_controlWithin
      hdescription hwidth warrantForger_ppt
  exact ⟨⟨c, e, keyC, keyD, B', hB', fun n => hbound hdlog n (hwq n)⟩,
    schnorrDecodableGroups.warrantEufCma_proxyNativeROMScheme_of_controlWithin
      hdescription hwidth hwq hchallenge hdlog hneg⟩

-- Negative / boundary witnesses:
-- (1) on `d23` (`order = 11`), `dlogZeroGuesser` refutes any `WithinDiscreteLogControl` bound
--     below `1 / 11`;
-- (2) on `decodablePrimeFields` with `bertrandPrime`, no `WithinDiscreteLogControl` bound `εDL`
--     is negligible across all polynomially bounded `ControlProfile`s.
example :
    ¬ Game.SuccWithin (schnorrDecodableGroups.discreteLogGame fun _ => PMF.pure d23)
        (PrimeOrderGroupFamily.WithinDiscreteLogControl
          schnorrDecodableGroups.toPrimeOrderGroupFamily) (fun _ _ => (1 / 12 : ℝ≥0)) ∧
    ¬ (∃ εDL : ℕ → ControlProfile → ℝ≥0,
        Game.SuccWithin
          (decodablePrimeFields.discreteLogGame fun n => PMF.pure (bertrandPrime n))
          (PrimeOrderGroupFamily.WithinDiscreteLogControl
            decodablePrimeFields.toPrimeOrderGroupFamily) εDL ∧
        ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDL n B) := by
  refine ⟨fun hdlog => ?_, ?_⟩
  · let F := schnorrDecodableGroups.toPrimeOrderGroupFamily
    obtain ⟨B, -, hB⟩ := exists_withinControlProfile_of_isPPTOn F.isPPTOn_dlogZeroGuesser
    have hlo : (11 : ℝ≥0)⁻¹ ≤ Game.succProbability
        (F.discreteLogGame (fun _ => PMF.pure d23) F.dlogZeroGuesser 0) :=
      F.inv_le_succProbability_discreteLogGame_zeroGuesser (fun _ => PMF.pure d23) fun d hd => by
        rw [PMF.mem_support_pure_iff] at hd
        subst hd
        decide
    have hhi := hdlog 0 B _ (hB 0)
    have hcontra : ((11 : ℝ≥0)⁻¹ : ℝ) ≤ (1 / 12 : ℝ) := by
      exact_mod_cast hlo.trans hhi
    norm_num at hcontra
  · rintro ⟨εDL, hdlog, hneg⟩
    exact PrimeFieldGroups.not_discreteLog _
      (decodablePrimeFields.toPrimeOrderGroupFamily.discreteLog_of_controlWithin hdlog hneg)

example (keysWord : List Bool) :
    (schnorrDecodableGroups.zeroChallengeWarrantForger d23 keysWord).IsQueryBounded 0 := by
  unfold DecodablePrimeOrderGroupFamily.zeroChallengeWarrantForger
  exact OracleComp.IsCostBounded.pure _ _

example :
    (1 / 16 : ℝ≥0) ≤ Game.succProbability (wordProxyWarrantEufCmaGame (encBitString 3)
      (schnorrDecodableGroups.proxyWarrantNativeROMScheme 8 d23 3)
      (schnorrDecodableGroups.zeroChallengeWarrantForger d23)) := by
  have h :=
    schnorrDecodableGroups.inv_two_pow_le_succProbability_wordProxyWarrantEufCmaGame_zeroChallenge
      d23 3 8 (by omega)
  norm_num at h ⊢
  exact h

-- At width `m = 0`, every `Hw` output is `[]` (`ofBits [] = 0`), so `proxyVerifyWord` rejects
-- unconditionally and the cancellation forger succeeds with probability `0`.
example :
    Game.succProbability (schnorrDecodableGroups.wordProxyProtectionGame d23 0 8
      (schnorrDecodableGroups.originalSignerCancellationForger d23 0)) = 0 := by
  rw [schnorrDecodableGroups.succProbability_originalSignerCancellation d23 0 8 (by decide)]
  norm_num

example :
    ¬ schnorrDecodableGroups.ProxyWarrantEUFCMA (fun _ => d23) (fun _ => 3) := by
  refine schnorrDecodableGroups.not_proxyWarrantEUFCMA_of_not_negligible
    (ComputableInPolyTime.const d23) (fun _ => by omega) fun hneg => ?_
  have hev := (hneg 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 8))
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  have hlt := hN N le_rfl
  norm_num at hlt

example (keysWord : List Bool) :
    (schnorrDecodableGroups.originalSignerCancellationForger d23 3 keysWord).IsQueryBounded 2 ∧
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) (fun q : Bool × List Bool => q.1 = true))
        (schnorrDecodableGroups.originalSignerCancellationForger d23 3 keysWord) ∧
      ¬ (Game.succProbability (schnorrDecodableGroups.wordProxyProtectionGame d23 3 8
          (schnorrDecodableGroups.originalSignerCancellationForger d23 3)) ≤ (4 / 5 : ℝ≥0)) :=
  let hq := schnorrDecodableGroups.isQueryBounded_originalSignerCancellationForger d23 3 keysWord
  ⟨hq.1, hq.2, by
    rw [schnorrDecodableGroups.succProbability_originalSignerCancellation d23 3 8 (by decide)]
    norm_num⟩

end ConcreteTests

/-! ### Nonzero nonce, nonzero key, and verifier rejection regressions -/

-- Native scheme delegation coins exclude `0 : ZMod (F.order d)` unconditionally.
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ)
    (sk w : List Bool) :
    (0 : ZMod (F.order d)) ∉
      ((F.proxyWarrantNativeROMScheme n d m).signCoins sk w).support := by
  intro h0
  change (0 : ZMod (F.order d)) ∈
    ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map Nat.cast).support at h0
  rw [PMF.mem_support_map_iff] at h0
  obtain ⟨k, hk, hkz⟩ := h0
  exact F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hk hkz

-- `proxyDelegateROM` never outputs the identity delegation commitment `F.encode d 0`.
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ)
    (skO pkP warrant c : List Bool) :
    ∀ delWord ∈ ((ProbOracleComp.runWith (fun _ _ => PMF.pure (c, ()))
      (F.proxyDelegateROM n d m skO pkP warrant) ()).map Prod.fst).support,
      (decodeWordDelegation.decode delWord).commitK ≠ F.encode d 0 := by
  intro delWord hmem hzero
  simp only [proxyDelegateROM, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
    pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨k, hk, rfl⟩ := hmem
  simp only [decodeWordDelegation.decode_enc, proxyDelegateCoins] at hzero
  have hne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hk
  have hcast : (ofBits (k % F.order d).bits : ZMod (F.order d)) = (k : ZMod (F.order d)) := by
    simp [ofBits_bits]
  have hsmul : ((k : ZMod (F.order d)) • F.generator d) = 0 :=
    F.encode_injective d (by simpa [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode, hcast]
      using hzero)
  exact (smul_eq_zero.mp hsmul).elim hne (F.generator_ne_zero d)

-- `proxySignROM` never outputs the identity signing commitment `F.encode d 0`.
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ)
    (skProxy : List Bool) (del : WordDelegation) (msg c : List Bool) :
    ∀ sigWord ∈ ((ProbOracleComp.runWith (fun _ _ => PMF.pure (c, ()))
      (F.proxySignROM n d m skProxy del msg) ()).map Prod.fst).support,
      (decodeWordProxySig.decode sigWord).sigR ≠ F.encode d 0 := by
  intro sigWord hmem hzero
  simp only [proxySignROM, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
    pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨r, hr, rfl⟩ := hmem
  simp only [decodeWordProxySig.decode_enc, proxySignCoins] at hzero
  have hne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr
  have hcast : (ofBits (r % F.order d).bits : ZMod (F.order d)) = (r : ZMod (F.order d)) := by
    simp [ofBits_bits]
  have hsmul : ((r : ZMod (F.order d)) • F.generator d) = 0 :=
    F.encode_injective d (by simpa [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode, hcast]
      using hzero)
  exact (smul_eq_zero.mp hsmul).elim hne (F.generator_ne_zero d)

-- `proxyWarrantNativeKeyGen` never outputs an identity original or proxy public key.
example (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ∀ keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n d)).support,
      (decodeProxyWarrantKeys.decode keys.1).pkO ≠ F.encode d 0 ∧
      (decodeProxyWarrantKeys.decode keys.1).pkP ≠ F.encode d 0 := by
  intro keys hmem
  simp only [proxyWarrantNativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
  obtain ⟨⟨o1, o2⟩, ho, ⟨p1, p2⟩, hp, rfl⟩ := hmem
  obtain ⟨xO, hxO, rfl, -⟩ := F.toPrimeOrderGroupFamily.mem_support_eval_nonzeroSigKeyGen n d ho
  obtain ⟨xP, hxP, rfl, -⟩ := F.toPrimeOrderGroupFamily.mem_support_eval_nonzeroSigKeyGen n d hp
  simp only [decodeProxyWarrantKeys.decode_enc]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (smul_eq_zero.mp (F.encode_injective d h)).elim hxO (F.generator_ne_zero d)
  · exact (smul_eq_zero.mp (F.encode_injective d h)).elim hxP (F.generator_ne_zero d)

-- Both `proxyVerifyDelegationWord` and `proxyVerifyWord` unconditionally reject identity `pkO`
-- and any warrant hash `hwOut` congruent to `0` modulo `F.order d`.
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (pkO pkP : List Bool)
    (del : WordDelegation) (sig : WordProxySig) (hwOut hmOut : List Bool)
    (hhw : (ofBits hwOut : ZMod (F.order d)) = 0) :
    F.proxyVerifyDelegationWord (d, F.encode d 0, del, hwOut) = false ∧
    F.proxyVerifyWord (d, F.encode d 0, pkP, sig, hwOut, hmOut) = false ∧
    F.proxyVerifyDelegationWord (d, pkO, del, hwOut) = false ∧
    F.proxyVerifyWord (d, pkO, pkP, sig, hwOut, hmOut) = false := by
  have hmod : ofBits hwOut % F.order d = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hhw)
  simp [proxyVerifyDelegationWord, proxyVerifyWord, hmod]

-- Concrete `d23` (`q = 11`) accept/reject discrimination: valid nonzero key and nonzero warrant
-- hash accept, while identity `pkO`, empty `hwOut`, and `hwOut = Nat.bits 11` (`11 ≡ 0 mod 11`)
-- all reject.
example :
    let xO : ZMod (schnorrDecodableGroups.order d23) := 3
    let xP : ZMod (schnorrDecodableGroups.order d23) := 5
    let pkO := schnorrDecodableGroups.encode d23 (xO • schnorrDecodableGroups.generator d23)
    let skO := schnorrDecodableGroups.toPrimeOrderGroupFamily.encScalar d23 xO
    let pkP := schnorrDecodableGroups.encode d23 (xP • schnorrDecodableGroups.generator d23)
    let skP := schnorrDecodableGroups.toPrimeOrderGroupFamily.encScalar d23 xP
    let k : ZMod (schnorrDecodableGroups.order d23) := 4
    let r : ZMod (schnorrDecodableGroups.order d23) := 2
    let del := schnorrDecodableGroups.proxyDelegateCoins
      (d23, skO, [true], schnorrDecodableGroups.toPrimeOrderGroupFamily.encScalar d23 k,
        Nat.bits 7)
    let skProxy := schnorrDecodableGroups.proxyDeriveSkWord (d23, skP, del)
    let sig := schnorrDecodableGroups.proxySignCoins
      (d23, skProxy, del, schnorrDecodableGroups.toPrimeOrderGroupFamily.encScalar d23 r,
        Nat.bits 6)
    schnorrDecodableGroups.proxyVerifyWord
      (d23, pkO, pkP, sig, Nat.bits 7, Nat.bits 6) = true ∧
    schnorrDecodableGroups.proxyVerifyWord
      (d23, schnorrDecodableGroups.encode d23 0, pkP, sig, Nat.bits 7, Nat.bits 6) = false ∧
    schnorrDecodableGroups.proxyVerifyWord
      (d23, pkO, pkP, sig, [], Nat.bits 6) = false ∧
    schnorrDecodableGroups.proxyVerifyWord
      (d23, pkO, pkP, sig, Nat.bits 11, Nat.bits 6) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (schnorrDecodableGroups.proxyVerifyWord_honest d23 3 5 4 2 [true]
      (Nat.bits 7) (Nat.bits 6) (by decide) (by decide)).2
  · simp [proxyVerifyWord]
  · simp [proxyVerifyWord, ofBits]
  · have hmod : ofBits (Nat.bits 11) % schnorrDecodableGroups.order d23 = 0 := by decide
    simp only [proxyVerifyWord, hmod, bne_self_eq_false, Bool.and_false, Bool.false_and]

end CslibFrontierTests.Crypto.ProxySignatureSecurity
