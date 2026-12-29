/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.FNPPSI.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked witnesses for FNP private set intersection over Paillier

* At `N = 15 = 3 · 5`, `X = {1}` and `y = 4 ∉ X`, the value `P_X(4) = 3` is a zero divisor, and
  every server response to `4` decrypts to a plaintext congruent to `1` modulo `3`. So the response
  is not uniform, and the domain guard `fnpUnitGuard` cannot be dropped.
* At `N = 35 = 5 · 7` (`gcd(35, φ(35)) = 1`), `X = {1, 2}` and `Y = {2, 3}`, the correctness
  results apply. The response to `2` always decrypts to `2`, and the response to `3` decrypts into
  `X` with probability exactly `2 / 35`. Every run outputs a superset of `X ∩ Y = {2}`, and the
  output differs from `{2}` with probability at most `2 / 35 < 1`.
* For the word-encoded client message (`CslibFrontier.Crypto.Protocols.FNPPSI.Security`), checked
  boundary witnesses verify `fnpRootCoeffs` (including zero padding and the `N = 0` boundary),
  `fnpValidClientSets` rejection of oversized sets and zero moduli, and non-vacuity of
  `INDCPAOn (fnpValidClientSets (fun _ => 2))` on the constant modulus `N = 35` via an explicit
  strict-PPT decrypting adversary with advantage `1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.Protocols.FNPPSI
  Cslib.Probability Turing.MultiTapeTM
open scoped Encryption

private theorem coprime_totient_15 : Nat.Coprime 15 (Nat.totient 15) := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_three, Nat.totient_prime Nat.prime_five]
  decide

private theorem eval_fnpRootPoly_15 : (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 = 3 := by
  rw [fnpRootPoly_eval, Finset.prod_singleton]
  decide

/-- At `N = 15`, `X = {1}`, `y = 4`: `4 ∉ X`, the guard fails, and `r · P_X(4) + 4 ≡ 1 (mod 3)`
for every `r`. -/
example :
    (4 : ZMod 15) ∉ ({1} : Finset (ZMod 15)) ∧ ¬ fnpUnitGuard ({1} : Finset (ZMod 15)) 4 ∧
      ∀ r : ZMod 15, (r * (fnpRootPoly ({1} : Finset (ZMod 15))).eval 4 + 4).val % 3 = 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [fnpUnitGuard, eval_fnpRootPoly_15]
    intro h
    have h' : IsUnit ((3 : ℕ) : ZMod 15) := by exact_mod_cast h
    have := (ZMod.isUnit_iff_coprime 3 15).1 h'
    norm_num at this
  · rw [eval_fnpRootPoly_15]
    decide

/-- In the protocol at `N = 15`, `X = {1}`, every response to `y = 4` decrypts to a plaintext
congruent to `1` modulo `3`, so it leaks `y mod 3`. -/
example {c : Fin 2 → (ZMod (15 ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (fnpClientMsg 1 ({1} : Finset (ZMod 15)))).support)
    {ct : (ZMod (15 ^ 2))ˣ} (hct : ct ∈ (ProbComp.eval (fnpServerRespOne c 4)).support) :
    (paillierDecrypt 15 (Nat.totient 15) ct).val % 3 = 1 := by
  rw [eval_fnpServerRespOne hc (by decide) 4, PMF.mem_support_bind_iff] at hct
  obtain ⟨r, -, hct⟩ := hct
  rw [paillierDecrypt_of_mem_support coprime_totient_15 hct, eval_fnpRootPoly_15]
  clear hct
  revert r
  decide

private theorem coprime_totient_35 : Nat.Coprime 35 (Nat.totient 35) := by
  rw [show (35 : ℕ) = 5 * 7 from rfl, Nat.totient_mul (by norm_num),
    Nat.totient_prime Nat.prime_five, Nat.totient_prime (by norm_num : Nat.Prime 7)]
  decide

private theorem fnpUnitGuard_35 : fnpUnitGuard ({1, 2} : Finset (ZMod 35)) 3 :=
  fnpUnitGuard_of_lt_min_prime (p := 5) (q := 7) Nat.prime_five (by norm_num) rfl (by decide)
    (by decide)

private theorem card_35 : ({1, 2} : Finset (ZMod 35)).card = 2 := by decide

/-- At `N = 35`, `X = {1, 2}`: the response to `2 ∈ X` always decrypts to `2`, and the response
to `3 ∉ X` decrypts into `X` with probability exactly `2 / 35`. -/
example :
    (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support.Nonempty ∧
    ∀ c ∈ (ProbComp.eval (fnpClientMsg 2 ({1, 2} : Finset (ZMod 35)))).support,
      (ProbComp.eval (fnpServerRespOne c 2)).map (paillierDecrypt 35 (Nat.totient 35)) =
          PMF.pure 2 ∧
        ((ProbComp.eval (fnpServerRespOne c 3)).map
          (paillierDecrypt 35 (Nat.totient 35))).toOuterMeasure
            ↑({1, 2} : Finset (ZMod 35)) = 2 / 35 := by
  refine ⟨PMF.support_nonempty _, fun c hc => ⟨?_, ?_⟩⟩
  · exact map_paillierDecrypt_fnpServerRespOne_of_mem coprime_totient_35 hc card_35.le
      (by decide)
  · rw [toOuterMeasure_map_paillierDecrypt_fnpServerRespOne coprime_totient_35 hc card_35.le
      fnpUnitGuard_35, card_35]
    norm_num

/-- At `N = 35`, `X = {1, 2}`, `Y = {2, 3}`: every run outputs a superset of `X ∩ Y = {2}`, and
the output differs from `{2}` with probability at most `2 / 35 < 1`. -/
example :
    (∀ out ∈ (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).support,
      ({2} : Finset (ZMod 35)) ⊆ out) ∧
    (ProbComp.eval (fnpRun 2 ({1, 2} : Finset (ZMod 35)) ![2, 3])).toOuterMeasure
      {out | out ≠ ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3]} ≤ 2 / 35 ∧
    (2 / 35 : ENNReal) < 1 := by
  refine ⟨fun out hout => ?_, ?_,
    (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)⟩
  · have h := inter_image_subset_of_mem_support_fnpRun coprime_totient_35 card_35.le ![2, 3] hout
    have hI : ({1, 2} : Finset (ZMod 35)) ∩ Finset.univ.image ![2, 3] = {2} := by decide
    rwa [hI] at h
  · have hguard : ∀ j, ![(2 : ZMod 35), 3] j ∉ ({1, 2} : Finset (ZMod 35)) →
        fnpUnitGuard ({1, 2} : Finset (ZMod 35)) (![2, 3] j) := by
      intro j hj
      fin_cases j
      · exact absurd (by decide) hj
      · exact fnpUnitGuard_35
    refine (toOuterMeasure_fnpRun_ne_inter_le coprime_totient_35 card_35.le ![2, 3]
      hguard).trans_eq ?_
    have hS : (Finset.univ.filter fun j => ![(2 : ZMod 35), 3] j ∉
        ({1, 2} : Finset (ZMod 35))).card = 1 := by decide
    rw [hS, card_35]
    norm_num

/-! ### Word-encoded client message: boundary and non-vacuity witnesses -/

/-- Boundary checks on `fnpRootCoeffs` and `fnpValidClientSets`: `(T - 1)(T - 2) = 2 + 32T + T²`
modulo `35`, shorter sets are zero-padded to length `nX + 1`, `N = 0` returns zeros, and
oversized client sets or zero-modulus public keys are rejected. -/
example :
    fnpRootCoeffs 35 2 [1, 2] = [2, 32, 1] ∧
    fnpRootCoeffs 35 2 [1] = [34, 1, 0] ∧
    fnpRootCoeffs 0 2 [1, 2] = [0, 0, 0] ∧
    fnpValidClientSets (fun _ => 2) 0 (encNat 35) [1, 2] [3] = true ∧
    fnpValidClientSets (fun _ => 2) 0 (encNat 35) [1, 2, 3] [1] = false ∧
    fnpValidClientSets (fun _ => 2) 0 (encNat 0) [1] [2] = false := by
  decide

private def sk35 : List Bool :=
  encProd encNat encNat (35, 24)

/-- Explicit strict-PPT adversary breaking `fnpWordClientMsg (fun _ => 2)` at the fixed modulus
`N = 35` by decrypting the constant-term ciphertext with the hardcoded secret key `sk35`. -/
private noncomputable def breakFNP35 : AdversaryOf (List ℕ) where
  choose _ _ := pure { msg₀ := [1], msg₁ := [2], state := [] }
  guess _ _ ct :=
    pure (decide (Paillier.decrypt sk35 (((Decoder.list Decoder.bits).decode ct).headD []) =
      some (encNat 33)))

private theorem isPPT_breakFNP35 : breakFNP35.IsPPT (encList encNat) := by
  have harg : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        (sk35, ((Decoder.list Decoder.bits).decode x.2.2).headD []))
      encGuessInput (encProd encBits encBits) := by
    realize_ppt
  have hdec : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        Paillier.decrypt sk35 (((Decoder.list Decoder.bits).decode x.2.2).headD []))
      encGuessInput (encSilentOption encBits) := by
    simpa only [Function.comp_def] using Paillier.computableInPolyTime_decrypt.comp harg
  constructor
  · realize_ppt [breakFNP35]
  · realize_ppt [breakFNP35]

/-- Non-vacuity of `INDCPAOn (fnpValidClientSets (fun _ => 2))`: with a fixed modulus `N = 35`,
`breakFNP35` distinguishes `[1]` from `[2]` with advantage `1` at every security parameter. -/
example :
    ∃ d : BalancedModulus.Desc,
      ¬ INDCPAOn (fnpValidClientSets (fun _ => 2)) (encList encNat)
          (Paillier.keyGen fun _ => pure d) (fnpWordClientMsg fun _ => 2) := by
  let desc35 : BalancedModulus.Desc :=
    ⟨(5, 7), Nat.prime_five, by norm_num, by decide, by decide, by decide, rfl⟩
  refine ⟨desc35, fun hsec => ?_⟩
  have hneg := hsec breakFNP35 isPPT_breakFNP35
  have hmod35 : desc35.modulus = 35 := rfl
  have htot35 : desc35.totient = 24 := rfl
  have hof35 : ofBits (encNat 35) = 35 := rfl
  have hkeys (n : ℕ) : (encNat 35, sk35) ∈
      (ProbComp.eval (Paillier.keyGen (fun _ => pure desc35) n)).support := by
    simp [Paillier.keyGen, sk35, hmod35, htot35]
  have hbit (n : ℕ) (b : Bool) :
      ProbComp.eval (gameOn (fnpValidClientSets fun _ => 2)
        (Paillier.keyGen fun _ => pure desc35) (fnpWordClientMsg fun _ => 2) breakFNP35 b n) =
        PMF.pure b := by
    have hv : fnpValidClientSets (fun _ => 2) n (encNat 35) [1] [2] = true := by
      simp only [fnpValidClientSets, hof35]
      decide
    simp only [gameOn, Paillier.keyGen, breakFNP35, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, hmod35, hv, ↓reduceIte]
    refine PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
    have hdec := decrypt_fnpWordClientMsg (hkeys n) (if b then [2] else [1]) hct
    cases hlist : (Decoder.list Decoder.bits).decode ct with
    | nil =>
      have := congrArg List.length hdec
      simp [hlist] at this
    | cons c cs =>
      rw [hlist, hof35, List.map_cons] at hdec
      cases b
      · have h34 : Paillier.decrypt sk35 c = some (encNat 34) := by
          simpa [show fnpRootCoeffs 35 2 [1] = [34, 1, 0] by decide] using
            congrArg (·.headD none) hdec
        simp [h34]
      · have h33 : Paillier.decrypt sk35 c = some (encNat 33) := by
          simpa [show fnpRootCoeffs 35 2 [2] = [33, 1, 0] by decide] using
            congrArg (·.headD none) hdec
        simp [h33]
  have hadv : (fun n => Encryption.advantage (gameOn (fnpValidClientSets fun _ => 2)
      (Paillier.keyGen fun _ => pure desc35) (fnpWordClientMsg fun _ => 2) breakFNP35) n) =
      fun _ => 1 := funext fun n => by
    simp [Encryption.advantage, Game.advantage, hbit, Game.succProbability]
  rw [hadv] at hneg
  exact not_negligible_const one_ne_zero hneg

section ConcreteTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FNPPSI Cslib.Probability.ControlTime
open Turing.MultiTapeTM Encoding BalancedModulus Encryption
open scoped ENNReal NNReal

private def desc35 : Desc :=
  ⟨(5, 7), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩⟩

example : fnpCorrectnessError 1 1 15 = (1 : ℝ≥0) / 15 ∧ fnpCorrectnessError 1 1 15 < 1 ∧
    ¬ fnpCorrectnessError 3 5 15 < 1 := by
  norm_num [fnpCorrectnessError]

example :
    Game.succProbability (fnpCorrectnessGame 15 1 1 (pure ({0}, fun _ => (1 : ZMod 15)))) =
      (15 : ℝ≥0)⁻¹ ∧
    Game.succProbability
      (fnpCorrectnessGame 15 2 1 (pure ({0, 1}, fun _ => (2 : ZMod 15)))) = (2 : ℝ≥0) / 15 ∧
    (¬ fnpUnitGuard ({0} : Finset (ZMod (3 * 5))) (3 : ZMod (3 * 5))) ∧
    fnpCorrectnessError 1 1 (3 * 5) < (5 : ℝ≥0)⁻¹ ∧
    Game.succProbability
      (fnpCorrectnessGame (3 * 5) 1 1 (pure ({0}, fun _ : Fin 1 => (3 : ZMod (3 * 5))))) =
      (5 : ℝ≥0)⁻¹ := by
  have hguard1 : fnpUnitGuard ({0} : Finset (ZMod 15)) 1 := by
    simp [fnpUnitGuard, fnpRootPoly]
  have hguard2 : fnpUnitGuard ({0, 1} : Finset (ZMod 15)) 2 := by
    rw [fnpUnitGuard, fnpRootPoly_eval, Finset.prod_pair (by decide)]
    decide
  have hcard2 : ({0, 1} : Finset (ZMod 15)).card = 2 := by decide
  refine ⟨?_, ?_, succProbability_fnpCorrectnessGame_nonUnit_eq (by decide : 1 < 3)
      (by decide : 1 < 5) coprime_totient_15 le_rfl⟩
  · simpa using succProbability_fnpCorrectnessGame_fin1 coprime_totient_15
      (by decide : ({0} : Finset (ZMod 15)).card ≤ 1)
      (by decide : (1 : ZMod 15) ∉ ({0} : Finset (ZMod 15))) hguard1
  · simpa [hcard2] using succProbability_fnpCorrectnessGame_fin1 coprime_totient_15 hcard2.le
      (by decide : (2 : ZMod 15) ∉ ({0, 1} : Finset (ZMod 15))) hguard2

example :
    ∃ c ∈ (ProbComp.eval (fnpClientMsg 1 ({0} : Finset (ZMod 15)))).support,
      Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, (Fin 1 → (ZMod (15 ^ 2))ˣ) → Game) κ =>
          (ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => (1 : ZMod 15)))).bind (D κ))
        (fun (D : ∀ _ : ℕ, (Fin 1 → (ZMod (15 ^ 2))ˣ) → Game) κ =>
          (ProbComp.eval (fnpSim ({0} ∩ Finset.image (fun _ : Fin 1 => (1 : ZMod 15))
            Finset.univ) 1)).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  obtain ⟨c, hc⟩ := (ProbComp.eval (fnpClientMsg 1 ({0} : Finset (ZMod 15)))).support_nonempty
  have hguard : fnpUnitGuard ({0} : Finset (ZMod 15)) 1 := by
    simp [fnpUnitGuard, fnpRootPoly]
  exact ⟨c, hc, fnpServerPrivacy_indistinguishableWithin (fun _ => 15) (fun _ => 1)
    (fun _ => 1) (fun _ => {0}) (fun _ _ => 1) (fun _ => c)
    (fun _ => le_rfl) (fun _ => hc) (fun _ => Function.injective_of_subsingleton _)
    (fun _ _ _ => hguard)⟩

example :
    (¬ fnpUnitGuard ({0} : Finset (ZMod (3 * 5))) 3) ∧
    (∃ c ∈ (ProbComp.eval (fnpClientMsg 0 ({0} : Finset (ZMod (3 * 5))))).support,
      Game.advantage
        ((ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => (3 : ZMod (3 * 5))))).bind
          (fnpFactorServerDistinguisher (3 * 5) (3 * 5).totient 3))
        ((ProbComp.eval (fnpSim ({0} ∩ Finset.image (fun _ : Fin 1 => (3 : ZMod (3 * 5)))
          Finset.univ) 1)).bind (fnpFactorServerDistinguisher (3 * 5) (3 * 5).totient 3)) =
        1 - (3 : ℝ≥0)⁻¹ ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, (Fin 1 → (ZMod ((3 * 5) ^ 2))ˣ) → Game) κ =>
          (ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => (3 : ZMod (3 * 5))))).bind (D κ))
        (fun (D : ∀ _ : ℕ, (Fin 1 → (ZMod ((3 * 5) ^ 2))ˣ) → Game) κ =>
          (ProbComp.eval (fnpSim ({0} ∩ Finset.image (fun _ : Fin 1 => (3 : ZMod (3 * 5)))
            Finset.univ) 1)).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  obtain ⟨c, hc⟩ :=
    (ProbComp.eval (fnpClientMsg 0 ({0} : Finset (ZMod (3 * 5))))).support_nonempty
  have hfact := advantage_fnpFactorServerDistinguisher_eq (by decide : 1 < 3)
    (by decide : 1 < 5) coprime_totient_15 hc
  have hadv : Game.advantage
      ((ProbComp.eval (fnpServerResp c (fun _ : Fin 1 => (3 : ZMod (3 * 5))))).bind
        (fnpFactorServerDistinguisher (3 * 5) (3 * 5).totient 3))
      ((ProbComp.eval (fnpSim ({0} ∩ Finset.image (fun _ : Fin 1 => (3 : ZMod (3 * 5)))
        Finset.univ) 1)).bind (fnpFactorServerDistinguisher (3 * 5) (3 * 5).totient 3)) =
      1 - (3 : ℝ≥0)⁻¹ := by
    simpa [Nat.cast_ofNat] using hfact.2
  refine ⟨hfact.1, c, hc, hadv,
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ => fnpFactorServerDistinguisher (3 * 5) (3 * 5).totient 3) trivial ?_⟩
  rw [hadv, ← NNReal.coe_lt_coe, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

example :
    (¬ Function.Injective (fun _ : Fin 2 => (0 : ZMod 15))) ∧
    (∃ c ∈ (ProbComp.eval (fnpClientMsg 0 ({0} : Finset (ZMod 15)))).support,
      Game.advantage
        ((ProbComp.eval (fnpServerResp c (fun _ : Fin 2 => (0 : ZMod 15)))).bind
          (fnpRepeatServerDistinguisher 15 (15 : ℕ).totient))
        ((ProbComp.eval (fnpSim ({0} ∩ Finset.image (fun _ : Fin 2 => (0 : ZMod 15))
          Finset.univ) 2)).bind (fnpRepeatServerDistinguisher 15 (15 : ℕ).totient)) =
        1 - (15 : ℝ≥0)⁻¹ ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : ∀ _ : ℕ, (Fin 2 → (ZMod (15 ^ 2))ˣ) → Game) κ =>
          (ProbComp.eval (fnpServerResp c (fun _ : Fin 2 => (0 : ZMod 15)))).bind (D κ))
        (fun (D : ∀ _ : ℕ, (Fin 2 → (ZMod (15 ^ 2))ˣ) → Game) κ =>
          (ProbComp.eval (fnpSim ({0} ∩ Finset.image (fun _ : Fin 2 => (0 : ZMod 15))
            Finset.univ) 2)).bind (D κ))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  obtain ⟨c, hc⟩ := (ProbComp.eval (fnpClientMsg 0 ({0} : Finset (ZMod 15)))).support_nonempty
  have hrep := advantage_fnpRepeatServerDistinguisher_eq coprime_totient_15 hc
  refine ⟨hrep.1, c, hc, hrep.2,
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ => fnpRepeatServerDistinguisher 15 (15 : ℕ).totient) trivial ?_⟩
  rw [hrep.2, ← NNReal.coe_lt_coe, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  norm_num

example :
    ∃ ovC ovG : SampleKeepStageOverhead,
      ∃ B : StageControlProfile,
        PolynomiallyBounded (ovC.controlProfile B.choose).profile ∧
        PolynomiallyBounded (ovG.controlProfile B.guess).profile ∧
        ∀ n, WithinStageControl encNat n
          ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩
          (fnpWordHybridAdversary (fun _ => 1) breakFNP35) := by
  have hnX : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨B, hBc, hBg, hwB⟩ := isPPT_breakFNP35.exists_withinStageControl
  obtain ⟨ovC, ovG, hlift⟩ := exists_withinStageControl_fnpWordHybridAdversary hnX
  exact ⟨ovC, ovG, B, ovC.polynomiallyBounded_profile hBc, ovG.polynomiallyBounded_profile hBg,
    fun n => hlift n breakFNP35 B (hwB n)⟩

private theorem two_mul_dyadic_two_mul_inv24_le :
    2 * (Probability.dyadicSize (1 + 1) : ℝ≥0) * (1 / 24) ≤ 1 / 2 := by
  have hdy : (Probability.dyadicSize (1 + 1) : ℝ≥0) ≤ 6 := by
    exact_mod_cast Probability.dyadicSize_le (1 + 1)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdy (by norm_num))
    (by norm_num)).trans_eq (by norm_num)

private theorem two_mul_dyadic_two_mul_native_lt_two_pow {n : ℕ} (hn : 16 ≤ n) :
    2 * Probability.dyadicSize (1 + 1) * (12 * n ^ 2 + 12 * n + 14) < 2 ^ n := by
  have h12 : 12 * (12 * n ^ 2 + 12 * n + 14) < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk2 : 16 * k ≤ k ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right k hk
      have hexp : 12 * (12 * (k + 1) ^ 2 + 12 * (k + 1) + 14) =
          144 * k ^ 2 + 432 * k + 456 := by ring
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  have hdy : 2 * Probability.dyadicSize (1 + 1) ≤ 12 :=
    (Nat.mul_le_mul_left 2 (Probability.dyadicSize_le (1 + 1)))
  exact (Nat.mul_le_mul_right _ hdy).trans_lt h12

example :
    fnpConcreteClientError 1 (1 / 24) 7 < 1 ∧
    fnpNativeConcreteClientError 1 (1 / 24) 16 < 1 :=
  ⟨fnpConcreteClientError_lt_one_of_bounds two_mul_dyadic_two_mul_inv24_le
    ((Nat.mul_le_mul_left 20 (Probability.dyadicSize_le (1 + 1))).trans_lt (by decide)),
   fnpNativeConcreteClientError_lt_one_of_bounds two_mul_dyadic_two_mul_inv24_le
    (two_mul_dyadic_two_mul_native_lt_two_pow le_rfl)⟩

example :
    ¬ Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (gameOn Paillier.validMessages
          (Paillier.keyGen fun _ => pure desc35) Paillier.encrypt D false n))
        (fun D n => ProbComp.eval (gameOn Paillier.validMessages
          (Paillier.keyGen fun _ => pure desc35) Paillier.encrypt D true n))
        (WithinStageControl encNat) (fun _ _ => (0 : ℝ≥0)) := by
  have hnX : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨_, _, hof⟩ := fnpWordClient_indcpaControlWithin_of_paillier hnX
  obtain ⟨B, _, _, hw⟩ := (isPPT_fnpTotientCPAAdv desc35.p desc35.q).exists_withinStageControl
  have hpk : (ProbComp.eval (Paillier.keyGen (fun _ => pure desc35) 5)).map Prod.fst =
      PMF.pure (encNat desc35.modulus) := by
    simp [Paillier.keyGen, ProbComp.eval_pure]
  intro hCPA
  refine Game.IndistinguishableWithin.not_of_lt 5 B (fnpTotientCPAAdv desc35.p desc35.q) (hw 5)
    ?_ (hof hCPA)
  have h1 :=
    advantage_fnpWordClientGame_totientCPAAdv_eq_one (nX := fun _ => 1) desc35 hpk le_rfl
  simpa only [Encryption.advantage, mul_zero] using zero_lt_one.trans_eq h1.symm

-- Positive hoisted-quantifier and capped-budget witness for
-- `fnpWordClient_indcpaControlWithin_nativePaillier` over the full non-vacuous regime `16 ≤ n`:
-- a single `(ovC, ovG, kGlue, sGlue, c, d)` precedes `(n, B, δ)`, preserves
-- `PolynomiallyBounded W.profile`, and yields
-- `advantage ≤ fnpNativeConcreteClientError 1 δ n < 1` for every `WithinStageControl` adversary
-- whenever `16 ≤ n` and `δ ≤ 1 / 24`.
open scoped Classical in
example :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      ∀ (n : ℕ) (B : StageControlProfile) (δ : ℝ≥0),
        16 ≤ n →
        PolynomiallyBounded B.choose.profile →
        PolynomiallyBounded B.guess.profile →
        δ ≤ 1 / 24 →
        let W := twoStageWrapperControlProfile kGlue sGlue c d
          ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩
        let εCap : ℕ → ControlProfile → ℝ≥0 := fun k b =>
          if k = n ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧
              ∀ m, b.profile m ≤ W.profile m then δ else 1
        Game.IndistinguishableWithin (dcrRealGame Paillier.balancedModulusSetup)
          (dcrRandomGame Paillier.balancedModulusSetup) Paillier.WithinDCRControl εCap →
        PolynomiallyBounded W.profile ∧
          ∀ adv, WithinStageControl (encList encNat) n B adv →
            Encryption.advantage (optGameOn (fnpValidClientSets fun _ => 1) Paillier.nativeKeyGen
              (fnpWordClientMsg fun _ => 1) adv) n ≤ fnpNativeConcreteClientError 1 δ n ∧
            Encryption.advantage (optGameOn (fnpValidClientSets fun _ => 1) Paillier.nativeKeyGen
              (fnpWordClientMsg fun _ => 1) adv) n < 1 := by
  have hnX : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨ovC, ovG, kGlue, sGlue, c, d, hconc⟩ :=
    fnpWordClient_indcpaControlWithin_nativePaillier hnX
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, ?_⟩
  intro n B δ hn hBc hBg hδ W εCap hDCR
  refine ⟨polynomiallyBounded_twoStageWrapperSteps (ovC.polynomiallyBounded_profile hBc)
    (ovG.polynomiallyBounded_profile hBg), fun adv hA => ?_⟩
  have hle : Encryption.advantage (optGameOn (fnpValidClientSets fun _ => 1) Paillier.nativeKeyGen
      (fnpWordClientMsg fun _ => 1) adv) n ≤ fnpNativeConcreteClientError 1 (εCap n W) n :=
    hconc hDCR n B adv hA
  have hcap : εCap n W = δ :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  rw [hcap] at hle
  have hε : 2 * (Probability.dyadicSize (1 + 1) : ℝ≥0) * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδ zero_le).trans two_mul_dyadic_two_mul_inv24_le
  exact ⟨hle, hle.trans_lt (fnpNativeConcreteClientError_lt_one_of_bounds hε
    (two_mul_dyadic_two_mul_native_lt_two_pow hn))⟩

example :
    ∃ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinStageControl (encList encNat) m B (fnpTotientCPAAdv desc35.p desc35.q)) ∧
      ∀ {ε : ℕ → StageControlProfile → ℝ≥0} (n : ℕ), ε n B < 1 →
        ¬ Game.IndistinguishableWithin
          (fun A m => ProbComp.eval (gameOn (fnpValidClientSets fun _ => 1)
            (Paillier.keyGen fun _ => pure desc35) (fnpWordClientMsg fun _ => 1) A false m))
          (fun A m => ProbComp.eval (gameOn (fnpValidClientSets fun _ => 1)
            (Paillier.keyGen fun _ => pure desc35) (fnpWordClientMsg fun _ => 1) A true m))
          (WithinStageControl (encList encNat)) ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := (isPPT_fnpTotientCPAAdv desc35.p desc35.q).exists_withinStageControl
  refine ⟨B, hBc, hBg, hw, fun n hε =>
    Game.IndistinguishableWithin.not_of_lt n B (fnpTotientCPAAdv desc35.p desc35.q) (hw n) ?_⟩
  have hpk : (ProbComp.eval (Paillier.keyGen (fun _ => pure desc35) n)).map Prod.fst =
      PMF.pure (encNat desc35.modulus) := by
    simp [Paillier.keyGen, ProbComp.eval_pure]
  simpa only [Encryption.advantage] using
    hε.trans_eq (advantage_fnpWordClientGame_totientCPAAdv_eq_one desc35 hpk le_rfl).symm

example (A : AdversaryOf (List ℕ)) {n : ℕ} (hn : n < 3) :
    Encryption.advantage
      (optGameOn (fnpValidClientSets fun _ => 1) Paillier.nativeKeyGen
        (fnpWordClientMsg fun _ => 1) A) n = 0 := by
  have hnk : ProbComp.eval (Paillier.nativeKeyGen n) = PMF.pure none := by
    simp only [Paillier.nativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      Paillier.eval_genBalancedModulus_lt_three hn, PMF.pure_bind, Option.map_none]
  simp only [Encryption.advantage, optGameOn, ProbComp.eval_bind, hnk, PMF.pure_bind,
    ProbComp.eval_pure, Game.advantage_self]

-- Positive hoisted-quantifier and capped-budget witness for the idealized infallible-generator
-- step `fnpWordClient_indcpaControlWithin_paillier`: a single `(ovC, ovG, kGlue, sGlue, c, d)`
-- precedes `(gen, n, B, δ)`, preserves `PolynomiallyBounded W.profile`, and yields
-- `advantage ≤ fnpConcreteClientError 1 δ n < 1` whenever `7 ≤ n` and `δ ≤ 1 / 24`.
open scoped Classical in
example :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ),
      ∀ (gen : ℕ → ProbComp Desc) (n : ℕ) (B : StageControlProfile) (δ : ℝ≥0),
        7 ≤ n →
        PolynomiallyBounded B.choose.profile →
        PolynomiallyBounded B.guess.profile →
        δ ≤ 1 / 24 →
        (∀ k, ∀ desc ∈ (ProbComp.eval (gen k)).support, k ≤ desc.p.size ∧ k ≤ desc.q.size) →
        let W := twoStageWrapperControlProfile kGlue sGlue c d
          ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩
        let εCap : ℕ → ControlProfile → ℝ≥0 := fun k b =>
          if k = n ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧
              ∀ m, b.profile m ≤ W.profile m then δ else 1
        Game.IndistinguishableWithin (dcrRealGame fun k => ProbComp.eval (gen k))
          (dcrRandomGame fun k => ProbComp.eval (gen k)) Paillier.WithinDCRControl εCap →
        PolynomiallyBounded W.profile ∧
          ∀ adv, WithinStageControl (encList encNat) n B adv →
            Encryption.advantage (gameOn (fnpValidClientSets fun _ => 1) (Paillier.keyGen gen)
              (fnpWordClientMsg fun _ => 1) adv) n ≤ fnpConcreteClientError 1 δ n ∧
            Encryption.advantage (gameOn (fnpValidClientSets fun _ => 1) (Paillier.keyGen gen)
              (fnpWordClientMsg fun _ => 1) adv) n < 1 := by
  have hnX : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨ovC, ovG, kGlue, sGlue, c, d, hconc⟩ := fnpWordClient_indcpaControlWithin_paillier hnX
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, ?_⟩
  intro gen n B δ hn hBc hBg hδ hsize W εCap hDCR
  refine ⟨polynomiallyBounded_twoStageWrapperSteps (ovC.polynomiallyBounded_profile hBc)
    (ovG.polynomiallyBounded_profile hBg), fun adv hA => ?_⟩
  have hle : Encryption.advantage (gameOn (fnpValidClientSets fun _ => 1) (Paillier.keyGen gen)
      (fnpWordClientMsg fun _ => 1) adv) n ≤ fnpConcreteClientError 1 (εCap n W) n :=
    hconc hsize hDCR n B adv hA
  have hcap : εCap n W = δ :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  rw [hcap] at hle
  have hε : 2 * (Probability.dyadicSize (1 + 1) : ℝ≥0) * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδ zero_le).trans two_mul_dyadic_two_mul_inv24_le
  have hpow : 20 * Probability.dyadicSize (1 + 1) < 2 ^ n :=
    (Nat.mul_le_mul_left 20 (Probability.dyadicSize_le (1 + 1))).trans_lt
      ((by decide : 20 * 6 < 2 ^ 7).trans_le (Nat.pow_le_pow_right (by decide) hn))
  exact ⟨hle, hle.trans_lt (fnpConcreteClientError_lt_one_of_bounds hε hpow)⟩

-- Negative capped-budget refutation witness for `fnpWordClient_indcpaControlWithin_paillier`: on
-- the deterministic `hsize`-valid generator `pickGen` at `n = 7`, `fnpTotientCPAAdv` achieves
-- advantage `1`, refuting any `WithinDCRControl` error surface capped at `1 / 24` on the
-- polynomially bounded wrapper profile `W`.
open scoped Classical in
example :
    ∃ (ovC ovG : SampleKeepStageOverhead) (kGlue sGlue c d : ℕ) (B : StageControlProfile),
      PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      let W := twoStageWrapperControlProfile kGlue sGlue c d
        ⟨ovC.controlProfile B.choose, ovG.controlProfile B.guess⟩
      let pickGen : ℕ → ProbComp Desc := fun k =>
        pure (Paillier.balancedModulusSetup k).support_nonempty.some
      let εCap : ℕ → ControlProfile → ℝ≥0 := fun k b =>
        if k = 7 ∧ b.tapes ≤ W.tapes ∧ b.states ≤ W.states ∧
            ∀ m, b.profile m ≤ W.profile m then (1 / 24 : ℝ≥0) else 1
      (∀ k, ∀ desc ∈ (ProbComp.eval (pickGen k)).support, k ≤ desc.p.size ∧ k ≤ desc.q.size) ∧
        PolynomiallyBounded W.profile ∧
        ¬ Game.IndistinguishableWithin (dcrRealGame fun k => ProbComp.eval (pickGen k))
          (dcrRandomGame fun k => ProbComp.eval (pickGen k)) Paillier.WithinDCRControl εCap := by
  have hnX : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨ovC, ovG, kGlue, sGlue, c, d, hconc⟩ := fnpWordClient_indcpaControlWithin_paillier hnX
  let d7 : Desc := (Paillier.balancedModulusSetup 7).support_nonempty.some
  obtain ⟨B, hBc, hBg, hwB⟩ := (isPPT_fnpTotientCPAAdv d7.p d7.q).exists_withinStageControl
  refine ⟨ovC, ovG, kGlue, sGlue, c, d, B, hBc, hBg, ?_⟩
  intro W pickGen εCap
  have hsize : ∀ k, ∀ desc ∈ (ProbComp.eval (pickGen k)).support,
      k ≤ desc.p.size ∧ k ≤ desc.q.size := fun k desc hd => by
    simp only [pickGen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact Paillier.mem_support_balancedModulusSetup_size k _
      (Paillier.balancedModulusSetup k).support_nonempty.some_mem
  refine ⟨hsize, polynomiallyBounded_twoStageWrapperSteps (ovC.polynomiallyBounded_profile hBc)
    (ovG.polynomiallyBounded_profile hBg), fun hDCR => ?_⟩
  have hle : Encryption.advantage (gameOn (fnpValidClientSets fun _ => 1) (Paillier.keyGen pickGen)
      (fnpWordClientMsg fun _ => 1) (fnpTotientCPAAdv d7.p d7.q)) 7 ≤
      fnpConcreteClientError 1 (εCap 7 W) 7 :=
    hconc hsize hDCR 7 B (fnpTotientCPAAdv d7.p d7.q) (hwB 7)
  have hcap : εCap 7 W = 1 / 24 :=
    ite_eq_left_iff.mpr fun h => absurd ⟨rfl, le_rfl, le_rfl, fun _ => le_rfl⟩ h
  rw [hcap] at hle
  have hlt : Encryption.advantage (gameOn (fnpValidClientSets fun _ => 1) (Paillier.keyGen pickGen)
      (fnpWordClientMsg fun _ => 1) (fnpTotientCPAAdv d7.p d7.q)) 7 < 1 :=
    hle.trans_lt (fnpConcreteClientError_lt_one_of_bounds two_mul_dyadic_two_mul_inv24_le
      ((Nat.mul_le_mul_left 20 (Probability.dyadicSize_le (1 + 1))).trans_lt (by decide)))
  have hpk : (ProbComp.eval (Paillier.keyGen pickGen 7)).map Prod.fst =
      PMF.pure (encNat d7.modulus) := by
    simp [Paillier.keyGen, pickGen, d7, ProbComp.eval_pure]
  rw [advantage_fnpWordClientGame_totientCPAAdv_eq_one d7 hpk le_rfl] at hlt
  exact lt_irrefl 1 hlt

end ConcreteTests
