/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BlumGoldwasser.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Fixed-Length Security Recovery and Breaks for the Goldreich–Levin Blum–Goldwasser Variant

Step toward #5293 (not Blum–Goldwasser 1984 LSB or arbitrary polynomial-length `WordINDCPA`
security): this module complements `bgIdealPadGame`, `advantage_gameOn_bgIdealPadGame_le`, and
`advantage_blumGoldwasser_le` in `CslibFrontier/Crypto/Computational/BlumGoldwasser/Security.lean`
with:

* asymptotic `INDCPAOn (validMessages k)` recovery from any concrete Rabin parity-prediction
  schedule (`indcpaOn_blumGoldwasserGL_fixedLen_of_rabinParityWithin`);
* an explicit fixed-modulus key-recovery break refuting constant/fixed-modulus key
  generation (`fixedModulusAdv`); and
* a zero-advantage verification showing `partialStateOneAdv` never recovers plaintext via
  `finalState = 1` under the validated `encrypt` scheme.

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.fixedModulusAdv`: uniform strict-PPT key-recovery distinguisher
  against any fixed Blum modulus `d : BlumDesc`.
* `Cslib.Crypto.BlumGoldwasser.partialStateOneAdv`: uniform strict-PPT distinguisher for `1`-bit
  messages that tests for `finalState = 1` (achieving zero advantage on the validated `encrypt`
  scheme).

## Main results

* `Cslib.Crypto.BlumGoldwasser.indcpaOn_blumGoldwasserGL_fixedLen_of_rabinParityWithin`: step
  toward #5293 proving asymptotic `INDCPAOn (validMessages k)` recovery for the fixed-length
  Goldreich–Levin Blum–Goldwasser variant from concrete parity indistinguishability along a
  polynomial schedule.
* `Cslib.Crypto.BlumGoldwasser.advantage_gameOn_fixedModulusAdv` and
  `Cslib.Crypto.BlumGoldwasser.not_indcpaOn_blumGoldwasserGL_fixedLen_fixedModulus`:
  `1 - 1 / 2 ^ (n + 2)` lower-bound break for any fixed Blum modulus `d : BlumDesc` (`1 ≤ k`),
  refuting `INDCPAOn (validMessages k)` for constant-modulus key generation
  `keyGen fun _ => pure d` on the fixed-length Goldreich-Levin variant.
* `Cslib.Crypto.BlumGoldwasser.advantage_gameOn_partialStateOneAdv`: exact zero-advantage
  characterization showing `partialStateOneAdv` never succeeds on the validated `encrypt` scheme.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* Step toward #5293, after M. Blum and S. Goldwasser, *An Efficient Probabilistic Public-Key
  Encryption Scheme Which Hides All Partial Information*, CRYPTO 1984 (Goldreich–Levin
  inner-product mask variant at fixed constant message length `k : ℕ`, rather than
  Blum–Goldwasser's LSB extraction or arbitrary polynomial-length `WordINDCPA`).
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-! ### 1. Asymptotic recovery from concrete parity indistinguishability -/

/-- **Asymptotic recovery from concrete parity indistinguishability:** step toward #5293
deriving fixed-length (`k`-bit) Goldreich–Levin `INDCPAOn (validMessages k) encBits (keyGen gen)
encrypt` security whenever every uniform strict-PPT Rabin parity predictor satisfies `ParityWithin`
along a polynomial resource schedule in `PolyParRes` with negligible error bound `εPar`. -/
theorem indcpaOn_blumGoldwasserGL_fixedLen_of_rabinParityWithin
    {ParityRes : Type*} (k : ℕ) {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {ParityWithin : ℕ → ParityRes → (ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) → Prop}
    {εPar : ℕ → ParityRes → ℝ≥0} (PolyParRes : (ℕ → ParityRes) → Prop)
    (hParity : Game.IndistinguishableWithin
      (fun P n => rabinParityGame (fun m => ProbComp.eval (gen m)) P n)
      (fun _ _ => PMF.uniformOfFintype Bool) ParityWithin εPar)
    (hsched : ∀ P, IsPPTOn encRabinPredictorInput encBool (fun x => P x.1 x.2) →
      ∃ r : ℕ → ParityRes, PolyParRes r ∧ ∀ᶠ n in Filter.atTop, ParityWithin n (r n) P)
    (hneg : ∀ r : ℕ → ParityRes, PolyParRes r → Negligible (fun n => εPar n (r n))) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt := by
  intro adversary hA
  have hpar := hParity.indistinguishable PolyParRes hsched hneg
  have _ : Negligible fun n : ℕ => (10 : ℝ≥0) * 2⁻¹ ^ n := by
    simpa only [Nat.cast_ofNat, div_eq_mul_inv, inv_pow] using
      negligible_const_div_two_pow 10
  have hsum : ∀ b : Bool, Negligible fun n => ∑ i : Fin k, Game.guessingAdvantage
      (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor k i.val adversary b) n) := fun b =>
    (Negligible.sum Finset.univ fun i _ => hpar _ (isPPTOn_bgStepPredictor k i.val hA b)).congr'
      (Filter.Eventually.of_forall fun n => Finset.sum_apply n Finset.univ _)
  have _ := hsum true
  have _ := hsum false
  negligible using fun n => (advantage_blumGoldwasser_le k gen (hsize n) adversary).trans_eq
    (by rw [Fintype.sum_bool])

/-! ### 2. Fixed-modulus key-recovery break -/

/-- Uniform strict-PPT distinguisher embedding secret prime factors `(d.p, d.q)` for a fixed Blum
modulus `d : BlumDesc` and recovering bit `0` of any `k`-bit challenge plaintext (`1 ≤ k`). -/
@[expose] def fixedModulusAdv (d : BlumDesc) (k : ℕ) : WordAdversary where
  choose := fun _ _ =>
    pure
      { msg₀ := List.replicate k false, msg₁ := List.replicate k true,
        state := encProd encNat encNat (d.p, d.q) }
  guess := fun _ sk ct => pure (((decrypt sk ct).getD []).headD false)

attribute [local fun_prop] computableInPolyTime_decrypt

/-- `fixedModulusAdv d k` is uniform strict PPT. -/
theorem isPPT_fixedModulusAdv (d : BlumDesc) (k : ℕ) : (fixedModulusAdv d k).IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by ppt [fixedModulusAdv]

/-- On `bit = false`, `fixedModulusAdv d k` always outputs `false` under constant key generation
`pure d` (whether encryption succeeds or aborts). -/
private theorem eval_gameOn_fixedModulusAdv_false (d : BlumDesc) (k n : ℕ) :
    ProbComp.eval (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt
      (fixedModulusAdv d k) false n) = PMF.pure false := by
  refine Game.succProbability_eq_zero_iff.mp <|
    Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [gameOn, keyGen, fixedModulusAdv, validMessages, List.length_replicate,
    and_self, decide_true] with ⟨ct, hct, rfl⟩
  by_cases hne : ct = []
  · subst hne
    simp
  · have hk' : (encNat d.modulus, encProd encNat encNat (d.p, d.q)) ∈
        (ProbComp.eval (keyGen (fun _ => pure d) n)).support := by simp [keyGen]
    rw [decrypt_encrypt hk' _ hct hne]
    cases k with
    | zero => rfl
    | succ k => simp [List.replicate_succ]

/-- On `bit = true` with `1 ≤ k`, `fixedModulusAdv d k` succeeds on every non-aborted ciphertext
emitted by `encrypt n (encNat d.modulus) (List.replicate k true)`. -/
private theorem eval_gameOn_fixedModulusAdv_true {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt
      (fixedModulusAdv d k) true n) =
      (ProbComp.eval (encrypt n (encNat d.modulus) (List.replicate k true))).map
        fun ct => !(ct == []) := by
  rw [eval_gameOn]
  simp only [keyGen, fixedModulusAdv, validMessages, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map]
  simp only [Bind.bind, PMF.map, Function.comp_def, PMF.pure_bind, List.length_replicate,
    and_self, decide_true, ↓reduceIte]
  rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  congr 1
  funext ct hct
  by_cases hne : ct = []
  · subst hne
    simp
  · have hk' : (encNat d.modulus, encProd encNat encNat (d.p, d.q)) ∈
        (ProbComp.eval (keyGen (fun _ => pure d) n)).support := by simp [keyGen]
    rw [decrypt_encrypt hk' _ hct hne]
    cases k with
    | zero => omega
    | succ k => simp [List.replicate_succ, beq_false_of_ne hne]

/-- Lower bound `1 - 1 / 2 ^ (n + 2)` on the advantage of `fixedModulusAdv d k` against constant
key generation `pure d` (`1 ≤ k`). -/
theorem advantage_gameOn_fixedModulusAdv {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    1 - 1 / 2 ^ (n + 2) ≤
      Encryption.advantage (gameOn (validMessages k) (keyGen fun _ => pure d) encrypt
        (fixedModulusAdv d k)) n := by
  rw [Encryption.advantage, eval_gameOn_fixedModulusAdv_false,
    eval_gameOn_fixedModulusAdv_true hk, Game.advantage_comm, Game.advantage_pure_false]
  have hnot : (ProbComp.eval (encrypt n (encNat d.modulus) (List.replicate k true))).map
      (fun ct => !(ct == [])) =
      ((ProbComp.eval (encrypt n (encNat d.modulus) (List.replicate k true))).map
        (· == [])).map Bool.not := by
    rw [PMF.map_comp]
    rfl
  rw [hnot, Game.succProbability_not, Game.failProbability_eq]
  exact tsub_le_tsub_left (encrypt_abort_prob_le d n (List.replicate k true)) 1

/-- **Failure of constant / fixed-modulus key generation** on the fixed-length (`k`-bit)
Goldreich-Levin Blum-Goldwasser variant: for any fixed `d : BlumDesc` and `1 ≤ k`,
`INDCPAOn (validMessages k) encBits (keyGen fun _ => pure d) encrypt` is false. -/
theorem not_indcpaOn_blumGoldwasserGL_fixedLen_fixedModulus {d : BlumDesc} {k : ℕ} (hk : 1 ≤ k) :
    ¬ INDCPAOn (validMessages k) encBits (keyGen fun _ => pure d) encrypt := by
  intro hind
  have hneg : Negligible fun _ : ℕ => (3 / 4 : ℝ≥0) :=
    negligible_of_le (hind (fixedModulusAdv d k) (isPPT_fixedModulusAdv d k)) fun n => by
      have hge := advantage_gameOn_fixedModulusAdv (d := d) hk n
      have hle : (1 / 2 ^ (n + 2) : ℝ≥0) ≤ 1 / 4 := by
        rw [show (4 : ℝ≥0) = 2 ^ 2 by norm_num]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have h34 : (3 / 4 : ℝ≥0) ≤ 1 - 1 / 2 ^ (n + 2) := by
        have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by
          rw [← NNReal.coe_le_coe]
          norm_num
        rw [← NNReal.coe_le_coe, NNReal.coe_sub (hle.trans h14)]
        have hle' : ((1 / 2 ^ (n + 2) : ℝ≥0) : ℝ) ≤ (1 / 4 : ℝ) := by exact_mod_cast hle
        rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat, NNReal.coe_one,
          show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
        exact sub_le_sub_left hle' 1
      exact h34.trans hge
  exact not_negligible_const (by norm_num : (3 / 4 : ℝ≥0) ≠ 0) hneg

/-! ### 3. Zero-advantage check for `partialStateOneAdv` on the validated scheme -/

/-- Uniform strict-PPT distinguisher for `1`-bit challenges that tests whether `finalState = 1`
and attempts to recover `m[0] = ctBits[0] ^^ mask[0]`, outputting `false` otherwise. -/
@[expose] def partialStateOneAdv : WordAdversary where
  choose := fun _ _ => pure { msg₀ := [false], msg₁ := [true], state := [] }
  guess := fun _ _ ct =>
    let rest := dropDelimited ct
    let finalState := ofBits (undelimit rest)
    pure (if finalState == 1 then
      (dropDelimited rest).headD false ^^ (undelimit ct).headD false
    else false)

/-- `partialStateOneAdv` is uniform strict PPT. -/
theorem isPPT_partialStateOneAdv : partialStateOneAdv.IsPPT where
  choose := (ComputableInPolyTime.const _).isPPTOn
  guess := by
    have := ComputableInPolyTime.bitsToNat
    ppt [partialStateOneAdv]

private theorem partialStateOne_guess_eq_false (d : BlumDesc) (n : ℕ) (m ct : List Bool)
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat d.modulus) m)).support) :
    (let rest := dropDelimited ct
     let finalState := ofBits (undelimit rest)
     if finalState == 1 then
       (dropDelimited rest).headD false ^^ (undelimit ct).headD false
     else false) = false := by
  by_cases hne : ct = []
  · subst hne
    decide
  · obtain ⟨r, mask, _, _, hsq, _, _, hct_eq⟩ := exists_of_mem_support_encrypt hct hne
    have hfinal_ne := bgStream_fst_ne_one ⟨⟨d.hp, d.hp3⟩, ⟨d.hq, d.hq3⟩, d.hpq⟩ mask hsq m
    rw [hct_eq]
    simp only [dropDelimited_encProd, undelimit_encProd, ofBits_encNat, encBits_apply]
    simp [beq_false_of_ne hfinal_ne]

/-- On the `bit = false` challenge (`m = [false]`), `partialStateOneAdv` always outputs `false`. -/
theorem eval_gameOn_partialStateOneAdv_false (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 1) (keyGen gen) encrypt partialStateOneAdv false n) =
      PMF.pure false := by
  refine Game.succProbability_eq_zero_iff.mp <|
    Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [gameOn, keyGen, partialStateOneAdv, validMessages, List.length_singleton,
    and_self, decide_true] with ⟨_, ⟨d, _, rfl⟩, ct, hct, rfl⟩
  exact partialStateOne_guess_eq_false d n [false] ct hct

/-- On the `bit = true` challenge (`m = [true]`), `partialStateOneAdv` always outputs `false`
because validated `encrypt` never emits `finalState = 1`. -/
theorem eval_gameOn_partialStateOneAdv_true (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages 1) (keyGen gen) encrypt partialStateOneAdv true n) =
      PMF.pure false := by
  refine Game.succProbability_eq_zero_iff.mp <|
    Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [gameOn, keyGen, partialStateOneAdv, validMessages, List.length_singleton,
    and_self, decide_true] with ⟨_, ⟨d, _, rfl⟩, ct, hct, rfl⟩
  exact partialStateOne_guess_eq_false d n [true] ct hct

/-- **Zero advantage for `partialStateOneAdv` on the validated scheme:** `finalState = 1` never
occurs in the support of `encrypt`, so `partialStateOneAdv` has IND-CPA advantage `0`. -/
theorem advantage_gameOn_partialStateOneAdv (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    Encryption.advantage (gameOn (validMessages 1) (keyGen gen) encrypt partialStateOneAdv) n =
      0 := by
  rw [Encryption.advantage, eval_gameOn_partialStateOneAdv_false,
    eval_gameOn_partialStateOneAdv_true, Game.advantage_self]

end Cslib.Crypto.BlumGoldwasser
