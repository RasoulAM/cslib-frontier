/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BlumGoldwasser.HardCore
public import CslibFrontier.Crypto.Computational.Encryption.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.UniformRelabel

/-!
# Fixed-length IND-CPA step for the Goldreich–Levin Blum–Goldwasser variant

Intermediate step toward #5293 (not Blum–Goldwasser 1984 LSB or arbitrary polynomial-length
`WordINDCPA` security): this module proves that the word-level Goldreich–Levin inner-product mask
variant of Blum–Goldwasser public-key encryption
(`CslibFrontier/Crypto/Computational/BlumGoldwasser/Scheme.lean`) satisfies
`Encryption.INDCPAOn (validMessages k)` for any fixed constant message length `k : ℕ` independent
of the security parameter `n`, directly under the existing standard `Cslib.Crypto.RabinOneWay`,
`Cslib.Crypto.FactoringHard`, and `Cslib.Crypto.QuadraticResiduosityHard` assumptions.

## Proof structure

Fix a message length `k : ℕ`, an admissible uniform strict-PPT word adversary `A`, and a challenge
bit `bit : Bool`.

1. **Statistical switch to uniform quadratic residues** (`advantage_gameOn_hybridZero_le`): in
   `Encryption.gameOn (validMessages k) (keyGen gen) encrypt A bit n`, replacing the capped
   block-rejection draws `seed? ← sampleSeed n N` and `mask? ← sampleMask n |N|` with a uniform
   quadratic residue `s ← uniformQR d` and uniform `|N|`-bit mask changes advantage by at most
   `5 / 2 ^ n` (`closeTo_sampleSeed_uniformUnits`, `closeTo_sampleMask_uniformList`, and
   `uniform_units_map_sq`).
2. **Bit-by-bit hybrid sequence** (`hybridGame k i`, `0 ≤ i ≤ k`): hybrid `i` replaces the first
   `i` ciphertext bits by independent uniform random bits and encrypts the remaining `k - i` bits
   `m.drop i` with `bgStream` starting from a uniform quadratic residue `s ← uniformQR d`.
3. **Adjacent hybrid step = Rabin parity prediction** (`advantage_hybrid_step_eq`): for each
   `i < k`, the uniform strict-PPT predictor `bgStepPredictor k i A bit` samples `trial ← Bool`,
   embeds the Rabin challenge `(N, y, mask)` at position `i` with masked bit `m[i] ^^ trial` and
   suffix `bgStream N mask y (m.drop (i + 1))`, and returns `if guess then trial else !trial`.
   Because squaring permutes `quadResidueSet d.p d.q` (`uniformQR_map_sq`), re-indexing `trial`
   against the hidden parity `p = listDot mask s.bits` yields exact equality
   `Game.advantage (hybridGame k i ...) (hybridGame k (i + 1) ...) =`
   `Game.guessingAdvantage (rabinParityGame ...)`, which is negligible by
   `RabinOneWay.negligible_rabinParityGame`.
4. **Top hybrid independence** (`hybridGame_top_eq_bgIdealPadGame`): at `i = k`, `m.drop k = []` for
   every valid pair `(m₀, m₁)`, so `hybridGame k k` coincides with the ideal one-time-pad game
   `bgIdealPadGame` independent of the challenge bit.

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.validMessages`: fixed-length (`k`-bit) challenge-pair admissibility.
* `Cslib.Crypto.BlumGoldwasser.bgStepPredictor`: the uniform strict-PPT Rabin parity predictor
  for hybrid step `i`.
* `Cslib.Crypto.BlumGoldwasser.bgIdealPadGame`: ideal one-time-pad game for the fixed-length
  (`k`-bit) Goldreich–Levin Blum–Goldwasser variant.

## Main results

* `Cslib.Crypto.BlumGoldwasser.isPPTOn_bgStepPredictor`: uniform strict-PPT certificate for
  `bgStepPredictor`.
* `Cslib.Crypto.BlumGoldwasser.eval_gameOn_blumGoldwasser`: explicit evaluation of
  `gameOn (validMessages k) (keyGen gen) encrypt`.
* `Cslib.Crypto.BlumGoldwasser.advantage_gameOn_bgIdealPadGame_le`: concrete single-side bound from
  the real game to `bgIdealPadGame` for fixed-length (`k`-bit) Goldreich–Levin Blum–Goldwasser
  encryption.
* `Cslib.Crypto.BlumGoldwasser.advantage_blumGoldwasser_le`: concrete IND-CPA advantage bound
  for fixed-length (`k`-bit) Goldreich–Levin Blum–Goldwasser encryption in terms of
  `bgStepPredictor`.
* `Cslib.Crypto.BlumGoldwasser.RabinOneWay.indcpaOn_blumGoldwasserGL_fixedLen`: intermediate step
  toward #5293 showing that `RabinOneWay` implies fixed-length (`k`-bit)
  `Encryption.INDCPAOn (validMessages k) encBits (keyGen gen) encrypt` for the Goldreich–Levin
  inner-product mask variant.
* `Cslib.Crypto.BlumGoldwasser.FactoringHard.indcpaOn_blumGoldwasserGL_fixedLen`: intermediate step
  toward #5293 showing that `FactoringHard` implies fixed-length (`k`-bit) `INDCPAOn` security for
  the Goldreich–Levin inner-product mask variant.
* `Cslib.Crypto.BlumGoldwasser.QuadraticResiduosityHard.indcpaOn_blumGoldwasserGL_fixedLen`:
  intermediate step toward #5293 showing that `QuadraticResiduosityHard` implies fixed-length
  (`k`-bit) `INDCPAOn` security for the Goldreich–Levin inner-product mask variant.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
  (inner-product hard-core bit used in each hybrid step).
* Step toward #5293, after M. Blum and S. Goldwasser, *An Efficient Probabilistic Public-Key
  Encryption Scheme Which Hides All Partial Information*, CRYPTO 1984 (Goldreich–Levin
  inner-product mask variant at fixed constant message length `k : ℕ`, rather than
  Blum–Goldwasser's LSB extraction or arbitrary polynomial-length `WordINDCPA`).
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-- Admissible challenge pairs of fixed length `k`: both messages have length `k`. -/
@[expose] def validMessages (k : ℕ) (_n : ℕ) (_pk : List Bool) (m₀ m₁ : List Bool) : Bool :=
  decide (m₀.length = k ∧ m₁.length = k)

/-- The Rabin parity predictor at hybrid step `i` for a `k`-bit message: given `(N, y, mask)`, run
`adversary.choose` on `pk = N`, sample a random trial bit `trial` and `i` uniform prefix bits,
encrypt the suffix `m.drop (i + 1)` from state `y`, place `m[i] ^^ trial` at position `i`, run
`adversary.guess`, and output `if guess then trial else !trial` (or `!trial` if invalid). -/
noncomputable def bgStepPredictor (k i : ℕ) (adversary : WordAdversary) (bit : Bool)
    (n : ℕ) : (ℕ × ℕ) × List Bool → ProbComp Bool
  | ((N, y), mask) => do
    let choice ← adversary.choose n (encNat N)
    let trial ← ProbComp.uniform Bool
    if validMessages k n (encNat N) choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let prefixBits ← BitString.sampleList i
      let res := bgStream N mask y (m.drop (i + 1))
      let ctBits := prefixBits ++ ((m.getD i false ^^ trial) :: res.2)
      let guess ← adversary.guess n choice.state
        (encProd encBits (encProd encNat encBits) (mask, res.1, ctBits))
      return if guess then trial else !trial
    else
      return !trial

attribute [local fun_prop] computableInPolyTime_bgStream

/-- `bgStepPredictor` is uniform strict PPT whenever `adversary` is. -/
theorem isPPTOn_bgStepPredictor (k i : ℕ) {adversary : WordAdversary}
    (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn encRabinPredictorInput encBool
      (fun input => bgStepPredictor k i adversary bit input.1 input.2) := by
  ppt [bgStepPredictor, validMessages]

/-! ### Hybrid games -/

/-- Hybrid game `i` (`0 ≤ i ≤ k`): the first `i` ciphertext bits are uniform random bits
independent of the message, while the remaining bits `m.drop i` are produced by `bgStream` starting
from a uniform quadratic residue `s ← uniformQR d`. -/
private noncomputable def hybridGame (k i : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun d =>
    (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
      if validMessages k n (encNat d.modulus) choice.msg₀ choice.msg₁ then
        let m := if bit then choice.msg₁ else choice.msg₀
        (uniformQR d).bind fun s =>
          (BitString.uniformList d.modulus.bits.length).bind fun mask =>
            (BitString.uniformList i).bind fun prefixBits =>
              let res := bgStream d.modulus mask (s : ZMod d.modulus).val (m.drop i)
              ProbComp.eval (adversary.guess n choice.state
                (encProd encBits (encProd encNat encBits) (mask, res.1, prefixBits ++ res.2)))
      else
        PMF.pure false

/-- Explicit evaluation of `gameOn (validMessages k) (keyGen gen) encrypt`. -/
theorem eval_gameOn_blumGoldwasser (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary bit n) =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
          if validMessages k n (encNat d.modulus) choice.msg₀ choice.msg₁
          then
            let m := if bit then choice.msg₁ else choice.msg₀
            (ProbComp.eval (sampleSeed n d.modulus)).bind fun seed? =>
              (ProbComp.eval (sampleMask n d.modulus.bits.length)).bind fun mask? =>
                match seed? with
                | none => ProbComp.eval (adversary.guess n choice.state [])
                | some s₀ =>
                  match mask? with
                  | none => ProbComp.eval (adversary.guess n choice.state [])
                  | some mask =>
                    let res := bgStream d.modulus mask (powMod d.modulus s₀ 2) m
                    ProbComp.eval (adversary.guess n choice.state
                      (encProd encBits (encProd encNat encBits) (mask, res.1, res.2)))
          else
            PMF.pure false := by
  rw [eval_gameOn]
  simp only [keyGen, rhl_inline]
  peel_binds d choice
  by_cases hval : validMessages k n (encNat d.modulus) choice.msg₀
      choice.msg₁ = true
  · simp only [hval, ↓reduceIte, encrypt, isValidBlumPublicKey_encNat_modulus, ofBits_encNat,
      rhl_inline]
    rw [encNat_apply]
    peel_binds seed? mask?
    cases seed? <;> cases mask? <;> simp
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]

/-- Step `0` of the hybrid sequence is within `5 / 2 ^ n` of the real IND-CPA game. -/
private theorem advantage_gameOn_hybridZero_le (k : ℕ) (gen : ℕ → ProbComp BlumDesc) {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary) (bit : Bool) :
    Game.advantage (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary bit n))
      (hybridGame k 0 gen adversary bit n) ≤ 5 / 2 ^ n := by
  rw [eval_gameOn, hybridGame]
  simp only [keyGen, rhl_inline]
  peel_binds d choice
  by_cases hval : validMessages k n (encNat d.modulus) choice.msg₀ choice.msg₁ = true
  · simp only [hval, ↓reduceIte, BitString.uniformList_zero, PMF.pure_bind, List.drop_zero,
      List.nil_append, encrypt, isValidBlumPublicKey_encNat_modulus, ofBits_encNat,
      ProbComp.eval_bind]
    rw [encNat_apply]
    have : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
    let W := d.modulus.bits.length
    let m := if bit then choice.msg₁ else choice.msg₀
    have hWn : n ≤ W := (hsize d d_mem).1.trans
      ((Nat.size_le_size (Nat.le_mul_of_pos_right d.p d.hq.pos)).trans_eq
        (Nat.size_eq_bits_len d.modulus).symm)
    have hclose := (closeTo_sampleSeed_uniformUnits d (hsize d d_mem).1 (hsize d d_mem).2).bind
      (g := fun seed? => ((BitString.uniformList W).map some).bind fun mask? =>
        ProbComp.eval (match seed? with | none => pure [] | some s₀ => match mask? with
          | none => pure [] | some mask =>
            let res := bgStream d.modulus mask (powMod d.modulus s₀ 2) m
            pure (encProd encBits (encProd encNat encBits) (mask, res.1, res.2))))
      (fun seed? _ => (closeTo_sampleMask_uniformList W n).bind_left _)
    have hbound : (((1 / 2 ^ (n + 3) + 2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
        ((1 / 2 ^ W : ℝ≥0) : ℝ≥0∞)) ≤ ((5 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
      have hWpow : (1 / 2 ^ W : ℝ≥0) ≤ 1 / 2 ^ n :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) hWn)
      have h25 : (1 / 2 ^ (n + 3) : ℝ≥0) + 2 / 2 ^ n + 1 / 2 ^ n = (25 / 8 : ℝ≥0) / 2 ^ n := by
        rw [pow_add]
        ring
      exact (add_le_add le_rfl hWpow).trans (h25.le.trans (div_le_div_of_nonneg_right
        (NNReal.coe_le_coe.mp (by norm_num)) (by positivity)))
    have hadv := Game.advantage_bind_le_of_closeTo (hclose.mono hbound)
      (fun ct => ProbComp.eval (adversary.guess n choice.state ct))
    refine (congrArg (Game.advantage _) ?_).trans_le hadv
    rw [uniformQR, ← uniform_units_map_sq d.p d.q]
    simp only [rhl_inline, Function.comp_def, powMod_of_ne_zero d.modulus_pos.ne',
      Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, W, m]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

/-- Helper game for hybrid step `i`: like `hybridGame k i`, but bit `i` of the ciphertext is masked
with `if flipped then !p else p` where `p = listDot mask s.bits`. -/
private noncomputable def stepMaskGame (k i : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit flipped : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun d =>
    (uniformQR d).bind fun s =>
      (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
          if validMessages k n (encNat d.modulus) choice.msg₀ choice.msg₁
          then
            let m := if bit then choice.msg₁ else choice.msg₀
            let p := listDot mask (s : ZMod d.modulus).val.bits
            let padBit := if flipped then !p else p
            (BitString.uniformList i).bind fun prefixBits =>
              let res := bgStream d.modulus mask
                ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val (m.drop (i + 1))
              ProbComp.eval (adversary.guess n choice.state
                (encProd encBits (encProd encNat encBits)
                  (mask, res.1, prefixBits ++ ((m.getD i false ^^ padBit) :: res.2))))
          else
            PMF.pure false

/-- Commuting an independent adversary choice past `uniformQR d` and `uniformList |N|` under a
validity guard. -/
private theorem bind_choose_comm_qr_mask {α : Type*} (μ : PMF α) (d : BlumDesc) (cond : α → Bool)
    (K : α → (ZMod d.modulus)ˣ → List Bool → Game) :
    (μ.bind fun a => if cond a then
        (uniformQR d).bind fun s => (BitString.uniformList d.modulus.bits.length).bind fun mask =>
          K a s mask
      else PMF.pure false) =
      (uniformQR d).bind fun s => (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        μ.bind fun a => if cond a then K a s mask else PMF.pure false := by
  rhl_swap right a to_front
  refine congrArg (PMF.bind μ) (funext fun a => ?_)
  cases cond a <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- `hybridGame k i` coincides with `stepMaskGame k i ... false` whenever `i < k`. -/
private theorem hybridGame_eq_stepMaskGame_false {k i : ℕ} (hi : i < k)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    hybridGame k i gen adversary bit n = stepMaskGame k i gen adversary bit false n := by
  unfold hybridGame stepMaskGame
  peel_binds d
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  rw [bind_choose_comm_qr_mask]
  peel_binds s mask choice
  by_cases hval : validMessages k n (encNat d.modulus) choice.msg₀
      choice.msg₁ = true
  · simp only [hval, ↓reduceIte, Bool.false_eq_true]
    simp only [validMessages, decide_eq_true_eq] at hval
    have hmlen : (if bit then choice.msg₁ else choice.msg₀).length = k := by
      cases bit <;> simp [hval]
    have hdrop : (if bit then choice.msg₁ else choice.msg₀).drop i =
        (if bit then choice.msg₁ else choice.msg₀).getD i false ::
          (if bit then choice.msg₁ else choice.msg₀).drop (i + 1) := by
      have hlt : i < (if bit then choice.msg₁ else choice.msg₀).length :=
        hmlen ▸ hi
      rw [List.drop_eq_getElem_cons hlt]
      simp [List.getD_eq_getElem?_getD, hlt]
    have hsq : powMod d.modulus (s : ZMod d.modulus).val 2 =
        ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val := by
      rw [powMod_of_ne_zero d.modulus_pos.ne', Units.val_pow_eq_pow_val, ← ZMod.val_natCast,
        Nat.cast_pow, ZMod.natCast_zmod_val]
    congr 1 with prefixBits : 1
    simp only [hdrop, bgStream_cons, hsq]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]

/-- `hybridGame k (i + 1)` is the uniform average of `stepMaskGame ... false` and `... true`. -/
private theorem hybridGame_succ_eq_uniform_stepMaskGame (k i : ℕ)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    hybridGame k (i + 1) gen adversary bit n =
      (PMF.uniformOfFintype Bool).bind fun flipped =>
        stepMaskGame k i gen adversary bit flipped n := by
  unfold hybridGame stepMaskGame
  peel_binds d
  rw [bind_choose_comm_qr_mask]
  conv_lhs => rw [← uniformQR_map_sq d, PMF.bind_map]
  peel_binds s
  dsimp only [Function.comp_def]
  peel_binds mask choice
  by_cases hval : validMessages k n (encNat d.modulus) choice.msg₀
      choice.msg₁ = true
  · simp only [hval, ↓reduceIte]
    simp only [BitString.uniformList_snoc, rhl_inline]
    rhl_swap left x to_front
    let m := if bit then choice.msg₁ else choice.msg₀
    let p := listDot mask (s : ZMod d.modulus).val.bits
    symm
    relabel_uniform (fun flipped => m.getD i false ^^ (if flipped then !p else p)) with flipped
    · intro x y h
      cases x <;> cases y <;> cases m.getD i false <;> cases p <;> simp_all
    · simp only [List.append_assoc, List.singleton_append]
      rfl
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- `rabinParityGame` on `bgStepPredictor` equals the hidden-bit game on `stepMaskGame`. -/
private theorem rabinParityGame_bgStepPredictor_eq (k i : ℕ)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    rabinParityGame (fun m => ProbComp.eval (gen m)) (bgStepPredictor k i adversary bit) n =
      (PMF.uniformOfFintype Bool).bind fun eq =>
        (stepMaskGame k i gen adversary bit (!eq) n).map fun guess => guess == eq := by
  unfold rabinParityGame bgStepPredictor stepMaskGame
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
  peel_binds d s mask choice
  let p := listDot mask (s : ZMod d.modulus).val.bits
  relabel_uniform ← (fun eq => if !eq then !p else p) with eq
  by_cases hval : validMessages k n (encNat d.modulus) choice.msg₀
      choice.msg₁ = true
  · simp only [hval, ↓reduceIte, BitString.eval_sampleList, rhl_inline]
    peel_binds prefixBits guess
    change PMF.pure ((if guess = true then if (!eq) = true then !p else p else
        !(if (!eq) = true then !p else p)) == p) = PMF.pure (guess == eq)
    congr 1
    cases eq <;> cases p <;> cases guess <;> rfl
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    change PMF.pure ((!(if (!eq) = true then !p else p)) == p) = PMF.pure (false == eq)
    congr 1
    cases eq <;> cases p <;> rfl

/-- Exact equality between adjacent hybrid advantage and parity-prediction guessing advantage. -/
private theorem advantage_hybrid_step_eq {k i : ℕ} (hi : i < k)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    Game.advantage (hybridGame k i gen adversary bit n)
      (hybridGame k (i + 1) gen adversary bit n) =
      Game.guessingAdvantage
        (rabinParityGame (fun m => ProbComp.eval (gen m))
          (bgStepPredictor k i adversary bit) n) := by
  let g : Bool → Game := fun eq => stepMaskGame k i gen adversary bit (!eq) n
  have h0 : hybridGame k i gen adversary bit n = g true := by
    simpa [g] using hybridGame_eq_stepMaskGame_false hi gen adversary bit n
  have h1 : (Game.succProbability (hybridGame k (i + 1) gen adversary bit n) : ℝ) =
      ((Game.succProbability (g true) : ℝ) + Game.succProbability (g false)) / 2 := by
    rw [hybridGame_succ_eq_uniform_stepMaskGame, Game.succProbability_uniform]
    simp [g, add_comm]
  have hpar : (Game.succProbability
      (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor k i adversary bit) n) : ℝ) =
      (1 - (Game.succProbability (g false) : ℝ) + Game.succProbability (g true)) / 2 := by
    rw [rabinParityGame_bgStepPredictor_eq]
    exact Game.succProbability_uniform_bool_beq g
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_guessingAdvantage, h0, h1, hpar]
  congr 1
  ring

/-! ### Concrete Blum–Goldwasser ideal-pad and IND-CPA advantage bounds -/

/-- **Ideal one-time-pad game** for `k`-bit Blum–Goldwasser encryption: draws `d ← gen n`, lets
`adversary.choose` pick a pair `(m₀, m₁)`, and if `validMessages k` holds, feeds `adversary.guess`
a fresh mask `mask`, fresh uniform quadratic residue `s`, and `k` uniform pad bits independent of
the challenge bit. -/
@[expose] noncomputable def bgIdealPadGame (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun d =>
    (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
      if validMessages k n (encNat d.modulus) choice.msg₀ choice.msg₁ then
        (uniformQR d).bind fun s =>
          (BitString.uniformList d.modulus.bits.length).bind fun mask =>
            (BitString.uniformList k).bind fun padBits =>
              ProbComp.eval (adversary.guess n choice.state
                (encProd encBits (encProd encNat encBits)
                  (mask, (s : ZMod d.modulus).val, padBits)))
      else
        PMF.pure false

private theorem hybridGame_top_eq_bgIdealPadGame (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    hybridGame k k gen adversary bit n = bgIdealPadGame k gen adversary n := by
  unfold hybridGame bgIdealPadGame
  peel_binds d choice
  by_cases hval : validMessages k n (encNat d.modulus) choice.msg₀
      choice.msg₁ = true
  · simp only [hval, ↓reduceIte]
    have hmlen : (if bit then choice.msg₁ else choice.msg₀).length = k := by
      simp only [validMessages, decide_eq_true_eq] at hval
      cases bit <;> simp [hval]
    simp only [List.drop_eq_nil_iff.mpr hmlen.le, bgStream_nil, List.append_nil]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]

/-- **Concrete single-side ideal-pad bound** for fixed-length (`k`-bit) Goldreich–Levin
Blum–Goldwasser encryption: for any key generator `gen` whose support at security parameter `n` has
`n`-bit primes and any `WordAdversary`, the distance from `gameOn (validMessages k) (keyGen gen)
encrypt` (at bit `bit`) to `bgIdealPadGame` at parameter `n` is at most `5 / 2 ^ n` plus the sum of
the `k` Rabin parity-prediction guessing advantages of `bgStepPredictor k i adversary bit`. -/
theorem advantage_gameOn_bgIdealPadGame_le (k : ℕ) (gen : ℕ → ProbComp BlumDesc) {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary) (bit : Bool) :
    Game.advantage
      (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary bit n))
      (bgIdealPadGame k gen adversary n) ≤
      5 / 2 ^ n + ∑ i : Fin k, Game.guessingAdvantage
        (rabinParityGame (fun m => ProbComp.eval (gen m))
          (bgStepPredictor k i.val adversary bit) n) := by
  rw [← hybridGame_top_eq_bgIdealPadGame k gen adversary bit n]
  refine (Game.advantage_triangle _ (hybridGame k 0 gen adversary bit n) _).trans
    (add_le_add (advantage_gameOn_hybridZero_le k gen hsize adversary bit) ?_)
  hybrid_step using fun i => (advantage_hybrid_step_eq i.isLt gen adversary bit n).le

/-- **Concrete IND-CPA advantage bound** for fixed-length (`k`-bit) Goldreich–Levin
Blum–Goldwasser encryption: for any key generator `gen` whose support at security parameter `n` has
`n`-bit primes and any `WordAdversary`, the IND-CPA distinguishing advantage of `adversary` against
`k`-bit encryption at `n` is at most `10 / 2 ^ n` plus the sum over `(b, i) : Bool × Fin k` of
the Rabin parity-prediction advantages of `bgStepPredictor k i adversary b`. -/
theorem advantage_blumGoldwasser_le (k : ℕ) (gen : ℕ → ProbComp BlumDesc) {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary) :
    Encryption.advantage (gameOn (validMessages k) (keyGen gen) encrypt adversary) n ≤
      10 / 2 ^ n + ∑ b : Bool, ∑ i : Fin k, Game.guessingAdvantage
        (rabinParityGame (fun m => ProbComp.eval (gen m))
          (bgStepPredictor k i.val adversary b) n) := by
  have h0 := advantage_gameOn_bgIdealPadGame_le k gen hsize adversary false
  have h1 := advantage_gameOn_bgIdealPadGame_le k gen hsize adversary true
  have htri : Encryption.advantage (gameOn (validMessages k) (keyGen gen) encrypt adversary) n ≤
      Game.advantage
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary false n))
        (bgIdealPadGame k gen adversary n) +
      Game.advantage
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary true n))
        (bgIdealPadGame k gen adversary n) := by
    rw [Encryption.advantage]
    game_trans [bgIdealPadGame k gen adversary n] using [le_rfl, le_rfl]
  refine htri.trans ((add_le_add h0 h1).trans_eq ?_)
  rw [Fintype.sum_bool]
  ring

/-! ### Fixed-length IND-CPA theorems for the Goldreich–Levin variant -/

/-- Intermediate step toward #5293 (not Blum–Goldwasser 1984 LSB or arbitrary polynomial-length
`WordINDCPA` security): fixed-length (`k`-bit) `Encryption.INDCPAOn` security for the
Goldreich–Levin inner-product mask variant of Blum–Goldwasser encryption under `RabinOneWay`.
Each pad bit is extracted via `listDot mask s.bits` using a public `|N|`-bit mask carried in the
ciphertext (after [GoldreichLevin1989]) rather than Blum–Goldwasser's least-significant-bit
extraction, and `INDCPAOn (validMessages k)` fixes a constant message length `k : ℕ` independent
of the security parameter `n`. Security holds against all uniform strict-PPT word adversaries
(`WordAdversary.IsPPT`). The prime-size guard `hsize` (`n ≤ d.p.size ∧ n ≤ d.q.size`) ensures
that the capped block-rejection seed and mask samplers (`sampleSeed`, `sampleMask`) lie within
`5 / 2 ^ n` statistical distance of a uniform quadratic residue and uniform `|N|`-bit mask (and
that the Rabin challenge law lies within `5 / 2 ^ n` of uniform quadratic residues). -/
theorem RabinOneWay.indcpaOn_blumGoldwasserGL_fixedLen (k : ℕ) {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hRabin : RabinOneWay fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt := by
  intro adversary hA
  have _ : Negligible fun n : ℕ => (10 : ℝ≥0) * 2⁻¹ ^ n := by
    simpa only [Nat.cast_ofNat, div_eq_mul_inv, inv_pow] using
      negligible_const_div_two_pow 10
  have _ : Negligible fun n => ∑ b : Bool, ∑ i : Fin k, Game.guessingAdvantage
      (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor k i.val adversary b) n) := by
    refine (Negligible.sum Finset.univ fun b _ => ?_).congr'
      (Filter.Eventually.of_forall fun n => Finset.sum_apply n Finset.univ _)
    refine (Negligible.sum Finset.univ fun i _ => ?_).congr'
      (Filter.Eventually.of_forall fun n => Finset.sum_apply n Finset.univ _)
    exact RabinOneWay.negligible_rabinParityGame hsize hRabin
      (isPPTOn_bgStepPredictor k i.val hA b)
  negligible using fun n => advantage_blumGoldwasser_le k gen (hsize n) adversary

/-- Intermediate step toward #5293 (not Blum–Goldwasser 1984 LSB or arbitrary polynomial-length
`WordINDCPA` security): fixed-length (`k`-bit) `Encryption.INDCPAOn` security for the
Goldreich–Levin inner-product mask variant of Blum–Goldwasser encryption under `FactoringHard`.
Each pad bit is extracted via `listDot mask s.bits` using a public `|N|`-bit mask carried in the
ciphertext (after [GoldreichLevin1989]) rather than Blum–Goldwasser's least-significant-bit
extraction, and `INDCPAOn (validMessages k)` fixes a constant message length `k : ℕ` independent
of the security parameter `n`. Security holds against all uniform strict-PPT word adversaries
(`WordAdversary.IsPPT`), via `rabinOneWay_of_factoringHard`. The prime-size guard `hsize`
(`n ≤ d.p.size ∧ n ≤ d.q.size`) ensures that the capped block-rejection seed and mask samplers
(`sampleSeed`, `sampleMask`) lie within `5 / 2 ^ n` statistical distance of a uniform quadratic
residue and uniform `|N|`-bit mask (and of the Rabin challenge law). -/
theorem FactoringHard.indcpaOn_blumGoldwasserGL_fixedLen (k : ℕ) {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hFac : FactoringHard fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt :=
  RabinOneWay.indcpaOn_blumGoldwasserGL_fixedLen k hsize (rabinOneWay_of_factoringHard hFac)

/-- Intermediate step toward #5293 (not Blum–Goldwasser 1984 LSB or arbitrary polynomial-length
`WordINDCPA` security): fixed-length (`k`-bit) `Encryption.INDCPAOn` security for the
Goldreich–Levin inner-product mask variant of Blum–Goldwasser encryption under
`QuadraticResiduosityHard`. Each pad bit is extracted via `listDot mask s.bits` using a public
`|N|`-bit mask carried in the ciphertext (after [GoldreichLevin1989]) rather than
Blum–Goldwasser's least-significant-bit extraction, and `INDCPAOn (validMessages k)` fixes a
constant message length `k : ℕ` independent of the security parameter `n`. Security holds against
all uniform strict-PPT word adversaries (`WordAdversary.IsPPT`), via
`QuadraticResiduosityHard.factoringHard` for any Blum-modulus generator `gen` whose modulus
distribution matches `setup` (`hmod`). The prime-size guard `hsize`
(`n ≤ d.p.size ∧ n ≤ d.q.size`) ensures that the capped block-rejection seed and mask samplers
(`sampleSeed`, `sampleMask`) lie within `5 / 2 ^ n` statistical distance of a uniform quadratic
residue and uniform `|N|`-bit mask (and of the Rabin challenge law). -/
theorem QuadraticResiduosityHard.indcpaOn_blumGoldwasserGL_fixedLen (k : ℕ)
    {setup : ℕ → PMF ModulusDesc} {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard setup)
    (hmod : ∀ n, (setup n).map ModulusDesc.modulus = (ProbComp.eval (gen n)).map BlumDesc.modulus) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt :=
  FactoringHard.indcpaOn_blumGoldwasserGL_fixedLen k hsize (hQR.factoringHard hmod)

end Cslib.Crypto.BlumGoldwasser
