/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Parameters
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Serialized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Probability.BitString.SubsetSum.Matrix
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap

/-!
# Statistical hiding, IND-CPA security, and logarithmic-depth GSW parameters

This module proves unconditional statistical hiding of GSW ciphertexts under a uniform public
matrix, reduces single-challenge IND-CPA security of the actual serialized GSW algorithms to
exact decision LWE for their centered-binomial error law, defines the logarithmic-depth parameter
family `DepthParameters` (`t = 1 + clog 2 (λ + 2)`, `w = 16384 * t^2`, `N = (n + 1) * w`,
`m = N + 2λ`, `L = 512 * t`), and instantiates IND-CPA security for both `Parameters` and
`DepthParameters`.

Every runtime premise concerns the actual serialized program on its complete input. Because
`LWE.keyGenSerialized` clamps the degenerate all-zero public word via `LWE.clampPublicWord` and
`encryptSerialized` rejects malformed or all-zero public words with `[]`, `lweDistinguisher`
pre-composes `Encryption.keyDistinguisher` with `LWE.clampPublicWord` so concrete and asymptotic
single-challenge IND-CPA reductions remain exact. This is
ordinary single-challenge public-key security against uniform classical strict PPT adversaries;
it does not establish circular security, a quantum worst-case lattice reduction, or
bootstrappability.

## Main definitions

* `Cslib.Crypto.Homomorphic.GSW.uniformPublicGame`, `Cslib.Crypto.Homomorphic.GSW.idealGame`:
  adaptive two-stage uniform-public-matrix experiment and its message-independent ideal game.
* `Cslib.Crypto.Homomorphic.GSW.hidingError`, `Cslib.Crypto.Homomorphic.GSW.lweDistinguisher`:
  explicit statistical hiding error and uniform hidden-bit decision-LWE reduction.
* `Cslib.Crypto.Homomorphic.GSW.DepthParameters.logSize`, `.width`, `.rows`, `.samples`,
  `.depthBudget`, `.modulus`: the logarithmic-depth numerical parameter family.

## Main results

* `Cslib.Crypto.Homomorphic.GSW.dist_uniformPublicGame_ideal_le`,
  `Cslib.Crypto.Homomorphic.GSW.uniformPublicGame_advantage_le`: unconditional shared-matrix
  statistical hiding bounds preserving arbitrary adaptive state.
* `Cslib.Crypto.Homomorphic.GSW.advantage_uniformPublicGame_le`,
  `Cslib.Crypto.Homomorphic.GSW.advantage_uniformEnsemble_le`,
  `Cslib.Crypto.Homomorphic.GSW.advantage_game_le`: concrete advantage bounds.
* `Cslib.Crypto.Homomorphic.GSW.indCPA_of_decisionLWE`,
  `Cslib.Crypto.Homomorphic.GSW.Parameters.indCPA`,
  `Cslib.Crypto.Homomorphic.GSW.DepthParameters.indCPA`: asymptotic IND-CPA security under the
  respective exact decision-LWE assumptions.
* `Cslib.Crypto.Homomorphic.GSW.DepthParameters.noise_margin`, `.entropy_margin`,
  `.negligible_statistical_error`, `.polynomiallyBounded_parameters`,
  `.computableInPolyTime_modulus`: numerical margins and uniform native parameter routines.

## References

* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Sections 3.1–3.4]
  [GentrySahaiWaters2013]
-/

/-! ### Statistical hiding under a uniform public matrix -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open Probability Probability.PMF
open scoped _root_.Matrix NNReal

variable {n m w : ℕ}

/-- Adding any fixed modular message shift preserves the decomposed uniform distribution. -/
theorem uniform_decomposeMatrix_add
    (shift : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w))) :
    (PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w)))).map
      (fun U => decomposeMatrix w (shift + U)) =
    (PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w)))).map
      (decomposeMatrix w) := by
  conv_rhs => rw [← PMF.uniformOfFintype_map_add_left shift, PMF.map_comp]
  rfl

variable {State : Type}
  (choose : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) → PMF ((Bool × Bool) × State))
  (guess : State → Ciphertext n w → PMF Bool)

/-- The first stage sees the public matrix before choosing two bits and retaining its state.
The second stage receives that same state and the actual challenge ciphertext. -/
noncomputable def uniformPublicGame (bit : Bool) : PMF Bool := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))
  let choice ← choose A
  let ((m₀, m₁), state) := choice
  let R ← PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)
  guess state (encryptWithCoins A (if bit then m₁ else m₀) R)

/-- The common ideal experiment retains the first-stage state. Its ciphertext no longer depends
on either chosen message. The state type need not be finite. -/
noncomputable def idealGame : PMF Bool := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))
  let choice ← choose A
  let U ← PMF.uniformOfFintype
    (Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w)))
  guess choice.2 ⟨decomposeMatrix w U⟩

private noncomputable def shiftedGuess (bit : Bool)
    (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))
    (M : Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w))) : PMF Bool := do
  let choice ← choose A
  let μ := if bit then choice.1.2 else choice.1.1
  guess choice.2 ⟨decomposeMatrix w ((μ.toNat : ZMod (2 ^ w)) • gadgetMatrix n w + M)⟩

/-- The entire adaptive experiment is close to one common ideal game. No efficiency or finite
state assumption is imposed on either adversarial stage. -/
theorem dist_uniformPublicGame_ideal_le (bit : Bool) :
    dist (uniformPublicGame choose guess bit) (idealGame choose guess) ≤
      ((n + 1) * w : ℕ) * Real.sqrt ((2 : ℝ) ^ (w * (n + 1)) / (2 : ℝ) ^ m) / 2 := by
  have hreal : uniformPublicGame choose guess bit =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)).bind fun R =>
          shiftedGuess choose guess bit A
            (R.map (fun bit => (bit.toNat : ZMod (2 ^ w))) * A) := by
    simp only [pmf_norm, uniformPublicGame, shiftedGuess, encryptWithCoins_eq_decomposeMatrix]
    pmf_swap
  have hideal : idealGame choose guess =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
          fun U => shiftedGuess choose guess bit A U := by
    simp only [pmf_norm, idealGame, shiftedGuess]
    congr 1 with A : 1
    conv_rhs => rw [PMF.bind_comm]
    congr 1 with choice : 1
    have h := congrArg (fun law => law.bind fun M => guess choice.2 ⟨M⟩)
      (uniform_decomposeMatrix_add
        (((if bit then choice.1.2 else choice.1.1).toNat : ZMod (2 ^ w)) • gadgetMatrix n w))
    simpa only [PMF.bind_map, Function.comp_def] using h.symm
  rw [hreal, hideal]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_mul] using
    BitString.SubsetSum.dist_bind_mul_le (q := 2 ^ w) (m := m) (d := n + 1)
      (Rows := Fin (n + 1) × Fin w) (shiftedGuess choose guess bit)

/-- Under a uniform public matrix, arbitrary adaptive message selection and saved state give
acceptance probabilities differing by at most `N * sqrt(2^(w * (n + 1)) / 2^m)`.
This concerns the uniform-matrix world, not the public-key distribution generated from LWE. -/
theorem uniformPublicGame_advantage_le :
    |(uniformPublicGame choose guess false true).toReal -
      (uniformPublicGame choose guess true true).toReal| ≤
      ((n + 1) * w : ℕ) * Real.sqrt ((2 : ℝ) ^ (w * (n + 1)) / (2 : ℝ) ^ m) := by
  have hfalse := dist_uniformPublicGame_ideal_le choose guess false
  have htrue := dist_uniformPublicGame_ideal_le choose guess true
  have htriangle := dist_triangle (uniformPublicGame choose guess false) (idealGame choose guess)
    (uniformPublicGame choose guess true)
  rw [dist_comm (idealGame choose guess)] at htriangle
  have heq := congrArg (fun x : ℝ≥0 => (x : ℝ))
    (Game.advantage_eq_nnDist (uniformPublicGame choose guess false)
      (uniformPublicGame choose guess true))
  simp only [Game.succProbability, coe_nnDist, NNReal.dist_eq,
    ENNReal.coe_toNNReal_eq_toReal] at heq
  rw [heq]
  linarith

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Generated-key IND-CPA security from decision LWE -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- The shared-public-matrix statistical term, with `N = (n + 1) * w` ciphertext rows. -/
noncomputable def hidingError (n m w : ℕ) : ℝ≥0 :=
  ((n + 1) * w : ℕ) * NNReal.sqrt ((2 : ℝ≥0) ^ ((n + 1) * w) / 2 ^ m)

/-- The reduction pre-composes `Encryption.keyDistinguisher` for `encryptSerialized` with
`LWE.clampPublicWord` to match the nonzero-clamped public-key marginal of `LWE.keyGenSerialized`.
Its hidden fair bit is not supplied to either adversary stage. -/
noncomputable def lweDistinguisher (n m w : ℕ → ℕ)
    (adversary : Encryption.Adversary) : Distinguisher :=
  fun security pk =>
    Encryption.keyDistinguisher
      (fun security => encryptSerialized (n security) (m security) (w security))
      adversary security (LWE.clampPublicWord (n security) (m security) (w security) pk)

/-- Efficient parameter functions instantiate the actual reduction's uniform native certificate. -/
theorem isPPT_lweDistinguisher {n m w : ℕ → ℕ} {adversary : Encryption.Adversary}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hadversary : adversary.IsPPT) : IsPPT encBool (lweDistinguisher n m w adversary) := by
  have hkd : IsPPT encBool (Encryption.keyDistinguisher
      (fun security => encryptSerialized (n security) (m security) (w security)) adversary) :=
    Encryption.isPPT_keyDistinguisher (by fun_prop) hadversary
  exact hkd.on.preprocess
    (prepare := fun p : ℕ × List Bool =>
      (p.1, LWE.clampPublicWord (n p.1) (m p.1) (w p.1) p.2))
    (by fun_prop)

/-- The uniform public-matrix hiding game has `ℝ≥0` `Game.advantage` at most `hidingError`. -/
theorem advantage_uniformPublicGame_le {n m w : ℕ} {State : Type}
    (choose : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)) → PMF ((Bool × Bool) × State))
    (guess : State → Ciphertext n w → PMF Bool) :
    Game.advantage
      (uniformPublicGame choose guess false) (uniformPublicGame choose guess true) ≤
        hidingError n m w := by
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage]
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hidingError,
    NNReal.coe_mul, NNReal.coe_natCast, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.mul_comm] using
      uniformPublicGame_advantage_le (n := n) (m := m) (w := w) choose guess

private theorem validPublicWord_eq_false_of_zero {n m w : ℕ} (h : m = 0 ∨ w = 0)
    (pk : List Bool) : LWE.validPublicWord n m w pk = false := by
  have hlen : m * (n + 1) * w = 0 := by
    rcases h with rfl | rfl <;> simp
  unfold LWE.validPublicWord
  rw [hlen]
  cases pk <;> rfl

private theorem advantage_publicKeyGame_eq_zero_of_zero {n m w : ℕ → ℕ}
    (keys : PMF (List Bool)) (adversary : Encryption.Adversary) {security : ℕ}
    (h : m security = 0 ∨ w security = 0) :
    Game.advantage
      (Encryption.publicKeyGame keys
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
      (Encryption.publicKeyGame keys
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) = 0 := by
  have heq : Encryption.publicKeyGame keys
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security =
      Encryption.publicKeyGame keys
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security := by
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte,
      eval_encryptSerialized, validPublicWord_eq_false_of_zero h, Bool.false_eq_true]
  rw [heq, Game.advantage_self]

private noncomputable def matrixFiber {n m w : ℕ} (adversary : Encryption.Adversary)
    (security : ℕ) (bit : Bool) (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) : PMF Bool := do
  let choice ← (ProbComp.eval (adversary.choose security (LWE.serializePublicMatrix A))).map
    fun c => ((c.msg₀, c.msg₁), c.state)
  let ((m₀, m₁), state) := choice
  let R ← PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)
  ProbComp.eval
    (adversary.guess security state
      (serializeCiphertext (encryptWithCoins A (if bit then m₁ else m₀) R)))

private theorem publicKeyGame_pure_serializePublicMatrix_of_ne_zero {n m w : ℕ → ℕ}
    (adversary : Encryption.Adversary) (bit : Bool) (security : ℕ)
    {A : Matrix (Fin (m security)) (Fin (n security + 1)) (ZMod (2 ^ w security))} (hA : A ≠ 0) :
    Encryption.publicKeyGame (PMF.pure (LWE.serializePublicMatrix A))
      (fun k => encryptSerialized (n k) (m k) (w k)) adversary bit security =
        matrixFiber adversary security bit A := by
  simp only [pmf_norm, Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte,
    matrixFiber, eval_encryptSerialized_serializePublicMatrix, hA, encrypt, eval_sampleCoins]

private theorem advantage_matrixFiber_ite_zero_le {n m w : ℕ} (hw : 0 < w)
    (u₀ u₁ : PMF Bool) (adversary : Encryption.Adversary) (security : ℕ) :
    Game.advantage
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
        fun A => if A = 0 then u₀ else matrixFiber adversary security false A)
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w)))).bind
        fun A => if A = 0 then u₁ else matrixFiber adversary security true A) ≤
          hidingError n m w := by
  apply NNReal.coe_le_coe.mp
  refine Game.advantage_uniformOfFintype_bind_ite_le 0 u₀ u₁
    (matrixFiber adversary security false) (matrixFiber adversary security true) fun sign => ?_
  let choose' (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) :
      PMF ((Bool × Bool) × (List Bool ⊕ Unit)) :=
    if A = 0 then PMF.pure ((false, true), Sum.inr ())
    else (ProbComp.eval (adversary.choose security (LWE.serializePublicMatrix A))).map
      fun c => ((c.msg₀, c.msg₁), Sum.inl c.state)
  let guess' : List Bool ⊕ Unit → Ciphertext n w → PMF Bool
    | Sum.inl st, C => ProbComp.eval (adversary.guess security st (serializeCiphertext C))
    | Sum.inr (), C => PMF.pure (if sign then !decrypt 0 C else decrypt 0 C)
  let h (bit : Bool) (A : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) : PMF Bool := do
    let choice ← choose' A
    let ((m₀, m₁), state) := choice
    let R ← PMF.uniformOfFintype (Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)
    guess' state (encryptWithCoins A (if bit then m₁ else m₀) R)
  have hdec (bit : Bool) (R : Matrix (Fin (n + 1) × Fin w) (Fin m) Bool) :
      decrypt (0 : Fin n → ZMod (2 ^ w))
        (encryptWithCoins (0 : Matrix (Fin m) (Fin (n + 1)) (ZMod (2 ^ w))) bit R) = bit := by
    rw [← LWE.publicMatrixInt_zero n m w]
    exact decrypt_encryptWithCoins 0 0 0 bit R hw (fun _ => Nat.zero_le 0) (by simp)
  refine ⟨h false, h true, fun A hA => ?_, ?_, ?_⟩
  · constructor <;> simp only [h, choose', guess', hA, ↓reduceIte, matrixFiber, pmf_norm]
  · simp only [h, choose', guess', ↓reduceIte, pmf_norm, hdec, PMF.bind_const]
    cases sign <;> norm_num
  · exact NNReal.coe_le_coe.mpr (advantage_uniformPublicGame_le choose' guess')

/-- The uniform public-key word gives the typed hiding theorem's full adaptive bound. -/
theorem advantage_uniformEnsemble_le (n m w : ℕ → ℕ)
    (adversary : Encryption.Adversary) (security : ℕ) :
    Game.advantage
      (Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
      (Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) ≤
          hidingError (n security) (m security) (w security) := by
  by_cases h0 : m security = 0 ∨ w security = 0
  · rw [advantage_publicKeyGame_eq_zero_of_zero _ adversary h0]
    exact zero_le
  · obtain ⟨_, hw0⟩ := not_or.mp h0
    have hw : 0 < w security := Nat.pos_of_ne_zero hw0
    let uRej : PMF Bool :=
      (ProbComp.eval (adversary.choose security
        (LWE.serializePublicMatrix
          (0 : Matrix (Fin (m security)) (Fin (n security + 1)) (ZMod (2 ^ w security)))))).bind
        fun c => ProbComp.eval (adversary.guess security c.state [])
    have hgame (bit : Bool) :
        Encryption.publicKeyGame (LWE.uniformEnsemble n m w security)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary bit security =
        (PMF.uniformOfFintype
          (Matrix (Fin (m security)) (Fin (n security + 1)) (ZMod (2 ^ w security)))).bind
          fun A => if A = 0 then uRej else matrixFiber adversary security bit A := by
      simp only [LWE.uniformEnsemble, Encryption.publicKeyGame, Encryption.publicKeyGameOn,
        PMF.monad_bind_eq_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun A => ?_)
      by_cases hA : A = 0
      · subst hA
        simp only [uRej, ↓reduceIte, Function.comp_apply, LWE.serializePublicMatrix,
          eval_encryptSerialized, LWE.validPublicWord_toBinary, ne_eq,
          not_true_eq_false, decide_false, Bool.false_eq_true, pmf_norm]
      · simpa only [hA, ↓reduceIte, Function.comp_apply, LWE.serializePublicMatrix,
          Encryption.publicKeyGame, Encryption.publicKeyGameOn, PMF.monad_bind_eq_bind,
          PMF.pure_bind] using
          publicKeyGame_pure_serializePublicMatrix_of_ne_zero adversary bit security hA
    rw [hgame false, hgame true]
    exact advantage_matrixFiber_ite_zero_le hw uRej uRej adversary security

private theorem advantage_clampedUniformEnsemble_le (n m w : ℕ → ℕ)
    (adversary : Encryption.Adversary) (security : ℕ) :
    Game.advantage
      (Encryption.publicKeyGame
        ((LWE.uniformEnsemble n m w security).map
          (LWE.clampPublicWord (n security) (m security) (w security)))
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
      (Encryption.publicKeyGame
        ((LWE.uniformEnsemble n m w security).map
          (LWE.clampPublicWord (n security) (m security) (w security)))
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) ≤
          hidingError (n security) (m security) (w security) := by
  by_cases h0 : m security = 0 ∨ w security = 0
  · rw [advantage_publicKeyGame_eq_zero_of_zero _ adversary h0]
    exact zero_le
  · obtain ⟨hm0, hw0⟩ := not_or.mp h0
    have hm : 0 < m security := Nat.pos_of_ne_zero hm0
    have hw : 0 < w security := Nat.pos_of_ne_zero hw0
    let F := LWE.clampPublicMatrix (n security) (m security) (w security) 0
    have hgame (bit : Bool) :
        Encryption.publicKeyGame
          ((LWE.uniformEnsemble n m w security).map
            (LWE.clampPublicWord (n security) (m security) (w security)))
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary bit security =
        (PMF.uniformOfFintype
          (Matrix (Fin (m security)) (Fin (n security + 1)) (ZMod (2 ^ w security)))).bind
          fun A => if A = 0 then matrixFiber adversary security bit F
            else matrixFiber adversary security bit A := by
      simp only [LWE.uniformEnsemble, PMF.map_comp, Encryption.publicKeyGame,
        Encryption.publicKeyGameOn, PMF.monad_bind_eq_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun A => ?_)
      have hne := LWE.clampPublicMatrix_ne_zero hm hw A
      have hfib := publicKeyGame_pure_serializePublicMatrix_of_ne_zero
        (n := n) (m := m) (w := w) adversary bit security hne
      simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, PMF.monad_bind_eq_bind,
        PMF.pure_bind, LWE.serializePublicMatrix] at hfib
      simp only [Function.comp_apply, LWE.clampPublicWord_toBinary, hfib]
      by_cases hA : A = 0
      · subst hA
        simp only [↓reduceIte, F]
      · simp only [hA, ↓reduceIte, LWE.clampPublicMatrix]
    rw [hgame false, hgame true]
    exact advantage_matrixFiber_ite_zero_le hw
      (matrixFiber adversary security false F) (matrixFiber adversary security true F)
      adversary security

/-- One uniform reduction bounds actual chosen-message advantage by twice its exact decision-LWE
advantage plus the shared-public-matrix statistical error. No efficiency is needed for this law. -/
theorem advantage_game_le (n m w η : ℕ → ℕ)
    (adversary : Encryption.Adversary) (security : ℕ) :
    Encryption.advantage (Encryption.game (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
      (fun k => encryptSerialized (n k) (m k) (w k)) adversary) security ≤
      2 * Game.advantage
        (distinguishingGame (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) security)
          (lweDistinguisher n m w adversary security))
        (distinguishingGame (LWE.uniformEnsemble n m w security)
          (lweDistinguisher n m w adversary security)) +
            hidingError (n security) (m security) (w security) := by
  rw [Encryption.advantage, Encryption.eval_game_eq_publicKeyGame,
    Encryption.eval_game_eq_publicKeyGame, LWE.eval_keyGenSerialized_publicWord]
  refine (Encryption.advantage_publicKeyGame_le _
    ((LWE.uniformEnsemble n m w security).map
      (LWE.clampPublicWord (n security) (m security) (w security)))
    _ adversary security).trans ?_
  simpa only [distinguishingGame, Game.withSetup, PMF.bind_map, Function.comp_def,
    lweDistinguisher] using
    add_le_add le_rfl (advantage_clampedUniformEnsemble_le n m w adversary security)

open Filter in
/-- The actual encryption scheme is IND-CPA secure under its exact decision-LWE assumption,
provided efficient dimensions have an eventual entropy surplus of twice the security parameter. -/
theorem indCPA_of_decisionLWE {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w (fun k => LWE.noiseLaw (w k) (η k))) :
    Encryption.INDCPA (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
      (fun k => encryptSerialized (n k) (m k) (w k)) := by
  intro adversary hadversary
  have hsource := hLWE.encoded (lweDistinguisher n m w adversary)
    (isPPT_lweDistinguisher hn hm hw hadversary)
  have := negligible_sqrt_pow_two_div_pow_two hmargin
  negligible [hidingError] using advantage_game_le n m w η adversary

/-- The positive-noise parameter family supplies every dimension/runtime/entropy premise.
Only decision LWE for its precise centered-binomial law remains a security assumption. -/
theorem Parameters.indCPA
    (hLWE : DecisionLWE Parameters.dimension Parameters.samples Parameters.width
      (fun k => LWE.noiseLaw (Parameters.width k) (Parameters.noise k))) :
    Encryption.INDCPA
      (fun k => LWE.keyGenSerialized (Parameters.dimension k) (Parameters.samples k)
        (Parameters.width k) (Parameters.noise k))
      (fun k => encryptSerialized (Parameters.dimension k) (Parameters.samples k)
        (Parameters.width k)) :=
  indCPA_of_decisionLWE GSW.Parameters.computableInPolyTime_dimension
    GSW.Parameters.computableInPolyTime_samples GSW.Parameters.computableInPolyTime_width
    (Filter.Eventually.of_forall Parameters.entropy_margin) hLWE

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### GSW parameters with a logarithmic-depth noise margin -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW.DepthParameters

open Parameters (dimension noise)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped NNReal

/-- A positive logarithmic size, at least two even at security parameter zero. -/
def logSize (security : ℕ) : ℕ := 1 + Nat.clog 2 (security + 2)

/-- Binary digits in each modular coordinate. -/
def width (security : ℕ) : ℕ := 16384 * logSize security ^ 2

/-- Ciphertext rows and columns. -/
def rows (security : ℕ) : ℕ := (dimension security + 1) * width security

/-- Public samples and independent source bits in each encryption row. -/
def samples (security : ℕ) : ℕ := rows security + 2 * security

/-- Number of NAND levels covered by the proved noise margin. -/
def depthBudget (security : ℕ) : ℕ := 512 * logSize security

/-- Modulus, represented in binary by the native routine below. -/
def modulus (security : ℕ) : ℕ := 2 ^ width security

/-- The logarithmic size is uniformly bounded away from zero. -/
theorem two_le_logSize (security : ℕ) : 2 ≤ logSize security :=
  Nat.add_le_add_left (Nat.clog_pos Nat.one_lt_two (by omega)) 1

/-- A simple linear majorant for the logarithmic size. -/
theorem logSize_le (security : ℕ) : logSize security ≤ security + 2 :=
  (Nat.add_comm 1 _).trans_le
    (Nat.succ_le_succ (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := security + 1))))

/-- Every parameter has a nonempty modular word. -/
theorem width_pos (security : ℕ) : 0 < width security :=
  Nat.mul_pos (by decide) (Nat.pow_pos (Nat.zero_lt_of_lt (two_le_logSize security)))

/-- The depth budget is positive for every security parameter. -/
theorem depthBudget_pos (security : ℕ) : 0 < depthBudget security :=
  Nat.mul_pos (by decide) (Nat.zero_lt_of_lt (two_le_logSize security))

/-- The number of samples has exactly the required entropy surplus. -/
theorem entropy_margin (security : ℕ) : rows security + 2 * security ≤ samples security := le_rfl

/-- The binary digit width has an explicit quadratic majorant. -/
theorem width_le (security : ℕ) : width security ≤ 16384 * (security + 2) ^ 2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (logSize_le security) 2)

/-- The ciphertext dimension has an explicit cubic majorant. -/
theorem rows_le (security : ℕ) : rows security ≤ 16384 * (security + 2) ^ 3 := by
  calc
    rows security ≤ (security + 2) * (16384 * (security + 2) ^ 2) :=
      Nat.mul_le_mul_left _ (width_le security)
    _ = _ := by ring

/-- The public sample count has an explicit cubic majorant. -/
theorem samples_le (security : ℕ) : samples security ≤ 16386 * (security + 2) ^ 3 := by
  have h := rows_le security
  have hpow : security + 2 ≤ (security + 2) ^ 3 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ security + 2) (by decide : 1 ≤ 3)
  unfold samples
  nlinarith

/-- The logarithmic budget also has a linear majorant. -/
theorem depthBudget_le (security : ℕ) : depthBudget security ≤ 512 * (security + 2) :=
  Nat.mul_le_mul_left _ (logSize_le security)

private theorem sizes_le_pow (security : ℕ) :
    rows security + 1 ≤ 2 ^ (11 * logSize security) ∧
      samples security ≤ 2 ^ (11 * logSize security) ∧ noise security ≤ 2 ^ logSize security := by
  let t := logSize security
  have ht : 2 ≤ t := two_le_logSize security
  have hn : security + 2 ≤ 2 ^ t :=
    (Nat.le_pow_clog Nat.one_lt_two _).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [t, logSize]; omega))
  have hlog : t ≤ 2 ^ t := (Nat.lt_two_pow_self (n := t)).le
  have hrows : rows security ≤ 2 ^ (14 + 3 * t) := by
    calc
      rows security ≤ 2 ^ t * (16384 * (2 ^ t) ^ 2) :=
        Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 2))
      _ = _ := by rw [pow_add, Nat.mul_comm 3 t, pow_mul]; ring
  have hsmall : 2 * security ≤ rows security := by
    have hw : 2 ≤ width security := by unfold width; change 2 ≤ 16384 * t ^ 2; nlinarith
    unfold rows dimension
    nlinarith
  have hnext : 2 * 2 ^ (14 + 3 * t) ≤ 2 ^ (11 * t) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ (14 + 3 * t) := by positivity
  refine ⟨(by omega : rows security + 1 ≤ 2 * 2 ^ (14 + 3 * t)).trans hnext, ?_, ?_⟩
  · exact (by unfold samples; omega : samples security ≤ 2 * 2 ^ (14 + 3 * t)).trans hnext
  · change security + 1 ≤ 2 ^ t
    omega

/-- The complete declared NAND depth remains strictly inside the original decoding margin. -/
theorem noise_margin (security : ℕ) :
    4 * samples security * noise security * (rows security + 1) ^ depthBudget security <
      modulus security := by
  let t := logSize security
  have ht : 2 ≤ t := two_le_logSize security
  obtain ⟨hrows, hsamples, hnoise⟩ := sizes_le_pow security
  calc
    _ ≤ 4 * 2 ^ (11 * t) * 2 ^ t * (2 ^ (11 * t)) ^ (512 * t) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsamples) hnoise)
        (Nat.pow_le_pow_left hrows _)
    _ = 2 ^ (5632 * t ^ 2 + 12 * t + 2) := by
      rw [← pow_mul, (by decide : (4 : ℕ) = 2 ^ 2), ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    _ < modulus security := by
      apply Nat.pow_lt_pow_right (by decide)
      change 5632 * t ^ 2 + 12 * t + 2 < 16384 * t ^ 2
      nlinarith

/-- Every smaller depth also satisfies the full noise margin. -/
theorem noise_margin_of_le {security depth : ℕ} (hdepth : depth ≤ depthBudget security) :
    4 * samples security * noise security * (rows security + 1) ^ depth < modulus security :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hdepth)).trans_lt
    (noise_margin security)

/-- Fresh ciphertexts satisfy the strict decoding margin. -/
theorem fresh_margin (security : ℕ) :
    4 * samples security * noise security < modulus security := by
  simpa only [pow_zero, mul_one] using
    noise_margin_of_le (security := security) (depth := 0) (Nat.zero_le _)

/-- A NAND of two fresh ciphertexts satisfies the existing sampler theorem's margin. -/
theorem nand_margin (security : ℕ) :
    4 * ((1 + rows security) * (samples security * noise security)) < modulus security := by
  simpa only [pow_one, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    noise_margin_of_le (security := security) (depth := 1) (depthBudget_pos security)

/-- The logarithmic size is uniformly computable with unary input and output. -/
@[fun_prop]
theorem computableInPolyTime_logSize :
    ComputableInPolyTime logSize encUnary encUnary := by
  fun_prop [logSize]

/-- Compute the unary digit width, including its quadratic dependence on the logarithm. -/
@[fun_prop]
theorem computableInPolyTime_width :
    ComputableInPolyTime width encUnary encUnary := by unfold width; fun_prop

/-- Compute the unary ciphertext dimension. -/
@[fun_prop]
theorem computableInPolyTime_rows :
    ComputableInPolyTime rows encUnary encUnary := by unfold rows; fun_prop

/-- Compute the unary public sample count. -/
@[fun_prop]
theorem computableInPolyTime_samples :
    ComputableInPolyTime samples encUnary encUnary := by unfold samples; fun_prop

/-- Compute the unary logarithmic depth budget. -/
@[fun_prop]
theorem computableInPolyTime_depthBudget :
    ComputableInPolyTime depthBudget encUnary encUnary := by unfold depthBudget; fun_prop

/-- Compute the modulus in binary; this does not assert efficient unary output. -/
@[fun_prop]
theorem computableInPolyTime_modulus :
    ComputableInPolyTime modulus encUnary encNat :=
  binary_pow' (const 2) DepthParameters.computableInPolyTime_width

/-- All unary parameters have polynomial bounds; the modulus is deliberately excluded. -/
theorem polynomiallyBounded_parameters :
    PolynomiallyBounded dimension ∧ PolynomiallyBounded noise ∧ PolynomiallyBounded width ∧
      PolynomiallyBounded rows ∧ PolynomiallyBounded samples ∧ PolynomiallyBounded depthBudget :=
  ⟨Parameters.computableInPolyTime_dimension.polynomiallyBounded,
    Parameters.computableInPolyTime_noise.polynomiallyBounded,
    DepthParameters.computableInPolyTime_width.polynomiallyBounded,
    DepthParameters.computableInPolyTime_rows.polynomiallyBounded,
    DepthParameters.computableInPolyTime_samples.polynomiallyBounded,
    computableInPolyTime_depthBudget.polynomiallyBounded⟩

/-- The actual shared-public-matrix error bound is negligible for this new family. -/
theorem negligible_statistical_error :
    Negligible (fun security => (rows security : ℝ≥0) *
      NNReal.sqrt ((2 : ℝ≥0) ^ rows security / 2 ^ samples security)) :=
  negligible_mul_sqrt_pow_two_div_pow_two
    DepthParameters.computableInPolyTime_rows.polynomiallyBounded
    (Filter.Eventually.of_forall entropy_margin)

end Cslib.Crypto.Homomorphic.GSW.DepthParameters

end

/-! ### Security for the logarithmic-depth parameter family -/

public section

namespace Cslib.Crypto.Homomorphic.GSW.DepthParameters

open Parameters (dimension noise)

/-- The actual serialized algorithms are IND-CPA under decision LWE for this exact new family.
The LWE premise for the earlier, narrower modulus family is not used. -/
theorem indCPA
    (hLWE : DecisionLWE dimension samples width (fun k => LWE.noiseLaw (width k) (noise k))) :
    Encryption.INDCPA
      (fun k => LWE.keyGenSerialized (dimension k) (samples k) (width k) (noise k))
      (fun k => encryptSerialized (dimension k) (samples k) (width k)) :=
  indCPA_of_decisionLWE Parameters.computableInPolyTime_dimension
    DepthParameters.computableInPolyTime_samples DepthParameters.computableInPolyTime_width
    (Filter.Eventually.of_forall entropy_margin) hLWE

end Cslib.Crypto.Homomorphic.GSW.DepthParameters

end
