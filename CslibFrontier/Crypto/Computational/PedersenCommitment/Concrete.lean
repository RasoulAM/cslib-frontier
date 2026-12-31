/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete hiding bounds, hiding sharpness, and converse binding reduction for Pedersen commitments

Concrete `Game.IndistinguishableWithin` bounds, matching statistical-hiding sharpness attacks, and
the converse discrete-logarithm-to-binding reduction for Pedersen commitments over a
`PrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.PedersenCommitment` and
`CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp`, `#4088`):

* **Statistical hiding bounds (`Game.IndistinguishableWithin`)**:
  `indistinguishableWithin_pedersenHidingForKey` (`2 * (F.order d)⁻¹ + 2 / 2 ^ n` at any fixed
  non-identity key `h ≠ 0`) and `indistinguishableWithin_pedersenHidingGame` (`2 / m n + 2 / 2 ^ n`
  when every group supported by `setup n` has order at least `m n > 0`), quantified over arbitrary
  `{Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)`. Both commitments
  and keys use bounded fair-coin nonzero sampling (`pedersenScheme`, `pedersenKeyDistProb`).
* **Hiding sharpness and `1 / m` zero-key tightness (`pedersenZeroKeyHidingAdversary`)**:
  a uniform strict-PPT `Encryption.WordAdversary` (`isPPT_pedersenZeroKeyHidingAdversary`) that
  achieves distinguishing advantage `1` at key `h = 0` even under fair-coin nonzero commitment
  sampling (`advantage_pedersenHidingForKey_zero_eq_one`, proving `h ≠ 0` is sharp), and advantage
  at least `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` in `pedersenScheme.hidingGame (F.pedersenKeyDist setup)`
  whenever every supported group has order at most `M` (`inv_sub_le_advantage_pedersenHidingGame`,
  showing why uniform key generation including `α = 0` loses `1 / M` while `pedersenKeyDistProb`
  excludes `α = 0`).
* **Converse word-level binding reduction (`pedersenEquivocatorOfDL`)**:
  paired with `pedersenToDLAdversary`, maps any discrete-logarithm solver into a Pedersen binding
  adversary preserving uniform strict PPT whenever the group description decoder is polynomial-time
  (`isPPTOn_pedersenEquivocatorOfDL`), witnessing word-level concrete equivalence under
  `pedersenKeyDistProb`: `discreteLogGame` success probability is at most `bindingGame` success
  probability plus `(m : ℝ≥0)⁻¹ + 1 / 2 ^ n`
  (`succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenZeroKeyHidingAdversary`: uniform strict-PPT
  zero-key hiding distinguisher testing `c ≠ dropDelimited state` for challenge `(0, 1)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenEquivocatorOfDL`: word-level discrete-logarithm to
  Pedersen binding adversary outputting `(h, (0, 1), (α mod q, 0))`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingGame`:
  generalized unconditional concrete statistical hiding bounds under bounded fair-coin sampling.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_pedersenZeroKeyHidingAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingForKey_zero_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.inv_sub_le_advantage_pedersenHidingGame`:
  strict-PPT hiding attack breaking `h = 0` with advantage `1` and matching `(M : ℝ≥0)⁻¹` game
  advantage.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pedersenEquivocatorOfDL`,
  `PrimeOrderGroupFamily.succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add`:
  strict-PPT preservation and converse `discreteLogGame ≤ bindingGame + 1 / m + 1 / 2 ^ n`
  reduction under fair-coin key sampling `pedersenKeyDistProb`.

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.1 (Theorem 10.4, pp. 414–415) and Exercise 20.5.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Encryption

variable (F : PrimeOrderGroupFamily)

/-! ### Statistical hiding: unconditional concrete `Game.IndistinguishableWithin` -/

/-- **Concrete `2 * (F.order d)⁻¹ + 2 / 2 ^ n` hiding at a fixed non-identity key under
`pedersenScheme.hidingForKey`**: when commitment randomness uses bounded fair-coin nonzero sampling
(`pedersenCommitProb`), every (even computationally unbounded) adversary satisfying `Within` has
advantage at most `2 * (F.order d)⁻¹ + 2 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingForKey
    {Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)
    (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary false n)
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary true n)
      Within (fun n _ => 2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n) :=
  fun n _ adversary _ => F.advantage_pedersenHidingForKey_le_of_ne_zero d hh adversary n

/-- **Concrete `2 / m + 2 / 2 ^ n` hiding bound for `pedersenScheme.hidingGame`**: when both key
generation and commitment randomness use bounded fair-coin nonzero sampling, every (even
computationally unbounded) adversary satisfying `Within` has advantage at most
`2 / m n + 2 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingGame
    {Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)
    (setup : ℕ → PMF F.Desc) {m : ℕ → ℕ}
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary false n)
      (fun adversary n =>
        F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary true n)
      Within (fun n _ => 2 / m n + 2 / 2 ^ n) :=
  fun n _ adversary _ =>
    F.advantage_pedersenHidingGame_le setup adversary n (m n) (hm0 n) (hm n)

/-! ### Sharpness and `1 / m` tightness of fair-coin statistical hiding -/

/-- Uniform zero-key hiding distinguisher: saves the encoded public key word `pkWord`, requests
challenge messages `([] = 0, [true] = 1)`, and outputs `decide (commitment ≠ dropDelimited state)`.
When the key element is `0`, `0` always commits to `encode d 0 = dropDelimited pkWord` while `1`
commits to `encode d (generator d) ≠ encode d 0`. -/
@[expose] def pedersenZeroKeyHidingAdversary : Encryption.WordAdversary where
  choose _ pkWord := pure { msg₀ := [], msg₁ := [true], state := pkWord }
  guess _ state commitment := pure (decide (commitment ≠ dropDelimited state))

/-- `pedersenZeroKeyHidingAdversary` is uniform strict PPT. -/
theorem isPPT_pedersenZeroKeyHidingAdversary : pedersenZeroKeyHidingAdversary.IsPPT := by
  refine ⟨?_, ?_⟩
  · unfold pedersenZeroKeyHidingAdversary
    ppt
  · unfold pedersenZeroKeyHidingAdversary
    dsimp only
    have hdrop : ComputableInPolyTime dropDelimited encBits encBits :=
      ComputableInPolyTime.dropDelimited
    ppt

/-- **Fixed-key hiding sharpness (`h ≠ 0` is necessary even for fair-coin commitments)**: at the
identity key `h = 0`, `pedersenZeroKeyHidingAdversary` achieves distinguishing advantage `1` in
`F.pedersenScheme.hidingForKey ⟨d, 0⟩` for every group description `d` and parameter `n`. -/
theorem advantage_pedersenHidingForKey_zero_eq_one (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.pedersenScheme.hidingForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary false n)
      (F.pedersenScheme.hidingForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary true n) = 1 := by
  have hv0 : F.ValidPedersenMessage d [] := ⟨(F.prime_order d).pos, rfl⟩
  have hv1 : F.ValidPedersenMessage d [true] := ⟨(F.prime_order d).one_lt, rfl⟩
  have hne : F.encode d (F.generator d) ≠ F.encode d 0 :=
    (F.encode_injective d).ne (F.generator_ne_zero d)
  have h0 : (ofBits [] : ZMod (F.order d)) = 0 := by simp [show ofBits [] = 0 from rfl]
  have h1 : (ofBits [true] : ZMod (F.order d)) = 1 := by simp [show ofBits [true] = 1 from rfl]
  have hrun (bit : Bool) :
      F.pedersenScheme.hidingForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary bit n = PMF.pure bit := by
    cases bit <;>
      simp [CommitmentScheme.hidingForKey, pedersenZeroKeyHidingAdversary, pedersenScheme,
        encPedersenKey_apply, encProd_apply, encBits_apply, dropDelimited_delimit_append,
        eval_pedersenCommitProb, hv0, hv1, pedersenCommit, h0, h1, hne, PMF.bind_const, pmf_norm]
  rw [hrun false, hrun true]
  simp [Game.advantage, Game.succProbability]

/-- **`1 / m` zero-key hiding tightness under uniform key generation**: whenever every group in
`(setup n).support` has order at most `M`, the uniform strict-PPT distinguisher
`pedersenZeroKeyHidingAdversary` achieves hiding advantage at least `(M : ℝ≥0)⁻¹ - 2 / 2 ^ n` in
`F.pedersenScheme.hidingGame (F.pedersenKeyDist setup)`. This shows why uniform key generation
including `α = 0` incurs a tight `1 / M` hiding loss, whereas `pedersenKeyDistProb` excludes
`α = 0`. -/
theorem inv_sub_le_advantage_pedersenHidingGame (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ - 2 / 2 ^ n ≤
      Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup)
          pedersenZeroKeyHidingAdversary false n)
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup)
          pedersenZeroKeyHidingAdversary true n) := by
  classical
  let uFor (d : F.Desc) (α m : ZMod (F.order d)) : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r =>
      PMF.pure (decide (m + (r : ZMod (F.order d)) * α ≠ α))
  let U (bit : Bool) : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => uFor d α (if bit then 1 else 0)
  have hhop (bit : Bool) : Game.advantage (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup)
      pedersenZeroKeyHidingAdversary bit n) (U bit) ≤ 1 / 2 ^ n := by
    simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey, pedersenKeyDist,
      pedersenZeroKeyHidingAdversary, pedersenScheme, encPedersenKey_apply, encProd_apply,
      encBits_apply, dropDelimited_delimit_append, U, uFor, pmf_norm]
    peel_binds d α
    have hv : F.ValidPedersenMessage d [] ∧ F.ValidPedersenMessage d [true] :=
      ⟨⟨(F.prime_order d).pos, rfl⟩, ⟨(F.prime_order d).one_lt, rfl⟩⟩
    have hbit : F.ValidPedersenMessage d (if bit then [true] else []) ∧
        (ofBits (if bit then [true] else []) : ZMod (F.order d)) = if bit then 1 else 0 := by
      cases bit <;> simp [hv, show ofBits [] = 0 from rfl, show ofBits [true] = 1 from rfl]
    simpa only [hv.1, hv.2, and_true, eval_pedersenCommitProb, validPedersenMessageBool_eq_true_iff,
      hbit.1, ite_true, PMF.bind_map, Function.comp_def, Option.getD_some, hbit.2,
      (F.encode_injective d).ne_iff, pedersenCommit_smul_generator,
      (F.smul_generator_injective d).ne_iff] using
      F.advantage_bind_sampleNonzeroExp_units_le n d fun r =>
        PMF.pure (decide ((if bit then (1 : ZMod (F.order d)) else 0) + r * α ≠ α))
  have hpt (d : F.Desc) (α : ZMod (F.order d)) :
      (PMF.pure (decide (α = 0))) true + uFor d α 0 true ≤ uFor d α 1 true := by
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    by_cases hα0 : α = 0
    · simp [uFor, hα0, PMF.bind_const]
    · by_cases hα1 : α = 1
      · have h1 : uFor d 1 1 = PMF.pure true := by simp [uFor, Units.ne_zero, PMF.bind_const]
        simp only [hα1, one_ne_zero, decide_false, PMF.pure_apply, Bool.true_eq_false, ite_false,
          zero_add, h1, ite_true, PMF.coe_le_one]
      · let u := Units.mk0 (1 - α⁻¹ : ZMod (F.order d)) fun h =>
          hα1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
        have hu (r : (ZMod (F.order d))ˣ) : 1 + (r : ZMod (F.order d)) * α = α ↔ r = u := by
          rw [add_comm, ← eq_sub_iff_add_eq, ← eq_mul_inv_iff_mul_eq₀ hα0, sub_mul,
            mul_inv_cancel₀ hα0, one_mul, Units.ext_iff, Units.val_mk0]
        have hswap : uFor d α 0 = uFor d α 1 := by
          simp only [uFor, zero_add, ne_eq, (mul_eq_right₀ hα0).trans Units.val_eq_one, hu]
          relabel_uniform (Equiv.swap (1 : _) u) with r
          simp only [← (Equiv.swap (1 : _) u).eq_symm_apply, Equiv.symm_swap,
            Equiv.swap_apply_right]
        simp [hα0, hswap]
  have hM0 : 0 < M := Exists.elim (setup n).support_nonempty fun d₀ hd₀ =>
    (F.prime_order d₀).pos.trans_le (hM d₀ hd₀)
  have hdiff : (M : ℝ≥0∞)⁻¹ + U false true ≤ U true true := by
    refine (add_le_add (Probability.PMF.le_bind_apply_on_support (setup n)
      (f := fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        PMF.pure (decide (α = 0))) fun d hd => by
      rw [Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))) le_rfl).trans ?_
    simp only [U, ite_true, Bool.false_eq_true, ite_false, PMF.bind_apply, ← tsum_add, ← mul_add]
    exact tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (tsum_le_tsum fun α => mul_le_mul_of_nonneg_left (hpt d α) zero_le) zero_le
  have hcoeff : (M : ℝ≥0)⁻¹ + (U false).succProbability ≤ (U true).succProbability := by
    ennreal_to_nnreal [Game.succProbability] using hdiff
  rw [tsub_le_iff_right]
  exact (le_of_add_le_add_right (hcoeff.trans ((Game.succProbability_le_add_of_advantage_le
    (Game.advantage_comm (U true) (U false)).le).trans_eq (add_comm _ _)))).trans
    (by game_trans using [hhop false, le_rfl, hhop true])

/-! ### Converse word-level binding reduction from discrete logarithms -/

/-- Turn a word-level discrete-logarithm solver into a Pedersen binding adversary using group
description decoder `decodeDesc`. Given encoded public key word `encodeKey ⟨d, h⟩`, it runs
`αWord ← dlSolver n (decodeDesc (undelimit keyWord), dropDelimited keyWord)` and outputs two
openings of `c = hWord`: `(0, 1)` (`0 • g + 1 • h = h`) and `(ofBits αWord % F.order d, 0)`
(`α • g + 0 • h = h`). Whenever `α ≠ 0` and `dlSolver` recovers `α`, the two openings are a valid
`pedersenScheme` binding collision. -/
@[expose] def pedersenEquivocatorOfDL (decodeDesc : List Bool → F.Desc)
    (dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    (n : ℕ) (keyWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) := do
  let d := decodeDesc (undelimit keyWord)
  let hWord := dropDelimited keyWord
  let αWord ← dlSolver n (d, hWord)
  return (hWord, ([], [true]), ((ofBits αWord % F.order d).bits, []))

/-- `pedersenEquivocatorOfDL` preserves uniform strict PPT whenever `decodeDesc` is computable in
polynomial time and `dlSolver` is uniform strict PPT. -/
theorem isPPTOn_pedersenEquivocatorOfDL
    {decodeDesc : List Bool → F.Desc}
    (hdec : ComputableInPolyTime decodeDesc encBits F.encDesc)
    {dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    (hDL : IsPPTOn F.encDiscreteLogInput encBits (fun input => dlSolver input.1 input.2)) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => F.pedersenEquivocatorOfDL decodeDesc dlSolver input.1 input.2) := by
  have horder := F.computableInPolyTime_order
  unfold pedersenEquivocatorOfDL
  realize_ppt

private theorem isBindingCollision_pedersenEquivocatorOfDL (d : F.Desc)
    {α : ZMod (F.order d)} (hα : α ≠ 0) {αWord : List Bool}
    (hwin : (ofBits αWord : ZMod (F.order d)) = α) :
    F.pedersenScheme.isBindingCollision ⟨d, α • F.generator d⟩
      (F.encode d (α • F.generator d), ([], [true]),
        ((ofBits αWord % F.order d).bits, [])) = true := by
  have hklt : ofBits αWord % F.order d < F.order d := Nat.mod_lt _ (F.prime_order d).pos
  have hkcast : ((ofBits αWord % F.order d : ℕ) : ZMod (F.order d)) = α := by
    simpa [ZMod.natCast_mod] using hwin
  have hkne : (ofBits αWord % F.order d).bits ≠ [] := by
    intro he
    have h0 : ofBits αWord % F.order d = 0 := by
      rw [← ofBits_bits (ofBits αWord % F.order d), he]
      rfl
    rw [h0, Nat.cast_zero] at hkcast
    exact hα hkcast.symm
  have hv0 : F.pedersenVerify d (α • F.generator d) []
      (F.encode d (α • F.generator d)) [true] = true := by
    simp [pedersenVerify, pedersenCommit, show ofBits [] = 0 from rfl,
      show ofBits [true] = 1 from rfl, (F.prime_order d).pos]
  have hv1 : F.pedersenVerify d (α • F.generator d) (ofBits αWord % F.order d).bits
      (F.encode d (α • F.generator d)) [] = true := by
    simp [pedersenVerify, pedersenCommit, show ofBits [] = 0 from rfl, hklt, ofBits_bits, hkcast]
  simp [CommitmentScheme.isBindingCollision, pedersenScheme, hkne.symm, hv0, hv1]

/-- **Converse word-level binding reduction under `pedersenKeyDistProb`**: whenever every group in
`(setup n).support` has order at least `m > 0` and `decodeDesc` inverts `F.encDesc` on
`(setup n).support`, any discrete-logarithm solver succeeds in `discreteLogGame setup dlSolver n`
with probability at most the binding success probability of
`pedersenEquivocatorOfDL decodeDesc dlSolver` under fair-coin keys `pedersenKeyDistProb setup` plus
`(m : ℝ≥0)⁻¹ + 1 / 2 ^ n`. Paired with
`succProbability_pedersenBindingGame_pedersenKeyDistProb_le`, this characterizes Pedersen binding
under `pedersenKeyDistProb` concretely up to `1 / m + 1 / 2 ^ n`. -/
theorem succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add
    (decodeDesc : List Bool → F.Desc)
    (setup : ℕ → PMF F.Desc)
    (dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    {n m : ℕ} (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hdec : ∀ d ∈ (setup n).support, decodeDesc (F.encDesc d) = d) :
    Game.succProbability (F.discreteLogGame setup dlSolver n) ≤
      Game.succProbability
        (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)
          (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n) +
        (m : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  let DLunits : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
      (ProbComp.eval (dlSolver n (d, F.encode d ((u : ZMod (F.order d)) • F.generator d)))).bind
        fun αWord => PMF.pure (decide ((ofBits αWord : ZMod (F.order d)) = u))
  let Gunits : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
      (ProbComp.eval (F.pedersenEquivocatorOfDL decodeDesc dlSolver n
        (F.pedersenScheme.encodeKey ⟨d, (u : ZMod (F.order d)) • F.generator d⟩))).bind fun out =>
          PMF.pure (F.pedersenScheme.isBindingCollision
            ⟨d, (u : ZMod (F.order d)) • F.generator d⟩ out)
  have hdl_units : Game.advantage (F.discreteLogGame setup dlSolver n) DLunits ≤ (m : ℝ≥0)⁻¹ := by
    simp only [discreteLogGame, DLunits, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    peel_binds d
    rw [Game.advantage_comm]
    exact (F.advantage_bind_uniform_units_le d fun α =>
      (ProbComp.eval (dlSolver n (d, F.encode d (α • F.generator d)))).bind fun αWord =>
        PMF.pure (decide ((ofBits αWord : ZMod (F.order d)) = α))).trans
      (inv_anti₀ (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr (hm d d_mem)))
  have hmono : Game.succProbability DLunits ≤ Game.succProbability Gunits := by
    simp only [DLunits, Gunits, pedersenEquivocatorOfDL, pedersenScheme_encodeKey, encProd_apply,
      encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, pmf_norm]
    refine Game.succProbability_bind_mono_on_support (setup n) fun d hd => ?_
    simp only [hdec d hd]
    refine Game.succProbability_bind_mono_on_support _ fun u _ =>
      Game.succProbability_bind_mono_on_support _ fun αWord _ => ?_
    by_cases hwin : (ofBits αWord : ZMod (F.order d)) = u
    · simp only [hwin, decide_true, F.isBindingCollision_pedersenEquivocatorOfDL d u.ne_zero hwin,
        le_rfl]
    · simp only [hwin, decide_false, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
        ite_false, ENNReal.toNNReal_zero, zero_le]
  have hprob : Game.advantage Gunits
      (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)
        (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n) ≤ 1 / 2 ^ n := by
    simp only [CommitmentScheme.bindingGame, pedersenKeyDistProb, Gunits,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
    peel_binds d
    rw [Game.advantage_comm]
    exact F.advantage_bind_pedersenKeyGenProb_units_le n d _
  have h1 := Game.succProbability_le_add_of_advantage_le hdl_units
  have h2 := Game.succProbability_le_add_of_advantage_le hprob
  exact (h1.trans (add_le_add (hmono.trans h2) le_rfl)).trans_eq (add_right_comm _ _ _)

end Cslib.Crypto.PrimeOrderGroupFamily
