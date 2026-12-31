/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment.PublicOperations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Fair-coin key generation, hiding, and binding for Pedersen commitments

`PrimeOrderGroupFamily.pedersenKeyGenProb` and `PrimeOrderGroupFamily.pedersenKeyDistProb` sample
Pedersen's nonzero key exponent using the bounded `sampleNonzeroExp` program (guaranteeing
`key.element ≠ 0` on support), paired with `pedersenCommitProb` (used directly by
`pedersenScheme.commitDist` via `Option.getD · ([], [])`) to give native fair-coin hiding and
binding theorems for `F.pedersenScheme` under `F.pedersenKeyDistProb setup`:

* `F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)` and its executable `ProbComp Bool`
  realization `pedersenHidingProbExperiment` (where both key generation and challenge commitment
  sampling use `sampleNonzeroExp`, with advantage at most `2 / m + 2 / 2 ^ n`, native
  `CommitmentScheme.StatisticalHiding` via `pedersenScheme_statisticalHiding`, and uniform
  strict-PPT certificate `isPPTOn_pedersenHidingProbExperiment`);
* `F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)` (`CommitmentScheme.Binding` under
  `F.DiscreteLog setup`, `DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb`, with zero-loss
  `+ 1 / 2 ^ n` reduction via `uniform_units_bind_le_uniform_zmod`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenKeyDistProb`: bounded fair-coin nonzero Pedersen key
  generation and setup distribution.
* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenHidingProbExperiment`: executable `ProbComp Bool`
  realization of `pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.length_opening_pedersenCommitProb_le`: opening-length bound
  for `pedersenCommitProb`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pedersenKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pedersenHidingProbExperiment`: uniform strict-PPT
  certificates for key generation and the native hiding experiment.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_pedersenKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.mem_support_pedersenKeyGenProb_iff`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_pedersenKeyGenProb_units_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_pedersenKeyGenProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_pedersenKeyDistProb_le`: exact output law,
  non-identity support characterization, `1 / 2 ^ n` closeness to uniform nonzero keys, and
  continuation bounds against ideal key generation.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingGame_typed_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenScheme_statisticalHiding`: concrete and asymptotic
  unconditional `CommitmentScheme.StatisticalHiding` of `pedersenScheme` under
  `pedersenKeyDistProb`.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_pedersenHidingProbExperiment`,
  `Cslib.Crypto.PrimeOrderGroupFamily.bind_eval_pedersenHidingProbExperiment`: exact equivalence
  between `pedersenHidingProbExperiment` and `pedersenScheme.hidingGame (F.pedersenKeyDistProb
  setup)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_pedersenBindingGame_pedersenKeyDistProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb`:
  concrete and asymptotic computational `CommitmentScheme.Binding` of `pedersenScheme` under
  `pedersenKeyDistProb`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal Encryption

variable (F : PrimeOrderGroupFamily)

/-- Every supported `some co` output of `pedersenCommitProb` has opening length at most the bit
length of the public group order. -/
theorem length_opening_pedersenCommitProb_le (n : ℕ) (key : F.PedersenKey)
    {message : List Bool} {co : List Bool × List Bool}
    (hco : some co ∈ (ProbComp.eval (F.pedersenCommitProb n key message)).support) :
    co.2.length ≤ (encNat (F.order key.desc)).length := by
  rw [F.eval_pedersenCommitProb] at hco
  by_cases hv : F.validPedersenMessageBool key.desc message = true
  · rw [ite_eq_left hv, PMF.mem_support_map_iff] at hco
    obtain ⟨r, _, hsome⟩ := hco
    obtain rfl := Option.some.inj hsome
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
      Nat.size_le_size (ZMod.val_lt r).le
  · rw [ite_eq_right hv, PMF.mem_support_pure_iff] at hco
    cases hco

/-! ### Bounded fair-coin nonzero Pedersen key generation -/

/-- Sample a bounded approximately uniform nonzero key exponent `α ← F.sampleNonzeroExp n d` in
`{1, ..., F.order d - 1}` and return the non-identity Pedersen commitment key
`⟨d, (α : ZMod (F.order d)) • F.generator d⟩`. -/
@[expose] noncomputable def pedersenKeyGenProb (n : ℕ) (d : F.Desc) : ProbComp F.PedersenKey := do
  let α ← F.sampleNonzeroExp n d
  return ⟨d, (α : ZMod (F.order d)) • F.generator d⟩

/-- `pedersenKeyGenProb` is uniformly strict PPT in `(n, d)` with output encoding
`F.pedersenScheme.encodeKey`. -/
theorem isPPTOn_pedersenKeyGenProb :
    IsPPTOn (encProd encUnary F.encDesc) F.pedersenScheme.encodeKey
      (fun p : ℕ × F.Desc => F.pedersenKeyGenProb p.1 p.2) := by
  realize_ppt [pedersenKeyGenProb, pedersenScheme]

/-- The output law of `pedersenKeyGenProb n d` is the key map `α ↦ ⟨d, α • g⟩` applied to the
approximately uniform nonzero residue law
`(ProbComp.eval (F.sampleNonzeroExp n d)).map Nat.cast`. -/
theorem eval_pedersenKeyGenProb (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.pedersenKeyGenProb n d) =
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        (fun α => (⟨d, α • F.generator d⟩ : F.PedersenKey)) := by
  simp only [pedersenKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp]
  rfl

/-- Every key in the support of `pedersenKeyGenProb n d` has group description `d` and a
non-identity commitment key element `key.element ≠ 0`. -/
theorem mem_support_pedersenKeyGenProb_iff (n : ℕ) (d : F.Desc) (key : F.PedersenKey) :
    key ∈ (ProbComp.eval (F.pedersenKeyGenProb n d)).support ↔
      key.desc = d ∧ key.element ≠ 0 := by
  rw [F.eval_pedersenKeyGenProb, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [PMF.mem_support_map_iff] at hα
    rcases hα with ⟨r, hr, rfl⟩
    exact ⟨rfl, fun h0 => F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr
      (F.smul_generator_injective d (by simpa only [zero_smul] using h0))⟩
  · rcases key with ⟨d', h⟩
    rintro ⟨hdesc, hh⟩
    dsimp only at hdesc hh
    subst hdesc
    obtain ⟨α, rfl⟩ := F.smul_generator_surjective d' h
    have hα0 : α ≠ 0 := fun h0 => hh (by simp only [h0, zero_smul])
    refine ⟨α, ?_, rfl⟩
    rw [PMF.mem_support_map_iff]
    refine ⟨α.val, (F.mem_support_sampleNonzeroExp_iff n d').mpr ?_, ZMod.natCast_zmod_val α⟩
    exact ⟨Nat.pos_of_ne_zero fun hv => hα0 ((ZMod.val_eq_zero α).mp hv), ZMod.val_lt α⟩

/-- Every randomized Boolean continuation changes by at most `1 / 2 ^ n` when `pedersenKeyGenProb`
is replaced by a uniform nonzero exponent `u ← PMF.uniformOfFintype (ZMod (F.order d))ˣ`. -/
theorem advantage_bind_pedersenKeyGenProb_units_le (n : ℕ) (d : F.Desc)
    (continuation : F.PedersenKey → Game) :
    Game.advantage ((ProbComp.eval (F.pedersenKeyGenProb n d)).bind continuation)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
        continuation ⟨d, (u : ZMod (F.order d)) • F.generator d⟩) ≤ 1 / 2 ^ n := by
  rw [F.eval_pedersenKeyGenProb]
  simpa only [PMF.bind_map, Function.comp_def] using
    F.advantage_bind_sampleNonzeroExp_units_le n d (fun α => continuation ⟨d, α • F.generator d⟩)

/-- Every randomized Boolean continuation changes by at most `(F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n`
when `pedersenKeyGenProb` is replaced by an exact uniform exponent
`α ← PMF.uniformOfFintype (ZMod (F.order d))`. -/
theorem advantage_bind_pedersenKeyGenProb_le (n : ℕ) (d : F.Desc)
    (continuation : F.PedersenKey → Game) :
    Game.advantage ((ProbComp.eval (F.pedersenKeyGenProb n d)).bind continuation)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        continuation ⟨d, α • F.generator d⟩) ≤ (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  rw [F.eval_pedersenKeyGenProb]
  simpa only [PMF.bind_map, Function.comp_def] using
    F.advantage_bind_sampleNonzeroExp_le n d (fun α => continuation ⟨d, α • F.generator d⟩)

/-- Draw `d ← setup n` and run `F.pedersenKeyGenProb n d` to sample a non-identity Pedersen key
using bounded fair-coin nonzero exponent sampling. -/
@[expose] noncomputable def pedersenKeyDistProb (setup : ℕ → PMF F.Desc) (n : ℕ) :
    PMF F.PedersenKey := do
  let d ← setup n
  ProbComp.eval (F.pedersenKeyGenProb n d)

/-- Replacing `pedersenKeyDistProb setup n` with the ideal key distribution
`pedersenKeyDist setup n` changes any Boolean game continuation by at most `1 / m + 1 / 2 ^ n`
when every supported group has order at least `m > 0`. -/
theorem advantage_bind_pedersenKeyDistProb_le (setup : ℕ → PMF F.Desc) (n m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (continuation : F.PedersenKey → Game) :
    Game.advantage ((F.pedersenKeyDistProb setup n).bind continuation)
      ((F.pedersenKeyDist setup n).bind continuation) ≤ 1 / m + 1 / 2 ^ n := by
  simp only [pedersenKeyDistProb, pedersenKeyDist, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds d
  refine (F.advantage_bind_pedersenKeyGenProb_le n d continuation).trans ?_
  rw [one_div (m : ℝ≥0)]
  exact add_le_add (inv_anti₀ (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr (hm d d_mem))) le_rfl

/-! ### Native chosen-message hiding and binding under `pedersenKeyDistProb` -/

/-- Bounded fair-coin nonzero key and commitment sampling places
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)` within `2 / m + 2 / 2 ^ n` of the
typed ideal hiding experiment of `F.pedersen d` averaged over `setup n` whenever every supported
group has order at least `m > 0`. -/
theorem advantage_pedersenHidingGame_typed_le (setup : ℕ → PMF F.Desc)
    (adversary : Encryption.WordAdversary) (bit : Bool) (n m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.advantage
      (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary bit n)
      (Game.withSetup (setup n) fun d =>
        (F.pedersen d).hidingExperiment (F.pedersenHidingAdversary adversary n d) bit) ≤
      2 / m + 2 / 2 ^ n := by
  have hmid :
      Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) adversary bit n)
        (Game.withSetup (setup n) fun d =>
          (F.pedersen d).hidingExperiment (F.pedersenHidingAdversary adversary n d) bit) ≤
        1 / m + 1 / 2 ^ n := by
    simp only [CommitmentScheme.hidingGame, pedersenKeyDist, Game.withSetup,
      Commitment.Scheme.hidingExperiment, pedersen_keyGen, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
    peel_binds d α
    refine (F.advantage_pedersenHidingForKey_typed_le adversary bit n d
      (α • F.generator d)).trans ?_
    rw [one_div (m : ℝ≥0)]
    exact add_le_add (inv_anti₀ (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr (hm d d_mem))) le_rfl
  have hkey :
      Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary bit n)
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) adversary bit n) ≤
        1 / m + 1 / 2 ^ n :=
    F.advantage_bind_pedersenKeyDistProb_le setup n m hm0 hm
      (fun key => F.pedersenScheme.hidingForKey key adversary bit n)
  exact (Game.advantage_triangle _ _ _).trans ((add_le_add hkey hmid).trans_eq (by ring))

/-- **Unconditional hiding bound for `pedersenScheme` under `pedersenKeyDistProb`**: when every
supported group at parameter `n` has order at least `m > 0`, every key drawn by
`pedersenKeyGenProb` is non-identity (`h ≠ 0`), so any (even computationally unbounded)
`Encryption.WordAdversary` has distinguishing advantage at most `2 / m + 2 / 2 ^ n` in
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`. -/
theorem advantage_pedersenHidingGame_le (setup : ℕ → PMF F.Desc)
    (adversary : Encryption.WordAdversary) (n m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.advantage
      (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary false n)
      (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary true n) ≤
      2 / m + 2 / 2 ^ n := by
  simp only [CommitmentScheme.hidingGame, pedersenKeyDistProb, PMF.monad_bind_eq_bind,
    PMF.bind_bind]
  peel_binds d key
  obtain ⟨rfl, hne⟩ := (F.mem_support_pedersenKeyGenProb_iff n d key).mp key_mem
  refine (F.advantage_pedersenHidingForKey_le_of_ne_zero key.desc hne adversary n).trans ?_
  have hinv : (F.order key.desc : ℝ≥0)⁻¹ ≤ (m : ℝ≥0)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr (hm key.desc d_mem))
  rw [show (2 : ℝ≥0) / m = 2 * (m : ℝ≥0)⁻¹ from div_eq_mul_inv _ _]
  exact add_le_add (mul_le_mul_of_nonneg_left hinv zero_le) le_rfl

/-- **Native statistical hiding (`CommitmentScheme.StatisticalHiding`) of `pedersenScheme` under
`pedersenKeyDistProb`** ([Pedersen1991], Section 3, Theorem 3.1, statistical variant;
[BonehShoup2023], Section 8.12, pp. 344 and 346, and Exercise 20.5): when every supported group at
parameter `n` has order at least `m n > 0` and `1 / m n` is negligible, every (even computationally
unbounded) `Encryption.WordAdversary` has negligible advantage in
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`, where both key generation
(`pedersenKeyGenProb`) and commitment randomness (`pedersenCommitProb`) use bounded fair-coin
nonzero sampling. -/
theorem pedersenScheme_statisticalHiding (setup : ℕ → PMF F.Desc)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    F.pedersenScheme.StatisticalHiding (F.pedersenKeyDistProb setup) := by
  intro adversary _
  have h2m : Negligible fun n => (2 / m n : ℝ≥0) := by
    simpa only [mul_one_div] using hinv.const_mul 2
  negligible using fun n =>
    F.advantage_pedersenHidingGame_le setup adversary n (m n) (hm0 n) (hm n)

/-- Executable `ProbComp Bool` hiding experiment at group description `d`: sample a nonzero key
with `pedersenKeyGenProb n d`, run `adversary.choose` on the encoded key, check message validity
with `validPedersenMessageBool`, sample the challenge commitment with `pedersenCommitProb`
(defaulting to `([], [])` on invalid messages), and run `adversary.guess`. -/
noncomputable def pedersenHidingProbExperiment (adversary : Encryption.WordAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc) : ProbComp Bool := do
  let key ← F.pedersenKeyGenProb n d
  let choice ← adversary.choose n (F.pedersenScheme.encodeKey key)
  let msg :=
    if bit && F.validPedersenMessageBool key.desc choice.msg₀ &&
        F.validPedersenMessageBool key.desc choice.msg₁ then choice.msg₁
    else choice.msg₀
  let co ← F.pedersenCommitProb n key msg
  adversary.guess n choice.state (co.getD ([], [])).1

/-- Evaluating `pedersenHidingProbExperiment` at a fixed group description `d` runs
`pedersenKeyGenProb n d` followed by `F.pedersenScheme.hidingForKey`. -/
theorem eval_pedersenHidingProbExperiment (adversary : Encryption.WordAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.pedersenHidingProbExperiment adversary bit n d) =
      (ProbComp.eval (F.pedersenKeyGenProb n d)).bind fun key =>
        F.pedersenScheme.hidingForKey key adversary bit n := by
  classical
  simp only [pedersenHidingProbExperiment, CommitmentScheme.hidingForKey, pedersenScheme,
    ProbComp.eval_bind, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
  congr 1 with key : 1
  congr 1 with choice : 1
  by_cases hv0 : F.ValidPedersenMessage key.desc choice.msg₀ <;>
    by_cases hv1 : F.ValidPedersenMessage key.desc choice.msg₁ <;> cases bit <;>
    simp [hv0, hv1]

/-- Averaging `pedersenHidingProbExperiment` over `d ← setup n` yields
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`. -/
theorem bind_eval_pedersenHidingProbExperiment (setup : ℕ → PMF F.Desc)
    (adversary : Encryption.WordAdversary) (bit : Bool) (n : ℕ) :
    ((setup n).bind fun d => ProbComp.eval (F.pedersenHidingProbExperiment adversary bit n d)) =
      F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary bit n := by
  simp only [eval_pedersenHidingProbExperiment, CommitmentScheme.hidingGame, pedersenKeyDistProb,
    PMF.monad_bind_eq_bind, PMF.bind_bind]

/-- `pedersenHidingProbExperiment` is uniformly strict PPT in `(n, d)` whenever `adversary` is a
uniform strict PPT `Encryption.WordAdversary`. -/
theorem isPPTOn_pedersenHidingProbExperiment {adversary : Encryption.WordAdversary}
    (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn (encProd encUnary F.encDesc) encBool
      (fun p : ℕ × F.Desc => F.pedersenHidingProbExperiment adversary bit p.1 p.2) := by
  have hkg := F.isPPTOn_pedersenKeyGenProb
  have hcm := F.isPPTOn_pedersenCommitProb
  realize_ppt [pedersenHidingProbExperiment, pedersenScheme]

/-- **Zero-loss binding-to-discrete-logarithm bound under `pedersenKeyDistProb`**: at parameter
`n`, the binding success probability under nonzero fair-coin keys `pedersenKeyDistProb setup` is
at most the discrete-logarithm success probability of `pedersenToDLAdversary adversary` plus
`1 / 2 ^ n` (using `uniform_units_bind_le_uniform_zmod` and
`isBindingCollision_pedersenScheme_zero_eq_false` to avoid any `1 / q` loss). -/
theorem succProbability_pedersenBindingGame_pedersenKeyDistProb_le (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool →
      ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) :
    Game.succProbability
      (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup) adversary n) ≤
      Game.succProbability (F.discreteLogGame setup (F.pedersenToDLAdversary adversary) n) +
        1 / 2 ^ n := by
  let bindAt (d : F.Desc) (h : F.Carrier d) : Game :=
    (ProbComp.eval (adversary n (F.pedersenScheme.encodeKey ⟨d, h⟩))).bind fun out =>
      PMF.pure (F.pedersenScheme.isBindingCollision ⟨d, h⟩ out)
  let Gunits : Game := (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
      bindAt d ((u : ZMod (F.order d)) • F.generator d)
  have hhop : Game.advantage
      (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup) adversary n) Gunits ≤
        1 / 2 ^ n := by
    simp only [CommitmentScheme.bindingGame, pedersenKeyDistProb, Gunits, bindAt,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
    peel_binds d
    exact F.advantage_bind_pedersenKeyGenProb_units_le n d fun key =>
      (ProbComp.eval (adversary n (F.pedersenScheme.encodeKey key))).bind fun out =>
        PMF.pure (F.pedersenScheme.isBindingCollision key out)
  have hmono : Game.succProbability Gunits ≤
      Game.succProbability (F.discreteLogGame setup (F.pedersenToDLAdversary adversary) n) := by
    simp only [Gunits, discreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine Game.succProbability_bind_mono_on_support (setup n) fun d _ => ?_
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    refine (uniform_units_bind_le_uniform_zmod
      (f := fun u : (ZMod (F.order d))ˣ => bindAt d ((u : ZMod (F.order d)) • F.generator d))
      (g := fun α : ZMod (F.order d) =>
        (ProbComp.eval (F.pedersenToDLAdversary adversary n
          (d, F.encode d (α • F.generator d)))).bind fun out =>
            PMF.pure (decide ((ofBits out : ZMod (F.order d)) = α)))
      0 ?_ ?_).trans_eq (add_zero _)
    · simp only [zero_smul, F.pedersenToDLAdversary_encode, pedersenToDL, pedersenCollisionOf,
        F.isBindingCollision_pedersenScheme_zero_eq_false, Bool.false_eq_true, ↓reduceIte,
        sub_self, inv_zero, mul_zero, ZMod.val_zero, ofBits_bits, Nat.cast_zero, decide_true,
        map_bind, bind_map_left, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
    · intro u
      rw [add_zero]
      simp only [bindAt, F.pedersenToDLAdversary_encode, pedersenToDL, map_bind, bind_map_left,
        map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine Game.succProbability_bind_mono_on_support _ fun out _ => ?_
      cases hcoll : F.pedersenScheme.isBindingCollision
          ⟨d, (u : ZMod (F.order d)) • F.generator d⟩ out
      · simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toNNReal_zero, zero_le]
      · have hc : (F.pedersen d).isBindingCollision ((u : ZMod (F.order d)) • F.generator d)
            (F.pedersenCollisionOf d ((u : ZMod (F.order d)) • F.generator d) out) = true := by
          rw [F.isBindingCollision_pedersenCollisionOf, hcoll]
        simp only [F.inv_mul_eq_of_isBindingCollision_pedersen hc, ofBits_bits,
          ZMod.natCast_zmod_val, decide_true, le_rfl]
  exact (Game.succProbability_le_add_of_advantage_le hhop).trans (add_le_add hmono le_rfl)

/-- **Computational binding (`CommitmentScheme.Binding`) of `pedersenScheme` under
`pedersenKeyDistProb` and the discrete-logarithm assumption**. -/
theorem DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) :
    F.pedersenScheme.Binding (F.pedersenKeyDistProb setup) := by
  intro adversary hA
  have hdl := hDL (F.pedersenToDLAdversary adversary) (F.isPPTOn_pedersenToDLAdversary hA)
  negligible using fun n =>
    F.succProbability_pedersenBindingGame_pedersenKeyDistProb_le setup adversary n

end Cslib.Crypto.PrimeOrderGroupFamily
