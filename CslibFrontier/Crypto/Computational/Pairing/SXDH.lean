/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Sub-exponential DDH and Symmetric External Diffie-Hellman (`SubExpSXDH`)

Defines word-level DDH ensembles (`ddhRealWordEnsemble`, `ddhRandomWordEnsemble`), sub-exponential
circuit DDH (`PrimeOrderGroupFamily.SubExpDDH`), sub-exponential Symmetric External Diffie-Hellman
on pairing group families (`PairingGroupFamily.SubExpSXDH`), and the bundled efficient prime-order
pairing setup (`PrimePairingSetup`) with its specialized assumption `SubExpSXDH`, following
[JainLinSahai2021] (§1.1 p. 2, Definition 2.1 p. 5, Theorem 5.2 p. 21, and Theorem 5.5 p. 22) and
[BonehShoup2023] (Attack Game 10.6 and Definition 10.8, pp. 410-411; Section 15.4, p. 625).

All definitions reuse `PrimeOrderGroupFamily.encDDHInput`, `ddhRealTupleLaw`, `ddhRandomTupleLaw`,
`BiDecodablePairingGroupFamily`, and `SubExpCircuitIndistinguishable` with zero duplication.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ddhRealWordEnsemble`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhRandomWordEnsemble`: real and random DDH word ensembles
  encoded via `PrimeOrderGroupFamily.encDDHInput`.
* `Cslib.Crypto.PrimeOrderGroupFamily.expectedInvOrder`: expected inverse group order
  `E_{d ← setup κ}[1 / order d]` as an `NNReal`.
* `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH`: sub-exponential De Morgan circuit DDH assumption
  on a prime-order group family.
* `Cslib.Crypto.PairingGroupFamily.SubExpSXDH`: sub-exponential SXDH assumption asserting
  `SubExpDDH` in both source groups `P.G₀` and `P.G₁.toFamily`.
* `Cslib.Crypto.PrimePairingSetup`: efficient prime-order asymmetric bilinear group generator
  bundling a `BiDecodablePairingGroupFamily`, strict-PPT `setup`, and shared deterministic prime
  order `primeOrder` (with primality and polynomial-time computability of `primeOrder` derived
  automatically).
* `Cslib.Crypto.PrimePairingSetup.HasBitLength`: exact `κ`-bit prime-order schedule predicate
  `2 ^ κ ≤ primeOrder κ < 2 ^ (κ + 1)` for `κ ≥ 1`.
* `Cslib.Crypto.SubExpSXDH`: sub-exponential SXDH over a `PrimePairingSetup`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.cdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.discreteLog`: sub-exponential circuit DDH implies
  uniform strict-PPT `DDH`, `CDH`, and `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.expected_inv_order_le_of_circuitIndistinguishableAt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.exists_width_exp_and_expected_inv_order_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SubExpDDH.eventually_expected_inv_order_le`: concrete and
  sub-exponential upper bounds on expected inverse group order from circuit DDH.
* `Cslib.Crypto.PrimeOrderGroupFamily.not_subExpDDH_const`: constant setups refute `SubExpDDH`.
* `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.ddh_left`,
  `Cslib.Crypto.PairingGroupFamily.SubExpSXDH.ddh_right`,
  `Cslib.Crypto.PairingGroupFamily.not_subExpSXDH_of_symmetric`,
  `Cslib.Crypto.PairingGroupFamily.not_subExpSXDH_const`: uniform DDH implications and refutations
  on symmetric pairings and constant setups.
* `Cslib.Crypto.PrimePairingSetup.primeOrder_prime`,
  `Cslib.Crypto.PrimePairingSetup.primeOrder_poly`,
  `Cslib.Crypto.PrimePairingSetup.exists_desc_len_le`,
  `Cslib.Crypto.PrimePairingSetup.length_encDesc_le_descLenBound`,
  `Cslib.Crypto.PrimePairingSetup.polynomiallyBounded_descLenBound`,
  `Cslib.Crypto.PrimePairingSetup.expected_inv_order_eq`,
  `Cslib.Crypto.PrimePairingSetup.expected_inv_order_le_inv_two_pow`: derived primality,
  deterministic polynomial-time computability of `primeOrder`, description-length bounds, and
  inverse-order bounds from `setup_ppt`, `setup_order_eq`, and `HasBitLength`.
* `Cslib.Crypto.SubExpSXDH.ddh_left`, `Cslib.Crypto.SubExpSXDH.ddh_right`,
  `Cslib.Crypto.SubExpSXDH.not_of_symmetric`, `Cslib.Crypto.SubExpSXDH.not_of_const`: consequences
  and refutations for `SubExpSXDH` on `PrimePairingSetup`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], §1.1 (p. 2), Definition 2.1 (p. 5), Theorem 5.2 (p. 21), and
  Theorem 5.5 (p. 22) (arXiv:2008.09317v1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 10.6 and Definition 10.8 (pp. 410-411), and
  Section 15.4 (Definition 15.2 and equation (15.8), p. 625).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-! ### Encoded DDH word ensembles -/

/-- Real DDH word ensemble over `F` and setup law `setup`: draw `d ← setup κ` and a real DDH
triple `(u, v, w) ← F.ddhRealTupleLaw d`, then encode `(1^κ, d, u, v, w)` via `F.encDDHInput`. -/
@[expose] noncomputable def ddhRealWordEnsemble (setup : ℕ → PMF F.Desc) (κ : ℕ) :
    PMF (List Bool) :=
  (setup κ).bind fun d =>
    (F.ddhRealTupleLaw d).map fun (u, v, w) => F.encDDHInput ⟨⟨κ, d, u, v⟩, w⟩

/-- Random DDH word ensemble over `F` and setup law `setup`: draw `d ← setup κ` and a random
triple `(u, v, w) ← F.ddhRandomTupleLaw d`, then encode `(1^κ, d, u, v, w)` via
`F.encDDHInput`. -/
@[expose] noncomputable def ddhRandomWordEnsemble (setup : ℕ → PMF F.Desc) (κ : ℕ) :
    PMF (List Bool) :=
  (setup κ).bind fun d =>
    (F.ddhRandomTupleLaw d).map fun (u, v, w) => F.encDDHInput ⟨⟨κ, d, u, v⟩, w⟩

/-! ### Sub-exponential circuit DDH assumption and uniform / order consequences -/

/-- **Sub-exponential circuit DDH assumption** ([JainLinSahai2021], §1.1 p. 2 and Definition 2.1
p. 5; [BonehShoup2023], Attack Game 10.6 and Definition 10.8, pp. 410-411): there exists a
polynomially bounded bit-width schedule `width` such that the real and random encoded DDH word
ensembles over `F` and `setup` are sub-exponentially indistinguishable against De Morgan circuits
(`SubExpCircuitIndistinguishable`). -/
@[expose] def SubExpDDH (setup : ℕ → PMF F.Desc) : Prop :=
  ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
    SubExpCircuitIndistinguishable width
      (F.ddhRealWordEnsemble setup)
      (F.ddhRandomWordEnsemble setup)

private theorem ddhRealGame_eq_bind_word (setup : ℕ → PMF F.Desc)
    (distinguisher : F.DDHDistinguisher) (ext : List Bool → ProbComp Bool)
    (hext : ∀ x : F.DDHInput,
      ProbComp.eval (ext (F.encDDHInput x)) =
        ProbComp.eval
          (distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic
            x.candidateShared))
    (κ : ℕ) :
    F.ddhRealGame setup distinguisher κ =
      distinguishingGame (F.ddhRealWordEnsemble setup κ) ext := by
  rw [distinguishingGame_eq_bind]
  simp only [ddhRealGame_eq, Game.withSetup, ddhRealExperiment, ddhRealWordEnsemble,
    ddhRealTupleLaw, ProbComp.eval_uniform, pmf_norm]
  refine congrArg _ (funext fun d =>
    congrArg _ (funext fun a =>
      congrArg _ (funext fun b =>
        (hext ⟨⟨κ, d, a • F.generator d, b • F.generator d⟩,
          (a * b) • F.generator d⟩).symm)))

private theorem ddhRandomGame_eq_bind_word (setup : ℕ → PMF F.Desc)
    (distinguisher : F.DDHDistinguisher) (ext : List Bool → ProbComp Bool)
    (hext : ∀ x : F.DDHInput,
      ProbComp.eval (ext (F.encDDHInput x)) =
        ProbComp.eval
          (distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic
            x.candidateShared))
    (κ : ℕ) :
    F.ddhRandomGame setup distinguisher κ =
      distinguishingGame (F.ddhRandomWordEnsemble setup κ) ext := by
  rw [distinguishingGame_eq_bind]
  simp only [ddhRandomGame_eq, Game.withSetup, ddhRandomExperiment, ddhRandomWordEnsemble,
    ddhRandomTupleLaw, ProbComp.eval_uniform, pmf_norm]
  refine congrArg _ (funext fun d =>
    congrArg _ (funext fun a =>
      congrArg _ (funext fun b =>
        congrArg _ (funext fun c =>
          (hext ⟨⟨κ, d, a • F.generator d, b • F.generator d⟩, c • F.generator d⟩).symm))))

/-- **Sub-exponential circuit DDH implies uniform strict-PPT `DDH`** ([JainLinSahai2021],
Definition 2.1, p. 5; [BonehShoup2023], Definition 10.8, pp. 410-411). -/
theorem SubExpDDH.ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.SubExpDDH setup) : F.DDH setup := by
  obtain ⟨width, hwidth, hsubexp⟩ := h
  have hci := hsubexp.computationallyIndistinguishable hwidth
  intro distinguisher hD
  obtain ⟨ext, hextPPT, hext⟩ := hD.exists_bool_extension
  have htest : IsPPTOn (encProd encUnary encBits) encBool fun p => ext p.2 :=
    hextPPT.preprocess (ComputableInPolyTime.snd encUnary encBits)
  have hneg := hci (fun _ bs => ext bs) htest
  refine hneg.congr fun κ => ?_
  rw [F.ddhRealGame_eq_bind_word setup distinguisher ext hext κ,
    F.ddhRandomGame_eq_bind_word setup distinguisher ext hext κ]

/-- Sub-exponential circuit DDH implies uniform strict-PPT `CDH`. -/
theorem SubExpDDH.cdh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.SubExpDDH setup) : F.CDH setup :=
  h.ddh.toCDH

/-- Sub-exponential circuit DDH implies uniform strict-PPT `DiscreteLog`. -/
theorem SubExpDDH.discreteLog {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : F.SubExpDDH setup) : F.DiscreteLog setup :=
  h.cdh.discreteLog

/-- Expected inverse group order `E_{d ← setup κ}[1 / order d]` as an `NNReal`. -/
@[expose] noncomputable def expectedInvOrder (setup : ℕ → PMF F.Desc) (κ : ℕ) : ℝ≥0 :=
  (∑' d, setup κ d * (F.order d : ℝ≥0∞)⁻¹).toNNReal

/-- **Concrete expected inverse-order bound from circuit DDH**: there is a monotone polynomially
bounded circuit-size schedule `p` (depending only on `F`) such that any concrete
`CircuitIndistinguishableAt w (p w) err` bound between the real and random DDH word ensembles
bounds `F.expectedInvOrder setup κ` by `2 * err`. -/
theorem expected_inv_order_le_of_circuitIndistinguishableAt :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {setup : ℕ → PMF F.Desc} {κ w : ℕ} {err : ℝ≥0},
        CircuitIndistinguishableAt w (p w) err
          (F.ddhRealWordEnsemble setup κ) (F.ddhRandomWordEnsemble setup κ) →
        F.expectedInvOrder setup κ ≤ 2 * err := by
  have hdet : ComputableInPolyTime
      (fun x : F.DDHInput =>
        decide (F.encode x.groupParameters x.leftPublic = F.encode x.groupParameters 0) &&
          decide (F.encode x.groupParameters x.candidateShared = F.encode x.groupParameters 0))
      F.encDDHInput encBool := by
    fun_prop
  obtain ⟨g, hg, hagree⟩ := hdet.exists_bool_extension
  have hV : ComputableInPolyTime (fun p : Unit × List Bool => g p.2)
      (encProd encUnit encBits) encBool :=
    hg.comp (ComputableInPolyTime.snd encUnit encBits)
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hp₀⟩ :=
    CircuitIndistinguishableAt.advantage_le_of_computableInPolyTime hV
  refine ⟨fun w => p₀ ((encUnit ()).length + (2 * w + 1)), by fun_prop,
    fun a b hab => hp₀Mono (by omega), fun {setup κ w err} hind => ?_⟩
  let realF (d : F.Desc) : Game :=
    (F.ddhRealTupleLaw d).map fun (u, v, w) => g (F.encDDHInput ⟨⟨κ, d, u, v⟩, w⟩)
  let randF (d : F.Desc) : Game :=
    (F.ddhRandomTupleLaw d).map fun (u, v, w) => g (F.encDDHInput ⟨⟨κ, d, u, v⟩, w⟩)
  have hbound : (∑' d, setup κ d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.advantage ((setup κ).bind realF) ((setup κ).bind randF) := by
    refine F.expected_inv_order_le_two_mul_advantage_of_inv_sq (setup κ) realF randF
      (fun d => ?_) (fun d => ?_)
    · simp only [realF, ddhRealTupleLaw, PMF.map_bind, PMF.pure_map, hagree,
        (F.encode_injective _).eq_iff, smul_eq_zero, F.generator_ne_zero, or_false,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      have hcond (a b : ZMod (F.order d)) :
          (decide (a = 0) && decide (a * b = 0)) = decide (a = 0) := by
        by_cases ha : a = 0 <;> simp [ha]
      simp only [hcond, PMF.bind_const]
      simpa only [ZMod.card, eq_comm (a := (0 : ZMod (F.order d)))] using
        Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (F.order d))
    · simp only [randF, ddhRandomTupleLaw, PMF.map_bind, PMF.pure_map, hagree,
        (F.encode_injective _).eq_iff, smul_eq_zero, F.generator_ne_zero, or_false,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_const]
      rw [Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true,
        PMF.uniformOfFintype_apply, ZMod.card]
  have hreal : (setup κ).bind realF = (F.ddhRealWordEnsemble setup κ).map g := by
    simp only [realF, ddhRealWordEnsemble, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hrand : (setup κ).bind randF = (F.ddhRandomWordEnsemble setup κ).map g := by
    simp only [randF, ddhRandomWordEnsemble, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hreal, hrand] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (hp₀ () hind) (by norm_num))

/-- **Sub-exponential expected inverse-order bound paired with `SubExpDDH` witness**: extracts a
polynomially bounded bit width `width` and reciprocal exponent `d` at which both the sub-exponential
DDH bound and `F.expectedInvOrder setup κ ≤ 2 * (2 ^ Nat.nthRoot d κ)⁻¹` hold simultaneously. -/
theorem SubExpDDH.exists_width_exp_and_expected_inv_order_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (h : F.SubExpDDH setup) :
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ ∃ d : ℕ,
      SubExpCircuitIndistinguishableWithExp d width
        (F.ddhRealWordEnsemble setup) (F.ddhRandomWordEnsemble setup) ∧
      ∀ᶠ κ in atTop,
        F.expectedInvOrder setup κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ := by
  obtain ⟨width, hwidth, d, hsub⟩ := h
  obtain ⟨p, hpPoly, -, hp⟩ := F.expected_inv_order_le_of_circuitIndistinguishableAt
  obtain ⟨C, k, hCk⟩ := polynomiallyBounded_iff_le.mp (hpPoly.comp hwidth)
  refine ⟨width, hwidth, d, hsub, ?_⟩
  filter_upwards [hsub.2.2.2, Nat.eventually_mul_pow_le_two_pow_nthRoot hsub.1 C k] with
    κ hκ hbig
  exact hp ((hκ (Nat.nthRoot d κ) (Nat.pow_nthRoot_le (Or.inl hsub.1.ne'))).mono
    ((hCk κ).trans hbig) le_rfl)

/-- **Sub-exponential expected inverse-order bound from `SubExpDDH`**: under `F.SubExpDDH setup`,
there exists `d ≥ 1` such that eventually
`F.expectedInvOrder setup κ ≤ 2 * (2 ^ Nat.nthRoot d κ)⁻¹`. -/
theorem SubExpDDH.eventually_expected_inv_order_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (h : F.SubExpDDH setup) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ᶠ κ in atTop,
      F.expectedInvOrder setup κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d κ)⁻¹ := by
  obtain ⟨_, _, d, hsub, hinv⟩ := h.exists_width_exp_and_expected_inv_order_le
  exact ⟨d, hsub.1, hinv⟩

/-- **Non-vacuity of `SubExpDDH`**: no constant group setup satisfies `SubExpDDH`. -/
theorem not_subExpDDH_const (desc : F.Desc) : ¬ F.SubExpDDH (fun _ => PMF.pure desc) := fun h =>
  not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order desc).ne_zero))
    h.ddh.negligible_inv_order

end PrimeOrderGroupFamily

/-! ### Sub-exponential SXDH over `PairingGroupFamily` -/

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- **Sub-exponential Symmetric External Diffie-Hellman (`SubExpSXDH`)** over a pairing group
family `P` and setup law `setup` ([JainLinSahai2021], §1.1 p. 2, Definition 2.1 p. 5, Theorem 5.5
p. 22; [BonehShoup2023], Attack Game 10.6 and Definition 10.8, pp. 410-411, and Section 15.4,
p. 625): sub-exponential circuit DDH holds in both source groups `P.G₀` and `P.G₁.toFamily`. -/
@[expose] def SubExpSXDH (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  P.G₀.SubExpDDH setup ∧ P.G₁.toFamily.SubExpDDH setup

/-- `SubExpSXDH` implies uniform strict-PPT `DDH` in the first source group `P.G₀`. -/
theorem SubExpSXDH.ddh_left {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    (h : P.SubExpSXDH setup) : P.G₀.DDH setup :=
  h.1.ddh

/-- `SubExpSXDH` implies uniform strict-PPT `DDH` in the second source group `P.G₁.toFamily`. -/
theorem SubExpSXDH.ddh_right {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    (h : P.SubExpSXDH setup) : P.G₁.toFamily.DDH setup :=
  h.2.ddh

/-- **Symmetric pairings refute `SubExpSXDH`** ([BonehShoup2023], Section 15.4, equation (15.8),
p. 625): whenever `P.G₁ = P.G₀.self`, `P.SubExpSXDH setup` fails for every setup law `setup`. -/
theorem not_subExpSXDH_of_symmetric (hsym : P.G₁ = P.G₀.self) (setup : ℕ → PMF P.G₀.Desc) :
    ¬ P.SubExpSXDH setup :=
  fun h => P.not_ddh_of_symmetric hsym setup h.ddh_left

/-- **Constant setups refute `SubExpSXDH`**: for every fixed group description `d`,
`P.SubExpSXDH (fun _ => PMF.pure d)` is false. -/
theorem not_subExpSXDH_const (d : P.G₀.Desc) : ¬ P.SubExpSXDH (fun _ => PMF.pure d) :=
  fun h => P.G₀.not_subExpDDH_const d h.1

end PairingGroupFamily

/-! ### Bundled efficient prime-order pairing setup (`PrimePairingSetup`) and `SubExpSXDH` -/

/-- **Shared efficient prime-order bilinear group generator** ([JainLinSahai2021], §1.1 p. 2,
Theorem 5.2 p. 21, Theorem 5.5 p. 22, Appendix B p. 38): packages a
`BiDecodablePairingGroupFamily` `P`, a uniform strict-PPT setup algorithm
`setup : ℕ → ProbComp P.G₀.Desc`, and a shared deterministic prime order `primeOrder : ℕ → ℕ`
attained by every supported group description at parameter `κ`.

Because `setup_order_eq` fixes one deterministic `primeOrder κ` across all coin tapes of the
strict-PPT `setup`, both primality (`PrimePairingSetup.primeOrder_prime`) and deterministic
polynomial-time computability (`PrimePairingSetup.primeOrder_poly`) follow automatically from
`setup_ppt`, `setup_order_eq`, `P.G₀.prime_order`, and `P.G₀.computableInPolyTime_order`.
Separating the `κ`-bit growth contract (`PrimePairingSetup.HasBitLength`) from the structure keeps
`PrimePairingSetup` concretely inhabitable by small test setups (and prevents `κ = 0` vacuity since
`1` is not prime); combined with `HasBitLength`, deterministic `primeOrder` requires deterministic
polynomial-time `κ`-bit prime generation (stronger than randomized PPT group generation). -/
structure PrimePairingSetup where
  /-- Underlying bi-decodable asymmetric pairing group family (`G₀`, `G₁`, `GT`). -/
  P : BiDecodablePairingGroupFamily
  /-- Uniform strict-PPT setup algorithm sampling group parameters on unary `1^κ`. -/
  setup : ℕ → ProbComp P.G₀.Desc
  /-- Uniform strict-PPT certificate for `setup`. -/
  setup_ppt : IsPPTOn encUnary P.G₀.encDesc setup
  /-- Deterministic prime order shared by `G₀`, `G₁`, and `GT` at security parameter `κ`. -/
  primeOrder : ℕ → ℕ
  /-- Every group description sampled by `setup κ` has order `primeOrder κ`. -/
  setup_order_eq : ∀ κ d, d ∈ (ProbComp.eval (setup κ)).support → P.G₀.order d = primeOrder κ

namespace PrimePairingSetup

variable (S : PrimePairingSetup)

/-- The `PMF` law of `S.setup κ`. -/
@[expose] noncomputable def setupLaw (κ : ℕ) : PMF S.P.G₀.Desc :=
  ProbComp.eval (S.setup κ)

/-- Exact `κ`-bit prime-order contract (`2 ^ κ ≤ primeOrder κ < 2 ^ (κ + 1)` for every `κ ≥ 1`,
matching [JainLinSahai2021] Theorem 5.5 p. 22 while avoiding the non-prime `κ = 0` edge case). -/
@[expose] def HasBitLength : Prop :=
  ∀ κ, 1 ≤ κ → 2 ^ κ ≤ S.primeOrder κ ∧ S.primeOrder κ < 2 ^ (κ + 1)

/-- Every supported description of `S.setupLaw κ` has order equal to `S.primeOrder κ`. -/
theorem order_eq_primeOrder {κ : ℕ} {d : S.P.G₀.Desc} (hd : d ∈ (S.setupLaw κ).support) :
    S.P.G₀.order d = S.primeOrder κ :=
  S.setup_order_eq κ d hd

/-- Primality of `S.primeOrder κ`, derived from `S.setup_order_eq` and `S.P.G₀.prime_order` via
non-emptiness of `(S.setupLaw κ).support`. -/
instance primeOrder_prime (κ : ℕ) : Fact (Nat.Prime (S.primeOrder κ)) := by
  obtain ⟨d, hd⟩ := (S.setupLaw κ).support_nonempty
  exact ⟨S.order_eq_primeOrder hd ▸ S.P.G₀.prime_order d⟩

/-- `S.primeOrder` is deterministically computable in polynomial time from unary `1^κ` into binary
`encNat`, derived by evaluating a total seeded evaluator for `S.setup_ppt` on the empty coin tape
and applying `S.P.G₀.computableInPolyTime_order`. -/
theorem primeOrder_poly : ComputableInPolyTime S.primeOrder encUnary encNat := by
  obtain ⟨_, _, evaluate, heval, hsupp, _⟩ := S.setup_ppt.exists_total_seeded_evaluator
  have hord : S.primeOrder = fun κ => S.P.G₀.order (evaluate κ []) :=
    funext fun κ => (S.setup_order_eq κ (evaluate κ []) (hsupp κ [])).symm
  rw [hord]
  have hpair : ComputableInPolyTime (fun κ : ℕ => (κ, ([] : List Bool)))
      encUnary (encProd encUnary encBits) := by
    fun_prop
  exact S.P.G₀.computableInPolyTime_order_comp (heval.comp hpair)

/-- Every supported description of `S.setupLaw κ` has polynomially bounded encoded length (derived
directly from `S.setup_ppt.length_le`). -/
theorem exists_desc_len_le :
    ∃ c e : ℕ, ∀ κ d, d ∈ (S.setupLaw κ).support →
      (S.P.G₀.encDesc d).length ≤ c * (κ + 1) ^ e := by
  obtain ⟨c, e, hlen⟩ := S.setup_ppt.length_le
  refine ⟨c, e, fun κ d hd => ?_⟩
  simpa only [encUnary_apply, List.length_replicate] using hlen κ d hd

/-- Uniform polynomial description-length upper bound extracted from `S.setup_ppt`. -/
noncomputable def descLenBound (κ : ℕ) : ℕ :=
  S.exists_desc_len_le.choose * (κ + 1) ^ S.exists_desc_len_le.choose_spec.choose

/-- `S.descLenBound` is polynomially bounded in `κ`. -/
theorem polynomiallyBounded_descLenBound : PolynomiallyBounded S.descLenBound := by
  unfold descLenBound
  fun_prop

/-- Every description in the support of `S.setupLaw κ` has encoded length at most
`S.descLenBound κ`. -/
theorem length_encDesc_le_descLenBound {κ : ℕ} {d : S.P.G₀.Desc}
    (hd : d ∈ (S.setupLaw κ).support) :
    (S.P.G₀.encDesc d).length ≤ S.descLenBound κ :=
  S.exists_desc_len_le.choose_spec.choose_spec κ d hd

/-- On a `PrimePairingSetup`, the expected inverse group order equals `(S.primeOrder κ)⁻¹`. -/
@[simp]
theorem expected_inv_order_eq (κ : ℕ) :
    S.P.G₀.expectedInvOrder S.setupLaw κ = (S.primeOrder κ : ℝ≥0)⁻¹ := by
  unfold PrimeOrderGroupFamily.expectedInvOrder
  have hterm :
      (fun d => S.setupLaw κ d * (S.P.G₀.order d : ℝ≥0∞)⁻¹) =
        fun d => S.setupLaw κ d * (S.primeOrder κ : ℝ≥0∞)⁻¹ := by
    funext d
    by_cases hd : d ∈ (S.setupLaw κ).support
    · rw [S.order_eq_primeOrder hd]
    · simp [(PMF.apply_eq_zero_iff (S.setupLaw κ) d).mpr hd]
  rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]

/-- Under `S.HasBitLength`, the expected inverse group order is at most `(2 ^ κ)⁻¹` for every
`κ ≥ 1`. -/
theorem expected_inv_order_le_inv_two_pow (hbits : S.HasBitLength) {κ : ℕ} (hκ : 1 ≤ κ) :
    S.P.G₀.expectedInvOrder S.setupLaw κ ≤ ((2 : ℝ≥0) ^ κ)⁻¹ := by
  rw [S.expected_inv_order_eq]
  have hle : ((2 : ℝ≥0) ^ κ) ≤ (S.primeOrder κ : ℝ≥0) := by
    exact_mod_cast (hbits κ hκ).1
  exact inv_anti₀ (by positivity) hle

end PrimePairingSetup

/-- **Sub-exponential Symmetric External Diffie-Hellman (`SubExpSXDH`)** over an efficient
prime-order pairing setup `S : PrimePairingSetup` ([JainLinSahai2021], §1.1 p. 2, Definition 2.1
p. 5, Theorem 5.2 p. 21, Theorem 5.5 p. 22; [BonehShoup2023], Attack Game 10.6 and Definition 10.8,
pp. 410-411, and Section 15.4, p. 625): asserts `SubExpDDH` in both source groups `S.P.G₀` and
`S.P.G₁.toFamily` under `S.setupLaw`. -/
@[expose] def SubExpSXDH (S : PrimePairingSetup) : Prop :=
  S.P.toPairingGroupFamily.SubExpSXDH S.setupLaw

namespace SubExpSXDH

variable {S : PrimePairingSetup}

/-- Extract `SubExpDDH` in the first source group `S.P.G₀`. -/
theorem left (h : SubExpSXDH S) : S.P.G₀.SubExpDDH S.setupLaw :=
  h.1

/-- Extract `SubExpDDH` in the second source group `S.P.G₁.toFamily`. -/
theorem right (h : SubExpSXDH S) : S.P.G₁.toFamily.SubExpDDH S.setupLaw :=
  h.2

/-- `SubExpSXDH` implies uniform strict-PPT `DDH` in `S.P.G₀`. -/
theorem ddh_left (h : SubExpSXDH S) : S.P.G₀.DDH S.setupLaw :=
  h.1.ddh

/-- `SubExpSXDH` implies uniform strict-PPT `DDH` in `S.P.G₁.toFamily`. -/
theorem ddh_right (h : SubExpSXDH S) : S.P.G₁.toFamily.DDH S.setupLaw :=
  h.2.ddh

/-- **Symmetric pairings refute `SubExpSXDH`** on every `PrimePairingSetup` with
`S.P.G₁ = S.P.G₀.self`. -/
theorem not_of_symmetric (S : PrimePairingSetup) (hsym : S.P.G₁ = S.P.G₀.self) :
    ¬ SubExpSXDH S :=
  S.P.toPairingGroupFamily.not_subExpSXDH_of_symmetric hsym S.setupLaw

/-- **Constant setups refute `SubExpSXDH`** on every `PrimePairingSetup` whose setup always outputs
one fixed group description `d`. -/
theorem not_of_const (S : PrimePairingSetup) (d : S.P.G₀.Desc)
    (hconst : ∀ κ, S.setupLaw κ = PMF.pure d) : ¬ SubExpSXDH S := by
  intro h
  have heq : S.setupLaw = fun _ => PMF.pure d := funext hconst
  rw [SubExpSXDH, heq] at h
  exact S.P.toPairingGroupFamily.not_subExpSXDH_const d h

end SubExpSXDH

end Cslib.Crypto
