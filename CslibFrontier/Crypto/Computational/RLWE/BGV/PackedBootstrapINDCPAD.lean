/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.LeveledINDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.BGV.PackedBootstrap

import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapNoise
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zero-Slack IND-CPA^D Equivalence for Packed SIMD Bootstrapped BGV

Extends the budget-gated leveled BGV `IND-CPA^D` instantiation of
`CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledINDCPAD.lean` with Halevi–Shoup packed SIMD
self-bootstrapping over `PrimePowerCRT` from
`CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean`, obtaining an unbounded-depth,
zero-slack (`δ = 0`) exact equivalence between `IND-CPA^D` and passive `IND-CPA`
([LiMicciancio2021], [BrakerskiGentryVaikuntanathan2014], [Gentry2009], [GentryHaleviSmart2012],
[HaleviShoup2014], [HaleviShoup2018], [SmartVercauteren2014]):

1. **Compositional parameters, keys, operations, and metadata** (`PackedBootstrapParams`,
   `PackedBootstrapEvalKeys`, `PackedBootstrapOp`, `PackedBootstrapLawBounds`,
   `bgvPackedBootMarginOk`, `bgvPackedBootstrapStepMeta`): wraps `BGV.LeveledParams`,
   `BGV.LeveledEvalKeys`, `BGV.LeveledOp`, `BGV.LeveledLawBounds`, and
   `RLWE.PackedBootstrapKeys` without duplicating any leveled type or operation, adding a
   `.packedBootstrap` operation that refreshes a level-`0` ciphertext meeting the computable
   modulus-switching margin `bgvPackedBootMarginOk` back to top level `Fin.last L` with noise
   budget `max B.P.freshBd B.bootNoiseBd`.
2. **Key generation, scheme, and exact zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`bgvPackedBootstrapKeyGen`, `bgvPackedBootstrapEvalPlain`, `bgvPackedBootstrapEvalCt`,
   `bgvPackedBootstrapScheme`, `bgvPackedBootstrapIdealDecComp`, `ValidPackedBootstrapEvalKeys`,
   `ValidPackedBootstrapState`, `validPackedBootstrapPair_eval`,
   `bgvPackedBootstrap_indCPADSmudgingContract`, `indCPADRealGame_bgvPackedBootstrap_eq_indCPAGame`,
   `indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage`,
   `indCPADGuessGame_bgvPackedBootstrap_eq_indCPAGuessGame`): reuses `BGV.bgvLeveledKeyGen` and
   `BGV.bgvPackedBootstrapKeyLaw` for key sampling, delegates encryption, decryption, `ValidPair`,
   and all `.leveled` operations directly to
   `CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledINDCPAD.lean`, proves `.packedBootstrap`
   soundness via `BGV.bgvPackedBootstrapWith_phase_and_noise_le`, and applies
   `indCPADRealGame_eq_indCPADSimGame_of_zero` to obtain exact game-law equality for every
   adversary `A` with no bound on decryption queries or bootstrapping depth.
3. **Necessity: exact `Adv = 1` unguarded attack** (`bgvPackedBootstrapUnguardedScheme`,
   `bgvPackedBootstrapAddWrapAttackAdv`, `decQueryBounded_bgvPackedBootstrapAddWrapAttackAdv`,
   `indCPADAdvantage_bgvPackedBootstrapUnguarded_eq_one`): adds `.packedBootstrap` to
   `BGV.bgvUnguardedScheme` without the noise-budget gate and exhibits a `1`-decryption-query
   adversary for any `t = p ^ e` (`2 ≤ t`) achieving exact `indCPADAdvantage = 1` via `t`-fold
   homomorphic addition wrap-around at top level `P.q L`.

## Scope

* `indCPADRealGame_bgvPackedBootstrap_eq_indCPAGame` and
  `indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage` are exact statistical game-law
  equivalences to passive `IND-CPA`, not standalone computational security proofs. Obtaining a
  computational bound additionally requires restricting `Enc(m₀, m₁)` queries to equal effective
  metadata tags (since `enc` exposes `TrackedMeta` or `none`), an `IsOraclePPT` witness for
  `toPassiveAdversary`, and computational RLWE plus circular/KDM security assumptions covering the
  leveled keys (`rlk`, `autk`), the `p ^ (e + r)`-scaled packed bootstrapping keys (`rlk`, active
  `babyKeys`/`giantKeys`, `swapKey`), and the single packed bootstrapping ciphertext `bk`
  encrypting `castPoly s` modulo `p ^ (e + r)` under `castPoly s`.
* `bgvPackedBootstrapEvalCt` is `noncomputable` because `BGV.bgvPackedBootstrap` is
  `noncomputable`; leveled operations delegate directly to computable `BGV.bgvLeveledEvalCt`.
* Inherits the power-of-two cyclotomic setting `Negacyclic R (2 ^ m)` (`1 ≤ m`) with odd `p` and
  `ζ₀ : ZMod p` satisfying `ζ₀ ^ (2 ^ m) = -1` from
  `CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean`. All packed-bootstrapping
  parameter premises (`hn`, `hp`, `hq₀_mod`, `hcop`, `hQ_decomp`) and all five key error-law
  bounds (`bootRlk_le`, `bootBaby_le`, `bootGiant_le`, `bootSwap_le`, `bootBk_le`) are guarded by
  `bgvRefreshMarginOk (2 ^ m) p e r (P.q 0) q₀ P.secretBd (bgvMinNoiseBd P 0) = true →` and
  `bgvBudgetOk (P.q L) bootOutBd = true →`, because `.packedBootstrap` returns `none` whenever
  either gate fails on a reachable level-`0` ciphertext (and `bgvRefreshMarginOk` implies
  `0 < q₀ ∧ r ≠ 0`). Unused BSGS slot-`0` rotation keys (`j.val = 0`, `i.val = 0`) are filled
  deterministically with `⟨fun _ => ⟨0, 0⟩⟩` by `BGV.bgvPackedBootstrapKeyLaw` and are guarded by
  `j.val ≠ 0 →` / `i.val ≠ 0 →`. When `bgvBudgetOk (P.q L) P.freshBd = false`, `bgvEffMsg` collapses
  every message to `none` and exact equality holds for arbitrary unbounded laws, so the three
  equivalence theorems guard `PackedBootstrapLawBounds` on `bgvBudgetOk (P.q L) P.freshBd = true →`.
* `bgvPackedBootstrap` uses Beigel–Tarui digit extraction; Chen–Han specialization, RNS/NTT
  execution, and hoisting are out of scope. No asymptotic runtime claim is proved.
* `bgvPackedBootstrapUnguardedScheme` inherits symmetric-key uniform-mask encryption and default
  error outputs from `BGV.bgvUnguardedScheme`; invalid `.packedBootstrap` inputs (level `≠ 0` or
  arity `≠ 1`) return `⟨Fin.last L, ⟨0, 0⟩⟩` (and `0` on `evalPlain`).
* Witnesses `W1a`/`W1b`/`W2` use `m = 1` (`d = 2`, two distinct nonzero SIMD slots under
  `primePowerBatchEquiv` at `p = 5, ζ₀ = 2`) with `n₁ = n₂ = 1` and deterministic `PMF.pure` laws
  in `W1a`/`W1b` (and uniform `±1` secret/key-error laws in `W2`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.PackedBootstrapParams`,
  `Cslib.Crypto.RLWE.BGV.PackedBootstrapParams.bootNoiseBd`,
  `Cslib.Crypto.RLWE.BGV.PackedBootstrapParams.bootOutBd`,
  `Cslib.Crypto.RLWE.BGV.PackedBootstrapEvalKeys`, `Cslib.Crypto.RLWE.BGV.PackedBootstrapOp`,
  `Cslib.Crypto.RLWE.BGV.PackedBootstrapLawBounds`: compositional parameters, noise-budget
  accessors, evaluation keys, operations, and support bounds for packed bootstrapped BGV.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootMarginOk`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapStepMeta`: computable modulus-switching margin check
  and `.packedBootstrap` metadata transition.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapKeyGen`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapEvalPlain`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapEvalCt`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapScheme`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapIdealDecComp`: key generation, evaluation,
  `ApproxHEScheme`, and deterministic plaintext-only decryption simulator.
* `Cslib.Crypto.RLWE.BGV.ValidPackedBootstrapEvalKeys`,
  `Cslib.Crypto.RLWE.BGV.ValidPackedBootstrapState`: evaluation-key and `IND-CPA^D` state
  invariants extending `ValidEvalKeys` and `ValidPair`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapUnguardedScheme`,
  `Cslib.Crypto.RLWE.BGV.evalAddChain`,
  `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrapAddWrapAttackAdv`: unguarded packed bootstrapped BGV
  scheme, `k`-step homomorphic addition oracle program, and `1`-decryption-query `t`-fold addition
  wrap-around attack adversary.

## Main results

* `Cslib.Crypto.RLWE.BGV.validPackedBootstrapPair_eval`: preservation of `BGV.ValidPair` across
  all leveled operations and `.packedBootstrap`.
* `Cslib.Crypto.RLWE.BGV.bgvPackedBootstrap_indCPADSmudgingContract`: zero-slack (`δ = 0`)
  `INDCPADSmudgingContract` for `bgvPackedBootstrapScheme`.
* `Cslib.Crypto.RLWE.BGV.indCPADRealGame_bgvPackedBootstrap_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.BGV.indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.BGV.indCPADGuessGame_bgvPackedBootstrap_eq_indCPAGuessGame`: exact
  unbounded-depth zero-slack equivalence between real `IND-CPA^D` and passive `IND-CPA`.
* `Cslib.Crypto.RLWE.BGV.decQueryBounded_bgvPackedBootstrapAddWrapAttackAdv`,
  `Cslib.Crypto.RLWE.BGV.indCPADAdvantage_bgvPackedBootstrapUnguarded_eq_one`:
  `1`-decryption-query bound and exact `indCPADAdvantage = 1` attack on
  `bgvPackedBootstrapUnguardedScheme`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT, vol. 6, no. 3, pp. 1–36, 2014.
* [C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*][Gentry2009], STOC 2009,
  pp. 169–178, ACM, 2009.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012, LNCS 7237, pp. 465–482, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], CRYPTO 2014, Part I,
  LNCS 8616, pp. 554–571, Springer, 2014.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], CRYPTO 2018, Part I, LNCS 10991, pp. 93–120, Springer, 2018.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, Springer, 2021.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability ProbabilityTheory

/-! ### 1. Parameters, Keys, Operations, and Packed-Bootstrapping Metadata -/

/-- Parameters for budget-gated Halevi–Shoup packed SIMD self-bootstrapped BGV over plaintext
modulus `p ^ e` and power-of-two cyclotomic ring `Negacyclic R (2 ^ m)`, extending
`BGV.LeveledParams` with `r` digit-extraction steps, intermediate modulus `q₀`, BSGS dimensions
`n₁, n₂`, and a `p ^ (e + r)`-scaled `PackedBootstrapKeys` specification at top modulus `P.q L`. -/
structure PackedBootstrapParams (m L p e : ℕ) where
  /-- Cyclotomic exponent satisfies `1 ≤ m` (so `2 ^ m ≥ 2`). -/
  hm : 1 ≤ m
  /-- Odd prime-power base `p`. -/
  hpo : Odd p
  /-- Primitive `2 ^ (m + 1)`-th root of unity witness in `ZMod p`. -/
  ζ₀ : ZMod p
  /-- Defining relation `ζ₀ ^ (2 ^ m) = -1` in `ZMod p`. -/
  hζ₀ : ζ₀ ^ (2 ^ m) = -1
  /-- Underlying leveled BGV modulus chain, gadget, and noise-budget parameters. -/
  P : LeveledParams (2 ^ m) (p ^ e) L
  /-- Number of base-`p` digit-extraction steps during bootstrapping. -/
  r : ℕ
  /-- Intermediate low modulus used inside `BGV.bgvPackedBootstrap`. -/
  q₀ : ℕ
  /-- Baby-step dimension for BSGS `CoeffToSlot` / `SlotToCoeff`. -/
  n₁ : ℕ
  /-- Giant-step dimension for BSGS `CoeffToSlot` / `SlotToCoeff`. -/
  n₂ : ℕ
  /-- Gadget bit-width of the packed bootstrapping key-switching keys. -/
  bBoot : ℕ
  /-- Gadget length of the packed bootstrapping key-switching keys. -/
  ksLenBoot : ℕ
  /-- Coefficientwise `ℓ_∞` error bound on packed bootstrapping key-switching keys. -/
  bootKskBd : ℕ
  /-- Coefficientwise `ℓ_∞` error bound on the packed bootstrapping ciphertext `bk`. -/
  bkBd : ℕ
  /-- BSGS factorization `n₂ * n₁ = 2 ^ m / 2` (needed when `.packedBootstrap` is reachable). -/
  hn : bgvRefreshMarginOk (2 ^ m) p e r (P.q 0) q₀ P.secretBd (bgvMinNoiseBd P 0) = true →
    bgvBudgetOk (P.q L)
      (max P.freshBd (bgvPackedBootstrapNoise m p e r n₁ n₂ bBoot ksLenBoot bootKskBd bkBd q₀)) =
      true → n₂ * n₁ = 2 ^ m / 2
  /-- Primality of `p` (needed for `BFV.digitLiftPoly` when `.packedBootstrap` is reachable). -/
  hp : bgvRefreshMarginOk (2 ^ m) p e r (P.q 0) q₀ P.secretBd (bgvMinNoiseBd P 0) = true →
    bgvBudgetOk (P.q L)
      (max P.freshBd (bgvPackedBootstrapNoise m p e r n₁ n₂ bBoot ksLenBoot bootKskBd bkBd q₀)) =
      true → p.Prime
  /-- Congruence preserving plaintext residues modulo `p ^ e` when switching to `q₀`. -/
  hq₀_mod : bgvRefreshMarginOk (2 ^ m) p e r (P.q 0) q₀ P.secretBd (bgvMinNoiseBd P 0) = true →
    bgvBudgetOk (P.q L)
      (max P.freshBd (bgvPackedBootstrapNoise m p e r n₁ n₂ bBoot ksLenBoot bootKskBd bkBd q₀)) =
      true → q₀ ≡ P.q 0 [MOD p ^ e]
  /-- Coprimality between `p` and top modulus `P.q L` (when `.packedBootstrap` is reachable). -/
  hcop : bgvRefreshMarginOk (2 ^ m) p e r (P.q 0) q₀ P.secretBd (bgvMinNoiseBd P 0) = true →
    bgvBudgetOk (P.q L)
      (max P.freshBd (bgvPackedBootstrapNoise m p e r n₁ n₂ bBoot ksLenBoot bootKskBd bkBd q₀)) =
      true → Nat.Coprime p (P.q L)
  /-- Gadget completeness for packed bootstrapping keys at top modulus `P.q L`. -/
  hQ_decomp : bgvRefreshMarginOk (2 ^ m) p e r (P.q 0) q₀ P.secretBd (bgvMinNoiseBd P 0) = true →
    bgvBudgetOk (P.q L)
      (max P.freshBd (bgvPackedBootstrapNoise m p e r n₁ n₂ bBoot ksLenBoot bootKskBd bkBd q₀)) =
      true → P.q L ≤ 2 ^ (ksLenBoot * bBoot)

/-- Worst-case `ℓ_∞` noise bound `BGV.bgvPackedBootstrapNoise` produced by `.packedBootstrap`. -/
@[expose] def PackedBootstrapParams.bootNoiseBd {m L p e : ℕ}
    (B : PackedBootstrapParams m L p e) : ℕ :=
  bgvPackedBootstrapNoise m p e B.r B.n₁ B.n₂ B.bBoot B.ksLenBoot B.bootKskBd B.bkBd B.q₀

/-- Top-level output noise budget recorded by `.packedBootstrap`, clamped above `B.P.freshBd` so
`BGV.ValidTag` holds unconditionally (since `2 ^ m ≥ 2 ≠ 0`). -/
@[expose] def PackedBootstrapParams.bootOutBd {m L p e : ℕ}
    (B : PackedBootstrapParams m L p e) : ℕ :=
  max B.P.freshBd B.bootNoiseBd

/-- Evaluation keys for packed bootstrapped BGV: wraps `BGV.LeveledEvalKeys` and
`RLWE.PackedBootstrapKeys` at top modulus `q L`. -/
structure PackedBootstrapEvalKeys (m L : ℕ) (q ksLen : ℕ → ℕ)
    (mAut n₁ n₂ ksLenBoot : ℕ) where
  /-- Leveled per-level relinearization and Galois-automorphism keys. -/
  leveled : LeveledEvalKeys (2 ^ m) L q ksLen mAut
  /-- `p ^ (e + r)`-scaled packed bootstrapping keys at top modulus `q L`. -/
  packed : PackedBootstrapKeys m (q L) n₁ n₂ ksLenBoot

/-- Homomorphic operations for packed bootstrapped BGV: delegates leveled operations to
`BGV.LeveledOp` and adds `.packedBootstrap`. -/
inductive PackedBootstrapOp (mAut : ℕ) : Type
  /-- Any leveled BGV operation from `BGV.LeveledOp`. -/
  | leveled (op : LeveledOp mAut)
  /-- Packed SIMD self-bootstrapping from level `0` back to top level `Fin.last L`. -/
  | packedBootstrap
  deriving DecidableEq

/-- Bundled `ℓ_∞` support bounds on all secret and error laws for packed bootstrapped BGV, reusing
`BGV.LeveledLawBounds`, guarding packed-bootstrapping bounds on `.packedBootstrap` reachability,
and guarding BSGS rotation-key bounds on active indices `j.val ≠ 0` and `i.val ≠ 0`. -/
structure PackedBootstrapLawBounds {m L p e mAut : ℕ} (B : PackedBootstrapParams m L p e)
    (freshErrBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) : Prop where
  /-- Leveled secret, fresh-encryption, relinearization-key, and automorphism-key bounds. -/
  leveled : LeveledLawBounds B.P freshErrBd secretLaw errLaw rlkErrLaw autErrLaw
  /-- Support bound on packed bootstrapping relinearization-key errors. -/
  bootRlk_le :
    bgvRefreshMarginOk (2 ^ m) p e B.r (B.P.q 0) B.q₀ B.P.secretBd (bgvMinNoiseBd B.P 0) = true →
    bgvBudgetOk (B.P.q L) B.bootOutBd = true →
    ∀ e_r ∈ bootRlkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_r.coeffs idx| ≤ (B.bootKskBd : ℤ)
  /-- Support bound on active baby-step rotation-key errors (`j.val ≠ 0`). -/
  bootBaby_le :
    bgvRefreshMarginOk (2 ^ m) p e B.r (B.P.q 0) B.q₀ B.P.secretBd (bgvMinNoiseBd B.P 0) = true →
    bgvBudgetOk (B.P.q L) B.bootOutBd = true →
    ∀ j : Fin B.n₁, j.val ≠ 0 →
      ∀ e_b ∈ (bootBabyErrLaws j).support, ∀ idx : Fin (2 ^ m), |e_b.coeffs idx| ≤ (B.bootKskBd : ℤ)
  /-- Support bound on active giant-step rotation-key errors (`i.val ≠ 0`). -/
  bootGiant_le :
    bgvRefreshMarginOk (2 ^ m) p e B.r (B.P.q 0) B.q₀ B.P.secretBd (bgvMinNoiseBd B.P 0) = true →
    bgvBudgetOk (B.P.q L) B.bootOutBd = true →
    ∀ i : Fin B.n₂, i.val ≠ 0 →
      ∀ e_g ∈ (bootGiantErrLaws i).support, ∀ idx : Fin (2 ^ m),
        |e_g.coeffs idx| ≤ (B.bootKskBd : ℤ)
  /-- Support bound on conjugation rotation-key errors. -/
  bootSwap_le :
    bgvRefreshMarginOk (2 ^ m) p e B.r (B.P.q 0) B.q₀ B.P.secretBd (bgvMinNoiseBd B.P 0) = true →
    bgvBudgetOk (B.P.q L) B.bootOutBd = true →
    ∀ e_s ∈ bootSwapErrLaw.support, ∀ idx : Fin (2 ^ m), |e_s.coeffs idx| ≤ (B.bootKskBd : ℤ)
  /-- Support bound on the single packed bootstrapping-ciphertext error. -/
  bootBk_le :
    bgvRefreshMarginOk (2 ^ m) p e B.r (B.P.q 0) B.q₀ B.P.secretBd (bgvMinNoiseBd B.P 0) = true →
    bgvBudgetOk (B.P.q L) B.bootOutBd = true →
    ∀ e_k ∈ bootBkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_k.coeffs idx| ≤ (B.bkBd : ℤ)

/-- Computable check of the worst-case `ℓ_∞` modulus-switching quotient margin for
`BGV.bgvPackedBootstrap` on an input phase bound `B_in`. -/
@[expose] def bgvPackedBootMarginOk {m L p e : ℕ} (B : PackedBootstrapParams m L p e)
    (B_in : ℕ) : Bool :=
  bgvRefreshMarginOk (2 ^ m) p e B.r (B.P.q 0) B.q₀ B.P.secretBd B_in

/-- Budget-gated metadata transition for `.packedBootstrap`: accepts level `0` satisfying
`bgvPackedBootMarginOk` and returns `⟨Fin.last L, B.bootOutBd⟩` when
`bgvBudgetOk (B.P.q L) B.bootOutBd` holds. -/
@[expose] def bgvPackedBootstrapStepMeta {m L p e : ℕ} (B : PackedBootstrapParams m L p e)
    (u : TrackedMeta L) : Option (TrackedMeta L) :=
  if u.level.val = 0 && bgvPackedBootMarginOk B u.noiseBd &&
      bgvBudgetOk (B.P.q L) B.bootOutBd then
    some ⟨Fin.last L, B.bootOutBd⟩
  else none

private theorem bgvPackedBootstrapStepMeta_some_iff {m L p e : ℕ}
    (B : PackedBootstrapParams m L p e) {u u' : TrackedMeta L} :
    bgvPackedBootstrapStepMeta B u = some u' ↔
      u.level.val = 0 ∧ bgvPackedBootMarginOk B u.noiseBd = true ∧
      bgvBudgetOk (B.P.q L) B.bootOutBd = true ∧ u' = ⟨Fin.last L, B.bootOutBd⟩ := by
  unfold bgvPackedBootstrapStepMeta
  split <;> rename_i h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · simp [h.1.1, h.1.2, h.2, eq_comm]
  · exact ⟨fun hc => by simp at hc, fun ⟨h0, hm, hok, _⟩ => (h ⟨⟨h0, hm⟩, hok⟩).elim⟩

private theorem q₀_pos_and_r_ne_zero_of_packedMargin {m L p e B_in : ℕ}
    (B : PackedBootstrapParams m L p e) (hm : bgvPackedBootMarginOk B B_in = true) :
    0 < B.q₀ ∧ B.r ≠ 0 := by
  have he : 0 < e := Nat.pos_of_ne_zero fun h0 => absurd B.P.ht (by simp [h0])
  have hp2 : 2 ≤ p := by
    obtain ⟨k, hk⟩ := B.hpo
    by_contra hlt
    have : p = 1 := by omega
    exact absurd B.P.ht (by simp [this])
  have hmi := of_decide_eq_true hm
  let : NeZero (B.P.q 0) := ⟨B.P.q_ne_zero (Nat.zero_le L)⟩
  have hq₀ : 0 < B.q₀ := pos_q₀_of_hmargin hp2 he hmi
  refine ⟨hq₀, fun hr0 => ?_⟩
  simp only [hr0, pow_zero, Nat.sub_self, Nat.zero_div, Nat.cast_zero, mul_zero] at hmi
  linarith [mul_nonneg (by decide : (0 : ℤ) ≤ 2 * 1)
    (Int.ediv_nonneg (by positivity) (by positivity) :
      (0 : ℤ) ≤ (2 * B.q₀ * B_in + B.P.q 0 * p ^ e * (1 + ((2 ^ m : ℕ) : ℤ) * B.P.secretBd)) /
        (2 * B.P.q 0)),
    mul_pos (Nat.cast_pos.mpr hq₀)
      (by positivity : (0 : ℤ) < 1 + ((2 ^ m : ℕ) : ℤ) * B.P.secretBd)]

/-! ### 2. Key Generation, Scheme, and Ideal Simulator -/

/-- Key generation for packed bootstrapped BGV: composes `BGV.bgvLeveledKeyGen` with
`BGV.bgvPackedBootstrapKeyLaw` at top modulus `B.P.q L` and extended plaintext modulus
`p ^ (e + B.r)` (with fresh uniform masks on all active keys and `⟨fun _ => ⟨0, 0⟩⟩` only on
unused BSGS slot-`0` rotation keys). -/
@[expose] noncomputable def bgvPackedBootstrapKeyGen {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (KeyPair (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (Negacyclic ℤ (2 ^ m))) :=
  letI : NeZero (B.P.q L) := ⟨B.P.q_ne_zero le_rfl⟩
  (bgvLeveledKeyGen B.P auts secretLaw rlkErrLaw autErrLaw).bind fun kp =>
    (bgvPackedBootstrapKeyLaw (B.P.q L) p e B.r B.n₁ B.n₂ B.bBoot B.ksLenBoot kp.sk kp.sk
      bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw).map fun packed =>
      ⟨⟨kp.pk, packed⟩, kp.sk⟩

/-- Plaintext semantics for `bgvPackedBootstrapScheme`: delegates `.leveled o` to
`BGV.bgvLeveledEvalPlain` and applies `bgvPackedBootstrapStepMeta` to `.packedBootstrap`. -/
@[expose] def bgvPackedBootstrapEvalPlain {m L p e mAut : ℕ} (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (op : PackedBootstrapOp mAut)
    (xs : List (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)) :=
  match op with
  | .leveled o => bgvLeveledEvalPlain B.P auts o xs
  | .packedBootstrap =>
      (xs.mapM (bgvEffMsg B.P)).bind fun ys =>
        match ys with
        | [y] => (bgvPackedBootstrapStepMeta B y.1).map (·, y.2)
        | _ => none

/-- Ciphertext evaluation for `bgvPackedBootstrapScheme`: delegates `.leveled o` directly to
computable `BGV.bgvLeveledEvalCt` and refreshes level-`0` ciphertexts via `BGV.bgvPackedBootstrap`
on `.packedBootstrap`. -/
@[expose] noncomputable def bgvPackedBootstrapEvalCt {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (pk : PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
    (op : PackedBootstrapOp mAut) (cs : List (Option (LeveledCt (2 ^ m) L B.P.q))) :
    Option (LeveledCt (2 ^ m) L B.P.q) :=
  match op with
  | .leveled o => bgvLeveledEvalCt B.P auts pk.leveled o cs
  | .packedBootstrap =>
      match cs with
      | [some c] =>
          (bgvPackedBootstrapStepMeta B c.info).bind fun u' =>
            if h0 : c.info.level.val = 0 then
              if hL : u'.level.val = L then
                some ⟨u', hL.symm ▸ bgvPackedBootstrap (q₀ := B.q₀) B.hm B.hpo B.ζ₀ B.hζ₀
                  e B.r B.n₁ B.n₂ B.bBoot B.ksLenBoot
                  pk.packed.rlk pk.packed.babyKeys pk.packed.giantKeys
                  pk.packed.swapKey pk.packed.bk (h0 ▸ c.ct)⟩
              else none
            else none
      | _ => none

/-- Budget-gated Halevi–Shoup packed SIMD self-bootstrapped BGV `ApproxHEScheme` reusing
`BGV.bgvLeveledScheme` for encryption and exact decryption. -/
@[expose] noncomputable def bgvPackedBootstrapScheme {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (LeveledCt (2 ^ m) L B.P.q))
      (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (Negacyclic ℤ (2 ^ m)) (PackedBootstrapOp mAut)
      (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m))) where
  keyGen := bgvPackedBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw
    bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw
  enc pk s x :=
    (bgvLeveledScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).enc pk.leveled s x
  evalPlain := bgvPackedBootstrapEvalPlain B auts
  evalCt := bgvPackedBootstrapEvalCt B auts
  dec := (bgvLeveledScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).dec

/-- Deterministic plaintext-only `ProbComp` decryption simulator for `bgvPackedBootstrapScheme`. -/
@[expose] def bgvPackedBootstrapIdealDecComp {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (pk : PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
    (x : Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m))) :
    ProbComp (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m))) :=
  bgvLeveledIdealDecComp B.P pk.leveled x

/-! ### 3. Invariants and Preservation Across Leveled Ops and Packed Bootstrapping -/

/-- Well-formedness of packed bootstrapped BGV evaluation keys, extending `BGV.ValidEvalKeys` with
`bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true → bgvBudgetOk (B.P.q L) B.bootOutBd = true →`
-guarded validity of all active packed bootstrapping keys (omitting unused BSGS slot-`0` rotation
keys). -/
@[expose] def ValidPackedBootstrapEvalKeys {m L p e mAut : ℕ} (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (pk : PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
    (s : Negacyclic ℤ (2 ^ m)) : Prop :=
  ValidEvalKeys B.P auts pk.leveled s ∧
  (bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true → bgvBudgetOk (B.P.q L) B.bootOutBd = true →
    let sQ : Negacyclic (ZMod (B.P.q L)) (2 ^ m) := castPoly s
    (∃ e_r : Fin B.ksLenBoot → Negacyclic ℤ (2 ^ m),
      IsKSK B.bBoot sQ (sQ ^ 2) pk.packed.rlk (fun l => (p ^ (e + B.r) : ℤ) • e_r l) ∧
      ∀ l idx, |(e_r l).coeffs idx| ≤ (B.bootKskBd : ℤ)) ∧
    (∀ j : Fin B.n₁, j.val ≠ 0 → ∃ e_b : Fin B.ksLenBoot → Negacyclic ℤ (2 ^ m),
      IsKSK B.bBoot sQ (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) sQ)
        (pk.packed.babyKeys j) (fun l => (p ^ (e + B.r) : ℤ) • e_b l) ∧
      ∀ l idx, |(e_b l).coeffs idx| ≤ (B.bootKskBd : ℤ)) ∧
    (∀ i : Fin B.n₂, i.val ≠ 0 → ∃ e_g : Fin B.ksLenBoot → Negacyclic ℤ (2 ^ m),
      IsKSK B.bBoot sQ (galoisAutomorph (5 ^ (i.val * B.n₁)) (Odd.pow odd_five) sQ)
        (pk.packed.giantKeys i) (fun l => (p ^ (e + B.r) : ℤ) • e_g l) ∧
      ∀ l idx, |(e_g l).coeffs idx| ≤ (B.bootKskBd : ℤ)) ∧
    (∃ e_sw : Fin B.ksLenBoot → Negacyclic ℤ (2 ^ m),
      IsKSK B.bBoot sQ
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) sQ)
        pk.packed.swapKey (fun l => (p ^ (e + B.r) : ℤ) • e_sw l) ∧
      ∀ l idx, |(e_sw l).coeffs idx| ≤ (B.bootKskBd : ℤ)) ∧
    (∃ e_bk : Negacyclic ℤ (2 ^ m),
      pk.packed.bk.phase sQ =
        castPoly (centerLiftPoly (castPoly (q := p ^ (e + B.r)) s) +
          (p ^ (e + B.r) : ℤ) • e_bk) ∧
      ∀ idx, |e_bk.coeffs idx| ≤ (B.bkBd : ℤ)))

/-- `IND-CPA^D` state invariant for `bgvPackedBootstrapScheme`, reusing `BGV.ValidPair`. -/
@[expose] def ValidPackedBootstrapState {m L p e mAut : ℕ} (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (pk : PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
    (s : Negacyclic ℤ (2 ^ m)) (b : Bool)
    (st : INDCPADState (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (LeveledCt (2 ^ m) L B.P.q))) : Prop :=
  ValidPackedBootstrapEvalKeys B auts pk s ∧
    ∀ entry ∈ st.entries, ValidPair B.P s (if b then entry.msg1 else entry.msg0) entry.ct

private theorem map_castPoly_smul_eq {d Q k : ℕ} (errLaw : PMF (Negacyclic ℤ d)) :
    (errLaw.map (castPoly (q := Q))).map ((k : ZMod Q) • ·) =
    (errLaw.map ((k : ℤ) • ·)).map (castPoly (q := Q)) := by
  rw [PMF.map_comp, PMF.map_comp]
  exact congrArg errLaw.map (funext fun _ => (castPoly_smul_nat k _).symm)

private theorem validPackedBootstrapEvalKeys_of_keyGen {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    {secretLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m))}
    {autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m))}
    {bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m))}
    {bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m))}
    {bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m))}
    {bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m))}
    (hs : ∀ s ∈ secretLaw.support, ∀ idx : Fin (2 ^ m), |s.coeffs idx| ≤ (B.P.secretBd : ℤ))
    (hrlk : ∀ e_r ∈ rlkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_r.coeffs idx| ≤ (B.P.kskBd : ℤ))
    (haut : ∀ j, ∀ e_a ∈ (autErrLaw j).support, ∀ idx : Fin (2 ^ m),
      |e_a.coeffs idx| ≤ (B.P.kskBd : ℤ))
    (hbootRlk : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ e_r ∈ bootRlkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_r.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootBaby : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ j : Fin B.n₁, j.val ≠ 0 →
        ∀ e_b ∈ (bootBabyErrLaws j).support, ∀ idx : Fin (2 ^ m),
          |e_b.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootGiant : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ i : Fin B.n₂, i.val ≠ 0 →
        ∀ e_g ∈ (bootGiantErrLaws i).support, ∀ idx : Fin (2 ^ m),
          |e_g.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootSwap : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ e_s ∈ bootSwapErrLaw.support, ∀ idx : Fin (2 ^ m), |e_s.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootBk : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ e_k ∈ bootBkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_k.coeffs idx| ≤ (B.bkBd : ℤ))
    {kp : KeyPair (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (Negacyclic ℤ (2 ^ m))}
    (hkp : kp ∈ (bgvPackedBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw
      bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw).support) :
    ValidPackedBootstrapEvalKeys B auts kp.pk kp.sk := by
  let : NeZero (B.P.q L) := ⟨B.P.q_ne_zero le_rfl⟩
  unfold bgvPackedBootstrapKeyGen at hkp
  supp_cases hkp with ⟨kpL, hkpL, packed, hpacked, rfl⟩
  supp_cases hpacked [bgvPackedBootstrapKeyLaw] with
    ⟨rlk, hrlk_m, babyAct, hbaby_m, giantAct, hgiant_m, swapKey, hswap_m, bk_s, hbk_m, rfl⟩
  rw [encryptLaw_map_castPoly] at hbk_m
  supp_cases hbk_m with ⟨a_bk, e_bk, he_bk, rfl⟩
  rw [Probability.PMF.mem_support_pi_iff] at hbaby_m hgiant_m
  have hscale (err : PMF (Negacyclic ℤ (2 ^ m))) :
      (err.map (castPoly (q := B.P.q L))).map ((p ^ (e + B.r) : ZMod (B.P.q L)) • ·) =
      (err.map (((p ^ (e + B.r) : ℕ) : ℤ) • ·)).map (castPoly (q := B.P.q L)) := by
    simpa only [Nat.cast_pow] using map_castPoly_smul_eq (Q := B.P.q L) (k := p ^ (e + B.r)) err
  rw [hscale] at hrlk_m hswap_m
  refine ⟨validEvalKeys_of_keyGen B.P auts hs hrlk haut hkpL, fun hr hok => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, e_bk, by
      simpa only [Nat.cast_pow] using phase_encrypt (p ^ (e + B.r)) (castPoly kpL.sk) a_bk e_bk _,
    hbootBk hr hok e_bk he_bk⟩
  · simpa only [Nat.cast_pow] using
      exists_tScaledKSK_of_mem_support (fun _ => hbootRlk hr hok) hrlk_m
  · intro j hj
    have hj' := hbaby_m ⟨j.val - 1, by omega⟩
    rw [hscale] at hj'
    simpa only [hj, ↓reduceDIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj), Nat.cast_pow] using
      exists_tScaledKSK_of_mem_support (fun _ => hbootBaby hr hok _ (Nat.succ_ne_zero _)) hj'
  · intro i hi
    have hi' := hgiant_m ⟨i.val - 1, by omega⟩
    rw [hscale] at hi'
    simpa only [hi, ↓reduceDIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), Nat.cast_pow] using
      exists_tScaledKSK_of_mem_support (fun _ => hbootGiant hr hok _ (Nat.succ_ne_zero _)) hi'
  · simpa only [Nat.cast_pow] using
      exists_tScaledKSK_of_mem_support (fun _ => hbootSwap hr hok) hswap_m

private theorem validPackedBootstrapPair_eval_bootstrap {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    {pk : PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot}
    {s : Negacyclic ℤ (2 ^ m)} (hk : ValidPackedBootstrapEvalKeys B auts pk s)
    {xs : List (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))}
    {cs : List (Option (LeveledCt (2 ^ m) L B.P.q))}
    (hpair : List.Forall₂ (ValidPair B.P s) xs cs) :
    ValidPair B.P s (bgvPackedBootstrapEvalPlain B auts .packedBootstrap xs)
      (bgvPackedBootstrapEvalCt B auts pk .packedBootstrap cs) := by
  have hv := validPair_eval_unaryRefresh B.P s (bgvPackedBootstrapStepMeta B)
    (fun lc => (bgvPackedBootstrapStepMeta B lc.info).bind fun u' =>
      if h0 : lc.info.level.val = 0 then
        if hL : u'.level.val = L then
          some ⟨u', hL.symm ▸ bgvPackedBootstrap (q₀ := B.q₀) B.hm B.hpo B.ζ₀ B.hζ₀ e B.r
            B.n₁ B.n₂ B.bBoot B.ksLenBoot pk.packed.rlk pk.packed.babyKeys pk.packed.giantKeys
            pk.packed.swapKey pk.packed.bk (h0 ▸ lc.ct)⟩
        else none
      else none)
    (fun lc h => by simp [h]) ?_ hpair
  · rcases hys : xs.mapM (bgvEffMsg B.P) with _ | (_ | ⟨y, _ | ⟨y₂, ys'⟩⟩) <;>
      cases cs with
      | nil => simpa [bgvPackedBootstrapEvalPlain, bgvPackedBootstrapEvalCt, hys] using hv
      | cons c cs' =>
        cases cs' <;> cases c <;>
          simpa [bgvPackedBootstrapEvalPlain, bgvPackedBootstrapEvalCt, hys] using hv
  · intro x y lc u' hx_e hinfo hmin_le _ hst ⟨v_in, hph_in, hm_in, hv_in⟩
    obtain ⟨h0, hm, hok, rfl⟩ := (bgvPackedBootstrapStepMeta_some_iff B).mp hst
    have h0' : lc.info.level.val = 0 := congrArg (fun u => u.level.val) hinfo ▸ h0
    have hm0 : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true :=
      bgvRefreshMarginOk_of_le (by
        have hlv : y.1.level = 0 := Fin.ext (by simpa only [Fin.val_zero] using h0)
        rwa [hlv] at hmin_le) hm
    simp only [Option.bind_some, hinfo ▸ hst, h0', Fin.val_last, ↓reduceDIte]
    obtain ⟨hq₀, _⟩ := q₀_pos_and_r_ne_zero_of_packedMargin B hm
    obtain ⟨⟨e_rlk, hrlk, he_rlk⟩, hbaby_ex, hgiant_ex, ⟨e_sw, hsw, he_sw⟩,
      ⟨e_bk, hbk, he_bk⟩⟩ := hk.2 hm0 hok
    obtain ⟨e_baby, hbaby_ok, he_baby⟩ := choose_active_scaledKsk_err (p ^ (e + B.r)) hbaby_ex
    obtain ⟨e_giant, hgiant_ok, he_giant⟩ := choose_active_scaledKsk_err (p ^ (e + B.r)) hgiant_ex
    obtain ⟨v_out, hph_out, hm_out, hv_out⟩ := bgvPackedBootstrapWith_phase_and_noise_le
      B.hm B.hpo B.ζ₀ B.hζ₀ (B.P.hq_pos 0 (Nat.zero_le L)) hq₀ (B.hn hm0 hok)
      (fun ℓ _ x => BFV.eval_digitLiftPoly_modEq (B.hp hm0 hok) ℓ x)
      (fun ℓ _ => BFV.natDegree_digitLiftPoly_le p ℓ)
      (B.hq₀_mod hm0 hok) (fun _ => B.hcop hm0 hok) (B.hQ_decomp hm0 hok)
      s s hk.1.1 pk.packed.rlk e_rlk (fun _ => hrlk) (fun _ => he_rlk)
      pk.packed.babyKeys e_baby hbaby_ok he_baby
      pk.packed.giantKeys e_giant
      (fun i hi => hgiant_ok i fun hz => hi (by simp [hz])) he_giant
      pk.packed.swapKey e_sw hsw he_sw pk.packed.bk e_bk hbk he_bk
      (h0' ▸ lc.ct) v_in y.2 (cast_ct_phase h0' s lc.ct v_in hph_in) hm_in
      (by simpa only [congrArg TrackedMeta.noiseBd hinfo] using hv_in)
      (hmargin_of_linf hk.1.1 (of_decide_eq_true hm))
    exact validPair_of_topRefresh B.P s
      (by simp [bgvMinNoiseBd, bgvMinNoiseSteps, PackedBootstrapParams.bootOutBd]) hx_e hok
      ⟨v_out, hph_out, hm_out,
        fun idx => (hv_out idx).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩

/-- Every operation in `PackedBootstrapOp mAut` (all leveled operations and `.packedBootstrap`)
preserves `BGV.ValidPair` under `ValidPackedBootstrapEvalKeys`. -/
theorem validPackedBootstrapPair_eval {m L p e mAut : ℕ} (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    {pk : PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot}
    {s : Negacyclic ℤ (2 ^ m)} (hk : ValidPackedBootstrapEvalKeys B auts pk s)
    (op : PackedBootstrapOp mAut)
    {xs : List (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))}
    {cs : List (Option (LeveledCt (2 ^ m) L B.P.q))}
    (hpair : List.Forall₂ (ValidPair B.P s) xs cs) :
    ValidPair B.P s (bgvPackedBootstrapEvalPlain B auts op xs)
      (bgvPackedBootstrapEvalCt B auts pk op cs) := by
  cases op with
  | leveled o => exact validPair_eval B.P auts hk.1 o hpair
  | packedBootstrap => exact validPackedBootstrapPair_eval_bootstrap B auts hk hpair

/-! ### 4. Zero-Slack Unbounded-Depth IND-CPA^D = IND-CPA Equivalence -/

private theorem bgvPackedBootstrap_all_none_of_top_bad {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hbad : bgvBudgetOk (B.P.q L) B.P.freshBd = false) :
    (∀ x : Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)), bgvEffMsg B.P x = none) ∧
    (∀ pk s x ct, ct ∈ ((bgvPackedBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw).enc pk s
      x).support → ct = none) ∧
    (∀ pk op cs, (∀ c ∈ cs, c = none) → bgvPackedBootstrapEvalCt B auts pk op cs = none) := by
  obtain ⟨heff, henc, heval⟩ :=
    bgvLeveled_all_none_of_top_bad B.P auts secretLaw errLaw rlkErrLaw autErrLaw hbad
  refine ⟨heff, fun pk s x ct hct => henc pk.leveled s x ct hct, fun pk op cs hcs => ?_⟩
  cases op with
  | leveled o => exact heval pk.leveled o cs hcs
  | packedBootstrap =>
    cases cs with
    | nil => rfl
    | cons c _ =>
      have hc : c = none := hcs c (by simp)
      subst hc
      rfl

/-- Zero-slack (`δ = 0`) `INDCPADSmudgingContract` for `bgvPackedBootstrapScheme`. -/
theorem bgvPackedBootstrap_indCPADSmudgingContract {m L p e mAut freshErrBd : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hfresh : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      p ^ e / 2 + p ^ e * freshErrBd ≤ B.P.freshBd)
    (hs : ∀ s ∈ secretLaw.support, ∀ idx : Fin (2 ^ m), |s.coeffs idx| ≤ (B.P.secretBd : ℤ))
    (herr : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      ∀ e_in ∈ errLaw.support, ∀ idx : Fin (2 ^ m), |e_in.coeffs idx| ≤ (freshErrBd : ℤ))
    (hrlk : ∀ e_r ∈ rlkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_r.coeffs idx| ≤ (B.P.kskBd : ℤ))
    (haut : ∀ j, ∀ e_a ∈ (autErrLaw j).support, ∀ idx : Fin (2 ^ m),
      |e_a.coeffs idx| ≤ (B.P.kskBd : ℤ))
    (hbootRlk : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ e_r ∈ bootRlkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_r.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootBaby : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ j : Fin B.n₁, j.val ≠ 0 →
        ∀ e_b ∈ (bootBabyErrLaws j).support, ∀ idx : Fin (2 ^ m),
          |e_b.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootGiant : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ i : Fin B.n₂, i.val ≠ 0 →
        ∀ e_g ∈ (bootGiantErrLaws i).support, ∀ idx : Fin (2 ^ m),
          |e_g.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootSwap : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ e_s ∈ bootSwapErrLaw.support, ∀ idx : Fin (2 ^ m), |e_s.coeffs idx| ≤ (B.bootKskBd : ℤ))
    (hbootBk : bgvPackedBootMarginOk B (bgvMinNoiseBd B.P 0) = true →
      bgvBudgetOk (B.P.q L) B.bootOutBd = true →
      ∀ e_k ∈ bootBkErrLaw.support, ∀ idx : Fin (2 ^ m), |e_k.coeffs idx| ≤ (B.bkBd : ℤ)) :
    INDCPADSmudgingContract
      (bgvPackedBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
      (fun pk x => (bgvPackedBootstrapIdealDecComp B pk x).eval)
      (ValidPackedBootstrapState B auts) 0 :=
  { init := fun _ _ hkp =>
      ⟨validPackedBootstrapEvalKeys_of_keyGen B auts hs hrlk haut hbootRlk hbootBaby hbootGiant
        hbootSwap hbootBk hkp, fun _ h => by cases h⟩
    enc := fun _ kp _ _ _ _ _ hst hct => ⟨hst.1, fun entry he =>
      (List.mem_append.mp he).elim (hst.2 entry) fun h =>
        (List.mem_singleton.mp h) ▸ validPair_enc B.P auts
          (secretLaw := secretLaw) (rlkErrLaw := rlkErrLaw) (autErrLaw := autErrLaw)
          hfresh (fun _ => hst.1.1.1) herr kp.pk.leveled _ hct⟩
    eval := fun b _ _ _ op _ _ hst hmap => ⟨hst.1, fun entry he =>
      (List.mem_append.mp he).elim (hst.2 entry) fun h => by
        rw [List.mem_singleton.mp h]
        have hres := validPackedBootstrapPair_eval B auts hst.1 op
          (forall₂_of_mapM_entries hst.2 hmap)
        cases b <;> simpa [bgvPackedBootstrapScheme] using hres⟩
    dec := fun _ _ _ _ _ entry hst hget heq => by
      have hp := hst.2 entry (List.mem_of_getElem? hget)
      rw [heq, ite_self] at hp
      rcases heff : bgvEffMsg B.P entry.msg1 with _ | _
      · rcases hct : entry.ct with _ | _
        · simp [bgvPackedBootstrapScheme, bgvLeveledScheme, bgvPackedBootstrapIdealDecComp,
            bgvLeveledIdealDecComp, heff, heq, CloseTo.refl]
        · exact False.elim (by simpa [ValidTag, heff, hct] using hp.1)
      · dsimp only [bgvPackedBootstrapScheme, bgvPackedBootstrapIdealDecComp,
          bgvLeveledIdealDecComp]
        rw [bgvLeveled_dec_eq_some B.P auts _ _ _ _ hp heff]
        simp [heff, heq, CloseTo.refl] }

private theorem bgvPackedBootstrap_outOfBudgetContract {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hbad : bgvBudgetOk (B.P.q L) B.P.freshBd = false) :
    INDCPADSmudgingContract
      (bgvPackedBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
      (fun pk x => (bgvPackedBootstrapIdealDecComp B pk x).eval)
      (fun _ _ _ st => ∀ entry ∈ st.entries, entry.ct = none) 0 where
  init _ _ _ _ h := by simp at h
  enc _ kp _ _ _ _ _ hst hct entry he := (List.mem_append.mp he).elim (hst entry) fun h =>
    (List.mem_singleton.mp h) ▸ (bgvPackedBootstrap_all_none_of_top_bad B auts secretLaw errLaw
      rlkErrLaw autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw
      bootBkErrLaw hbad).2.1 kp.pk kp.sk _ _ hct
  eval _ kp _ _ op _ _ hst hmap entry he := (List.mem_append.mp he).elim (hst entry) fun h =>
    (List.mem_singleton.mp h) ▸ (bgvPackedBootstrap_all_none_of_top_bad B auts secretLaw errLaw
      rlkErrLaw autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw
      bootBkErrLaw hbad).2.2 kp.pk op _ fun _ hc =>
      let ⟨e', he', hc'⟩ := List.mem_map.mp hc
      hc' ▸ hst e' (mem_of_mapM_getElem? hmap e' he')
  dec _ _ _ _ _ entry hst hget _ := by
    have hnone := hst entry (List.mem_of_getElem? hget)
    have heff := (bgvPackedBootstrap_all_none_of_top_bad B auts secretLaw errLaw rlkErrLaw
      autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw hbad).1
    simp [bgvPackedBootstrapScheme, bgvLeveledScheme, bgvPackedBootstrapIdealDecComp,
      bgvLeveledIdealDecComp, hnone, heff, CloseTo.refl]

/-- Exact unbounded-depth zero-slack `IND-CPA^D = IND-CPA` game equivalence for
`bgvPackedBootstrapScheme`: for every (even unbounded) adversary `A` and challenge bit `b`, the
real `IND-CPA^D` game equals the passive `IND-CPA` game of `toPassiveAdversary` identically. -/
theorem indCPADRealGame_bgvPackedBootstrap_eq_indCPAGame {m L p e mAut freshErrBd : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hb : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      PackedBootstrapLawBounds B freshErrBd secretLaw errLaw rlkErrLaw autErrLaw
        bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
    (b : Bool)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (LeveledCt (2 ^ m) L B.P.q))
      (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (PackedBootstrapOp mAut) (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    let S := bgvPackedBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain (bgvPackedBootstrapIdealDecComp B) A) := by
  intro S
  have hsim : indCPADRealGame S b A =
      indCPADSimGame S (fun pk x => (bgvPackedBootstrapIdealDecComp B pk x).eval) b A := by
    by_cases hok : bgvBudgetOk (B.P.q L) B.P.freshBd = true
    · have hbd := hb hok
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bgvPackedBootstrap_indCPADSmudgingContract B auts secretLaw errLaw rlkErrLaw autErrLaw
          bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw
          (fun _ => hbd.leveled.fresh_phase_le) hbd.leveled.secret_le (fun _ => hbd.leveled.err_le)
          hbd.leveled.rlk_le hbd.leveled.aut_le hbd.bootRlk_le hbd.bootBaby_le hbd.bootGiant_le
          hbd.bootSwap_le hbd.bootBk_le) A
    · exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bgvPackedBootstrap_outOfBudgetContract B auts secretLaw errLaw rlkErrLaw autErrLaw
          bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw
          (Bool.eq_false_iff.mpr hok)) A
  exact hsim.trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S (bgvPackedBootstrapIdealDecComp B) b A)

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bgvPackedBootstrapScheme`. -/
theorem indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage {m L p e mAut freshErrBd : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hb : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      PackedBootstrapLawBounds B freshErrBd secretLaw errLaw rlkErrLaw autErrLaw
        bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (LeveledCt (2 ^ m) L B.P.q))
      (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (PackedBootstrapOp mAut) (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    let S := bgvPackedBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bgvPackedBootstrapIdealDecComp B) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bgvPackedBootstrap_eq_indCPAGame B auts secretLaw errLaw rlkErrLaw
      autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw hb _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bgvPackedBootstrapScheme`. -/
theorem indCPADGuessGame_bgvPackedBootstrap_eq_indCPAGuessGame {m L p e mAut freshErrBd : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hb : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      PackedBootstrapLawBounds B freshErrBd secretLaw errLaw rlkErrLaw autErrLaw
        bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (LeveledCt (2 ^ m) L B.P.q))
      (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (PackedBootstrapOp mAut) (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    let S := bgvPackedBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S (toPassiveAdversary S.evalPlain (bgvPackedBootstrapIdealDecComp B) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bgvPackedBootstrap_eq_indCPAGame B auts secretLaw errLaw rlkErrLaw
    autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw hb]

/-! ### 5. Necessity: Exact `Adv = 1` Unguarded Packed Bootstrapped BGV Attack -/

/-- Unguarded packed bootstrapped BGV `ApproxHEScheme`: extends `BGV.bgvUnguardedScheme` with
`.packedBootstrap` and `bgvPackedBootstrapKeyGen` while omitting the noise-budget gate (returning
`⟨Fin.last L, ⟨0, 0⟩⟩` / `0` on invalid `.packedBootstrap` level or arity). -/
@[expose] noncomputable def bgvPackedBootstrapUnguardedScheme {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Negacyclic (ZMod (p ^ e)) (2 ^ m))
      (Σ ℓ : Fin (L + 1), Ciphertext (2 ^ m) (B.P.q ℓ.val))
      (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (Negacyclic ℤ (2 ^ m)) (PackedBootstrapOp mAut)
      (Negacyclic (ZMod (p ^ e)) (2 ^ m)) where
  keyGen := bgvPackedBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw
    bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw
  enc pk s msg :=
    (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).enc pk.leveled s msg
  evalPlain op xs :=
    match op with
    | .leveled o =>
        (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).evalPlain o xs
    | .packedBootstrap =>
        match xs with
        | [x] => x
        | _ => 0
  evalCt pk op cs :=
    match op with
    | .leveled o =>
        (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).evalCt pk.leveled o cs
    | .packedBootstrap =>
        match cs with
        | [⟨ℓ, c⟩] =>
            if h0 : ℓ.val = 0 then
              ⟨Fin.last L, bgvPackedBootstrap (q₀ := B.q₀) B.hm B.hpo B.ζ₀ B.hζ₀
                e B.r B.n₁ B.n₂ B.bBoot B.ksLenBoot
                pk.packed.rlk pk.packed.babyKeys pk.packed.giantKeys
                pk.packed.swapKey pk.packed.bk (h0 ▸ c)⟩
            else ⟨Fin.last L, ⟨0, 0⟩⟩
        | _ => ⟨Fin.last L, ⟨0, 0⟩⟩
  dec := (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).dec

/-- Oracle program performing `k` sequential homomorphic additions of entry `0` onto the latest
entry (`[0, 0], [1, 0], ..., [k - 1, 0]`) via `.leveled .add`. -/
@[expose] def evalAddChain {m L p e mAut : ℕ} {q : ℕ → ℕ} :
    ℕ → ProbOracleComp
      (indCPADSpec (Negacyclic (ZMod (p ^ e)) (2 ^ m))
        (Σ ℓ : Fin (L + 1), Ciphertext (2 ^ m) (q ℓ.val))
        (PackedBootstrapOp mAut) (Negacyclic (ZMod (p ^ e)) (2 ^ m))) Unit
  | 0 => pure ()
  | k + 1 => do
      evalAddChain k
      let _ ← ProbOracleComp.query (INDCPADQuery.eval (.leveled .add : PackedBootstrapOp mAut)
        [k, 0])
      pure ()

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for
`bgvPackedBootstrapUnguardedScheme` over any plaintext modulus `t = p ^ e`: queries `Enc(0, 1)`,
computes `t`-fold homomorphic addition via `evalAddChain (t - 1)` (so entry `t - 1` has
`msg0 = msg1 = 0` in `ZMod (p ^ e)`), queries `Dec(t - 1)`, and outputs whether coefficient `0`
differs from `v₀`. -/
@[expose] def bgvPackedBootstrapAddWrapAttackAdv {m L p e mAut n₁ n₂ ksLenBoot : ℕ}
    {q ksLen : ℕ → ℕ} (v₀ : ZMod (p ^ e)) :
    INDCPADAdversary (Negacyclic (ZMod (p ^ e)) (2 ^ m))
      (Σ ℓ : Fin (L + 1), Ciphertext (2 ^ m) (q ℓ.val))
      (PackedBootstrapEvalKeys m L q ksLen mAut n₁ n₂ ksLenBoot)
      (PackedBootstrapOp mAut) (Negacyclic (ZMod (p ^ e)) (2 ^ m)) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod (p ^ e)) (2 ^ m)) 1)
    let _ ← evalAddChain (p ^ e - 1)
    let y ← ProbOracleComp.query (INDCPADQuery.dec (p ^ e - 1))
    return match y with
      | some msg => decide (msg.coeffs ⟨0, pow_pos (by decide : 0 < 2) m⟩ ≠ v₀)
      | none => false

private theorem isCostBounded_evalAddChain {m L p e mAut : ℕ} {q : ℕ → ℕ} :
    ∀ k : ℕ, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (evalAddChain (m := m) (L := L) (p := p) (e := e) (mAut := mAut) (q := q) k) 0
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 =>
    (OracleComp.IsCostBounded.bind (isCostBounded_evalAddChain k) fun _ =>
      OracleComp.IsCostBounded.bind
        (ProbOracleComp.isCostBounded_query decQueryCost
          (INDCPADQuery.eval (.leveled .add : PackedBootstrapOp mAut) [k, 0])) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [decQueryCost_eval])

/-- `bgvPackedBootstrapAddWrapAttackAdv` makes at most `1` decryption query. -/
theorem decQueryBounded_bgvPackedBootstrapAddWrapAttackAdv
    {m L p e mAut n₁ n₂ ksLenBoot : ℕ} {q ksLen : ℕ → ℕ} (v₀ : ZMod (p ^ e)) :
    DecQueryBounded
      (bgvPackedBootstrapAddWrapAttackAdv (m := m) (L := L) (p := p) (e := e) (mAut := mAut)
        (n₁ := n₁) (n₂ := n₂) (ksLenBoot := ksLenBoot) (q := q) (ksLen := ksLen) v₀) 1 := by
  intro _
  unfold bgvPackedBootstrapAddWrapAttackAdv
  exact (OracleComp.IsCostBounded.bind
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)) fun _ =>
    OracleComp.IsCostBounded.bind (isCostBounded_evalAddChain (p ^ e - 1)) fun _ =>
    OracleComp.IsCostBounded.bind
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec _)) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp [decQueryCost_enc, decQueryCost_dec])

private def nsmulCt {d q : ℕ} (c : Ciphertext d q) : ℕ → Ciphertext d q
  | 0 => ⟨0, 0⟩
  | 1 => c
  | k + 2 => materializeCiphertext (nsmulCt c (k + 1) + c)

private theorem phase_nsmulCt {d q : ℕ} (s : Negacyclic (ZMod q) d) (c : Ciphertext d q) :
    ∀ k : ℕ, (nsmulCt c k).phase s = (k : ℤ) • c.phase s
  | 0 => by simp [nsmulCt, Ciphertext.phase]
  | 1 => by simp [nsmulCt, one_smul]
  | k + 2 => by
      rw [nsmulCt, materializeCiphertext_eq, Ciphertext.phase_add, phase_nsmulCt s c (k + 1),
        show ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega, add_smul, one_smul]

private theorem runWith_evalAddChain_eq {m L p e mAut : ℕ} (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) (b : Bool)
    (kp : KeyPair (PackedBootstrapEvalKeys m L B.P.q B.P.ksLen mAut B.n₁ B.n₂ B.ksLenBoot)
      (Negacyclic ℤ (2 ^ m)))
    (c₀ : Ciphertext (2 ^ m) (B.P.q (Fin.last L).val)) :
    let E := INDCPADEntry (Negacyclic (ZMod (p ^ e)) (2 ^ m))
      (Σ ℓ : Fin (L + 1), Ciphertext (2 ^ m) (B.P.q ℓ.val))
    let e0 : E := ⟨0, 1, ⟨Fin.last L, c₀⟩⟩
    ∀ k : ℕ, ∃ es : List E,
      ProbOracleComp.runWith
        (indCPADOracle (bgvPackedBootstrapUnguardedScheme B auts secretLaw errLaw rlkErrLaw
          autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
          kp.pk kp.sk b)
        (evalAddChain k) ⟨[e0]⟩ = PMF.pure ((), ⟨es⟩) ∧
      es.length = k + 1 ∧ es[0]? = some e0 ∧
      es[k]? = some ⟨0, ((k + 1 : ℕ) : ZMod (p ^ e)) • 1, ⟨Fin.last L, nsmulCt c₀ (k + 1)⟩⟩ := by
  intro E e0 k
  induction k with
  | zero => exact ⟨[e0], by simp [evalAddChain, ProbOracleComp.runWith_pure], rfl, rfl, by
      simp [e0, nsmulCt]⟩
  | succ k ih =>
    obtain ⟨es, hrun, hlen, h0, hk⟩ := ih
    let e_new : E := ⟨0, ((k + 2 : ℕ) : ZMod (p ^ e)) • 1, ⟨Fin.last L, nsmulCt c₀ (k + 2)⟩⟩
    refine ⟨es ++ [e_new], ?_, by simp [hlen],
      (List.getElem?_append_left (by omega)).trans h0, by
        rw [List.getElem?_append_right (by omega)]
        simp [hlen, e_new, show (k + 2 : ℕ) = k + 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]⟩
    rw [evalAddChain, ProbOracleComp.runWith_bind, hrun, PMF.pure_bind]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, indCPADOracle, List.mapM_cons, List.mapM_nil, hk, h0,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons, List.map_nil,
      bgvPackedBootstrapUnguardedScheme, bgvUnguardedScheme, ↓reduceDIte, nsmulCt, e_new, e0,
      PMF.map, PMF.pure_bind, Function.comp_def, add_zero, show (k + 2 : ℕ) = k + 1 + 1 from rfl,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private theorem bgv_dec_nsmulCt_encrypt_eq {m L p e : ℕ}
    (B : PackedBootstrapParams m L p e) (b : Bool) (v₀ : ZMod (p ^ e))
    (s : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (B.P.q (Fin.last L).val)) (2 ^ m))
    (e_in : Negacyclic ℤ (2 ^ m))
    (he₀ : let c : ℤ := e_in.coeffs ⟨0, pow_pos (by decide : 0 < 2) m⟩
      (((p ^ e : ℤ) * ((p ^ e : ℤ) * c) : ℤ) : ZMod (B.P.q L)).valMinAbs.cast = v₀ ∧
      (((p ^ e : ℤ) * (1 + (p ^ e : ℤ) * c) : ℤ) : ZMod (B.P.q L)).valMinAbs.cast ≠ v₀) :
    decide ((decrypt (p ^ e) (castPoly s)
      (nsmulCt (encrypt (p ^ e) (castPoly s) a e_in (if b then 1 else 0)) (p ^ e))).coeffs
        ⟨0, pow_pos (by decide : 0 < 2) m⟩ ≠ v₀) = b := by
  have ht : 2 ≤ p ^ e := B.P.ht
  have : NeZero (p ^ e) := ⟨by omega⟩
  have hc1 : (centerLiftPoly (1 : Negacyclic (ZMod (p ^ e)) (2 ^ m))).coeffs
      ⟨0, pow_pos (by decide : 0 < 2) m⟩ = 1 := by
    simp only [coeffs_centerLiftPoly, Negacyclic.coeffs_one, ↓reduceIte, ZMod.valMinAbs_def_pos,
      show (1 : ZMod (p ^ e)).val = 1 by
        simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (a := 1) (n := p ^ e) (by omega),
      show 1 ≤ p ^ e / 2 by omega, Nat.cast_one]
  let mb : Negacyclic (ZMod (p ^ e)) (2 ^ m) := if b then 1 else 0
  have hph : (nsmulCt (encrypt (p ^ e) (castPoly (q := B.P.q (Fin.last L).val) s) a e_in mb)
      (p ^ e)).phase (castPoly (q := B.P.q (Fin.last L).val) s) =
      castPoly (q := B.P.q L) ((p ^ e : ℤ) • (centerLiftPoly mb + (p ^ e : ℤ) • e_in)) := by
    rw [phase_nsmulCt, phase_encrypt]
    change ((p ^ e : ℕ) : ℤ) • castPoly (q := B.P.q L)
      (centerLiftPoly mb + (p ^ e : ℤ) • e_in) = _
    rw [← map_zsmul, Nat.cast_pow]
  rw [decrypt, hph, coeffs_mapPoly, coeffs_centerLiftPoly, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom]
  cases b
  · simpa only [mb, Bool.false_eq_true, ↓reduceIte, Negacyclic.coeffs_smul, Negacyclic.coeffs_add,
      Negacyclic.coeffs_zero, coeffs_centerLiftPoly, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
      ZMod.valMinAbs_zero, smul_eq_mul, zero_add, Int.coe_castRingHom, decide_eq_false_iff_not,
      not_not] using he₀.1
  · simpa only [mb, ↓reduceIte, Negacyclic.coeffs_smul, Negacyclic.coeffs_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hc1, Int.coe_castRingHom, decide_eq_true_eq] using he₀.2

/-- Necessity: removing the noise-budget gate breaks `IND-CPA^D` on
`bgvPackedBootstrapUnguardedScheme` with exact advantage `1` in `1` decryption query (`Enc(0, 1)`,
`(p ^ e - 1)` additions via `.leveled .add`, `Dec(p ^ e - 1)` where `msg0 = msg1 = 0`), under
full uniform masks and arbitrary secret/key-error laws. -/
theorem indCPADAdvantage_bgvPackedBootstrapUnguarded_eq_one {m L p e mAut : ℕ}
    (B : PackedBootstrapParams m L p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (bootRlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (bootBabyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootGiantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (bootSwapErrLaw bootBkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (v₀ : ZMod (p ^ e))
    (he : ∀ e_in ∈ errLaw.support,
      let c : ℤ := e_in.coeffs ⟨0, pow_pos (by decide : 0 < 2) m⟩
      (((p ^ e : ℤ) * ((p ^ e : ℤ) * c) : ℤ) : ZMod (B.P.q L)).valMinAbs.cast = v₀ ∧
      (((p ^ e : ℤ) * (1 + (p ^ e : ℤ) * c) : ℤ) : ZMod (B.P.q L)).valMinAbs.cast ≠ v₀) :
    indCPADAdvantage
      (bgvPackedBootstrapUnguardedScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
      (bgvPackedBootstrapAddWrapAttackAdv v₀) = 1 := by
  have ht : 2 ≤ p ^ e := B.P.ht
  have hgame (b : Bool) :
      indCPADRealGame (bgvPackedBootstrapUnguardedScheme B auts secretLaw errLaw rlkErrLaw
        autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw) b
        (bgvPackedBootstrapAddWrapAttackAdv v₀) = PMF.pure b := by
    let : NeZero (B.P.q (Fin.last L).val) :=
      ⟨B.P.q_ne_zero (Nat.lt_succ_iff.mp (Fin.last L).isLt)⟩
    unfold indCPADRealGame bgvPackedBootstrapAddWrapAttackAdv
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
    rw [show indCPADOracle (bgvPackedBootstrapUnguardedScheme B auts secretLaw errLaw rlkErrLaw
          autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw)
          kp.pk kp.sk b (INDCPADQuery.enc 0 1) ⟨[]⟩ =
        (Probability.PMF.uniformOfFintype (Negacyclic (ZMod (B.P.q (Fin.last L).val)) (2 ^ m))).bind
          fun a => errLaw.bind fun e_in =>
            let ct : Σ ℓ : Fin (L + 1), Ciphertext (2 ^ m) (B.P.q ℓ.val) :=
              ⟨Fin.last L, encrypt (p ^ e) (castPoly kp.sk) a e_in (if b then 1 else 0)⟩
            PMF.pure (ct, ⟨[⟨0, 1, ct⟩]⟩) by
      simp [indCPADOracle, bgvPackedBootstrapUnguardedScheme, bgvUnguardedScheme,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]]
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun e_in hm => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨es, hrun, _, _, hlast⟩ := runWith_evalAddChain_eq B auts secretLaw errLaw rlkErrLaw
      autErrLaw bootRlkErrLaw bootBabyErrLaws bootGiantErrLaws bootSwapErrLaw bootBkErrLaw b kp
      (encrypt (p ^ e) (castPoly kp.sk) a e_in (if b then 1 else 0)) (p ^ e - 1)
    rw [hrun, PMF.pure_bind]
    simp only [indCPADOracle, bgvPackedBootstrapUnguardedScheme, bgvUnguardedScheme, hlast,
      Nat.sub_add_cancel (by omega : 1 ≤ p ^ e), ZMod.natCast_self, zero_smul, ↓reduceIte,
      PMF.map, PMF.pure_bind, Function.comp_def]
    exact congrArg PMF.pure (bgv_dec_nsmulCt_encrypt_eq B b v₀ kp.sk a e_in (he e_in hm))
  rw [indCPADAdvantage, hgame false, hgame true]
  simp [Game.advantage, Game.succProbability]

/-! ### 6. Closed Non-Degenerate and Boundary Witnesses -/

private def witPackAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime (2 ^ 1)} :=
  fun _ => ⟨3, by decide, by decide⟩

private theorem two_pow_le_of_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_lt_of_lt {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem two_pow_pos (a : ℕ) : 1 ≤ 2 ^ a :=
  Nat.pow_pos (by decide)

private theorem witPack_Q_bounds :
    let Q := 2 ^ 669 - 1
    1001 ≤ Q ∧ Q % 5 = 1 ∧ Nat.Coprime 5 Q ∧ Q ≤ 2 ^ (21 * 32) ∧ 2 ^ 656 ≤ 2 * Q := by
  intro Q
  have h2 : 2 ^ 669 % 5 = 2 := by
    have hmul : 2 ^ 669 = (2 ^ 4) ^ 167 * 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [hmul, Nat.mul_mod, Nat.pow_mod, show 2 ^ 4 % 5 = 1 by decide, one_pow]
    rfl
  have h1 : 1 ≤ 2 ^ 669 := two_pow_pos 669
  have h656 : 2 ^ 656 ≤ 2 ^ 669 := two_pow_le_of_le (by decide)
  have h1001 : 1001 ≤ 2 ^ 656 := (by decide : 1001 ≤ 2 ^ 10).trans (two_pow_le_of_le (by decide))
  have hmod : Q % 5 = 1 := by omega
  refine ⟨by omega, hmod,
    Nat.coprime_iff_gcd_eq_one.mpr
      ((Nat.gcd_rec 5 Q).trans (congrArg (fun x => Nat.gcd x 5) hmod)),
    (Nat.sub_le _ _).trans (two_pow_le_of_le (by decide)), by omega⟩

private theorem witPack_noise_le :
    bgvPackedBootstrapNoise 1 5 1 1 1 1 32 21 1 1 81 ≤ 2 ^ 645 := by
  let B_c2s := bgvPrimePowerLinearNoise 1 25 25 1 1 32 21 1 (bgvHomLinearPhaseNoise 2 25 25 1)
  have hBc : B_c2s ≤ 2 ^ 47 := by
    norm_num [B_c2s, bgvPrimePowerLinearNoise, bgvHomLinearPhaseNoise, SlotBatching.bsgsKsFactor]
  have hHd : bgvHornerNoise 2 25 25 32 21 1 B_c2s 13 ≤ 2 ^ 640 := by
    simpa only [show 52 + (13 - 1) * 49 = 640 by decide] using bgvHornerNoise_le_pow (a := 52)
      (c := 49) (by linarith [hBc, (by norm_num :
        2 * 2 ^ 47 * (25 / 2) + (25 * 21 * 2 * (2 ^ 32 - 1) * 1 + 25 / 2) ≤ 2 ^ 52)])
      (by linarith [hBc, (by norm_num : 2 * 2 ^ 47 + 1 ≤ 2 ^ 49)]) 13
  have hBI : (B_c2s + bgvHornerNoise 2 25 25 32 21 1 B_c2s 13) / 5 ≤ 2 ^ 640 :=
    Nat.div_le_of_le_mul ((Nat.add_le_add (hBc.trans (two_pow_le_of_le (by decide))) hHd).trans
      ((le_of_eq (two_mul _).symm).trans (Nat.mul_le_mul_right _ (by decide))))
  have hBs : bgvPrimePowerLinearNoise 1 5 25 1 1 32 21 1
      ((B_c2s + bgvHornerNoise 2 25 25 32 21 1 B_c2s 13) / 5) ≤ 2 ^ 644 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hBI)) _).trans (by
      rw [show 2 * (1 * 1 * 2 ^ 1 * (5 / 2) * 2 ^ 640) = 2 ^ 643 by
        rw [← mul_assoc, show 2 * (1 * 1 * 2 ^ 1 * (5 / 2)) = 2 ^ 3 by decide, ← pow_add]]
      exact (Nat.add_le_add_left ((by norm_num [SlotBatching.bsgsKsFactor] : _ ≤ 2 ^ 45).trans
        (two_pow_le_of_le (by decide : 45 ≤ 643))) _).trans_eq (by rw [← two_mul, ← pow_succ']))
  dsimp only [bgvPackedBootstrapNoise, bgvPackedBootstrapNoiseWith, bgvDigitExtractNoiseWith]
  rw [show (1 : ℕ) + 1 = 2 from rfl, show 5 ^ 2 = 25 from rfl, show 5 ^ 1 = 5 from rfl,
    show (2 * 2 - 1) * (5 - 1) + 1 = 13 from rfl,
    show ((81 : ℕ) : ZMod 5).valMinAbs.natAbs = 1 by decide, one_mul,
    show bgvHomLinearPhaseNoise (2 ^ 1) 5 25 1 = 150 by norm_num [bgvHomLinearPhaseNoise]]
  exact (Nat.add_le_add ((by decide : 150 ≤ 2 ^ 8).trans
    (two_pow_le_of_le (by decide : 8 ≤ 644))) hBs).trans_eq (by rw [← two_mul, ← pow_succ'])

private def witPackLeveledOf (Q : ℕ) (hge : 1001 ≤ Q) (hmod : Q % 5 = 1)
    (hle : Q ≤ 2 ^ (21 * 32)) : LeveledParams (2 ^ 1) (5 ^ 1) 1 where
  q := fun ℓ => if ℓ = 0 then 1001 else Q
  b := fun ℓ => if ℓ = 0 then 10 else 32
  ksLen := fun ℓ => if ℓ = 0 then 1 else 21
  freshBd := 7
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos := fun ℓ _ => by
    by_cases h : ℓ = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      omega
  hq_mono := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    exact hge
  hq_mod := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    change 1001 % 5 = Q % 5
    omega
  hq_decomp := fun ℓ _ => by
    by_cases h : ℓ = 0
    · simp only [h, ↓reduceIte]
      decide
    · simp only [h, ↓reduceIte]
      exact hle

private def witPackParamsOf (Q : ℕ) (hge : 1001 ≤ Q) (hmod : Q % 5 = 1)
    (hcop : Nat.Coprime 5 Q) (hle : Q ≤ 2 ^ (21 * 32)) : PackedBootstrapParams 1 1 5 1 where
  hm := by decide
  hpo := by decide
  ζ₀ := 2
  hζ₀ := by decide
  P := witPackLeveledOf Q hge hmod hle
  r := 1
  q₀ := 81
  n₁ := 1
  n₂ := 1
  bBoot := 32
  ksLenBoot := 21
  bootKskBd := 1
  bkBd := 1
  hn := fun _ _ => by decide
  hp := fun _ _ => by decide
  hq₀_mod := fun _ _ => by
    change 81 % 5 ^ 1 = 1001 % 5 ^ 1
    decide
  hcop := fun _ _ => hcop
  hQ_decomp := fun _ _ => hle

private def witPackParams : PackedBootstrapParams 1 1 5 1 :=
  let h := witPack_Q_bounds
  witPackParamsOf (2 ^ 669 - 1) h.1 h.2.1 h.2.2.1 h.2.2.2.1

private theorem pure_bd_p {d : ℕ} {v : Negacyclic ℤ d} {b : ℤ}
    (hv : ∀ i, |v.coeffs i| ≤ b) : ∀ x ∈ (PMF.pure v).support, ∀ i, |x.coeffs i| ≤ b := by
  intro x hx
  supp_cases hx
  exact hv

private def witPackS : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
private def witPackE0 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
private def witPackEr : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 1]
private def witPackM : Negacyclic (ZMod (5 ^ 1)) 2 := Negacyclic.ofCoeffs ![2, 3]

private theorem witPack_hok_q {Q n : ℕ} (hmul : 2 ^ 656 ≤ 2 * Q) (hn : n ≤ 2 ^ 645) :
    bgvBudgetOk Q n = true :=
  decide_eq_true (by
    have h1 := (Nat.mul_le_mul_left 2 hn).trans_eq (by rw [← pow_succ'] : 2 * 2 ^ 645 = 2 ^ 646)
    have h2 : 2 ^ 646 < 2 ^ 656 := two_pow_lt_of_lt (by decide)
    omega)

private theorem witPack_min0 (Q : ℕ) (hge : 1001 ≤ Q) (hmod : Q % 5 = 1)
    (hcop : Nat.Coprime 5 Q) (hle : Q ≤ 2 ^ (21 * 32)) :
    bgvMinNoiseBd (witPackParamsOf Q hge hmod hcop hle).P 0 = 7 := by
  have h8 : 8 ≤ modSwitchNoiseBound 2 5 Q 1001 1 7 :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  simp [bgvMinNoiseBd, bgvMinNoiseSteps, witPackParamsOf, witPackLeveledOf,
    decide_eq_false (by omega : ¬ modSwitchNoiseBound 2 5 Q 1001 1 7 < 7)]

private theorem witPack_cyc (Q : ℕ) (hge : 1001 ≤ Q) (hmod : Q % 5 = 1)
    (hcop : Nat.Coprime 5 Q) (hle : Q ≤ 2 ^ (21 * 32)) (hmul : 2 ^ 656 ≤ 2 * Q)
    {n : ℕ} (hn7 : 7 ≤ n) (hn : n ≤ 2 ^ 645) :
    let B := witPackParamsOf Q hge hmod hcop hle
    let S := bgvPackedBootstrapScheme B witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
      (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (fun _ => PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (PMF.pure witPackEr)
    S.evalPlain .packedBootstrap [S.evalPlain (.leveled .modSwitch)
      [some (⟨Fin.last 1, n⟩, witPackM)]] = some (⟨Fin.last 1, B.bootOutBd⟩, witPackM) := by
  intro B S
  have h7 : 7 ≤ 2 ^ 645 := (by decide : 7 ≤ 2 ^ 3).trans (two_pow_le_of_le (by decide))
  have hout : B.bootOutBd ≤ 2 ^ 645 := max_le h7 witPack_noise_le
  let b0 := modSwitchNoiseBound 2 5 Q 1001 1 n
  have hb0_ge : 7 ≤ b0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hB' := ((Nat.mul_le_mul_left (2 * 1001) hn).trans ((Nat.mul_le_mul_right _
    (by decide : 2 * 1001 ≤ 2 ^ 11)).trans_eq (by rw [← pow_add]))).trans hmul
  have hb0_le : b0 ≤ 10 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hb0_ok : bgvBudgetOk 1001 b0 = true := decide_eq_true (by omega)
  have hbt : bgvPackedBootstrapStepMeta B ⟨(0 : Fin 2), b0⟩ = some ⟨Fin.last 1, B.bootOutBd⟩ :=
    ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨rfl, decide_eq_true (by
      change 2 * (5 : ℤ) * ((2 * 81 * (b0 : ℤ) + 1001 * 5 * (1 + 2 * 1)) / (2 * 1001)) +
        81 * (1 + 2 * 1) ≤ 2 * 81 * ((5 - 1) / 2 : ℕ)
      omega)⟩, witPack_hok_q hmul hout⟩)
  simp only [S, bgvPackedBootstrapScheme, bgvPackedBootstrapEvalPlain, bgvLeveledEvalPlain,
    List.mapM_cons, List.mapM_nil, bgvEffMsg, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, List.map_cons, List.map_nil, Option.map_some, bgvStepMeta, bgvRawStepMeta,
    bgvEffMeta_eq_self B.P (witPack_hok_q hmul h7) (u := ⟨Fin.last 1, n⟩) hn7
      (witPack_hok_q hmul hn), show (0 : ℕ) < (Fin.last 1).val by decide, ↓reduceDIte,
    show modSwitchNoiseBound (2 ^ 1) (5 ^ 1) (B.P.q ↑(Fin.last 1))
      (B.P.q (↑(Fin.last 1) - 1)) B.P.secretBd n = b0 from rfl,
    show (⟨⟨↑(Fin.last 1) - 1, _⟩, b0⟩ : TrackedMeta 1) = ⟨0, b0⟩ from rfl, Fin.val_zero,
    show bgvBudgetOk (B.P.q 0) b0 = true from hb0_ok, ↓reduceIte,
    bgvEffMeta_eq_self B.P (witPack_hok_q hmul h7) (u := ⟨0, b0⟩)
      (witPack_min0 Q hge hmod hcop hle ▸ hb0_ge) hb0_ok, hbt]

private theorem witPack_slots_ne (Q : ℕ) (hge : 1001 ≤ Q) (hmod : Q % 5 = 1)
    (hcop : Nat.Coprime 5 Q) (hle : Q ≤ 2 ^ (21 * 32)) :
    let B := witPackParamsOf Q hge hmod hcop hle
    let e := primePowerBatchEquiv (m := 1) (p := 5) (k := 1) B.hm B.hpo B.ζ₀ B.hζ₀ witPackM
    let slot0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    e 0 slot0 ≠ 0 ∧ e 1 slot0 ≠ 0 ∧ e 0 slot0 ≠ e 1 slot0 := by
  intro B e slot0
  simp only [e, slot0, primePowerBatchEquiv_apply, primePowerCRTEquiv_apply,
    SlotBatching.slotIndex_val, henselLiftRoot, witPackM, B, witPackParamsOf]
  decide

private theorem witPack_depth4_ok (Q : ℕ) (hge : 1001 ≤ Q) (hmod : Q % 5 = 1)
    (hcop : Nat.Coprime 5 Q) (hle : Q ≤ 2 ^ (21 * 32)) (hmul : 2 ^ 656 ≤ 2 * Q) :
    let B := witPackParamsOf Q hge hmod hcop hle
    let u0 : TrackedMeta 1 := ⟨Fin.last 1, 7⟩
    let S := bgvPackedBootstrapScheme B witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
      (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (fun _ => PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (PMF.pure witPackEr)
    let x4 := S.evalPlain .packedBootstrap [S.evalPlain (.leveled .modSwitch)
      [S.evalPlain .packedBootstrap [S.evalPlain (.leveled .modSwitch) [some (u0, witPackM)]]]]
    let e := primePowerBatchEquiv (m := 1) (p := 5) (k := 1) B.hm B.hpo B.ζ₀ B.hζ₀ witPackM
    let slot0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    e 0 slot0 ≠ 0 ∧ e 1 slot0 ≠ 0 ∧ e 0 slot0 ≠ e 1 slot0 ∧
      x4 = some (⟨Fin.last 1, B.bootOutBd⟩, witPackM) ∧
      ∀ kp ∈ S.keyGen.support, ∀ c0 ∈ (S.enc kp.pk kp.sk (some (u0, witPackM))).support,
        S.dec kp.sk (S.evalCt kp.pk .packedBootstrap [S.evalCt kp.pk (.leveled .modSwitch)
          [S.evalCt kp.pk .packedBootstrap [S.evalCt kp.pk (.leveled .modSwitch) [c0]]]]) =
          PMF.pure (some witPackM) := by
  intro B u0 S x4 e slot0
  have hs := pure_bd_p (v := witPackS) (b := 1) fun i => by fin_cases i <;> decide
  have he₀ := pure_bd_p (v := witPackE0) (b := 1) fun i => by fin_cases i <;> decide
  have her := pure_bd_p (v := witPackEr) (b := 1) fun i => by fin_cases i <;> decide
  have h7 : 7 ≤ 2 ^ 645 := (by decide : 7 ≤ 2 ^ 3).trans (two_pow_le_of_le (by decide))
  have hout : B.bootOutBd ≤ 2 ^ 645 := max_le h7 witPack_noise_le
  have hx4 : x4 = some (⟨Fin.last 1, B.bootOutBd⟩, witPackM) :=
    (congrArg (fun z => S.evalPlain .packedBootstrap [S.evalPlain (.leveled .modSwitch) [z]])
      (witPack_cyc Q hge hmod hcop hle hmul le_rfl h7)).trans
      (witPack_cyc Q hge hmod hcop hle hmul (le_max_left _ _) hout)
  have hslot := witPack_slots_ne Q hge hmod hcop hle
  refine ⟨hslot.1, hslot.2.1, hslot.2.2, hx4, fun kp hkp c0 hc0 => ?_⟩
  have hk := validPackedBootstrapEvalKeys_of_keyGen B witPackAuts hs her (fun _ => her)
    (fun _ _ => her) (fun _ _ _ _ => her) (fun _ _ _ _ => her) (fun _ _ => her)
    (fun _ _ => her) hkp
  have hp0 := validPair_enc B.P witPackAuts (freshErrBd := 1) (secretLaw := PMF.pure witPackS)
    (rlkErrLaw := PMF.pure witPackEr) (autErrLaw := fun _ => PMF.pure witPackEr)
    (fun _ => (by decide : 5 ^ 1 / 2 + 5 ^ 1 * 1 ≤ 7)) (fun _ => hk.1.1) (fun _ => he₀)
    kp.pk.leveled (some (u0, witPackM)) hc0
  have hst := validPackedBootstrapPair_eval B witPackAuts hk
  exact bgvLeveled_dec_eq_some B.P witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
    (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (u := ⟨Fin.last 1, B.bootOutBd⟩)
    (hst .packedBootstrap (.cons (hst (.leveled .modSwitch) (.cons (hst .packedBootstrap
      (.cons (hst (.leveled .modSwitch) (.cons hp0 .nil)) .nil)) .nil)) .nil))
    ((congrArg (bgvEffMsg B.P) hx4).trans (by
      simp only [bgvEffMsg, Option.bind_some, bgvEffMeta_eq_self B.P (witPack_hok_q hmul h7)
        (u := ⟨Fin.last 1, B.bootOutBd⟩) (le_max_left 7 _) (witPack_hok_q hmul hout),
        Option.map_some]))

-- Witness 1a (Closed depth-4 > L = 1 packed SIMD bootstrapped cycle):
-- `m = 1, d = 2, p = 5, ζ₀ = 2, e = 1, r = 1, L = 1, q 0 = 1001, q₀ = 81, q 1 = 2 ^ 669 - 1`,
-- `n₁ = n₂ = 1, bBoot = 32, ksLenBoot = 21`, deterministic nonzero secret `s = ![1, -1]`,
-- multi-slot message `m = ![2, 3]` (distinct nonzero slots `3, 1`), and deterministic nonzero
-- fresh/key errors; executes `enc (1, bd 7) → modSwitch (0, bd ≤ 10) → packedBootstrap (1)`
-- `→ modSwitch (0, bd ≤ 10) → packedBootstrap (1) → dec = PMF.pure (some m)`.
private example :
    let h := witPack_Q_bounds
    let B := witPackParamsOf (2 ^ 669 - 1) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    let u0 : TrackedMeta 1 := ⟨Fin.last 1, 7⟩
    let S := bgvPackedBootstrapScheme B witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
      (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (fun _ => PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (PMF.pure witPackEr)
    let x4 := S.evalPlain .packedBootstrap [S.evalPlain (.leveled .modSwitch)
      [S.evalPlain .packedBootstrap [S.evalPlain (.leveled .modSwitch) [some (u0, witPackM)]]]]
    let e := primePowerBatchEquiv (m := 1) (p := 5) (k := 1) B.hm B.hpo B.ζ₀ B.hζ₀ witPackM
    let slot0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    e 0 slot0 ≠ 0 ∧ e 1 slot0 ≠ 0 ∧ e 0 slot0 ≠ e 1 slot0 ∧
      x4 = some (⟨Fin.last 1, B.bootOutBd⟩, witPackM) ∧
      ∀ kp ∈ S.keyGen.support, ∀ c0 ∈ (S.enc kp.pk kp.sk (some (u0, witPackM))).support,
        S.dec kp.sk (S.evalCt kp.pk .packedBootstrap [S.evalCt kp.pk (.leveled .modSwitch)
          [S.evalCt kp.pk .packedBootstrap [S.evalCt kp.pk (.leveled .modSwitch) [c0]]]]) =
          PMF.pure (some witPackM) := by
  intro h
  exact witPack_depth4_ok (2 ^ 669 - 1) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

-- Witness 1b (Exact zero-slack `IND-CPA^D = IND-CPA` on the same depth-4 packed scheme).
private example :
    let B := witPackParams
    let S := bgvPackedBootstrapScheme B witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
      (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (fun _ => PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) (PMF.pure witPackEr)
      (PMF.pure witPackEr)
    ∀ A, indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bgvPackedBootstrapIdealDecComp B) A) := by
  have hs := pure_bd_p (v := witPackS) (b := 1) fun i => by fin_cases i <;> decide
  have he₀ := pure_bd_p (v := witPackE0) (b := 1) fun i => by fin_cases i <;> decide
  have her := pure_bd_p (v := witPackEr) (b := 1) fun i => by fin_cases i <;> decide
  intro B S A
  exact indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage B witPackAuts _ _ _ _ _ _ _ _ _
    (fun _ => ⟨⟨by decide, hs, he₀, her, fun _ => her⟩,
      fun _ _ => her, fun _ _ _ _ => her, fun _ _ _ _ => her, fun _ _ => her, fun _ _ => her⟩) A

private def witPackSmallLeveled : LeveledParams (2 ^ 1) (5 ^ 1) 1 where
  q := fun _ => 17
  b := fun _ => 5
  ksLen := fun _ => 1
  freshBd := 7
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos := fun _ _ => by decide
  hq_mono := fun _ _ => le_rfl
  hq_mod := fun _ _ => rfl
  hq_decomp := fun _ _ => by decide

-- Witness 2 (Exact `Adv = 1` unguarded packed bootstrapped BGV attack at `p = 5, e = 1, q = 17`):
-- uniform nonzero `±1` secret/key-error laws, fresh error `![1, -1]` (clean fresh decryption for
-- every `s, a, msg`), `5`-fold addition wrap-around (`3 ≠ 1` mod `5`), exact `indCPADAdvantage = 1`
-- in `1` decryption query.
private example :
    let B : PackedBootstrapParams 1 1 5 1 :=
      { hm := by decide, hpo := by decide, ζ₀ := 2, hζ₀ := by decide, P := witPackSmallLeveled,
        r := 1, q₀ := 17, n₁ := 1, n₂ := 1, bBoot := 5, ksLenBoot := 1, bootKskBd := 1, bkBd := 1,
        hn := fun _ _ => by decide, hp := fun _ _ => by decide, hq₀_mod := fun _ _ => rfl,
        hcop := fun _ _ => by decide, hQ_decomp := fun _ _ => by decide }
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let U := bgvPackedBootstrapUnguardedScheme B witPackAuts sLaw (PMF.pure e₀) sLaw
      (fun _ => sLaw) sLaw (fun _ => sLaw) (fun _ => sLaw) sLaw sLaw
    (∀ s a msg, decrypt 5 (castPoly (q := B.P.q 1) s) (encrypt 5 (castPoly s) a e₀ msg) = msg) ∧
      DecQueryBounded (bgvPackedBootstrapAddWrapAttackAdv (m := 1) (L := 1) (p := 5) (e := 1)
        (mAut := 1) (n₁ := 1) (n₂ := 1) (ksLenBoot := 1) (q := B.P.q) (ksLen := B.P.ksLen)
        (3 : ZMod 5)) 1 ∧
      indCPADAdvantage U (bgvPackedBootstrapAddWrapAttackAdv (3 : ZMod 5)) = 1 := by
  intro B sLaw e₀ U
  exact ⟨fun s a msg => decrypt_encrypt (B_e := 1) (castPoly s) a e₀ msg
      (fun i => by fin_cases i <;> decide) (by decide),
    decQueryBounded_bgvPackedBootstrapAddWrapAttackAdv (m := 1) (L := 1) (p := 5) (e := 1)
      (mAut := 1) (n₁ := 1) (n₂ := 1) (ksLenBoot := 1) (q := B.P.q) (ksLen := B.P.ksLen)
      (3 : ZMod 5),
    indCPADAdvantage_bgvPackedBootstrapUnguarded_eq_one B witPackAuts sLaw (PMF.pure e₀) sLaw
      (fun _ => sLaw) sLaw (fun _ => sLaw) (fun _ => sLaw) sLaw sLaw (3 : ZMod 5)
      fun e_in he => by
        rw [(PMF.mem_support_pure_iff _ _).mp he]
        exact ⟨by decide, by decide⟩⟩

-- Witness 3 (Boundaries):
-- (a) level `≠ 0` rejects `.packedBootstrap`;
-- (b) `r = 0` rejects `.packedBootstrap` at level `0` and admits exact equality for arbitrary
--     packed-boot error laws without `hn`, `hp`, `hq₀_mod`, `hcop`, `hQ_decomp`, or `boot*_le`;
-- (c) `r = 1` with `bgvBudgetOk (P.q L) bootOutBd = false` rejects `.packedBootstrap` at level `0`
--     and admits exact equality for arbitrary packed-boot error laws;
-- (d) `bgvBudgetOk (P.q L) P.freshBd = false` collapses `bgvEffMsg`/`enc` to `none` and admits
--     exact equality for arbitrary unbounded laws;
-- (e) `q₀ = 0, r = 1` with `bgvBudgetOk (P.q L) bootOutBd = true` fails `bgvRefreshMarginOk`,
--     rejects `.packedBootstrap` at level `0`, and admits exact equality for arbitrary packed-boot
--     error laws without `hcop`, `hQ_decomp`, or `boot*_le`.
private example :
    let m := witPackM
    let B_r0 : PackedBootstrapParams 1 1 5 1 :=
      { hm := by decide, hpo := by decide, ζ₀ := 2, hζ₀ := by decide, P := witPackSmallLeveled,
        r := 0, q₀ := 17, n₁ := 1, n₂ := 1, bBoot := 0, ksLenBoot := 0, bootKskBd := 0, bkBd := 0,
        hn := fun h _ => absurd h (by decide), hp := fun h _ => absurd h (by decide),
        hq₀_mod := fun h _ => absurd h (by decide), hcop := fun h _ => absurd h (by decide),
        hQ_decomp := fun h _ => absurd h (by decide) }
    let P_q0 : LeveledParams (2 ^ 1) (5 ^ 1) 1 :=
      { q := fun _ => 1000, b := fun _ => 10, ksLen := fun _ => 1, freshBd := 7, kskBd := 1,
        secretBd := 1, ht := by decide, hq_pos := fun _ _ => by decide,
        hq_mono := fun _ _ => le_rfl, hq_mod := fun _ _ => rfl, hq_decomp := fun _ _ => by decide }
    let hq0_m : bgvRefreshMarginOk (2 ^ 1) 5 1 1 (P_q0.q 0) 0 P_q0.secretBd
        (bgvMinNoiseBd P_q0 0) = false := by decide
    let B_q0 : PackedBootstrapParams 1 1 5 1 :=
      { hm := by decide, hpo := by decide, ζ₀ := 2, hζ₀ := by decide, P := P_q0,
        r := 1, q₀ := 0, n₁ := 1, n₂ := 1, bBoot := 0, ksLenBoot := 0, bootKskBd := 0, bkBd := 0,
        hn := fun h _ => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        hp := fun h _ => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        hq₀_mod := fun h _ => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        hcop := fun h _ => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        hQ_decomp := fun h _ => (Bool.false_ne_true (hq0_m.symm.trans h)).elim }
    let hbo_false : bgvBudgetOk (witPackSmallLeveled.q 1)
        (max witPackSmallLeveled.freshBd
          (bgvPackedBootstrapNoise 1 5 1 1 1 1 0 0 0 0 17)) = false := by
      rw [bgvBudgetOk, decide_eq_false_iff_not, not_lt]
      have h7 : 50 ≤ bgvPackedBootstrapNoise 1 5 1 1 1 1 0 0 0 0 17 := by
        dsimp only [bgvPackedBootstrapNoise, bgvPackedBootstrapNoiseWith]
        have hhom : bgvHomLinearPhaseNoise (2 ^ 1) (5 ^ 1) (5 ^ (1 + 1)) 0 = 50 := by
          norm_num [bgvHomLinearPhaseNoise]
        omega
      have hq : witPackSmallLeveled.q 1 = 17 := rfl
      omega
    let B_bo : PackedBootstrapParams 1 1 5 1 :=
      { hm := by decide, hpo := by decide, ζ₀ := 2, hζ₀ := by decide, P := witPackSmallLeveled,
        r := 1, q₀ := 17, n₁ := 1, n₂ := 1, bBoot := 0, ksLenBoot := 0, bootKskBd := 0, bkBd := 0,
        hn := fun _ h => (Bool.false_ne_true (hbo_false.symm.trans h)).elim,
        hp := fun _ h => (Bool.false_ne_true (hbo_false.symm.trans h)).elim,
        hq₀_mod := fun _ h => (Bool.false_ne_true (hbo_false.symm.trans h)).elim,
        hcop := fun _ h => (Bool.false_ne_true (hbo_false.symm.trans h)).elim,
        hQ_decomp := fun _ h => (Bool.false_ne_true (hbo_false.symm.trans h)).elim }
    let P_bad : LeveledParams (2 ^ 1) (5 ^ 1) 0 :=
      { q := fun _ => 5, b := fun _ => 3, ksLen := fun _ => 1, freshBd := 3, kskBd := 1,
        secretBd := 1, ht := by decide, hq_pos := fun _ _ => by decide,
        hq_mono := fun _ h => by omega, hq_mod := fun _ h => by omega,
        hq_decomp := fun _ _ => by decide }
    let B_bad : PackedBootstrapParams 1 0 5 1 :=
      { hm := by decide, hpo := by decide, ζ₀ := 2, hζ₀ := by decide, P := P_bad,
        r := 0, q₀ := 5, n₁ := 1, n₂ := 1, bBoot := 0, ksLenBoot := 0, bootKskBd := 0, bkBd := 0,
        hn := fun h _ => absurd h (by decide), hp := fun h _ => absurd h (by decide),
        hq₀_mod := fun h _ => absurd h (by decide), hcop := fun h _ => absurd h (by decide),
        hQ_decomp := fun h _ => absurd h (by decide) }
    let B_lvl : PackedBootstrapParams 1 1 5 1 :=
      { hm := by decide, hpo := by decide, ζ₀ := 2, hζ₀ := by decide, P := witPackSmallLeveled,
        r := 1, q₀ := 17, n₁ := 1, n₂ := 1, bBoot := 5, ksLenBoot := 1, bootKskBd := 1, bkBd := 1,
        hn := fun _ _ => by decide, hp := fun _ _ => by decide, hq₀_mod := fun _ _ => rfl,
        hcop := fun _ _ => by decide, hQ_decomp := fun _ _ => by decide }
    bgvPackedBootstrapStepMeta B_lvl ⟨Fin.last 1, 7⟩ = none ∧
      bgvPackedBootstrapStepMeta B_r0 ⟨0, 7⟩ = none ∧
      bgvPackedBootstrapStepMeta B_q0 ⟨0, 7⟩ = none ∧
      bgvPackedBootstrapStepMeta B_bo ⟨0, 7⟩ = none ∧
      bgvBudgetOk (B_bad.P.q 0) B_bad.P.freshBd = false ∧
      bgvPackedBootstrapEvalPlain B_lvl witPackAuts .packedBootstrap
        [some (⟨Fin.last 1, 7⟩, m)] = none ∧
      (∀ (rlkB : PMF (Negacyclic ℤ 2)) (babyB giantB : Fin 1 → PMF (Negacyclic ℤ 2))
        (swB bkB : PMF (Negacyclic ℤ 2)) A,
        let S := bgvPackedBootstrapScheme B_r0 witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
          (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) rlkB babyB giantB swB bkB
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain
            (bgvPackedBootstrapIdealDecComp B_r0) A)) ∧
      (∀ (rlkB : PMF (Negacyclic ℤ 2)) (babyB giantB : Fin 1 → PMF (Negacyclic ℤ 2))
        (swB bkB : PMF (Negacyclic ℤ 2)) A,
        let S := bgvPackedBootstrapScheme B_q0 witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
          (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) rlkB babyB giantB swB bkB
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain
            (bgvPackedBootstrapIdealDecComp B_q0) A)) ∧
      (∀ (rlkB : PMF (Negacyclic ℤ 2)) (babyB giantB : Fin 1 → PMF (Negacyclic ℤ 2))
        (swB bkB : PMF (Negacyclic ℤ 2)) A,
        let S := bgvPackedBootstrapScheme B_bo witPackAuts (PMF.pure witPackS) (PMF.pure witPackE0)
          (PMF.pure witPackEr) (fun _ => PMF.pure witPackEr) rlkB babyB giantB swB bkB
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain
            (bgvPackedBootstrapIdealDecComp B_bo) A)) ∧
      (∀ (sL eL rL : PMF (Negacyclic ℤ 2)) (aL : Fin 1 → PMF (Negacyclic ℤ 2))
        (rlkB : PMF (Negacyclic ℤ 2)) (babyB giantB : Fin 1 → PMF (Negacyclic ℤ 2))
        (swB bkB : PMF (Negacyclic ℤ 2)),
        let S := bgvPackedBootstrapScheme B_bad witPackAuts sL eL rL aL rlkB babyB giantB swB bkB
        (∀ x, bgvEffMsg B_bad.P x = none) ∧
          (∀ pk s x ct, ct ∈ (S.enc pk s x).support → ct = none) ∧
          ∀ A, indCPADAdvantage S A =
            indCPAAdvantage S (toPassiveAdversary S.evalPlain
              (bgvPackedBootstrapIdealDecComp B_bad) A)) := by
  have hs := pure_bd_p (v := witPackS) (b := 1) fun i => by fin_cases i <;> decide
  have he₀ := pure_bd_p (v := witPackE0) (b := 1) fun i => by fin_cases i <;> decide
  have her := pure_bd_p (v := witPackEr) (b := 1) fun i => by fin_cases i <;> decide
  intro m B_r0 P_q0 hq0_m B_q0 hbo_false B_bo P_bad B_bad B_lvl
  have hbo_bad : bgvBudgetOk (B_bo.P.q 1) B_bo.bootOutBd = false := hbo_false
  refine ⟨by simp [bgvPackedBootstrapStepMeta],
    by simp [bgvPackedBootstrapStepMeta, bgvPackedBootMarginOk, bgvRefreshMarginOk, B_r0,
      witPackSmallLeveled],
    by simp [bgvPackedBootstrapStepMeta, bgvPackedBootMarginOk, bgvRefreshMarginOk, B_q0, P_q0],
    by simp [bgvPackedBootstrapStepMeta, hbo_bad], by decide,
    by
      simp only [bgvPackedBootstrapEvalPlain, bgvEffMsg, List.mapM_cons, List.mapM_nil,
        Option.bind_eq_bind, Option.pure_def]
      cases h1 : bgvEffMeta B_lvl.P ⟨Fin.last 1, 7⟩ with
      | none => rfl
      | some u =>
        have hlev : u.level = Fin.last 1 := by
          simp only [bgvEffMeta] at h1
          split_ifs at h1
          cases h1
          rfl
        have hv : u.level.val = 1 := congrArg Fin.val hlev
        simp only [h1, Option.map_some, Option.bind_some,
          bgvPackedBootstrapStepMeta, hv, one_ne_zero, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Option.map_none],
    fun _ _ _ _ _ A => indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage (freshErrBd := 1)
      B_r0 _ _ _ _ _ _ _ _ _ _
      (fun _ => ⟨⟨by decide, hs, he₀, her, fun _ => her⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩) A,
    fun _ _ _ _ _ A => indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage (freshErrBd := 1)
      B_q0 _ _ _ _ _ _ _ _ _ _
      (fun _ => ⟨⟨by decide, hs, he₀, her, fun _ => her⟩,
        fun h => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        fun h => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        fun h => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        fun h => (Bool.false_ne_true (hq0_m.symm.trans h)).elim,
        fun h => (Bool.false_ne_true (hq0_m.symm.trans h)).elim⟩) A,
    fun _ _ _ _ _ A => indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage (freshErrBd := 1)
      B_bo _ _ _ _ _ _ _ _ _ _
      (fun _ => ⟨⟨by decide, hs, he₀, her, fun _ => her⟩,
        fun _ h => (Bool.false_ne_true (hbo_bad.symm.trans h)).elim,
        fun _ h => (Bool.false_ne_true (hbo_bad.symm.trans h)).elim,
        fun _ h => (Bool.false_ne_true (hbo_bad.symm.trans h)).elim,
        fun _ h => (Bool.false_ne_true (hbo_bad.symm.trans h)).elim,
        fun _ h => (Bool.false_ne_true (hbo_bad.symm.trans h)).elim⟩) A,
    fun sL eL rL aL rlkB babyB giantB swB bkB =>
      let hcol := bgvPackedBootstrap_all_none_of_top_bad B_bad _ sL eL rL aL rlkB babyB giantB
        swB bkB (by decide)
      ⟨hcol.1, hcol.2.1, fun A => indCPADAdvantage_bgvPackedBootstrap_eq_indCPAAdvantage
        (freshErrBd := 0) B_bad _ _ _ _ _ _ _ _ _ _ (fun h => absurd h (by decide)) A⟩⟩

end Cslib.Crypto.RLWE.BGV
