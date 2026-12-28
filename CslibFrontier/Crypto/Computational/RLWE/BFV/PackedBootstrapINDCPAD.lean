/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.LeveledINDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.BFV.PackedBootstrap

import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-Depth Zero-Slack IND-CPA^D Equivalence for Packed SIMD Bootstrapped BFV

Instantiates the stateful `IND-CPA^D` framework of
`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD` ([LiMicciancio2021]) for
single-modulus Halevi–Shoup packed SIMD self-bootstrapped BFV over `Negacyclic (ZMod Q) (2 ^ m)`
with odd prime-power plaintext modulus `p ^ e` and `r` noise-extraction digits, composing
`CslibFrontier.Crypto.Computational.RLWE.BFV.PackedBootstrap` with
`CslibFrontier.Crypto.Computational.RLWE.BFV.LeveledINDCPAD` for both Beigel–Tarui and Chen–Han
digit-extraction pipelines without duplicating leveled operations or relinearization keys
(background: [Brakerski2012], [ChenHan2018], [FanVercauteren2012], [Gentry2009],
[GentryHaleviSmart2012], [HaleviShoup2014], [HaleviShoup2018], [LiMicciancio2021],
[SmartVercauteren2014]):

1. **Packed bootstrapped BFV scheme** (`PackedBootstrapEvalKeys`, `PackedBootstrapOp`,
   `PackedBootstrapParams`, `PackedBootstrapLawBounds`, `bfvPackedBootstrapKeyGen`,
   `bfvPackedBootstrapWithStepOk`, `bfvPackedBootstrapWithEvalPlain`,
   `bfvPackedBootstrapWithEvalCt`, `bfvPackedBootstrapWithScheme`): wraps
   `Cslib.Crypto.RLWE.PackedBootstrapKeys` and leveled
   Galois automorphism keys `autk` (sharing `boot.rlk` across leveled and packed-bootstrapping
   operations), reuses `bfvPackedBootstrapKeyLaw` from
   `CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean`, delegates `.leveled` gates
   to `bfvLeveledEvalPlain` and `bfvLeveledEvalCt`, and gates `.packedBootstrap` on `p ^ e ≠ 1`,
   `bfvBootstrapMarginOk`, and `bfvBudgetOk (p ^ e) Q bootOutBd`.
2. **Exact-decryption invariant and zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`ValidPackedBootstrapEvalKeys`, `ValidPackedBootstrapState`,
   `validPackedBootstrapWithPair_eval`, `bfvPackedBootstrapWith_indCPADSmudgingContract`,
   `indCPADRealGame_bfvPackedBootstrapWith_eq_indCPAGame`,
   `indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage`,
   `indCPADGuessGame_bfvPackedBootstrapWith_eq_indCPAGuessGame`): proves
   `INDCPADSmudgingContract` with `δ = 0` and exact distribution equality between real `IND-CPA^D`
   and passive `IND-CPA` of `toPassiveAdversary` for every adversary `A`, with no bound on
   decryption queries or multiplicative/bootstrapping depth.
3. **Necessity at odd `p` via unguarded `t`-fold addition wrap-around**
   (`bfvPackedBootstrapWithUnguardedScheme`,
   `bfvPackedBootstrapAddWrapAttackAdv`, `decQueryBounded_bfvPackedBootstrapAddWrapAttackAdv`,
   `indCPADAdvantage_bfvPackedBootstrapWithUnguarded_eq_one`): removes the budget gate while keeping
   identical key generation, uniform-mask encryption, and exact decryption, and exhibits a
   `1`-decryption-query adversary achieving exact `indCPADAdvantage = 1` via BFV modulus-switching
   phase wrap-around (including genuine odd `p = 3`).

## Scope

* `indCPADRealGame_bfvPackedBootstrapWith_eq_indCPAGame` and
  `indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage` are exact game-law equivalences to
  passive `IND-CPA`, not standalone computational security bounds. Turning them into a
  computational bound requires:
  1. Restricting `Enc(m₀, m₁)` queries to matching effective budgets
     (`(bfvEffMsg (p ^ e) Q B.freshBd m₀).map Prod.fst =`
     `(bfvEffMsg (p ^ e) Q B.freshBd m₁).map Prod.fst`). Because `enc` exposes the effective budget
     tag (or `none`), `Enc(none, some (B.freshBd, 0))` distinguishes both games with `0` decryption
     queries (the equality still holds as `1 = 1`).
  2. An `IsOraclePPT` witness for `toPassiveAdversary` (since `INDCPADAdversary` is unbounded).
  3. Computational RLWE and circular/KDM assumptions for `bfvPackedBootstrapKeyGen` (`boot.rlk`,
     `boot.babyKeys`, `boot.giantKeys`, `boot.swapKey`, `boot.bk`, and `autk`) and fresh
     encryptions to bound `indCPAAdvantage`.
* Every bootstrapping-only hypothesis in `PackedBootstrapParams` (`hm`, `hpo`, `hζ₀`, `hn`,
  `hlift`, `hdeg`, `hdvd`), `PackedBootstrapLawBounds` (`baby_le`, `giant_le`, `swap_le`, `bk_le`),
  and `ValidPackedBootstrapState` is guarded on all three reachability conditions: `p ^ e ≠ 1 →`,
  `bfvBootstrapMarginOk (2 ^ m) Q p e r B.leveled.secretBd B.freshBd = true →`, and
  `bfvBudgetOk (p ^ e) Q B.bootOutBd = true →`. Since `B.freshBd ≤ B.bootOutBd`, the output budget
  guard already implies `bfvBudgetOk (p ^ e) Q B.freshBd = true`. Inactive BSGS slot-`0` rotation
  keys (`j.val = 0`, `i.val = 0`) are filled deterministically with `⟨fun _ => ⟨0, 0⟩⟩` by
  `bfvPackedBootstrapKeyLaw` and carry no error-bound or `IsKSK` premise.
* `bfvPackedBootstrapWith_indCPADSmudgingContract` guards `herr` on
  `bfvBudgetOk (p ^ e) Q B.freshBd = true →`; the equivalence theorems guard the full
  `PackedBootstrapLawBounds` bundle on `p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q B.freshBd = true →`.
* `[NeZero (p ^ e)]` is required because `p ^ e = 0` makes `bfvBudgetOk 0 Q B` trivially true while
  `BFV.decrypt 0` cannot recover `m`; `[NeZero Q]` is required by `kskLaw` and uniform mask
  sampling.
* `bfvPackedBootstrapWithScheme` and `bfvPackedBootstrapWithUnguardedScheme` are symmetric-key
  (`PK` holds `boot` and `autk`), inherit the fully splitting odd-`p` power-of-two cyclotomic
  packed SIMD BFV pipeline from
  `CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean` (excluding `p = 2`,
  degree-`> 1` slots, non-power-of-two cyclotomics, RNS/NTT execution, and hoisting), and have
  `noncomputable` `evalCt` because `bfvPackedBootstrapWith` is `noncomputable`.
  `bfvPackedBootstrapWithUnguardedScheme` returns `0` / `⟨0, 0⟩` on invalid-arity or
  guard-failing `.packedBootstrap` calls. No asymptotic runtime claim is proved.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.PackedBootstrapEvalKeys`,
  `Cslib.Crypto.RLWE.BFV.PackedBootstrapEvalKeys.toLeveled`,
  `Cslib.Crypto.RLWE.BFV.PackedBootstrapOp`, `Cslib.Crypto.RLWE.BFV.PackedBootstrapParams`,
  `Cslib.Crypto.RLWE.BFV.PackedBootstrapParams.bootNoiseBd`,
  `Cslib.Crypto.RLWE.BFV.PackedBootstrapParams.bootOutBd`,
  `Cslib.Crypto.RLWE.BFV.PackedBootstrapParams.ofBeigelTarui`,
  `Cslib.Crypto.RLWE.BFV.PackedBootstrapParams.ofChenHan`,
  `Cslib.Crypto.RLWE.BFV.PackedBootstrapLawBounds`: keys (sharing `boot.rlk`), operations,
  guarded parameters (including Beigel–Tarui and Chen–Han constructors), noise-budget accessors,
  and support bounds.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapKeyGen`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithStepOk`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithEvalPlain`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithEvalCt`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithScheme`: key generation, gated evaluation,
  and generic `ApproxHEScheme` (reusing `bfvLeveledIdealDecComp` from
  `CslibFrontier/Crypto/Computational/RLWE/BFV/LeveledINDCPAD.lean`;
  instantiate `B` with `PackedBootstrapParams.ofBeigelTarui` or `ofChenHan`).
* `Cslib.Crypto.RLWE.BFV.ValidPackedBootstrapEvalKeys`,
  `Cslib.Crypto.RLWE.BFV.ValidPackedBootstrapState`: evaluation-key and `IND-CPA^D` state
  invariants.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithUnguardedScheme`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapAddWrapAttackAdv`: unguarded scheme and
  `1`-decryption-query wrap-around attack adversary.

## Main results

* `Cslib.Crypto.RLWE.BFV.validPackedBootstrapWithPair_eval`: preservation of `ValidPair` across
  all leveled and `.packedBootstrap` gates.
* `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWith_indCPADSmudgingContract`: zero-slack (`δ = 0`)
  `INDCPADSmudgingContract` for `bfvPackedBootstrapWithScheme`.
* `Cslib.Crypto.RLWE.BFV.indCPADRealGame_bfvPackedBootstrapWith_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.BFV.indCPADGuessGame_bfvPackedBootstrapWith_eq_indCPAGuessGame`: exact
  unbounded-depth zero-slack equivalence between real `IND-CPA^D` and passive `IND-CPA`.
* `Cslib.Crypto.RLWE.BFV.decQueryBounded_bfvPackedBootstrapAddWrapAttackAdv`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvPackedBootstrapWithUnguarded_eq_one`:
  `1`-decryption-query bound and exact `indCPADAdvantage = 1` attack on
  `bfvPackedBootstrapWithUnguardedScheme`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer
  Science, vol. 7417, pp. 868–886, Springer, 2012.
* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, LNCS 10820, pp. 315–337,
  Springer, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*][Gentry2009], Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169–178, ACM, 2009.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, Lecture Notes in
  Computer Science, vol. 7237, pp. 465–482, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, LNCS 8616, pp. 554–571, Springer, 2014.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], Advances in Cryptology – CRYPTO 2018, Part I, LNCS 10991, pp. 93–120,
  Springer, 2018.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], Advances in Cryptology – EUROCRYPT 2021, Lecture Notes in Computer
  Science, Springer, 2021.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Keys, Operations, Parameters, and Law Bounds -/

/-- Public evaluation keys for packed SIMD bootstrapped BFV: wraps `PackedBootstrapKeys` (reusing
`boot.rlk` for leveled multiplication) together with `mAut` Galois automorphism keys. -/
structure PackedBootstrapEvalKeys (m Q n₁ n₂ ksLen mAut : ℕ) where
  /-- Packed bootstrapping evaluation keys (`rlk`, `babyKeys`, `giantKeys`, `swapKey`, `bk`). -/
  boot : PackedBootstrapKeys m Q n₁ n₂ ksLen
  /-- Leveled Galois automorphism keys at modulus `Q`. -/
  autk : Fin mAut → KeySwitchKey (2 ^ m) Q ksLen

/-- View `PackedBootstrapEvalKeys` as `LeveledEvalKeys`, sharing `boot.rlk`. -/
@[expose] def PackedBootstrapEvalKeys.toLeveled {m Q n₁ n₂ ksLen mAut : ℕ}
    (pk : PackedBootstrapEvalKeys m Q n₁ n₂ ksLen mAut) :
    LeveledEvalKeys (2 ^ m) Q ksLen mAut :=
  ⟨pk.boot.rlk, pk.autk⟩

/-- Operation set for packed SIMD bootstrapped BFV: delegates leveled arithmetic and Galois
automorphisms to `CircuitOp d t mAut` and adds a unary in-place `.packedBootstrap` gate. -/
inductive PackedBootstrapOp (d t mAut : ℕ) : Type
  /-- Any leveled arithmetic or Galois automorphism gate. -/
  | leveled (op : CircuitOp d t mAut)
  /-- Unary in-place packed SIMD self-bootstrapping refreshing the tracked noise budget. -/
  | packedBootstrap

/-- Parameters for budget-gated Halevi–Shoup packed SIMD self-bootstrapped BFV over plaintext
modulus `p ^ e` and power-of-two cyclotomic ring `Negacyclic R (2 ^ m)`. Every bootstrapping-only
condition is guarded on `p ^ e ≠ 1`, `bfvBootstrapMarginOk`, and `bfvBudgetOk` of the output
noise budget. -/
structure PackedBootstrapParams (m Q p e : ℕ) where
  /-- Base gadget and error-bound parameters at modulus `Q`. -/
  leveled : LeveledParams Q
  /-- Fresh-encryption `ℓ_∞` noise budget floor. -/
  freshBd : ℕ
  /-- Number of Hensel digit-extraction steps. -/
  r : ℕ
  /-- Baby-step BSGS dimension. -/
  n₁ : ℕ
  /-- Giant-step BSGS dimension. -/
  n₂ : ℕ
  /-- Coefficientwise `ℓ_∞` error bound on the packed bootstrapping ciphertext `bk`. -/
  bkBd : ℕ
  /-- Lifting-polynomial family for Hensel digit extraction. -/
  liftPoly : ℕ → Polynomial ℤ
  /-- Degree-bound family matching `liftPoly`. -/
  degBd : ℕ → ℕ
  /-- Candidate primitive `(2 * 2 ^ m)`-th root of unity modulo `p`. -/
  ζ₀ : ZMod p
  /-- Ring-dimension lower bound `1 ≤ m` (when `.packedBootstrap` is reachable). -/
  hm : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
    bfvBudgetOk (p ^ e) Q (max freshBd
      (bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ bkBd leveled)) = true → 1 ≤ m
  /-- Oddness of `p` (when `.packedBootstrap` is reachable). -/
  hpo : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
    bfvBudgetOk (p ^ e) Q (max freshBd
      (bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ bkBd leveled)) = true → Odd p
  /-- Root condition `ζ₀ ^ (2 ^ m) = -1` (when `.packedBootstrap` is reachable). -/
  hζ₀ : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
    bfvBudgetOk (p ^ e) Q (max freshBd
      (bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ bkBd leveled)) = true →
    ζ₀ ^ (2 ^ m) = -1
  /-- BSGS factorization `n₂ * n₁ = 2 ^ m / 2` (when `.packedBootstrap` is reachable). -/
  hn : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
    bfvBudgetOk (p ^ e) Q (max freshBd
      (bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ bkBd leveled)) = true →
    n₂ * n₁ = 2 ^ m / 2
  /-- Congruence property of `liftPoly` (when `.packedBootstrap` is reachable). -/
  hlift : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
    bfvBudgetOk (p ^ e) Q (max freshBd
      (bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ bkBd leveled)) = true →
    ∀ ℓ, e < ℓ → ∀ x : ℤ, (liftPoly ℓ).eval x ≡ x % p [ZMOD (p : ℤ) ^ ℓ]
  /-- Degree bound on `liftPoly` (when `.packedBootstrap` is reachable). -/
  hdeg : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
    bfvBudgetOk (p ^ e) Q (max freshBd
      (bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ bkBd leveled)) = true →
    ∀ ℓ, e < ℓ → (liftPoly ℓ).natDegree ≤ degBd ℓ
  /-- Divisibility `p ^ (e + r) ∣ Q` (when `.packedBootstrap` is reachable). -/
  hdvd : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
    bfvBudgetOk (p ^ e) Q (max freshBd
      (bfvPackedBootstrapNoiseWith degBd m Q p e r n₁ n₂ bkBd leveled)) = true →
    p ^ (e + r) ∣ Q

/-- Worst-case `ℓ_∞` noise bound `bfvPackedBootstrapNoiseWith` produced by `.packedBootstrap`. -/
@[expose] def PackedBootstrapParams.bootNoiseBd {m Q p e : ℕ}
    (B : PackedBootstrapParams m Q p e) : ℕ :=
  bfvPackedBootstrapNoiseWith B.degBd m Q p e B.r B.n₁ B.n₂ B.bkBd B.leveled

/-- Reset noise budget after packed bootstrapping: `max B.freshBd B.bootNoiseBd`. -/
@[expose] def PackedBootstrapParams.bootOutBd {m Q p e : ℕ}
    (B : PackedBootstrapParams m Q p e) : ℕ :=
  max B.freshBd B.bootNoiseBd

/-- Construct Beigel–Tarui `PackedBootstrapParams` using `digitLiftPoly p`. -/
@[expose] noncomputable def PackedBootstrapParams.ofBeigelTarui {m Q p e : ℕ}
    (leveled : LeveledParams Q) (freshBd r n₁ n₂ bkBd : ℕ) (ζ₀ : ZMod p)
    (hm : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapNoise m Q p e r n₁ n₂ bkBd leveled)) = true → 1 ≤ m)
    (hp : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapNoise m Q p e r n₁ n₂ bkBd leveled)) = true → p.Prime)
    (hpo : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapNoise m Q p e r n₁ n₂ bkBd leveled)) = true → Odd p)
    (hζ₀ : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapNoise m Q p e r n₁ n₂ bkBd leveled)) = true → ζ₀ ^ (2 ^ m) = -1)
    (hn : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapNoise m Q p e r n₁ n₂ bkBd leveled)) = true → n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapNoise m Q p e r n₁ n₂ bkBd leveled)) = true → p ^ (e + r) ∣ Q) :
    PackedBootstrapParams m Q p e where
  leveled := leveled
  freshBd := freshBd
  r := r
  n₁ := n₁
  n₂ := n₂
  bkBd := bkBd
  liftPoly := digitLiftPoly p
  degBd := fun ℓ => max 1 ((2 * ℓ - 1) * (p - 1))
  ζ₀ := ζ₀
  hm := hm
  hpo := hpo
  hζ₀ := hζ₀
  hn := hn
  hlift := fun h1 h2 h3 ℓ _ x => eval_digitLiftPoly_modEq (hp h1 h2 h3) ℓ x
  hdeg := fun _ _ _ ℓ _ => (natDegree_digitLiftPoly_le p ℓ).trans (le_max_right _ _)
  hdvd := hdvd

/-- Construct Chen–Han `PackedBootstrapParams` using `chenHanLiftPoly p`. -/
@[expose] noncomputable def PackedBootstrapParams.ofChenHan {m Q p e : ℕ}
    (leveled : LeveledParams Q) (freshBd r n₁ n₂ bkBd : ℕ) (ζ₀ : ZMod p)
    (hm : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ bkBd leveled)) = true → 1 ≤ m)
    (hp : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ bkBd leveled)) = true → p.Prime)
    (hpo : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ bkBd leveled)) = true → Odd p)
    (hζ₀ : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ bkBd leveled)) = true →
      ζ₀ ^ (2 ^ m) = -1)
    (hn : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ bkBd leveled)) = true →
      n₂ * n₁ = 2 ^ m / 2)
    (hdvd : p ^ e ≠ 1 → bfvBootstrapMarginOk (2 ^ m) Q p e r leveled.secretBd freshBd = true →
      bfvBudgetOk (p ^ e) Q (max freshBd
        (bfvPackedBootstrapChenHanNoise m Q p e r n₁ n₂ bkBd leveled)) = true → p ^ (e + r) ∣ Q) :
    PackedBootstrapParams m Q p e where
  leveled := leveled
  freshBd := freshBd
  r := r
  n₁ := n₁
  n₂ := n₂
  bkBd := bkBd
  liftPoly := Cslib.ForMathlib.Polynomial.chenHanLiftPoly p
  degBd := fun ℓ => (ℓ - 1) * (p - 1) + 1
  ζ₀ := ζ₀
  hm := hm
  hpo := hpo
  hζ₀ := hζ₀
  hn := hn
  hlift := fun h1 h2 h3 _ _ x =>
    Cslib.ForMathlib.Polynomial.eval_chenHanLiftPoly_modEq (hp h1 h2 h3) x
  hdeg := fun _ _ _ ℓ _ => Cslib.ForMathlib.Polynomial.natDegree_chenHanLiftPoly_le p ℓ
  hdvd := hdvd

/-- Bundled `ℓ_∞` support bounds on all secret and error laws for packed SIMD bootstrapped BFV,
reusing `LeveledLawBounds`, guarding packed-bootstrapping bounds on `.packedBootstrap`
reachability, and guarding BSGS rotation-key bounds on active indices `j.val ≠ 0` and
`i.val ≠ 0`. -/
structure PackedBootstrapLawBounds {m Q p e mAut : ℕ} (B : PackedBootstrapParams m Q p e)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) : Prop where
  /-- Leveled secret, fresh-encryption, relinearization-key, and automorphism-key bounds. -/
  leveled : LeveledLawBounds B.leveled B.freshBd secretLaw errLaw rlkErrLaw autErrLaw
  /-- Support bound on active baby-step rotation-key errors (`j.val ≠ 0`). -/
  baby_le : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
    bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
    ∀ j : Fin B.n₁, j.val ≠ 0 →
      ∀ err ∈ (babyErrLaws j).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ)
  /-- Support bound on active giant-step rotation-key errors (`i.val ≠ 0`). -/
  giant_le : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
    bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
    ∀ i : Fin B.n₂, i.val ≠ 0 →
      ∀ err ∈ (giantErrLaws i).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ)
  /-- Support bound on conjugation-key errors. -/
  swap_le : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
    bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
    ∀ err ∈ swapErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ)
  /-- Support bound on packed bootstrapping-ciphertext errors. -/
  bk_le : p ^ e ≠ 1 →
    bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
    bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
    ∀ err ∈ bkErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.bkBd : ℤ)

/-! ### 2. Key Generation, Schemes, and Ideal Simulator -/

/-- Key generation for packed SIMD bootstrapped BFV: samples `s ← secretLaw`, packed bootstrapping
keys via `bfvPackedBootstrapKeyLaw` (reusing `boot.rlk` for leveled multiplication), and `mAut`
Galois automorphism keys independently via `kskLaw` and `Probability.PMF.pi`. -/
@[expose] noncomputable def bfvPackedBootstrapKeyGen {m Q p e mAut : ℕ} [NeZero Q]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    PMF (KeyPair (PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
      (Negacyclic ℤ (2 ^ m))) :=
  secretLaw.bind fun s =>
    (bfvPackedBootstrapKeyLaw Q p e B.r B.n₁ B.n₂ B.leveled s s rlkErrLaw
      babyErrLaws giantErrLaws swapErrLaw bkErrLaw).bind fun boot =>
      (Probability.PMF.pi fun j : Fin mAut =>
        kskLaw B.leveled.ksLen B.leveled.b ((autErrLaw j).map (castPoly (q := Q)))
          (castPoly s) (galoisAutomorph (auts j).val (auts j).property.1 (castPoly s))).map
        fun autk => ⟨⟨boot, autk⟩, s⟩

/-- Computable gate predicate for `.packedBootstrap`: checks `p ^ e ≠ 1`,
`bfvBootstrapMarginOk`, and `bfvBudgetOk` of `B.bootOutBd`. -/
@[expose] def bfvPackedBootstrapWithStepOk {m Q p e : ℕ} (B : PackedBootstrapParams m Q p e)
    (bd : ℕ) : Bool :=
  decide (p ^ e ≠ 1) &&
    bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd bd &&
    bfvBudgetOk (p ^ e) Q B.bootOutBd

/-- Budget-gated plaintext semantics for `bfvPackedBootstrapWithScheme`: delegates `.leveled`
gates to `bfvLeveledEvalPlain` and checks `bfvPackedBootstrapWithStepOk` on `.packedBootstrap`. -/
@[expose] def bfvPackedBootstrapWithEvalPlain {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (op : PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
    (xs : List (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)) :=
  match op with
  | .leveled lop => bfvLeveledEvalPlain B.leveled auts B.freshBd lop xs
  | .packedBootstrap =>
    List.casesOn xs none fun x xs' => List.casesOn xs'
      ((bfvEffMsg (p ^ e) Q B.freshBd x).bind fun p =>
        if bfvPackedBootstrapWithStepOk B p.1 then some (B.bootOutBd, p.2) else none)
      fun _ _ => none

/-- Budget-gated ciphertext evaluation for `bfvPackedBootstrapWithScheme`: delegates `.leveled`
gates directly to `bfvLeveledEvalCt` (via `pk.toLeveled`) and runs `bfvPackedBootstrapWith` on
`.packedBootstrap` whenever `p ^ e ≠ 1`, `bfvBootstrapMarginOk` at `max bd B.freshBd`, and
`bfvBudgetOk (p ^ e) Q B.bootOutBd` hold. -/
@[expose] noncomputable def bfvPackedBootstrapWithEvalCt {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (pk : PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
    (op : PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
    (cs : List (Option (ℕ × Ciphertext (2 ^ m) Q))) :
    Option (ℕ × Ciphertext (2 ^ m) Q) :=
  match op with
  | .leveled lop => bfvLeveledEvalCt B.leveled auts B.freshBd pk.toLeveled lop cs
  | .packedBootstrap =>
    List.casesOn cs none fun c cs' => List.casesOn cs'
      (c.bind fun ⟨bd, ct⟩ =>
        if h : p ^ e ≠ 1 ∧
            bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd (max bd B.freshBd) = true ∧
            bfvBudgetOk (p ^ e) Q B.bootOutBd = true then
          let hm0 := bfvBootstrapMarginOk_of_le (le_max_right bd B.freshBd) h.2.1
          some (B.bootOutBd, bfvPackedBootstrapWith B.liftPoly (B.hm h.1 hm0 h.2.2)
            (B.hpo h.1 hm0 h.2.2) B.ζ₀ (B.hζ₀ h.1 hm0 h.2.2) e B.r B.n₁ B.n₂ B.leveled
            pk.boot.rlk pk.boot.babyKeys pk.boot.giantKeys pk.boot.swapKey pk.boot.bk ct)
        else none)
      fun _ _ => none

/-- Generic budget-gated packed SIMD self-bootstrapped BFV `ApproxHEScheme`, reusing
`bfvLeveledScheme`'s symmetric-key uniform-mask encryption and deterministic exact decryption. -/
@[expose] noncomputable def bfvPackedBootstrapWithScheme {m Q p e mAut : ℕ} [NeZero Q]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (ℕ × Ciphertext (2 ^ m) Q))
      (PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
      (Negacyclic ℤ (2 ^ m)) (PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
      (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m))) where
  keyGen := bfvPackedBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw
    babyErrLaws giantErrLaws swapErrLaw bkErrLaw
  enc pk := (bfvLeveledScheme (t := p ^ e) B.leveled auts B.freshBd secretLaw errLaw rlkErrLaw
    autErrLaw).enc pk.toLeveled
  evalPlain := bfvPackedBootstrapWithEvalPlain B auts
  evalCt := bfvPackedBootstrapWithEvalCt B auts
  dec := (bfvLeveledScheme (t := p ^ e) B.leveled auts B.freshBd secretLaw errLaw rlkErrLaw
    autErrLaw).dec

/-! ### 3. Invariants and Evaluation Correctness -/

/-- Well-formedness of packed SIMD bootstrapping evaluation keys: `ValidEvalKeys` for
`(pk.toLeveled, s)` together with `IsKSK` witnesses on active baby-step (`j.val ≠ 0`) and
giant-step (`i.val ≠ 0`) rotation keys and `swapKey`, and a `B.bkBd`-bounded `PhaseRel` witness on
the single packed bootstrapping ciphertext `pk.boot.bk`. -/
@[expose] def ValidPackedBootstrapEvalKeys {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (pk : PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
    (s : Negacyclic ℤ (2 ^ m)) : Prop :=
  ValidEvalKeys B.leveled auts pk.toLeveled s ∧
    (∀ j : Fin B.n₁, j.val ≠ 0 → ∃ e_j : Fin B.leveled.ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK B.leveled.b (castPoly s)
        (galoisAutomorph (5 ^ j.val) (Odd.pow odd_five) (castPoly s))
        (pk.boot.babyKeys j) e_j ∧
      ∀ l idx, |(e_j l).coeffs idx| ≤ (B.leveled.kskBd : ℤ)) ∧
    (∀ i : Fin B.n₂, i.val ≠ 0 → ∃ e_i : Fin B.leveled.ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK B.leveled.b (castPoly s)
        (galoisAutomorph (5 ^ (i.val * B.n₁)) (Odd.pow odd_five) (castPoly s))
        (pk.boot.giantKeys i) e_i ∧
      ∀ l idx, |(e_i l).coeffs idx| ≤ (B.leveled.kskBd : ℤ)) ∧
    (∃ e_sw : Fin B.leveled.ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK B.leveled.b (castPoly s)
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly s))
        pk.boot.swapKey e_sw ∧
      ∀ l idx, |(e_sw l).coeffs idx| ≤ (B.leveled.kskBd : ℤ)) ∧
    (∃ e_bk : Negacyclic ℤ (2 ^ m),
      PhaseRel (p ^ (e + B.r)) (castPoly s) pk.boot.bk
        (plainLift (castPoly (q := p ^ (e + B.r)) s)) e_bk ∧
      ∀ idx, |e_bk.coeffs idx| ≤ (B.bkBd : ℤ))

/-- `IND-CPA^D` state invariant for `bfvPackedBootstrapWithScheme`: `ValidEvalKeys` holds
unconditionally, `ValidPackedBootstrapEvalKeys` holds whenever `.packedBootstrap` is reachable,
and `ValidPair` holds for every entry's challenge-world plaintext and ciphertext. -/
@[expose] def ValidPackedBootstrapState {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (pk : PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
    (s : Negacyclic ℤ (2 ^ m)) (b : Bool)
    (st : INDCPADState (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (ℕ × Ciphertext (2 ^ m) Q))) : Prop :=
  ValidEvalKeys B.leveled auts pk.toLeveled s ∧
    (p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ValidPackedBootstrapEvalKeys B auts pk s) ∧
    ∀ ent ∈ st.entries, ValidPair B.freshBd s (if b then ent.msg1 else ent.msg0) ent.ct

private theorem ksk_exists_of_mem_support {d Q ℓ b kskBd : ℕ} [NeZero Q]
    {errLaw : PMF (Negacyclic ℤ d)} {s target : Negacyclic (ZMod Q) d}
    {ksk : KeySwitchKey d Q ℓ}
    (hbd : ∀ err ∈ errLaw.support, ∀ idx, |err.coeffs idx| ≤ (kskBd : ℤ))
    (hmem : ksk ∈ (kskLaw ℓ b (errLaw.map (castPoly (q := Q))) s target).support) :
    ∃ e_k : Fin ℓ → Negacyclic ℤ d,
      IsKSK b s target ksk e_k ∧ ∀ l idx, |(e_k l).coeffs idx| ≤ (kskBd : ℤ) := by
  obtain ⟨e_k, his, he_supp⟩ := exists_isKSK_of_mem_support_kskLaw hmem
  exact ⟨e_k, his, fun l idx => hbd (e_k l) (he_supp l) idx⟩

private theorem validPackedBootstrapKeys_of_keyGen {m Q p e mAut : ℕ} [NeZero Q]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    {secretLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m))}
    {autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m))}
    {babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m))}
    {giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m))}
    {swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))}
    (hs : ∀ s ∈ secretLaw.support, ∀ idx, |s.coeffs idx| ≤ (B.leveled.secretBd : ℤ))
    (hrlk : ∀ err ∈ rlkErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (haut : ∀ j, ∀ err ∈ (autErrLaw j).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hbaby : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ j : Fin B.n₁, j.val ≠ 0 →
        ∀ err ∈ (babyErrLaws j).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hgiant : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ i : Fin B.n₂, i.val ≠ 0 →
        ∀ err ∈ (giantErrLaws i).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hswap : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ err ∈ swapErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hbk : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ err ∈ bkErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.bkBd : ℤ))
    {kp : KeyPair (PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
      (Negacyclic ℤ (2 ^ m))}
    (hkp : kp ∈ (bfvPackedBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw
      babyErrLaws giantErrLaws swapErrLaw bkErrLaw).support) :
    ValidEvalKeys B.leveled auts kp.pk.toLeveled kp.sk ∧
      (p ^ e ≠ 1 →
        bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
        bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
        ValidPackedBootstrapEvalKeys B auts kp.pk kp.sk) := by
  unfold bfvPackedBootstrapKeyGen at hkp
  supp_cases hkp with ⟨s, hs_m, boot, hboot_m, autk, haut_m, rfl⟩
  unfold bfvPackedBootstrapKeyLaw at hboot_m
  simp only [Bind.bind, Pure.pure] at hboot_m
  supp_cases hboot_m with
    ⟨rlk, hrlk_m, babyAct, hbaby_m, giantAct, hgiant_m, sw, hsw_m, bk, hbk_m, rfl⟩
  obtain ⟨e_rlk, his_rlk, he_rlk⟩ := ksk_exists_of_mem_support hrlk hrlk_m
  have haut_ex : ∀ j : Fin mAut, ∃ e_j : Fin B.leveled.ksLen → Negacyclic ℤ (2 ^ m),
      IsKSK B.leveled.b (castPoly s)
        (galoisAutomorph (auts j).val (auts j).property.1 (castPoly s)) (autk j) e_j ∧
      ∀ l idx, |(e_j l).coeffs idx| ≤ (B.leveled.kskBd : ℤ) := fun j =>
    ksk_exists_of_mem_support (haut j) ((Probability.PMF.mem_support_pi_iff _ autk).mp haut_m j)
  choose e_aut his_aut he_aut using haut_ex
  have hlev : ValidEvalKeys B.leveled auts ⟨rlk, autk⟩ s :=
    ⟨e_rlk, e_aut, ⟨hs s hs_m, his_rlk, he_rlk, his_aut, he_aut⟩⟩
  refine ⟨hlev, fun hne hm0 hok => ⟨hlev, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    have hj_m := (Probability.PMF.mem_support_pi_iff _ babyAct).mp hbaby_m ⟨j.val - 1, by omega⟩
    have hbd_j := hbaby hne hm0 hok ⟨j.val - 1 + 1, by omega⟩ (by
      dsimp only
      omega)
    simpa only [hj, ↓reduceDIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] using
      ksk_exists_of_mem_support hbd_j hj_m
  · intro i hi
    have hi_m := (Probability.PMF.mem_support_pi_iff _ giantAct).mp hgiant_m ⟨i.val - 1, by omega⟩
    have hbd_i := hgiant hne hm0 hok ⟨i.val - 1 + 1, by omega⟩ (by
      dsimp only
      omega)
    simpa only [hi, ↓reduceDIte, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using
      ksk_exists_of_mem_support hbd_i hi_m
  · exact ksk_exists_of_mem_support (hswap hne hm0 hok) hsw_m
  · simp only [ciphertextLaw_eq_encrypt, Bind.bind, Pure.pure, PMF.pure_bind] at hbk_m
    supp_cases hbk_m with ⟨a, err, herr, hbk_eq⟩
    exact ⟨err, hbk_eq ▸ phase_encrypt (p ^ (e + B.r)) _ a err _, hbk hne hm0 hok err herr⟩

private theorem packedStepOk_eq_iff {m Q p e bd : ℕ} (B : PackedBootstrapParams m Q p e) :
    bfvPackedBootstrapWithStepOk B bd = true ↔
      p ^ e ≠ 1 ∧
        bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd bd = true ∧
        bfvBudgetOk (p ^ e) Q B.bootOutBd = true := by
  simp only [bfvPackedBootstrapWithStepOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem validTag_eval_packedBootstrapOp {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (pk : PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
    (op : PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
    {xs : List (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))}
    {cs : List (Option (ℕ × Ciphertext (2 ^ m) Q))}
    (hpair : List.Forall₂ (ValidTag B.freshBd) xs cs) :
    ValidTag B.freshBd (bfvPackedBootstrapWithEvalPlain B auts op xs)
      (bfvPackedBootstrapWithEvalCt B auts pk op cs) := by
  cases op with
  | leveled lop => exact validTag_eval B.leveled auts B.freshBd pk.toLeveled lop hpair
  | packedBootstrap =>
    exact validTag_eval_unaryRefresh B.freshBd B.bootOutBd (bfvPackedBootstrapWithStepOk B) _
      (fun _ _ _ hc => ⟨le_max_left _ _, ((packedStepOk_eq_iff B).mp hc).2.2⟩)
      (fun _ _ hf _ hc => dite_eq_right fun h =>
        absurd ((packedStepOk_eq_iff B).mpr (by rwa [Nat.max_eq_left hf] at h)) (by simp [hc]))
      (fun _ _ hf _ hc => by
        obtain ⟨hne, hm, hok⟩ := (packedStepOk_eq_iff B).mp hc
        exact ⟨_, dite_eq_left ⟨hne, by rwa [Nat.max_eq_left hf], hok⟩⟩)
      hpair

/-- Every operation in `PackedBootstrapOp` preserves `ValidPair`: `.leveled` delegates directly to
`BFV.validPair_eval`, and `.packedBootstrap` invokes `bfvPackedBootstrapWith_phase_and_noise_le`
under `ValidPackedBootstrapEvalKeys`. -/
theorem validPackedBootstrapWithPair_eval {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    {pk : PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut}
    {s : Negacyclic ℤ (2 ^ m)}
    (hlev : ValidEvalKeys B.leveled auts pk.toLeveled s)
    (hboot : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ValidPackedBootstrapEvalKeys B auts pk s)
    (op : PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
    {xs : List (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))}
    {cs : List (Option (ℕ × Ciphertext (2 ^ m) Q))}
    (hpair : List.Forall₂ (ValidPair B.freshBd s) xs cs) :
    ValidPair B.freshBd s (bfvPackedBootstrapWithEvalPlain B auts op xs)
      (bfvPackedBootstrapWithEvalCt B auts pk op cs) := by
  cases op with
  | leveled lop => exact validPair_eval B.leveled auts B.freshBd hlev lop hpair
  | packedBootstrap =>
    rcases Nat.eq_zero_or_pos Q with rfl | hQ_pos
    · exact ⟨validTag_eval_packedBootstrapOp B auts pk .packedBootstrap
        (hpair.imp fun _ _ h => h.1), by simp [bfvEffMsg, bfvEffectiveBudget, bfvBudgetOk]⟩
    have : NeZero Q := ⟨hQ_pos.ne'⟩
    refine validPair_eval_unaryRefresh B.freshBd B.bootOutBd s
      (bfvPackedBootstrapWithStepOk B)
      (fun ⟨bd, ct⟩ =>
        if h : p ^ e ≠ 1 ∧
            bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd (max bd B.freshBd) = true ∧
            bfvBudgetOk (p ^ e) Q B.bootOutBd = true then
          let hm0 := bfvBootstrapMarginOk_of_le (le_max_right bd B.freshBd) h.2.1
          some (B.bootOutBd, bfvPackedBootstrapWith B.liftPoly (B.hm h.1 hm0 h.2.2)
            (B.hpo h.1 hm0 h.2.2) B.ζ₀ (B.hζ₀ h.1 hm0 h.2.2) e B.r B.n₁ B.n₂ B.leveled
            pk.boot.rlk pk.boot.babyKeys pk.boot.giantKeys pk.boot.swapKey pk.boot.bk ct)
        else none)
      (fun _ _ _ hc => ⟨le_max_left _ _, ((packedStepOk_eq_iff B).mp hc).2.2⟩)
      (fun bc _ hf _ hc => by
        refine dite_eq_right fun h => ?_
        rw [Nat.max_eq_left hf] at h
        exact absurd ((packedStepOk_eq_iff B).mpr h) (by simp [hc]))
      ?_ hpair
    intro bd msg ct hf _ hc ⟨v_in, hph_in, hv_in⟩
    obtain ⟨hne, hm, hok⟩ := (packedStepOk_eq_iff B).mp hc
    have hcond : p ^ e ≠ 1 ∧
        bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd (max bd B.freshBd) = true ∧
        bfvBudgetOk (p ^ e) Q B.bootOutBd = true :=
      ⟨hne, by rwa [Nat.max_eq_left hf], hok⟩
    have hm0 : bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true :=
      bfvBootstrapMarginOk_of_le hf hm
    have hp_ne : p ≠ 0 := fun hp0 => by
      have hodd := B.hpo hne hm0 hok
      simp [hp0] at hodd
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp_ne⟩
    obtain ⟨⟨e_rlk, _, hkeys⟩, hbaby_ex, hgiant_ex, ⟨e_sw, hsw, he_sw⟩,
      ⟨e_bk, hbk, he_bk⟩⟩ := hboot hne hm0 hok
    obtain ⟨e_baby, hbaby_is, hbaby_bd⟩ := choose_active_ksk_err hbaby_ex
    obtain ⟨e_giant, hgiant_is, hgiant_bd⟩ := choose_active_ksk_err hgiant_ex
    obtain ⟨v_out, hph_out, hv_out⟩ := bfvPackedBootstrapWith_phase_and_noise_le
      (B.hm hne hm0 hok) (B.hpo hne hm0 hok) B.ζ₀ (B.hζ₀ hne hm0 hok) hQ_pos
      (B.hn hne hm0 hok) (B.hlift hne hm0 hok) (B.hdeg hne hm0 hok) (B.hdvd hne hm0 hok)
      B.leveled s s (fun _ => hkeys.secret_le) pk.boot.rlk e_rlk (fun _ => hkeys.rlk_isKSK)
      (fun _ => hkeys.rlk_err_le) pk.boot.babyKeys e_baby hbaby_is hbaby_bd
      pk.boot.giantKeys e_giant (fun i hi => hgiant_is i fun hz => hi (by simp [hz])) hgiant_bd
      pk.boot.swapKey e_sw hsw he_sw pk.boot.bk e_bk hbk he_bk
      ct msg v_in hph_in hv_in (hmargin_of_bfvBootstrapMarginOk hkeys.secret_le hm)
    exact ⟨_, v_out, dite_eq_left hcond, hph_out,
      fun idx => (hv_out idx).trans (by exact_mod_cast le_max_right B.freshBd _)⟩

/-! ### 4. Zero-Slack IND-CPA^D = IND-CPA Equivalence -/

/-- Zero-slack (`δ = 0`) `INDCPADSmudgingContract` for `bfvPackedBootstrapWithScheme`: `herr` is
guarded on `bfvBudgetOk (p ^ e) Q B.freshBd = true`, and all packed-bootstrapping error-law bounds
are guarded on `p ^ e ≠ 1`, `bfvBootstrapMarginOk`, and `bfvBudgetOk (p ^ e) Q B.bootOutBd`. -/
theorem bfvPackedBootstrapWith_indCPADSmudgingContract {m Q p e mAut : ℕ}
    [NeZero Q] [NeZero (p ^ e)]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hs : ∀ s ∈ secretLaw.support, ∀ idx, |s.coeffs idx| ≤ (B.leveled.secretBd : ℤ))
    (herr : bfvBudgetOk (p ^ e) Q B.freshBd = true →
      ∀ err ∈ errLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.freshBd : ℤ))
    (hrlk : ∀ err ∈ rlkErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (haut : ∀ j, ∀ err ∈ (autErrLaw j).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hbaby : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ j : Fin B.n₁, j.val ≠ 0 →
        ∀ err ∈ (babyErrLaws j).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hgiant : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ i : Fin B.n₂, i.val ≠ 0 →
        ∀ err ∈ (giantErrLaws i).support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hswap : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ err ∈ swapErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.leveled.kskBd : ℤ))
    (hbk : p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ∀ err ∈ bkErrLaw.support, ∀ idx, |err.coeffs idx| ≤ (B.bkBd : ℤ)) :
    INDCPADSmudgingContract
      (bfvPackedBootstrapWithScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw)
      (fun pk x => (bfvLeveledIdealDecComp B.freshBd pk.toLeveled x).eval)
      (ValidPackedBootstrapState B auts) 0 :=
  bfvExt_indCPADSmudgingContract (fun _ => NeZero.ne _) B.leveled auts B.freshBd
    PackedBootstrapEvalKeys.toLeveled _
    (fun pk sk => p ^ e ≠ 1 →
      bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true →
      bfvBudgetOk (p ^ e) Q B.bootOutBd = true →
      ValidPackedBootstrapEvalKeys B auts pk sk)
    (fun _ hkp => validPackedBootstrapKeys_of_keyGen B auts hs hrlk haut hbaby hgiant hswap hbk
      hkp)
    (fun pk sk _ _ _ hct => validPair_enc (secretLaw := secretLaw) (rlkErrLaw := rlkErrLaw)
      (autErrLaw := autErrLaw) B.leveled auts B.freshBd herr pk.toLeveled sk _ hct)
    (fun _ _ op _ _ hlev hboot hpair => validPackedBootstrapWithPair_eval B auts hlev hboot op
      hpair)
    (fun _ _ => rfl)

private theorem bfvPackedBootstrapWith_tagContract {m Q p e mAut : ℕ} [NeZero Q]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hdeg : p ^ e = 1 ∨ bfvBudgetOk (p ^ e) Q B.freshBd = false) :
    INDCPADSmudgingContract
      (bfvPackedBootstrapWithScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw)
      (fun pk x => (bfvLeveledIdealDecComp B.freshBd pk.toLeveled x).eval)
      (fun _ _ b st => ∀ ent ∈ st.entries,
        ValidTag B.freshBd (if b then ent.msg1 else ent.msg0) ent.ct) 0 where
  init _ _ _ _ h := by simp at h
  enc _ kp _ _ _ _ _ hst hct ent hent :=
    (List.mem_append.mp hent).elim (hst ent) fun h => (List.mem_singleton.mp h) ▸
      validTag_enc (secretLaw := secretLaw) (rlkErrLaw := rlkErrLaw) (autErrLaw := autErrLaw)
        B.leveled auts B.freshBd kp.pk.toLeveled kp.sk _ hct
  eval b kp _ _ op _ _ hst hmap ent hent :=
    (List.mem_append.mp hent).elim (hst ent) fun h => by
      rw [List.mem_singleton.mp h]
      cases b <;> simpa only [bfvPackedBootstrapWithScheme, ↓reduceIte, Bool.false_eq_true,
        List.map_map, Function.comp_def] using validTag_eval_packedBootstrapOp B auts kp.pk op
          (forall₂_entries hmap hst)
  dec _ kp _ _ _ ent hst hget heq := by
    have hp := hst ent (List.mem_of_getElem? hget)
    rw [heq, ite_self] at hp
    rcases heff : bfvEffMsg (p ^ e) Q B.freshBd ent.msg1 with _ | ⟨_, msg⟩
    · cases hct : ent.ct with
      | none => simp [bfvPackedBootstrapWithScheme, bfvLeveledScheme, bfvLeveledIdealDecComp,
          heff, heq, CloseTo.refl]
      | some _ => simp [ValidTag, heff, hct] at hp
    · rcases hct : ent.ct with _ | ⟨_, c⟩
      · simp [ValidTag, heff, hct] at hp
      · simp only [ValidTag, heff, hct] at hp
        have hsub : decrypt (p ^ e) (castPoly kp.sk) c = msg := hdeg.elim
          (fun ht1 => have : Subsingleton (ZMod (p ^ e)) := ht1 ▸ inferInstance
            Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))
          (fun hbad => absurd (bfvBudgetOk_of_le hp.2.1 hp.2.2) (by simp [hbad]))
        simp [bfvPackedBootstrapWithScheme, bfvLeveledScheme, bfvLeveledIdealDecComp,
          heff, heq, hsub, CloseTo.refl]

/-- Exact unbounded-depth zero-slack `IND-CPA^D = IND-CPA` game equivalence for
`bfvPackedBootstrapWithScheme`: for every (even unbounded) adversary `A` and challenge bit `b`, the
real `IND-CPA^D` game coincides identically with the passive `IND-CPA` game of
`toPassiveAdversary`. -/
theorem indCPADRealGame_bfvPackedBootstrapWith_eq_indCPAGame {m Q p e mAut : ℕ}
    [NeZero Q] [NeZero (p ^ e)]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hb : p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q B.freshBd = true →
      PackedBootstrapLawBounds B secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw)
    (b : Bool)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (ℕ × Ciphertext (2 ^ m) Q))
      (PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
      (PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
      (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    let S := bfvPackedBootstrapWithScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain
        (fun pk => bfvLeveledIdealDecComp B.freshBd pk.toLeveled) A) := by
  intro S
  refine (?_ : indCPADRealGame S b A =
      indCPADSimGame S (fun pk x => (bfvLeveledIdealDecComp B.freshBd pk.toLeveled x).eval)
        b A).trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S
      (fun pk => bfvLeveledIdealDecComp B.freshBd pk.toLeveled) b A)
  by_cases ht1 : p ^ e = 1
  · exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
      (bfvPackedBootstrapWith_tagContract B auts secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw (.inl ht1)) A
  · cases hok : bfvBudgetOk (p ^ e) Q B.freshBd with
    | false =>
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvPackedBootstrapWith_tagContract B auts secretLaw errLaw rlkErrLaw autErrLaw
          babyErrLaws giantErrLaws swapErrLaw bkErrLaw (.inr hok)) A
    | true =>
      have hbd := hb ht1 hok
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvPackedBootstrapWith_indCPADSmudgingContract B auts secretLaw errLaw rlkErrLaw autErrLaw
          babyErrLaws giantErrLaws swapErrLaw bkErrLaw hbd.leveled.secret_le
          (fun _ => hbd.leveled.err_le) hbd.leveled.rlk_le hbd.leveled.aut_le
          hbd.baby_le hbd.giant_le hbd.swap_le hbd.bk_le) A

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvPackedBootstrapWithScheme`. -/
theorem indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage {m Q p e mAut : ℕ}
    [NeZero Q] [NeZero (p ^ e)]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hb : p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q B.freshBd = true →
      PackedBootstrapLawBounds B secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (ℕ × Ciphertext (2 ^ m) Q))
      (PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
      (PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
      (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    let S := bfvPackedBootstrapWithScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain
        (fun pk => bfvLeveledIdealDecComp B.freshBd pk.toLeveled) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bfvPackedBootstrapWith_eq_indCPAGame B auts secretLaw errLaw rlkErrLaw
      autErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw hb _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvPackedBootstrapWithScheme`. -/
theorem indCPADGuessGame_bfvPackedBootstrapWith_eq_indCPAGuessGame {m Q p e mAut : ℕ}
    [NeZero Q] [NeZero (p ^ e)]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hb : p ^ e ≠ 1 → bfvBudgetOk (p ^ e) Q B.freshBd = true →
      PackedBootstrapLawBounds B secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod (p ^ e)) (2 ^ m)))
      (Option (ℕ × Ciphertext (2 ^ m) Q))
      (PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
      (PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
      (Option (Negacyclic (ZMod (p ^ e)) (2 ^ m)))) :
    let S := bfvPackedBootstrapWithScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S (toPassiveAdversary S.evalPlain
        (fun pk => bfvLeveledIdealDecComp B.freshBd pk.toLeveled) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bfvPackedBootstrapWith_eq_indCPAGame B auts secretLaw errLaw rlkErrLaw
    autErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw hb]

/-! ### 5. Necessity at Odd `p`: Exact `Adv = 1` Unguarded Wrap-Around Attack -/

/-- Unguarded packed SIMD bootstrapped BFV `ApproxHEScheme`: identical key generation,
uniform-mask encryption, and exact decryption to `bfvPackedBootstrapWithScheme`, without noise
budget gating (returning `0` / `⟨0, 0⟩` on invalid-arity or guard-failing `.packedBootstrap`
calls). -/
@[expose] noncomputable def bfvPackedBootstrapWithUnguardedScheme {m Q p e mAut : ℕ} [NeZero Q]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Negacyclic (ZMod (p ^ e)) (2 ^ m)) (Ciphertext (2 ^ m) Q)
      (PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
      (Negacyclic ℤ (2 ^ m)) (PackedBootstrapOp (2 ^ m) (p ^ e) mAut)
      (Negacyclic (ZMod (p ^ e)) (2 ^ m)) where
  keyGen := bfvPackedBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw
    babyErrLaws giantErrLaws swapErrLaw bkErrLaw
  enc pk := (bfvUnguardedScheme (t := p ^ e) B.leveled auts secretLaw errLaw rlkErrLaw
    autErrLaw).enc pk.toLeveled
  evalPlain op xs :=
    match op with
    | .leveled lop => (bfvUnguardedScheme (t := p ^ e) B.leveled auts secretLaw errLaw rlkErrLaw
        autErrLaw).evalPlain lop xs
    | .packedBootstrap =>
      match xs with
      | [x] => x
      | _ => 0
  evalCt pk op cs :=
    match op with
    | .leveled lop => (bfvUnguardedScheme (t := p ^ e) B.leveled auts secretLaw errLaw rlkErrLaw
        autErrLaw).evalCt pk.toLeveled lop cs
    | .packedBootstrap =>
      match cs with
      | [ct] =>
        if h : p ^ e ≠ 1 ∧
            bfvBootstrapMarginOk (2 ^ m) Q p e B.r B.leveled.secretBd B.freshBd = true ∧
            bfvBudgetOk (p ^ e) Q B.bootOutBd = true then
          bfvPackedBootstrapWith B.liftPoly (B.hm h.1 h.2.1 h.2.2) (B.hpo h.1 h.2.1 h.2.2) B.ζ₀
            (B.hζ₀ h.1 h.2.1 h.2.2) e B.r B.n₁ B.n₂ B.leveled
            pk.boot.rlk pk.boot.babyKeys pk.boot.giantKeys pk.boot.swapKey pk.boot.bk ct
        else ⟨0, 0⟩
      | _ => ⟨0, 0⟩
  dec := (bfvUnguardedScheme (t := p ^ e) B.leveled auts secretLaw errLaw rlkErrLaw autErrLaw).dec

private def evalAddChain {m Q p e mAut : ℕ} :
    ℕ → ProbOracleComp (indCPADSpec (Negacyclic (ZMod (p ^ e)) (2 ^ m)) (Ciphertext (2 ^ m) Q)
      (PackedBootstrapOp (2 ^ m) (p ^ e) mAut) (Negacyclic (ZMod (p ^ e)) (2 ^ m))) Unit
  | 0 => pure ()
  | k + 1 => do
    evalAddChain k
    let _ ← ProbOracleComp.query
      (INDCPADQuery.eval (.leveled (.arith .add)) [0, k])
    pure ()

/-- Concrete `1`-decryption-query `t`-fold addition wrap-around attack adversary for arbitrary
`t = p ^ e`: queries `Enc(0, 1)`, runs `evalAddChain (p ^ e - 1)` (so `msg0 = (p ^ e) • 0 = 0 =`
`(p ^ e) • 1 = msg1`), queries `Dec(p ^ e - 1)`, and outputs whether coefficient `0` of the
decrypted polynomial differs from `v₀`. -/
def bfvPackedBootstrapAddWrapAttackAdv {m Q p e mAut n₁ n₂ ksLen : ℕ}
    (v₀ : ZMod (p ^ e)) :
    INDCPADAdversary (Negacyclic (ZMod (p ^ e)) (2 ^ m)) (Ciphertext (2 ^ m) Q)
      (PackedBootstrapEvalKeys m Q n₁ n₂ ksLen mAut)
      (PackedBootstrapOp (2 ^ m) (p ^ e) mAut) (Negacyclic (ZMod (p ^ e)) (2 ^ m)) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod (p ^ e)) (2 ^ m)) 1)
    evalAddChain (p ^ e - 1)
    let y ← ProbOracleComp.query (INDCPADQuery.dec (p ^ e - 1))
    return match y with
      | some msg => decide (msg.coeffs ⟨0, Nat.two_pow_pos m⟩ ≠ v₀)
      | none => false

private theorem isCostBounded_evalAddChain {m Q p e mAut : ℕ} (k : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost)
      (evalAddChain (m := m) (Q := Q) (p := p) (e := e) (mAut := mAut) k) 0 := by
  induction k with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ k ih =>
    change OracleComp.IsCostBounded _ _ (0 + (0 + 0))
    refine OracleComp.IsCostBounded.bind ih fun _ =>
      OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
    exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.eval _ _)

/-- `bfvPackedBootstrapAddWrapAttackAdv` makes at most `1` decryption query. -/
theorem decQueryBounded_bfvPackedBootstrapAddWrapAttackAdv
    {m Q p e mAut n₁ n₂ ksLen : ℕ} (v₀ : ZMod (p ^ e)) :
    DecQueryBounded (bfvPackedBootstrapAddWrapAttackAdv (m := m) (Q := Q) (p := p) (e := e)
      (mAut := mAut) (n₁ := n₁) (n₂ := n₂) (ksLen := ksLen) v₀) 1 := by
  intro _
  unfold bfvPackedBootstrapAddWrapAttackAdv
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost) _ (0 + (0 + (1 + 0)))
  refine OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind (isCostBounded_evalAddChain (p ^ e - 1)) fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec _)

private def nsmulCt {d q : ℕ} : ℕ → Ciphertext d q → Ciphertext d q
  | 0, _ => ⟨0, 0⟩
  | 1, c => c
  | k + 2, c => c + nsmulCt (k + 1) c

private theorem phase_nsmulCt {d q : ℕ} (s : Negacyclic (ZMod q) d) :
    ∀ k (c : Ciphertext d q), (nsmulCt k c).phase s = (k : ZMod q) • c.phase s
  | 0, _ => by simp [nsmulCt, Ciphertext.phase]
  | 1, _ => by simp [nsmulCt]
  | k + 2, c => by
    simp only [nsmulCt, Ciphertext.phase_add, phase_nsmulCt s (k + 1) c,
      show k + 2 = (k + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

private theorem runWith_evalAddChain_eq {m Q p e mAut : ℕ} [NeZero Q]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (pk : PackedBootstrapEvalKeys m Q B.n₁ B.n₂ B.leveled.ksLen mAut)
    (sk : Negacyclic ℤ (2 ^ m)) (b : Bool) (c0 : Ciphertext (2 ^ m) Q)
    (m1 : Negacyclic (ZMod (p ^ e)) (2 ^ m)) :
    let U := bfvPackedBootstrapWithUnguardedScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      babyErrLaws giantErrLaws swapErrLaw bkErrLaw
    ∀ k, ∃ es',
      ProbOracleComp.runWith (indCPADOracle U pk sk b) (evalAddChain k) ⟨[⟨0, m1, c0⟩]⟩ =
        PMF.pure ((), ⟨es'⟩) ∧
      es'.length = k + 1 ∧ es'[0]? = some ⟨0, m1, c0⟩ ∧
      es'[k]? = some ⟨0, ((k + 1 : ℕ) : ZMod (p ^ e)) • m1, nsmulCt (k + 1) c0⟩
  | 0 => ⟨[⟨0, m1, c0⟩], by simp [evalAddChain, ProbOracleComp.runWith_pure], rfl, rfl,
      by simp [nsmulCt]⟩
  | k + 1 => by
    obtain ⟨es', hrun, hlen, h0, hk⟩ := runWith_evalAddChain_eq B auts secretLaw errLaw rlkErrLaw
      autErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw pk sk b c0 m1 k
    refine ⟨es' ++ [⟨0, ((k + 2 : ℕ) : ZMod (p ^ e)) • m1, nsmulCt (k + 2) c0⟩], ?_, by simp [hlen],
      by rw [List.getElem?_append_left (by omega), h0],
      by
        rw [List.getElem?_append_right (by omega), show k + 1 - es'.length = 0 by omega]
        rfl⟩
    simp only [evalAddChain, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, hrun, PMF.pure_bind]
    simp only [indCPADOracle, List.mapM_cons, List.mapM_nil, h0, hk, Option.pure_def,
      bfvPackedBootstrapWithUnguardedScheme, bfvUnguardedScheme, circuitSignature,
      List.size_toArray, List.getElem_toArray, Option.bind_eq_bind, Option.bind_some,
      List.length_cons, List.length_nil, ↓reduceDIte, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ, zero_add, plainInterpretation,
      ctInterpretation, Cslib.Circuits.arithInterpretation,
      Cslib.Circuits.arithInterpretationWith, List.map_cons, List.map_nil,
      materializeCiphertext_eq, PMF.pure_bind]
    rw [show m1 + ((k + 1 : ℕ) : ZMod (p ^ e)) • m1 = ((k + 2 : ℕ) : ZMod (p ^ e)) • m1 by
      rw [show (k + 2 : ℕ) = 1 + (k + 1) by omega, Nat.cast_add 1 (k + 1), Nat.cast_one,
        add_smul (1 : ZMod (p ^ e)) ((k + 1 : ℕ) : ZMod (p ^ e)) m1, one_smul]]
    rfl

private theorem bfv_decide_nsmulCt_encrypt_eq {m Q p e : ℕ} [Fact (1 < p ^ e)]
    (s : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod Q) (2 ^ m)) (err : Negacyclic ℤ (2 ^ m))
    (v₀ : ZMod (p ^ e)) (b : Bool)
    (h0w : ZMod.modulusSwitch (p ^ e)
      (((p ^ e : ℤ) * err.coeffs ⟨0, Nat.two_pow_pos m⟩ : ℤ) : ZMod Q) = v₀)
    (h1w : ZMod.modulusSwitch (p ^ e)
      (((p ^ e : ℤ) * (delta Q (p ^ e) : ℤ) +
        (p ^ e : ℤ) * err.coeffs ⟨0, Nat.two_pow_pos m⟩ : ℤ) : ZMod Q) ≠ v₀) :
    decide ((decrypt (p ^ e) (castPoly s)
      (nsmulCt (p ^ e) (encrypt (p ^ e) (castPoly s) a err (if b then 1 else 0)))).coeffs
      ⟨0, Nat.two_pow_pos m⟩ ≠ v₀) = b := by
  simp only [decrypt, Negacyclic.coeffs_ofCoeffs, phase_nsmulCt, phase_encrypt,
    Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_plainLift, Negacyclic.coeffs_zero,
      Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add]
    rw [show ((p ^ e : ℕ) : ZMod Q) * ((err.coeffs ⟨0, Nat.two_pow_pos m⟩ : ℤ) : ZMod Q) =
        (((p ^ e : ℤ) * err.coeffs ⟨0, Nat.two_pow_pos m⟩ : ℤ) : ZMod Q) by norm_cast, h0w]
    exact decide_eq_false (not_not.mpr rfl)
  · simp only [↓reduceIte, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul,
      Pi.smul_apply, smul_eq_mul, coeffs_plainLift, Negacyclic.coeffs_one, ZMod.val_one,
      Nat.cast_one, mul_one]
    exact decide_eq_true <| by
      convert h1w using 2
      push_cast
      ring

/-- Necessity: removing the budget gate breaks `IND-CPA^D` on
`bfvPackedBootstrapWithUnguardedScheme` with exact advantage `1` in `1` decryption query for any
`t = p ^ e` whose `t`-fold addition wrap-around shifts coefficient `0` away from `v₀` (including
genuine odd `p ≥ 3`). -/
theorem indCPADAdvantage_bfvPackedBootstrapWithUnguarded_eq_one {m Q p e mAut : ℕ} [NeZero Q]
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (autErrLaw : Fin mAut → PMF (Negacyclic ℤ (2 ^ m)))
    (babyErrLaws : Fin B.n₁ → PMF (Negacyclic ℤ (2 ^ m)))
    (giantErrLaws : Fin B.n₂ → PMF (Negacyclic ℤ (2 ^ m)))
    (swapErrLaw bkErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (v₀ : ZMod (p ^ e))
    (he : ∀ err ∈ errLaw.support,
      ZMod.modulusSwitch (p ^ e)
        (((p ^ e : ℤ) * err.coeffs ⟨0, Nat.two_pow_pos m⟩ : ℤ) : ZMod Q) = v₀ ∧
      ZMod.modulusSwitch (p ^ e)
        (((p ^ e : ℤ) * (delta Q (p ^ e) : ℤ) +
          (p ^ e : ℤ) * err.coeffs ⟨0, Nat.two_pow_pos m⟩ : ℤ) : ZMod Q) ≠ v₀) :
    indCPADAdvantage
      (bfvPackedBootstrapWithUnguardedScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw)
      (bfvPackedBootstrapAddWrapAttackAdv v₀) = 1 := by
  have hreal (b : Bool) : indCPADRealGame
      (bfvPackedBootstrapWithUnguardedScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        babyErrLaws giantErrLaws swapErrLaw bkErrLaw) b
      (bfvPackedBootstrapAddWrapAttackAdv v₀) = PMF.pure b := by
    unfold indCPADRealGame bfvPackedBootstrapAddWrapAttackAdv
    simp only [pmf_norm, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, indCPADOracle, List.nil_append]
    drop_uniform with kp
    rw [show (bfvPackedBootstrapWithUnguardedScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      babyErrLaws giantErrLaws swapErrLaw bkErrLaw).enc kp.pk kp.sk (if b then 1 else 0) =
        (PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m))).bind fun a =>
          errLaw.bind fun err => PMF.pure (encrypt (p ^ e) (castPoly kp.sk) a err
            (if b then 1 else 0)) by
      simp only [bfvPackedBootstrapWithUnguardedScheme, bfvUnguardedScheme, PMF.map,
        Function.comp_def], PMF.bind_bind]
    drop_uniform with a
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun err herr => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨h0w, h1w⟩ := he err herr
    have ht2 : 2 ≤ p ^ e := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : p ^ e ≤ 1) with h0 | h1
      · simp only [h0, delta, Nat.div_zero, Nat.cast_zero, mul_zero, zero_add] at h1w
        exact h1w h0w
      · exact h1w ((h1 ▸ inferInstance : Subsingleton (ZMod (p ^ e))).elim _ _)
    let : Fact (1 < p ^ e) := ⟨ht2⟩
    let c0 := encrypt (p ^ e) (castPoly kp.sk) a err (if b then 1 else 0)
    obtain ⟨es', hrun, _, _, hlast⟩ := runWith_evalAddChain_eq B auts secretLaw errLaw rlkErrLaw
      autErrLaw babyErrLaws giantErrLaws swapErrLaw bkErrLaw kp.pk kp.sk b c0 1 (p ^ e - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p ^ e), ZMod.natCast_self, zero_smul] at hlast
    rw [show encrypt (p ^ e) (castPoly kp.sk) a err (if b = true then 1 else 0) = c0 from rfl, hrun]
    simp only [PMF.pure_bind, hlast, ↓reduceIte, pmf_norm,
      bfvPackedBootstrapWithUnguardedScheme, bfvUnguardedScheme]
    exact congrArg PMF.pure (bfv_decide_nsmulCt_encrypt_eq kp.sk a err v₀ b h0w h1w)
  rw [indCPADAdvantage, hreal true, hreal false]
  simp [Game.advantage, Game.succProbability]

/-! ### 6. Concrete Non-Degenerate and Boundary Witnesses -/

private def witPackAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime (2 ^ 2)} :=
  fun _ => ⟨3, by decide, by decide⟩

private def witPackSmallAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime (2 ^ 1)} :=
  fun _ => ⟨3, by decide, by decide⟩

private theorem witPack_two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem witPack_two_pow_pos (n : ℕ) : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)

private theorem witPack_four_mul_le {B k : ℕ} (hB : B ≤ 2 ^ k) (hk : 2 + k ≤ 759) :
    (4 : ℚ) * B ≤ 2 ^ 759 := by
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show ((2 : ℕ) : ℚ) = 2 by norm_num] using
    (Nat.cast_le (α := ℚ)).mpr (((Nat.mul_le_mul_left 4 hB).trans_eq
      (by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add])).trans (witPack_two_pow_le hk))

private theorem witPack_horner_le_pow {Q : ℕ} (hQ : Q = 289 * 2 ^ 759)
    (hQ_hle : Q ≤ 2 ^ (48 * 16)) (B_in : ℕ) (hBin : B_in ≤ 2 ^ 34) :
    ∀ n : ℕ, hornerNoise 4 289 Q ⟨16, 48, 1, 1, hQ_hle⟩ B_in n ≤ 2 ^ (34 + 14 * n)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have hmod : Q % 289 = 0 := hQ ▸ Nat.mul_mod_right 289 (2 ^ 759)
    have hC : (hornerNoise 4 289 Q ⟨16, 48, 1, 1, hQ_hle⟩ B_in k : ℚ) ≤ 2 ^ (34 + 14 * k) := by
      exact_mod_cast witPack_horner_le_pow hQ hQ_hle B_in hBin k
    have hq_step : ((289 : ℚ) / Q) * (4 * B_in * hornerNoise 4 289 Q ⟨16, 48, 1, 1, hQ_hle⟩
        B_in k) ≤ 2 ^ (34 + 14 * k) := by
      rw [show (289 : ℚ) / Q = 1 / 2 ^ 759 by
        rw [hQ]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div,
          div_self (by norm_num : (289 : ℚ) ≠ 0)], one_div_mul_eq_div, mul_div_right_comm]
      exact (mul_le_mul ((div_le_one (by positivity)).mpr (witPack_four_mul_le hBin (by omega)))
        hC (Nat.cast_nonneg _) (by norm_num)).trans_eq (one_mul _)
    rw [hornerNoise]
    simp only [noiseInterpretation, mulNoise, hmod, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add, add_zero]
    refine (Nat.add_le_add (Nat.floor_le_of_le (n := 2 ^ (34 + 14 * k) * 9253) (by
        have hp : (2 ^ 34 : ℚ) ≤ 2 ^ (34 + 14 * k) := by
          exact_mod_cast witPack_two_pow_le (Nat.le_add_right 34 _)
        simp only [tensorNoiseBound, scaledProdNoiseBound, hmod, Nat.cast_zero, mul_zero,
          zero_mul, add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        linarith [(show (B_in : ℚ) ≤ 2 ^ 34 by exact_mod_cast hBin).trans hp,
          (by norm_num : (11 : ℚ) ≤ 2 ^ 34).trans hp]))
      ((by decide : 48 * 4 * (2 ^ 16 - 1) * 1 ≤ 2 ^ 34).trans
        (witPack_two_pow_le (Nat.le_add_right 34 _)))).trans
      ((Nat.mul_le_mul_left _ (by decide : 9254 ≤ 2 ^ 14)).trans_eq' (Nat.mul_add_one _ 9253)
        |>.trans_eq (by rw [← pow_add, show 34 + 14 * k + 14 = 34 + 14 * (k + 1) by omega]))

private theorem witPack_mulNoise_le {Q B_out : ℕ} (hQ : Q = 289 * 2 ^ 759)
    (hmod17 : Q % 17 = 0) (hBout : B_out ≤ 2 ^ 714) :
    mulNoise 4 17 Q 16 48 1 1 B_out B_out ≤ 2 ^ 726 := by
  have h1 : (B_out : ℚ) ≤ 2 ^ 714 := by exact_mod_cast hBout
  have hq : (17 : ℚ) / Q * (4 * B_out * B_out) ≤ (2 ^ 714 : ℚ) := by
    rw [show (17 : ℚ) / Q * (4 * B_out * B_out) = (17 : ℚ) / Q * (4 * B_out) * B_out by ring]
    refine (mul_le_mul ?_ h1 (Nat.cast_nonneg _) (by positivity)).trans_eq (one_mul _)
    rw [hQ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div,
      div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left (witPack_four_mul_le hBout (by omega)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (17 : ℚ) ≤ 289) (by positivity))
  refine (Nat.add_le_add (Nat.floor_le_of_le (n := 2 ^ 725) ?_)
    ((by decide : 48 * 4 * (2 ^ 16 - 1) * 1 ≤ 2 ^ 30).trans
      (witPack_two_pow_le (by omega : 30 ≤ 725)))).trans_eq (by rw [← two_mul, ← pow_succ'])
  simp only [tensorNoiseBound, scaledProdNoiseBound, hmod17, Nat.cast_zero, mul_zero,
    zero_mul, add_zero, show (4 ^ 2 : ℕ) = 16 by decide, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceDiv, Nat.reduceSub, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 ^ 725 : ℚ) = 2048 * 2 ^ 714 by
    rw [show (725 : ℕ) = 11 + 714 by omega, pow_add, show (2 ^ 11 : ℚ) = 2048 by norm_num]]
  exact (show ∀ t a b c : ℚ, 1 ≤ t → a ≤ t → b ≤ t → c ≤ t →
      4 * (17 * 3 + 16) * (a + b) + c + 1 / 2 * 21 ≤ 2048 * t from
    fun _ _ _ _ ht ha hb hc => by linarith only [ht, ha, hb, hc])
    (2 ^ 714) B_out B_out _ (by exact_mod_cast witPack_two_pow_pos 714) h1 h1 hq

private theorem witPack_bounds {Q : ℕ} (hQ : Q = 289 * 2 ^ 759) (hQ_hle : Q ≤ 2 ^ (48 * 16)) :
    let P : LeveledParams Q := ⟨16, 48, 1, 1, hQ_hle⟩
    let B_out := max 1 (bfvPackedBootstrapNoise 2 Q 17 1 1 1 2 1 P)
    let B_mul := mulNoise 4 17 Q 16 48 1 1 B_out B_out
    bfvBudgetOk 17 Q B_out = true ∧ bfvBudgetOk 17 Q B_mul = true ∧
      bfvBootstrapMarginOk 4 Q 17 1 1 1 1 = true ∧
      bfvBootstrapMarginOk 4 Q 17 1 1 1 B_mul = true := by
  intro P B_out B_mul
  have hmod17 : Q % 17 = 0 := hQ ▸ by
    rw [show (289 : ℕ) = 17 * 17 by decide, mul_assoc]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_right 17 _)
  have hBout : B_out ≤ 2 ^ 714 := max_le (witPack_two_pow_pos 714) <| by
    have heq_bt : bfvPackedBootstrapNoise 2 Q 17 1 1 1 2 1 P =
        128 * hornerNoise 4 289 Q P 14521785984 48 + 830459520 := by
      dsimp only [bfvPackedBootstrapNoise, bfvPackedBootstrapNoiseWith, bfvDigitExtractNoiseWith,
        bfvPrimePowerLinearNoise, P]
      rw [Nat.max_eq_right (by omega : 1 ≤ 48),
        show SlotBatching.bsgsKsFactor (2 ^ 2) 1 2 (17 ^ (1 + 1) / 2) = 1 by decide,
        show SlotBatching.bsgsKsFactor (2 ^ 2) 1 2 (17 ^ 1 / 2) = 1 by decide]
      simp only [bfvHomCoeffPhaseNoise, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Nat.reduceDiv, ← Nat.mul_assoc]
    rw [heq_bt]
    exact (Nat.add_le_add ((Nat.mul_le_mul_left 128
        (witPack_horner_le_pow hQ hQ_hle _ (by decide) 48)).trans_eq
          (by rw [show (128 : ℕ) = 2 ^ 7 from rfl, ← pow_add,
            show 7 + (34 + 14 * 48) = 713 by decide]))
      ((by decide : 830459520 ≤ 2 ^ 30).trans (witPack_two_pow_le (by omega : 30 ≤ 713)))).trans_eq
      (by rw [← two_mul, ← pow_succ'])
  have hBmul : B_mul ≤ 2 ^ 726 := witPack_mulNoise_le hQ hmod17 hBout
  have hp : 2 ^ 726 ≤ 2 ^ 759 := witPack_two_pow_le (by omega)
  have hpos : 0 < 2 ^ 759 := witPack_two_pow_pos 759
  have hok_q : ∀ x ≤ 2 ^ 726, bfvBudgetOk 17 Q x = true := fun _ hx =>
    decide_eq_true (by
      rw [hmod17, zero_mul, add_zero, hQ]
      omega)
  have hm_mul : bfvBootstrapMarginOk 4 Q 17 1 1 1 B_mul = true :=
    decide_eq_true (by
      rw [pow_one, show (17 : ℕ) ^ (1 + 1) = 289 by decide, hQ]
      omega)
  have h1_le_mul : 1 ≤ B_mul := (le_max_left 1 _).trans <| (Nat.le_floor <| by
    linarith [add_le_tensorNoiseBound (q := Q) (by decide : 0 < 4) (by decide : 0 < 17)
      1 B_out B_out, Nat.cast_nonneg (α := ℚ) B_out]).trans (Nat.le_add_right _ _)
  exact ⟨hok_q B_out (hBout.trans (witPack_two_pow_le (by omega))),
    hok_q B_mul hBmul, bfvBootstrapMarginOk_of_le h1_le_mul hm_mul, hm_mul⟩

private theorem bfvPackedBootstrapWithEvalPlain_boot {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (bd : ℕ) (msg : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (hbf : B.freshBd ≤ bd)
    (h1 : bfvBudgetOk (p ^ e) Q bd = true)
    (h2 : bfvPackedBootstrapWithStepOk B bd = true) :
    bfvPackedBootstrapWithEvalPlain B auts .packedBootstrap [some (bd, msg)] =
      some (B.bootOutBd, msg) := by
  simp only [bfvPackedBootstrapWithEvalPlain, bfvEffMsg, bfvEffectiveBudget,
    Option.bind_some, Option.map_some, Nat.max_eq_left hbf, h1, h2, ↓reduceIte]

private theorem bfvPackedBootstrapWithEvalPlain_mul {m Q p e mAut : ℕ}
    (B : PackedBootstrapParams m Q p e)
    (auts : Fin mAut → {k : ℕ // Odd k ∧ k.Coprime (2 ^ m)})
    (bd : ℕ) (m1 m2 : Negacyclic (ZMod (p ^ e)) (2 ^ m)) (hbf : B.freshBd ≤ bd)
    (h1 : bfvBudgetOk (p ^ e) Q bd = true)
    (hm : bfvBudgetOk (p ^ e) Q (max (mulNoise (2 ^ m) (p ^ e) Q B.leveled.b B.leveled.ksLen
      B.leveled.kskBd B.leveled.secretBd bd bd) B.freshBd) = true) :
    bfvPackedBootstrapWithEvalPlain B auts (.leveled (.arith .mul))
      [some (bd, m1), some (bd, m2)] =
      some (max (mulNoise (2 ^ m) (p ^ e) Q B.leveled.b B.leveled.ksLen
        B.leveled.kskBd B.leveled.secretBd bd bd) B.freshBd, m1 * m2) := by
  have he : ∀ x : Negacyclic (ZMod (p ^ e)) (2 ^ m),
      bfvEffMsg (p ^ e) Q B.freshBd (some (bd, x)) = some (bd, x) :=
    fun _ => by
      simp only [bfvEffMsg, bfvEffectiveBudget, Option.bind_some, Option.map_some,
        Nat.max_eq_left hbf, h1, ↓reduceIte]
  simp only [bfvPackedBootstrapWithEvalPlain, bfvLeveledEvalPlain, List.mapM_cons, List.mapM_nil,
    he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, plainInterpretation,
    Cslib.Circuits.arithInterpretation, bfvStepBudget, bfvRawBudget, noiseInterpretation,
    Option.map_some, List.size_toArray, List.length_cons, List.length_nil,
    Cslib.Circuits.ArithOp.arity, Cslib.Circuits.arithInterpretationWith, ↓reduceDIte,
    List.map_cons, List.map_nil, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, Fin.val_zero, Fin.val_one, hm, ↓reduceIte]

-- Witness 1a-1 (Closed parameter-budget and bootstrapping-margin bounds at `m = 2`,
-- `Q = 289 * 2^759, p = 17, e = 1, r = 1, n₁ = 1, n₂ = 2`).
private example :
    let hQ_hle : 289 * 2 ^ 759 ≤ 2 ^ (48 * 16) := by
      rw [show 48 * 16 = 9 + 759 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (by decide)
    let P : LeveledParams (289 * 2 ^ 759) := ⟨16, 48, 1, 1, hQ_hle⟩
    let B_out := max 1 (bfvPackedBootstrapNoise 2 (289 * 2 ^ 759) 17 1 1 1 2 1 P)
    let B_mul := mulNoise 4 17 (289 * 2 ^ 759) 16 48 1 1 B_out B_out
    bfvBudgetOk 17 (289 * 2 ^ 759) B_out = true ∧
      bfvBudgetOk 17 (289 * 2 ^ 759) B_mul = true ∧
      bfvBootstrapMarginOk 4 (289 * 2 ^ 759) 17 1 1 1 1 = true ∧
      bfvBootstrapMarginOk 4 (289 * 2 ^ 759) 17 1 1 1 B_mul = true :=
  witPack_bounds rfl _

-- Witness 1a-2 (Closed depth-4 exact decryption for Beigel–Tarui packed SIMD bootstrapped BFV at
-- `m = 2, Q = 289 * 2^759, p = 17, e = 1, r = 1, n₁ = 1, n₂ = 2` with nonzero secret and errors).
private example :
    let PropAt (Q : ℕ) [NeZero Q] (hQ_hle : Q ≤ 2 ^ (48 * 16)) (hdvd : 17 ^ (1 + 1) ∣ Q) : Prop :=
      let P : LeveledParams Q := ⟨16, 48, 1, 1, hQ_hle⟩
      let B_bt := PackedBootstrapParams.ofBeigelTarui (m := 2) (Q := Q) (p := 17) (e := 1)
        P 1 1 1 2 1 2 (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
        (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => hdvd)
      let s : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
      let e0 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
      let er : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![-1, 1, 0, 1]
      let m : Negacyclic (ZMod (17 ^ 1)) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
      let S_bt := bfvPackedBootstrapWithScheme B_bt witPackAuts (PMF.pure s) (PMF.pure e0)
        (PMF.pure er) (fun _ => PMF.pure er) (fun _ => PMF.pure er) (fun _ => PMF.pure er)
        (PMF.pure er) (PMF.pure e0)
      ∀ kp ∈ S_bt.keyGen.support, ∀ c0 ∈ (S_bt.enc kp.pk kp.sk (some (1, m))).support,
        S_bt.dec kp.sk (S_bt.evalCt kp.pk .packedBootstrap
          [S_bt.evalCt kp.pk (.leveled (.arith .mul))
            [S_bt.evalCt kp.pk .packedBootstrap [c0],
             S_bt.evalCt kp.pk .packedBootstrap [c0]]]) = PMF.pure (some (m * m))
    @PropAt (289 * 2 ^ 759) ⟨by positivity⟩
      (by
        rw [show 48 * 16 = 9 + 759 by decide, pow_add]
        exact Nat.mul_le_mul_right _ (by decide))
      (by
        rw [show 17 ^ (1 + 1) = 289 by decide]
        exact dvd_mul_right _ _) := by
  intro PropAt
  suffices h : ∀ Q (hnz : NeZero Q) hQ_hle hdvd, Q = 289 * 2 ^ 759 → @PropAt Q hnz hQ_hle hdvd
    from h _ _ _ _ rfl
  intro Q hnz hQ_hle hdvd hQ kp hkp c0 hc0
  obtain ⟨hok_b, hok_m, hm_1, hm_mul⟩ := witPack_bounds hQ hQ_hle
  let P : LeveledParams Q := ⟨16, 48, 1, 1, hQ_hle⟩
  let B_bt := PackedBootstrapParams.ofBeigelTarui (m := 2) (Q := Q) (p := 17) (e := 1)
    P 1 1 1 2 1 2 (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => hdvd)
  let s : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let e0 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
  let er : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![-1, 1, 0, 1]
  let m : Negacyclic (ZMod (17 ^ 1)) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
  let B_m := mulNoise (2 ^ 2) (17 ^ 1) Q B_bt.leveled.b B_bt.leveled.ksLen
    B_bt.leveled.kskBd B_bt.leveled.secretBd B_bt.bootOutBd B_bt.bootOutBd
  have hu (v : Negacyclic ℤ 4) (hv : ∀ i, |v.coeffs i| ≤ 1) x (hx : x ∈ (PMF.pure v).support) i :=
    (Set.mem_singleton_iff.mp (PMF.support_pure v ▸ hx)) ▸ hv i
  have hps := hu s fun i => by fin_cases i <;> decide
  have hpe := hu e0 fun i => by fin_cases i <;> decide
  have hpr := hu er fun i => by fin_cases i <;> decide
  have hle_b : 1 ≤ B_bt.bootOutBd := le_max_left _ _
  have hle_m : 1 ≤ B_m := hle_b.trans <| (Nat.le_floor <| by
    have h0 : (0 : ℚ) ≤ (B_bt.bootOutBd : ℚ) := Nat.cast_nonneg _
    linarith [add_le_tensorNoiseBound (q := Q) (by decide : 0 < 2 ^ 2) (by decide : 0 < 17 ^ 1)
      B_bt.leveled.secretBd B_bt.bootOutBd B_bt.bootOutBd]).trans (Nat.le_add_right _ _)
  have h1_ok : bfvBudgetOk (17 ^ 1) Q 1 = true := (pow_one 17).symm ▸ bfvBudgetOk_of_le hle_b hok_b
  have hok_b' : bfvBudgetOk (17 ^ 1) Q B_bt.bootOutBd = true := (pow_one 17).symm ▸ hok_b
  have hok_m' : bfvBudgetOk (17 ^ 1) Q B_m = true := (pow_one 17).symm ▸ hok_m
  have hst_bt := (packedStepOk_eq_iff B_bt (bd := 1)).mpr ⟨by decide, hm_1, hok_b'⟩
  have hst_mul := (packedStepOk_eq_iff B_bt (bd := B_m)).mpr ⟨by decide, hm_mul, hok_b'⟩
  obtain ⟨hlev, hboot⟩ := validPackedBootstrapKeys_of_keyGen B_bt witPackAuts
    hps hpr (fun _ => hpr) (fun _ _ _ _ _ => hpr) (fun _ _ _ _ _ => hpr)
    (fun _ _ _ => hpr) (fun _ _ _ => hpe) hkp
  have hp0 := validPair_enc B_bt.leveled witPackAuts B_bt.freshBd (secretLaw := PMF.pure s)
    (rlkErrLaw := PMF.pure er) (autErrLaw := fun _ => PMF.pure er) (fun _ => hpe)
    kp.pk.toLeveled kp.sk (some (1, m)) hc0
  have hstep := validPackedBootstrapWithPair_eval B_bt witPackAuts hlev hboot
  have hp3 := hstep .packedBootstrap (.cons (hstep (.leveled (.arith .mul))
    (.cons (hstep .packedBootstrap (.cons hp0 .nil))
      (.cons (hstep .packedBootstrap (.cons hp0 .nil)) .nil))) .nil)
  have hs1 := bfvPackedBootstrapWithEvalPlain_boot B_bt witPackAuts 1 m le_rfl h1_ok hst_bt
  have hs2 := (bfvPackedBootstrapWithEvalPlain_mul B_bt witPackAuts B_bt.bootOutBd m m hle_b
    hok_b' ((Nat.max_eq_left hle_m).symm ▸ hok_m')).trans
    (congrArg (fun x => some (x, m * m)) (Nat.max_eq_left hle_m))
  have hs3 := bfvPackedBootstrapWithEvalPlain_boot B_bt witPackAuts B_m (m * m) hle_m hok_m' hst_mul
  have heff : bfvEffMsg (17 ^ 1) Q B_bt.freshBd
      (bfvPackedBootstrapWithEvalPlain B_bt witPackAuts .packedBootstrap
        [bfvPackedBootstrapWithEvalPlain B_bt witPackAuts (.leveled (.arith .mul))
          [bfvPackedBootstrapWithEvalPlain B_bt witPackAuts .packedBootstrap [some (1, m)],
           bfvPackedBootstrapWithEvalPlain B_bt witPackAuts .packedBootstrap [some (1, m)]]]) =
      some (B_bt.bootOutBd, m * m) := by
    rw [hs1, hs2, hs3, bfvEffMsg, Option.bind_some, bfvEffectiveBudget]
    have hmb : max B_bt.bootOutBd B_bt.freshBd = B_bt.bootOutBd := Nat.max_eq_left hle_b
    rw [hmb]
    simp only [hok_b', ↓reduceIte, Option.map_some]
  exact bfvLeveled_dec_eq_some B_bt.leveled witPackAuts B_bt.freshBd (PMF.pure s) (PMF.pure e0)
    (PMF.pure er) (fun _ => PMF.pure er) hp3 heff

-- Witness 1a-3 (4 distinct nonzero CRT slots `[[16, 11], [12, 3]]`, Chen–Han noise comparison,
-- and Beigel–Tarui & Chen–Han zero-slack `IND-CPA^D = IND-CPA` equalities).
private example :
    let PropAt (Q : ℕ) [NeZero Q] (hQ_hle : Q ≤ 2 ^ (48 * 16)) (hdvd : 17 ^ (1 + 1) ∣ Q) : Prop :=
      let P : LeveledParams Q := ⟨16, 48, 1, 1, hQ_hle⟩
      let B_bt := PackedBootstrapParams.ofBeigelTarui (m := 2) (Q := Q) (p := 17) (e := 1)
        P 1 1 1 2 1 2 (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
        (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => hdvd)
      let B_ch := PackedBootstrapParams.ofChenHan (m := 2) (Q := Q) (p := 17) (e := 1)
        P 1 1 1 2 1 2 (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
        (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => hdvd)
      let s : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
      let e0 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
      let er : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![-1, 1, 0, 1]
      let m : Negacyclic (ZMod (17 ^ 1)) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
      let S_bt := bfvPackedBootstrapWithScheme B_bt witPackAuts (PMF.pure s) (PMF.pure e0)
        (PMF.pure er) (fun _ => PMF.pure er) (fun _ => PMF.pure er) (fun _ => PMF.pure er)
        (PMF.pure er) (PMF.pure e0)
      let S_ch := bfvPackedBootstrapWithScheme B_ch witPackAuts (PMF.pure s) (PMF.pure e0)
        (PMF.pure er) (fun _ => PMF.pure er) (fun _ => PMF.pure er) (fun _ => PMF.pure er)
        (PMF.pure er) (PMF.pure e0)
      let slots := primePowerBatchEquiv (m := 2) (p := 17) (k := 1)
        (by decide) (by decide) 2 (by decide) m
      (∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → slots r₁ c₁ ≠ slots r₂ c₂) ∧
        (∀ r c, slots r c ≠ 0) ∧ B_ch.bootNoiseBd ≤ B_bt.bootNoiseBd ∧
        (∀ A, indCPADAdvantage S_bt A =
          indCPAAdvantage S_bt (toPassiveAdversary S_bt.evalPlain
            (fun pk => bfvLeveledIdealDecComp B_bt.freshBd pk.toLeveled) A)) ∧
        (∀ A, indCPADAdvantage S_ch A =
          indCPAAdvantage S_ch (toPassiveAdversary S_ch.evalPlain
            (fun pk => bfvLeveledIdealDecComp B_ch.freshBd pk.toLeveled) A))
    @PropAt (289 * 2 ^ 759) ⟨by positivity⟩
      (by
        rw [show 48 * 16 = 9 + 759 by decide, pow_add]
        exact Nat.mul_le_mul_right _ (by decide))
      (by
        rw [show 17 ^ (1 + 1) = 289 by decide]
        exact dvd_mul_right _ _) := by
  intro PropAt
  suffices h : ∀ Q (hnz : NeZero Q) hQ_hle hdvd, @PropAt Q hnz hQ_hle hdvd from h _ _ _ _
  intro Q hnz hQ_hle hdvd
  let P : LeveledParams Q := ⟨16, 48, 1, 1, hQ_hle⟩
  let B_bt := PackedBootstrapParams.ofBeigelTarui (m := 2) (Q := Q) (p := 17) (e := 1)
    P 1 1 1 2 1 2 (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => hdvd)
  let B_ch := PackedBootstrapParams.ofChenHan (m := 2) (Q := Q) (p := 17) (e := 1)
    P 1 1 1 2 1 2 (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => by decide)
    (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ => hdvd)
  let s : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let e0 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
  let er : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![-1, 1, 0, 1]
  let m : Negacyclic (ZMod (17 ^ 1)) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
  have hu (v : Negacyclic ℤ 4) (hv : ∀ i, |v.coeffs i| ≤ 1) x (hx : x ∈ (PMF.pure v).support) i :=
    (Set.mem_singleton_iff.mp (PMF.support_pure v ▸ hx)) ▸ hv i
  have hslots_eq : primePowerBatchEquiv (m := 2) (p := 17) (k := 1)
      (by decide) (by decide) 2 (by decide) m = ![![(16 : ZMod 17), 11], ![12, 3]] := by
    funext r c
    fin_cases r <;> fin_cases c <;>
      simp only [primePowerBatchEquiv_apply, primePowerCRTEquiv_apply,
        SlotBatching.slotIndex_val, henselLiftRoot, m] <;> decide
  have hlaw : ∀ (B : PackedBootstrapParams 2 Q 17 1), B.leveled = P →
      B.freshBd = 1 → B.bkBd = 1 → PackedBootstrapLawBounds B (PMF.pure s) (PMF.pure e0)
        (PMF.pure er) (fun (_ : Fin 1) => PMF.pure er) (fun _ => PMF.pure er)
        (fun _ => PMF.pure er) (PMF.pure er) (PMF.pure e0) := fun B hlv hf hbk =>
    have hps := hu s fun i => by fin_cases i <;> decide
    have hpe := hu e0 fun i => by fin_cases i <;> decide
    have hpr := hu er fun i => by fin_cases i <;> decide
    ⟨⟨hlv ▸ hps, hf.symm ▸ hpe, hlv ▸ hpr, fun _ => hlv ▸ hpr⟩,
      fun _ _ _ _ _ => hlv ▸ hpr, fun _ _ _ _ _ => hlv ▸ hpr,
      fun _ _ _ => hlv ▸ hpr, fun _ _ _ => hbk.symm ▸ hpe⟩
  exact ⟨hslots_eq ▸ by decide, hslots_eq ▸ by decide,
    bfvPackedBootstrapChenHanNoise_le_beigelTarui P,
    fun A => indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage B_bt witPackAuts
      _ _ _ _ _ _ _ _ (fun _ _ => hlaw B_bt rfl rfl rfl) A,
    fun A => indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage B_ch witPackAuts
      _ _ _ _ _ _ _ _ (fun _ _ => hlaw B_ch rfl rfl rfl) A⟩

-- Witness 1b (Exact `Adv = 1` unguarded odd-`p` packed bootstrapped BFV attack at `m = 1, p = 3,`
-- `e = 1, Q = 19`): uniform nonzero `±1` secret/key laws, fresh error `![-1, 1]` (every fresh
-- encryption decrypts cleanly since `2 * (3 * 1 + 1 * 2) = 10 < 19`), `3`-fold addition wrap-around
-- (`0 ≠ 2` mod `3`), and exact `indCPADAdvantage = 1` in `1` decryption query.
private example :
    let P : LeveledParams 19 := ⟨5, 1, 1, 1, by decide⟩
    let B : PackedBootstrapParams 1 19 3 1 :=
      { leveled := P, freshBd := 1, r := 0, n₁ := 1, n₂ := 1, bkBd := 1,
        liftPoly := fun _ => 0, degBd := fun _ => 0, ζ₀ := 0,
        hm := fun _ hm _ => absurd hm (by decide), hpo := fun _ hm _ => absurd hm (by decide),
        hζ₀ := fun _ hm _ => absurd hm (by decide), hn := fun _ hm _ => absurd hm (by decide),
        hlift := fun _ hm _ => absurd hm (by decide), hdeg := fun _ hm _ => absurd hm (by decide),
        hdvd := fun _ hm _ => absurd hm (by decide) }
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 1]
    let U := bfvPackedBootstrapWithUnguardedScheme B witPackSmallAuts sLaw (PMF.pure e₀) sLaw
      (fun _ => sLaw) (fun _ => sLaw) (fun _ => sLaw) sLaw sLaw
    (∀ s a msg, decrypt 3 (castPoly (q := 19) s) (encrypt 3 (castPoly s) a e₀ msg) = msg) ∧
      bfvBudgetOk 3 19 3 = false ∧
      DecQueryBounded (bfvPackedBootstrapAddWrapAttackAdv (m := 1) (Q := 19) (p := 3) (e := 1)
        (mAut := 1) (n₁ := 1) (n₂ := 1) (ksLen := 1) (0 : ZMod (3 ^ 1))) 1 ∧
      indCPADAdvantage U (bfvPackedBootstrapAddWrapAttackAdv (0 : ZMod (3 ^ 1))) = 1 := by
  intro P B sLaw e₀ U
  refine ⟨fun s a msg => decrypt_encrypt (B_v := 1) (castPoly s) a e₀ msg
      (fun i => by fin_cases i <;> decide) (by decide),
    by decide, decQueryBounded_bfvPackedBootstrapAddWrapAttackAdv (0 : ZMod (3 ^ 1)),
    indCPADAdvantage_bfvPackedBootstrapWithUnguarded_eq_one B witPackSmallAuts sLaw (PMF.pure e₀)
      sLaw (fun _ => sLaw) (fun _ => sLaw) (fun _ => sLaw) sLaw sLaw (0 : ZMod (3 ^ 1))
      fun err herr => by
        supp_cases herr
        constructor
        · exact ZMod.val_injective 3 (by
            simp only [pow_one, e₀]
            change (ZMod.modulusSwitch 3 ((3 * (-1) : ℤ) : ZMod 19)).val = (0 : ZMod 3).val
            rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)]
            decide)
        · intro hc
          have hv := congrArg ZMod.val hc
          simp only [pow_one, e₀] at hv
          change (ZMod.modulusSwitch 3
            ((3 * (delta 19 3 : ℤ) + 3 * (-1) : ℤ) : ZMod 19)).val = (0 : ZMod 3).val at hv
          rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)] at hv
          exact absurd hv (by decide)⟩

-- Witness 2 (Boundaries): (a) `p ^ e = 1` (`p = 17, e = 0`) with arbitrary unbounded laws;
-- (b) `bfvBudgetOk 4 5 2 = false` (composite `p = 4`) with arbitrary unbounded laws;
-- (c) `r = 0` failing `bfvBootstrapMarginOk` (both `bfvBudgetOk`s true) with arbitrary unbounded
-- bootstrapping-key laws; (d) `r = 1` with `bfvBudgetOk ... bootOutBd = false` and arbitrary
-- unbounded bootstrapping-key laws.
private example :
    let P1 : LeveledParams 17 := ⟨5, 1, 1, 1, by decide⟩
    let B_e0 : PackedBootstrapParams 1 17 17 0 :=
      { leveled := P1, freshBd := 1, r := 0, n₁ := 1, n₂ := 1, bkBd := 1,
        liftPoly := fun _ => 0, degBd := fun _ => 0, ζ₀ := 0,
        hm := fun h _ _ => absurd rfl h, hpo := fun h _ _ => absurd rfl h,
        hζ₀ := fun h _ _ => absurd rfl h, hn := fun h _ _ => absurd rfl h,
        hlift := fun h _ _ => absurd rfl h, hdeg := fun h _ _ => absurd rfl h,
        hdvd := fun h _ _ => absurd rfl h }
    let P2 : LeveledParams 5 := ⟨3, 1, 1, 1, by decide⟩
    let B_bad : PackedBootstrapParams 1 5 4 1 :=
      { leveled := P2, freshBd := 2, r := 0, n₁ := 1, n₂ := 1, bkBd := 1,
        liftPoly := fun _ => 0, degBd := fun _ => 0, ζ₀ := 0,
        hm := fun _ hm _ => absurd hm (by decide), hpo := fun _ hm _ => absurd hm (by decide),
        hζ₀ := fun _ hm _ => absurd hm (by decide), hn := fun _ hm _ => absurd hm (by decide),
        hlift := fun _ hm _ => absurd hm (by decide), hdeg := fun _ hm _ => absurd hm (by decide),
        hdvd := fun _ hm _ => absurd hm (by decide) }
    let P3 : LeveledParams 16383 := ⟨1, 14, 1, 1, by decide⟩
    let B_r0 : PackedBootstrapParams 1 16383 5 1 :=
      { leveled := P3, freshBd := 1, r := 0, n₁ := 1, n₂ := 1, bkBd := 1,
        liftPoly := fun _ => 0, degBd := fun _ => 0, ζ₀ := 0,
        hm := fun _ hm _ => absurd hm (by decide), hpo := fun _ hm _ => absurd hm (by decide),
        hζ₀ := fun _ hm _ => absurd hm (by decide), hn := fun _ hm _ => absurd hm (by decide),
        hlift := fun _ hm _ => absurd hm (by decide), hdeg := fun _ hm _ => absurd hm (by decide),
        hdvd := fun _ hm _ => absurd hm (by decide) }
    let P4 : LeveledParams 101 := ⟨7, 1, 1, 1, by decide⟩
    let hbo_false : bfvBudgetOk (5 ^ 1) 101
        (max 1 (bfvPackedBootstrapNoiseWith (fun _ => 0) 1 101 5 1 1 1 1 1 P4)) = false := by
      rw [bfvBudgetOk, decide_eq_false_iff_not, not_lt]
      have h1 : 100 ≤ bfvPackedBootstrapNoiseWith (fun _ => 0) 1 101 5 1 1 1 1 1 P4 := by
        dsimp only [bfvPackedBootstrapNoiseWith, bfvPrimePowerLinearNoise, P4]
        omega
      omega
    let B_bo : PackedBootstrapParams 1 101 5 1 :=
      { leveled := P4, freshBd := 1, r := 1, n₁ := 1, n₂ := 1, bkBd := 1,
        liftPoly := fun _ => 0, degBd := fun _ => 0, ζ₀ := 0,
        hm := fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
        hpo := fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
        hζ₀ := fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
        hn := fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
        hlift := fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
        hdeg := fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
        hdvd := fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true }
    (∀ sL eL rL aL bL gL swL bkL A,
      let S := bfvPackedBootstrapWithScheme B_e0 witPackSmallAuts sL eL rL aL bL gL swL bkL
      indCPADAdvantage S A = indCPAAdvantage S
        (toPassiveAdversary S.evalPlain
          (fun pk => bfvLeveledIdealDecComp B_e0.freshBd pk.toLeveled) A)) ∧
      bfvBudgetOk 4 5 2 = false ∧
      (∀ sL eL rL aL bL gL swL bkL A,
        let S := bfvPackedBootstrapWithScheme B_bad witPackSmallAuts sL eL rL aL bL gL swL bkL
        indCPADAdvantage S A = indCPAAdvantage S
          (toPassiveAdversary S.evalPlain
            (fun pk => bfvLeveledIdealDecComp B_bad.freshBd pk.toLeveled) A)) ∧
      (bfvBudgetOk 5 16383 1 = true ∧ bfvBudgetOk 5 16383 B_r0.bootOutBd = true ∧
        bfvBootstrapMarginOk 2 16383 5 1 0 1 1 = false ∧
        ∀ sL eL rL aL bL gL swL bkL A,
          LeveledLawBounds P3 1 sL eL rL aL →
          let S := bfvPackedBootstrapWithScheme B_r0 witPackSmallAuts sL eL rL aL bL gL swL bkL
          indCPADAdvantage S A = indCPAAdvantage S
            (toPassiveAdversary S.evalPlain
              (fun pk => bfvLeveledIdealDecComp B_r0.freshBd pk.toLeveled) A)) ∧
      (bfvBudgetOk 5 101 B_bo.bootOutBd = false ∧
        ∀ sL eL rL aL bL gL swL bkL A,
          LeveledLawBounds P4 1 sL eL rL aL →
          let S := bfvPackedBootstrapWithScheme B_bo witPackSmallAuts sL eL rL aL bL gL swL bkL
          indCPADAdvantage S A = indCPAAdvantage S
            (toPassiveAdversary S.evalPlain
              (fun pk => bfvLeveledIdealDecComp B_bo.freshBd pk.toLeveled) A)) := by
  intro P1 B_e0 P2 B_bad P3 B_r0 P4 hbo_false B_bo
  refine ⟨fun _ _ _ _ _ _ _ _ A =>
      indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage B_e0 _ _ _ _ _ _ _ _ _
        (fun h _ => absurd rfl h) A,
    by decide,
    fun _ _ _ _ _ _ _ _ A =>
      indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage B_bad _ _ _ _ _ _ _ _ _
        (fun _ h => absurd h (by decide)) A,
    ⟨by decide, by decide, by decide, fun _ _ _ _ _ _ _ _ A hlev =>
      indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage B_r0 _ _ _ _ _ _ _ _ _
        (fun _ _ => ⟨hlev, fun _ hm _ => absurd hm (by decide),
          fun _ hm _ => absurd hm (by decide), fun _ hm _ => absurd hm (by decide),
          fun _ hm _ => absurd hm (by decide)⟩) A⟩,
    ⟨hbo_false, fun _ _ _ _ _ _ _ _ A hlev =>
      indCPADAdvantage_bfvPackedBootstrapWith_eq_indCPAAdvantage B_bo _ _ _ _ _ _ _ _ _
        (fun _ _ => ⟨hlev, fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
          fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
          fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true,
          fun _ _ h => absurd (hbo_false.symm.trans h) Bool.false_ne_true⟩) A⟩⟩

end Cslib.Crypto.RLWE.BFV
