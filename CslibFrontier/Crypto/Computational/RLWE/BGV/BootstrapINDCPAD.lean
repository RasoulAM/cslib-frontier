/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.BGV.LeveledINDCPAD

import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zero-Slack IND-CPA^D Equivalence for Bootstrapped BGV

Extends the budget-gated leveled BGV `IND-CPA^D` instantiation of
`CslibFrontier.Crypto.Computational.RLWE.BGV.LeveledINDCPAD` with full-polynomial self-bootstrapping
from `CslibFrontier.Crypto.Computational.RLWE.BGV.Bootstrap`, obtaining an unbounded-depth,
zero-slack (`δ = 0`) exact equivalence between `IND-CPA^D` and passive `IND-CPA`
([LiMicciancio2021], [BrakerskiGentryVaikuntanathan2014], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], [Gentry2009]):

1. **Compositional parameters, keys, operations, and metadata** (`BootstrapParams`,
   `BootstrapEvalKeys`, `BootstrapOp`, `BootstrapLawBounds`, `bgvBootMarginOk`,
   `bgvBootstrapStepMeta`): wraps `BGV.LeveledParams`, `BGV.LeveledEvalKeys`, `BGV.LeveledOp`, and
   `BGV.LeveledLawBounds` without duplicating any leveled type or operation, adding a single
   `p ^ (e + r)`-scaled bootstrapping relinearization key `rlkBoot`, a `d`-element bootstrapping
   key `bk`, and a `.bootstrap` operation that refreshes a level-`0` ciphertext meeting the
   modulus-switching margin `bgvBootMarginOk` back to top level `Fin.last L` with noise budget
   `max (if d = 0 then 0 else P.freshBd) B.bootNoiseBd`.
2. **Key generation, scheme, and exact zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`bgvBootstrapKeyGen`, `bgvBootstrapEvalPlain`, `bgvBootstrapEvalCt`, `bgvBootstrapScheme`,
   `bgvBootstrapIdealDecComp`, `ValidBootstrapEvalKeys`, `ValidBootstrapState`,
   `validBootstrapPair_eval`, `bgvBootstrap_indCPADSmudgingContract`,
   `indCPADRealGame_bgvBootstrap_eq_indCPAGame`,
   `indCPADAdvantage_bgvBootstrap_eq_indCPAAdvantage`,
   `indCPADGuessGame_bgvBootstrap_eq_indCPAGuessGame`): reuses `BGV.bgvLeveledKeyGen` and
   `BGV.bgvBootstrapKeyLaw` for key sampling, delegates encryption, decryption, `ValidPair`, and
   all `.leveled` operations verbatim to
   `CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledINDCPAD.lean`, proves `.bootstrap`
   soundness via `BGV.bgvBootstrap_phase_and_noise_le`, and applies
   `indCPADRealGame_eq_indCPADSimGame_of_zero` to obtain exact game-law equality for every
   adversary `A` with no bound on decryption queries or bootstrapping depth.
3. **Necessity: exact `Adv = 1` unguarded attack** (`bgvBootstrapUnguardedScheme`,
   `bgvBootstrapAddWrapAttackAdv`, `decQueryBounded_bgvBootstrapAddWrapAttackAdv`,
   `indCPADAdvantage_bgvBootstrapUnguarded_eq_one`): adds `.bootstrap` to `BGV.bgvUnguardedScheme`
   without the noise-budget gate and reduces the `1`-decryption-query `t = 2` addition-wrap attack
   directly to `BGV.indCPADAdvantage_bgvUnguarded_eq_one`.

## Scope

* `indCPADRealGame_bgvBootstrap_eq_indCPAGame` and
  `indCPADAdvantage_bgvBootstrap_eq_indCPAAdvantage` are exact statistical game-law equivalences
  to passive `IND-CPA`, not standalone computational security proofs. Obtaining a computational
  bound additionally requires restricting `Enc(m₀, m₁)` queries to equal effective metadata tags
  (since `enc` exposes `TrackedMeta` or `none`), an `IsOraclePPT` witness for
  `toPassiveAdversary`, and computational RLWE plus circular/KDM security assumptions covering the
  leveled evaluation keys (`rlk`, `autk`), the `p ^ (e + r)`-scaled bootstrapping relinearization
  key `rlkBoot`, and the bootstrapping key `bk` encrypting coefficients of `s` under `s` itself.
* `bgvBootstrapEvalCt` is `noncomputable` because `BGV.bgvBootstrap` is `noncomputable`; leveled
  operations delegate directly to computable `BGV.bgvLeveledEvalCt`.
* `BootstrapParams` requires `p.Prime` (inherited from `BFV.digitLiftPoly` inside
  `BGV.bgvBootstrap`) and `q₀ ≡ P.q 0 [MOD p ^ e]`. It omits `0 < q₀` because `bgvBootMarginOk`
  implies `0 < q₀` (via `BGV.pos_q₀_of_hmargin` and `P.ht : 2 ≤ p ^ e`, which yields `0 < e`) and
  in turn implies `r ≠ 0`; accordingly, `hcop`, `hQ_decomp`, `bootRlk_le`, and `bk_le` are all
  guarded by `r ≠ 0 →`. When `bgvBudgetOk (P.q L) P.freshBd = false`, `bgvEffMsg` collapses every
  message to `none` and exact equality holds for arbitrary unbounded laws, so the three
  equivalence theorems guard `BootstrapLawBounds` on `bgvBudgetOk (P.q L) P.freshBd = true →`.
* `bgvBootstrapUnguardedScheme` inherits symmetric-key uniform-mask encryption and default error
  outputs from `BGV.bgvUnguardedScheme`; invalid `.bootstrap` inputs (level `≠ 0` or arity `≠ 1`)
  return `⟨Fin.last L, ⟨0, 0⟩⟩` (and `0` on `evalPlain`).
* Full-polynomial coefficient-wise bootstrapping (`BGV.bgvBootstrap`), not packed-slot
  `CoeffToSlot` / `SlotToCoeff` or RNS/NTT execution, is modeled here.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.BootstrapParams`, `Cslib.Crypto.RLWE.BGV.BootstrapParams.bootNoiseBd`,
  `Cslib.Crypto.RLWE.BGV.BootstrapParams.bootOutBd`,
  `Cslib.Crypto.RLWE.BGV.BootstrapEvalKeys`, `Cslib.Crypto.RLWE.BGV.BootstrapOp`,
  `Cslib.Crypto.RLWE.BGV.BootstrapLawBounds`: compositional parameters, noise-budget accessors,
  evaluation keys, operations, and support bounds for bootstrapped BGV.
* `Cslib.Crypto.RLWE.BGV.bgvBootMarginOk`, `Cslib.Crypto.RLWE.BGV.bgvBootstrapStepMeta`:
  computable modulus-switching margin check and `.bootstrap` metadata transition.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapKeyGen`, `Cslib.Crypto.RLWE.BGV.bgvBootstrapEvalPlain`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapEvalCt`, `Cslib.Crypto.RLWE.BGV.bgvBootstrapScheme`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapIdealDecComp`: key generation, evaluation, `ApproxHEScheme`,
  and deterministic plaintext-only decryption simulator.
* `Cslib.Crypto.RLWE.BGV.ValidBootstrapEvalKeys`, `Cslib.Crypto.RLWE.BGV.ValidBootstrapState`:
  evaluation-key and `IND-CPA^D` state invariants extending `ValidEvalKeys` and `ValidPair`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapUnguardedScheme`,
  `Cslib.Crypto.RLWE.BGV.bgvBootstrapAddWrapAttackAdv`: unguarded bootstrapped BGV scheme and
  `1`-decryption-query attack adversary.

## Main results

* `Cslib.Crypto.RLWE.BGV.validBootstrapPair_eval`: preservation of `BGV.ValidPair` across all
  leveled operations and `.bootstrap`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrap_indCPADSmudgingContract`: zero-slack (`δ = 0`)
  `INDCPADSmudgingContract` for `bgvBootstrapScheme`.
* `Cslib.Crypto.RLWE.BGV.indCPADRealGame_bgvBootstrap_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.BGV.indCPADAdvantage_bgvBootstrap_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.BGV.indCPADGuessGame_bgvBootstrap_eq_indCPAGuessGame`: exact unbounded-depth
  zero-slack equivalence between real `IND-CPA^D` and passive `IND-CPA`.
* `Cslib.Crypto.RLWE.BGV.decQueryBounded_bgvBootstrapAddWrapAttackAdv`,
  `Cslib.Crypto.RLWE.BGV.indCPADAdvantage_bgvBootstrapUnguarded_eq_one`: `1`-decryption-query
  bound and exact `indCPADAdvantage = 1` attack on `bgvBootstrapUnguardedScheme`.

## References

Background references only.

* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1–36, 2014 (conference version in ITCS 2012, pp. 309–325; Cryptology ePrint Archive,
  Paper 2011/277)][BrakerskiGentryVaikuntanathan2014].
* [Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169–178, ACM,
  2009][Gentry2009].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*, Advances in Cryptology – EUROCRYPT 2012, Lecture Notes in Computer Science,
  vol. 7237, pp. 465–482, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2011/566)][GentryHaleviSmart2012].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850–867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
* [Baiyu Li and Daniele Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*, Advances in Cryptology – EUROCRYPT 2021, Lecture Notes in Computer Science,
  Springer, 2021][LiMicciancio2021].
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability ProbabilityTheory

/-! ### 1. Parameters, Keys, Operations, and Bootstrapping Metadata -/

/-- Parameters for budget-gated self-bootstrapped BGV over plaintext modulus `p ^ e`, extending
`BGV.LeveledParams` with `r` digit-extraction steps, intermediate switching modulus `q₀`, and a
`p ^ (e + r)`-scaled bootstrapping key/relinearization-key specification at top modulus `P.q L`. -/
structure BootstrapParams (d L p e : ℕ) where
  /-- Underlying leveled BGV modulus chain, gadget, and noise-budget parameters. -/
  P : LeveledParams d (p ^ e) L
  /-- Number of base-`p` digit-extraction steps during bootstrapping. -/
  r : ℕ
  /-- Intermediate low modulus used inside `BGV.bgvBootstrap`. -/
  q₀ : ℕ
  /-- Gadget bit-width of the bootstrapping relinearization key `rlkBoot`. -/
  bBoot : ℕ
  /-- Gadget length of the bootstrapping relinearization key `rlkBoot`. -/
  ksLenBoot : ℕ
  /-- Coefficientwise `ℓ_∞` error bound on `rlkBoot`. -/
  bootRlkBd : ℕ
  /-- Coefficientwise `ℓ_∞` error bound on each bootstrapping-key ciphertext `bk j`. -/
  bkBd : ℕ
  /-- Primality of `p` (required by `BFV.digitLiftPoly` inside `BGV.bgvBootstrap`). -/
  hp : p.Prime
  /-- Congruence preserving plaintext residues modulo `p ^ e` when switching to `q₀`. -/
  hq₀_mod : q₀ ≡ P.q 0 [MOD p ^ e]
  /-- Coprimality between `p` and top modulus `P.q L` (needed whenever `r ≠ 0`). -/
  hcop : r ≠ 0 → Nat.Coprime p (P.q L)
  /-- Gadget completeness for `rlkBoot` at top modulus `P.q L` (needed whenever `r ≠ 0`). -/
  hQ_decomp : r ≠ 0 → P.q L ≤ 2 ^ (ksLenBoot * bBoot)

/-- Worst-case `ℓ_∞` noise bound `BGV.bgvBootstrapNoise` produced by `.bootstrap`. -/
@[expose] def BootstrapParams.bootNoiseBd {d L p e : ℕ} (B : BootstrapParams d L p e) : ℕ :=
  bgvBootstrapNoise d p e B.r B.bBoot B.ksLenBoot B.bootRlkBd B.bkBd B.q₀

/-- Top-level output noise budget recorded by `.bootstrap`, clamped above the reachable top-level
minimum `if d = 0 then 0 else B.P.freshBd` so `BGV.ValidTag` holds unconditionally. -/
@[expose] def BootstrapParams.bootOutBd {d L p e : ℕ} (B : BootstrapParams d L p e) : ℕ :=
  max (if d = 0 then 0 else B.P.freshBd) B.bootNoiseBd

/-- Evaluation keys for bootstrapped BGV: the leveled key bundle `leveled`, a `p ^ (e + r)`-scaled
bootstrapping relinearization key `rlkBoot`, and `d` bootstrapping ciphertexts `bk` encrypting
`s_j • 1` modulo `p ^ (e + r)` under `castPoly s`. -/
structure BootstrapEvalKeys (d L : ℕ) (q ksLen : ℕ → ℕ) (m ksLenBoot : ℕ) where
  /-- Leveled per-level relinearization and Galois-automorphism keys. -/
  leveled : LeveledEvalKeys d L q ksLen m
  /-- `p ^ (e + r)`-scaled relinearization key at top modulus `q L`. -/
  rlkBoot : KeySwitchKey d (q L) ksLenBoot
  /-- Per-coefficient bootstrapping ciphertexts encrypting `s_j • 1` mod `p ^ (e + r)`. -/
  bk : Fin d → Ciphertext d (q L)

/-- Homomorphic operations for bootstrapped BGV: delegates all leveled operations to
`BGV.LeveledOp` and adds `.bootstrap`. -/
inductive BootstrapOp (m : ℕ) : Type
  /-- Any leveled BGV operation from `BGV.LeveledOp`. -/
  | leveled (op : LeveledOp m)
  /-- Full-polynomial self-bootstrapping from level `0` back to top level `Fin.last L`. -/
  | bootstrap
  deriving DecidableEq

/-- Bundled `ℓ_∞` support bounds on all secret and error laws for bootstrapped BGV, reusing
`BGV.LeveledLawBounds` and guarding bootstrapping-key bounds on `B.r ≠ 0 →`. -/
structure BootstrapLawBounds {d L p e m : ℕ} (B : BootstrapParams d L p e) (freshErrBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) : Prop where
  /-- Leveled secret, fresh-encryption, relinearization-key, and automorphism-key bounds. -/
  leveled : LeveledLawBounds B.P freshErrBd secretLaw errLaw rlkErrLaw autErrLaw
  /-- Support bound on `rlkBoot` errors (needed whenever `B.r ≠ 0`). -/
  bootRlk_le : B.r ≠ 0 →
    ∀ e_r ∈ rlkBootErrLaw.support, ∀ i : Fin d, |e_r.coeffs i| ≤ (B.bootRlkBd : ℤ)
  /-- Support bound on `bk` errors (needed whenever `B.r ≠ 0`). -/
  bk_le : B.r ≠ 0 → ∀ e_b ∈ bkErrLaw.support, ∀ i : Fin d, |e_b.coeffs i| ≤ (B.bkBd : ℤ)

/-- Computable check of the worst-case `ℓ_∞` modulus-switching quotient margin for
`BGV.bgvBootstrap` on an input phase bound `B_in`. -/
@[expose] def bgvBootMarginOk {d L p e : ℕ} (B : BootstrapParams d L p e) (B_in : ℕ) : Bool :=
  decide (
    2 * (p ^ B.r : ℤ) * ((2 * (B.q₀ : ℤ) * (B_in : ℤ) +
      (B.P.q 0 : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B.P.secretBd)) / (2 * (B.P.q 0 : ℤ))) +
      (B.q₀ : ℤ) * (1 + (d : ℤ) * B.P.secretBd) ≤
      2 * (B.q₀ : ℤ) * ((p ^ B.r - 1) / 2 : ℕ))

/-- Budget-gated metadata transition for `.bootstrap`: accepts level `0` satisfying
`bgvBootMarginOk` and returns `⟨Fin.last L, B.bootOutBd⟩` when `bgvBudgetOk (B.P.q L) B.bootOutBd`
holds. -/
@[expose] def bgvBootstrapStepMeta {d L p e : ℕ} (B : BootstrapParams d L p e)
    (u : TrackedMeta L) : Option (TrackedMeta L) :=
  if u.level.val = 0 && bgvBootMarginOk B u.noiseBd &&
      bgvBudgetOk (B.P.q L) B.bootOutBd then
    some ⟨Fin.last L, B.bootOutBd⟩
  else none

private theorem bgvBootstrapStepMeta_some_iff {d L p e : ℕ} (B : BootstrapParams d L p e)
    {u u' : TrackedMeta L} :
    bgvBootstrapStepMeta B u = some u' ↔
      u.level.val = 0 ∧ bgvBootMarginOk B u.noiseBd = true ∧
      bgvBudgetOk (B.P.q L) B.bootOutBd = true ∧ u' = ⟨Fin.last L, B.bootOutBd⟩ := by
  unfold bgvBootstrapStepMeta
  split <;> rename_i h <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  · simp [h.1.1, h.1.2, h.2, eq_comm]
  · exact ⟨fun hc => by simp at hc, fun ⟨h0, hm, hok, _⟩ => (h ⟨⟨h0, hm⟩, hok⟩).elim⟩

private theorem pos_e_of_leveledParams {d L p e : ℕ} (P : LeveledParams d (p ^ e) L) : 0 < e :=
  Nat.pos_of_ne_zero fun h0 => absurd P.ht (by simp [h0])

private theorem q₀_pos_and_r_ne_zero_of_margin {d L p e B_in : ℕ} (B : BootstrapParams d L p e)
    (hm : bgvBootMarginOk B B_in = true) : 0 < B.q₀ ∧ B.r ≠ 0 := by
  have hmi := of_decide_eq_true hm
  let : NeZero (B.P.q 0) := ⟨B.P.q_ne_zero (Nat.zero_le L)⟩
  have hq₀ : 0 < B.q₀ := pos_q₀_of_hmargin B.hp.two_le (pos_e_of_leveledParams B.P) hmi
  refine ⟨hq₀, fun hr0 => ?_⟩
  simp only [hr0, pow_zero, Nat.sub_self, Nat.zero_div, Nat.cast_zero, mul_zero] at hmi
  linarith [mul_nonneg (by decide : (0 : ℤ) ≤ 2 * 1)
    (Int.ediv_nonneg (by positivity) (by positivity) :
      (0 : ℤ) ≤ (2 * B.q₀ * B_in + B.P.q 0 * p ^ e * (1 + d * B.P.secretBd)) / (2 * B.P.q 0)),
    mul_pos (Nat.cast_pos.mpr hq₀) (by positivity : (0 : ℤ) < 1 + d * B.P.secretBd)]

/-! ### 2. Key Generation, Scheme, and Ideal Simulator -/

/-- Key generation for bootstrapped BGV: composes `BGV.bgvLeveledKeyGen` with
`BGV.bgvBootstrapKeyLaw` at top modulus `B.P.q L` and extended plaintext modulus `p ^ (e + B.r)`. -/
@[expose] noncomputable def bgvBootstrapKeyGen {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) :
    PMF (KeyPair (BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (Negacyclic ℤ d)) :=
  letI : NeZero (B.P.q L) := ⟨B.P.q_ne_zero le_rfl⟩
  (bgvLeveledKeyGen B.P auts secretLaw rlkErrLaw autErrLaw).bind fun kp =>
    (bgvBootstrapKeyLaw (B.P.q L) p e B.r B.bBoot B.ksLenBoot kp.sk kp.sk
      rlkBootErrLaw bkErrLaw).map fun keys =>
      ⟨⟨kp.pk, keys.1, keys.2⟩, kp.sk⟩

/-- Plaintext semantics for `bgvBootstrapScheme`: delegates `.leveled op` to
`BGV.bgvLeveledEvalPlain` and applies `bgvBootstrapStepMeta` to `.bootstrap`. -/
@[expose] def bgvBootstrapEvalPlain {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (op : BootstrapOp m) (xs : List (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))) :
    Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d) :=
  match op with
  | .leveled o => bgvLeveledEvalPlain B.P auts o xs
  | .bootstrap =>
      (xs.mapM (bgvEffMsg B.P)).bind fun ys =>
        match ys with
        | [y] => (bgvBootstrapStepMeta B y.1).map (·, y.2)
        | _ => none

/-- Ciphertext evaluation for `bgvBootstrapScheme`: delegates `.leveled op` directly to
`BGV.bgvLeveledEvalCt` and refreshes level-`0` ciphertexts via `BGV.bgvBootstrap` on
`.bootstrap`. -/
@[expose] noncomputable def bgvBootstrapEvalCt {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot)
    (op : BootstrapOp m) (cs : List (Option (LeveledCt d L B.P.q))) :
    Option (LeveledCt d L B.P.q) :=
  match op with
  | .leveled o => bgvLeveledEvalCt B.P auts pk.leveled o cs
  | .bootstrap =>
      match cs with
      | [some c] =>
          (bgvBootstrapStepMeta B c.info).bind fun u' =>
            if h0 : c.info.level.val = 0 then
              if hL : u'.level.val = L then
                some ⟨u', hL.symm ▸ bgvBootstrap (q₀ := B.q₀) p e B.r B.bBoot B.ksLenBoot
                  pk.rlkBoot pk.bk (h0 ▸ c.ct)⟩
              else none
            else none
      | _ => none

/-- Budget-gated self-bootstrapped BGV `ApproxHEScheme` reusing `BGV.bgvLeveledScheme` for
encryption and exact decryption. -/
@[expose] noncomputable def bgvBootstrapScheme {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))
      (Option (LeveledCt d L B.P.q))
      (BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (Negacyclic ℤ d)
      (BootstrapOp m) (Option (Negacyclic (ZMod (p ^ e)) d)) where
  keyGen := bgvBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw
  enc pk s x :=
    (bgvLeveledScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).enc pk.leveled s x
  evalPlain := bgvBootstrapEvalPlain B auts
  evalCt := bgvBootstrapEvalCt B auts
  dec := (bgvLeveledScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).dec

/-- Deterministic plaintext-only `ProbComp` decryption simulator for `bgvBootstrapScheme`. -/
@[expose] def bgvBootstrapIdealDecComp {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (pk : BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot)
    (x : Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d)) :
    ProbComp (Option (Negacyclic (ZMod (p ^ e)) d)) :=
  bgvLeveledIdealDecComp B.P pk.leveled x

/-! ### 3. Invariants and Preservation Across Leveled Ops and Bootstrapping -/

/-- Well-formedness of bootstrapped BGV evaluation keys, extending `BGV.ValidEvalKeys` with
`B.r ≠ 0`-guarded validity of `rlkBoot` and `bk`. -/
@[expose] def ValidBootstrapEvalKeys {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (s : Negacyclic ℤ d) : Prop :=
  ValidEvalKeys B.P auts pk.leveled s ∧
  (B.r ≠ 0 → ∃ e_r : Fin B.ksLenBoot → Negacyclic ℤ d,
    IsKSK B.bBoot (castPoly (q := B.P.q L) s) ((castPoly (q := B.P.q L) s) ^ 2)
      pk.rlkBoot (fun j => (p ^ (e + B.r) : ℤ) • e_r j) ∧
    ∀ j i, |(e_r j).coeffs i| ≤ (B.bootRlkBd : ℤ)) ∧
  (B.r ≠ 0 → ∃ e_b : Fin d → Negacyclic ℤ d,
    (∀ j, (pk.bk j).phase (castPoly (q := B.P.q L) s) =
      castPoly (centerLiftPoly ((s.coeffs j : ZMod (p ^ (e + B.r))) •
        (1 : Negacyclic (ZMod (p ^ (e + B.r))) d)) + (p ^ (e + B.r) : ℤ) • e_b j)) ∧
    ∀ j i, |(e_b j).coeffs i| ≤ (B.bkBd : ℤ))

/-- `IND-CPA^D` state invariant for `bgvBootstrapScheme`, reusing `BGV.ValidPair`. -/
@[expose] def ValidBootstrapState {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (s : Negacyclic ℤ d) (b : Bool)
    (st : INDCPADState (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))
      (Option (LeveledCt d L B.P.q))) : Prop :=
  ValidBootstrapEvalKeys B auts pk s ∧
    ∀ entry ∈ st.entries, ValidPair B.P s (if b then entry.msg1 else entry.msg0) entry.ct

private theorem validBootstrapEvalKeys_of_keyGen {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {secretLaw rlkErrLaw : PMF (Negacyclic ℤ d)} {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    {rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d)}
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (B.P.secretBd : ℤ))
    (hrlk : ∀ e_r ∈ rlkErrLaw.support, ∀ i : Fin d, |e_r.coeffs i| ≤ (B.P.kskBd : ℤ))
    (haut : ∀ j, ∀ e_a ∈ (autErrLaw j).support, ∀ i : Fin d, |e_a.coeffs i| ≤ (B.P.kskBd : ℤ))
    (hbootRlk : B.r ≠ 0 →
      ∀ e_r ∈ rlkBootErrLaw.support, ∀ i : Fin d, |e_r.coeffs i| ≤ (B.bootRlkBd : ℤ))
    (hbk : B.r ≠ 0 → ∀ e_b ∈ bkErrLaw.support, ∀ i : Fin d, |e_b.coeffs i| ≤ (B.bkBd : ℤ))
    {kp : KeyPair (BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (Negacyclic ℤ d)}
    (hkp : kp ∈ (bgvBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw
      rlkBootErrLaw bkErrLaw).support) :
    ValidBootstrapEvalKeys B auts kp.pk kp.sk := by
  let : NeZero (B.P.q L) := ⟨B.P.q_ne_zero le_rfl⟩
  unfold bgvBootstrapKeyGen at hkp
  obtain ⟨kpL, hkpL, hkeys⟩ := (PMF.mem_support_bind_iff _ _ _).mp hkp
  obtain ⟨keys, hkeys_m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  have hrlk_eq : (rlkBootErrLaw.map (castPoly (q := B.P.q L))).map
      ((p ^ (e + B.r) : ZMod (B.P.q L)) • ·) =
      (rlkBootErrLaw.map (((p ^ (e + B.r) : ℕ) : ℤ) • ·)).map (castPoly (q := B.P.q L)) := by
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (fun f => rlkBootErrLaw.map f) (funext fun x => by
      dsimp only [Function.comp_def]
      rw [← Nat.cast_pow, ← castPoly_smul_nat])
  unfold bgvBootstrapKeyLaw at hkeys_m
  obtain ⟨rlkB, hrlkB_m, hkeys_m⟩ := (PMF.mem_support_bind_iff _ _ _).mp hkeys_m
  obtain ⟨bk, hbk_m, hkeys_eq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hkeys_m
  rw [show (pure (rlkB, bk) : PMF _) = PMF.pure (rlkB, bk) from rfl,
    PMF.mem_support_pure_iff] at hkeys_eq
  rw [hrlk_eq] at hrlkB_m
  rw [Probability.PMF.mem_support_pi_iff] at hbk_m
  subst hkeys_eq
  refine ⟨validEvalKeys_of_keyGen B.P auts hs hrlk haut hkpL,
    fun hr => exists_tScaledKSK_of_mem_support (fun _ => hbootRlk hr) hrlkB_m, fun hr => ?_⟩
  have hpre (j : Fin d) : ∃ e_j ∈ bkErrLaw.support,
      (bk j).phase (castPoly kpL.sk) =
        castPoly (centerLiftPoly ((kpL.sk.coeffs j : ZMod (p ^ (e + B.r))) •
          (1 : Negacyclic (ZMod (p ^ (e + B.r))) d)) + (p ^ (e + B.r) : ℤ) • e_j) := by
    have hj := hbk_m j
    rw [encryptLaw_map_castPoly] at hj
    supp_cases hj with ⟨a, e_j, he_j, hct⟩
    exact ⟨e_j, he_j, by
      rw [hct]
      simpa only [Nat.cast_pow] using phase_encrypt (p ^ (e + B.r)) (castPoly kpL.sk) a e_j
        ((kpL.sk.coeffs j : ZMod (p ^ (e + B.r))) • (1 : Negacyclic (ZMod (p ^ (e + B.r))) d))⟩
  choose e_b he_m he_ph using hpre
  exact ⟨e_b, he_ph, fun j i => hbk hr (e_b j) (he_m j) i⟩

private theorem validBootstrapPair_eval_bootstrap {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {pk : BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot} {s : Negacyclic ℤ d}
    (hk : ValidBootstrapEvalKeys B auts pk s)
    {xs : List (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))}
    {cs : List (Option (LeveledCt d L B.P.q))}
    (hpair : List.Forall₂ (ValidPair B.P s) xs cs) :
    ValidPair B.P s (bgvBootstrapEvalPlain B auts .bootstrap xs)
      (bgvBootstrapEvalCt B auts pk .bootstrap cs) := by
  match hpair with
  | .nil => simp [bgvBootstrapEvalPlain, bgvBootstrapEvalCt, ValidPair, ValidTag, bgvEffMsg]
  | .cons (a := x) _ (.cons (a := x₂) (l₁ := xs') _ _) =>
    have hnone : bgvBootstrapEvalPlain B auts .bootstrap (x :: x₂ :: xs') = none := by
      cases ha : bgvEffMsg B.P x <;> cases hb : bgvEffMsg B.P x₂ <;>
        cases ht : List.mapM (bgvEffMsg B.P) xs' <;>
        simp [bgvBootstrapEvalPlain, List.mapM_cons, ha, hb, ht]
    simp only [hnone, bgvBootstrapEvalCt, ValidPair, ValidTag, bgvEffMsg]
    exact ⟨trivial, trivial⟩
  | .cons (a := x) (b := c) ⟨htag, hphx⟩ .nil =>
    cases hx_e : bgvEffMsg B.P x with
    | none =>
      cases c with
      | some _ => simp [ValidTag, hx_e] at htag
      | none =>
        simp only [bgvBootstrapEvalPlain, bgvBootstrapEvalCt, List.mapM_cons, hx_e,
          Option.bind_eq_bind, Option.bind_none, ValidPair, ValidTag]
        simp [bgvEffMsg]
    | some y =>
      cases c with
      | none => simp [ValidTag, hx_e] at htag
      | some lc =>
        simp only [ValidTag, hx_e] at htag hphx
        obtain ⟨⟨hinfo, _, _⟩, ⟨v_in, hph_in, hm_in, hv_in⟩⟩ := And.intro htag hphx
        simp only [bgvBootstrapEvalPlain, bgvBootstrapEvalCt, List.mapM_cons, List.mapM_nil,
          hx_e, Option.pure_def]
        cases hst : bgvBootstrapStepMeta B y.1 with
        | none => simp [hst, hinfo ▸ hst, ValidPair, ValidTag, bgvEffMsg]
        | some u' =>
          obtain ⟨h0, hm, hok, rfl⟩ := (bgvBootstrapStepMeta_some_iff B).mp hst
          have h0' : lc.info.level.val = 0 := congrArg (fun u => u.level.val) hinfo ▸ h0
          simp only [Option.bind_eq_bind, Option.bind_some, hst, hinfo ▸ hst, Option.map_some,
            h0', Fin.val_last, ↓reduceDIte]
          obtain ⟨hq₀, hr⟩ := q₀_pos_and_r_ne_zero_of_margin B hm
          obtain ⟨e_rlk, hrlk, he_rlk⟩ := hk.2.1 hr
          obtain ⟨e_bk, hbk, he_bk⟩ := hk.2.2 hr
          obtain ⟨v_out, hph_out, hm_out, hv_out⟩ := bgvBootstrap_phase_and_noise_le
            (B.P.hq_pos 0 (Nat.zero_le L)) hq₀ B.hp B.hq₀_mod (B.hcop hr) (B.hQ_decomp hr)
            s s hk.1.1 pk.rlkBoot e_rlk hrlk he_rlk pk.bk e_bk hbk he_bk
            (h0' ▸ lc.ct) v_in y.2 (cast_ct_phase h0' s lc.ct v_in hph_in) hm_in
            (by simpa only [congrArg TrackedMeta.noiseBd hinfo] using hv_in)
            (hmargin_of_linf hk.1.1 (of_decide_eq_true hm))
          have htop : bgvBudgetOk (B.P.q L) B.P.freshBd = true := bgvEffMsg_top_ok hx_e
          have hmin : bgvMinNoiseBd B.P (Fin.last L) ≤ B.bootOutBd := by
            simp [bgvMinNoiseBd, bgvMinNoiseSteps, BootstrapParams.bootOutBd]
          have hok' : bgvBudgetOk (B.P.q (Fin.last L).val) B.bootOutBd = true := by
            simpa only [Fin.val_last] using hok
          have heff : bgvEffMsg B.P (some (⟨Fin.last L, B.bootOutBd⟩, y.2)) =
              some (⟨Fin.last L, B.bootOutBd⟩, y.2) := by
            simp only [bgvEffMsg, Option.bind_some,
              bgvEffMeta_eq_self B.P (u := ⟨Fin.last L, B.bootOutBd⟩) htop hmin hok',
              Option.map_some]
          refine ⟨?_, heff.symm ▸ ⟨v_out, hph_out, hm_out, fun k => (hv_out k).trans
            (Int.ofNat_le.mpr (le_max_right _ _))⟩⟩
          simp only [ValidTag, heff]
          exact ⟨trivial, hmin, hok'⟩

/-- Every operation in `BootstrapOp m` (all leveled operations and `.bootstrap`) preserves
`BGV.ValidPair` under `ValidBootstrapEvalKeys`. -/
theorem validBootstrapPair_eval {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {pk : BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot} {s : Negacyclic ℤ d}
    (hk : ValidBootstrapEvalKeys B auts pk s) (op : BootstrapOp m)
    {xs : List (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))}
    {cs : List (Option (LeveledCt d L B.P.q))}
    (hpair : List.Forall₂ (ValidPair B.P s) xs cs) :
    ValidPair B.P s (bgvBootstrapEvalPlain B auts op xs) (bgvBootstrapEvalCt B auts pk op cs) := by
  cases op with
  | leveled o => exact validPair_eval B.P auts hk.1 o hpair
  | bootstrap => exact validBootstrapPair_eval_bootstrap B auts hk hpair

/-! ### 4. Zero-Slack Unbounded-Depth IND-CPA^D = IND-CPA Equivalence -/

private theorem bgvBootstrap_all_none_of_top_bad {d L p e m : ℕ} (B : BootstrapParams d L p e)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (hbad : bgvBudgetOk (B.P.q L) B.P.freshBd = false) :
    (∀ x : Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d), bgvEffMsg B.P x = none) ∧
    (∀ pk s x ct, ct ∈ ((bgvBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
      rlkBootErrLaw bkErrLaw).enc pk s x).support → ct = none) ∧
    (∀ pk op cs, (∀ c ∈ cs, c = none) → bgvBootstrapEvalCt B auts pk op cs = none) := by
  obtain ⟨heff, henc, heval⟩ :=
    bgvLeveled_all_none_of_top_bad B.P auts secretLaw errLaw rlkErrLaw autErrLaw hbad
  refine ⟨heff, fun pk s x ct hct => henc pk.leveled s x ct hct, fun pk op cs hcs => ?_⟩
  cases op with
  | leveled o => exact heval pk.leveled o cs hcs
  | bootstrap =>
    cases cs with
    | nil => rfl
    | cons c _ =>
      have hc : c = none := hcs c (by simp)
      subst hc
      rfl

/-- Zero-slack (`δ = 0`) `INDCPADSmudgingContract` for `bgvBootstrapScheme`. -/
theorem bgvBootstrap_indCPADSmudgingContract {d L p e m freshErrBd : ℕ}
    (B : BootstrapParams d L p e) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (hfresh : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      p ^ e / 2 + p ^ e * freshErrBd ≤ B.P.freshBd)
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (B.P.secretBd : ℤ))
    (herr : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      ∀ e_in ∈ errLaw.support, ∀ i : Fin d, |e_in.coeffs i| ≤ (freshErrBd : ℤ))
    (hrlk : ∀ e_r ∈ rlkErrLaw.support, ∀ i : Fin d, |e_r.coeffs i| ≤ (B.P.kskBd : ℤ))
    (haut : ∀ j, ∀ e_a ∈ (autErrLaw j).support, ∀ i : Fin d, |e_a.coeffs i| ≤ (B.P.kskBd : ℤ))
    (hbootRlk : B.r ≠ 0 →
      ∀ e_r ∈ rlkBootErrLaw.support, ∀ i : Fin d, |e_r.coeffs i| ≤ (B.bootRlkBd : ℤ))
    (hbk : B.r ≠ 0 → ∀ e_b ∈ bkErrLaw.support, ∀ i : Fin d, |e_b.coeffs i| ≤ (B.bkBd : ℤ)) :
    INDCPADSmudgingContract
      (bgvBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw)
      (fun pk x => (bgvBootstrapIdealDecComp B pk x).eval) (ValidBootstrapState B auts) 0 :=
  { init := fun _ _ hkp =>
      ⟨validBootstrapEvalKeys_of_keyGen B auts hs hrlk haut hbootRlk hbk hkp,
        fun _ h => by cases h⟩
    enc := fun _ kp _ _ _ _ _ hst hct => ⟨hst.1, fun entry he =>
      (List.mem_append.mp he).elim (hst.2 entry) fun h =>
        (List.mem_singleton.mp h) ▸ validPair_enc B.P auts
          (secretLaw := secretLaw) (rlkErrLaw := rlkErrLaw) (autErrLaw := autErrLaw)
          hfresh (fun _ => hst.1.1.1) herr kp.pk.leveled _ hct⟩
    eval := fun b _ _ _ op _ _ hst hmap => ⟨hst.1, fun entry he =>
      (List.mem_append.mp he).elim (hst.2 entry) fun h => by
        rw [List.mem_singleton.mp h]
        have hres := validBootstrapPair_eval B auts hst.1 op (forall₂_of_mapM_entries hst.2 hmap)
        cases b <;> simpa [bgvBootstrapScheme] using hres⟩
    dec := fun _ _ _ _ _ entry hst hget heq => by
      have hp := hst.2 entry (List.mem_of_getElem? hget)
      rw [heq, ite_self] at hp
      rcases heff : bgvEffMsg B.P entry.msg1 with _ | _
      · rcases hct : entry.ct with _ | _
        · simp [bgvBootstrapScheme, bgvLeveledScheme, bgvBootstrapIdealDecComp,
            bgvLeveledIdealDecComp, heff, heq, CloseTo.refl]
        · exact False.elim (by simpa [ValidTag, heff, hct] using hp.1)
      · dsimp only [bgvBootstrapScheme, bgvBootstrapIdealDecComp, bgvLeveledIdealDecComp]
        rw [bgvLeveled_dec_eq_some B.P auts _ _ _ _ hp heff]
        simp [heff, heq, CloseTo.refl] }

private theorem bgvBootstrap_outOfBudgetContract {d L p e m : ℕ}
    (B : BootstrapParams d L p e) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (hbad : bgvBudgetOk (B.P.q L) B.P.freshBd = false) :
    INDCPADSmudgingContract
      (bgvBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw)
      (fun pk x => (bgvBootstrapIdealDecComp B pk x).eval)
      (fun _ _ _ st => ∀ entry ∈ st.entries, entry.ct = none) 0 where
  init _ _ _ _ h := by simp at h
  enc _ kp _ _ _ _ _ hst hct entry he := (List.mem_append.mp he).elim (hst entry) fun h =>
    (List.mem_singleton.mp h) ▸ (bgvBootstrap_all_none_of_top_bad B auts secretLaw errLaw
      rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw hbad).2.1 kp.pk kp.sk _ _ hct
  eval _ kp _ _ op _ _ hst hmap entry he := (List.mem_append.mp he).elim (hst entry) fun h =>
    (List.mem_singleton.mp h) ▸ (bgvBootstrap_all_none_of_top_bad B auts secretLaw errLaw
      rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw hbad).2.2 kp.pk op _ fun _ hc =>
      let ⟨e', he', hc'⟩ := List.mem_map.mp hc
      hc' ▸ hst e' (mem_of_mapM_getElem? hmap e' he')
  dec _ _ _ _ _ entry hst hget _ := by
    have hnone := hst entry (List.mem_of_getElem? hget)
    have heff := (bgvBootstrap_all_none_of_top_bad B auts secretLaw errLaw rlkErrLaw autErrLaw
      rlkBootErrLaw bkErrLaw hbad).1
    simp [bgvBootstrapScheme, bgvLeveledScheme, bgvBootstrapIdealDecComp, bgvLeveledIdealDecComp,
      hnone, heff, CloseTo.refl]

/-- Exact unbounded-depth zero-slack `IND-CPA^D = IND-CPA` game equivalence for
`bgvBootstrapScheme`: for every (even unbounded) adversary `A` and challenge bit `b`, the real
`IND-CPA^D` game equals the passive `IND-CPA` game of `toPassiveAdversary` identically. -/
theorem indCPADRealGame_bgvBootstrap_eq_indCPAGame {d L p e m freshErrBd : ℕ}
    (B : BootstrapParams d L p e) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (hb : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      BootstrapLawBounds B freshErrBd secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw)
    (b : Bool)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))
      (Option (LeveledCt d L B.P.q))
      (BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (BootstrapOp m)
      (Option (Negacyclic (ZMod (p ^ e)) d))) :
    let S := bgvBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain (bgvBootstrapIdealDecComp B) A) := by
  intro S
  have hsim : indCPADRealGame S b A =
      indCPADSimGame S (fun pk x => (bgvBootstrapIdealDecComp B pk x).eval) b A := by
    by_cases hok : bgvBudgetOk (B.P.q L) B.P.freshBd = true
    · have hbd := hb hok
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bgvBootstrap_indCPADSmudgingContract B auts secretLaw errLaw rlkErrLaw autErrLaw
          rlkBootErrLaw bkErrLaw (fun _ => hbd.leveled.fresh_phase_le) hbd.leveled.secret_le
          (fun _ => hbd.leveled.err_le) hbd.leveled.rlk_le hbd.leveled.aut_le hbd.bootRlk_le
          hbd.bk_le) A
    · exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bgvBootstrap_outOfBudgetContract B auts secretLaw errLaw rlkErrLaw autErrLaw
          rlkBootErrLaw bkErrLaw (Bool.eq_false_iff.mpr hok)) A
  exact hsim.trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S (bgvBootstrapIdealDecComp B) b A)

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bgvBootstrapScheme`. -/
theorem indCPADAdvantage_bgvBootstrap_eq_indCPAAdvantage {d L p e m freshErrBd : ℕ}
    (B : BootstrapParams d L p e) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (hb : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      BootstrapLawBounds B freshErrBd secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))
      (Option (LeveledCt d L B.P.q))
      (BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (BootstrapOp m)
      (Option (Negacyclic (ZMod (p ^ e)) d))) :
    let S := bgvBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bgvBootstrapIdealDecComp B) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bgvBootstrap_eq_indCPAGame B auts secretLaw errLaw rlkErrLaw autErrLaw
      rlkBootErrLaw bkErrLaw hb _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bgvBootstrapScheme`. -/
theorem indCPADGuessGame_bgvBootstrap_eq_indCPAGuessGame {d L p e m freshErrBd : ℕ}
    (B : BootstrapParams d L p e) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (hb : bgvBudgetOk (B.P.q L) B.P.freshBd = true →
      BootstrapLawBounds B freshErrBd secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw)
    (A : INDCPADAdversary (Option (TrackedMeta L × Negacyclic (ZMod (p ^ e)) d))
      (Option (LeveledCt d L B.P.q))
      (BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (BootstrapOp m)
      (Option (Negacyclic (ZMod (p ^ e)) d))) :
    let S := bgvBootstrapScheme B auts secretLaw errLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S (toPassiveAdversary S.evalPlain (bgvBootstrapIdealDecComp B) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bgvBootstrap_eq_indCPAGame B auts secretLaw errLaw rlkErrLaw autErrLaw
    rlkBootErrLaw bkErrLaw hb]

/-! ### 5. Necessity: Exact `Adv = 1` Unguarded Bootstrapped BGV Attack -/

/-- Unguarded bootstrapped BGV `ApproxHEScheme`: extends `BGV.bgvUnguardedScheme` with
`.bootstrap` and bootstrapping key generation while omitting the noise-budget gate (returning
`⟨Fin.last L, ⟨0, 0⟩⟩` / `0` on invalid `.bootstrap` level or arity). -/
@[expose] noncomputable def bgvBootstrapUnguardedScheme {d L p e m : ℕ}
    (B : BootstrapParams d L p e) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic (ZMod (p ^ e)) d) (Σ ℓ : Fin (L + 1), Ciphertext d (B.P.q ℓ.val))
      (BootstrapEvalKeys d L B.P.q B.P.ksLen m B.ksLenBoot) (Negacyclic ℤ d)
      (BootstrapOp m) (Negacyclic (ZMod (p ^ e)) d) where
  keyGen := bgvBootstrapKeyGen B auts secretLaw rlkErrLaw autErrLaw rlkBootErrLaw bkErrLaw
  enc pk s msg :=
    (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).enc pk.leveled s msg
  evalPlain op xs :=
    match op with
    | .leveled o =>
        (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).evalPlain o xs
    | .bootstrap =>
        match xs with
        | [x] => x
        | _ => 0
  evalCt pk op cs :=
    match op with
    | .leveled o =>
        (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).evalCt pk.leveled o cs
    | .bootstrap =>
        match cs with
        | [⟨ℓ, c⟩] =>
            if h0 : ℓ.val = 0 then
              ⟨Fin.last L, bgvBootstrap (q₀ := B.q₀) p e B.r B.bBoot B.ksLenBoot
                pk.rlkBoot pk.bk (h0 ▸ c)⟩
            else ⟨Fin.last L, ⟨0, 0⟩⟩
        | _ => ⟨Fin.last L, ⟨0, 0⟩⟩
  dec := (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw).dec

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for `bgvBootstrapUnguardedScheme`
at `p = 2, e = 1`, mirroring `BGV.bgvAddWrapAttackAdv` on `.leveled .add`. -/
@[expose] def bgvBootstrapAddWrapAttackAdv {d L m ksLenBoot : ℕ} {q ksLen : ℕ → ℕ}
    (hd : 0 < d) :
    INDCPADAdversary (Negacyclic (ZMod 2) d) (Σ ℓ : Fin (L + 1), Ciphertext d (q ℓ.val))
      (BootstrapEvalKeys d L q ksLen m ksLenBoot) (BootstrapOp m) (Negacyclic (ZMod 2) d) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod 2) d) 1)
    let _ ← ProbOracleComp.query (INDCPADQuery.eval (.leveled .add : BootstrapOp m) [0, 0])
    let y ← ProbOracleComp.query (INDCPADQuery.dec 1)
    return match y with
      | some msg => decide (msg.coeffs ⟨0, hd⟩ ≠ 0)
      | none => false

/-- `bgvBootstrapAddWrapAttackAdv` makes at most `1` decryption query. -/
theorem decQueryBounded_bgvBootstrapAddWrapAttackAdv {d L m ksLenBoot : ℕ} {q ksLen : ℕ → ℕ}
    (hd : 0 < d) :
    DecQueryBounded
      (bgvBootstrapAddWrapAttackAdv (L := L) (m := m) (ksLenBoot := ksLenBoot)
        (q := q) (ksLen := ksLen) hd) 1 := by
  intro _
  unfold bgvBootstrapAddWrapAttackAdv
  exact (OracleComp.IsCostBounded.bind
    (ProbOracleComp.isCostBounded_query decQueryCost _) fun _ =>
    OracleComp.IsCostBounded.bind
      (ProbOracleComp.isCostBounded_query decQueryCost _) fun _ =>
    OracleComp.IsCostBounded.bind
      (ProbOracleComp.isCostBounded_query decQueryCost _) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp [decQueryCost])

/-- Necessity: removing the noise-budget gate breaks `IND-CPA^D` on `bgvBootstrapUnguardedScheme`
with exact advantage `1` in `1` decryption query, by reduction to
`BGV.indCPADAdvantage_bgvUnguarded_eq_one`. -/
theorem indCPADAdvantage_bgvBootstrapUnguarded_eq_one {d L m : ℕ} (hd : 0 < d)
    (B : BootstrapParams d L 2 1) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ d))
    (he : ∀ e_in ∈ errLaw.support,
      (((4 * e_in.coeffs ⟨0, hd⟩ : ℤ) : ZMod (B.P.q L)).valMinAbs : ZMod 2) = 0 ∧
      (((2 + 4 * e_in.coeffs ⟨0, hd⟩ : ℤ) : ZMod (B.P.q L)).valMinAbs : ZMod 2) = 1) :
    indCPADAdvantage
      (bgvBootstrapUnguardedScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        rlkBootErrLaw bkErrLaw)
      (bgvBootstrapAddWrapAttackAdv hd) = 1 := by
  have hgame (b : Bool) :
      indCPADRealGame (bgvBootstrapUnguardedScheme B auts secretLaw errLaw rlkErrLaw autErrLaw
        rlkBootErrLaw bkErrLaw) b (bgvBootstrapAddWrapAttackAdv hd) =
      indCPADRealGame (bgvUnguardedScheme B.P auts secretLaw errLaw rlkErrLaw autErrLaw) b
        (bgvAddWrapAttackAdv hd) := by
    unfold indCPADRealGame bgvBootstrapAddWrapAttackAdv bgvAddWrapAttackAdv
    simp only [bgvBootstrapUnguardedScheme, bgvBootstrapKeyGen, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, indCPADOracle, PMF.map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun kp => ?_)
    exact PMF.bind_const _ _
  rw [indCPADAdvantage, hgame false, hgame true]
  exact indCPADAdvantage_bgvUnguarded_eq_one hd B.P auts secretLaw errLaw rlkErrLaw autErrLaw he

/-! ### 6. Closed Non-Degenerate Witnesses -/

private def witBootAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} :=
  fun _ => ⟨3, by decide, by decide⟩

private theorem pow_two_sub_one_bounds {k : ℕ} (hk : 2693 ≤ k) :
    let Q := 2 ^ k - 1
    129 ≤ Q ∧ Q % 2 = 1 ∧ Nat.Coprime 2 Q ∧ 2 ^ 2685 < Q ∧ 2 ^ 2693 ≤ 2 * Q := by
  intro Q
  have h1 : 2 ^ 2693 ≤ 2 ^ k := pow_le_pow_right₀ (by decide) hk
  have h2 : 2 ^ 2686 ≤ 2 ^ 2693 := pow_le_pow_right₀ (by decide) (by decide)
  have h3 : 130 ≤ 2 ^ 2685 :=
    (by decide : 130 ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by decide) (by decide : 8 ≤ 2685))
  have h4 : 2 ^ 2686 = 2 * 2 ^ 2685 := by rw [show (2686 : ℕ) = 2685 + 1 from rfl, pow_succ']
  have hmul : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  refine ⟨by omega, by omega, Nat.coprime_two_left.mpr ⟨2 ^ (k - 1) - 1, by omega⟩,
    by omega, by omega⟩

private def witBootLeveledOf (Q : ℕ) (hQ_ge : 129 ≤ Q) (hQ_odd : Q % 2 = 1)
    (hQ_le : Q ≤ 2 ^ (170 * 16)) : LeveledParams 2 (2 ^ 1) 1 where
  q := fun ℓ => if ℓ = 0 then 129 else Q
  b := fun _ => 16
  ksLen := fun ℓ => if ℓ = 0 then 1 else 170
  freshBd := 3
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos := fun ℓ _ => by
    by_cases h : ℓ = 0
    · simp [h]
    · simp [h]
      omega
  hq_mono := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    exact hQ_ge
  hq_mod := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    change 129 % 2 = Q % 2
    omega
  hq_decomp := fun ℓ hℓ => by
    rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
    · change 129 ≤ 2 ^ (1 * 16)
      norm_num
    · change Q ≤ 2 ^ ((if 1 = 0 then 1 else 170) * 16)
      rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      exact hQ_le

private def witBootParamsOf (Q : ℕ) (hQ_ge : 129 ≤ Q) (hQ_odd : Q % 2 = 1)
    (hQ_cop : Nat.Coprime 2 Q) (hQ_le : Q ≤ 2 ^ (170 * 16)) : BootstrapParams 2 1 2 1 where
  P := witBootLeveledOf Q hQ_ge hQ_odd hQ_le
  r := 3
  q₀ := 17
  bBoot := 16
  ksLenBoot := 170
  bootRlkBd := 1
  bkBd := 1
  hp := Nat.prime_two
  hq₀_mod := by
    change 17 % 2 ^ 1 = 129 % 2 ^ 1
    decide
  hcop := fun _ => hQ_cop
  hQ_decomp := fun _ => hQ_le

private theorem witBoot_noise_le :
    bgvBootstrapNoise 2 2 1 3 16 170 1 1 17 ≤ 2 ^ 2324 := by
  have hKT : ∀ T, T / 2 ≤ 8 → 16 * 170 * 2 * (2 ^ 16 - 1) * 1 + T / 2 ≤ 2 ^ 29 := fun _ hT =>
    (Nat.add_le_add (by decide : _ ≤ 2 ^ 29 - 8) hT).trans (by norm_num)
  have h1 := bgvHornerNoise_div_two_lt_pow (d := 2) (T := 8) (T_max := 16) (b := 16) (ksLen := 170)
    (kskBd := 1) (m := 95) (a := 99) (n := 6) (k := 579) (kT := 2) (kd := 1) (kKT := 29)
    (by decide) (by decide) (hKT 8 (by decide)) (by decide)
    (show (392 + bgvHornerNoise 2 16 16 16 170 1 392 8) / 2 < 2 ^ 95 by norm_num [bgvHornerNoise])
    (by decide) (by decide)
  have h2 := bgvHornerNoise_div_two_lt_pow (d := 2) (T := 4) (T_max := 16) (b := 16) (ksLen := 170)
    (kskBd := 1) (m := 579) (a := 582) (n := 4) (k := 2322) (kT := 1) (kd := 1) (kKT := 29)
    (by decide) (by decide) (hKT 4 (by decide)) (by decide) h1 (by decide) (by decide)
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add ((by decide : 49 ≤ 2 ^ 6).trans
    (pow_le_pow_right₀ (by decide) (by decide : 6 ≤ 2322))) h2.le)).trans_eq
    (by rw [← two_mul, ← mul_assoc, show 2 * 2 = 2 ^ 2 by decide, ← pow_add])

private theorem witBoot_modSwitch_le_four {Q B_in : ℕ} (hQ_pos : 0 < Q)
    (hQ_mul : 2 ^ 2693 ≤ 2 * Q) (hB : B_in ≤ 2 ^ 2324) :
    modSwitchNoiseBound 2 2 Q 129 1 B_in ≤ 4 := by
  have hB' : 2 * 129 * B_in ≤ 2 * Q := ((Nat.mul_le_mul_left (2 * 129) hB).trans
    ((Nat.mul_le_mul_right _ (by decide : 2 * 129 ≤ 2 ^ 9)).trans_eq (by rw [← pow_add]))).trans
    ((pow_le_pow_right₀ (by decide) (by decide : 9 + 2324 ≤ 2693)).trans hQ_mul)
  exact (Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos (by decide) hQ_pos)).mpr (by omega)

private theorem witBoot_margin_le_four {Q : ℕ} (hQ_ge : 129 ≤ Q) (hQ_odd : Q % 2 = 1)
    (hQ_cop : Nat.Coprime 2 Q) (hQ_le : Q ≤ 2 ^ (170 * 16)) {B_in : ℕ} (hB : B_in ≤ 4) :
    bgvBootMarginOk (witBootParamsOf Q hQ_ge hQ_odd hQ_cop hQ_le) B_in = true := by
  simp only [bgvBootMarginOk, decide_eq_true_eq]
  change 2 * (8 : ℤ) * ((2 * 17 * (B_in : ℤ) + 129 * 2 * (1 + 2 * 1)) / (2 * 129)) +
    17 * (1 + 2 * 1) ≤ 2 * 17 * ((8 - 1) / 2 : ℕ)
  omega

private theorem witBoot_min0 {Q : ℕ} (hQ_ge : 129 ≤ Q) (hQ_odd : Q % 2 = 1)
    (hQ_cop : Nat.Coprime 2 Q) (hQ_le : Q ≤ 2 ^ (170 * 16)) :
    bgvMinNoiseBd (witBootParamsOf Q hQ_ge hQ_odd hQ_cop hQ_le).P 0 = 3 := by
  have h4 : 4 ≤ modSwitchNoiseBound 2 2 Q 129 1 3 :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  simp [bgvMinNoiseBd, bgvMinNoiseSteps, witBootParamsOf, witBootLeveledOf,
    decide_eq_false (by omega : ¬ modSwitchNoiseBound 2 2 Q 129 1 3 < 3)]

private theorem witQ_le : 2 ^ 2720 - 1 ≤ 2 ^ (170 * 16) := by
  rw [show 170 * 16 = 2720 from rfl]
  exact Nat.sub_le _ _

private theorem pure_bd {d : ℕ} {v : Negacyclic ℤ d} {b : ℤ}
    (hv : ∀ i, |v.coeffs i| ≤ b) : ∀ x ∈ (PMF.pure v).support, ∀ i, |x.coeffs i| ≤ b := by
  intro x hx
  supp_cases hx
  exact hv

private def witBootS : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
private def witBootE0 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
private def witBootEr : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 1]
private def witBootM : Negacyclic (ZMod (2 ^ 1)) 2 := Negacyclic.ofCoeffs ![1, 1]

private theorem witBoot_depth4_ok (Q : ℕ) (hge : 129 ≤ Q) (hodd : Q % 2 = 1)
    (hcop : Nat.Coprime 2 Q) (hgt : 2 ^ 2685 < Q) (hmul : 2 ^ 2693 ≤ 2 * Q)
    (hle : Q ≤ 2 ^ (170 * 16)) :
    let B := witBootParamsOf Q hge hodd hcop hle
    let u0 : TrackedMeta 1 := ⟨Fin.last 1, 3⟩
    let S := bgvBootstrapScheme B witBootAuts (PMF.pure witBootS) (PMF.pure witBootE0)
      (PMF.pure witBootEr) (fun _ => PMF.pure witBootEr) (PMF.pure witBootEr) (PMF.pure witBootEr)
    let x4 := S.evalPlain .bootstrap [S.evalPlain (.leveled .modSwitch)
      [S.evalPlain .bootstrap [S.evalPlain (.leveled .modSwitch) [some (u0, witBootM)]]]]
    witBootM ≠ 0 ∧ x4 = some (⟨Fin.last 1, B.bootOutBd⟩, witBootM) ∧
      ∀ kp ∈ S.keyGen.support, ∀ c0 ∈ (S.enc kp.pk kp.sk (some (u0, witBootM))).support,
        S.dec kp.sk (S.evalCt kp.pk .bootstrap [S.evalCt kp.pk (.leveled .modSwitch)
          [S.evalCt kp.pk .bootstrap [S.evalCt kp.pk (.leveled .modSwitch) [c0]]]]) =
          PMF.pure (some witBootM) := by
  intro B u0 S x4
  have hs := pure_bd (v := witBootS) (b := 1) fun i => by fin_cases i <;> decide
  have he₀ := pure_bd (v := witBootE0) (b := 1) fun i => by fin_cases i <;> decide
  have her := pure_bd (v := witBootEr) (b := 1) fun i => by fin_cases i <;> decide
  have hok_q {n : ℕ} (hn : n ≤ 2 ^ 2324) : bgvBudgetOk Q n = true := decide_eq_true (lt_of_le_of_lt
    (((Nat.mul_le_mul_left 2 hn).trans_eq (by rw [← pow_succ'])).trans
      (pow_le_pow_right₀ (by decide) (by decide : 2325 ≤ 2685))) hgt)
  have h3_le : 3 ≤ 2 ^ 2324 :=
    (by decide : 3 ≤ 2 ^ 2).trans (pow_le_pow_right₀ (by decide) (by decide : 2 ≤ 2324))
  have hout_le : B.bootOutBd ≤ 2 ^ 2324 := max_le h3_le witBoot_noise_le
  have heff_eq (ℓ : Fin 2) {n : ℕ} (h1 : bgvMinNoiseBd B.P ℓ ≤ n)
      (h2 : bgvBudgetOk (B.P.q ℓ.val) n = true) :
      bgvEffMsg B.P (some (⟨ℓ, n⟩, witBootM)) = some (⟨ℓ, n⟩, witBootM) := by
    simp [bgvEffMsg, bgvEffMeta_eq_self B.P (hok_q h3_le) (u := ⟨ℓ, n⟩) h1 h2]
  have hcyc {n : ℕ} (hn3 : 3 ≤ n) (hn : n ≤ 2 ^ 2324) :
      S.evalPlain .bootstrap [S.evalPlain (.leveled .modSwitch)
        [some (⟨Fin.last 1, n⟩, witBootM)]] = some (⟨Fin.last 1, B.bootOutBd⟩, witBootM) := by
    let b0 := modSwitchNoiseBound 2 2 Q 129 1 n
    have hb0_ge : 3 ≤ b0 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hb0_le4 : b0 ≤ 4 := witBoot_modSwitch_le_four (by omega) hmul hn
    have hb0_ok : bgvBudgetOk 129 b0 = true := decide_eq_true (by omega)
    have hsw : S.evalPlain (.leveled .modSwitch) [some (⟨Fin.last 1, n⟩, witBootM)] =
        some (⟨0, b0⟩, witBootM) := by
      simp only [S, bgvBootstrapScheme, bgvBootstrapEvalPlain, bgvLeveledEvalPlain, List.mapM_cons,
        List.mapM_nil, heff_eq (Fin.last 1) hn3 (hok_q hn), Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, List.map_cons, List.map_nil, bgvStepMeta, bgvRawStepMeta,
        show (0 : ℕ) < (Fin.last 1).val by decide, ↓reduceDIte,
        show bgvBudgetOk (B.P.q (↑(Fin.last 1) - 1)) (modSwitchNoiseBound 2 (2 ^ 1)
          (B.P.q ↑(Fin.last 1)) (B.P.q (↑(Fin.last 1) - 1)) B.P.secretBd n) = true from hb0_ok,
        ↓reduceIte, Option.map_some]
      rfl
    rw [hsw]
    have hbt : bgvBootstrapStepMeta B ⟨(0 : Fin 2), b0⟩ = some ⟨Fin.last 1, B.bootOutBd⟩ :=
      ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
        ⟨rfl, witBoot_margin_le_four hge hodd hcop hle hb0_le4⟩, hok_q hout_le⟩)
    simp [S, bgvBootstrapScheme, bgvBootstrapEvalPlain,
      heff_eq 0 (witBoot_min0 hge hodd hcop hle ▸ hb0_ge) hb0_ok, hbt]
  have hx4 : x4 = some (⟨Fin.last 1, B.bootOutBd⟩, witBootM) :=
    (congrArg (fun z => S.evalPlain .bootstrap [S.evalPlain (.leveled .modSwitch) [z]])
      (hcyc le_rfl h3_le)).trans (hcyc (le_max_left _ _) hout_le)
  refine ⟨by decide, hx4, fun kp hkp c0 hc0 => ?_⟩
  have hk := validBootstrapEvalKeys_of_keyGen B witBootAuts hs her (fun _ => her) (fun _ => her)
    (fun _ => her) hkp
  have hp0 := validPair_enc B.P witBootAuts (freshErrBd := 1) (secretLaw := PMF.pure witBootS)
    (rlkErrLaw := PMF.pure witBootEr) (autErrLaw := fun _ => PMF.pure witBootEr)
    (fun _ => le_rfl) (fun _ => hk.1.1) (fun _ => he₀) kp.pk.leveled (some (u0, witBootM)) hc0
  have hp4 := validBootstrapPair_eval B witBootAuts hk .bootstrap
    (.cons (validBootstrapPair_eval B witBootAuts hk (.leveled .modSwitch)
      (.cons (validBootstrapPair_eval B witBootAuts hk .bootstrap
        (.cons (validBootstrapPair_eval B witBootAuts hk (.leveled .modSwitch)
          (.cons hp0 .nil)) .nil)) .nil)) .nil)
  exact bgvLeveled_dec_eq_some B.P witBootAuts (PMF.pure witBootS) (PMF.pure witBootE0)
    (PMF.pure witBootEr) (fun _ => PMF.pure witBootEr) (u := ⟨Fin.last 1, B.bootOutBd⟩) hp4
    ((congrArg (bgvEffMsg B.P) hx4).trans (heff_eq (Fin.last 1) (le_max_left 3 _) (hok_q hout_le)))

-- Witness 1a (Closed depth-4 > L = 1 bootstrapped cycle):
-- `d = 2`, `p = 2`, `e = 1`, `r = 3`, `L = 1`, `q 0 = 129`, `q₀ = 17`, `q 1 = 2 ^ 2720 - 1`,
-- `bBoot = 16`, `ksLenBoot = 170`, deterministic nonzero secret `s = ![1, -1]`, nonzero message
-- `m = ![1, 1]`, and deterministic nonzero fresh/key errors (`PMF.pure`); executes
-- `enc (1, bd 3) → modSwitch (0, bd ≤ 4) → bootstrap (1) → modSwitch (0, bd ≤ 4)`
-- `→ bootstrap (1) → dec = PMF.pure (some m)`.
private example :
    let h := pow_two_sub_one_bounds (k := 2720) (by decide)
    let B := witBootParamsOf (2 ^ 2720 - 1) h.1 h.2.1 h.2.2.1 witQ_le
    let u0 : TrackedMeta 1 := ⟨Fin.last 1, 3⟩
    let S := bgvBootstrapScheme B witBootAuts (PMF.pure witBootS) (PMF.pure witBootE0)
      (PMF.pure witBootEr) (fun _ => PMF.pure witBootEr) (PMF.pure witBootEr) (PMF.pure witBootEr)
    let x4 := S.evalPlain .bootstrap [S.evalPlain (.leveled .modSwitch)
      [S.evalPlain .bootstrap [S.evalPlain (.leveled .modSwitch) [some (u0, witBootM)]]]]
    witBootM ≠ 0 ∧ x4 = some (⟨Fin.last 1, B.bootOutBd⟩, witBootM) ∧
      ∀ kp ∈ S.keyGen.support, ∀ c0 ∈ (S.enc kp.pk kp.sk (some (u0, witBootM))).support,
        S.dec kp.sk (S.evalCt kp.pk .bootstrap [S.evalCt kp.pk (.leveled .modSwitch)
          [S.evalCt kp.pk .bootstrap [S.evalCt kp.pk (.leveled .modSwitch) [c0]]]]) =
          PMF.pure (some witBootM) := by
  intro h
  exact witBoot_depth4_ok (2 ^ 2720 - 1) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 witQ_le

-- Witness 1b (Exact zero-slack IND-CPA^D = IND-CPA on the same depth-4 scheme, with deterministic
-- nonzero `PMF.pure` secret/error laws witnessing satisfiability of `BootstrapLawBounds`).
private example :
    let h := pow_two_sub_one_bounds (k := 2720) (by decide)
    let B := witBootParamsOf (2 ^ 2720 - 1) h.1 h.2.1 h.2.2.1 witQ_le
    let S := bgvBootstrapScheme B witBootAuts (PMF.pure witBootS) (PMF.pure witBootE0)
      (PMF.pure witBootEr) (fun _ => PMF.pure witBootEr) (PMF.pure witBootEr) (PMF.pure witBootEr)
    ∀ A, indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bgvBootstrapIdealDecComp B) A) := by
  have hs := pure_bd (v := witBootS) (b := 1) fun i => by fin_cases i <;> decide
  have he₀ := pure_bd (v := witBootE0) (b := 1) fun i => by fin_cases i <;> decide
  have her := pure_bd (v := witBootEr) (b := 1) fun i => by fin_cases i <;> decide
  intro h B S A
  exact indCPADAdvantage_bgvBootstrap_eq_indCPAAdvantage B witBootAuts _ _ _ _ _ _
    (fun _ => ⟨⟨le_rfl, hs, he₀, her, fun _ => her⟩, fun _ => her, fun _ => her⟩) A

private def witOddParams : LeveledParams 2 (2 ^ 1) 1 where
  q := fun ℓ => if ℓ = 0 then 17 else 19
  b := fun _ => 5
  ksLen := fun _ => 1
  freshBd := 5
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos := fun ℓ _ => by by_cases h : ℓ = 0 <;> simp [h]
  hq_mono := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_mod := fun ℓ hℓ => by
    have : ℓ = 0 := by omega
    subst this
    decide
  hq_decomp := fun ℓ hℓ => by rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> decide

-- Witness 2 (Exact `Adv = 1` unguarded bootstrapped BGV attack): non-constant odd chain `q 0 = 17`,
-- `q 1 = 19` (`d = 2, p = 2, e = 1, r = 3`), uniform nonzero `±1` secret/key-error laws, fresh
-- error `![2, -1]` (clean fresh decryption), exact `indCPADAdvantage = 1` in `1` query.
private example :
    let B : BootstrapParams 2 1 2 1 :=
      { P := witOddParams, r := 3, q₀ := 17, bBoot := 5, ksLenBoot := 1, bootRlkBd := 1, bkBd := 1,
        hp := Nat.prime_two, hq₀_mod := by decide, hcop := fun _ => by decide,
        hQ_decomp := fun _ => by decide }
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let U := bgvBootstrapUnguardedScheme B witBootAuts sLaw (PMF.pure e₀) sLaw (fun _ => sLaw)
      sLaw sLaw
    (∀ s a m, decrypt 2 (castPoly (q := B.P.q 1) s) (encrypt 2 (castPoly s) a e₀ m) = m) ∧
      DecQueryBounded (bgvBootstrapAddWrapAttackAdv (d := 2) (L := 1) (m := 1) (ksLenBoot := 1)
        (q := B.P.q) (ksLen := B.P.ksLen) (by decide)) 1 ∧
      indCPADAdvantage U (bgvBootstrapAddWrapAttackAdv (by decide)) = 1 := by
  intro B sLaw e₀ U
  exact ⟨fun s a m => decrypt_encrypt (B_e := 2) (castPoly s) a e₀ m
      (fun i => by fin_cases i <;> decide) (by decide),
    decQueryBounded_bgvBootstrapAddWrapAttackAdv (by decide),
    indCPADAdvantage_bgvBootstrapUnguarded_eq_one (by decide) B witBootAuts sLaw (PMF.pure e₀) sLaw
      (fun _ => sLaw) sLaw sLaw fun e_in he => by
        rw [(PMF.mem_support_pure_iff _ _).mp he]
        exact ⟨by decide, by decide⟩⟩

-- Witness 3 (Boundaries): (a) `.bootstrap` rejects at level `≠ 0` on `B_lvl` (`17, 19`);
-- (b) `r = 0` rejects `.bootstrap` at level `0` and admits exact equality without `hcop`,
-- `hQ_decomp`, `bootRlk_le`, or `bk_le` (for arbitrary `rlkBootErrLaw`, `bkErrLaw`);
-- (c) `bgvBudgetOk (P.q L) P.freshBd = false` collapses `bgvEffMsg` and `enc` to `none` and
-- admits exact equality for arbitrary unbounded laws.
private example :
    let m : Negacyclic (ZMod (2 ^ 1)) 2 := Negacyclic.ofCoeffs ![1, 0]
    let B_r0 : BootstrapParams 2 1 2 1 :=
      { P := witOddParams, r := 0, q₀ := 17, bBoot := 0, ksLenBoot := 0, bootRlkBd := 0, bkBd := 0,
        hp := Nat.prime_two, hq₀_mod := by decide, hcop := fun h => absurd rfl h,
        hQ_decomp := fun h => absurd rfl h }
    let B_lvl : BootstrapParams 2 1 2 1 :=
      { P := witOddParams, r := 3, q₀ := 17, bBoot := 5, ksLenBoot := 1, bootRlkBd := 1, bkBd := 1,
        hp := Nat.prime_two, hq₀_mod := by decide, hcop := fun _ => by decide,
        hQ_decomp := fun _ => by decide }
    let P_bad : LeveledParams 1 (2 ^ 1) 0 :=
      { q := fun _ => 5, b := fun _ => 3, ksLen := fun _ => 1, freshBd := 3, kskBd := 1,
        secretBd := 1, ht := by decide, hq_pos := fun _ _ => by decide,
        hq_mono := fun _ h => by omega, hq_mod := fun _ h => by omega,
        hq_decomp := fun _ _ => by decide }
    let B_bad : BootstrapParams 1 0 2 1 :=
      { P := P_bad, r := 0, q₀ := 5, bBoot := 0, ksLenBoot := 0, bootRlkBd := 0, bkBd := 0,
        hp := Nat.prime_two, hq₀_mod := by decide, hcop := fun h => absurd rfl h,
        hQ_decomp := fun h => absurd rfl h }
    let auts1 : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 1} := fun _ => ⟨1, by decide, by decide⟩
    bgvBootstrapStepMeta B_lvl ⟨Fin.last 1, 5⟩ = none ∧
      bgvBootstrapStepMeta B_r0 ⟨0, 5⟩ = none ∧
      bgvBudgetOk (B_bad.P.q 0) B_bad.P.freshBd = false ∧
      bgvBootstrapEvalPlain B_lvl witBootAuts .bootstrap
        [some (⟨Fin.last 1, 5⟩, m)] = none ∧
      bgvBootstrapEvalPlain B_r0 witBootAuts .bootstrap [some (⟨0, 5⟩, m)] = none ∧
      (∀ (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ 2)) A,
        let S := bgvBootstrapScheme B_r0 witBootAuts (PMF.pure witBootS) (PMF.pure witBootE0)
          (PMF.pure witBootEr) (fun _ => PMF.pure witBootEr) rlkBootErrLaw bkErrLaw
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain (bgvBootstrapIdealDecComp B_r0) A)) ∧
      (∀ (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ 1))
        (autErrLaw : Fin 1 → PMF (Negacyclic ℤ 1))
        (rlkBootErrLaw bkErrLaw : PMF (Negacyclic ℤ 1)),
        let S := bgvBootstrapScheme B_bad auts1 secretLaw errLaw rlkErrLaw autErrLaw
          rlkBootErrLaw bkErrLaw
        (∀ x, bgvEffMsg B_bad.P x = none) ∧
          (∀ pk s x ct, ct ∈ (S.enc pk s x).support → ct = none) ∧
          ∀ A, indCPADAdvantage S A =
            indCPAAdvantage S
              (toPassiveAdversary S.evalPlain (bgvBootstrapIdealDecComp B_bad) A)) := by
  have hs := pure_bd (v := witBootS) (b := 1) fun i => by fin_cases i <;> decide
  have he₀ := pure_bd (v := witBootE0) (b := 1) fun i => by fin_cases i <;> decide
  have her := pure_bd (v := witBootEr) (b := 1) fun i => by fin_cases i <;> decide
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    fun _ _ A => indCPADAdvantage_bgvBootstrap_eq_indCPAAdvantage (freshErrBd := 1)
      _ _ _ _ _ _ _ _
      (fun _ => ⟨⟨by decide, hs, he₀, her, fun _ => her⟩,
        fun h => absurd rfl h, fun h => absurd rfl h⟩) A,
    fun sL eL rL aL rbL bkL =>
      let hcol := bgvBootstrap_all_none_of_top_bad _ _ sL eL rL aL rbL bkL (by decide)
      ⟨hcol.1, hcol.2.1, fun A => indCPADAdvantage_bgvBootstrap_eq_indCPAAdvantage
        (freshErrBd := 0) _ _ _ _ _ _ _ _ (fun h => absurd h (by decide)) A⟩⟩

end Cslib.Crypto.RLWE.BGV
