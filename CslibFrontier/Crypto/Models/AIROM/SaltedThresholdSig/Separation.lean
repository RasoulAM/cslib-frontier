/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Bounds
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind

/-!
# Unsalted Preprocessing Forgery Attack and Salted Separation for Threshold Signatures

Without a per-key public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` can store the single group element `H ((), m0) : G0` in `S` advice bits whenever
`|G0| <= 2 ^ S`. Online, given the Feldman commitment vector `C` (with `C 0 = sk * g1`), the
unbounded online stage recovers a scalar `sk'` with `sk' * g1 = C 0` and outputs the valid forgery
`(m0, ((), sk' * H ((), m0)))` using zero random-oracle queries (`T = 0`) and zero partial-signing
queries, succeeding with exact probability `1` (even without assuming injectivity of `k |-> k * g1`
or `sigma |-> pair sigma g1`).

In contrast, for the concrete 2-out-of-3 (`t = 2, n = 3, |I| = 1 < 2`) threshold signature over
`ZMod 17` with `Salt = BitString 12`, `M = BitString 8`, `S = 5`, `q = 1`, and `T = 0`, every
`(5, 0)`-`AI-ROM` adversary achieves forgery probability strictly below `1 / 4`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdSig.unsaltedThreshForgeAdversary`: zero-RO-query adaptive
  threshold `EUF-CMA` preprocessing forger against unsalted (`Salt = Unit`) threshold signatures.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.unsaltedThreshKoaForgeAdversary`: zero-RO-query key-only
  (`EUF-KOA`) preprocessing forger against unsalted (`Salt = Unit`) threshold signatures.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_unsaltedThreshForgeAdversary`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_unsaltedThreshKoaForgeAdversary`: both
  preprocessing forgers make zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.succProbability_unsaltedThreshForgeAdversary_eq_one`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.succProbability_unsaltedThreshKoaForgeAdversary_eq_one`:
  exact probability-`1` forgery without salt whenever `|G0| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.salted_vs_unsalted_threshold_sig_separation`: concrete
  2-out-of-3 `ZMod 17` separation witness (`= 1` unsalted vs `< 1 / 4` salted at `S = 5, q = 1,
  T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

private noncomputable def recoverDlog (F : Type) {G₁ : Type} [Zero F] [SMul F G₁] (g₁ pk : G₁) :
    F :=
  @Function.invFun F G₁ ⟨0⟩ (fun k : F => k • g₁) pk

private theorem recoverDlog_smul {F G₁ : Type} [Zero F] [SMul F G₁] (g₁ : G₁) (sk : F) :
    recoverDlog F g₁ (sk • g₁) • g₁ = sk • g₁ :=
  @Function.invFun_eq F G₁ ⟨0⟩ (fun k : F => k • g₁) (sk • g₁) ⟨sk, rfl⟩

/-- Zero-RO-query adaptive threshold `EUF-CMA` preprocessing adversary against unsalted
(`Salt = Unit`) threshold signatures: whenever `|G0| <= 2 ^ S`, `preprocess H` encodes `H ((), m0)`
into `S` advice bits, and `online` outputs the valid forgery `(m0, ((), sk' * H ((), m0)))` with
zero random-oracle queries and zero partial-signing queries. -/
public noncomputable def unsaltedThreshForgeAdversary {F Party G₀ G₁ M State : Type}
    [Zero F] [Fintype Party] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (params : Shamir.Params F Party) (I : Finset Party) (g₁ : G₁) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    SaltedThreshAdversary F Party G₁ Unit M G₀ State params I S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), m0))
  online σ c :=
    open scoped Classical in
    let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
    pure (.forge m0 ⟨(), recoverDlog F g₁ (c.commit 0) • h0⟩)

/-- Zero-RO-query key-only (`EUF-KOA`) preprocessing adversary against unsalted (`Salt = Unit`)
threshold signatures. -/
public noncomputable def unsaltedThreshKoaForgeAdversary {F Party G₀ G₁ M : Type}
    [Zero F] [Fintype Party] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (params : Shamir.Params F Party) (I : Finset Party) (g₁ : G₁) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    SaltedThreshKoaAdversary F Party G₁ Unit M G₀ params I S where
  preprocess H := BitString.fintypeEncodingOfCardLe G₀ hS (H ((), m0))
  online σ c :=
    open scoped Classical in
    let h0 : G₀ := Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS) σ
    pure (m0, ⟨(), recoverDlog F g₁ (c.commit 0) • h0⟩)

/-- `unsaltedThreshForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedThreshForgeAdversary {F Party G₀ G₁ M State : Type}
    [Zero F] [Fintype Party] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (params : Shamir.Params F Party) (I : Finset Party) (g₁ : G₁) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedThreshForgeAdversary (State := State) params I g₁ m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- `unsaltedThreshKoaForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedThreshKoaForgeAdversary {F Party G₀ G₁ M : Type}
    [Zero F] [Fintype Party] [SMul F G₀] [SMul F G₁] [Fintype G₀] [Nonempty G₀]
    (params : Shamir.Params F Party) (I : Finset Party) (g₁ : G₁) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    (unsaltedThreshKoaForgeAdversary params I g₁ m0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Threshold `EUF-CMA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|G0| <= 2 ^ S`, `unsaltedThreshForgeAdversary` forges with exact probability `1` using zero online
random-oracle queries and zero partial-signing queries. -/
public theorem succProbability_unsaltedThreshForgeAdversary_eq_one
    {F Party G₀ G₁ Gₜ M State : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    Game.succProbability (saltedThreshGame (Salt := Unit) params I pair g₁ q
      (unsaltedThreshForgeAdversary (State := State) params I g₁ m0 hS)) = 1 := by
  have hgame : saltedThreshGame (Salt := Unit) params I pair g₁ q
      (unsaltedThreshForgeAdversary (State := State) params I g₁ m0 hS) = PMF.pure true := by
    unfold saltedThreshGame airomGame saltedThreshExp unsaltedThreshForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedThreshLoop]
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS)
        (BitString.fintypeEncodingOfCardLe G₀ hS (H ((), m0))) =
        H ((), m0) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe G₀ hS).injective _
    have hpair : pair (recoverDlog F g₁ ((sk : F) • g₁) • H ((), m0)) g₁ =
        pair (H ((), m0)) ((sk : F) • g₁) := by
      rw [LinearMap.map_smul₂, ← map_smul, recoverDlog_smul]
    simp only [run_bind, run_pure, run_query, pure_bind, ProbComp.eval_pure,
      Shamir.Feldman.commit_zero, hinv, hpair]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Unsalted Threshold `EUF-KOA` Forgery Break.** Without salt (`Salt = Unit`), whenever
`|G0| <= 2 ^ S`, `unsaltedThreshKoaForgeAdversary` forges with exact probability `1` using zero
online random-oracle queries. -/
public theorem succProbability_unsaltedThreshKoaForgeAdversary_eq_one
    {F Party G₀ G₁ Gₜ M : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype M] [DecidableEq M]
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (m0 : M) {S : ℕ}
    (hS : Fintype.card G₀ ≤ 2 ^ S) :
    Game.succProbability (saltedThreshKoaGame (Salt := Unit) params I pair g₁
      (unsaltedThreshKoaForgeAdversary params I g₁ m0 hS)) = 1 := by
  have hgame : saltedThreshKoaGame (Salt := Unit) params I pair g₁
      (unsaltedThreshKoaForgeAdversary params I g₁ m0 hS) = PMF.pure true := by
    unfold saltedThreshKoaGame airomGame saltedThreshKoaExp unsaltedThreshKoaForgeAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_pure, run_query, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe G₀ hS)
        (BitString.fintypeEncodingOfCardLe G₀ hS (H ((), m0))) =
        H ((), m0) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe G₀ hS).injective _
    have hpair : pair (recoverDlog F g₁ ((sk : F) • g₁) • H ((), m0)) g₁ =
        pair (H ((), m0)) ((sk : F) • g₁) := by
      rw [LinearMap.map_smul₂, ← map_smul, recoverDlog_smul]
    simp only [Shamir.Feldman.commit_zero, hinv, hpair]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Threshold Signature Separation Witness.** For the concrete 2-out-of-3
(`t = 2`, `n = 3`, corrupt coalition `I = {0}` of size `1 < 2`) threshold signature over `ZMod 17`
with `M = BitString 8`, `S = 5`, `q = 1`, and `T = 0` online random-oracle queries:
unsalted (`Salt = Unit`) threshold signing is forged with exact probability `1` (`>= 1 / 2`) by
`unsaltedThreshForgeAdversary`, whereas every `(5, 0)`-`AI-ROM` adversary against salted threshold
signing with `Salt = BitString 12` has forgery probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_threshold_sig_separation :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 17) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let pair := LinearMap.mul (ZMod 17) (ZMod 17)
    (∃ (hS : Fintype.card (ZMod 17) ≤ 2 ^ 5),
      (unsaltedThreshForgeAdversary (M := BitString 8) (State := Unit) params I (1 : ZMod 17)
        (fun _ => false) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedThreshGame (Salt := Unit) params I pair (1 : ZMod 17) 1
        (unsaltedThreshForgeAdversary (M := BitString 8) (State := Unit) params I (1 : ZMod 17)
          (fun _ => false) hS)) = 1) ∧
    (∀ {State : Type}
      (A : SaltedThreshAdversary (ZMod 17) (Fin 3) (ZMod 17) (BitString 12) (BitString 8)
        (ZMod 17) State params I 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedThreshGame params I pair (1 : ZMod 17) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro params I pair
  constructor
  · have hS : Fintype.card (ZMod 17) ≤ 2 ^ 5 := by
      rw [ZMod.card 17]
      norm_num
    exact ⟨hS, isQueryBounded_unsaltedThreshForgeAdversary params I (1 : ZMod 17)
        (fun _ : Fin 8 => false) hS,
      succProbability_unsaltedThreshForgeAdversary_eq_one params I pair (1 : ZMod 17) 1
        (fun _ : Fin 8 => false) hS⟩
  · intro State A hA
    have hbij : Function.Bijective fun k : ZMod 17 => k • (1 : ZMod 17) := by
      simp [smul_eq_mul]
    have hinj : Function.Injective fun σ : ZMod 17 => pair σ (1 : ZMod 17) := fun x y h => by
      simpa [pair] using h
    have h := airom_saltedThresh_le_two_of_cdh_le (S := 5) (q := 1) (T := 0) (P := 18) (slack := 4)
      (eps_cdh := 0) params I I (Finset.Subset.refl I) rfl (1 : ZMod 17) hbij pair (1 : ZMod 17)
      hinj A hA (by norm_num) (by norm_num) fun O σ => by simp [Game.succProbability]
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hZ : Fintype.card (ZMod 17) = 17 := ZMod.card 17
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hZ, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM.SaltedThresholdSig
