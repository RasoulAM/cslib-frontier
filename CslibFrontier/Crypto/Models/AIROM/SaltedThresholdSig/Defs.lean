/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import CslibFrontier.Crypto.Protocols.Threshold.BLS.Algebraic
public import CslibFrontier.Crypto.Protocols.ThresholdPRF

/-!
# Salted Random-Oracle `t`-out-of-`n` Threshold Signatures: Definitions and Correctness

Core types, signing, Lagrange aggregation, verification correctness, unconditional robustness,
cross-coalition signature uniqueness, adaptive threshold `EUF-CMA` and key-only `EUF-KOA`
experiments/games, query-count bounds, and trapdoor-free Bellare-Rogaway co-CDH target games for
salted `t`-out-of-`n` threshold BLS / threshold full-domain-hash signatures over a finite field `F`
and bilinear pairing `pair : G0 ->_l[F] G1 ->_l[F] Gt`.

Here `params : Shamir.Params F Party` sets threshold quorum size `t = params.threshold + 1`: any
coalition `S` with `Shamir.authorized params S` (`t <= S.card`) aggregates partial signatures into
a valid full signature, while any static corrupt coalition `I` of `< t` signers satisfies
`I.card <= params.threshold`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdSig.SaltedThreshSig`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.SaltedThreshChallenge`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.SaltedThreshKoaChallenge`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.SaltedThreshQuery`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.SaltedThreshOnline`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.SaltedThreshAdversary`: domain records and adversary types.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshPartialSign`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshCombine`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshVerifyPartial`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshVerify`: partial signing, Lagrange coalition
  aggregation, and partial/full pairing verification.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshLoop`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshExp`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshGame`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshKoaExp`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshKoaGame`: adaptive `q`-partial-signing-query
  threshold `EUF-CMA` and key-only `EUF-KOA` experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshPlantOracle`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshSimLoop`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshCDHGame`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.saltedThreshKoaCDHGame`: trapdoor-free Bellare-Rogaway
  threshold co-CDH simulation games receiving only `(pk0, pk1, y) = (sk * g0, sk * g1, y)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdSig.verifyPartial_partialSign`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.verify_combine_partialSign`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.verify_combine_of_verifyPartial`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.combine_eq_of_verifyPartial_two`: partial and aggregate
  correctness, unconditional robustness, and cross-coalition signature uniqueness.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_saltedThreshExp`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_saltedThreshKoaExp`: experiment query
  bounds.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.succProbability_saltedThreshCDHGame_const`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.succProbability_saltedThreshKoaCDHGame_const`:
  trapdoor-free constant-adversary sanity checks (`1 / |G0|`).
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.ThresholdPRF
open scoped ENNReal

/-! ### Domain Records and Adversary Interfaces -/

/-- A salted threshold signature carrying public salt `salt` and aggregate group element `elem`. -/
public structure SaltedThreshSig (Salt G₀ : Type) where
  /-- Public per-key salt bound to the signature. -/
  salt : Salt
  /-- Aggregate signature element `sk * H (salt, m)` in `G0`. -/
  elem : G₀
  deriving DecidableEq

/-- Per-round input delivered to an adaptive threshold `EUF-CMA` adversary against static corrupt
coalition `I`: Feldman commitment vector `commit` (master public key `commit 0`, per-party keys
`Feldman.evalCommit commit (params.point i)`), corrupt secret shares `corruptShares`, public salt
`salt`, and optional previous `(state, partialSig)` reply. -/
public structure SaltedThreshChallenge (F Party G₁ Salt G₀ State : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) where
  /-- Feldman polynomial commitment vector `C : Fin (params.threshold + 1) -> G1`. -/
  commit : Fin (params.threshold + 1) → G₁
  /-- Secret Shamir shares of the statically corrupt coalition `I`. -/
  corruptShares : I → F
  /-- Public per-key salt. -/
  salt : Salt
  /-- Adversary state and honest partial signature returned from the previous query, if any. -/
  reply : Option (State × G₀)

/-- Input delivered to a key-only (`EUF-KOA`, zero partial-signing queries) threshold adversary
against static corrupt coalition `I`. -/
public structure SaltedThreshKoaChallenge (F Party G₁ Salt : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) where
  /-- Feldman polynomial commitment vector `C : Fin (params.threshold + 1) -> G1`. -/
  commit : Fin (params.threshold + 1) → G₁
  /-- Secret Shamir shares of the statically corrupt coalition `I`. -/
  corruptShares : I → F
  /-- Public per-key salt. -/
  salt : Salt

/-- Adaptive threshold `EUF-CMA` adversary action: either request an honest signer `signer`
(`signer not in I`)'s partial signature on `msg` carrying `nextState`, or submit `(msg, sig)`. -/
public inductive SaltedThreshQuery (Party M Salt G₀ State : Type) (I : Finset Party) where
  /-- Request honest party `signer`'s partial signature on `msg`, passing `nextState`. -/
  | sign (signer : {p : Party // p ∉ I}) (msg : M) (nextState : State)
  /-- Submit a candidate full forgery `(msg, sig)`. -/
  | forge (msg : M) (sig : SaltedThreshSig Salt G₀)

/-- Online adaptive threshold `EUF-CMA` adversary callback. -/
public abbrev SaltedThreshOnline (F Party G₁ Salt M G₀ State : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) : Type :=
  SaltedThreshChallenge F Party G₁ Salt G₀ State params I →
    ProbOracleComp (fun _ : Salt × M => G₀) (SaltedThreshQuery Party M Salt G₀ State I)

/-- `(S, T)`-`AI-ROM` adaptive threshold `EUF-CMA` adversary. -/
public abbrev SaltedThreshAdversary (F Party G₁ Salt M G₀ State : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party)
    (S : ℕ) : Type :=
  AIROMAdversary (Salt × M) G₀ S (SaltedThreshChallenge F Party G₁ Salt G₀ State params I)
    (SaltedThreshQuery Party M Salt G₀ State I)

/-- Online key-only (`EUF-KOA`) threshold adversary callback. -/
public abbrev SaltedThreshKoaOnline (F Party G₁ Salt M G₀ : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) : Type :=
  SaltedThreshKoaChallenge F Party G₁ Salt params I →
    ProbOracleComp (fun _ : Salt × M => G₀) (M × SaltedThreshSig Salt G₀)

/-- `(S, T)`-`AI-ROM` key-only (`EUF-KOA`) threshold adversary. -/
public abbrev SaltedThreshKoaAdversary (F Party G₁ Salt M G₀ : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party)
    (S : ℕ) : Type :=
  AIROMAdversary (Salt × M) G₀ S (SaltedThreshKoaChallenge F Party G₁ Salt params I)
    (M × SaltedThreshSig Salt G₀)

/-! ### Scheme Algorithms, Correctness, Robustness, and Uniqueness -/

section Scheme

variable {F Party G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Partial signature of a signer holding share `share : F` on `(a, m)`: `share * H (a, m)`. -/
@[expose] public def saltedThreshPartialSign (H : Salt × M → G₀) (share : F)
    (a : Salt) (m : M) : G₀ :=
  share • H (a, m)

/-- Lagrange aggregation of coalition `S`'s partial signatures `partials : S -> G0` at `0` using
`Threshold.BLS.aggregateSig`. -/
@[expose] public noncomputable def saltedThreshCombine (params : Shamir.Params F Party)
    (S : Finset Party) (a : Salt) (partials : S → G₀) : SaltedThreshSig Salt G₀ :=
  ⟨a, BLS.aggregateSig params S partials⟩

/-- Partial signature verification against per-party verification key `vk : G1`: accepts iff
`Threshold.BLS.verifySig pair g1 vk (H (a, m)) partialSig`. -/
@[expose] public def saltedThreshVerifyPartial [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × M → G₀)
    (vk : G₁) (a : Salt) (m : M) (partialSig : G₀) : Bool :=
  decide (pair partialSig g₁ = pair (H (a, m)) vk)

/-- Full threshold signature verification against master public key `pk : G1` and public salt `a`:
accepts iff `sig.salt = a` and `Threshold.BLS.verifySig pair g1 pk (H (a, m)) sig.elem`. -/
@[expose] public def saltedThreshVerify [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × M → G₀)
    (pk : G₁) (a : Salt) (m : M) (sig : SaltedThreshSig Salt G₀) : Bool :=
  decide (sig.salt = a ∧ pair sig.elem g₁ = pair (H (a, m)) pk)

/-- Exact partial-signature correctness: every honest party's partial signature verifies against
its Feldman public verification key `Feldman.evalCommit (Feldman.commit params g1 r sk) (point i)`.
-/
@[simp] public theorem verifyPartial_partialSign [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (H : Salt × M → G₀) (r : Shamir.Randomness params) (sk : F) (i : Party)
    (a : Salt) (m : M) :
    saltedThreshVerifyPartial pair g₁ H
      (Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g₁ r sk) (params.point i)) a m
      (saltedThreshPartialSign H (Shamir.share params r sk i) a m) = true := by
  rw [saltedThreshVerifyPartial, saltedThreshPartialSign, decide_eq_true_eq]
  exact BLS.verifySig_honest pair g₁ params r sk i (H (a, m))

/-- **Exact Lagrange Aggregation and Verification Correctness.** Combining honest partial
signatures from any authorized coalition `S` (`params.threshold + 1 <= S.card`) via Lagrange
interpolation at `0` produces a full signature accepted by `saltedThreshVerify` under master
public key `Feldman.commit params g1 r sk 0` and public salt `a`. -/
public theorem verify_combine_partialSign [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (H : Salt × M → G₀) (r : Shamir.Randomness params) (sk : F) {S : Finset Party}
    (hS : Shamir.authorized params S) (a : Salt) (m : M) :
    saltedThreshVerify pair g₁ H (Shamir.Feldman.commit params g₁ r sk 0) a m
      (saltedThreshCombine params S a fun i =>
        saltedThreshPartialSign H (Shamir.share params r sk i.val) a m) = true := by
  simp only [saltedThreshVerify, saltedThreshCombine, decide_eq_true_eq, true_and]
  exact BLS.verifySig_aggregateSig pair g₁ params (Shamir.Feldman.commit params g₁ r sk) hS
    (H (a, m)) (fun i => saltedThreshPartialSign H (Shamir.share params r sk i.val) a m)
    fun i => BLS.verifySig_honest pair g₁ params r sk i.val (H (a, m))

/-- **Unconditional Algebraic Robustness.** For any commitment vector `C` (even without an honest
dealing) and any authorized coalition `S`, aggregating verified partial signatures always produces
a full signature verifying against `C 0`. -/
public theorem verify_combine_of_verifyPartial [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (H : Salt × M → G₀) (C : Fin (params.threshold + 1) → G₁) {S : Finset Party}
    (hS : Shamir.authorized params S) (a : Salt) (m : M) (partials : S → G₀)
    (hver : ∀ i : S, saltedThreshVerifyPartial pair g₁ H
      (Shamir.Feldman.evalCommit C (params.point i.val)) a m (partials i) = true) :
    saltedThreshVerify pair g₁ H (C 0) a m (saltedThreshCombine params S a partials) = true := by
  simp only [saltedThreshVerify, saltedThreshCombine, decide_eq_true_eq, true_and]
  exact BLS.verifySig_aggregateSig pair g₁ params C hS (H (a, m)) partials
    fun i => by simpa [saltedThreshVerifyPartial, BLS.verifySig] using hver i

/-- **Cross-Coalition Signature Uniqueness.** When `sigma |-> pair sigma g1` is injective, any two
authorized coalitions `S1` and `S2` with verified partial signatures against the same commitment
vector `C` aggregate to the exact same `SaltedThreshSig`. -/
public theorem combine_eq_of_verifyPartial_two [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (H : Salt × M → G₀)
    (C : Fin (params.threshold + 1) → G₁) {S₁ S₂ : Finset Party}
    (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (a : Salt) (m : M) (partials₁ : S₁ → G₀) (partials₂ : S₂ → G₀)
    (hver₁ : ∀ i : S₁, saltedThreshVerifyPartial pair g₁ H
      (Shamir.Feldman.evalCommit C (params.point i.val)) a m (partials₁ i) = true)
    (hver₂ : ∀ i : S₂, saltedThreshVerifyPartial pair g₁ H
      (Shamir.Feldman.evalCommit C (params.point i.val)) a m (partials₂ i) = true) :
    saltedThreshCombine params S₁ a partials₁ = saltedThreshCombine params S₂ a partials₂ := by
  have helem : BLS.aggregateSig params S₁ partials₁ = BLS.aggregateSig params S₂ partials₂ :=
    BLS.aggregateSig_eq_of_verifySig_two hpair params C hS₁ hS₂ (H (a, m)) partials₁ partials₂
      (fun i => by simpa [saltedThreshVerifyPartial, BLS.verifySig] using hver₁ i)
      (fun i => by simpa [saltedThreshVerifyPartial, BLS.verifySig] using hver₂ i)
  simp [saltedThreshCombine, helem]

end Scheme

/-! ### Adaptive Threshold `EUF-CMA` and `EUF-KOA` Experiments and Games -/

section Experiments

variable {F Party G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Adaptive `r`-partial-signing-query threshold `EUF-CMA` loop for static corrupt coalition `I`,
master secret `sk`, Shamir randomness `r`, and public salt `a`. Honest partial-signing queries
`.sign signer m st'` return `share params r sk signer * H (a, m)` and prepend `m` to `log`;
a forgery `.forge m sig` wins iff `m not in log`, `sig.salt = a`, and
`pair sig.elem g1 = pair (H (a, m)) (C 0)`. -/
@[expose] public noncomputable def saltedThreshLoop [DecidableEq Salt] [DecidableEq M]
    [DecidableEq Gₜ] (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : F) (r : Shamir.Randomness params) (a : Salt)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    ℕ → List M → Option (State × G₀) → ProbOracleComp (fun _ : Salt × M => G₀) Bool
  | rem, log, st => do
    let C := Shamir.Feldman.commit params g₁ r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    match ← B ⟨C, corruptShares, a, st⟩ with
    | .forge m sig =>
      let y ← ProbOracleComp.query (a, m)
      return decide (m ∉ log ∧ sig.salt = a ∧ pair sig.elem g₁ = pair y (C 0))
    | .sign signer m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let y ← ProbOracleComp.query (a, m)
        let partialSig := Shamir.share params r sk signer.val • y
        saltedThreshLoop params I pair g₁ sk r a B rem' (m :: log) (some (st', partialSig))

/-- Adaptive `q`-partial-signing-query threshold `EUF-CMA` experiment against static corrupt
coalition `I`: samples uniform nonzero master secret `sk <- F*` (nonzero units), uniform Shamir
randomness `r <- Shamir.Randomness params`, and uniform public salt `a <- Salt`, then runs
`saltedThreshLoop`.
-/
@[expose] public noncomputable def saltedThreshExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M] [DecidableEq Gₜ]
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    ProbOracleComp (fun _ : Salt × M => G₀) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedThreshLoop params I pair g₁ (sk : F) r a B q [] none

/-- The `AI-ROM` adaptive `q`-partial-signing-query threshold `EUF-CMA` game. -/
@[expose] public noncomputable def saltedThreshGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [DecidableEq Gₜ] {S : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (A : SaltedThreshAdversary F Party G₁ Salt M G₀ State params I S) : Game :=
  airomGame (saltedThreshExp params I pair g₁ q) A

/-- Key-only (`EUF-KOA`, zero partial-signing queries) threshold unforgeability experiment: gives
`B` the Feldman commitment vector `C`, corrupt coalition `I`'s secret shares, and public salt `a`,
and accepts `(m, sig)` iff `sig.salt = a` and `pair sig.elem g1 = pair (H (a, m)) (C 0)`. -/
@[expose] public noncomputable def saltedThreshKoaExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq Gₜ]
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (B : SaltedThreshKoaOnline F Party G₁ Salt M G₀ params I) :
    ProbOracleComp (fun _ : Salt × M => G₀) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let C := Shamir.Feldman.commit params g₁ r (sk : F)
  let corruptShares : I → F := fun i => Shamir.share params r (sk : F) i.val
  let (m, sig) ← B ⟨C, corruptShares, a⟩
  let y ← ProbOracleComp.query (a, m)
  return decide (sig.salt = a ∧ pair sig.elem g₁ = pair y (C 0))

/-- The `AI-ROM` key-only (`EUF-KOA`) threshold unforgeability game. -/
@[expose] public noncomputable def saltedThreshKoaGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [DecidableEq Gₜ] {S : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : SaltedThreshKoaAdversary F Party G₁ Salt M G₀ params I S) : Game :=
  airomGame (saltedThreshKoaExp params I pair g₁) A

private theorem isQueryBounded_saltedThreshLoop [DecidableEq Salt] [DecidableEq M]
    [DecidableEq Gₜ] {T : ℕ} (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : F) (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      (saltedThreshLoop params I pair g₁ sk r a B rem log st).IsQueryBounded ((rem + 1) * (T + 1))
  | 0, log, st => by
    unfold saltedThreshLoop
    refine ((hB _).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | forge m _ => exact (IsQueryBounded.query (a, m)).bind fun _ => .pure _ 0
    | sign _ _ _ => exact .pure false 1
  | rem' + 1, log, st => by
    unfold saltedThreshLoop
    have heq : T + (1 + (rem' + 1) * (T + 1)) = (rem' + 2) * (T + 1) := by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge m _ =>
      exact ((IsQueryBounded.query (a, m)).bind fun _ => .pure _ 0).mono (by omega)
    | sign signer m st' =>
      exact (IsQueryBounded.query (a, m)).bind fun y =>
        isQueryBounded_saltedThreshLoop params I pair g₁ sk r a hB rem' (m :: log)
          (some (st', Shamir.share params r sk signer.val • y))

/-- `saltedThreshExp` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1))`-query
experiment. -/
public theorem isQueryBounded_saltedThreshExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M] [DecidableEq Gₜ] {q T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedThreshExp params I pair g₁ q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedThreshExp
  simpa using (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind fun r =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        isQueryBounded_saltedThreshLoop params I pair g₁ (sk : F) r a hB q [] none

/-- `saltedThreshKoaExp` lifts a `T`-query key-only threshold adversary to a `(T + 1)`-query
experiment. -/
public theorem isQueryBounded_saltedThreshKoaExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq Gₜ] {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedThreshKoaOnline F Party G₁ Salt M G₀ params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedThreshKoaExp params I pair g₁ B).IsQueryBounded (T + 1) := by
  unfold saltedThreshKoaExp
  simpa using (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind fun r =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        (hB _).bind fun (m, _) => (IsQueryBounded.query (a, m)).bind fun _ => .pure _ 0

end Experiments

/-! ### Trapdoor-Free Bellare-Rogaway Threshold Co-CDH Target Games -/

section TargetGame

variable {F Party G₀ G₁ Salt M State : Type}
  [Field F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

/-- Trapdoor-free Bellare-Rogaway stateful RO handler for salted threshold BLS: delegates directly
to `SaltedFDH.saltedFdhPlantOracle` with `r m * g0`, answering salts `a' != a` from `H0`, answering
salt `a` with `r m * g0`, and planting the co-CDH target `y : G0` at the `targetIdx`-th fresh
salt-`a` RO query. Uses only `g0` (no secret key). -/
@[expose] public def saltedThreshPlantOracle [DecidableEq Salt] [DecidableEq M]
    (g₀ : G₀) (a : Salt) (H0 : Salt × M → G₀) (r : M → F) (y : G₀) (targetIdx : ℕ) :
    (Salt × M) → StateT (SaltedFdhSimState M) ProbComp G₀ :=
  saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () a H0 (fun m => r m • g₀) y targetIdx

/-- Trapdoor-free Bellare-Rogaway threshold co-CDH simulation loop: receives only public key pair
`(pk0, pk1) = (sk * g0, sk * g1)` and target `y : G0` (never `sk`), interpolates the simulated
Feldman commitment vector `C` from `(pk1, sigma_J)` via `Shamir.Feldman.interpCoeffCommitOfShares`,
answers honest partial-signing queries via `ThresholdPRF.simShareInExp` from `r m * pk0` and
`sigma_J`, and outputs `some sig.elem` when `B` submits a forgery. -/
@[expose] public noncomputable def saltedThreshSimLoop [DecidableEq Salt] [DecidableEq M]
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (g₁ : G₁) (pk₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × M → G₀)
    (σ_J : J → F) (r : M → F) (y : G₀) (targetIdx : ℕ)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    ℕ → Option (State × G₀) → SaltedFdhSimState M → ProbComp (Option G₀)
  | rem, st, sim => do
    let C := Shamir.Feldman.interpCoeffCommitOfShares params g₁ J pk₁ σ_J
    let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨C, corruptShares, a, st⟩)
        (saltedThreshPlantOracle g₀ a H0 r y targetIdx)).run sim
    match resp with
    | .forge _ sig => return some sig.elem
    | .sign signer m st' =>
      match rem with
      | 0 => return none
      | rem' + 1 =>
        let h := if sim'.planted = some m then y else r m • g₀
        let partialSig := simShareInExp params J (r m • pk₀) (fun l => σ_J l • h) signer.val
        let sim'' : SaltedFdhSimState M := ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
        saltedThreshSimLoop params I J hIJ g₀ g₁ pk₀ pk₁ a H0 σ_J r y targetIdx B
          rem' (some (st', partialSig)) sim''

/-- Trapdoor-free Bellare-Rogaway threshold co-CDH target game for adaptive `EUF-CMA`: samples
uniform `sk <- F*`, uniform target `y <- G0`, public salt `a <- Salt`, base oracle `H0 <- O.toPMF`,
simulated coalition shares `sigma_J <- (J -> F)`, scalar table `r <- uniformOracle M F`, and target
index `idx <- Fin ((q + 1) * (2 * T))`, runs `saltedThreshSimLoop` using only
`(sk * g0, sk * g1, y)` (never `sk`), and accepts iff the output `some w` solves co-CDH
`w = (sk : F) * y`. Returns `PMF.pure false` when `T = 0`. Carries no adversary efficiency class or
reduction efficiency witness, so bounding it directly is an intermediate reduction step rather than
a standalone computational co-CDH hardness assumption. -/
@[expose] public noncomputable def saltedThreshCDHGame [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (g₁ : G₁) (q T : ℕ) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) : Game :=
  if hT : 0 < T then
    haveI : Nonempty (Fin ((q + 1) * (2 * T))) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (by omega)⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G₀).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          O.toPMF.bind fun H0 =>
            (PMF.uniformOfFintype (J → F)).bind fun σ_J =>
              (uniformOracle M F).bind fun r =>
                (PMF.uniformOfFintype (Fin ((q + 1) * (2 * T)))).bind fun idx =>
                  ProbComp.eval do
                    let out ← saltedThreshSimLoop params I J hIJ g₀ g₁
                      ((sk : F) • g₀) ((sk : F) • g₁) a H0 σ_J r y idx.val B q none ⟨[], 0, none⟩
                    return match out with
                      | none => false
                      | some w => decide (w = (sk : F) • y)
  else PMF.pure false

/-- Trapdoor-free Bellare-Rogaway threshold co-CDH target game for key-only (`EUF-KOA`) threshold
adversaries, sampling target index `idx <- Fin T` (zero partial-signing queries). -/
@[expose] public noncomputable def saltedThreshKoaCDHGame [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (g₁ : G₁) (T : ℕ) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshKoaOnline F Party G₁ Salt M G₀ params I) : Game :=
  if hT : 0 < T then
    haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    (PMF.uniformOfFintype Fˣ).bind fun sk =>
      (PMF.uniformOfFintype G₀).bind fun y =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          O.toPMF.bind fun H0 =>
            (PMF.uniformOfFintype (J → F)).bind fun σ_J =>
              (uniformOracle M F).bind fun r =>
                (PMF.uniformOfFintype (Fin T)).bind fun idx =>
                  ProbComp.eval do
                    let C := Shamir.Feldman.interpCoeffCommitOfShares params g₁ J
                      ((sk : F) • g₁) σ_J
                    let corruptShares : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
                    let ((_, sig), _) ←
                      (ProbOracleComp.runState (B ⟨C, corruptShares, a⟩)
                        (saltedThreshPlantOracle g₀ a H0 r y idx.val)).run ⟨[], 0, none⟩
                    return decide (sig.elem = (sk : F) • y)
  else PMF.pure false

/-- When `T = 0`, `saltedThreshCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedThreshCDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (g₁ : G₁) (q : ℕ) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshOnline F Party G₁ Salt M G₀ State params I) :
    saltedThreshCDHGame params I J hIJ g₀ g₁ q 0 O B = PMF.pure false := by
  simp [saltedThreshCDHGame]

/-- When `T = 0`, `saltedThreshKoaCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedThreshKoaCDHGame_zero_queries [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : SaltedThreshKoaOnline F Party G₁ Salt M G₀ params I) :
    saltedThreshKoaCDHGame params I J hIJ g₀ g₁ 0 O B = PMF.pure false := by
  simp [saltedThreshKoaCDHGame]

private theorem eval_const_cdh_inner [Fintype G₀] [DecidableEq G₀]
    (sk : Fˣ) (w0 : G₀) :
    ((PMF.uniformOfFintype G₀).bind fun y => PMF.pure (decide (w0 = (sk : F) • y))) true =
      (Fintype.card G₀ : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ((sk : F)⁻¹ • w0)]
  · simp [PMF.uniformOfFintype_apply, ← mul_smul]
  · intro y _ hne
    have hne' : w0 ≠ (sk : F) • y := fun heq =>
      hne (by rw [heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul])
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Trapdoor-free sanity witness: a constant adversary outputting a fixed `w0 : G0` wins
`saltedThreshCDHGame` with exact probability `1 / |G0|` (never `1`). -/
public theorem succProbability_saltedThreshCDHGame_const [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P q T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × M) G₀ P)
    (m0 : M) (a0 : Salt) (w0 : G₀) :
    (Game.succProbability (saltedThreshCDHGame (State := State) params I J hIJ g₀ g₁ q T O
      fun _ => pure (.forge m0 ⟨a0, w0⟩)) : ℝ) = 1 / (Fintype.card G₀ : ℝ) := by
  have : Nonempty (Fin ((q + 1) * (2 * T))) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) (by omega)⟩⟩
  have hsim (sk : Fˣ) (y : G₀) (a : Salt) (H0 : Salt × M → G₀) (σ_J : J → F) (r : M → F)
      (idx : ℕ) :
      ProbComp.eval (do
        let out ← saltedThreshSimLoop (State := State) params I J hIJ g₀ g₁
          ((sk : F) • g₀) ((sk : F) • g₁) a H0 σ_J r y idx
          (fun _ => pure (.forge m0 ⟨a0, w0⟩)) q none ⟨[], 0, none⟩
        return match out with | none => false | some w => decide (w = (sk : F) • y)) =
      PMF.pure (decide (w0 = (sk : F) • y)) := by
    rw [saltedThreshSimLoop]
    simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
  have heq : (saltedThreshCDHGame (State := State) params I J hIJ g₀ g₁ q T O
      fun _ => pure (.forge m0 ⟨a0, w0⟩)) true = (Fintype.card G₀ : ENNReal)⁻¹ := by
    unfold saltedThreshCDHGame
    rw [dite_eq_left hT]
    simp_rw [hsim, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [eval_const_cdh_inner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Trapdoor-free sanity witness: a constant key-only adversary outputting `(m0, (a0, w0))` wins
`saltedThreshKoaCDHGame` with exact probability `1 / |G0|` (never `1`). -/
public theorem succProbability_saltedThreshKoaCDHGame_const [Fintype F] [DecidableEq F]
    [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {P T : ℕ} (hT : 0 < T)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × M) G₀ P)
    (m0 : M) (a0 : Salt) (w0 : G₀) :
    (Game.succProbability (saltedThreshKoaCDHGame params I J hIJ g₀ g₁ T O
      fun _ => pure (m0, ⟨a0, w0⟩)) : ℝ) = 1 / (Fintype.card G₀ : ℝ) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have heq : (saltedThreshKoaCDHGame params I J hIJ g₀ g₁ T O
      fun _ => pure (m0, ⟨a0, w0⟩)) true = (Fintype.card G₀ : ENNReal)⁻¹ := by
    unfold saltedThreshKoaCDHGame
    rw [dite_eq_left hT]
    simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [eval_const_cdh_inner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end TargetGame

end Cslib.Crypto.AIROM.SaltedThresholdSig
