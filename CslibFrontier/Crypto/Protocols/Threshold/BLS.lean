/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Protocols.Threshold.BLS.Algebraic
public import CslibFrontier.Probability.Product

import CslibFrontier.Crypto.Protocols.ThresholdPRF
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind

/-!
# Threshold BLS Signatures: Algebraic Core and Typed Fixed-Group ROM Reduction

**Intermediate step** toward [BonehShoup2023], Theorems 22.4 and 22.5 (pp. 937–938; tracked under
#5684): this module formalizes the non-interactive threshold BLS signature scheme (Boldyreva, PKC
2003; [BonehShoup2023], §22.2) over Shamir secret sharing (`Shamir`), Feldman polynomial
commitments (`Shamir.Feldman`), and bilinear pairings (`PairingGroupFamily.blsTypedROMScheme`),
together with its algebraic completeness, unconditional robustness / cross-coalition signature
uniqueness, and a **zero-loss static-corruption typed random-oracle EUF-CMA reduction** to
single-signer typed BLS (`PairingGroupFamily.blsTypedROMScheme`) and Coron's banked co-CDH
reduction (`PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le`).

## Remaining gaps vs. full Theorems 22.4–22.5 (tracked under #5684)

* **Typed fixed-group ROM step:** `threshBLSEufCmaGame` and `threshToSingleBLSForger` operate on
  typed group elements at a fixed parameter `d` (matching `PairingGroupFamily.blsTypedROMScheme`),
  with exact query-count tracking (`callBounded_threshToSingleBLSForger`). The word-level
  `IsOraclePPT` reduction and asymptotic co-CDH unforgeability step live in
  `CslibFrontier.Crypto.Protocols.Threshold.BLSSecurity`.
* **Trusted Feldman dealing:** key generation samples uniform `(α, r)` directly rather than
  executing a distributed key-generation protocol (`Threshold.DKG`).
* **Standalone game interface:** does not yet wrap `Threshold.Signature.Scheme` (which takes a
  fixed non-ROM signing interface) or model blaming / iterative elimination for invalid shares.
* **Per-message freshness:** queries `(i, m)` with `i ∉ I` log `m` as signed and forgeries require
  `m ∉ signed` (matching standard message-level EUF-CMA, not gap-secure per-party quota freshness
  `Attack Game 22.9`).

## Protocol overview

Groups are written additively as modules over a field `F`. Given Shamir parameters
`params : Shamir.Params F Party` of threshold `t` (authorized coalitions satisfy `t + 1 ≤ S.card`),
a generator `g₁ : G₁`, a bilinear pairing `pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ`, and a Feldman commitment
vector `C : Fin (t + 1) → G₁`:

* Master public key is `C 0`; party `i`'s verification key is
  `Feldman.evalCommit C (params.point i)`.
* Partial signature on hash `h : G₀` with share `s_i : F` is `s_i • h`.
* Both partial and full signature verification (`verifySig`) check `pair σ g₁ = pair h vk`.
* Coalition aggregation (`aggregateSig`) combines partial signatures `σ : S → G₀` (restricted to
  the participating coalition `S`) using `Shamir.Polynomial.lagrangeWeightAtZero`.
* Partial-signature simulation in the reduction reuses `ThresholdPRF.simShareInExp`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.BLS.verifySig`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig`: algebraic threshold BLS verification and
  coalition aggregation.
* `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSForger`,
  `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSForger.CallBounded`,
  `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSHandler`,
  `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSEufCmaGame`,
  `Cslib.Crypto.Protocols.Threshold.BLS.threshToSingleBLSForger`: static-corruption typed ROM
  EUF-CMA game and zero-loss reduction to `PairingGroupFamily.blsTypedROMScheme`.

## Main results

* `Cslib.Crypto.Protocols.Threshold.BLS.verifySig_honest`,
  `Cslib.Crypto.Protocols.Threshold.BLS.verifySig_iff_eq_smul`: completeness and uniqueness of
  partial and full BLS signatures.
* `Cslib.Crypto.Protocols.Threshold.BLS.verifySig_aggregateSig`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_eq_of_verifySig`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_eq_of_verifySig_two`: unconditional algebraic
  robustness for arbitrary commitment vectors `C` and cross-coalition signature uniqueness.
* `Cslib.Crypto.Protocols.Threshold.BLS.callBounded_threshToSingleBLSForger`: exact query-budget
  preservation (`Qs` signing queries, `Qs + Qro` hash queries).
* `Cslib.Crypto.Protocols.Threshold.BLS.run_threshToSingleBLSForger_eq`: per-key execution
  identity for `threshToSingleBLSForger` under an arbitrary share law `shareLaw`.
* `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSEufCmaGame_eq_single`: exact distribution
  equality between static `t`-threshold BLS EUF-CMA and single-signer typed BLS EUF-CMA.
* `Cslib.Crypto.Protocols.Threshold.BLS.succProbability_threshBLSEufCmaGame_le_coCdh`:
  quantitative Coron co-CDH bound `≤ 2.72 * (Qs + 1) * coCdhSuccProb` with zero threshold loss.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.5.1 (pp. 627–629, single-signer BLS) and Section 22.2 (pp. 937–938, threshold BLS).
* A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003 (cited for historical provenance; exact
  proceedings pages not inspected directly).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.BLS

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing

/-! ### Zero-loss static `t`-threshold typed ROM EUF-CMA reduction -/

section ThresholdEUFCMA

open scoped NNReal

variable (P : PairingGroupFamily) (d : P.G₀.Desc)
  {Party : Type} [Fintype Party] [DecidableEq Party]
  (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (I : Finset Party)

/-- Static-corruption threshold BLS forger in the typed random-oracle model: given the Feldman
commitment vector `C`, the corrupted coalition's shares `s|_I`, and explicit coins, it makes
adaptive partial-signing queries `(i, m)` and random-oracle hash queries `q`, then outputs a
candidate full forgery `(msg, sig)` (intermediate step; tracked under #5684). -/
structure ThreshBLSForger where
  /-- The forger's private randomness type. -/
  Coins : Type
  /-- Distribution over the forger's private coins. -/
  coins : PMF Coins
  /-- Adaptive forging program with partial-signing channel `.inl (i, m)` and hash channel
  `.inr q`. -/
  forge :
    (Fin (params.threshold + 1) → P.G₁.Carrier d) →
    (I → ZMod (P.G₀.order d)) →
    Coins →
    OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) (List Bool × P.G₀.Carrier d)

variable {P d params I} in
/-- Call budget for a `ThreshBLSForger`: at most `signs` partial-signing queries and at most
`hashes` random-oracle hash queries along every execution path. -/
@[expose] def ThreshBLSForger.CallBounded (A : ThreshBLSForger P d params I)
    (signs hashes : ℕ) : Prop :=
  ∀ C corruptShares coins,
    IsCostBounded ROMSignature.signingCost (A.forge C corruptShares coins) signs ∧
    IsCostBounded ROMSignature.hashCost (A.forge C corruptShares coins) hashes

/-- Oracle handler for `threshBLSEufCmaGame` with secret `α` and Shamir tail randomness `r`. Hash
queries consult the shared lazy random oracle; partial-signing queries `(i, m)` return
`(share params r α i) • H(m)`, logging `m` whenever `i ∉ I`. -/
@[expose] noncomputable def threshBLSHandler [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params) :
    (q : (Party × List Bool) ⊕ List Bool) →
      StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool)) PMF
        (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl (i, m) => fun state => do
      let res ← (ROMSignature.oracle (P.G₀.Carrier d) m).run state.1
      let signed' := if i ∈ I then state.2 else m :: state.2
      return (Shamir.share params r α i • res.1, (res.2, signed'))
  | .inr q => fun state => do
      let res ← (ROMSignature.oracle (P.G₀.Carrier d) q).run state.1
      return (res.1, (res.2, state.2))

/-- **Intermediate step** (tracked under #5684): static-corruption typed fixed-group ROM EUF-CMA
game for threshold BLS over `P` at parameters `d`. Samples a uniform master secret `α` and Shamir
tail randomness `r`, publishes the Feldman commitment vector `C` (`C 0 = α • g₁`) together with
the corrupted shares `s|_I`, runs `A` with adaptive partial-signing and random-oracle queries, and
accepts iff `A`'s output `(msg, sig)` verifies under `C 0` on the shared random oracle and `msg`
was never queried to an honest partial signer (`i ∉ I`). -/
@[expose] noncomputable def threshBLSEufCmaGame [Fintype (P.G₀.Carrier d)]
    (A : ThreshBLSForger P d params I) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let r ← PMF.uniformOfFintype (Shamir.Randomness params)
  let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
  let corruptShares : I → ZMod (P.G₀.order d) := fun i => Shamir.share params r α i.val
  let c ← A.coins
  let forged ←
    (interpret (threshBLSHandler P d params I α r) (A.forge C corruptShares c)).run ([], [])
  let ⟨⟨msg, sig⟩, cache, signed⟩ := forged
  let verified ← (interpret (ROMSignature.oracle (P.G₀.Carrier d))
    ((P.blsTypedROMScheme d).verify (C 0) msg sig)).run cache
  return (verified.1 && !(signed.contains msg))

private noncomputable def simOracleMorphism (J : Finset Party) (hIJ : I ⊆ J)
    (σ_J : J → ZMod (P.G₀.order d)) :
    (q : (Party × List Bool) ⊕ List Bool) →
      OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d))
        (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl (i, m) =>
      if hi : i ∈ I then do
        let h ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
        return σ_J ⟨i, hIJ hi⟩ • h
      else do
        let σ_full ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl m)
        let h ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
        return ThresholdPRF.simShareInExp params J σ_full (fun l => σ_J l • h) i
  | .inr q =>
      OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr q)

/-- **Intermediate step** (tracked under #5684): zero-loss reduction from static `t`-threshold
typed ROM BLS to single-signer `PairingGroupFamily.blsTypedROMScheme`. Given a coalition extension
`J ⊇ I` and a share distribution `shareLaw` (defaulting to exact uniform on `ZMod (P.G₀.order d)`),
samples independent shares `σ_J : J → ZMod q` from `PMF.pi (fun _ : J => shareLaw)`, interpolates
the simulated Feldman commitments via `Shamir.Feldman.interpCoeffCommitOfShares` from the
challenge public key `pk`, and simulates every honest partial-signing query `(i, m)` via
`ThresholdPRF.simShareInExp` using one call to the single-signer BLS signing oracle on `m`. Its
query budget, per-key execution law, and exact game equivalence are given by
`callBounded_threshToSingleBLSForger`, `run_threshToSingleBLSForger_eq`, and
`threshBLSEufCmaGame_eq_single`. -/
noncomputable def threshToSingleBLSForger {J : Finset Party} (hIJ : I ⊆ J)
    (A : ThreshBLSForger P d params I)
    (shareLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins × (J → ZMod (P.G₀.order d))
  coins := A.coins.bind fun c =>
    (PMF.pi fun _ : J => shareLaw).map fun σ_J => (c, σ_J)
  forge pk coins :=
    let C := Shamir.Feldman.interpCoeffCommitOfShares params (P.G₁.generator d) J pk coins.2
    let corruptShares : I → ZMod (P.G₀.order d) := fun i => coins.2 ⟨i.val, hIJ i.property⟩
    interpret (simOracleMorphism P d params I J hIJ coins.2) (A.forge C corruptShares coins.1)

private theorem isCostBounded_simOracleMorphism (J : Finset Party) (hIJ : I ⊆ J)
    (σ_J : J → ZMod (P.G₀.order d)) (cost : List Bool ⊕ List Bool → ℕ)
    (q : (Party × List Bool) ⊕ List Bool) :
    IsCostBounded cost (simOracleMorphism P d params I J hIJ σ_J q)
      (match q with
        | .inl (_, m) => cost (.inl m) + cost (.inr m)
        | .inr x => cost (.inr x)) := by
  let S := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)
  cases q with
  | inl im =>
    rcases im with ⟨i, m⟩
    simp only [simOracleMorphism]
    split_ifs with hi
    · exact (IsCostBounded.query (spec := S) (.inr m)).bind_pure.mono (by omega)
    · exact (IsCostBounded.query (spec := S) (.inl m)).bind fun _ =>
        (IsCostBounded.query (spec := S) (.inr m)).bind_pure
  | inr x =>
    exact IsCostBounded.query (spec := S) (.inr x)

/-- `threshToSingleBLSForger` preserves the exact signing-query budget `Qs` and uses at most
`Qs + Qro` random-oracle hash queries, for every share distribution `shareLaw`. -/
theorem callBounded_threshToSingleBLSForger {J : Finset Party} (hIJ : I ⊆ J)
    {A : ThreshBLSForger P d params I} {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (shareLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    (threshToSingleBLSForger P d params I hIJ A shareLaw).CallBounded Qs (Qs + Qro) := by
  intro pk coins
  let C := Shamir.Feldman.interpCoeffCommitOfShares params (P.G₁.generator d) J pk coins.2
  let corruptShares : I → ZMod (P.G₀.order d) := fun i => coins.2 ⟨i.val, hIJ i.property⟩
  have ⟨hs, hh⟩ := hA C corruptShares coins.1
  have htot : IsQueryBounded (A.forge C corruptShares coins.1) (Qs + Qro) :=
    (hs.add hh).of_le fun q => by cases q <;> simp [ROMSignature.signingCost, ROMSignature.hashCost]
  refine ⟨IsCostBounded.interpret (fun q => (isCostBounded_simOracleMorphism P d params I J hIJ
      coins.2 ROMSignature.signingCost q).mono ?_) hs,
    IsCostBounded.interpret (fun q => (isCostBounded_simOracleMorphism P d params I J hIJ
      coins.2 ROMSignature.hashCost q).mono ?_) htot⟩ <;>
    cases q <;> simp [ROMSignature.signingCost, ROMSignature.hashCost]

private theorem run_interpret_simOracleMorphism_query [Fintype (P.G₀.Carrier d)]
    (J : Finset Party) (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card)
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params)
    (q : (Party × List Bool) ⊕ List Bool)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (simOracleMorphism P d params I J hIJ
          (fun l : J => Shamir.share params r α l.val) q)).run st =
      (threshBLSHandler P d params I α r q).run st := by
  cases q with
  | inl im =>
    rcases im with ⟨i, m⟩
    simp only [simOracleMorphism, threshBLSHandler]
    split_ifs with hi
    · simp only [interp_norm, ROMSignature.handler]
      dsimp only [StateT.run]
      simp only [Bind.bind, Pure.pure, pmf_norm]
    · simp only [interp_norm, ROMSignature.handler, PairingGroupFamily.blsTypedROMScheme]
      dsimp only [StateT.run]
      simp only [Bind.bind, Pure.pure, Functor.map, pmf_norm]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hval, cache'⟩ hres => ?_
      have hhit := ROMSignature.run_oracle_of_lookup_eq_some
        ((@RandomOracle.mem_support_memoize_lookup (List Bool) (P.G₀.Carrier d)
          instBEqOfDecidableEq _ _ m _ _ _ hres).1)
      change ((ROMSignature.oracle (P.G₀.Carrier d) m).run cache').bind _ = _
      rw [hhit, PMF.pure_bind]
      congr 1
      exact Prod.ext (ThresholdPRF.simShareInExp_eq_share_smul params r α hJ hval i) rfl
  | inr x =>
    simp only [simOracleMorphism, threshBLSHandler, interp_norm, ROMSignature.handler]
    rfl

private theorem run_interpret_simOracleMorphism [Fintype (P.G₀.Carrier d)]
    (J : Finset Party) (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card)
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params)
    {γ : Type} (prog : OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (interpret (simOracleMorphism P d params I J hIJ
          (fun l : J => Shamir.share params r α l.val)) prog)).run st =
      (interpret (threshBLSHandler P d params I α r) prog).run st := by
  induction prog generalizing st with
  | pure a => rfl
  | liftBind q cont ih =>
    change (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (interpret (simOracleMorphism P d params I J hIJ
          (fun l : J => Shamir.share params r α l.val))
          (OracleComp.query q >>= cont))).run st =
      (interpret (threshBLSHandler P d params I α r) (OracleComp.query q >>= cont)).run st
    simp only [interp_norm,
      run_interpret_simOracleMorphism_query P d params I J hIJ hJ α r q st]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun res _ => ih res.1 res.2

/-- Per-key execution law of `threshToSingleBLSForger` under an arbitrary share distribution
`shareLaw`: for any extension `J ⊇ I` of size `params.threshold` and any secret key `α`, running
`threshToSingleBLSForger` against `P.blsTypedROMScheme d` at `α` equals drawing `c ← A.coins` and
`σ_J ← PMF.pi (fun _ : J => shareLaw)`, interpolating `r := Shamir.interpCoeffs params J hJ.le α
σ_J`, and executing `A` against `threshBLSHandler P d params I α r` on the resulting Feldman
commitments and corrupt shares. -/
theorem run_threshToSingleBLSForger_eq [Fintype (P.G₀.Carrier d)]
    {J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold)
    (A : ThreshBLSForger P d params I) (shareLaw : PMF (ZMod (P.G₀.order d)))
    (α : ZMod (P.G₀.order d)) :
    (threshToSingleBLSForger P d params I hIJ A shareLaw).coins.bind (fun coins =>
      (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        ((threshToSingleBLSForger P d params I hIJ A shareLaw).forge
          (α • P.G₁.generator d) coins)).run ([], [])) =
      A.coins.bind fun c =>
        (PMF.pi fun _ : J => shareLaw).bind fun σ_J =>
          let r := Shamir.interpCoeffs params J hJ.le α σ_J
          (interpret (threshBLSHandler P d params I α r)
            (A.forge (Shamir.Feldman.commit params (P.G₁.generator d) r α)
              (fun i : I => σ_J ⟨i.val, hIJ i.property⟩) c)).run ([], []) := by
  unfold threshToSingleBLSForger
  simp only [pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c _ =>
    Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun σ_J _ => ?_
  let r := Shamir.interpCoeffs params J hJ.le α σ_J
  have hσ : (fun l : J => Shamir.share params r α l.val) = σ_J :=
    funext fun l => Shamir.share_interpCoeffs params J hJ.le α σ_J l
  have hC := Shamir.Feldman.interpCoeffCommitOfShares_interpCoeffs params (P.G₁.generator d)
    hJ.le α σ_J
  rw [hC]
  simpa only [hσ] using run_interpret_simOracleMorphism P d params I J hIJ hJ.ge α r
    (A.forge (Shamir.Feldman.commit params (P.G₁.generator d) r α)
      (fun i : I => σ_J ⟨i.val, hIJ i.property⟩) c) ([], [])

/-- **Intermediate step** (tracked under #5684): exact distribution equality between the static
`t`-threshold typed ROM BLS EUF-CMA game and the single-signer typed BLS EUF-CMA game against
`threshToSingleBLSForger` (zero reduction loss). -/
theorem threshBLSEufCmaGame_eq_single [Fintype (P.G₀.Carrier d)]
    {J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold)
    (A : ThreshBLSForger P d params I) :
    threshBLSEufCmaGame P d params I A =
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d)
        (threshToSingleBLSForger P d params I hIJ A) := by
  unfold threshBLSEufCmaGame ROMSignature.eufCmaGame threshToSingleBLSForger
  simp only [PairingGroupFamily.blsTypedROMScheme, PMF.pi_uniformOfFintype,
    Bind.bind, Pure.pure, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness params)) A.coins]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  rw [← Shamir.uniformOfFintype_map_restrict_share params J hJ.le α, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have hC : Shamir.Feldman.interpCoeffCommitOfShares params (P.G₁.generator d) J
        (α • P.G₁.generator d) (fun l : J => Shamir.share params r α l.val) =
      Shamir.Feldman.commit params (P.G₁.generator d) r α :=
    Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params (P.G₁.generator d) hJ.ge α r
  have hrun := run_interpret_simOracleMorphism P d params I J hIJ hJ.ge α r
    (A.forge (Shamir.Feldman.commit params (P.G₁.generator d) r α)
      (fun i : I => Shamir.share params r α i.val) c) ([], [])
  rw [Shamir.Feldman.commit_zero, hC]
  congr 1
  · exact hrun.symm
  · funext ⟨⟨msg, sig⟩, cache, signed⟩
    congr 1
    funext verified
    by_cases hm : msg ∈ signed <;> simp [List.contains_eq_mem, hm]

/-- **Intermediate step** (tracked under #5684; typed fixed-group ROM bound; see
`CslibFrontier.Crypto.Protocols.Threshold.BLSSecurity` for the word-level `IsOraclePPT`
certificate): for any `ThreshBLSForger` making at most `Qs` partial-signing queries and `Qro` hash
queries against `I ⊆ J` (`J.card = params.threshold`), its forging probability is at most
`2.72 * (Qs + 1)` times the co-CDH success probability of Coron's banked reduction
`PairingGroupFamily.blsBankedReduction`, with zero additional threshold loss. -/
theorem succProbability_threshBLSEufCmaGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    {J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold)
    (A : ThreshBLSForger P d params I)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (threshBLSEufCmaGame P d params I A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (threshToSingleBLSForger P d params I hIJ A)
          (Qs + (Qs + Qro) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  rw [threshBLSEufCmaGame_eq_single P d params I hIJ hJ A]
  exact P.succProbability_eufCmaGame_blsTypedROMScheme_le d
    (threshToSingleBLSForger P d params I hIJ A)
    (callBounded_threshToSingleBLSForger P d params I hIJ hA)

end ThresholdEUFCMA

end Cslib.Crypto.Protocols.Threshold.BLS
