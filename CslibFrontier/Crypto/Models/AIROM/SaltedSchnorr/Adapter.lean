/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr.Defs
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# `ROMSignature.Forger` Adapter for Salted Schnorr

Provides the `(a, pk)`-slice embedding `sliceHashPoint` and the adapter turning an adaptive
`q`-signing-query `SchnorrOnline` adversary into an explicit-coin `ROMSignature.Forger` on the
`(a, pk)`-slice against a fixed ambient oracle `H0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSchnorr.sliceHashPoint`: embedding `(m, R) |-> (R, m)` aligning
  `SigmaProtocol.fiatShamir` with the `(a, pk)`-slice of `SchnorrDomain`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.toForgerLoop`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.routeSlice`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.sliceForger`: adapter into `ROMSignature.Forger` on the
  `(a, pk)`-slice against a fixed ambient oracle `H0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSchnorr.isCostBounded_toForgerLoop_hash`: hash-cost bound
  `(rem + 1) * T` for `toForgerLoop`.
* `Cslib.Crypto.AIROM.SaltedSchnorr.callBounded_sliceForger`: `sliceForger` makes at most `q`
  signing calls and `(q + 1) * T` hash calls.
-/

namespace Cslib.Crypto.AIROM.SaltedSchnorr

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols

/-! ### Slice Embedding -/

/-- Embedding `(m, R) |-> (R, m)` matching `SigmaProtocol.fiatShamir` to the `(a, pk)`-slice
`G x M` of `SchnorrDomain Salt G M = Salt x G x (G x M)`. -/
@[expose] public def sliceHashPoint (M G : Type) : (M × G) ↪ (G × M) :=
  (Equiv.prodComm M G).toEmbedding

/-! ### Adapter to `ROMSignature.Forger` -/

section Adapter

variable {Salt G M State : Type} {p : ℕ}

/-- Convert the adaptive `rem`-signing-query loop of `B` into a `ProbOracleComp` over
`ROMSignature.ForgerSpec` on the full oracle domain `SchnorrDomain Salt G M`. If `B` requests an
extra signature once `rem = 0`, return the dummy candidate `(m, (0, 0))` so no `Nonempty M`
assumption is required. -/
@[expose] public def toForgerLoop [Zero G] (a : Salt) (pk : G)
    (B : SchnorrOnline Salt G M State p) :
    ℕ → Option (State × SchnorrSig G p) →
      ProbOracleComp (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
        (M × (G × ZMod p))
  | rem, st => do
    let resp ← ProbOracleComp.simulate
      (fun d => ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
        (.inr d))
      (B ⟨a, pk, st⟩)
    match resp with
    | .forge m sig => return (m, (sig.commit, sig.response))
    | .sign m st' =>
      match rem with
      | 0 => return (m, (0, 0))
      | rem' + 1 =>
        let (R, z) ← ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p))
          (.inl m)
        toForgerLoop a pk B rem' (some (st', ⟨R, z⟩))

private theorem isCostBounded_toForgerLoop_signing [Zero G] (a : Salt) (pk : G)
    (B : SchnorrOnline Salt G M State p) :
    ∀ (rem : ℕ) (st : Option (State × SchnorrSig G p)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.signingCost)
        (toForgerLoop a pk B rem st) rem
  | rem, st => by
    unfold toForgerLoop
    have hsim := ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
      (cost := fun _ => 0) (cost' := ROMSignature.signingCost)
      (handler := fun d => ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)) (.inr d))
      (fun d => OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost) (.inr (.inr d)))
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero
        (fun | .inl _ => rfl | .inr _ => rfl) (B ⟨a, pk, st⟩))
    refine (hsim.bind (m := rem) fun resp => ?_).mono (by omega)
    cases resp with
    | forge _ _ => exact .pure _ rem
    | sign m st' =>
      cases rem with
      | zero => exact .pure _ 0
      | succ rem' =>
        have hq := OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost)
          (spec := probOracleSpec
            (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)))
          (.inr (.inl m))
        exact (hq.bind fun (R, z) =>
          isCostBounded_toForgerLoop_signing a pk B rem' (some (st', ⟨R, z⟩))).mono (by
            simp [ROMSignature.signingCost, Nat.add_comm])

/-- `toForgerLoop a pk B rem st` makes at most `(rem + 1) * T` hash calls whenever `B` makes at
most `T` oracle queries per round. -/
public theorem isCostBounded_toForgerLoop_hash [Zero G] {T : ℕ} (a : Salt) (pk : G)
    {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × SchnorrSig G p)),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.hashCost)
        (toForgerLoop a pk B rem st) ((rem + 1) * T)
  | rem, st => by
    unfold toForgerLoop
    have hsim := ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
      (cost := fun _ => 1) (cost' := ROMSignature.hashCost)
      (handler := fun d => ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)) (.inr d))
      (fun d => OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost) (.inr (.inr d)))
      (hB ⟨a, pk, st⟩)
    refine (hsim.bind (m := rem * T) fun resp => ?_).mono (by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])
    cases resp with
    | forge _ _ => exact .pure _ (rem * T)
    | sign m st' =>
      cases rem with
      | zero => exact .pure _ (0 * T)
      | succ rem' =>
        have hq := OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost)
          (spec := probOracleSpec
            (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p)))
          (.inr (.inl m))
        exact (hq.bind fun (R, z) =>
          isCostBounded_toForgerLoop_hash a pk hB rem' (some (st', ⟨R, z⟩))).mono (by
            simp [ROMSignature.hashCost])

/-- Route full-domain `ForgerSpec` calls onto the `(a, pk)`-slice: signing calls pass through,
in-slice hash calls query the slice oracle `G x M`, and out-of-slice hash calls return `H0`. -/
@[expose] public def routeSlice [DecidableEq Salt] [DecidableEq G]
    (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p) :
    (r : M ⊕ SchnorrDomain Salt G M) →
      OracleComp (ROMSignature.ForgerSpec M (G × M) (G × ZMod p) (ZMod p))
        (ROMSignature.ForgerSpec M (SchnorrDomain Salt G M) (G × ZMod p) (ZMod p) r)
  | .inl m =>
    OracleComp.query (spec := ROMSignature.ForgerSpec M (G × M) (G × ZMod p) (ZMod p)) (Sum.inl m)
  | .inr (a', pk', x) =>
    if a' = a ∧ pk' = pk then
      OracleComp.query (spec := ROMSignature.ForgerSpec M (G × M) (G × ZMod p) (ZMod p)) (Sum.inr x)
    else pure (H₀ (a', pk', x))

/-- Explicit-coin `ROMSignature.Forger` on the `(a, pk)`-slice obtained by fixing the private coins
of `toForgerLoop a pk B q none` and answering out-of-slice queries with `H0`. -/
@[expose] public noncomputable def sliceForger
    [Zero G] [Fintype G] [DecidableEq Salt] [DecidableEq G] [NeZero p]
    (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p) (q : ℕ)
    (B : SchnorrOnline Salt G M State p) :
    ROMSignature.Forger G M (G × ZMod p) (G × M) (ZMod p) where
  Coins := ProbOracleComp.Coins (toForgerLoop a pk B q none)
  coins := @ProbOracleComp.coinLaw _ _ _ ROMSignature.forgerSpecFintype (toForgerLoop a pk B q none)
  forge _ ω :=
    OracleComp.substitute (routeSlice a pk H₀)
      (ProbOracleComp.fixCoins (toForgerLoop a pk B q none) ω)

/-- `sliceForger` makes at most `q` signing calls and `(q + 1) * T` hash calls whenever `B` makes
at most `T` oracle queries per round. -/
public theorem callBounded_sliceForger
    [Zero G] [Fintype G] [DecidableEq Salt] [DecidableEq G] [NeZero p]
    {q T : ℕ} (a : Salt) (pk : G) (H₀ : SchnorrDomain Salt G M → ZMod p)
    {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T) :
    (sliceForger a pk H₀ q B).CallBounded q ((q + 1) * T) := by
  intro _ ω
  dsimp only [sliceForger]
  rw [OracleComp.substitute_eq_interpret]
  refine ⟨?_, ?_⟩
  · refine (ProbOracleComp.isCostBounded_fixCoins
      (isCostBounded_toForgerLoop_signing a pk B q none) ω).interpret fun r => ?_
    rcases r with m | ⟨a', pk', x⟩
    · exact OracleComp.IsCostBounded.query (Sum.inl m)
    · dsimp only [routeSlice]
      split_ifs
      · exact OracleComp.IsCostBounded.query (Sum.inr x)
      · exact .pure _ 0
  · refine (ProbOracleComp.isCostBounded_fixCoins
      (isCostBounded_toForgerLoop_hash a pk hB q none) ω).interpret fun r => ?_
    rcases r with m | ⟨a', pk', x⟩
    · exact OracleComp.IsCostBounded.query (Sum.inl m)
    · dsimp only [routeSlice]
      split_ifs
      · exact OracleComp.IsCostBounded.query (Sum.inr x)
      · exact .pure _ 1

end Adapter

end Cslib.Crypto.AIROM.SaltedSchnorr
