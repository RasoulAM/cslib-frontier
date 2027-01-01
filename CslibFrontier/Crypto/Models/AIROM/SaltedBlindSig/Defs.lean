/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import Mathlib.Algebra.Group.Equiv.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Salted Full-Domain-Hash Blind Signatures: Definitions

Scheme, one-more unforgeability experiment, and chosen-target one-more inversion experiment for
salted full-domain-hash (`FDH`) blind signatures over an abstract keyed homomorphic trapdoor
bijection `f : PK -> MulEquiv G G` on a finite commutative group `G`, in the spirit of Chaum's RSA
blind signatures with the Bellare-Namprempre-Pointcheval-Semanko one-more inversion analysis.

A user holding message `m` under public key `pk` and per-key public salt `a` picks a uniform
blinding factor `r`, sends `y = f pk r * H (a, m)`, receives `s' = (f pk).symm y`, and unblinds
`sigma = s' * r^(-1) = (f pk).symm (H (a, m))`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigBlind`, `.blindSigSign`, `.blindSigUnblind`,
  `.blindSigVerify`: the blinding, signing, unblinding, and verification algorithms.
* `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigLoop`, `.blindSigExp`, `.blindSigGame`: the adaptive
  `q`-signing-query one-more unforgeability experiment and its `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedBlindSig.ctiOracle`, `.ctiWin`, `.ctiExp`: the chosen-target one-more
  inversion experiment over a keyed permutation family `f : PK -> Equiv X X` with labelled uniform
  targets `t : L -> X`; the winning check uses only the forward map.
* `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigRoHandler`, `.blindSigInvLoop`, `.blindSigInverter`,
  `.blindSigCoins`, `.blindSigCtiGame`: the explicit trapdoor-free reduction inverter, its coin
  distribution, and the resulting chosen-target one-more inversion game.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigVerify_unblind_sign`: exact correctness.
* `Cslib.Crypto.AIROM.SaltedBlindSig.isQueryBounded_blindSigExp`: experiment query bound.
* `Cslib.Crypto.AIROM.SaltedBlindSig.isQueryBounded_blindSigInverter`: reduction query bound.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Scheme and Correctness -/

/-- User blinding: `y = f pk r * H (a, m)` for blinding factor `r`. -/
@[expose] public def blindSigBlind {PK Salt M G : Type} [Mul G] (f : PK → G ≃* G)
    (H : Salt × M → G) (pk : PK) (a : Salt) (m : M) (r : G) : G :=
  f pk r * H (a, m)

/-- Signer response on a blinded value `y`: `(f pk).symm y`. -/
@[expose] public def blindSigSign {PK G : Type} [Mul G] (f : PK → G ≃* G) (pk : PK) (y : G) : G :=
  (f pk).symm y

/-- User unblinding: `sigma = s' * r^(-1)`. -/
@[expose] public def blindSigUnblind {G : Type} [Group G] (r s' : G) : G :=
  s' * r⁻¹

/-- Verification of `sigma` on `m` under `(pk, a)`: `f pk sigma = H (a, m)` (forward map only). -/
@[expose] public def blindSigVerify {PK Salt M G : Type} [Mul G] [DecidableEq G]
    (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt) (m : M) (σ : G) : Bool :=
  decide (f pk σ = H (a, m))

/-- Unblinding an honest signer response yields the deterministic salted FDH signature
`(f pk).symm (H (a, m))`, independent of the blinding factor. -/
public theorem blindSigUnblind_sign_blind {PK Salt M G : Type} [CommGroup G] (f : PK → G ≃* G)
    (H : Salt × M → G) (pk : PK) (a : Salt) (m : M) (r : G) :
    blindSigUnblind r (blindSigSign f pk (blindSigBlind f H pk a m r)) =
      (f pk).symm (H (a, m)) := by
  simp [blindSigUnblind, blindSigSign, blindSigBlind, map_mul, mul_comm]

/-- Exact correctness of blind signing: the unblinded signature always verifies. -/
@[simp] public theorem blindSigVerify_unblind_sign {PK Salt M G : Type} [CommGroup G]
    [DecidableEq G] (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt) (m : M) (r : G) :
    blindSigVerify f H pk a m (blindSigUnblind r (blindSigSign f pk (blindSigBlind f H pk a m r))) =
      true := by
  simp [blindSigVerify, blindSigUnblind_sign_blind]

/-! ### One-More Unforgeability Experiment -/

/-- Per-round input to a one-more forger: public key, public salt, and the adversary state with the
signer response to the previous blinded query, if any. -/
public structure BlindSigChallenge (PK Salt G State : Type) where
  /-- Public key of the trapdoor bijection family. -/
  pk : PK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Adversary state and signer response from the previous round, if any. -/
  reply : Option (State × G)

/-- One-more forger action: request a signer response on a blinded value, or output forgeries. -/
public inductive BlindSigQuery (M G State : Type) where
  /-- Request the signer response `(f pk).symm blinded`, passing `nextState` to the next round. -/
  | sign (blinded : G) (nextState : State)
  /-- Output the claimed message-signature forgeries. -/
  | forge (out : List (M × G))

/-- Verify every pair `(m, sigma)` of `out` by querying `H (a, m)` and checking
`f pk sigma = H (a, m)`. -/
@[expose] public def blindSigVerifyAll {PK Salt M G : Type} [Mul G] [DecidableEq G]
    (f : PK → G ≃* G) (pk : PK) (a : Salt) :
    List (M × G) → ProbOracleComp (fun _ : Salt × M => G) Bool
  | [] => pure true
  | (m, σ) :: rest => do
    let h ← ProbOracleComp.query (a, m)
    let b ← blindSigVerifyAll f pk a rest
    return (decide (f pk σ = h) && b)

/-- Adaptive one-more unforgeability loop with `r` remaining signer queries, `used` answered signer
queries, and the previous reply `st`. A forgery list `out` wins iff it has exactly `used + 1`
pairwise distinct messages and every signature verifies. -/
@[expose] public noncomputable def blindSigLoop {PK Salt M G State : Type} [Mul G]
    [DecidableEq M] [DecidableEq G] (f : PK → G ≃* G) (pk : PK) (a : Salt)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    ℕ → ℕ → Option (State × G) → ProbOracleComp (fun _ : Salt × M => G) Bool
  | r, used, st => do
    match ← B ⟨pk, a, st⟩ with
    | .forge out =>
      if out.length = used + 1 ∧ (out.map Prod.fst).Nodup then blindSigVerifyAll f pk a out
      else return false
    | .sign y st' =>
      match r with
      | 0 => return false
      | r' + 1 => blindSigLoop f pk a B r' (used + 1) (some (st', (f pk).symm y))

/-- One-more unforgeability experiment with at most `q` signer queries: samples a uniform key
`pk <- PK` and a uniform public salt `a <- Salt`, then runs `blindSigLoop`. -/
@[expose] public noncomputable def blindSigExp {PK Salt M G State : Type} [Mul G]
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq G]
    (f : PK → G ≃* G) (q : ℕ)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    ProbOracleComp (fun _ : Salt × M => G) Bool := do
  let pk ← ProbOracleComp.sample ($ᵗ PK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  blindSigLoop f pk a B q 0 none

/-- The `AI-ROM` one-more unforgeability game for salted FDH blind signatures. -/
@[expose] public noncomputable def blindSigGame {PK Salt M G State : Type} [Mul G]
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype G] [Nonempty G] [DecidableEq G]
    {S : ℕ} (f : PK → G ≃* G) (q : ℕ)
    (A : AIROMAdversary (Salt × M) G S (BlindSigChallenge PK Salt G State)
      (BlindSigQuery M G State)) : Game :=
  airomGame (blindSigExp f q) A

private theorem isQueryBounded_blindSigVerifyAll {PK Salt M G : Type} [Mul G] [DecidableEq G]
    (f : PK → G ≃* G) (pk : PK) (a : Salt) :
    ∀ out : List (M × G), (blindSigVerifyAll f pk a out).IsQueryBounded out.length
  | [] => .pure _ 0
  | (m, σ) :: rest => by
    unfold blindSigVerifyAll
    refine ((IsQueryBounded.query (a, m)).bind fun _ =>
      (isQueryBounded_blindSigVerifyAll f pk a rest).bind fun _ => .pure _ 0).mono ?_
    simp [Nat.add_comm]

private theorem isQueryBounded_blindSigLoop {PK Salt M G State : Type} [Mul G]
    [DecidableEq M] [DecidableEq G] {T : ℕ} (f : PK → G ≃* G) (pk : PK) (a : Salt)
    {B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r used : ℕ) (st : Option (State × G)),
      (blindSigLoop f pk a B r used st).IsQueryBounded ((r + 1) * T + used + r + 1)
  | r, used, st => by
    unfold blindSigLoop
    refine ((hB ⟨pk, a, st⟩).bind (m := r * T + used + r + 1) fun resp => ?_).mono (by
      ring_nf
      omega)
    cases resp with
    | forge out =>
      dsimp only
      by_cases hw : out.length = used + 1 ∧ (out.map Prod.fst).Nodup
      · rw [ite_eq_left hw]
        exact (isQueryBounded_blindSigVerifyAll f pk a out).mono (by omega)
      · rw [ite_eq_right hw]
        exact .pure _ _
    | sign y st' =>
      cases r with
      | zero => exact .pure _ _
      | succ r' =>
        exact (isQueryBounded_blindSigLoop f pk a hB r' (used + 1)
          (some (st', (f pk).symm y))).mono (by
            ring_nf
            omega)

/-- `blindSigExp f q` lifts a per-round `T`-query forger to a `((q + 1) * (T + 1))`-query
experiment (at most `(q + 1) * T` forger queries plus `q + 1` verification queries). -/
public theorem isQueryBounded_blindSigExp {PK Salt M G State : Type} [Mul G]
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq M] [DecidableEq G]
    {q T : ℕ} (f : PK → G ≃* G)
    {B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (blindSigExp f q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold blindSigExp
  refine ((IsQueryBounded.sample ($ᵗ PK)).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_blindSigLoop f pk a hB q 0 none).mono ?_
  ring_nf
  omega

/-! ### Chosen-Target One-More Inversion Experiment -/

/-- Chosen-target one-more inversion oracle: a target query `.inl l` returns the uniform target
`t l`, and an inversion query `.inr y` returns `(f pk).symm y` and increments the inversion
count. -/
@[expose] public def ctiOracle {PK L X : Type} (f : PK → X ≃ X) (pk : PK) (t : L → X) :
    (L ⊕ X) → StateT ℕ ProbComp X
  | .inl l => pure (t l)
  | .inr y => fun n => pure ((f pk).symm y, n + 1)

/-- Chosen-target one-more inversion winning check (forward map only): after `n` inversion queries,
`out` must contain exactly `n + 1` pairwise distinct labels `l` with `fwd pk x = t l`. -/
@[expose] public def ctiWin {PK L X : Type} [DecidableEq L] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (t : L → X) (n : ℕ) (out : List (L × X)) : Bool :=
  decide (out.length = n + 1 ∧ (out.map Prod.fst).Nodup) &&
    out.all fun p => decide (fwd pk p.2 = t p.1)

/-- Chosen-target one-more inversion experiment for an inverter `R` with explicit coins `k <- rho`:
samples a uniform key `pk <- PK` and uniform labelled targets `t <- L -> X`, runs `R k pk` against
`ctiOracle f pk t`, and checks `ctiWin`. -/
@[expose] public noncomputable def ctiExp {PK L X κ : Type} [Fintype PK] [Nonempty PK]
    [Fintype L] [DecidableEq L] [Fintype X] [Nonempty X] [DecidableEq X]
    (f : PK → X ≃ X) (ρ : PMF κ)
    (R : κ → PK → ProbOracleComp (fun _ : L ⊕ X => X) (List (L × X))) : Game :=
  ρ.bind fun k => (PMF.uniformOfFintype PK).bind fun pk => (uniformOracle L X).bind fun t =>
    ProbComp.eval (((R k pk).runState (ctiOracle f pk t)).run 0 >>= fun z =>
      pure (ctiWin (fun pk x => f pk x) pk t z.2 z.1))

/-! ### Explicit Trapdoor-Free Reduction -/

/-- Random-oracle handler of the reduction: salt-`a` queries become target queries, and all other
salts are answered from the hardwired table `H0`. -/
@[expose] public def blindSigRoHandler {Salt M G : Type} [DecidableEq Salt] (a : Salt)
    (H0 : Salt × M → G) : (Salt × M) → ProbOracleComp (fun _ : M ⊕ G => G) G :=
  fun (a', m) => if a' = a then ProbOracleComp.query (.inl m) else pure (H0 (a', m))

/-- Reduction loop: simulates the forger's random oracle via `blindSigRoHandler`, forwards every
blinded query to the inversion oracle, and outputs the forgeries as labelled preimages. -/
@[expose] public def blindSigInvLoop {PK Salt M G State : Type} [DecidableEq Salt]
    (pk : PK) (a : Salt) (H0 : Salt × M → G)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : M ⊕ G => G) (List (M × G))
  | r, st => do
    match ← (B ⟨pk, a, st⟩).simulate (blindSigRoHandler a H0) with
    | .forge out => return out
    | .sign y st' =>
      match r with
      | 0 => return []
      | r' + 1 => do
        let x ← ProbOracleComp.query (.inr y)
        blindSigInvLoop pk a H0 B r' (some (st', x))

/-- The explicit chosen-target one-more inversion reduction with coins `(a, H0)`. -/
@[expose] public def blindSigInverter {PK Salt M G State : Type} [DecidableEq Salt] (q : ℕ)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    Salt × (Salt × M → G) → PK → ProbOracleComp (fun _ : M ⊕ G => G) (List (M × G)) :=
  fun (a, H0) pk => blindSigInvLoop pk a H0 B q none

/-- Coins of the reduction: a uniform salt `a <- Salt` and an off-slice table `H0 <- O.toPMF`. -/
@[expose] public noncomputable def blindSigCoins {Salt M G : Type} [Fintype Salt] [Nonempty Salt]
    [Fintype M] [DecidableEq Salt] [DecidableEq M] [Fintype G] [Nonempty G] {P : ℕ}
    (O : BitFixingOracle (Salt × M) G P) : PMF (Salt × (Salt × M → G)) :=
  (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.map fun H0 => (a, H0)

/-- The chosen-target one-more inversion game running `ctiExp` with coins `blindSigCoins O` and
the explicit trapdoor-free reduction `blindSigInverter q B`. Carries no adversary efficiency class
or inverter efficiency witness (only the query bound `isQueryBounded_blindSigInverter`), so
bounding it directly is a reduction step rather than a standalone computational hardness
assumption. -/
@[expose] public noncomputable def blindSigCtiGame {PK Salt M G State : Type} [Mul G]
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype G] [Nonempty G] [DecidableEq G]
    {P : ℕ} (f : PK → G ≃* G) (q : ℕ) (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) : Game :=
  ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B)

private theorem isQueryBounded_blindSigInvLoop {PK Salt M G State : Type} [DecidableEq Salt]
    {T : ℕ} (pk : PK) (a : Salt) (H0 : Salt × M → G)
    {B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × G)),
      (blindSigInvLoop pk a H0 B r st).IsQueryBounded ((r + 1) * T + r)
  | r, st => by
    unfold blindSigInvLoop
    have hsim : ((B ⟨pk, a, st⟩).simulate (blindSigRoHandler a H0)).IsQueryBounded T :=
      (hB ⟨pk, a, st⟩).simulate fun ⟨a', m⟩ => by
        by_cases ha : a' = a
        · simpa [blindSigRoHandler, ha] using IsQueryBounded.query (spec := fun _ : M ⊕ G => G)
            (Sum.inl m)
        · simpa [blindSigRoHandler, ha] using
            (OracleComp.IsCostBounded.pure (H0 (a', m)) 1 :
              (pure (H0 (a', m)) : ProbOracleComp (fun _ : M ⊕ G => G) G).IsQueryBounded 1)
    refine (hsim.bind (m := r * T + r) fun resp => ?_).mono (by
      ring_nf
      omega)
    cases resp with
    | forge out => exact .pure _ _
    | sign y st' =>
      cases r with
      | zero => exact .pure _ _
      | succ r' =>
        have h := (IsQueryBounded.query (Sum.inr y)).bind (m := (r' + 1) * T + r') fun x =>
          isQueryBounded_blindSigInvLoop pk a H0 hB r' (some (st', x))
        refine h.mono ?_
        ring_nf
        omega

/-- The reduction inverter makes at most `(q + 1) * T + q` oracle queries in total (at most
`(q + 1) * T` target queries plus `q` inversion queries). -/
public theorem isQueryBounded_blindSigInverter {PK Salt M G State : Type} [DecidableEq Salt]
    {q T : ℕ}
    {B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)}
    (hB : ∀ c, (B c).IsQueryBounded T) (k : Salt × (Salt × M → G)) (pk : PK) :
    (blindSigInverter q B k pk).IsQueryBounded ((q + 1) * T + q) := by
  obtain ⟨a, H0⟩ := k
  exact isQueryBounded_blindSigInvLoop pk a H0 hB q none

end Cslib.Crypto.AIROM.SaltedBlindSig
