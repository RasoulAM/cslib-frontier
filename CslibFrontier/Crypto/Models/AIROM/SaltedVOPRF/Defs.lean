/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs

/-!
# Salted Random-Oracle VOPRF: Protocol, Correctness, Blindness, DLEQ, and Experiments

This module defines an RFC 9497-style Diffie-Hellman Verifiable Oblivious PRF (VOPRF) over a
scalar field `F` acting on a group `G` (an `F`-module, e.g. a prime-order elliptic-curve group),
with a public salt `a` prefixed to every random-oracle input:

* the client blinds `M = r * H_in(a, x)` with a uniform unit `r : F^x`;
* the server evaluates `Z = k * M` and attaches a Chaum-Pedersen DLEQ proof `(c, s)` with
  `c = H_dleq(a, (pk, M, Z, t1, t2))`, `t1 = t * g`, `t2 = t * M`, `s = t - c * k`;
* the client verifies the proof by recomputing `t1 = s * g + c * pk`, `t2 = s * M + c * Z`, and
  unblinds `N = r^-1 * Z`, finalizing `F(k, x) = H_out(a, (x, N))`.

The input hash `H_in : Salt -> X -> G` is an arbitrary public function. The finalize oracle
`H_out` is the random oracle of the `AI-ROM` / `BF-ROM` pseudorandomness experiments; its domain
`SaltedVOPRFDomain Salt X G` is the salted VRF domain with trivial public-key and proof
components, so that `H_out (a, (x, N))` is written `H (a, (), (x, N), ())`. The DLEQ challenge
oracle `H_dleq` is the random oracle of the separate DLEQ soundness experiment.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVOPRFDomain`, `Cslib.Crypto.AIROM.saltedVoprfEval`,
  `Cslib.Crypto.AIROM.saltedVoprfBlind`, `Cslib.Crypto.AIROM.saltedVoprfEvaluate`,
  `Cslib.Crypto.AIROM.saltedVoprfUnblind`, `Cslib.Crypto.AIROM.saltedVoprfFinalize`,
  `Cslib.Crypto.AIROM.saltedVoprfBlindSample`: PRF evaluation and blind-evaluate-unblind protocol.
* `Cslib.Crypto.AIROM.DleqDomain`, `Cslib.Crypto.AIROM.DleqRel`, `Cslib.Crypto.AIROM.DleqProof`,
  `Cslib.Crypto.AIROM.dleqProve`, `Cslib.Crypto.AIROM.dleqPoint`,
  `Cslib.Crypto.AIROM.dleqVerify`: salted Chaum-Pedersen DLEQ.
* `Cslib.Crypto.AIROM.DleqForgery`, `Cslib.Crypto.AIROM.dleqCheck`,
  `Cslib.Crypto.AIROM.dleqSoundExperiment`, `Cslib.Crypto.AIROM.dleqSoundGame`: malicious-server
  DLEQ soundness experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedVOPRFOnline`, `Cslib.Crypto.AIROM.SaltedVOPRFAdversary`,
  `Cslib.Crypto.AIROM.saltedVoprfPostLoop`, `Cslib.Crypto.AIROM.saltedVoprfTrackLoop`,
  `Cslib.Crypto.AIROM.saltedVoprfRealExperiment`, `Cslib.Crypto.AIROM.saltedVoprfIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedVoprfHitExperiment`, `Cslib.Crypto.AIROM.saltedVoprfRealGame`,
  `Cslib.Crypto.AIROM.saltedVoprfIdealGame`: adaptive pseudorandomness experiments and games.

## Main results

* `Cslib.Crypto.AIROM.saltedVoprfUnblind_evaluate_blind`,
  `Cslib.Crypto.AIROM.saltedVoprf_finalize_eq_eval`: exact blind-evaluate-unblind correctness.
* `Cslib.Crypto.AIROM.eval_saltedVoprfBlindSample_eq`: perfect client blindness (the blinded
  element is distributed independently of the input `x`).
* `Cslib.Crypto.AIROM.dleqVerify_prove`: DLEQ completeness.
* `Cslib.Crypto.AIROM.dleq_challenge_unique`, `Cslib.Crypto.AIROM.not_dleqRel_smul_iff`: DLEQ
  special soundness (unique valid challenge for false statements) and `Z != k * M` as falsity.
* `Cslib.Crypto.AIROM.isQueryBounded_dleqSoundExperiment`: DLEQ experiment query bound.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Blind-Evaluate-Unblind Protocol and Correctness -/

/-- Domain of the salted finalize random oracle `H_out (a, (x, N))`, written as the salted VRF
domain `Salt x Unit x (X x G) x Unit` with trivial public-key and proof components. -/
public abbrev SaltedVOPRFDomain (Salt X G : Type) : Type :=
  SaltedVRFDomain Salt Unit (X × G) Unit

section Protocol

variable {Salt X F G Out : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Client finalization `H_out (a, (x, N))` of the unblinded element `N` on input `x`. -/
@[expose] public def saltedVoprfFinalize (H : SaltedVOPRFDomain Salt X G → Out) (a : Salt)
    (x : X) (N : G) : Out :=
  H (a, (), (x, N), ())

/-- Direct PRF evaluation `F(k, x) = H_out (a, (x, k * H_in (a, x)))`. -/
@[expose] public def saltedVoprfEval (hashIn : Salt → X → G)
    (H : SaltedVOPRFDomain Salt X G → Out) (a : Salt) (k : F) (x : X) : Out :=
  saltedVoprfFinalize H a x (k • hashIn a x)

/-- Client blinding `M = r * h` of the hashed input `h` with the unit `r`. -/
@[expose] public def saltedVoprfBlind (r : Fˣ) (h : G) : G :=
  (r : F) • h

/-- Server evaluation `Z = k * M` of the blinded element `M` under the secret key `k`. -/
@[expose] public def saltedVoprfEvaluate (k : F) (M : G) : G :=
  k • M

/-- Client unblinding `N = r^-1 * Z` of the evaluated element `Z`. -/
@[expose] public def saltedVoprfUnblind (r : Fˣ) (Z : G) : G :=
  ((r⁻¹ : Fˣ) : F) • Z

/-- Unblinding the evaluation of a blinded element recovers `k * h`. -/
public theorem saltedVoprfUnblind_evaluate_blind (r : Fˣ) (k : F) (h : G) :
    saltedVoprfUnblind r (saltedVoprfEvaluate k (saltedVoprfBlind r h)) = k • h := by
  simp only [saltedVoprfUnblind, saltedVoprfEvaluate, saltedVoprfBlind, smul_smul]
  rw [mul_left_comm, Units.inv_mul, mul_one]

/-- **Exact correctness.** The client output of the blind-evaluate-unblind-finalize protocol equals
the direct PRF evaluation `F(k, x)` for every blinding unit `r`. -/
public theorem saltedVoprf_finalize_eq_eval (hashIn : Salt → X → G)
    (H : SaltedVOPRFDomain Salt X G → Out) (a : Salt) (k : F) (r : Fˣ) (x : X) :
    saltedVoprfFinalize H a x
        (saltedVoprfUnblind r (saltedVoprfEvaluate k (saltedVoprfBlind r (hashIn a x)))) =
      saltedVoprfEval hashIn H a k x := by
  rw [saltedVoprfUnblind_evaluate_blind]
  rfl

/-- Client blinding step: sample a uniform unit `r` and return `(r, r * H_in (a, x))`. -/
@[expose] public noncomputable def saltedVoprfBlindSample [Fintype F] [DecidableEq F]
    (hashIn : Salt → X → G) (a : Salt) (x : X) : ProbComp (Fˣ × G) := do
  let r ← $ᵗ Fˣ
  pure (r, saltedVoprfBlind r (hashIn a x))

private theorem map_blind_smul_eq [Fintype F] [DecidableEq F] (h : G) (u : Fˣ) :
    PMF.map (fun r : Fˣ => saltedVoprfBlind r ((u : F) • h)) (PMF.uniformOfFintype Fˣ) =
      PMF.map (fun r : Fˣ => saltedVoprfBlind r h) (PMF.uniformOfFintype Fˣ) := by
  have hcomp : (fun r : Fˣ => saltedVoprfBlind r ((u : F) • h)) =
      (fun r : Fˣ => saltedVoprfBlind r h) ∘ (Equiv.mulRight u) :=
    funext fun r => by simp [saltedVoprfBlind, smul_smul]
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]

/-- **Perfect client blindness.** If every element of `G` is a multiple of the generator `g` and
`H_in (a, x1)` and `H_in (a, x2)` are nonzero, the blinded element seen by the server has the same
distribution for `x1` and `x2`. -/
public theorem eval_saltedVoprfBlindSample_eq [Fintype F] [DecidableEq F] {g : G}
    (hgen : ∀ h : G, ∃ c : F, h = c • g) (hashIn : Salt → X → G) (a : Salt) (x₁ x₂ : X)
    (hIn₁ : hashIn a x₁ ≠ 0) (hIn₂ : hashIn a x₂ ≠ 0) :
    ProbComp.eval (Prod.snd <$> saltedVoprfBlindSample (F := F) hashIn a x₁) =
      ProbComp.eval (Prod.snd <$> saltedVoprfBlindSample (F := F) hashIn a x₂) := by
  have heval (x : X) : ProbComp.eval (Prod.snd <$> saltedVoprfBlindSample (F := F) hashIn a x) =
      PMF.map (fun r : Fˣ => saltedVoprfBlind r (hashIn a x)) (PMF.uniformOfFintype Fˣ) := by
    simp [saltedVoprfBlindSample, PMF.map, Function.comp_def]
  obtain ⟨c₁, hc₁⟩ := hgen (hashIn a x₁)
  obtain ⟨c₂, hc₂⟩ := hgen (hashIn a x₂)
  have hne₁ : c₁ ≠ 0 := fun h0 => hIn₁ (by rw [hc₁, h0, zero_smul])
  have hne₂ : c₂ ≠ 0 := fun h0 => hIn₂ (by rw [hc₂, h0, zero_smul])
  have hrel : hashIn a x₂ = ((Units.mk0 (c₂ / c₁) (div_ne_zero hne₂ hne₁) : Fˣ) : F) •
      hashIn a x₁ := by
    rw [Units.val_mk0, hc₁, hc₂, smul_smul, div_mul_cancel₀ _ hne₁]
  rw [heval, heval, hrel, map_blind_smul_eq]

end Protocol

/-! ### Salted Chaum-Pedersen DLEQ Proofs -/

section DLEQ

variable {Salt F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Domain `Salt x (pk, M, Z, t1, t2)` of the salted DLEQ challenge random oracle. -/
public abbrev DleqDomain (Salt G : Type) : Type :=
  Salt × G × G × G × G × G

/-- The DLEQ language: `(pk, M, Z)` is true for the generator `g` iff some scalar `k` satisfies
`pk = k * g` and `Z = k * M`. -/
public abbrev DleqRel (F : Type) {G : Type} [SMul F G] (g pk M Z : G) : Prop :=
  ∃ k : F, pk = k • g ∧ Z = k • M

/-- Chaum-Pedersen DLEQ proof `(c, s)`. -/
public structure DleqProof (F : Type) where
  /-- Fiat-Shamir challenge scalar `c = H_dleq (a, (pk, M, Z, t1, t2))`. -/
  c : F
  /-- Schnorr-style response scalar `s = t - c * k`. -/
  s : F
  deriving DecidableEq

/-- Honest Chaum-Pedersen prover with nonce `t`: `c = H_dleq (a, (k * g, M, k * M, t * g, t * M))`
and `s = t - c * k`. -/
@[expose] public def dleqProve (g : G) (H : DleqDomain Salt G → F) (a : Salt) (k : F) (M : G)
    (t : F) : DleqProof F :=
  let c := H (a, k • g, M, k • M, t • g, t • M)
  ⟨c, t - c * k⟩

/-- Verification query point `(a, (pk, M, Z, s * g + c * pk, s * M + c * Z))` recomputing the
commitments from the response `(c, s)`. -/
@[expose] public def dleqPoint (g : G) (a : Salt) (pk M Z : G) (c s : F) : DleqDomain Salt G :=
  (a, pk, M, Z, s • g + c • pk, s • M + c • Z)

/-- Public DLEQ verification: accept iff `H_dleq` at the recomputed point returns `c`. -/
@[expose] public def dleqVerify [DecidableEq F] (g : G) (H : DleqDomain Salt G → F) (a : Salt)
    (pk M Z : G) (c s : F) : Bool :=
  decide (H (dleqPoint g a pk M Z c s) = c)

/-- **DLEQ completeness.** Honest proofs for `(k * g, M, k * M)` verify for every oracle `H`,
salt `a`, and nonce `t`. -/
@[simp] public theorem dleqVerify_prove [DecidableEq F] (g : G) (H : DleqDomain Salt G → F)
    (a : Salt) (k : F) (M : G) (t : F) :
    dleqVerify g H a (k • g) M (k • M) (dleqProve g H a k M t).c (dleqProve g H a k M t).s =
      true := by
  have hcomm (c : F) (v : G) : (t - c * k) • v + c • (k • v) = t • v := by
    rw [sub_smul, smul_smul, sub_add_cancel]
  simp [dleqVerify, dleqProve, dleqPoint, hcomm]

/-- **DLEQ special soundness.** For a false statement `(pk, M, Z)`, every commitment `(t1, t2)`
admits at most one challenge `c` with a valid response. -/
public theorem dleq_challenge_unique {g pk M Z t₁ t₂ : G} (hL : ¬ DleqRel F g pk M Z)
    {c c' s s' : F} (h₁ : t₁ = s • g + c • pk) (h₂ : t₂ = s • M + c • Z)
    (h₁' : t₁ = s' • g + c' • pk) (h₂' : t₂ = s' • M + c' • Z) : c = c' := by
  by_contra hne
  have hd : c' - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsolve {u v : G} (h : s • u + c • v = s' • u + c' • v) :
      v = ((c' - c)⁻¹ * (s - s')) • u := by
    rw [mul_smul, eq_inv_smul_iff₀ hd, sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    rw [add_comm (c' • v), h, add_comm]
  exact hL ⟨(c' - c)⁻¹ * (s - s'), hsolve (h₁.symm.trans h₁'), hsolve (h₂.symm.trans h₂')⟩

/-- For a nonzero generator `g` and key `k`, the statement `(k * g, M, Z)` is false iff
`Z != k * M`. -/
public theorem not_dleqRel_smul_iff {g : G} (hg : g ≠ 0) {k : F} {M Z : G} :
    ¬ DleqRel F g (k • g) M Z ↔ Z ≠ k • M := by
  constructor
  · exact fun h hZ => h ⟨k, rfl, hZ⟩
  · rintro hZ ⟨k', hk, hZ'⟩
    have hkk : k = k' := smul_left_injective F hg hk
    exact hZ (hkk ▸ hZ')

/-- Output of a malicious DLEQ prover: statement `(pk, M, Z)` and response `(c, s)`. -/
public structure DleqForgery (F G : Type) where
  /-- Claimed public key `pk`. -/
  pk : G
  /-- Claimed blinded element `M`. -/
  M : G
  /-- Claimed evaluated element `Z`. -/
  Z : G
  /-- Claimed DLEQ challenge scalar `c`. -/
  c : F
  /-- Claimed DLEQ response scalar `s`. -/
  s : F

/-- Verification of a forgery `⟨pk, M, Z, c, s⟩` under salt `a`: query `H_dleq` at the recomputed
point and accept iff the statement is false and the reply equals `c`. -/
@[expose] public def dleqCheck [Fintype F] [DecidableEq F] [DecidableEq G] (g : G) (a : Salt) :
    DleqForgery F G → ProbOracleComp (fun _ : DleqDomain Salt G => F) Bool
  | ⟨pk, M, Z, c, s⟩ => do
    let c' ← ProbOracleComp.query (dleqPoint g a pk M Z c s)
    pure (decide (¬ DleqRel F g pk M Z ∧ c' = c))

/-- Salted DLEQ soundness experiment: a malicious prover receives a uniform salt `a` and wins iff
it outputs a valid proof for a false statement. -/
@[expose] public noncomputable def dleqSoundExperiment [Fintype Salt] [Nonempty Salt]
    [Fintype F] [DecidableEq F] [DecidableEq G] (g : G)
    (B : Salt → ProbOracleComp (fun _ : DleqDomain Salt G => F) (DleqForgery F G)) :
    ProbOracleComp (fun _ : DleqDomain Salt G => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let out ← B a
  dleqCheck g a out

/-- `(S, T)`-`AI-ROM` DLEQ soundness game. -/
@[expose] public noncomputable def dleqSoundGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] {S : ℕ} (g : G)
    (A : AIROMAdversary (DleqDomain Salt G) F S Salt (DleqForgery F G)) : Game :=
  airomGame (dleqSoundExperiment g) A

/-- `dleqSoundExperiment` makes at most `T + 1` queries for a `T`-query prover. -/
public theorem isQueryBounded_dleqSoundExperiment [Fintype Salt] [Nonempty Salt]
    [Fintype F] [DecidableEq F] [DecidableEq G] (g : G) {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : DleqDomain Salt G => F) (DleqForgery F G)}
    (hB : ∀ a, (B a).IsQueryBounded T) : (dleqSoundExperiment g B).IsQueryBounded (T + 1) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (hB a).bind (m := 1) fun out => ?_).mono
    (by omega)
  obtain ⟨pk, M, Z, c, s⟩ := out
  exact ((IsQueryBounded.query (dleqPoint g a pk M Z c s)).bind (m := 0) fun _ =>
    .pure _ 0).mono (by omega)

end DLEQ

/-! ### Adaptive VOPRF Pseudorandomness Interface and Experiments -/

/-- Online VOPRF adversary: on salt `a`, public key `pk = k * g`, and either `none` (initial
round), an evaluation reply `(F(k, x), k * H_in (a, x))`, or a challenge output, it returns a
`SaltedVRFAction` (evaluation request, fresh challenge, or final guess). -/
public abbrev SaltedVOPRFOnline (Salt X G Out State : Type) : Type :=
  SaltedVRFInput Salt G Out G State →
    ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out) (SaltedVRFAction X State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive VOPRF pseudorandomness. -/
public abbrev SaltedVOPRFAdversary (Salt X G Out State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedVOPRFDomain Salt X G) Out S (SaltedVRFInput Salt G Out G State)
    (SaltedVRFAction X State)

section Experiments

variable {Salt X F G Out State : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Post-challenge adaptive evaluation loop with remaining budget `r`: answers `eval x` with
`x != xStar` by `(F(k, x), k * H_in (a, x))`, and returns `false` on `eval xStar`, a second
challenge, or budget exhaustion. -/
@[expose] public noncomputable def saltedVoprfPostLoop [DecidableEq X] (g : G)
    (hashIn : Salt → X → G) (a : Salt) (k : F) (B : SaltedVOPRFOnline Salt X G Out State)
    (xStar : X) :
    ℕ → Option (State × ((Out × G) ⊕ Out)) →
      ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out) Bool
  | 0, st => do
    match ← B (a, k • g, st) with
    | .guess b => pure b
    | _ => pure false
  | r' + 1, st => do
    match ← B (a, k • g, st) with
    | .guess b => pure b
    | .challenge _ _ => pure false
    | .eval x st' =>
      if x = xStar then pure false
      else
        let N := k • hashIn a x
        let y ← ProbOracleComp.query (a, (), (x, N), ())
        saltedVoprfPostLoop g hashIn a k B xStar r' (some (st', .inl (y, N)))

/-- Unified adaptive `r`-evaluation-query VOPRF loop returning `(bit, chal)`, where
`chal = some xStar` records a valid fresh challenge `xStar not in log`. A fresh challenge receives
`F(k, xStar)` when `isReal = true` and an independent uniform output otherwise. -/
@[expose] public noncomputable def saltedVoprfTrackLoop [Fintype Out] [Nonempty Out]
    [DecidableEq X] (g : G) (hashIn : Salt → X → G) (isReal : Bool) (a : Salt) (k : F)
    (B : SaltedVOPRFOnline Salt X G Out State) :
    ℕ → List X → Option (State × ((Out × G) ⊕ Out)) →
      ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out) (Bool × Option X)
  | 0, log, st => do
    match ← B (a, k • g, st) with
    | .guess b => pure (b, none)
    | .eval _ _ => pure (false, none)
    | .challenge xStar stStar =>
      if xStar ∈ log then pure (false, none)
      else do
        let yStar ←
          if isReal then ProbOracleComp.query (a, (), (xStar, k • hashIn a xStar), ())
          else ProbOracleComp.sample ($ᵗ Out)
        let b ← saltedVoprfPostLoop g hashIn a k B xStar 0 (some (stStar, .inr yStar))
        pure (b, some xStar)
  | r' + 1, log, st => do
    match ← B (a, k • g, st) with
    | .guess b => pure (b, none)
    | .challenge xStar stStar =>
      if xStar ∈ log then pure (false, none)
      else do
        let yStar ←
          if isReal then ProbOracleComp.query (a, (), (xStar, k • hashIn a xStar), ())
          else ProbOracleComp.sample ($ᵗ Out)
        let b ← saltedVoprfPostLoop g hashIn a k B xStar (r' + 1) (some (stStar, .inr yStar))
        pure (b, some xStar)
    | .eval x st' =>
      let N := k • hashIn a x
      let y ← ProbOracleComp.query (a, (), (x, N), ())
      saltedVoprfTrackLoop g hashIn isReal a k B r' (x :: log) (some (st', .inl (y, N)))

variable [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq X]

/-- Real adaptive `q`-evaluation-query VOPRF pseudorandomness experiment. -/
@[expose] public noncomputable def saltedVoprfRealExperiment (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (q : ℕ) (B : SaltedVOPRFOnline Salt X G Out State) :
    ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample keyGen
  Prod.fst <$> saltedVoprfTrackLoop g hashIn true a k B q [] none

/-- Ideal adaptive `q`-evaluation-query VOPRF pseudorandomness experiment. -/
@[expose] public noncomputable def saltedVoprfIdealExperiment (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (q : ℕ) (B : SaltedVOPRFOnline Salt X G Out State) :
    ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample keyGen
  Prod.fst <$> saltedVoprfTrackLoop g hashIn false a k B q [] none

/-- Adaptive output-hitting experiment: runs the ideal experiment while logging random-oracle
queries and accepts iff `B` submits a fresh challenge `xStar` and queries the finalize point
`(a, (xStar, k * H_in (a, xStar)))` at any time. -/
@[expose] public noncomputable def saltedVoprfHitExperiment [DecidableEq Salt] [DecidableEq G]
    (g : G) (hashIn : Salt → X → G) (keyGen : ProbComp F) (q : ℕ)
    (B : SaltedVOPRFOnline Salt X G Out State) :
    ProbOracleComp (fun _ : SaltedVOPRFDomain Salt X G => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample keyGen
  let ((_, chal), log) ←
    (simulateState logHandler (saltedVoprfTrackLoop g hashIn false a k B q [] none)).run []
  match chal with
  | none => pure false
  | some xStar =>
    pure (log.any fun p => decide (p.1 = (a, (), (xStar, k • hashIn a xStar), ())))

variable [DecidableEq Salt] [Fintype X] [Fintype G] [DecidableEq G]

/-- Real `AI-ROM` adaptive `q`-evaluation-query VOPRF pseudorandomness game. -/
@[expose] public noncomputable def saltedVoprfRealGame {S : ℕ} (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (q : ℕ) (A : SaltedVOPRFAdversary Salt X G Out State S) : Game :=
  airomGame (saltedVoprfRealExperiment g hashIn keyGen q) A

/-- Ideal `AI-ROM` adaptive `q`-evaluation-query VOPRF pseudorandomness game. -/
@[expose] public noncomputable def saltedVoprfIdealGame {S : ℕ} (g : G) (hashIn : Salt → X → G)
    (keyGen : ProbComp F) (q : ℕ) (A : SaltedVOPRFAdversary Salt X G Out State S) : Game :=
  airomGame (saltedVoprfIdealExperiment g hashIn keyGen q) A

end Experiments

end Cslib.Crypto.AIROM
