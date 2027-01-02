/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Salted Random-Oracle Schnorr Signatures: Definitions, HVZK, and Special Soundness

This module defines salted random-oracle Schnorr signatures over an abstract `ZMod p`-module `G`
with base point `g : G` and random oracle `H : Salt x G x G x M -> ZMod p`:

* Key generation: sample `sk <- ZMod p` uniformly and set `pk := sk * g`, with public salt
  `a <- Salt`.
* Signing (`schnorrSign`): given nonce `r : ZMod p` and message `m : M`, set `R := r * g`,
  `c := H (a, pk, R, m)`, and `z := r + c * sk`, returning `(R, z)`.
* Verification (`schnorrVerify`): accept `(R, z)` on `m` under `(a, pk)` iff
  `z * g = R + H (a, pk, R, m) * pk`.

It reuses `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`, `linearSimulate`, `schnorr_specialHVZK`,
and `schnorr_specialSoundness` to establish the `ProbComp` honest-verifier zero-knowledge transcript
simulator `(c * (-pk) + z * g, c, z)` and 2-special-soundness discrete-logarithm extraction
`(z1 - z2) / (c1 - c2) = sk` (for prime `p` and `g != 0`), and defines the adaptive
`q`-signing-query `EUF-CMA` experiment and `AI-ROM` game together with its exact query bound.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSchnorr.SchnorrDomain`: oracle domain `Salt x G x G x M` (right-nested
  as `Salt x G x (G x M)` to match `Cslib.Crypto.AIROM.plantOracle` on the `(a, pk)`-slice).
* `Cslib.Crypto.AIROM.SaltedSchnorr.SchnorrSig`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.SchnorrChallenge`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.SchnorrQuery`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.SchnorrOnline`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.SchnorrAdversary`: signature, round-input, action, and
  adversary types.
* `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrSign`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrVerify`: deterministic-nonce signing and verification.
* `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrSimulate`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrSimTranscript`: `SigmaProtocol.linearSimulate`
  specialization and `ProbComp` HVZK transcript sampler.
* `Cslib.Crypto.AIROM.SaltedSchnorr.saltedSchnorrLoop`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.saltedSchnorrExperiment`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.saltedSchnorrGame`: adaptive `q`-signing-query `EUF-CMA` loop,
  experiment, and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrVerify_sign`: exact verification correctness.
* `Cslib.Crypto.AIROM.SaltedSchnorr.eval_schnorrSimTranscript_eq_simulateConversation`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.eval_schnorrSimTranscript_eq_honest`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.schnorrSimTranscript_accepts`: perfect HVZK distribution match
  and acceptance of simulated transcripts.
* `Cslib.Crypto.AIROM.SaltedSchnorr.schnorr_extract_smul`,
  `Cslib.Crypto.AIROM.SaltedSchnorr.schnorr_extract_eq_sk`: 2-special-soundness discrete-logarithm
  extraction.
* `Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_saltedSchnorrExperiment`: experiment query
  bound `(q + 1) * (T + 1)`.
-/

namespace Cslib.Crypto.AIROM.SaltedSchnorr

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open scoped NNReal Probability

/-! ### Domain, Records, and Scheme Correctness -/

/-- Random-oracle domain `Salt x G x G x M` for salted Schnorr signatures, encoding
`(salt, pk, commit, msg)`. Right-association `Salt x G x (G x M)` aligns directly with
`Cslib.Crypto.AIROM.plantOracle` on each `(salt, pk)`-slice. -/
public abbrev SchnorrDomain (Salt G M : Type) : Type := Salt × G × G × M

/-- A Schnorr signature consisting of the commitment `commit = r * g` and scalar response
`response = r + c * sk`. -/
public structure SchnorrSig (G : Type) (p : ℕ) where
  /-- Nonce commitment `R = r * g`. -/
  commit : G
  /-- Scalar response `z = r + c * sk`. -/
  response : ZMod p
  deriving DecidableEq

/-- Per-round input delivered to an adaptive `EUF-CMA` salted Schnorr adversary: the public salt,
public key, and optional `(state, signature)` reply from the previous signing query. -/
public structure SchnorrChallenge (Salt G State : Type) (p : ℕ) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public verification key `pk = sk * g`. -/
  pk : G
  /-- Saved adversary state and signature returned by the previous signing query, if any. -/
  reply : Option (State × SchnorrSig G p)

/-- Adaptive `EUF-CMA` adversary action: either request a signature on `msg` carrying `nextState`,
or submit a candidate forgery `(msg, sig)`. -/
public inductive SchnorrQuery (G M State : Type) (p : ℕ) where
  /-- Request a signature on `msg`, passing `nextState` to the next round. -/
  | sign (msg : M) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : M) (sig : SchnorrSig G p)

/-- Online adversary callback for adaptive `EUF-CMA` salted Schnorr signatures. -/
public abbrev SchnorrOnline (Salt G M State : Type) (p : ℕ) : Type :=
  SchnorrChallenge Salt G State p →
    ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) (SchnorrQuery G M State p)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive `EUF-CMA` salted Schnorr signatures. -/
public abbrev SchnorrAdversary (Salt G M State : Type) (p S : ℕ) : Type :=
  AIROMAdversary (SchnorrDomain Salt G M) (ZMod p) S
    (SchnorrChallenge Salt G State p) (SchnorrQuery G M State p)

/-- Salted Schnorr signing with explicit nonce `r`: sets `pk := sk * g`, `R := r * g`,
`c := H (a, pk, R, m)`, and returns `(R, r + c * sk)`. -/
@[expose] public def schnorrSign {Salt G M : Type} {p : ℕ} [AddCommGroup G] [Module (ZMod p) G]
    (g : G) (H : SchnorrDomain Salt G M → ZMod p) (a : Salt) (sk r : ZMod p) (m : M) :
    SchnorrSig G p :=
  let pk := sk • g
  let R := r • g
  let c := H (a, pk, R, m)
  ⟨R, r + c * sk⟩

/-- Salted Schnorr verification: accepts `sig` on `m` under `(a, pk)` iff
`sig.response * g = sig.commit + H (a, pk, sig.commit, m) * pk`. -/
@[expose] public def schnorrVerify {Salt G M : Type} {p : ℕ}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (g : G) (H : SchnorrDomain Salt G M → ZMod p) (a : Salt) (pk : G) (m : M)
    (sig : SchnorrSig G p) : Bool :=
  decide (sig.response • g = sig.commit + H (a, pk, sig.commit, m) • pk)

/-- Exact verification correctness of salted Schnorr signatures. -/
@[simp] public theorem schnorrVerify_sign {Salt G M : Type} {p : ℕ}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (g : G) (H : SchnorrDomain Salt G M → ZMod p) (a : Salt) (sk r : ZMod p) (m : M) :
    schnorrVerify g H a (sk • g) m (schnorrSign g H a sk r m) = true := by
  simp only [schnorrVerify, schnorrSign, decide_eq_true_eq, add_smul, mul_smul]

/-! ### Honest-Verifier Zero Knowledge and 2-Special Soundness -/

section SigmaProperties

variable {p : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]

/-- `SigmaProtocol.linearSimulate` specialized to Schnorr's protocol with full challenge space
`ZMod p`. -/
public noncomputable abbrev schnorrSimulate [NeZero p] (g : G) :
    G → ZMod p → PMF (G × ZMod p) :=
  SigmaProtocol.linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod p) G g) id
    (Function.Embedding.refl (ZMod p))

/-- Honest-verifier zero-knowledge transcript simulator as a closed `ProbComp`: samples uniform
`(c, z)` in `ZMod p` and outputs `(c * (-pk) + z * g, c, z)` without using the secret key. -/
@[expose] public noncomputable def schnorrSimTranscript [NeZero p] (g pk : G) :
    ProbComp (G × ZMod p × ZMod p) := do
  let c ← $ᵗ ZMod p
  let z ← $ᵗ ZMod p
  return (c • (-pk) + z • g, c, z)

/-- `schnorrSimTranscript` evaluates to `SigmaProtocol.simulateConversation (schnorrSimulate g)`. -/
public theorem eval_schnorrSimTranscript_eq_simulateConversation [NeZero p] (g pk : G) :
    ProbComp.eval (schnorrSimTranscript (p := p) g pk) =
      SigmaProtocol.simulateConversation (schnorrSimulate (p := p) g) pk := by
  simp only [schnorrSimTranscript, SigmaProtocol.simulateConversation, schnorrSimulate,
    SigmaProtocol.linearSimulate, LinearMap.toSpanSingleton_apply, id_eq,
    Function.Embedding.refl_apply, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    pmf_norm, smul_neg, neg_add_eq_sub]

/-- **Perfect HVZK.** For every secret key `sk : ZMod p`, `schnorrSimTranscript g (sk * g)` has the
exact distribution of an honest Schnorr transcript `(r * g, c, r + c * sk)` for independent uniform
`r, c : ZMod p`, reusing `SigmaProtocol.schnorr_specialHVZK`. -/
public theorem eval_schnorrSimTranscript_eq_honest [NeZero p] (g : G) (sk : ZMod p) :
    ProbComp.eval (schnorrSimTranscript g (sk • g)) =
      (PMF.uniformOfFintype (ZMod p)).bind fun r =>
        (PMF.uniformOfFintype (ZMod p)).map fun c => (r • g, c, r + c * sk) := by
  classical
  rw [eval_schnorrSimTranscript_eq_simulateConversation, SigmaProtocol.simulateConversation]
  have hconv := (SigmaProtocol.schnorr_specialHVZK
    (ι := Function.Embedding.refl (ZMod p)) (g := g)).conversation_eq (x := sk) (y := sk • g) rfl
  refine hconv.symm.trans ?_
  simp only [SigmaProtocol.conversation, SigmaProtocol.schnorr, SigmaProtocol.linear,
    LinearMap.toSpanSingleton_apply, Function.Embedding.refl_apply, smul_eq_mul, pmf_norm]
  rfl

/-- Every transcript `(R, c, z)` in the support of `schnorrSimTranscript g pk` satisfies the
Schnorr verification equation `z * g = R + c * pk`. -/
public theorem schnorrSimTranscript_accepts [NeZero p] (g pk : G) {R : G} {c z : ZMod p}
    (h : (R, c, z) ∈ (ProbComp.eval (schnorrSimTranscript g pk)).support) :
    z • g = R + c • pk := by
  simp only [schnorrSimTranscript, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨c', -, z', -, rfl, rfl, rfl⟩ := h
  rw [smul_neg, neg_add_eq_sub, sub_add_cancel]

/-- **2-special soundness (relation form).** Over prime `p`, two accepting Schnorr transcripts
`(R, c1, z1)` and `(R, c2, z2)` sharing commitment `R` with `c1 != c2` yield a discrete logarithm
`(z1 - z2) / (c1 - c2)` of `pk` base `g`, reusing `SigmaProtocol.schnorr_specialSoundness`. -/
public theorem schnorr_extract_smul [Fact p.Prime] (g pk R : G) {c₁ c₂ : ZMod p}
    (z₁ z₂ : ZMod p) (hc : c₁ ≠ c₂)
    (h₁ : z₁ • g = R + c₁ • pk) (h₂ : z₂ • g = R + c₂ • pk) :
    ((z₁ - z₂) / (c₁ - c₂)) • g = pk := by
  classical
  have h := SigmaProtocol.schnorr_specialSoundness
    (ι := Function.Embedding.refl (ZMod p)) (g := g) pk R c₁ z₁ c₂ z₂ hc
    (by simpa [SigmaProtocol.schnorr_accepts_iff] using h₁)
    (by simpa [SigmaProtocol.schnorr_accepts_iff] using h₂)
  simpa only [SigmaProtocol.linearExtract, Function.Embedding.refl_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm (c₁ - c₂)⁻¹] using h

/-- **2-special soundness (exact secret-key recovery).** Over prime `p` with nonzero generator
`g != 0`, two accepting Schnorr transcripts for `pk = sk * g` sharing commitment `R` with `c1 != c2`
recover `sk = (z1 - z2) / (c1 - c2)` uniquely. -/
public theorem schnorr_extract_eq_sk [Fact p.Prime] {g : G} (hg : g ≠ 0) (sk : ZMod p) (R : G)
    {c₁ c₂ : ZMod p} (z₁ z₂ : ZMod p) (hc : c₁ ≠ c₂)
    (h₁ : z₁ • g = R + c₁ • (sk • g)) (h₂ : z₂ • g = R + c₂ • (sk • g)) :
    (z₁ - z₂) / (c₁ - c₂) = sk :=
  smul_left_injective (ZMod p) hg (schnorr_extract_smul g (sk • g) R z₁ z₂ hc h₁ h₂)

end SigmaProperties

/-! ### Adaptive `EUF-CMA` Experiment and `AI-ROM` Game -/

section Experiment

variable {Salt G M State : Type} [AddCommGroup G]

/-- Adaptive `rem`-signing-query `EUF-CMA` loop for salted Schnorr signatures under public salt `a`
and secret key `sk` (`pk = sk * g`). Each `.sign m st'` draws a fresh uniform nonce `r <- ZMod p`,
queries `c := H (a, pk, r * g, m)`, records `m` in `log`, and replies with `(r * g, r + c * sk)`
(returning `false` once `rem = 0`). A `.forge m sig` queries `c := H (a, pk, sig.commit, m)` and
accepts iff `m not in log` and `sig.response * g = sig.commit + c * pk`. -/
@[expose] public noncomputable def saltedSchnorrLoop {p : ℕ} [NeZero p] [Module (ZMod p) G]
    [DecidableEq G] [DecidableEq M]
    (g : G) (a : Salt) (sk : ZMod p) (B : SchnorrOnline Salt G M State p) :
    ℕ → List M → Option (State × SchnorrSig G p) →
      ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) Bool
  | rem, log, st => do
    let pk := sk • g
    match ← B ⟨a, pk, st⟩ with
    | .forge m sig =>
      let c ← ProbOracleComp.query (a, pk, sig.commit, m)
      return decide (m ∉ log ∧ sig.response • g = sig.commit + c • pk)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.sample ($ᵗ ZMod p)
        let R := r • g
        let c ← ProbOracleComp.query (a, pk, R, m)
        saltedSchnorrLoop g a sk B rem' (m :: log) (some (st', ⟨R, r + c * sk⟩))

/-- Salted Schnorr `EUF-CMA` experiment with `q` adaptive signing queries: samples a uniform public
salt `a <- Salt` and uniform secret key `sk <- ZMod p`, then runs
`saltedSchnorrLoop g a sk B q [] none`. -/
@[expose] public noncomputable def saltedSchnorrExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq G] [DecidableEq M]
    (p : ℕ) [NeZero p] [Module (ZMod p) G] (g : G) (q : ℕ)
    (B : SchnorrOnline Salt G M State p) :
    ProbOracleComp (fun _ : SchnorrDomain Salt G M => ZMod p) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ ZMod p)
  saltedSchnorrLoop g a sk B q [] none

/-- The `AI-ROM` `EUF-CMA` game for salted Schnorr signatures with `q` adaptive signing queries. -/
@[expose] public noncomputable def saltedSchnorrGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
    {S : ℕ} (p : ℕ) [NeZero p] [Module (ZMod p) G] (g : G) (q : ℕ)
    (A : SchnorrAdversary Salt G M State p S) : Game :=
  airomGame (saltedSchnorrExperiment p g q) A

private theorem isQueryBounded_saltedSchnorrLoop {p T : ℕ} [NeZero p] [Module (ZMod p) G]
    [DecidableEq G] [DecidableEq M]
    (g : G) (a : Salt) (sk : ZMod p) {B : SchnorrOnline Salt G M State p}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SchnorrSig G p)),
      (saltedSchnorrLoop g a sk B rem log st).IsQueryBounded ((rem + 1) * (T + 1))
  | 0, log, st => by
    unfold saltedSchnorrLoop
    refine ((hB ⟨a, sk • g, st⟩).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | forge m sig => exact (IsQueryBounded.query (a, sk • g, sig.commit, m)).bind fun _ => .pure _ 0
    | sign _ _ => exact .pure false 1
  | rem' + 1, log, st => by
    unfold saltedSchnorrLoop
    have heq : T + (0 + (1 + (rem' + 1) * (T + 1))) = (rem' + 2) * (T + 1) := by ring
    refine ((hB ⟨a, sk • g, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge m sig =>
      exact ((IsQueryBounded.query (a, sk • g, sig.commit, m)).bind fun _ => .pure _ 0).mono
        (by omega)
    | sign m st' =>
      exact (IsQueryBounded.sample ($ᵗ ZMod p)).bind fun r =>
        (IsQueryBounded.query (a, sk • g, r • g, m)).bind fun c =>
          isQueryBounded_saltedSchnorrLoop g a sk hB rem' (m :: log)
            (some (st', ⟨r • g, r + c * sk⟩))

/-- `saltedSchnorrExperiment p g q` lifts a per-round `T`-query adversary to a
`((q + 1) * (T + 1))`-query experiment (`q + 1` adversary rounds, at most `q` signing queries, and
at most `1` final verification query). -/
public theorem isQueryBounded_saltedSchnorrExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq G] [DecidableEq M]
    {p q T : ℕ} [NeZero p] [Module (ZMod p) G] (g : G)
    {B : SchnorrOnline Salt G M State p} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSchnorrExperiment p g q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedSchnorrExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod p)).bind fun sk =>
      isQueryBounded_saltedSchnorrLoop g a sk hB q [] none

end Experiment

/-! ### Valid and Invalid Signature Sanity Witnesses -/

private example :
    let H : SchnorrDomain Unit (ZMod 5) Bool → ZMod 5 := fun _ => 2
    schnorrVerify (1 : ZMod 5) H () ((3 : ZMod 5) • (1 : ZMod 5)) true
        (schnorrSign (1 : ZMod 5) H () 3 4 true) = true ∧
      schnorrVerify (1 : ZMod 5) H () ((3 : ZMod 5) • (1 : ZMod 5)) true ⟨0, 0⟩ = false := by
  refine ⟨schnorrVerify_sign _ _ _ _ _ _, ?_⟩
  decide

end Cslib.Crypto.AIROM.SaltedSchnorr
