/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.HashFamily

/-!
# Salted Random-Oracle GCM-Style Nonce-Based AEAD: Definitions and Query Bounds

This module defines a domain-separated, nonce-based, salted random-oracle CTR + almost-XOR-universal
(`AXU`) hash AEAD scheme (GCM-style), its adaptive `INT-CTXT` and `IND$-CPA` experiments and
`AI-ROM` games, and the query-bound helpers used by
`CslibFrontier.Crypto.Models.AIROM.SaltedGCM.IntCtxt` and
`CslibFrontier.Crypto.Models.AIROM.SaltedGCM.IndCpa`.

A single salted random oracle `H : Salt x K x (Unit + (Bool x N)) -> BitString mLen` supplies three
domain-separated primitives under public salt `a` and secret key `k`:
* `H (a, k, Sum.inl ())` derives the universal-hash key `kh`.
* `H (a, k, Sum.inr (false, iv))` derives the CTR encryption pad for nonce `iv`.
* `H (a, k, Sum.inr (true, iv))` derives the one-time tag mask for nonce `iv`.

Given an `epsilon`-Δ-universal (`epsilon`-AXU) hash family
`hash : BitString mLen -> AD x BitString mLen -> BitString mLen` satisfying
`Cslib.Probability.IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash ε`,
encryption outputs `c = m + pad` and `tag = hash kh (ad, c) + mask` (bitwise XOR on
`BitString mLen`). Decryption verifies `tag` before returning `some (c + pad)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedGCMInput`, `Cslib.Crypto.AIROM.SaltedGCMDomain`,
  `Cslib.Crypto.AIROM.SaltedGCMCiphertext`,
  `Cslib.Crypto.AIROM.saltedGCMEnc`, `Cslib.Crypto.AIROM.saltedGCMDec`: GCM-style salted AEAD
  scheme.
* `Cslib.Crypto.AIROM.SaltedGCMQuery`, `Cslib.Crypto.AIROM.SaltedGCMReply`,
  `Cslib.Crypto.AIROM.SaltedGCMOnline`, `Cslib.Crypto.AIROM.SaltedGCMAdversary`,
  `Cslib.Crypto.AIROM.SaltedGCMCpaOnline`, `Cslib.Crypto.AIROM.SaltedGCMCpaAdversary`:
  adaptive `INT-CTXT` and `IND$-CPA` adversary interfaces.
* `Cslib.Crypto.AIROM.saltedGCMIntCtxtLoop`, `Cslib.Crypto.AIROM.saltedGCMIntCtxtExp`,
  `Cslib.Crypto.AIROM.saltedGCMIntCtxtGame`: adaptive nonce-respecting `INT-CTXT` experiment and
  `AI-ROM` game.
* `Cslib.Crypto.AIROM.saltedGCMCpaRealLoop`, `Cslib.Crypto.AIROM.saltedGCMCpaIdealLoop`,
  `Cslib.Crypto.AIROM.saltedGCMCpaRealExp`, `Cslib.Crypto.AIROM.saltedGCMCpaIdealExp`,
  `Cslib.Crypto.AIROM.saltedGCMCpaRealGame`, `Cslib.Crypto.AIROM.saltedGCMCpaIdealGame`:
  real-vs-ideal nonce-respecting `IND$-CPA` experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.bitFixingOracle_empty_toPMF`: a zero-budget bit-fixing oracle is uniform.
* `Cslib.Crypto.AIROM.saltedGCM_dec_enc`: honest decryption always recovers the encrypted message.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedGCMIntCtxtExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGCMCpaRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGCMCpaIdealExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain-Separated Salted GCM-Style AEAD Scheme -/

/-- Per-`(salt, key)` input: `Sum.inl ()` derives the universal-hash key, `Sum.inr (false, iv)`
derives the CTR pad, and `Sum.inr (true, iv)` derives the tag mask. -/
public abbrev SaltedGCMInput (N : Type) : Type := Unit ⊕ (Bool × N)

/-- Full domain of the salted GCM-style random oracle `H(a, k, x)`. -/
public abbrev SaltedGCMDomain (Salt K N : Type) : Type := Salt × K × SaltedGCMInput N

/-- Ciphertext of the salted GCM-style AEAD scheme: nonce, associated data, body, and tag. -/
public structure SaltedGCMCiphertext (N AD : Type) (mLen : ℕ) where
  /-- Nonce supplied for encryption. -/
  nonce : N
  /-- Public associated data authenticated with the ciphertext body. -/
  ad : AD
  /-- Masked message body `m + H (a, k, Sum.inr (false, nonce))`. -/
  body : BitString mLen
  /-- Authentication tag `hash (H (a, k, Sum.inl ())) (ad, body) + H (a, k, Sum.inr (true, nonce))`.
  -/
  tag : BitString mLen
  deriving DecidableEq

/-- A zero-budget bit-fixing oracle induces the uniform random oracle. -/
public theorem bitFixingOracle_empty_toPMF {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (O : BitFixingOracle D R 0) :
    O.toPMF = uniformOracle D R := by
  classical
  have hfixed : O.fixed = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero O.card_le)
  ext H
  have h1 := O.toPMF_cylinder_toReal (J := Finset.univ) (by simp [hfixed]) H
  have hset : {f : D → R | ∀ x ∈ Finset.univ, f x = H x} = {H} :=
    Set.ext fun f => ⟨fun h => funext fun x => h x (Finset.mem_univ _),
      fun h _ _ => congrFun h _⟩
  rw [hset] at h1
  have htoR : (O.toPMF H).toReal = (uniformOracle D R H).toReal := by
    simpa [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_single H,
      uniformOracle, PMF.uniformOfFintype_apply] using h1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp htoR

/-- Salted GCM-style encryption with nonce `iv`, associated data `ad`, and message `m`. -/
@[expose] public def saltedGCMEnc {Salt K N AD : Type} {mLen : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (a : Salt) (k : K) (H : SaltedGCMDomain Salt K N → BitString mLen)
    (iv : N) (ad : AD) (m : BitString mLen) : SaltedGCMCiphertext N AD mLen :=
  let kh := H (a, k, Sum.inl ())
  let c := m + H (a, k, Sum.inr (false, iv))
  ⟨iv, ad, c, hash kh (ad, c) + H (a, k, Sum.inr (true, iv))⟩

/-- Salted GCM-style decryption: verify the tag and unmask the body on success. -/
@[expose] public def saltedGCMDec {Salt K N AD : Type} {mLen : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (a : Salt) (k : K) (H : SaltedGCMDomain Salt K N → BitString mLen)
    (ct : SaltedGCMCiphertext N AD mLen) : Option (BitString mLen) :=
  let kh := H (a, k, Sum.inl ())
  if ct.tag = hash kh (ct.ad, ct.body) + H (a, k, Sum.inr (true, ct.nonce)) then
    some (ct.body + H (a, k, Sum.inr (false, ct.nonce)))
  else none

/-- **Correctness.** Decrypting an honestly encrypted ciphertext always recovers `some m`. -/
@[simp] public theorem saltedGCM_dec_enc {Salt K N AD : Type} {mLen : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (a : Salt) (k : K) (H : SaltedGCMDomain Salt K N → BitString mLen)
    (iv : N) (ad : AD) (m : BitString mLen) :
    saltedGCMDec hash a k H (saltedGCMEnc hash a k H iv ad m) = some m := by
  simp [saltedGCMDec, saltedGCMEnc, BitString.add_cancel_right]

/-! ### Adaptive Security Experiments and Games -/

/-- One adaptive query issued by an `INT-CTXT` adversary with private state `State`. -/
public inductive SaltedGCMQuery (N AD : Type) (mLen : ℕ) (State : Type) : Type
  /-- Request encryption of `msg` with nonce `iv` and associated data `ad`. -/
  | enc (iv : N) (ad : AD) (msg : BitString mLen) (st : State)
  /-- Request verification of `ct`. -/
  | dec (ct : SaltedGCMCiphertext N AD mLen) (st : State)

/-- Oracle reply: an optional ciphertext for `enc` (`none` on reused nonce), or an optional
plaintext for `dec` (`saltedGCMIntCtxtLoop` always returns `Sum.inr none` on `dec`). -/
public abbrev SaltedGCMReply (N AD : Type) (mLen : ℕ) : Type :=
  Option (SaltedGCMCiphertext N AD mLen) ⊕ Option (BitString mLen)

/-- Online adversary callback type for a `q`-query adaptive `INT-CTXT` experiment. -/
public abbrev SaltedGCMOnline (Salt K N AD State : Type) (mLen : ℕ) : Type :=
  Salt × Option (State × SaltedGCMReply N AD mLen) →
    ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen)
      (SaltedGCMQuery N AD mLen State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted GCM-style `INT-CTXT` games. -/
public abbrev SaltedGCMAdversary (Salt K N AD State : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedGCMDomain Salt K N) (BitString mLen) S
    (Salt × Option (State × SaltedGCMReply N AD mLen)) (SaltedGCMQuery N AD mLen State ⊕ Bool)

/-- Online adversary callback type for a `q`-query adaptive `IND$-CPA` experiment. -/
public abbrev SaltedGCMCpaOnline (Salt K N AD State : Type) (mLen : ℕ) : Type :=
  Salt × Option (State × Option (SaltedGCMCiphertext N AD mLen)) →
    ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen)
      ((N × AD × BitString mLen × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted GCM-style `IND$-CPA` games. -/
public abbrev SaltedGCMCpaAdversary (Salt K N AD State : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedGCMDomain Salt K N) (BitString mLen) S
    (Salt × Option (State × Option (SaltedGCMCiphertext N AD mLen)))
    ((N × AD × BitString mLen × State) ⊕ Bool)

/-- Adaptive `r`-query nonce-respecting `INT-CTXT` loop: `enc (iv, ad, m)` returns `none` if `iv`
was already encrypted and otherwise encrypts and logs `ct`; `dec ct` returns `none` while latching
`won` whenever `ct` is unlogged and verifies. -/
@[expose] public noncomputable def saltedGCMIntCtxtLoop {Salt K N AD State : Type} {mLen : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (a : Salt) (k : K) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ℕ → List (SaltedGCMCiphertext N AD mLen) →
      Option (State × SaltedGCMReply N AD mLen) → Bool →
      ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => open scoped Classical in do
    match ← B (a, st) with
    | .inr _ => pure won
    | .inl (.enc iv ad m st') =>
      if iv ∈ log.map SaltedGCMCiphertext.nonce then
        saltedGCMIntCtxtLoop hash a k B r' log (some (st', .inl none)) won
      else
        let kh ← ProbOracleComp.query (a, k, Sum.inl ())
        let pad ← ProbOracleComp.query (a, k, Sum.inr (false, iv))
        let mask ← ProbOracleComp.query (a, k, Sum.inr (true, iv))
        let c := m + pad
        let ct : SaltedGCMCiphertext N AD mLen := ⟨iv, ad, c, hash kh (ad, c) + mask⟩
        saltedGCMIntCtxtLoop hash a k B r' (ct :: log) (some (st', .inl (some ct))) won
    | .inl (.dec ct st') =>
      let kh ← ProbOracleComp.query (a, k, Sum.inl ())
      let mask ← ProbOracleComp.query (a, k, Sum.inr (true, ct.nonce))
      let ok := decide (ct ∉ log ∧ ct.tag = hash kh (ct.ad, ct.body) + mask)
      saltedGCMIntCtxtLoop hash a k B r' log (some (st', .inr none)) (won || ok)

/-- Salted GCM-style `INT-CTXT` experiment with `q` adaptive `enc`/`dec` queries. -/
@[expose] public noncomputable def saltedGCMIntCtxtExp {Salt K N AD State : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (q : ℕ) (B : SaltedGCMOnline Salt K N AD State mLen) :
    ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedGCMIntCtxtLoop hash a k B q [] none false

/-- The `AI-ROM` `INT-CTXT` game for salted GCM-style AEAD. -/
@[expose] public noncomputable def saltedGCMIntCtxtGame {Salt K N AD State : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (q : ℕ) (A : SaltedGCMAdversary Salt K N AD State mLen S) : Game :=
  open scoped Classical in airomGame (saltedGCMIntCtxtExp hash q) A

/-- Adaptive `r`-query nonce-respecting real `IND$-CPA` loop: repeated nonces return `none`, and
fresh nonces return `some ⟨iv, ad, c, tag⟩`. -/
@[expose] public noncomputable def saltedGCMCpaRealLoop {Salt K N AD State : Type} {mLen : ℕ}
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (a : Salt) (k : K) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ℕ → List N → Option (State × Option (SaltedGCMCiphertext N AD mLen)) →
      ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (iv, ad, m, st') =>
      if iv ∈ used then
        saltedGCMCpaRealLoop hash a k B r' used (some (st', none))
      else
        let kh ← ProbOracleComp.query (a, k, Sum.inl ())
        let pad ← ProbOracleComp.query (a, k, Sum.inr (false, iv))
        let mask ← ProbOracleComp.query (a, k, Sum.inr (true, iv))
        let c := m + pad
        let ct : SaltedGCMCiphertext N AD mLen := ⟨iv, ad, c, hash kh (ad, c) + mask⟩
        saltedGCMCpaRealLoop hash a k B r' (iv :: used) (some (st', some ct))

/-- Adaptive `r`-query nonce-respecting ideal `IND$-CPA` loop: repeated nonces return `none`, and
fresh nonces return `some ⟨iv, ad, c, t⟩` with independent uniform `(c, t)`. -/
@[expose] public noncomputable def saltedGCMCpaIdealLoop {Salt K N AD State : Type} {mLen : ℕ}
    (a : Salt) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ℕ → List N → Option (State × Option (SaltedGCMCiphertext N AD mLen)) →
      ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, used, st => open scoped Classical in do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (iv, ad, _, st') =>
      if iv ∈ used then
        saltedGCMCpaIdealLoop a B r' used (some (st', none))
      else
        let c ← ProbOracleComp.sample ($ᵗ BitString mLen)
        let t ← ProbOracleComp.sample ($ᵗ BitString mLen)
        saltedGCMCpaIdealLoop a B r' (iv :: used) (some (st', some ⟨iv, ad, c, t⟩))

/-- Real `IND$-CPA` experiment for salted GCM-style AEAD with `q` adaptive queries. -/
@[expose] public noncomputable def saltedGCMCpaRealExp {Salt K N AD State : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (q : ℕ) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedGCMCpaRealLoop hash a k B q [] none

/-- Ideal `IND$-CPA` experiment for salted GCM-style AEAD with `q` adaptive queries. -/
@[expose] public noncomputable def saltedGCMCpaIdealExp {Salt K N AD State : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt]
    (q : ℕ) (B : SaltedGCMCpaOnline Salt K N AD State mLen) :
    ProbOracleComp (fun _ : SaltedGCMDomain Salt K N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedGCMCpaIdealLoop a B q [] none

/-- Real `AI-ROM` `IND$-CPA` game for salted GCM-style AEAD. -/
@[expose] public noncomputable def saltedGCMCpaRealGame {Salt K N AD State : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (q : ℕ) (A : SaltedGCMCpaAdversary Salt K N AD State mLen S) : Game :=
  open scoped Classical in airomGame (saltedGCMCpaRealExp hash q) A

/-- Ideal `AI-ROM` `IND$-CPA` game for salted GCM-style AEAD. -/
@[expose] public noncomputable def saltedGCMCpaIdealGame {Salt K N AD State : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Fintype N]
    (q : ℕ) (A : SaltedGCMCpaAdversary Salt K N AD State mLen S) : Game :=
  open scoped Classical in airomGame (saltedGCMCpaIdealExp q) A

/-! ### Query-Bound Helpers -/

section QueryBounds

variable {Salt K N AD State : Type} {mLen q T : ℕ}

private theorem isQueryBounded_saltedGCMIntCtxtLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (a : Salt) (k : K) {B : SaltedGCMOnline Salt K N AD State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedGCMCiphertext N AD mLen))
      (st : Option (State × SaltedGCMReply N AD mLen)) (won : Bool),
      (saltedGCMIntCtxtLoop hash a k B r log st won).IsQueryBounded (r * (T + 3))
  | 0, _, _, won => by simpa [saltedGCMIntCtxtLoop] using OracleComp.IsCostBounded.pure won 0
  | r' + 1, log, st, won => by
    unfold saltedGCMIntCtxtLoop
    have heq : T + (3 + r' * (T + 3)) = (r' + 1) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + r' * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | inr _ => exact .pure won _
    | inl qry => cases qry with
      | enc iv ad m st' =>
        by_cases hmem : iv ∈ log.map SaltedGCMCiphertext.nonce
        · simpa [hmem] using (isQueryBounded_saltedGCMIntCtxtLoop hash a k hB r' log _ won).mono
            (by omega)
        · simp only [hmem, ↓reduceIte]
          rw [show 3 + r' * (T + 3) = 1 + (1 + (1 + r' * (T + 3))) by omega]
          refine (IsQueryBounded.query (a, k, Sum.inl ())).bind fun kh => ?_
          refine (IsQueryBounded.query (a, k, Sum.inr (false, iv))).bind fun pad => ?_
          refine (IsQueryBounded.query (a, k, Sum.inr (true, iv))).bind fun mask => ?_
          exact isQueryBounded_saltedGCMIntCtxtLoop hash a k hB r' _ _ won
      | dec ct st' =>
        refine ((IsQueryBounded.query (a, k, Sum.inl ())).bind
          (m := 1 + r' * (T + 3)) fun kh => ?_).mono (by omega)
        exact (IsQueryBounded.query (a, k, Sum.inr (true, ct.nonce))).bind fun mask =>
          isQueryBounded_saltedGCMIntCtxtLoop hash a k hB r' log _ _

/-- Query bound for `saltedGCMIntCtxtExp`. -/
public theorem isQueryBounded_saltedGCMIntCtxtExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    {B : SaltedGCMOnline Salt K N AD State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGCMIntCtxtExp hash q B).IsQueryBounded (q * (T + 3)) := by
  unfold saltedGCMIntCtxtExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedGCMIntCtxtLoop hash a k hB q [] none false

private theorem isQueryBounded_saltedGCMCpaRealLoop
    (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    (a : Salt) (k : K) {B : SaltedGCMCpaOnline Salt K N AD State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (SaltedGCMCiphertext N AD mLen))),
      (saltedGCMCpaRealLoop hash a k B r used st).IsQueryBounded ((r + 1) * (T + 3))
  | 0, _, st => by
    unfold saltedGCMCpaRealLoop
    refine ((hB (a, st)).bind (m := 3) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 3
  | r' + 1, used, st => by
    unfold saltedGCMCpaRealLoop
    have heq : T + (3 + (r' + 1) * (T + 3)) = (r' + 2) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + (r' + 1) * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨iv, ad, m, st'⟩
      by_cases hmem : iv ∈ used
      · simpa [hmem] using (isQueryBounded_saltedGCMCpaRealLoop hash a k hB r' used _).mono
          (by omega)
      · simp only [hmem, ↓reduceIte]
        rw [show 3 + (r' + 1) * (T + 3) = 1 + (1 + (1 + (r' + 1) * (T + 3))) by omega]
        refine (IsQueryBounded.query (a, k, Sum.inl ())).bind fun kh => ?_
        refine (IsQueryBounded.query (a, k, Sum.inr (false, iv))).bind fun pad => ?_
        refine (IsQueryBounded.query (a, k, Sum.inr (true, iv))).bind fun mask => ?_
        exact isQueryBounded_saltedGCMCpaRealLoop hash a k hB r' _ _

private theorem isQueryBounded_saltedGCMCpaIdealLoop
    (a : Salt) {B : SaltedGCMCpaOnline Salt K N AD State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : List N) (st : Option (State × Option (SaltedGCMCiphertext N AD mLen))),
      (saltedGCMCpaIdealLoop a B r used st).IsQueryBounded ((r + 1) * (T + 3))
  | 0, _, st => by
    unfold saltedGCMCpaIdealLoop
    refine ((hB (a, st)).bind (m := 3) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 3
  | r' + 1, used, st => by
    unfold saltedGCMCpaIdealLoop
    have heq : T + (3 + (r' + 1) * (T + 3)) = (r' + 2) * (T + 3) := by ring
    refine ((hB (a, st)).bind (m := 3 + (r' + 1) * (T + 3)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨iv, ad, _, st'⟩
      by_cases hmem : iv ∈ used
      · simpa [hmem] using (isQueryBounded_saltedGCMCpaIdealLoop a hB r' used _).mono (by omega)
      · simp only [hmem, ↓reduceIte]
        refine ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun c =>
          (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun t =>
            isQueryBounded_saltedGCMCpaIdealLoop a hB r' _ _).mono (by omega)

/-- Query bound for `saltedGCMCpaRealExp`. -/
public theorem isQueryBounded_saltedGCMCpaRealExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] (hash : BitString mLen → AD × BitString mLen → BitString mLen)
    {B : SaltedGCMCpaOnline Salt K N AD State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGCMCpaRealExp hash q B).IsQueryBounded ((q + 1) * (T + 3)) := by
  unfold saltedGCMCpaRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedGCMCpaRealLoop hash a k hB q [] none

/-- Query bound for `saltedGCMCpaIdealExp`. -/
public theorem isQueryBounded_saltedGCMCpaIdealExp [Fintype Salt] [Nonempty Salt]
    {B : SaltedGCMCpaOnline Salt K N AD State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGCMCpaIdealExp q B).IsQueryBounded ((q + 1) * (T + 3)) := by
  unfold saltedGCMCpaIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedGCMCpaIdealLoop a hB q [] none

end QueryBounds

end Cslib.Crypto.AIROM
