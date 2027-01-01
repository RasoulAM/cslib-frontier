/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Deterministic SIV Definitions and Security Experiments

This module defines salted deterministic Synthetic IV (SIV) misuse-resistant authenticated
encryption in a domain-separated random oracle model, reusing `Cslib.Crypto.NonceCipher` and the
`AI-ROM` / `BF-ROM` framework of `CslibFrontier.Crypto.Models.AIROM.Core`.

A single uniform random oracle `H : SivDomain Salt K AD ivLen msgLen -> SivCiphertext ivLen msgLen`
encodes two independent domain-separated random oracles:

* `sivH0 H a k ad m := (H (a, k, Sum.inl (ad, m))).1` (tag `0`, IV derivation in
  `BitString ivLen`);
* `sivH1 H a k iv := (H (a, k, Sum.inr iv)).2` (tag `1`, one-time pad in `BitString msgLen`).

Encryption sets `iv := sivH0 H a k ad m` and `c := m + sivH1 H a k iv`, returning `(iv, c)`.
Decryption recomputes `m := c + sivH1 H a k iv` and returns `some m` iff `sivH0 H a k ad m = iv`.
Here `+` is coordinatewise XOR on `Cslib.BitString`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedSIV.SivDomain`, `Cslib.Crypto.AIROM.SaltedSIV.SivCiphertext`:
  domain-separated oracle domain and ciphertext space.
* `Cslib.Crypto.AIROM.SaltedSIV.sivH0`, `Cslib.Crypto.AIROM.SaltedSIV.sivH1`,
  `Cslib.Crypto.AIROM.SaltedSIV.sivEnc`, `Cslib.Crypto.AIROM.SaltedSIV.sivDec`,
  `Cslib.Crypto.AIROM.SaltedSIV.sivNonceCipher`: pure SIV primitives and `NonceCipher` instance.
* `Cslib.Crypto.AIROM.SaltedSIV.sivEncM`, `Cslib.Crypto.AIROM.SaltedSIV.sivDecM`: two-query
  oracle programs for encryption and decryption.
* `Cslib.Crypto.AIROM.SaltedSIV.SivIntCtxtAction`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivIntCtxtLoop`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivIntCtxtExp`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivIntCtxtGame`: adaptive INT-CTXT forgery experiment.
* `Cslib.Crypto.AIROM.SaltedSIV.SivMraeQuery`, `Cslib.Crypto.AIROM.SaltedSIV.SivMraeReply`,
  `Cslib.Crypto.AIROM.SaltedSIV.SivMraeAction`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivMraeRealLoop`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivMraeIdealLoop`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivMraeRealExp`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivMraeIdealExp`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivMraeRealGame`,
  `Cslib.Crypto.AIROM.SaltedSIV.saltedSivMraeIdealGame`: adaptive real-or-random MRAE / nonce-free
  DAE games (with `qd = 0` giving encryption-only deterministic `IND$-CPA` confidentiality).

## Main results

* `Cslib.Crypto.AIROM.SaltedSIV.sivDec_sivEnc`,
  `Cslib.Crypto.AIROM.SaltedSIV.sivEnc_eq_of_sivDec_eq_some`,
  `Cslib.Crypto.AIROM.SaltedSIV.sivNonceCipher_correct`,
  `Cslib.Crypto.AIROM.SaltedSIV.sivNonceCipher_tidy`: correctness and tidiness.
* `Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_sivEncM`,
  `Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_sivDecM`,
  `Cslib.Crypto.AIROM.SaltedSIV.run_sivEncM`,
  `Cslib.Crypto.AIROM.SaltedSIV.run_sivDecM`: query bounds and pure agreement.
* `Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_saltedSivIntCtxtExp`,
  `Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_saltedSivMraeRealExp`,
  `Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_saltedSivMraeIdealExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedSIV

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Domain, Primitives, and Correctness -/

/-- Domain of the domain-separated salted SIV random oracle: public salt `a`, secret key `k`, and
either a tag-0 input `Sum.inl (ad, m)` (IV derivation) or a tag-1 input `Sum.inr iv` (pad). -/
public abbrev SivDomain (Salt K AD : Type) (ivLen msgLen : ℕ) : Type :=
  Salt × K × ((AD × BitString msgLen) ⊕ BitString ivLen)

/-- Ciphertext space (and oracle codomain) for salted SIV: `(iv, c)`. -/
public abbrev SivCiphertext (ivLen msgLen : ℕ) : Type :=
  BitString ivLen × BitString msgLen

/-- Tag-0 projection `H(a, 0, k, ad, m)` yielding the synthetic IV in `BitString ivLen`. -/
@[expose] public def sivH0 {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) (m : BitString msgLen) : BitString ivLen :=
  (H (a, k, Sum.inl (ad, m))).1

/-- Tag-1 projection `H(a, 1, k, iv)` yielding the XOR pad in `BitString msgLen`. -/
@[expose] public def sivH1 {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (iv : BitString ivLen) : BitString msgLen :=
  (H (a, k, Sum.inr iv)).2

/-- Deterministic salted SIV encryption: `iv := H(a, 0, k, ad, m)` and
`c := m + H(a, 1, k, iv)`. -/
@[expose] public def sivEnc {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) (m : BitString msgLen) : SivCiphertext ivLen msgLen :=
  let iv := sivH0 H a k ad m
  (iv, m + sivH1 H a k iv)

/-- Deterministic salted SIV decryption: compute `m := c + H(a, 1, k, iv)` and accept `some m`
iff `H(a, 0, k, ad, m) = iv`. -/
@[expose] public def sivDec {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) (ct : SivCiphertext ivLen msgLen) : Option (BitString msgLen) :=
  let m := ct.2 + sivH1 H a k ct.1
  if sivH0 H a k ad m = ct.1 then some m else none

/-- Decryption recovers every honestly encrypted plaintext. -/
@[simp] public theorem sivDec_sivEnc {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) (m : BitString msgLen) :
    sivDec H a k ad (sivEnc H a k ad m) = some m := by
  simp [sivDec, sivEnc, BitString.add_cancel_right]

/-- Tidiness: re-encrypting any accepted plaintext reproduces the ciphertext. -/
public theorem sivEnc_eq_of_sivDec_eq_some {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) (ct : SivCiphertext ivLen msgLen) (m : BitString msgLen)
    (h : sivDec H a k ad ct = some m) :
    sivEnc H a k ad m = ct := by
  dsimp only [sivDec] at h
  split_ifs at h with hiv
  · cases h
    cases ct with
    | mk iv c =>
      simp only [sivEnc]
      dsimp only at hiv ⊢
      rw [hiv, BitString.add_cancel_right]

/-- For fixed `(H, a, k, ad)`, `sivEnc` is injective in the plaintext. -/
public theorem sivEnc_injective_msg {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) :
    Function.Injective (sivEnc H a k ad) := fun m1 m2 h => by
  have hd := congrArg (sivDec H a k ad) h
  simpa only [sivDec_sivEnc, Option.some.injEq] using hd

/-- View salted SIV for fixed `(H, a)` as a `NonceCipher` with trivial nonce space `Unit`. -/
@[expose] public def sivNonceCipher {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt) :
    NonceCipher K (BitString msgLen) AD (SivCiphertext ivLen msgLen) Unit where
  encrypt k m ad _ := sivEnc H a k ad m
  decrypt k ct ad _ := sivDec H a k ad ct

/-- `sivNonceCipher` satisfies `NonceCipher.Correct`. -/
public theorem sivNonceCipher_correct {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt) :
    (sivNonceCipher H a).Correct :=
  fun k m ad _ => sivDec_sivEnc H a k ad m

/-- `sivNonceCipher` satisfies `NonceCipher.Tidy`. -/
public theorem sivNonceCipher_tidy {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) (a : Salt) :
    (sivNonceCipher H a).Tidy :=
  fun k ct ad _ m h => sivEnc_eq_of_sivDec_eq_some H a k ad ct m h

/-! ### Oracle-Query Execution -/

/-- Two-query oracle implementation of salted SIV encryption. -/
@[expose] public noncomputable def sivEncM {Salt K AD : Type} {ivLen msgLen : ℕ}
    (a : Salt) (k : K) (ad : AD) (m : BitString msgLen) :
    ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
      (SivCiphertext ivLen msgLen) := do
  let r0 ← ProbOracleComp.query (a, k, Sum.inl (ad, m))
  let iv := r0.1
  let r1 ← ProbOracleComp.query (a, k, Sum.inr iv)
  return (iv, m + r1.2)

/-- Two-query oracle implementation of salted SIV decryption. -/
@[expose] public noncomputable def sivDecM {Salt K AD : Type} {ivLen msgLen : ℕ}
    (a : Salt) (k : K) (ad : AD) (ct : SivCiphertext ivLen msgLen) :
    ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
      (Option (BitString msgLen)) := do
  let r1 ← ProbOracleComp.query (a, k, Sum.inr ct.1)
  let m := ct.2 + r1.2
  let r0 ← ProbOracleComp.query (a, k, Sum.inl (ad, m))
  if r0.1 = ct.1 then return some m else return none

/-- `sivEncM` makes at most two random-oracle queries. -/
public theorem isQueryBounded_sivEncM {Salt K AD : Type} {ivLen msgLen : ℕ}
    (a : Salt) (k : K) (ad : AD) (m : BitString msgLen) :
    (sivEncM (ivLen := ivLen) a k ad m).IsQueryBounded 2 := by
  unfold sivEncM
  exact ((IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `sivDecM` makes at most two random-oracle queries. -/
public theorem isQueryBounded_sivDecM {Salt K AD : Type} {ivLen msgLen : ℕ}
    (a : Salt) (k : K) (ad : AD) (ct : SivCiphertext ivLen msgLen) :
    (sivDecM a k ad ct).IsQueryBounded 2 := by
  unfold sivDecM
  refine ((IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind (m := 0) fun _ => ?_).mono (by omega)
  split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Running `sivEncM` against a fixed oracle `H` agrees with `sivEnc`. -/
@[simp] public theorem run_sivEncM {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) (m : BitString msgLen) :
    (sivEncM a k ad m).run (fun x => pure (H x)) = pure (sivEnc H a k ad m) := by
  simp [sivEncM, sivEnc, sivH0, sivH1]

/-- Running `sivDecM` against a fixed oracle `H` agrees with `sivDec`. -/
@[simp] public theorem run_sivDecM {Salt K AD : Type} {ivLen msgLen : ℕ}
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (ad : AD) (ct : SivCiphertext ivLen msgLen) :
    (sivDecM a k ad ct).run (fun x => pure (H x)) = pure (sivDec H a k ad ct) := by
  simp only [sivDecM, sivDec, sivH0, sivH1, run_bind, run_query, pure_bind]
  split_ifs with h <;> simp [h]

/-! ### INT-CTXT Forgery Experiment -/

/-- Round output of an adaptive salted SIV INT-CTXT adversary. -/
public inductive SivIntCtxtAction (AD : Type) (ivLen msgLen : ℕ) (State : Type) where
  /-- Issue an encryption query `(ad, m)` and save state `st'`. -/
  | enc (ad : AD) (m : BitString msgLen) (st' : State)
  /-- Submit a candidate forgery `(ad, ct)`. -/
  | forge (ad : AD) (ct : SivCiphertext ivLen msgLen)

/-- Adaptive `r`-encryption-query loop for salted SIV INT-CTXT. Duplicate `(ad, m)` encryption
queries are allowed (SIV is deterministic). A forgery `(ad, ct)` succeeds iff `(ad, ct)` was
never returned by an encryption query and `sivDec` accepts it. -/
@[expose] public noncomputable def saltedSivIntCtxtLoop {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [DecidableEq AD] (a : Salt) (k : K)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ℕ → List (AD × SivCiphertext ivLen msgLen) → Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen) Bool
  | r, log, st => do
    let resp ← B (a, st)
    match resp with
    | .forge ad ct =>
      let dec ← sivDecM a k ad ct
      return decide ((ad, ct) ∉ log ∧ dec.isSome)
    | .enc ad m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let ct ← sivEncM a k ad m
        saltedSivIntCtxtLoop a k B r' ((ad, ct) :: log) (some (st', ct))

/-- Salted SIV INT-CTXT experiment with `q` encryption queries. -/
@[expose] public noncomputable def saltedSivIntCtxtExp {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq AD] (q : ℕ)
    (B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)) :
    ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen) Bool :=
  do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let k ← ProbOracleComp.sample ($ᵗ K)
    saltedSivIntCtxtLoop a k B q [] none

/-- The `AI-ROM` salted SIV INT-CTXT forgery game. -/
@[expose] public noncomputable def saltedSivIntCtxtGame {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype AD] [DecidableEq AD] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivCiphertext ivLen msgLen))
      (SivIntCtxtAction AD ivLen msgLen State)) :
    Game :=
  open scoped Classical in
  airomGame (saltedSivIntCtxtExp q) A

private theorem isQueryBounded_saltedSivIntCtxtLoop {Salt K AD State : Type} {ivLen msgLen T : ℕ}
    [DecidableEq AD] (a : Salt) (k : K)
    {B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivCiphertext ivLen msgLen)),
      (saltedSivIntCtxtLoop a k B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, log, st => by
    unfold saltedSivIntCtxtLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp with
    | forge ad ct => exact (isQueryBounded_sivDecM a k ad ct).bind fun _ => .pure _ 0
    | enc _ _ _ => exact (OracleComp.IsCostBounded.pure false 0).mono (by omega)
  | r' + 1, log, st => by
    unfold saltedSivIntCtxtLoop
    have heq : T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge ad ct =>
      exact ((isQueryBounded_sivDecM a k ad ct).bind fun _ => .pure _ 0).mono (by omega)
    | enc ad m st' =>
      exact (isQueryBounded_sivEncM a k ad m).bind fun ct =>
        isQueryBounded_saltedSivIntCtxtLoop a k hB r' ((ad, ct) :: log) (some (st', ct))

/-- `saltedSivIntCtxtExp q` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 2))`-query
experiment. -/
public theorem isQueryBounded_saltedSivIntCtxtExp {Salt K AD State : Type} {ivLen msgLen q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq AD]
    {B : Salt × Option (State × SivCiphertext ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivIntCtxtAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSivIntCtxtExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold saltedSivIntCtxtExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedSivIntCtxtLoop a k hB q [] none

/-! ### Real-or-Random MRAE Experiments -/

/-- Query issued by an adaptive salted SIV MRAE adversary. -/
public inductive SivMraeQuery (AD : Type) (ivLen msgLen : ℕ) where
  /-- Request deterministic encryption of `(ad, m)`. -/
  | enc (ad : AD) (m : BitString msgLen)
  /-- Request decryption of `(ad, ct)`. -/
  | dec (ad : AD) (ct : SivCiphertext ivLen msgLen)

/-- Reply returned by the salted SIV MRAE challenger. -/
public inductive SivMraeReply (ivLen msgLen : ℕ) where
  /-- Ciphertext returned for a fresh encryption query. -/
  | enc (ct : SivCiphertext ivLen msgLen)
  /-- Decryption result (`some m` or rejection `none`) for an unlogged decryption query. -/
  | dec (m : Option (BitString msgLen))

/-- Round output of an adaptive salted SIV MRAE adversary. -/
public inductive SivMraeAction (AD : Type) (ivLen msgLen : ℕ) (State : Type) where
  /-- Issue an encryption or decryption query and save state `st'`. -/
  | query (q : SivMraeQuery AD ivLen msgLen) (st' : State)
  /-- Terminate and output a distinguishing bit. -/
  | done (b : Bool)

/-- Adaptive real MRAE loop for salted SIV with remaining budgets `qe` (encryption) and `qd`
(decryption). Duplicate `(ad, m)` encryption queries, logged `(ad, ct)` decryption queries, and
over-budget queries terminate with `false` identically in real and ideal worlds. General `qd`
models nonce-free DAE, while `qd = 0` gives encryption-only deterministic `IND$-CPA`. -/
@[expose] public noncomputable def saltedSivMraeRealLoop {Salt K AD State : Type}
    {ivLen msgLen : ℕ} [DecidableEq AD] (a : Salt) (k : K)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ℕ → ℕ → List (AD × BitString msgLen) → List (AD × SivCiphertext ivLen msgLen) →
      Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen) Bool
  | qe, qd, seen, log, st => do
    let resp ← B (a, st)
    match resp with
    | .done b => return b
    | .query (.enc ad m) st' =>
      match qe with
      | 0 => return false
      | qe' + 1 =>
        if (ad, m) ∈ seen then return false
        else
          let ct ← sivEncM a k ad m
          saltedSivMraeRealLoop a k B qe' qd ((ad, m) :: seen) ((ad, ct) :: log)
            (some (st', .enc ct))
    | .query (.dec ad ct) st' =>
      match qd with
      | 0 => return false
      | qd' + 1 =>
        if (ad, ct) ∈ log then return false
        else
          let dec ← sivDecM a k ad ct
          saltedSivMraeRealLoop a k B qe qd' seen log (some (st', .dec dec))
termination_by qe qd => qe + qd

/-- Adaptive ideal MRAE loop for salted SIV: fresh encryption queries return uniform ciphertexts
and unlogged decryption queries always return `none`. -/
@[expose] public noncomputable def saltedSivMraeIdealLoop {Salt K AD State : Type}
    {ivLen msgLen : ℕ} [DecidableEq AD] (a : Salt)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ℕ → ℕ → List (AD × BitString msgLen) → List (AD × SivCiphertext ivLen msgLen) →
      Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen) Bool
  | qe, qd, seen, log, st => do
    let resp ← B (a, st)
    match resp with
    | .done b => return b
    | .query (.enc ad m) st' =>
      match qe with
      | 0 => return false
      | qe' + 1 =>
        if (ad, m) ∈ seen then return false
        else
          let ct ← ProbOracleComp.sample ($ᵗ SivCiphertext ivLen msgLen)
          saltedSivMraeIdealLoop a B qe' qd ((ad, m) :: seen) ((ad, ct) :: log)
            (some (st', .enc ct))
    | .query (.dec ad ct) st' =>
      match qd with
      | 0 => return false
      | qd' + 1 =>
        if (ad, ct) ∈ log then return false
        else
          saltedSivMraeIdealLoop a B qe qd' seen log (some (st', .dec none))
termination_by qe qd => qe + qd

/-- Real salted SIV MRAE experiment with `qe` encryption and `qd` decryption queries. -/
@[expose] public noncomputable def saltedSivMraeRealExp {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq AD] (qe qd : ℕ)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen) Bool :=
  do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let k ← ProbOracleComp.sample ($ᵗ K)
    saltedSivMraeRealLoop a k B qe qd [] [] none

/-- Ideal salted SIV MRAE experiment with `qe` encryption and `qd` decryption queries. -/
@[expose] public noncomputable def saltedSivMraeIdealExp {Salt K AD State : Type}
    {ivLen msgLen : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq AD] (qe qd : ℕ)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen) Bool :=
  do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    saltedSivMraeIdealLoop a B qe qd [] [] none

/-- The `AI-ROM` real salted SIV MRAE game. -/
@[expose] public noncomputable def saltedSivMraeRealGame {Salt K AD State : Type}
    {ivLen msgLen S : ℕ} [Fintype Salt] [Nonempty Salt]
    [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD] (qe qd : ℕ)
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivMraeReply ivLen msgLen))
      (SivMraeAction AD ivLen msgLen State)) :
    Game :=
  open scoped Classical in
  airomGame (saltedSivMraeRealExp qe qd) A

/-- The `AI-ROM` ideal salted SIV MRAE game. -/
@[expose] public noncomputable def saltedSivMraeIdealGame {Salt K AD State : Type}
    {ivLen msgLen S : ℕ} [Fintype Salt] [Nonempty Salt]
    [Fintype K] [Fintype AD] [DecidableEq AD] (qe qd : ℕ)
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivMraeReply ivLen msgLen))
      (SivMraeAction AD ivLen msgLen State)) :
    Game :=
  open scoped Classical in
  airomGame (saltedSivMraeIdealExp qe qd) A

private theorem isQueryBounded_saltedSivMraeRealLoop {Salt K AD State : Type} {ivLen msgLen T : ℕ}
    [DecidableEq AD] (a : Salt) (k : K)
    {B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (qe qd : ℕ) (seen : List (AD × BitString msgLen))
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)),
      (saltedSivMraeRealLoop a k B qe qd seen log st).IsQueryBounded ((qe + qd + 1) * (T + 2))
  | qe, qd, seen, log, st => by
    rw [saltedSivMraeRealLoop]
    refine ((hB (a, st)).bind (m := 2 + (qe + qd) * (T + 2)) fun resp => ?_).mono
      (le_of_eq (by ring : T + (2 + (qe + qd) * (T + 2)) = (qe + qd + 1) * (T + 2)))
    cases resp with
    | done b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
    | query q st' =>
      cases q with
      | enc ad m =>
        cases qe with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ qe' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine ((isQueryBounded_sivEncM a k ad m).bind fun ct =>
              isQueryBounded_saltedSivMraeRealLoop a k hB qe' qd
                ((ad, m) :: seen) ((ad, ct) :: log) (some (st', .enc ct))).mono ?_
            have : qe' + qd + 1 = qe' + 1 + qd := by omega
            rw [this]
      | dec ad ct =>
        cases qd with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ qd' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine ((isQueryBounded_sivDecM a k ad ct).bind fun dec =>
              isQueryBounded_saltedSivMraeRealLoop a k hB qe qd' seen log
                (some (st', .dec dec))).mono ?_
            have : qe + qd' + 1 = qe + (qd' + 1) := by omega
            rw [this]
termination_by qe qd => qe + qd

private theorem isQueryBounded_saltedSivMraeIdealLoop {Salt K AD State : Type}
    {ivLen msgLen T : ℕ} [DecidableEq AD] (a : Salt)
    {B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (qe qd : ℕ) (seen : List (AD × BitString msgLen))
      (log : List (AD × SivCiphertext ivLen msgLen))
      (st : Option (State × SivMraeReply ivLen msgLen)),
      (saltedSivMraeIdealLoop a B qe qd seen log st).IsQueryBounded ((qe + qd + 1) * (T + 2))
  | qe, qd, seen, log, st => by
    rw [saltedSivMraeIdealLoop]
    refine ((hB (a, st)).bind (m := 2 + (qe + qd) * (T + 2)) fun resp => ?_).mono
      (le_of_eq (by ring : T + (2 + (qe + qd) * (T + 2)) = (qe + qd + 1) * (T + 2)))
    cases resp with
    | done b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
    | query q st' =>
      cases q with
      | enc ad m =>
        cases qe with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ qe' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine ((IsQueryBounded.sample ($ᵗ SivCiphertext ivLen msgLen)).bind fun ct =>
              isQueryBounded_saltedSivMraeIdealLoop a hB qe' qd
                ((ad, m) :: seen) ((ad, ct) :: log) (some (st', .enc ct))).mono ?_
            have : qe' + qd + 1 = qe' + 1 + qd := by omega
            rw [this]
            omega
      | dec _ _ =>
        cases qd with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ qd' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine (isQueryBounded_saltedSivMraeIdealLoop a hB qe qd' seen log
              (some (st', .dec none))).mono ?_
            have : qe + qd' + 1 = qe + (qd' + 1) := by omega
            rw [this]
            omega
termination_by qe qd => qe + qd

/-- `saltedSivMraeRealExp qe qd` lifts a per-round `T`-query adversary to a
`((qe + qd + 1) * (T + 2))`-query experiment. -/
public theorem isQueryBounded_saltedSivMraeRealExp {Salt K AD State : Type}
    {ivLen msgLen qe qd T : ℕ} [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq AD]
    {B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSivMraeRealExp qe qd B).IsQueryBounded ((qe + qd + 1) * (T + 2)) := by
  unfold saltedSivMraeRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedSivMraeRealLoop a k hB qe qd [] [] none

/-- `saltedSivMraeIdealExp qe qd` lifts a per-round `T`-query adversary to a
`((qe + qd + 1) * (T + 2))`-query experiment. -/
public theorem isQueryBounded_saltedSivMraeIdealExp {Salt K AD State : Type}
    {ivLen msgLen qe qd T : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq AD]
    {B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSivMraeIdealExp (K := K) qe qd B).IsQueryBounded ((qe + qd + 1) * (T + 2)) := by
  unfold saltedSivMraeIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedSivMraeIdealLoop a hB qe qd [] [] none

end Cslib.Crypto.AIROM.SaltedSIV
